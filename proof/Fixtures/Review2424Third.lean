import Fixtures.Review2424Again
namespace Kernel.Review2424Third

open ReadProgram ReadProgram.Fixtures DescriptorPrograms
open Review2424Again (variant setup vsel)

def chain (empty : Bool) : String :=
  "  let a = $;\n  let b = a;\n  let c = &b^[L_u64..H_u64];\n  let d = c;\n  let e = &d^[0_u64..W_u64];\n  let r = &e^[0_u64..W_u64];\n  return r^.len;".replace "L" (if empty then "0" else "1") |>.replace "H" (if empty then "0" else "2") |>.replace "W" (if empty then "0" else "1")
def chains := vsel.map fun s => variant s (chain (s == "[1_u64]"))

def descriptors (prog : SourceProgram) : Option (Bool × List (RunSelector × Bool × List String)) := do
  let b := builtOf given prog
  let o := outerOf b
  let pc ← readPoints b o []
  let prm := pc.code.base.params
  let found := b.source.fns.flatMap fun f => (typedExprs f).filterMap fun (_,e) => do
    let p ← borrowedOutright e
    let d ← descriptorBorrow? (prm.storage b.source) p
    return (d.selector, (p.kids.getLast?.bind (prm.subscript b.source)).isSome, texts d.base)
  return (descriptorsRead b o (selectedOf b),found.eraseDups)

def guarded (k sel condition : String) := bundle (
  "fn inspect(s: &" ++ k ++ "<u16>, j: u64) -> result: u64 reads(s) {\n" ++
  (if condition == "" then "" else "  if " ++ condition ++ " {\n") ++
  "  let owner = s;\n  let duplicate = owner;\n  let a = &duplicate^" ++ sel ++ ";\n  let b = &a^[0_u64..0_u64];\n  let c = b;\n  let d = &c^[0_u64..0_u64];\n  let r = &d^[0_u64..0_u64];\n  return r^.len;\n" ++
  (if condition == "" then "" else "  } else {\n    return 0_u64;\n  }\n") ++ "}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")
def params := [guarded "Segments" "[j]" "j < s^.len",guarded "Segments" ".all" "",
               guarded "Paged" ".pages[0_u64]" "0_u64 < s^.len"]
open Review2424Again (slicePaths)

#guard chains.map runs == ["1","1","1","0"]
#guard chains.map measuredOwner == List.replicate 4 (some (true,true,[.field "inner"]))
#guard chains.all fun p =>
  typingRefusals p == [] && equations p == some [] &&
  ((slicePaths p true).getD []).count ([.field "inner"],true) == 3
#guard chains.map descriptors == [RunSelector.segment,.all,.page 4096,.segment].map fun k =>
  some (true,[(k,k == RunSelector.page 4096,["s",".","inner"])])

def wrongElement (prog : SourceProgram) : Bool :=
  let b := builtOf given prog
  let sel := selectedOf b
  let bad := sel.storage.map fun (pos,t) =>
    (pos, if b.relationInput.cells.segmented t then Ty.prelude "Segments" [Ty.u64]
          else if b.relationInput.cells.pageSize t != 0 then Ty.prelude "Paged" [Ty.u64] else t)
  descriptorsRead b (outerOf b) {sel with storage := bad}
#guard chains.all fun p => !wrongElement p

def badCalls := ["[7_u64]",".pages[2_u64]"].map fun sel => variant sel Review2424Again.direct
#guard badCalls.all fun p => (runs p).contains "a run past the elements" &&
    (refused p).any (fun x => x.1 == "state" && x.2.startsWith "return size")
#guard (runs (variant "[0_u64]" Review2424Again.direct)) == "2"
#guard replay (variant "[0_u64]" Review2424Again.direct) == some (List.replicate 10 true)
#guard vsel.all fun sel =>
  let errors := typingRefusals (variant sel Review2424Again.direct "&[u16]")
  !errors.isEmpty && errors != ["no bound unit"]

def el := Ty.int 16 false
def seg16 := Ty.prelude "Segments" [el]
def paged16 := Ty.prelude "Paged" [el]
def data16 := L3.segmentsMake [1,0,2] (.int 16 false 7)
def refs16 := [MT.ref (.run false el), .ref (.run true el), .ref (.one paged16), .ref (.run false Ty.u64)]
#guard [stateTest seg16 data16 .segment 2 [1,2],stateTest seg16 data16 .all 0 [0,1,2],
        stateTest paged16 (.fullArray [.int 16 false 8,.int 16 false 9]) (.page 2048) 0 [0,1]].map
    (fun t => refs16.map t) == List.replicate 3 [true,false,false,false]

def nested (page : Bool) := bundle (
  "struct Wrap {\n  pages: Box<" ++ (if page then "Paged" else "Segments") ++ "<u8>>;\n}\n\n" ++
  "fn main() -> result: u64 pure {\n" ++ ((setup page).replace "let s =" "let boxed =").replace "s.inner" "boxed.inner" ++
  "  let s = Wrap(pages: move boxed);\n  let x = &s.pages;\n  let y = x;\n" ++
  (chain false).replace "$" (if page then "&y^.inner.pages[0_u64]" else "&y^.inner.all") ++ "\n}\n")
def wrappers := [nested true,nested false]
def elements := (vsel.take 3).map fun sel => bundle (
  "fn main() -> result: u8 pure {\n" ++ setup (sel.contains "pages") ++
  ((chain false).replace "$" ("&s.inner" ++ sel)).replace "  return r^.len;" "  let q = &r^[0_u64];\n  let t = q;\n  return t^;\n}\n")
def lastOwner (prog : SourceProgram) : Option (Bool × Bool × SPath) := do
  let b := builtOf given prog
  let o := outerOf b
  let pc ← readPoints b o []
  let f ← b.source.fns.find? fun f => f.name == "main"
  let pos ← (fnPositions f).getLast?
  let ns := scopeAt f pos
  let rp ← selectedReferent (pc.code.base.params.storage b.source) f pos (← ns.lookup "t")
  guard (some rp.root == ns.lookup "s")
  return (rp.run,rp.elements,rp.path)

#guard params.map descriptors == [RunSelector.segment,.all,.page 2048].map fun k =>
  some (true,[(k,k == RunSelector.page 2048,["duplicate","^"])])
#guard params.all fun p => typingRefusals p == [] && equations p == some [] && refused p == [] &&
  slicePaths p == some (List.replicate 3 ([],true)) && !wrongElement p
#guard elements.map runs == ["7","7","9"]
#guard elements.map lastOwner == List.replicate 3 (some (true,false,[.field "inner",.index "*"]))
#guard wrappers.map runs == ["1","1"]
#guard wrappers.map measuredOwner == List.replicate 2 (some (true,true,[.field "pages",.field "inner"]))

def protectedChain := (chain false).replace "  let c =" "  if 2_u64 <= b^.len {\n  let c =" ++
  "\n  } else {\n    return 0_u64;\n  }"
def guardedChains := vsel.map fun sel => variant sel protectedChain
#guard guardedChains.map runs == ["1","1","1","0"]
#guard guardedChains.map measuredOwner == List.replicate 4 (some (true,true,[.field "inner"]))
#guard guardedChains.all fun p => typingRefusals p == [] && (refused p).all fun r =>
  r.1 == "unformed step" && r.2.startsWith "let s = box_segments_filled"
#guard wrappers.map descriptors == [RunSelector.page 4096,.all].map fun k =>
  some (true,[(k,k == RunSelector.page 4096,["y","^",".","inner"])])
#guard (wrappers ++ elements).all fun p => typingRefusals p == []

-- Reading the page count on its own also encounters the body reader's existing limitation.
def pageCount := bundle ("fn inspect(s: &Paged<u16>, j: u64) -> result: u64 reads(s) {\n" ++
  "  if j < s^.pages.len {\n    return 1_u64;\n  } else {\n    return 0_u64;\n  }\n}\n\n" ++
  "fn main() -> result: unit pure {\n  return unit;\n}\n")
#guard typingRefusals pageCount == [] && (refused pageCount).map Prod.fst == ["unread body Kernel.ReadBodies.Unread.pages"]

-- Giving a recognized segment the old individual cell still rules out PlacesRead.
example {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {f : SourceFn} (hf : f ∈ src.fns) {x : SPos × Tree} (mem : x ∈ typedExprs f)
    {p : Tree} {d : DescriptorBorrow} (borrow : borrowedOutright x.2 = some p)
    (desc : descriptorBorrow? (prm.storage src) p = some d) (seg : d.selector = .segment)
    {sub : Subscript} (old : p.kids.getLast?.bind (prm.subscript src) = some sub) :
    ¬ PlacesRead src prm sp := by
  intro h
  obtain ⟨_,_,_,_,_,_,absent⟩ := Review2424Again.segment_places hf mem borrow desc seg h
  rw [absent] at old
  contradiction

def ordinary := bundle ("fn main() -> result: u64 pure {\n" ++ setup true ++
  "  let a = &s.inner[1_u64];\n  let b = &s.inner[0_u64..2_u64];\n  return b^.len;\n}\n")
#guard descriptors ordinary == some (true,[]) && typingRefusals ordinary == [] && runs ordinary == "2"
end Kernel.Review2424Third
