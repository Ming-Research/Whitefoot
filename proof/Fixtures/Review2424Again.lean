import Whitefoot.ReadProgram.DescriptorCells
import Fixtures.DescriptorPrograms
namespace Kernel.Review2424Again
open ReadProgram ReadProgram.Fixtures DescriptorPrograms
def setup (page : Bool) := if page then
    "  let s = box_paged_new::<u8>(capacity: 5_u64);\n  place_back(window: &s.inner, value: 8_u8);\n  place_back(window: &s.inner, value: 9_u8);\n"
  else
    "  let ns = array_filled::<u64, 3>(value: 2_u64);\n  set ns[1_u64] = 0_u64;\n  let s = box_segments_filled::<u8>(lengths: &ns[0_u64..3_u64], value: 7_u8);\n"
def variant (sel : String) (finish : String) (kind := "&[u8]") :=
  bundle ("fn size(x: " ++ kind ++ ") -> result: u64 reads(x) {\n  return x^.len;\n}\n\nfn main() -> result: u64 pure {\n" ++
    setup (sel.contains "pages") ++ finish.replace "$" ("&s.inner" ++ sel) ++ "\n}\n")
def vsel := ["[2_u64]",".all",".pages[0_u64]","[1_u64]"]
def via := "  let a = $;\n  let b = a;\n  let r = b;\n  return r^.len;"
def slice := "  let a = $;\n  let b = &a^[0_u64..1_u64];\n  let r = b;\n  return r^.len;"
def twice := "  let a = $;\n  let b = &a^[0_u64..1_u64];\n  let r = &b^[0_u64..1_u64];\n  return r^.len;"
def direct := "  return size(x: $);"
def variants := [via,direct].flatMap fun t => vsel.map fun sel => variant sel t
def cuts := [slice,twice].flatMap fun t => (vsel.take 3).map fun sel => variant sel t
def past := ["[3_u64]",".pages[1_u64]"].map fun sel => variant sel via


-- The row and the state agree on the descriptor and its element map.
-- The segment offset itself is never passed to an individual slot cell.
theorem segment_places {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {f : SourceFn} (hf : f ∈ src.fns) {x : SPos × Tree} (mem : x ∈ typedExprs f)
    {p : Tree} {d : DescriptorBorrow} (borrow : borrowedOutright x.2 = some p)
    (desc : descriptorBorrow? (prm.storage src) p = some d) (segment : d.selector = .segment)
    (reads : PlacesRead src prm sp) :
    ∃ t tc, sp.exprTy f x.1 (placeExpr d.base) = some t ∧ σ.rangeCells = some tc ∧
      tc.segmented t = true ∧ d.sub = tc.subscript t ∧ p.kids.getLast?.bind (prm.subscript src) = none := by
  obtain ⟨t,tc,base,cells,storage,plain,_⟩ := reads.descriptors f hf x mem p d borrow desc
  obtain ⟨c,hit,sub,kind⟩ := descriptor_cells desc
  cases hit.symm.trans storage
  rw [segment] at kind
  exact ⟨t,tc,base,cells,kind,sub,plain segment⟩

-- The unchanged individual-slot requirement still rejects this storage.
theorem no_slots {σ : StateSetting} {t : σ.Ty} {sub : Subscript}
    {w : Owned} (ok : σ.typed w t = true)
    (count : σ.measure t "len" w = some 3)
    (absent : σ.slot t w 0 = none) : ¬ SlotSelects σ t sub := by
  intro slots
  obtain ⟨n,_,_,len,_,_,each⟩ := slots w ok
  rw [count] at len
  have eq := Option.some.inj len
  obtain ⟨_,h,_⟩ := each 0 (by omega)
  rw [Int.natCast_zero, absent] at h
  cases h

def segmentAgreement (kind expr : String) (el : Ty) (w : Owned) : Bool := Id.run do
  let prog := bundle ("fn inspect(s: &Segments<" ++ kind ++ ">, i: u64) -> result: unit reads(s) {\n  if " ++ (if kind == "u64" then "i" else "2_u64") ++ " < s^.len {\n    let r = " ++ expr ++ ";\n  }\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")
  let b := builtOf given prog
  let o := outerOf b
  let some pc := readPoints b o [] | return false
  let prm := pc.code.base.params
  let I := chapterInput b o prm
  let σ := I.chapterSetting
  let sp := stateParams b o prm I
  let some f := b.source.fns.find? fun f => f.name != "main" | return false
  let some sig := sp.entry f | return false
  let ps : List (String × MT × Bool) := sig.params
  let t := Ty.prelude "Segments" [el]
  let ref := MT.ref (.one t)
  let target : Option MT := σ.referent ref
  let some (pos,e) := (typedExprs f).find? fun x => (borrowedOutright x.2).isSome | return false
  let some p := borrowedOutright e | return false
  let some ("s",true,[s]) := placeBase? f pos p | return false
  let [.leaf _, .node "atom" _, .leaf _] := s.kids | return false
  return typingRefusals prog == [] && refused prog == [] && equations prog == some [] && ps.contains ("s",ref,true) &&
    target == some (.owned t) && (typedExprs f).any (fun x => x.1 == pos && Tree.same x.2 (placeExpr p)) &&
    !pageStep σ (.owned t) s && !hasNode s.kids "range_tail" && (prm.subscript b.source s).isNone &&
    (descriptorBorrow? (prm.storage b.source) p).any (fun d => d.selector == .segment) &&
    descriptorsRead b o (selectedOf b) &&
    σ.typed w (.owned t) && σ.measure (.owned t) "len" w == some 3 && σ.slot (.owned t) w 0 == none

#guard segmentAgreement "u64" "&s^[i]" Ty.u64 DescriptorTests.segs
#guard segmentAgreement "u8" "&s^[2_u64]" Ty.u8 (L3.segmentsMake [2,0,2] (.int 8 false 7))
end Kernel.Review2424Again

namespace Kernel.Review2424Again
open ReadProgram ReadProgram.Fixtures DescriptorPrograms DescribeProof
open ChapterSettingCases (σ input)
def empty := L3.segmentsMake [0,0,0] (u64V 5)
def noPages := Owned.fullArray []
example : Covers σ (pastState seg 5) (pastArrival empty 5) := past_covered _ (by rfl)
example : Covers σ (pastState pg 0) (pastArrival noPages 0) := past_covered _ (by rfl)
example (laws : StateLaws σ) (d : DescriptorBorrow) (sel : d.selector = .segment) :
    DescriptorNamed d (⟨DescriptorTests.binding "owner",[]⟩, none)
      (descriptorActs "r" "owner" [] (MT.ref (.run false Ty.u64)) d.selector "i")
      "r" (pastState seg 5) (pastArrival empty 5) (fun _ => True) :=
  past_named laws (base := seg) (idx := 5) (w := empty) (n := 3) rfl (by decide +kernel) rfl
    (fun _ _ _ e => by cases e) rfl rfl (.inl ⟨sel,rfl,by decide,rfl,rfl⟩)
example (laws : StateLaws σ) (d : DescriptorBorrow) (sel : d.selector = .page 512) :
    DescriptorNamed d (⟨DescriptorTests.binding "owner",[]⟩, none)
      (descriptorActs "r" "owner" [] (MT.ref (.run false Ty.u64)) d.selector "i")
      "r" (pastState pg 0) (pastArrival noPages 0) (fun _ => True) :=
  past_named laws (base := pg) (idx := 0) (w := noPages) (n := 0) rfl (by decide +kernel) rfl
    (fun _ _ _ e => by cases e) rfl rfl (.inr ⟨sel,by decide,by decide,rfl⟩)
def refs := DescriptorPrograms.variants ++ [MT.ref (.one (Ty.prelude "Array" [Ty.u64] [.lit 1]))]
#guard [stateTest seg empty .segment 1 [], stateTest seg empty .all 0 [],
        stateTest pg (.fullArray [u64V 6]) (.page 512) 0 [0]].map (fun t => refs.map t) ==
        List.replicate 3 [true,false,false,false,false]
#guard (vsel.take 3).all fun sel => !(typingRefusals (variant sel direct "&[u64]")).isEmpty

def emptySlice (depth : Nat) := bundle (
  "fn inspect(s: &Segments<u64>) -> result: u64 reads(s) {\n  let a = &s^.all;\n" ++
  (if depth == 0 then "  let r = a;\n"
   else if depth == 1 then "  let r = &a^[0_u64..0_u64];\n"
   else "  let b = &a^[0_u64..0_u64];\n  let r = &b^[0_u64..0_u64];\n") ++
  "  return r^.len;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")
def slicePaths (prog : SourceProgram) (main := false) : Option (List (SPath × Bool)) := do
  let b := builtOf given prog
  let o := outerOf b
  let pc ← readPoints b o []
  let prm := pc.code.base.params
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  let f ← b.source.fns.find? fun f => (f.name == "main") == main
  let types := bindingTypes b.source prm sp f
  -- typedTrees lists the expression, its atom and the synthetic run.
  -- Count each distinct result once per statement.
  let paths := (typedExprs f).filterMap fun (pos,e) => do
    let _ ← borrowedRun e
    let [a] := e.kids | none
    let rd := DescribeProof.RootTypes.scopeReads prm sp b.source f pos
    let (acts,_) ← atomActs rd "use" 32 a
    let some (.formRange _ _ root path _ _ _) := acts.getLast? | none
    let ty ← if main then (types.lookup root).join else ((types.lookup "s").join.bind I.chapterSetting.referent)
    return (pos,path, (pathTy I.chapterSetting ty path).isSome)
  return paths.eraseDups.map Prod.snd
def nesting := [0,1,2].map fun i =>
  let prog := emptySlice i
  (typingRefusals prog, equations prog, slicePaths prog, refused prog)


#guard variants.map runs == ["2","4","2","0","2","4","2","0"]
#guard variants.all fun p => typingRefusals p == [] && equations p == some [] && replay p == some (List.replicate 10 true)
#guard (variants.take 4).map measuredOwner == List.replicate 4 (some (true,true,[.field "inner"]))
#guard past.all fun p => (runs p).contains "a run past the elements" && (refused p).any (fun x => x.1 == "state" && x.2.startsWith "let a =")
#guard cuts.map runs == List.replicate 6 "1"
#guard cuts.map measuredOwner == List.replicate 6 (some (true,true,[.field "inner"]))
#guard nesting.all fun x => x.1.isEmpty && x.2.1 == some [] && x.2.2.2.isEmpty
#guard slicePaths (emptySlice 2) == some [([],true),([],true)]

def emptyCuts := vsel.map fun sel => variant sel (twice.replace "1_u64" "0_u64")
#guard emptyCuts.map runs == List.replicate 4 "0"
#guard emptyCuts.map measuredOwner == List.replicate 4 (some (true,true,[.field "inner"]))
#guard (cuts.drop 3 ++ emptyCuts).all fun prog =>
  let paths := (slicePaths prog true).getD []
  (paths.filter fun x => x == ([.field "inner"],true)).length == 2
#guard (variants ++ cuts ++ emptyCuts ++ [controls]).all fun prog =>
  let b := builtOf given prog
  descriptorsRead b (outerOf b) (selectedOf b)
#guard (programs.map refused).map (·.map Prod.fst) == [["unformed step"],["unformed step"],[],["unformed step"],["unformed step"],[]]

def beforeBorrow := bundle ("fn main() -> result: u64 pure {\n" ++ setup false ++ "  return 0_u64;\n}\n")
#guard runs beforeBorrow == "0" && (refused beforeBorrow).map Prod.fst == ["unformed step"]

end Kernel.Review2424Again
