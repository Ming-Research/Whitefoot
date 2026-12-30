import Fixtures.ChapterSetting
import Fixtures.DescriptorBorrows
import Fixtures.ProgramStates
import Fixtures.ProgramRows
import Whitefoot.DescribeProof.Expressions.DescriptorCuts

namespace Kernel.Review2424
open ReadProgram ReadProgram.Fixtures
open DescriptorTests (binding store evaluate walk segs w)
open DescribeProof

def sample (kind expr : String) : SourceProgram := bundle
  ("fn inspect(s: &" ++ kind ++ "<u64>, i: u64) -> result: unit reads(s) {\n  let r = " ++ expr ++
   ";\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

def selectorCases := [("Segments","&s^[i]"), ("Segments","&s^.all"), ("Paged","&s^.pages[i]"),
                      ("Paged","&s^[i]"), ("Paged","&s^[0_u64..1_u64]")]

def inspect (z : String × String) (supply : Bool) : Option (String × Bool × String × String × String × Bool) := do
  let prog := sample z.1 z.2
  let b := builtOf given prog
  let o := outerOf b
  let f ← b.source.fns.find? fun f => f.name != "main"
  let (pos,e) ← (typedExprs f).find? fun x => (borrowedOutright x.2).isSome || (borrowedRun x.2).isSome
  let [.node "atom" [.node "borrow_expr" [op,p]]] := e.kids | none
  let a := Tree.node "atom" [.node "borrow_expr" [op,p]]
  let pc := readPoints b o []
  let raw := (pc.map fun x => x.code.base.params).getD (rowInputs b o (selectedOf b))
  let I := chapterInput b o raw
  let t := Ty.prelude z.1 [Ty.u64]
  let cell := I.cells.selectorCells t
  let prm := if supply then { raw with storage := fun _ q => if texts q == ["s","^"] then some cell else none } else raw
  let sp := stateParams b o prm I
  let rd : ActReads I.chapterSetting :=
    { names := scopeAt f pos, referent := referentAt f pos, place := referentPlaceAt f pos,
      litTy := sp.litTy, exprTy := sp.exprTy f pos, measure := measured? prm b.source,
      key := prm.key b.source, storage := prm.storage b.source, fixed := knownReference f }
  let s := store (if z.1 == "Segments" then segs else DescriptorTests.paged) 0
  let row : Row Unit := withAtom prm b.source ([],0) rd.names 32 a fun h =>
    .write (binding "r") h (.finish (.goto ()))
  let got := match execRow {} row s [] with
    | .ok st _ _ => match st.get? (binding "r") with
      | some (.ref ..) => "ref"
      | some (.range _ es _) => "range " ++ toString es.length
      | _ => "other"
    | _ => "stop"
  let act := match (atomActs rd "r" 32 a).bind fun x => x.1.getLast? with
    | some (.form ..) => "form"
    | some (.formRange ..) => "range"
    | _ => "other"
  let root := fun x => if x == "s" then some (MT.ref (.one t)) else some (.owned Ty.u64)
  let target : Option MT := (sp.exprTy f pos e).bind I.chapterSetting.referent
  let fixed : Option (Option MT) := fixedType prm sp b.source root (fun _ => some (.owned (.run false Ty.u64))) f pos (placeExpr p)
  let ty := if fixed == some none then "unread" else if fixed == some (some (.owned Ty.u64)) then "word"
    else if fixed == some (some (.owned (.run false Ty.u64))) then "contig" else "other"
  return ((if pc.isSome then "" else "raw ") ++ got, (rd.descriptorFor p).isSome, act, ty, if target == some (.owned (.run false Ty.u64)) then "contig" else "other",
    (typedExprs f).any fun x => x.1 == pos && texts x.2 == texts (placeExpr p))

def allResults := selectorCases.map fun z => (inspect z false, inspect z true)
#guard (selectorCases.map fun z => typingRefusals (sample z.1 z.2)) == [[],[],[],[],[]]
#guard (inspect ("Segments","&s^[i]") false).any fun x => x.1 == "ref"
#guard (inspect ("Segments","&s^.all") false).any fun x => x.1 == "stop"
#guard (inspect ("Paged","&s^.pages[i]") false).any fun x => x.1 == "stop"

-- Neither of the generated acts can witness FormStops at a covered valuation.
theorem no_site {σ : StateSetting} (st : State σ) (v : SValuation) (name root i : String)
    (p : SPath) (ty : σ.Ty) (sel : RunSelector) (act : Act σ)
    (mem : act ∈ descriptorActs name root p ty sel i) : ¬ SiteUndefined σ st v act := by
  simp only [descriptorActs, List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> cases sel <;>
    simp [SiteUndefined, Act.interval?, RunSelector.capture]

end Kernel.Review2424

namespace Kernel.Review2424
open ReadProgram ReadProgram.Fixtures

#guard allResults == [
  (some ("ref",false,"form","word","contig",true),some ("range 2",true,"range","word","contig",true)),
  (some ("stop",false,"form","unread","contig",true),some ("range 5",true,"range","unread","contig",true)),
  (some ("stop",false,"form","contig","contig",true),some ("range 6",true,"range","contig","contig",true)),
  (some ("ref",false,"form","word","other",true),some ("ref",false,"form","word","other",true)),
  (some ("range 1",false,"range","other","other",true),some ("range 1",false,"range","other","other",true))]

def program (sel : String) (isPage direct : Bool) := bundle (
  "fn size(x: &[u64]) -> result: u64 reads(x) {\n  return x^.len;\n}\n\n" ++
  "fn main() -> result: u64 pure {\n" ++
  (if isPage then
    "  let s = box_paged_new::<u64>(capacity: 2_u64);\n  place_back(window: &s.inner, value: 8_u64);\n"
   else
    "  let ns = array_filled::<u64, 2>(value: 3_u64);\n  let s = box_segments_filled::<u64>(lengths: &ns[0_u64..2_u64], value: 7_u64);\n") ++
  (if direct then "  return size(x: &s.inner" ++ sel ++ ");\n"
   else "  let r = &s.inner" ++ sel ++ ";\n  return r^.len;\n") ++ "}\n")

def programs := [false,true].flatMap fun direct =>
  [program "[1_u64]" false direct, program ".all" false direct, program ".pages[0_u64]" true direct]

def supplied (prog : SourceProgram) (kind : String) : String := Id.run do
  let b := builtOf given prog
  let o := outerOf b
  let base := rowInputs b o (selectedOf b)
  let tc := b.relationInput.cells
  let env : Env := { inputs := { hostOutcome := fun _ _ => .owned .unit } }
  let prm := { base with
               displaced := fun _ _ _ => some (.held fun _ => []),
               storage := fun _ q => if texts q == ["s",".","inner"] then some (tc.selectorCells (Ty.prelude kind [Ty.u64])) else none }
  let some c := Prelude.LinkedCode.ofSource b.inv env.inputs prm b.source posInfo (o.apps.map (·.1)) (o.names b) | return "no link"
  return match Kernel.run c env 4000 with
  | .ended [.owned (.int _ _ n)] _ => toString n
  | .stopped ss _ => s!"stopped {reprStr ss}"
  | _ => "other"

def results := programs.map fun prog =>
  (typingRefusals prog, runs prog, supplied prog (if (functionText prog "main").any (·.contains "pages") then "Paged" else "Segments"))
#guard results.map (fun x => (x.1.isEmpty, x.2.1.startsWith "stopped",x.2.2)) ==
  (["3","6","1","3","6","1"].map fun v => (true,true,v))
end Kernel.Review2424

namespace Kernel.Review2424
open ReadProgram ReadProgram.Fixtures DescribeProof
local instance : DecidableEq Ty := Ty.decEq

theorem missing_not_named {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop}
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    (covered : ∃ v, prior v ∧ CoversUnder σ st a v) (name root i : String) (p : SPath) (ty : σ.Ty)
    (d : DescriptorBorrow) (q : KeyedPlace)
    (formed : st.actsFormed (descriptorActs name root p ty d.selector i) = true) :
    ¬ DescriptorNamed d (q, none) (descriptorActs name root p ty d.selector i) name st a prior := by
  intro bad
  change FormStops st _ a prior at bad
  obtain ⟨pre, one, post, b, out, eq, taken, site⟩ := bad
  have mem : one ∈ descriptorActs name root p ty d.selector i := by rw [eq]; simp
  rw [eq, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨_,v,h,cov⟩ := FormsProof.acts_covered laws taken wf formed.1 covered
  exact no_site _ _ _ _ _ _ _ _ _ mem (site v h cov)

def typedWalk (z : String × String) : Option (List String × String × String) := do
  let prog := sample z.1 z.2
  let b := builtOf given prog
  let o := outerOf b
  let f ← b.source.fns.find? fun f => f.name != "main"
  let (pos,e) ← (typedExprs f).find? fun x => (borrowedOutright x.2).isSome || (borrowedRun x.2).isSome
  let [a] := e.kids | none
  let pc ← readPoints b o []
  let raw := pc.code.base.params
  let I := chapterInput b o raw
  let some part ← pc.bodies.parts.lookup f.name | none
  let evs : List (Ev Ty) := part.body.nodes.flatMap (·.evs)
  let c : Ctx Ty := { tc := I.cells, body := part.body, pr := fun _ _ => false, node := 0 }
  let path ← evs.findSome? fun
    | .formRef _ path => some path
    | .formRange _ base lo hi => (part.body.placeTy I.cells base).map fun t => base.extend [.range t lo hi]
    | _ => none
  let tape := tapeOf c (fun _ => none) (resolveAccesses oneRead c (entryState part.body) path)
  let types : SourceTypes Ty := { literal := fun _ => some Ty.u64, truth := Ty.bool, row := fun _ _ _ => none,
                                  construction := fun _ => none, runs := fun _ _ => none }
  let cell := I.cells.selectorCells (Ty.prelude z.1 [Ty.u64])
  let new := {raw with storage := fun _ q => if texts q == ["s","^"] then some cell else none}
  let walkOne := fun prm => match StateT.run (Walk.atom types I.cells prm b.source (scopeAt f pos) 32 a) tape with
    | .ok (.run false, []) => "run"
    | .ok (.ref, []) => "ref"
    | .ok _ => "leftover"
    | _ => "error"
  return (tape.map (fun | some .ref => "ref" | some (.value t) => t.text | _ => "?"),walkOne raw,walkOne new)

#guard selectorCases.map typedWalk == [
  some (["ref","u64","?"],"leftover","run"), some (["ref","u64"],"error","run"),
  some (["ref","u64","u64"],"error","run"), some (["ref","u64"],"ref","ref"), some (["ref"],"run","run")]
end Kernel.Review2424

namespace Kernel.Review2424
open ReadProgram ReadProgram.Fixtures

-- The parameter place and its borrow must agree for any TypesRead.
theorem parameter_match {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (types : TypesRead src prm sp) {f : SourceFn} (hf : f ∈ src.fns) {sig : EntrySig σ} (he : sp.entry f = some sig)
    {b : String} {ty : σ.Ty} {byRef : Bool} (hb : (b, ty, byRef) ∈ sig.params) {pos : SPos} {ks : List Tree}
    (hx : (pos, placeExpr (.node "place" ks)) ∈ typedExprs f) (hm : measured? prm src (.node "place" ks) = none)
    (he' : entriesBorrow? (prm.key src) (.node "place" ks) = none) {held : Bool} {path : SPath}
    (hp : placeParts f pos (.node "place" ks) = some (b, held, path))
    (plain : ∀ t, startTy (some ty) held = some t → MeetsNoPage σ t path)
    {e : Tree} {bt : σ.Ty} (mem : (pos,e) ∈ typedExprs f) (bor : borrowedOutright e = some (.node "place" ks))
    (typed : sp.exprTy f pos e = some bt) :
    ∃ t, (startTy (some ty) held).bind (fun t => pathTy σ t path) = some t ∧ σ.referent bt = some t := by
  obtain ⟨t,h,place⟩ := types.parameter_place_plain hf he hb hx hm he' hp plain
  obtain ⟨u,ref,place'⟩ := types.borrows f hf _ mem _ _ bor typed
  exact ⟨t,h,ref.trans (place'.symm.trans place)⟩

def conflict (expr : String) : Bool := Id.run do
  let b := builtOf given (sample "Segments" expr)
  let o := outerOf b
  let some f := b.source.fns.find? fun f => f.name != "main" | return false
  let some (pos,e) := (typedExprs f).find? fun x => (borrowedOutright x.2).isSome | return false
  let some p := borrowedOutright e | return false
  let some pc := readPoints b o [] | return false
  let raw := pc.code.base.params
  let I := chapterInput b o raw
  let tc := I.cells
  let t := Ty.prelude "Segments" [Ty.u64]
  let prm := {raw with storage := fun _ q => if texts q == ["s","^"] then some (tc.selectorCells t) else none}
  let sp := stateParams b o prm I
  let some sig := sp.entry f | return false
  let some ("s",true,path) := placeParts f pos p | return false
  let some bt := sp.exprTy f pos e | return false
  let target : Option MT := I.chapterSetting.referent bt
  let actual : Option MT := pathTy I.chapterSetting (.owned t) path
  let some step := path.head? | return false
  let ps : List (String × MT × Bool) := sig.params
  let reached : Option MT := reachTy I.chapterSetting (.owned t) step
  let root : Option MT := startTy (σ := I.chapterSetting) (some (.ref (.one t) : MT)) true
  return root == some (.owned t) && ps.contains ("s",.ref (.one t),true) && p.prod == "place" &&
    (typedExprs f).any (fun x => x.1 == pos && Tree.same x.2 (placeExpr p)) &&
    (measured? prm b.source p).isNone && (entriesBorrow? (prm.key b.source) p).isNone &&
    path.length == 1 && !selectsPage I.chapterSetting (.owned t) step && reached == actual &&
    target == some (.owned (.run false Ty.u64)) && target != actual

#guard conflict "&s^[i]"
#guard conflict "&s^.all"
end Kernel.Review2424

namespace Kernel.Review2424
open DescriptorTests (store binding segs)
open ChapterSettingCases (input)

-- The selector mode versus the reference type in a state with real chapter cells.
def stateTest (base : Ty) (v : Owned) (sel : RunSelector) (index : Nat) (slots : List Nat)
    (reference : MT) : Bool :=
  let σ := input.chapterSetting
  let p := binding "owner"
  let st : State σ :=
   { roots := [("owner","v")],
     nodes := [⟨"v",.ver .base,.owned base⟩,⟨"i",.val .own,.owned Ty.u64⟩] }
  let acts := descriptorActs (σ := σ) "r" "owner" [] reference sel "i"
  let place := fun x : String => if x == "owner" then some p else none
  let a : ArrivalAt σ :=
   { store := store v index, entry := store v index, place,
     took := fun _ => none, history := ([] : ValidityDigest) }
  let h := Held.range p.run (slots.map fun j => p.below (Layout.slotPath j)) []
  let val : SValuation :=
   { base := fun _ => some v, place, took := a.took,
     own := fun x => ([("r",h),("i",.owned (u64V index)),("r extent",.owned (u64V slots.length))] :
      List (String × Held)).lookup x}
  let cut := st.applyAll (acts.take 1)
  st.WellFormed && σ.typed v (.owned base) && st.actsFormed acts &&
    rangeAt σ cut val a "r" "owner" [] reference (sel.capture "i") (.name "r extent")

def seg := Ty.prelude "Segments" [Ty.u64]
def pg := Ty.prelude "Paged" [Ty.u64]
def pageValue := Owned.fullArray [u64V 3,u64V 4]
def variants := [MT.ref (.run false Ty.u64),.ref (.run true Ty.u64),.ref (.one pg),.ref (.run false Ty.u8)]
def stateResults := [stateTest seg segs .segment 2 [2,3,4], stateTest seg segs .all 0 [0,1,2,3,4],
  stateTest pg pageValue (.page 512) 0 [0,1]].map fun t => variants.map t
#guard stateResults == List.replicate 3 [true,true,true,false]
end Kernel.Review2424

namespace Kernel.Review2424
open ReadProgram ReadProgram.Fixtures
def reused (z : String × String) : Option (Bool × Bool × SPath) := do
  let prog := bundle ("fn inspect(s: &" ++ z.1 ++ "<u64>, i: u64) -> result: u64 reads(s) {\n  let r = " ++ z.2 ++ ";\n  return r^[0_u64];\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")
  let b := builtOf given prog
  let f ← b.source.fns.find? fun f => f.name != "main"
  let (pos,p) ← (typedExprs f).findSome? fun (pos,e) => match e.kids with
    | [.node "atom" [p]] => if texts p == ["r","^","[","0_u64","]"] then some (pos,p) else none
    | _ => none
  let rd := { DescriptorTests.rd with names := scopeAt f pos, referent := referentAt f pos, place := referentPlaceAt f pos, storage := DescriptorTests.storage (z.1 == "Segments") }
  let (_, at_) ← placeActs rd "use" 32 p
  guard (at_.root.isNone && at_.through.isSome)
  let rp ← at_.referent
  return (rp.run,rp.elements,rp.path)
def reuseCases := selectorCases.take 3 ++ selectorCases.drop 4
end Kernel.Review2424

namespace Kernel.Review2424
open DescriptorTests
#guard reuseCases.map reused == [
  some (false,false,[.index "*"]), some (false,false,[.field "all"]),
  some (false,false,[.field "pages",.index "*"]), some (true,true,[])]

def nonSelector (expr : String) (tape : Tape MT) : Bool := Id.run do
  let some a := parsed "Record" expr | return false
  let c : SelectorCells := ⟨false,0,sub⟩
  let beforeP := {params with step := fun _ _ => some 1}
  let afterP := {beforeP with storage := fun _ _ => some c}
  let beforeA := atomActs rd "r" 32 a
  let afterA := atomActs {rd with storage := fun _ => some c} "r" 32 a
  let isForm := fun x : Option (List (Act PageSelectors.setting) × String) =>
    (x.bind fun y => y.1.getLast?).any fun | .form .. => true | _ => false
  let s := store paged 1
  return (evaluate beforeP s a).isSome && evaluate beforeP s a == evaluate afterP s a &&
    isForm beforeA && isForm afterA && DescriptorTests.walk beforeP a tape == some .ref && DescriptorTests.walk afterP a tape == some .ref

#guard nonSelector "&s^.all" [some .ref]
#guard nonSelector "&s^.pages[i]" [some .ref,w]
end Kernel.Review2424

namespace Kernel.Review2424
open ReadProgram ReadProgram.Fixtures
def controls := bundle
  ("struct Record {\n  all: u64;\n  pages: Array<u64, 2>;\n}\n\n" ++
   "fn main() -> result: u64 pure {\n  let a = array_filled::<u64, 2>(value: 8_u64);\n" ++
   "  let s = Record(all: 5_u64, pages: a);\n  let u = &s.all;\n  let v = &s.pages[1_u64];\n" ++
   "  let w = &s.pages[0_u64..2_u64];\n  let n = u^ +wrap v^;\n  return n +wrap w^.len;\n}\n")
#guard typingRefusals controls == []
#guard runs controls == "15"
#guard (builtOf given controls).relationInput.cells.pageSize pg == 512
#guard (results.map fun x => x.2.1.contains "a length of a value that is no range reference") ==
  [true,false,false,true,false,false]
#guard (results.map fun x => x.2.1.contains "a field place waits for part L4") ==
  [false,true,true,false,true,true]
end Kernel.Review2424
