import Whitefoot.DescribeProof.Expressions.PlaceViews
import Whitefoot.StateTypesProof
import Whitefoot.DescribeProof.RootTypes.Slots
import Whitefoot.DescriptorFormation
import Fixtures.ChapterSetting
import Fixtures.DescriptorBorrows
import Fixtures.ProgramStates
import Fixtures.ProgramRows
import Whitefoot.DescribeProof.Expressions.DescriptorCase

namespace Kernel.DescriptorPrograms
open ReadProgram ReadProgram.Fixtures
open DescriptorTests (binding store evaluate walk segs w)
open DescribeProof

def sample (kind expr : String) : SourceProgram := bundle
  ("fn inspect(s: &" ++ kind ++ "<u64>, i: u64) -> result: unit reads(s) {\n  let r = " ++ expr ++
   ";\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

def selectorCases := [("Segments","&s^[i]"), ("Segments","&s^.all"), ("Paged","&s^.pages[i]"),
                      ("Paged","&s^[i]"), ("Paged","&s^[0_u64..1_u64]")]

def inspect (z : String × String)  : Option (String × Bool × String × String × String × Bool) := do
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
  let prm := raw
  let sp := stateParams b o prm I
  let rd := DescribeProof.RootTypes.scopeReads prm sp b.source f pos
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

def allResults := selectorCases.map inspect
#guard (selectorCases.map fun z => typingRefusals (sample z.1 z.2)) == [[],[],[],[],[]]
-- All segments have no offset to exceed their count.
theorem all_no_site {σ : StateSetting} (st : State σ) (v : SValuation) (name root i : String)
    (p : SPath) (ty : σ.Ty) (act : Act σ)
    (mem : act ∈ descriptorActs name root p ty .all i) : ¬ SiteUndefined σ st v act := by
  simp only [descriptorActs, List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;>
    simp [SiteUndefined, PastDescriptor, Act.interval?, RunSelector.capture]

end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
open ReadProgram ReadProgram.Fixtures

#guard allResults == [
  some ("range 2",true,"range","word","contig",true),
  some ("range 5",true,"range","word","contig",true),
  some ("range 6",true,"range","contig","contig",true),
  some ("ref",false,"form","word","other",true),
  some ("range 1",false,"range","other","other",true)]

def programWith (param sel : String) (isPage direct : Bool) := bundle (
  "fn size(x: " ++ param ++ ") -> result: u64 reads(x) {\n  return x^.len;\n}\n\n" ++
  "fn main() -> result: u64 pure {\n" ++
  (if isPage then
    "  let s = box_paged_new::<u64>(capacity: 2_u64);\n  place_back(window: &s.inner, value: 8_u64);\n"
   else
    "  let ns = array_filled::<u64, 2>(value: 3_u64);\n  let s = box_segments_filled::<u64>(lengths: &ns[0_u64..2_u64], value: 7_u64);\n") ++
  (if direct then "  return size(x: &s.inner" ++ sel ++ ");\n"
   else "  let r = &s.inner" ++ sel ++ ";\n  return r^.len;\n") ++ "}\n")

def program := programWith "&[u64]"

def programs := [false,true].flatMap fun direct =>
  [program "[1_u64]" false direct, program ".all" false direct, program ".pages[0_u64]" true direct]

#guard programs.map typingRefusals == [[],[],[],[],[],[]]
#guard ["&[u8]", "&Paged<u64>"].all fun param =>
  [programWith param "[1_u64]" false true, programWith param ".all" false true,
    programWith param ".pages[0_u64]" true true].all fun p =>
      !(typingRefusals p).isEmpty && typingRefusals p != ["no bound unit"]
#guard programs.map runs == ["3","6","1","3","6","1"]
end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
open ReadProgram ReadProgram.Fixtures DescribeProof
local instance : DecidableEq Ty := Ty.decEq

theorem all_missing_not_named {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop}
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    (covered : ∃ v, prior v ∧ CoversUnder σ st a v) (name root i : String) (p : SPath) (ty : σ.Ty)
    (d : DescriptorBorrow) (all : d.selector = .all) (q : KeyedPlace)
    (formed : st.actsFormed (descriptorActs name root p ty d.selector i) = true) :
    ¬ DescriptorNamed d (q, none) (descriptorActs name root p ty d.selector i) name st a prior := by
  intro bad
  change FormStops st _ a prior at bad
  obtain ⟨pre, one, post, b, out, eq, taken, site⟩ := bad
  have mem : one ∈ descriptorActs name root p ty d.selector i := by rw [eq]; simp
  rw [eq, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨_,v,h,cov⟩ := FormsProof.acts_covered laws taken wf formed.1 covered
  rw [all] at mem
  exact all_no_site _ _ _ _ _ _ _ _ mem (site v h cov)

def typedWalk (z : String × String) : Option (List String × String) := do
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
  let walkOne := fun prm => match Walk.run (Walk.atom types I.cells prm b.source (scopeAt f pos) 32 a) tape with
    | .ok (.run false, []) => "run"
    | .ok (.ref, []) => "ref"
    | .ok _ => "leftover"
    | _ => "error"
  return (tape.map (fun | some .ref => "ref" | some (.value t) => t.text | _ => "?"),walkOne raw)

#guard selectorCases.map typedWalk == [
  some (["ref","u64","?"],"run"), some (["ref","u64"],"run"),
  some (["ref","u64","u64"],"run"), some (["ref","u64"],"ref"), some (["ref"],"run")]
end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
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
    (single : descriptorBorrow? (prm.storage src) (.node "place" ks) = none)
    (typed : sp.exprTy f pos e = some bt) :
    ∃ t, (startTy (some ty) held).bind (fun t => pathTy σ t path) = some t ∧ σ.referent bt = some t := by
  obtain ⟨t,h,place⟩ := types.parameter_place_plain hf he hb hx hm he' hp plain
  obtain ⟨u,ref,place'⟩ := types.borrows f hf _ mem _ _ bor typed
  unfold BorrowTarget at place'
  rw [single] at place'
  exact ⟨t,h,ref.trans (place'.symm.trans place)⟩

-- Compare the source referent, its element and the storage projection.
def agree (z : String × String) : Bool := Id.run do
  let b := builtOf given (sample z.1 z.2)
  let o := outerOf b
  let some f := b.source.fns.find? fun f => f.name != "main" | return false
  let some (pos,e) := (typedExprs f).find? fun x => (borrowedOutright x.2).isSome | return false
  let some p := borrowedOutright e | return false
  let some pc := readPoints b o [] | return false
  let prm := pc.code.base.params
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  let some sig := sp.entry f | return false
  let ps : List (String × MT × Bool) := sig.params
  let some ("s",true,_) := placeParts f pos p | return false
  let some d := descriptorBorrow? (prm.storage b.source) p | return false
  let some bt := sp.exprTy f pos e | return false
  let some target := I.chapterSetting.referent bt | return false
  let root := fun x => (ps.find? (·.1 == x)).map (·.2.1)
  let pages := fun _ => some (MT.owned (.run false Ty.u64))
  let fixed : Option (Option MT) := fixedType prm sp b.source root pages f pos (placeExpr p)
  let stored : Option MT := sp.exprTy f pos (placeExpr p)
  let el : Option MT := I.chapterSetting.element target
  let view : MT := target
  return contiguousTarget I.chapterSetting target && view == .owned (.run false Ty.u64) &&
    el == some (.owned Ty.u64) && fixed == some stored &&
    stored == (match d.selector with | .page _ => some view | _ => el)

#guard (selectorCases.take 3).all agree
end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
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
  let h := Held.range (p.run.advance (slots.headD 0)) (slots.map fun j => p.below (Layout.slotPath j)) []
  let val : SValuation :=
   { base := fun _ => some v, place, took := a.took,
     own := fun x => ([("r",h),("i",.owned (u64V index)),("r extent",.owned (u64V slots.length))] :
      List (String × Held)).lookup x}
  let cut := st.applyAll (acts.take 1)
  st.WellFormed && σ.typed v (.owned base) && st.actsFormed acts &&
    DescriptorFormation.descriptorAt σ cut val a "r" "owner" [] reference sel "i" (.name "r extent")

def seg := Ty.prelude "Segments" [Ty.u64]
def pg := Ty.prelude "Paged" [Ty.u64]
def pageValue := Owned.fullArray [u64V 3,u64V 4]
def variants := [MT.ref (.run false Ty.u64),.ref (.run true Ty.u64),.ref (.one pg),.ref (.run false Ty.u8)]
def stateResults := [stateTest seg segs .segment 2 [2,3,4], stateTest seg segs .all 0 [0,1,2,3,4],
  stateTest pg pageValue (.page 512) 0 [0,1]].map fun t => variants.map t
#guard stateResults == List.replicate 3 [true,false,false,false]
end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
open ReadProgram ReadProgram.Fixtures
def reusedThrough (copy : Bool) (z : String × String) : Option (Bool × Bool × SPath) := do
  let value := if copy then "let original = " ++ z.2 ++ ";\n  let r = original" else "let r = " ++ z.2
  let prog := bundle ("fn inspect(s: &" ++ z.1 ++ "<u64>, i: u64) -> result: u64 reads(s) {\n  " ++
    value ++ ";\n  return r^[0_u64];\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")
  let b := builtOf given prog
  let f ← b.source.fns.find? fun f => f.name != "main"
  let (pos,p) ← (typedExprs f).findSome? fun (pos,e) => match e.kids with
    | [.node "atom" [p]] => if texts p == ["r","^","[","0_u64","]"] then some (pos,p) else none
    | _ => none
  let o := outerOf b
  let pc ← readPoints b o []
  let prm := pc.code.base.params
  let sp := stateParams b o prm (chapterInput b o prm)
  let rd := DescribeProof.RootTypes.scopeReads prm sp b.source f pos
  let (_, at_) ← placeActs rd "use" 32 p
  guard (at_.root.isNone && at_.through.isSome)
  let rp ← at_.referent
  return (rp.run,rp.elements,rp.path)
def reuseCases := selectorCases.take 3 ++ selectorCases.drop 4
end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
open DescriptorTests
#guard reuseCases.map (reusedThrough false) == List.replicate 4 (some (true,true,[]))
#guard reuseCases.map (reusedThrough true) == List.replicate 4 (some (true,true,[]))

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
end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
open ReadProgram ReadProgram.Fixtures
def controls := bundle
  ("struct Record {\n  all: u64;\n  pages: Array<u64, 2>;\n}\n\n" ++
   "fn main() -> result: u64 pure {\n  let a = array_filled::<u64, 2>(value: 8_u64);\n" ++
   "  let s = Record(all: 5_u64, pages: a);\n  let u = &s.all;\n  let v = &s.pages[1_u64];\n" ++
   "  let w = &s.pages[0_u64..2_u64];\n  let n = u^ +wrap v^;\n  return n +wrap w^.len;\n}\n")
#guard typingRefusals controls == []
#guard runs controls == "15"
#guard (builtOf given controls).relationInput.cells.pageSize pg == 512
end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms

open DescriptorTests (store binding segs sub)
open ChapterSettingCases (input σ)
open DescribeProof

def pastState (base : Ty) (idx : Nat) : State σ :=
  { roots := [("owner","v")]
    nodes := [⟨"v",.ver .base,.owned base⟩,⟨"i",.val (.lit (u64V idx)),.owned Ty.u64⟩] }

def pastArrival (w : Owned) (idx : Nat) : ArrivalAt σ :=
  { store := store w idx, entry := store w idx,
    place := fun x => if x == "owner" then some (binding "owner") else none
    took := fun _ => none, history := ([] : ValidityDigest) }

theorem past_covered {w : Owned} {base : Ty} (idx : Nat)
    (ok : typedHeld σ (.owned w) (.owned base) = true) :
    Covers σ (pastState base idx) (pastArrival w idx) := by
  let a := pastArrival w idx
  refine ⟨{base := fun _ => some w, own := fun _ => none, place := a.place, took := a.took},
    rfl, rfl, (fun _ h => by cases h), ?_, (fun _ h => by cases h)⟩
  intro r mem
  cases List.mem_singleton.mp mem
  refine ⟨binding "owner", rfl, rfl, ?_, ?_⟩
  · intro h ty stored type
    have stored : some (Held.owned w) = some h := stored
    have type : some (MT.owned base) = some ty := type
    cases stored; cases type; exact ok
  · intro absent
    cases absent

private theorem length_view {ρ : StateSetting} {st view : State ρ} {ty : ρ.Ty} {t : Term}
    (whole : st.projectionOf "owner" = none)
    (measured : st.bindMeasured ⟨.root "owner",[]⟩ "len" = some (view,t,ty))
    (has : ρ.hasMeasure ty "len" = true) :
    ∃ len, st.lengthAt ⟨.root "owner",[]⟩ = some (view,len) ∧
      (fixedLen ρ ty t = some len ∨ len = .measure t "len") := by
  cases e : fixedLen ρ ty t with
  | some n => exact ⟨n, by simp [State.lengthAt,whole,measured,e], .inl rfl⟩
  | none => exact ⟨_, by simp [State.lengthAt,whole,measured,e,has], .inr rfl⟩

-- The first missing selector now has evidence even at a covered input.
set_option maxHeartbeats 1200000 in
theorem past_named (laws : StateLaws σ) {base : Ty} {w : Owned} {idx n : Nat} {d : DescriptorBorrow}
    (well : (pastState base idx).WellFormed = true)
    (first : (Act.own "r extent" (σ.int 64 false)).formedIn (pastState base idx) = true)
    (typed : σ.typed w (.owned base) = true) (agg : ∀ b s j, w ≠ .int b s j)
    (len : w.at? [Layout.len] = some (.int 64 false n))
    (offset : typedHeld σ (.owned (u64V idx)) (.owned Ty.u64) = true)
    (past : (d.selector = .segment ∧ input.cells.segmented base = true ∧ n ≤ idx ∧
      σ.measure (.owned base) "len" w = some n ∧ σ.hasMeasure (.owned base) "len" = true) ∨
      (d.selector = .page 512 ∧ 0 < input.cells.pageSize base ∧ n ≤ idx * input.cells.pageSize base ∧
      σ.measure (.owned base) MeasureCell.pageCount.name w = some idx)) :
    DescriptorNamed d (⟨binding "owner",[]⟩, none)
      (descriptorActs "r" "owner" [] (MT.ref (.run false Ty.u64)) d.selector "i")
      "r" (pastState base idx) (pastArrival w idx) (fun _ => True) := by
  let st := (pastState base idx).perform (.own "r extent" (σ.int 64 false))
  have wf : st.WellFormed = true := (StateProof.ValueActs.perform_wf transfersExtend laws well first).2
  refine descriptor_stops (FormsProof.taken_own first (h := .owned (u64V 0)) (by rfl) _ _) ?_
  intro v _ cov
  obtain ⟨p, place, agree⟩ := cov.2.2.2.1 ("owner","v") List.mem_cons_self
  have place : some (binding "owner") = some p := place
  cases place
  have off : OperandHolds σ st v "i" (.owned (u64V idx)) := by
    refine ⟨?_,.owned Ty.u64,rfl,offset⟩
    have inRange := (Bool.and_eq_true_iff.mp offset).1
    change Option.filter (fun h => inTypeRange σ h (.owned Ty.u64)) (some (.owned (u64V idx))) = _
    simp [inRange]
  refine ⟨input.cells.overModes, "v", MT.owned base, w, n, "i", idx, rfl, rfl, rfl, ?_, len, off, ?_, ?_⟩
  · exact agree.1.symm
  · intro a covered
    have here : v.place "owner" = some (binding "owner") := by rw [cov.2.1]; rfl
    obtain ⟨p',at_,ag⟩ := covered.2.2.2.1 ("owner","v") List.mem_cons_self
    have same : some (binding "owner") = some p' := here.symm.trans (covered.2.1 ▸ at_)
    cases same
    have got : a.store.get? (binding "owner") = some (.owned w) := ag.1.trans agree.1.symm
    let q : PlaceAt := {root := some "owner", path := []}
    have based := FormsProof.based_root laws wf (fun _ _ _ _ h => by cases h) covered
      (q := q) (root := "owner") rfl (fun x fresh => by
        simp only [Act.formedIn, fresh]
        rfl) got
      ⟨(fun r eq => by cases eq; unfold placeUnder placeAtPath; rw [here]; rfl), fun h => by cases h⟩
      ⟨(fun r eq => by cases eq; intro _ h; cases h), fun h => by cases h⟩ (ty := .owned base) rfl
    obtain ⟨S,z,y,well',cov',content,type,keep,read⟩ := based
    have measured : ∀ m, st.bindMeasured ⟨.root "owner",[]⟩ m =
        some ((S.bindOperand "the base" "the base's version" y).1,
          (S.bindOperand "the base" "the base's version" y).2, .owned base) := fun _ => read
    rcases past with ⟨sel,_,le,measure,has⟩ | ⟨sel,_,_,measure⟩
    · refine ⟨S,z,y,w,.owned base,n,well',cov',content,type,typed,agg,keep _ _ off,by omega,?_⟩
      rw [sel]
      refine ⟨measure,?_⟩
      have whole : st.projectionOf "owner" = none := by rfl
      exact length_view whole (measured _) has
    · refine ⟨S,z,y,w,.owned base,idx,well',cov',content,type,typed,agg,keep _ _ off,Int.le_refl _,?_⟩
      rw [sel]
      exact ⟨measure,measured _⟩
  · rcases past with ⟨sel,seg,le,_⟩ | ⟨sel,page,le,_⟩
    · exact .inl ⟨by rw [sel]; rfl,seg,le⟩
    · exact .inr ⟨by rw [sel]; rfl,page,le⟩

example : Covers σ (pastState seg 3) (pastArrival segs 3) := past_covered _ (by rfl)
example : Covers σ (pastState pg 1) (pastArrival pageValue 1) := past_covered _ (by rfl)

example (laws : StateLaws σ) (d : DescriptorBorrow) (sel : d.selector = .segment) :
    DescriptorNamed d (⟨binding "owner",[]⟩, none)
      (descriptorActs "r" "owner" [] (MT.ref (.run false Ty.u64)) d.selector "i")
      "r" (pastState seg 3) (pastArrival segs 3) (fun _ => True) :=
  past_named laws (base := seg) (idx := 3) (w := segs) (n := 3) rfl (by decide +kernel) rfl (fun _ _ _ e => by cases e) rfl rfl (.inl ⟨sel,rfl,by decide,rfl,rfl⟩)

example (laws : StateLaws σ) (d : DescriptorBorrow) (sel : d.selector = .page 512) :
    DescriptorNamed d (⟨binding "owner",[]⟩, none)
      (descriptorActs "r" "owner" [] (MT.ref (.run false Ty.u64)) d.selector "i")
      "r" (pastState pg 1) (pastArrival pageValue 1) (fun _ => True) :=
  past_named laws (base := pg) (idx := 1) (w := pageValue) (n := 2) rfl (by decide +kernel) rfl (fun _ _ _ e => by cases e) rfl rfl (.inr ⟨sel,by decide,by decide,rfl⟩)

end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
open ReadProgram ReadProgram.Fixtures

/-- Reconstruct the binding map from the entry and the types of the
initializers. Check every equation, including synthetic place reads. -/
def equations (prog : SourceProgram) : Option (List (String × String)) := do
  let b := builtOf given prog
  let o := outerOf b
  let pc ← readPoints b o []
  let prm := pc.code.base.params
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  let page := fun (t : MT) => match t with
    | .owned base => if I.cells.pageSize base == 0 then none else
        (I.cells.elem base).map fun el => MT.owned (.run false el)
    | _ => none
  let render : Option MT → String
    | some (.owned t) => t.text
    | some (.ref (.one t)) => "&" ++ t.text
    | some (.ref (.run _ t)) => "&[]" ++ t.text
    | some (.unread _) => "unread"
    | none => "?"
  return b.source.fns.flatMap fun f =>
    let root := fun x => ((bindingTypes b.source prm sp f).lookup x).join
    let pairs : List (Option MT × Option MT) := typeEquations prm sp b.source f root page
    letI : DecidableEq I.chapterSetting.Ty := inferInstanceAs (DecidableEq MT)
    let bad := pairs.filterMap fun (l,r) => if l.isSome && decide (l = r) then none else some (render l, render r)
    if (typedExprs f).all (borrowRead prm b.source sp f) then bad else ("borrow",f.name) :: bad

#guard ((selectorCases.take 3).map fun z => equations (sample z.1 z.2)) == List.replicate 3 (some [])
#guard programs.map equations == List.replicate 6 (some [])

end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
open ReadProgram ReadProgram.Fixtures DescribeProof

/-- Follow every read in this row to the returned value, rejecting
a missing read or a different kind of effect. -/
def returning (s : Store) : Row Held → Bool
  | .read p k => match s.get? p with
    | some x => returning s (k x)
    | none => false
  | .finish (.goto _) => true
  | _ => false

/-- Replay uses the actual row evaluator at one store. The acts must
be formed, the reads leave the same arrival, and each root is live. -/
def replayWalking (σ : StateSetting) (act : ActId) : Walking σ Held act True where
  Ends := fun s W e => Walks {} s W e
  Stands := fun row _ st a => returning a.store row = true ∧
    ∀ r ver, (r,ver) ∈ st.roots → holderValid a r = true
  Left := fun _ _ _ a _ b => b = a
  Edge := fun acts st _ _ => st.actsFormed acts = true
  where_ := id
  here := fun _ _ _ _ => by rw [List.append_nil]
  outside := fun _ _ _ _ => rfl
  bind := Walks.bind
  bind_stops := fun walk => Walks.bind_stops walk
  stands_kept := fun row roots => ⟨row.1, by rw [roots]; exact row.2⟩
  left_kept := fun _ _ => rfl
  left_after := fun first second => second.trans first
  edge_after := by
    intro xs ys st a b held out _ formed _
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    exact formed.2
  edge_first := by
    intro xs ys st a held formed
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    exact formed.1
  stays := fun _ => rfl
  consume := by
    intro p k acc st a row
    cases row.1
  read := by
    intro p k acc st a row
    rcases walks_read (P := Held) {} a.store p with ⟨x,got,exists_,walk⟩ | ⟨why,owner,walk⟩
    · have got : a.store.get? p = some x := got
      have more := row.1
      rw [returning,got] at more
      refine .inr ⟨_,x,x,got,exists_,walk,.refl x,⟨more,row.2⟩,fun _ _ => rfl,?_⟩
      rintro root below _ ⟨ver,mem⟩ _
      exact row.2 _ _ mem
    · exact .inl ⟨why,by rw [owner]; decide,walk⟩

def live (σ : StateSetting) [DecidableEq σ.Ty] (prm : RowParams) (src : Source) (act : ActId)
    (names : List (String × String)) (fuel : Nat) (d : DescriptorBorrow) (name root : String)
    (path : SPath) (ty : σ.Ty) (i : String) (as : List (Act σ)) (owner : σ.Ty) (a : ArrivalAt σ) : Bool :=
  caseReady σ prm src act names fuel d name root path ty i as owner a && holderValid a root &&
    returning a.store (descriptorRow prm src act names fuel d fun h => .finish (.goto h))

theorem live_case {σ : StateSetting} [DecidableEq σ.Ty] {prm : RowParams} {src : Source} {act : ActId}
    {names : List (String × String)} {fuel : Nat} {d : DescriptorBorrow} {name root : String}
    {path : SPath} {ty : σ.Ty} {i : String} {as : List (Act σ)} {owner : σ.Ty} {a : ArrivalAt σ}
    (laws : StateLaws σ) (ok : live σ prm src act names fuel d name root path ty i as owner a = true) :
    DescriptorCase (replayWalking σ act) prm src names fuel d name root path ty i as (ownerState σ root owner)
      a (fun _ => True) [] (fun h => .finish (.goto h)) := by
  simp only [live,Bool.and_eq_true] at ok
  refine case_ready laws trivial ok.1.1 ⟨ok.2,?_⟩
  intro r ver mem
  cases List.mem_singleton.mp mem
  exact ok.1.2

/-- Stop at the first store containing the program's range. The caller
still owns the storage even for a borrow passed directly. -/
def capturedStore {C P : Type} [Code C P] (code : C) (env : Env) (root : String) :
    Nat → Machine P → Option (Store × ActId × Held)
  | 0, _ => none
  | fuel+1, m =>
    let found := m.store.roots.findSome? fun (_,h) => do
      let .range b _ _ := h | none
      let .binding act x := b.root | none
      guard (x == root)
      return (m.store, act, h)
    found.orElse fun _ => (pick code env m).bind (capturedStore code env root fuel)

/-- Replay the descriptor prefix and slot walk at the captured store.
The comparison uses the actual name, selector, path, index acts and
reference type from the source, with a single live root in the state. -/
def replay (prog : SourceProgram) : Option (List Bool) := do
  let b := builtOf given prog
  let o := outerOf b
  let pc ← readPoints b o []
  let prm := pc.code.base.params
  let I := chapterInput b o prm
  let σ := I.chapterSetting
  let sp := stateParams b o prm I
  let f ← b.source.fns.find? fun f => f.name == "main"
  let (pos,e,p,d) ← (typedExprs f).findSome? fun (pos,e) => do
    let p ← borrowedOutright e
    let d ← descriptorBorrow? (prm.storage b.source) p
    return (pos,e,p,d)
  let rd := RootTypes.scopeReads prm sp b.source f pos
  let (before, at_) ← placeActs rd "test" 32 p
  let (root,path) ← at_.storageRoot
  let (base,i) ← d.selector.target path
  let ty ← rd.exprTy e
  let owner ← ((bindingTypes b.source prm sp f).lookup root).join
  let env : Env := {}
  let code ← Prelude.LinkedCode.ofSource b.inv env.inputs
    {prm with displaced := fun _ _ _ => some (.held fun _ => [])}
    b.source posInfo (o.apps.map (·.1)) (o.names b)
  let (s,act,h) ← capturedStore code env root 4000 (Machine.start code)
  let .range rb es _ := h | none
  let atRoot := Place.binding act root
  let some (.owned w) := s.get? atRoot | none
  let prefixRow : Row DescriptorInput := descriptorInputs prm b.source act rd.names 32 d fun x =>
    .finish (.goto x)
  let .ok _ _ (.goto (q,some (lo,hi))) := execRow {} prefixRow s [] | none
  let row : Row Unit := descriptorRow prm b.source act rd.names 32 d fun r =>
    .write (Place.binding act "test") r (.finish (.goto ()))
  let .ok after _ _ := execRow {} row s [] | none
  let st : State σ := {roots := [(root,"v")], nodes := [⟨"v",.ver .base,owner⟩]}
  let checks := descriptorActs "test" root base ty d.selector i
  let cut := (st.applyAll before).applyAll (checks.take 1)
  let arrival : ArrivalAt σ :=
   {store := s, entry := s, place := fun x => if x == root then some atRoot else none,
    took := fun _ => none, history := ([] : ValidityDigest)}
  let v : SValuation :=
   {base := fun _ => some w, place := arrival.place, took := arrival.took,
    own := fun x => if x == "test extent" then some (.owned (u64V es.length)) else none}
  let supplied := v.supply [("test",some h)]
  letI : DecidableEq I.chapterSetting.Ty := inferInstanceAs (DecidableEq MT)
  return [live σ prm b.source act rd.names 32 d "test" root base ty i before owner arrival,
    replayReady d q lo hi "test" root base ty i (st.applyAll before) arrival {v with own := fun _ => none},
    sameHeld (after.get? (Place.binding act "test")) (some h),
    st.WellFormed, σ.typed w owner, st.actsFormed (before ++ checks),
    DescriptorFormation.descriptorAt σ cut supplied arrival "test" root base ty d.selector i (.name "test extent"),
    leadsAlike σ cut supplied arrival root base, runInVersion σ cut supplied arrival root (some h),
    es.all fun p => rb.covers p]

#guard programs.map replay == List.replicate 6 (some (List.replicate 10 true))

end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms
open ReadProgram ReadProgram.Fixtures

def measuredOwner (prog : SourceProgram) : Option (Bool × Bool × SPath) := do
  let b := builtOf given prog
  let o := outerOf b
  let pc ← readPoints b o []
  let prm := pc.code.base.params
  let sp := stateParams b o prm (chapterInput b o prm)
  let f ← b.source.fns.find? fun f => f.name == "main"
  let (pos,base) ← (typedExprs f).findSome? fun (pos,e) => do
    let [.node "atom" [p]] := e.kids | none
    guard (texts p == ["r","^",".","len"])
    let (base,_) ← measured? prm b.source p
    return (pos,base)
  let rd := DescribeProof.RootTypes.scopeReads prm sp b.source f pos
  let (_,q) ← placeActs rd "use" 32 base
  let owner ← q.referent
  guard (some owner.root == rd.names.lookup "s")
  return (owner.run,owner.elements,owner.path)

#guard (programs.take 3).map measuredOwner == List.replicate 3 (some (true,true,[.field "inner"]))

end Kernel.DescriptorPrograms
