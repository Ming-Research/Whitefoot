import Fixtures.Review2427
import Fixtures.DescriptorPrograms
import Whitefoot.ReadProgram.SelectionReading
import Whitefoot.ReadProgram.OperationSpellings
import Whitefoot.DescribeProof.Operations

namespace Kernel.Review2427
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes

-- The place part needs the very same step, at the corresponding entry parameter.
theorem noPlaces {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {f : SourceFn} {pos : SPos} {p s : Tree} {b : String} {sig : EntrySig σ}
    {ty t : σ.Ty} {w : Owned} {sub : Subscript} {l r : Tok} {a : List Tree}
    (hf : f ∈ src.fns) (entered : sp.entry f = some sig) (param : (b,ty,true) ∈ sig.params)
    (refer : σ.referent ty = some t) (written : (pos,placeExpr p) ∈ typedExprs f)
    (base : placeBase? f pos p = some (b,true,[s])) (page : pageStep σ t s = false)
    (kids : s.kids = [.leaf l,.node "atom" a,.leaf r])
    (cell : prm.subscript src s = some sub) (typed : σ.typed w t = true)
    (len : σ.measure t "len" w = some 1) (absent : σ.slot t w 0 = none) :
    ¬ (∀ g ∈ src.fns, ∃ (root : String → Option σ.Ty) (page : σ.Ty → Option σ.Ty),
      PageTypes (σ := σ) page ∧ AllGiven (typeEquations prm sp src g root page) ∧
      ∀ x ∈ typedExprs g, ∀ q, x.2 = placeExpr q → PlaceSelects prm src g root x.1 q) := by
  intro law
  obtain ⟨root,_,_,eqs,steps⟩ := law f hf
  obtain ⟨u,here,reads⟩ := steps _ written _ rfl b true [s] base
  have eq := eqs.parameter entered param
  change (root b).bind σ.referent = some u at here
  rw [eq, Option.bind_some, refer] at here
  cases here
  rw [stepsSelect_cons page] at reads
  have one := reads.1
  rw [StepSelects,kids] at one
  change SubscriptSelects prm src σ t s ∧ KeySelects prm src σ t s at one
  have slots := one.1 sub cell
  rw [kids] at slots
  change SlotSelects σ t sub at slots
  obtain ⟨n,_,_,count,_,_,all⟩ := slots w typed
  rw [len] at count
  have same := Option.some.inj count
  obtain ⟨_,hit,_⟩ := all 0 (by omega)
  rw [Int.natCast_zero, absent] at hit
  cases hit

def segmentTest (p : SourceProgram) : Bool := Id.run do
  let .ok r := readParallel given p | return false
  let src := r.built.source
  let some f := src.fn? "main" | return false
  let some sig := r.params.entry f | return false
  let σ := r.input.chapterSetting
  let t := Ty.prelude "Segments" [Ty.u64]
  let w := L3.segmentsMake [2] (val64 7)
  let ps : List (String × MT × Bool) := sig.params
  let ref := MT.ref (.one t)
  return ps.contains ("s",ref,true) && (show Option MT from σ.referent ref) == some (.owned t) &&
    σ.typed w (.owned t) && σ.measure (.owned t) "len" w == some 1 && σ.slot (.owned t) w 0 == none &&
    (typedExprs f).any fun (pos,e) =>
      let test := fun (p : Tree) => match placeBase? f pos p with
        | some ("s",true,[s]) =>
          match s.kids with
          | [.leaf _,.node "atom" _,.leaf _] =>
            !pageStep σ (.owned t) s && (r.code.base.params.subscript src s).isNone
          | _ => false
        | _ => false
      match e with
      | .node "expr" [.node "atom" [p]] => test p
      | _ => false

-- Both fields demand the same AllGiven, independently of page and root choices.
-- The old infix equation cannot hold for any choice of maps.
theorem noMapsOf {σ : StateSetting} {sp : SourceStateParams σ}
    {f : SourceFn} {pos : SPos} {e a : Tree} {u v : σ.Ty}
    (left : operandTy sp f pos a = some u) (right : sp.exprTy f pos e = some v) (diff : u ≠ v)
    (eqs : (String → Option σ.Ty) → (σ.Ty → Option σ.Ty) → List (Option σ.Ty × Option σ.Ty))
    (old : ∀ root page, (operandTy sp f pos a, sp.exprTy f pos e) ∈ eqs root page) :
    ¬ ∃ root page, PageTypes (σ := σ) page ∧ AllGiven (eqs root page) := by
  rintro ⟨root,page,_,givenTypes⟩
  obtain ⟨_,l,r⟩ := givenTypes _ (old root page)
  exact diff (Option.some.inj (left.symm.trans (l.trans (r.symm.trans right))))

-- Reapply precisely the removed equation on the source's infixes.
def oldInfixes {σ : StateSetting} (sp : SourceStateParams σ) (f : SourceFn) :
    List (Option σ.Ty × Option σ.Ty) :=
  (typedExprs f).filterMap fun (pos,e) => match e.kids with
    | [a,.node "infix_tail" (op::_)] =>
      if op.prod == "compare_op" then none else some (operandTy sp f pos a,sp.exprTy f pos e)
    | _ => none

theorem noMaps {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {f : SourceFn} {pos : SPos} {e a op : Tree} {tail : List Tree} {u v : σ.Ty}
    (written : (pos,e) ∈ typedExprs f) (shape : e.kids = [a,.node "infix_tail" (op::tail)])
    (notCmp : op.prod ≠ "compare_op") (left : operandTy sp f pos a = some u)
    (right : sp.exprTy f pos e = some v) (diff : u ≠ v) :
    ¬ ∃ root page, PageTypes (σ := σ) page ∧
      AllGiven (typeEquations prm sp src f root page ++ oldInfixes sp f) := by
  apply noMapsOf left right diff (fun root page => typeEquations prm sp src f root page ++ oldInfixes sp f)
  intro root page
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(pos,e),written,?_⟩)
  simp [shape,notCmp]

def longer := bundle "fn main() -> result: u64 pure {\n  let ns = array_filled::<u64, 2>(value: 3_u64);\n  let s = box_segments_filled::<u64>(lengths: &ns[0_u64..2_u64], value: 7_u64);\n  let a = &s.inner[1_u64];\n  let r = &a^[0_u64..1_u64];\n  return r^.len;\n}\n"

local instance : DecidableEq Ty := Ty.decEq

def oldBorrowMismatch (program : SourceProgram) : Bool := Id.run do
  let .ok r := readParallel given program | return false
  let src := r.built.source
  let prm := r.code.base.params
  let _ : DecidableEq r.input.chapterSetting.Ty := inferInstanceAs (DecidableEq MT)
  return src.fns.any fun f => (typedExprs f).any fun (pos,e) =>
    match borrowedOutright e, r.params.exprTy f pos e with
    | some p, some ty =>
      let ref : Option MT := r.input.chapterSetting.referent ty
      let read : Option MT := r.params.exprTy f pos (placeExpr p)
      borrowRead prm src r.params f (pos,e) && ref == some (.owned (.run false Ty.u64)) &&
        read == some (.owned Ty.u64)
    | _, _ => false

def noFailureTag : Bool := Id.run do
  let .ok r := readParallel given wrongResult | return false
  let some d := r.params.declared "main" | return false
  return (show MT from d.resultTy) == .owned .unit && (r.input.chapterSetting.variants d.resultTy).isNone

#guard noFailureTag
#guard complete spaceGraph { given with entry := some (.decl ⟨["my dir"], []⟩ "run") }
#guard segmentTest guarded
#guard oldBorrowMismatch guarded
#guard runs longer == "1"
#guard DescriptorPrograms.measuredOwner longer == some (true,true,[.field "inner"])
#guard !complete longer
end Kernel.Review2427

namespace Kernel.Review2427
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes
def shadow (first last : String) := bundle ("const x: u8 = 2_u8;\n\nfn main(" ++ first ++ ") -> result: unit pure {\n  " ++ last ++ "\n  return unit;\n}\n")
def extras := [shadow "x: u64" "let z = x + x;",shadow "" "let x = 1_u64;\n  let z = x + x;",
  shadow "" "let x = 1_u64;\n  let z = x + 1_u64;",shadow "x: u64" "let z = ineg(x);",
  boundary "1_u64 +defined 2_u64",boundary "1_u64 +wrap 2_u64",
  bundle "fn main() -> result: Result<u64, Overflow> pure {\n  return 1_u64 +checked 2_u64;\n}\n",
  small "let x = 1_u64;\n  let y = &x;\n  let z = &y^;",
  param "Segments<u64>" "&s^[i][0_u64..0_u64]"]
def productsAt (r : Parallel) : List (List (Option Itv)) := Id.run do
  let code := r.symbolic
  let states := statesOf code ObligationProblem.derives
  let mut out := []
  for (_,i) in code.table do
    for (p,acts) in i.edges do
      if let some st := states.lookup p then
        for (a,k) in acts.zipIdx do
          if let .row _ "*" args _ := a then
            let here := st.applyAll (acts.take k)
            if let some (.occurrence _ _ o) := r.params.rowReading here "*" args then
              if o.consts == [none,none] then out := o.ctx.itvs :: out
  return out

def info (p : SourceProgram) := (check p,probe p)
#guard (extras.take 4).all fun p => (check p).contains "TYPE-6" && !(probe p).contains "row"
#guard ((extras.drop 4).take 4).map info == List.replicate 4 ([],[])

def canonicalTimes := bundle "fn main() -> result: unit pure {\n  for (i in 2_u64..4_u64) {\n    let x = i * i;\n    let y = i;\n  }\n  return unit;\n}\n"
def bounds (p : SourceProgram) := (readParallel given p).toOption.map fun r =>
  (productsAt r).map fun xs => xs.map fun t => t.map fun b => (b.lo,b.hi)

#guard !recordsOK ReadingExample.times
#guard recordsOK canonicalTimes
#guard bounds ReadingExample.times == some [[some (2,3),some (2,3)]]
#guard bounds canonicalTimes == bounds ReadingExample.times
#guard (readParallel given canonicalTimes).toOption.any fun r =>
  r.certified.isEmpty && !r.code.sites.isEmpty
#guard check canonicalTimes == ["sites"]
end Kernel.Review2427
