import Whitefoot.DescribeProof.Expressions.ElementsKnown
import Whitefoot.DescribeProof.Expressions.PlacesJoined

/-! # The parent of a subrange after both endpoints (#2272)

A name already read retains its value even when another operand
consumes a binding. Its holder's validity at the last act is a
separate obligation.
-/

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting} {rb : RunBase} {es ks : List Place} {ref lo hi name : String}

structure ParentAt (st : State σ) (a : ArrivalAt σ) (out : SValuation → Prop)
    (ref : String) (rb : RunBase) (es ks : List Place) : Prop where
  starts : st.startsInRun (.through ref) = true
  content : ∀ v, out v → CoversUnder σ st a v →
    contentIn (evalAll σ v st) (st.canon ref) = some (.range rb es ks)

theorem ParentAt.named {st : State σ} {a : ArrivalAt σ} {out : SValuation → Prop}
    (parent : ParentAt st a out ref rb es ks) {rd : ActReads σ} {run : RunBorrow}
    {ty : σ.Ty} {made : RunSource} {form : List (Act σ)}
    (forms : RunForm rd name run made lo hi ty form)
    (from_ : made.parent = some ref) (empty : made.below = []) :
    NamedOf st form lo hi a out (.range rb es ks) := by
  have last : ∃ act, form = [act] ∧ act.interval? = some (lo, hi, some ref) := by
    cases forms with
    | known => exact ⟨_, rfl, by rw [Act.interval?, from_]⟩
    | part _ _ same _ => cases Option.some.inj (same.symm.trans from_); exact ⟨_, rfl, rfl⟩
    | below _ _ _ _ ne _ => exact (ne empty).elim
  obtain ⟨act, rfl, interval⟩ := last
  refine ⟨[], act, some ref, a, out, rfl, interval, Formed.rootless_nil, .nil _ _ _, ?_⟩
  intro b ps keys eq
  cases eq
  exact ⟨ref, rfl, parent.starts, parent.content⟩

private theorem projected_parent {st : State σ} {rd : ActReads σ} {run : RunBorrow}
    {form : List (Act σ)} {ty : σ.Ty} {made : RunSource} {root : String}
    (forms : RunForm rd name run made lo hi ty form) (formed : st.actsFormed form = true)
    (starts : st.startsInRun (.root root) = true) (place : made.place = some (root, [])) :
    made.parent ≠ none := by
  intro missing
  change (st.projectionOf root).any (fun x => (st.targetsOf st.nodes.length x).any (·.capture.isRun)) = true at starts
  cases projection : st.projectionOf root with
  | none => rw [projection] at starts; cases starts
  | some x =>
    obtain ⟨d, formal, _, _⟩ := projection_formal projection
    cases forms with
    | known r path eq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans place))
      simp [State.actsFormed, Act.formedIn, missing, formal, projection] at formed
    | part _ eq _ _ | below _ _ eq _ _ _ => rw [eq] at place; cases place

/-- Both a known root and a slice use the actual name read for the
parent. The empty path rules out an intervening projection. -/
theorem parent_source {rd : ActReads σ} {run : RunBorrow}
    {fuel : Nat} {e : Tree} {bs ls us form : List (Act σ)}
    {at1 : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (through : at1.through = some ref) (path : at1.path = [])
    {st : State σ} (formed : st.actsFormed form = true)
    (roots : ∀ root, at1.root = some root → st.startsInRun (.root root) = true)
    (fixed : at1.root = none → ∀ rp, at1.referent = some rp →
      rp.path.contains (.index "*") = false → rp.run = true) :
    made.parent = some ref ∧ made.below = [] := by
  obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
  rcases ways with ⟨_, _, empty, ⟨x, same, from_⟩, _⟩ | ⟨_, other⟩
  · exact ⟨from_.trans (same.symm.trans through), empty⟩
  rcases other with ⟨root, atRoot, place, none_⟩ | ⟨absent, _, rp, eq, known, plain, _⟩ |
    ⟨_, _, below, x, same, from_⟩
  · rw [path] at place
    exact (projected_parent parts.forms formed (roots root atRoot) place none_).elim
  · rw [fixed absent rp eq known] at plain
    cases plain
  · exact ⟨from_.trans (same.symm.trans through), below.trans path⟩

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {Q : Type} {E : Prop} {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- The base's own cut and the two blocks of endpoint operands.
Their identification does not depend on the value of the parent. -/
theorem RunActsOf.parent_cut (given : OperandPremises env start received m prior s f K fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form later : List (Act (R.setting src))}
    {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 : ArrivalAt (R.setting src)} {held out0 : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0)
    {x : String} (through : at1.through = some x) :
    MadeCut R src m prior s f fn rd q written run.base at1 x [] ((ls ++ us) ++ (form ++ later))
      (st.applyAll bs) c0 out0 ∧ EmptiesAll rd.names (ls ++ us) := by
  obtain ⟨place, walked⟩ := base_walked given is borrowed mem origin
  have cut : MadeCut R src m prior s f fn rd q written run.base at1 x [] ((ls ++ us) ++ (form ++ later))
      (st.applyAll bs) c0 out0 :=
    ⟨place, walked, through, name, fuel, bs, st, b, held, by simpa using parts.base,
      (place_made parts.base).2 x through, edge, placed, base, rfl⟩
  have empties : EmptiesAll rd.names (ls ++ us) := by
    intro act inside
    rcases List.mem_append.1 inside with left | right
    · exact (operands_empty rd fuel).atom _ _ _ parts.lower act left
    · exact (operands_empty rd fuel).atom _ _ _ parts.upper act right
  exact ⟨cut, empties⟩

/-- A slice without an intervening refPart divides exactly the
reference produced by the base. No assumption about the parent's
contents before the endpoints is required. -/
theorem BoundSlice.of_parts (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form later : List (Act (R.setting src))}
    {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (parent : made.parent = some ref)
    (slice : form = [.slice name (name ++ " length") ref made.mode lo hi ty (.sub (.name hi) (.name lo))])
    (heldRef : ((st.applyAll bs).applyAll (ls ++ us)).holdersOf ref ≠ []) :
    BoundSlice ((st.applyAll bs).applyAll (ls ++ us)) c out
      (.slice name (name ++ " length") ref made.mode lo hi ty (.sub (.name hi) (.name lo))) := by
  have through : at1.through = some ref := by
    obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
    rcases ways with ⟨_, _, _, ⟨x, atX, same⟩, _⟩ | ⟨_, other⟩
    · exact atX.trans (same.symm.trans parent)
    rcases other with ⟨_, _, _, none_⟩ | ⟨_, none_, _⟩ | ⟨_, _, _, x, atX, same⟩
    · cases none_.symm.trans parent
    · cases none_.symm.trans parent
    · exact atX.trans (same.symm.trans parent)
  obtain ⟨cut, empties⟩ := parts.parent_cut given is borrowed mem origin edge placed base through
  subst form
  exact BoundSlice.of_made given targets (later := later) cut ends empties heldRef

/-- Recover the same parent, including its base and keys, for every
covered valuation at the endpoint cut. Only the run-target clause of
the holder evidence is used at the earlier cut. -/
theorem parent_at_ends (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form later : List (Act (R.setting src))}
    {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0) {above : List Tree}
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v (.range rb es ks))
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (fixed : ∀ {x}, MadeCut R src m prior s f fn rd q written run.base at1 x [] ((ls ++ us) ++ (form ++ later))
      (st.applyAll bs) c0 out0 → at1.root = none → ∀ rp, at1.referent = some rp →
      rp.path.contains (.index "*") = false → ∀ u, out0 u →
      CoversUnder (R.setting src) (st.applyAll bs) c0 u →
      contentIn (evalAll (R.setting src) u (st.applyAll bs)) ((st.applyAll bs).canon x) = some (.range rb es ks) →
      rp.run = true)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v) :
    ∃ x, at1.through = some x ∧ at1.path = [] ∧ made.parent = some x ∧ made.below = [] ∧
      ParentAt ((st.applyAll bs).applyAll (ls ++ us)) c out x rb es ks := by
  obtain ⟨v, holds, cover⟩ := input
  obtain ⟨u, hu, cu⟩ := (acts_back ends ⟨v, holds, cover⟩).1
  obtain ⟨x, _, through, path, _⟩ := (says u hu cu).resolve_right (by
    rintro ⟨kp, bad, _⟩
    cases bad)
  obtain ⟨cut, empties⟩ := parts.parent_cut given is borrowed mem origin edge placed base through
  have quiet := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have atEnd := (placed.after base quiet).after ends (fun act ha => (empties act ha).1)
  let T := (st.applyAll bs).applyAll (ls ++ us)
  have both : ∀ w, out w → CoversUnder (R.setting src) T c w →
      made.parent = some x ∧ made.below = [] ∧ T.startsInRun (.through x) = true ∧
      contentIn (evalAll (R.setting src) w T) (T.canon x) = some (.range rb es ks) := by
    intro w hw cw
    obtain ⟨_, _, formed, _, _, before, ok, cov, _, after⟩ :=
      operands_after given (onEdge_after edge base) ends empties atEnd hw cw
    obtain ⟨y, _, same, _, value⟩ := (says before ok cov).resolve_right (by
      rintro ⟨kp, bad, _⟩
      cases bad)
    have eq : y = x := Option.some.inj (same.symm.trans through)
    subst y
    obtain ⟨n, node, called⟩ := node_of_content value
    have has_ : (st.applyAll bs).has ((st.applyAll bs).canon x) = true := by
      rw [← called]
      exact has_of_mem node
    have known := known_of_content value
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨from_, empty⟩ := parent_source parts through path formed.1 (fun root atRoot =>
      (after.carried.starts (base := .root root) (fun _ impossible => by cases impossible)
        (known_run given cut atRoot before ok cov rb es ks value).1
        (known_run given cut atRoot before ok cov rb es ks value).2).1)
      (fun absent rp h wild => fixed cut absent rp h wild before ok cov value)
    have atEndValue : contentIn (evalAll (R.setting src) w T) (T.canon x) = some (.range rb es ks) := by
      rw [after.carried.names x known, after.carried.content has_]
      exact value
    refine ⟨from_, empty, ?_, atEndValue⟩
    show (T.targetsOf T.nodes.length x).any (·.capture.isRun) = true
    exact List.any_eq_true.2 (targets.carried cut ok cov after.carried known has_ atEndValue)
  obtain ⟨from_, empty, starts, _⟩ := both v holds cover
  exact ⟨x, through, path, from_, empty, starts, fun w hw cw => (both w hw cw).2.2.2⟩

/-- A completed subrange needs no storage upper-bound argument. Its
machine step already checks the parent extent. The known-root case
also needs the exact base, even when no element is selected. -/
theorem ParentAt.formed (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (parent : ParentAt st a out ref rb es ks)
    {run : RunBorrow} {made : RunSource} {form : List (Act (R.setting src))}
    {ty target el whole tl tu : (R.setting src).Ty} {tc : TypeCells (R.setting src).Ty}
    {mode : RangeMode} {z u : Int} {sub : Option Subscript} {result : Held}
    (forms : RunForm rd name run made lo hi ty form)
    (from_ : made.parent = some ref) (empty : made.below = [])
    (well : st.WellFormed = true) (formed : st.actsFormed form = true)
    (cells : (R.setting src).rangeCells = some tc)
    (refers : (R.setting src).referent ty = some target)
    (elements : (R.setting src).element target = some el)
    (ordinary : (R.setting src).entryElement target = none)
    (stored : rb.keyed = false)
    (captured : captureTyped (R.setting src) whole (some mode) a.store rb (.range rb es ks) = true)
    (of_ : (R.setting src).element whole = some el)
    (ends : RunEnds st a out lo hi z u tl tu) (input : ∃ v, out v ∧ CoversUnder (R.setting src) st a v)
    (order : z.toNat ≤ u.toNat) (step : RunMade sub a.store z u (.range rb es ks) result)
    (direct : ∀ root path, made.place = some (root, path) →
      ∃ base p source, st.versionType root path = some base ∧ (R.setting src).element base = some el ∧
        a.place root = some p ∧ rootSource st a root = some source ∧
        ∀ v, out v → CoversUnder (R.setting src) st a v →
          PathCounted (R.setting src) st v path ∧
          validReferenceSource st a (evalAll (R.setting src) v st) (st.canon ref) true = true ∧
          ∀ ver, st.rootVer root = some ver →
            runBase (R.setting src) st v a ver p source (path.canonical st.canon) = some rb.toPlace)
    (indirect : made.place = none → ∀ v, out v → CoversUnder (R.setting src) st a v →
      referenceValid st a v ref = true ∧
      ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t]) :
    NamedOf st form lo hi a out (.range rb es ks) ∧ RunFormed st form name result a out := by
  refine ⟨parent.named forms from_ empty, ?_⟩
  obtain ⟨least, ordered, counted⟩ := ends.count reads laws input order step
  have words : ∀ v, out v → CoversUnder (R.setting src) st a v → EndsHold st v lo hi z u :=
    fun v hv cv => ⟨(ends.values v hv cv).1.1, (ends.values v hv cv).2.1⟩
  have finish : ∀ act, form = [act] → RunNamed st act name result a out →
      RunFormed st form name result a out :=
    fun act eq named => forms.finish (pre := []) (last := act) eq (.nil _ _ _) named
  cases forms with
  | known root path place =>
    obtain ⟨base, p, source, type, element, at_, src_, each⟩ := direct root path place
    rw [from_] at formed finish ⊢
    refine finish _ rfl ?_
    exact root_part laws well cells (Bool.and_eq_true_iff.1 formed).1 refers elements ordinary
      type element at_ src_ stored captured of_ least ordered step counted
      (fun v hv cv => (each v hv cv).1)
      (fun v hv cv => ⟨words v hv cv, parent.content v hv cv, (each v hv cv).2⟩)
  | part x place same _ =>
    have eq : x = ref := Option.some.inj (same.symm.trans from_)
    subst x
    refine finish _ rfl ?_
    exact slice_part laws well cells (Bool.and_eq_true_iff.1 formed).1 refers elements ordinary
      stored captured of_ least ordered step counted
      (fun v hv cv => ⟨words v hv cv, parent.content v hv cv, indirect place v hv cv⟩)
  | below _ _ _ _ ne _ => exact (ne empty).elim

end Kernel.DescribeProof
