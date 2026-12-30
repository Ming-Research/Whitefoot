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

/-- Both a known root and a slice use the actual name read for the
parent. The empty path rules out an intervening projection. -/
theorem ParentAt.named_source {st : State σ} {a : ArrivalAt σ} {out : SValuation → Prop}
    (parent : ParentAt st a out ref rb es ks) {rd : ActReads σ} {run : RunBorrow}
    {fuel : Nat} {e : Tree} {bs ls us form : List (Act σ)}
    {at1 : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (through : at1.through = some ref) (path : at1.path = []) (has : made.parent ≠ none) :
    NamedOf st form lo hi a out (.range rb es ks) := by
  obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
  rcases ways with ⟨_, _, empty, ⟨x, same, from_⟩, _⟩ | ⟨_, other⟩
  · exact parent.named parts.forms (from_.trans (same.symm.trans through)) empty
  rcases other with ⟨_, _, _, none_⟩ | ⟨_, none_, _⟩ | ⟨_, _, below, x, same, from_⟩
  · exact (has none_).elim
  · exact (has none_).elim
  · exact parent.named parts.forms (from_.trans (same.symm.trans through)) (below.trans path)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {Q : Type} {E : Prop} {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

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
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v) :
    ∃ x, at1.through = some x ∧ at1.path = [] ∧
      ParentAt ((st.applyAll bs).applyAll (ls ++ us)) c out x rb es ks := by
  obtain ⟨v, holds, cover⟩ := input
  obtain ⟨u, hu, cu⟩ := (acts_back ends ⟨v, holds, cover⟩).1
  obtain ⟨x, _, through, path, _⟩ := (says u hu cu).resolve_right (by
    rintro ⟨kp, bad, _⟩
    cases bad)
  obtain ⟨place, walked⟩ := base_walked given is borrowed mem origin
  have cut : MadeCut R src m prior s f fn rd q written run.base at1 x [] ((ls ++ us) ++ (form ++ later))
      (st.applyAll bs) c0 out0 :=
    ⟨place, walked, through, name, fuel, bs, st, b, held, by simpa using parts.base,
      (place_made parts.base).2 x through, edge, placed, base, rfl⟩
  have quiet := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have empties : EmptiesAll rd.names (ls ++ us) := by
    intro act inside
    rcases List.mem_append.1 inside with left | right
    · exact (operands_empty rd fuel).atom _ _ _ parts.lower act left
    · exact (operands_empty rd fuel).atom _ _ _ parts.upper act right
  have atEnd := (placed.after base quiet).after ends (fun act ha => (empties act ha).1)
  let T := (st.applyAll bs).applyAll (ls ++ us)
  have both : ∀ w, out w → CoversUnder (R.setting src) T c w →
      T.startsInRun (.through x) = true ∧
      contentIn (evalAll (R.setting src) w T) (T.canon x) = some (.range rb es ks) := by
    intro w hw cw
    obtain ⟨_, _, _, _, _, before, ok, cov, _, after⟩ :=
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
    constructor
    · show (T.targetsOf T.nodes.length x).any (·.capture.isRun) = true
      rw [targets_carried after.carried known has_]
      exact List.any_eq_true.2 (targets cut before ok cov rb es ks value)
    · rw [after.carried.names x known, after.carried.content has_]
      exact value
  exact ⟨x, through, path, (both v holds cover).1, fun w hw cw => (both w hw cw).2⟩

end Kernel.DescribeProof
