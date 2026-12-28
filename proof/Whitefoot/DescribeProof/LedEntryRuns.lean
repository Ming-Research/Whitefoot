import Whitefoot.DescribeProof.LedEntrySteps
import Whitefoot.DescribeProof.ReferencesSelect.JoinNames

/-!
# Entry operands along a symbolic run (#2191)

Retain the values at their original names. At a header retain them
also in the state on entry to the loop, the domain of KeepsInputs on
the next iteration. This argument does not compare saved paths.
-/

namespace Kernel.LedAlike

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart
open DescribeProof.ReferencesSelect (incoming_fn)

variable {R : Reader} {src : SourceProgram} {p q : SPt} {a : ArrivalAt (R.setting src)}
  {inputs : SValuation → Prop} {f : SourceFn}

def LoopEntries (R : Reader) (src : SourceProgram) (q : SPt) (inputs : SValuation → Prop)
    (params : List String) : Prop :=
  ∀ e acts info st, SymCode.into (R.symbolic src) q = .header e acts info →
    R.stateAt src e = some st → ∀ w, inputs w → EntryValues (st.applyAll acts) w params

theorem header_entries {σ : StateSetting} (laws : StateLaws σ)
    {st : State σ} {args : SValuation → Prop} {b : ArrivalAt σ} {params : List String}
    {info : HeaderInfo} {nexts : List (State σ)} (derives : State σ → Obligation → Bool)
    (well : st.WellFormed = true) (formed : info.formedIn st nexts = true)
    (values : ∀ w, args w → EntryValues st w params) :
    EntryAt (header σ derives st info).readMeasures b args params := by
  have made := (transfersExtend σ derives laws).2.2.2.1 st info nexts well formed
  obtain ⟨sub, after⟩ := made.2.2.2.2
  refine EntryAt.measures ?_ laws after
  intro _ _ _ w held _
  exact (values w held).kept well after sub.1.1 (Identities.keeps_refl _ _)

theorem entry_params (reads : R.Reads src) (hf : f ∈ (R.source src).fns) (fn : p.fn = f.name)
    {sig : EntrySig (R.setting src)} (into : SymCode.into (R.symbolic src) p = .entry sig) :
    sig.params.map (·.1) = f.params := by
  rcases HeaderCounters.symbolic_own_named reads (HeaderCounters.into_mem into (by intro h; cases h)) with
    bad | ⟨g, hg, name, s, entry, eq⟩ | ⟨_, _, _, bad, _⟩
  · exact bad.elim
  · cases eq
    have same := Formed.same_of_nodup_map reads.functionKeys g hg f hf (name.symm.trans fn)
    subst g
    obtain ⟨_, other, _, params, _⟩ := reads.entry f hf
    cases entry.symm.trans other
    exact params
  · cases bad

theorem entries_run (know : RunsKnown R src) (hf : f ∈ (R.source src).fns)
    (run : R.Run src p a inputs) :
    p.fn = f.name → ∀ T, R.stateAt src p = some T →
      EntryAt T a inputs f.params ∧ LoopEntries R src p inputs f.params := by
  have laws := know.laws
  have wf := know.states
  obtain ⟨_, _, _, headerWF, callWF, invWF, joinWF⟩ := transfersExtend _ (R.derives src) laws
  induction run with
  | entry p sig a into arrival =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made know.formed.1 state)
    rw [into] at made
    simp only [transferRule, Option.some.injEq] at made
    subst made
    subst eq
    rw [← entry_params know.reads hf fn into]
    exact ⟨EntryAt.start laws arrival, by intro _ _ _ _ head; rw [into] at head; cases head⟩
  | step p q acts st a b prior out into at_ _ taken ih =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made know.formed.1 state)
    have ok := FormalsApart.formed_nexts know.formed state
    rw [into] at made ok
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at ok
    subst made
    subst eq
    have same : p.fn = q.fn := incoming_fn know.reads (by rw [into]; exact List.mem_cons_self)
    have base := (ih (same.trans fn) st at_).1
    exact ⟨(base.acts laws taken (wf _ _ at_) ok).measures laws (acts_wellFormed laws (wf _ _ at_) ok),
      by intro _ _ _ _ head; rw [into] at head; cases head⟩
  | join q j fork ins i p acts st a b prior out into input at_ run taken ih =>
    intro fn T state
    obtain ⟨_, v, state', _, cover⟩ := know.covered _ _ _ (.join q j fork ins i p acts st a b prior out
      into input at_ run taken)
    rw [state] at state'
    cases state'
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made know.formed.1 state)
    have ok := FormalsApart.formed_nexts know.formed state
    subst eq
    rw [into] at made ok
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at ok
    obtain ⟨each, joined⟩ := ok
    split at made
    case h_2 => cases made
    case h_1 fs sts forkAt hs =>
      rw [forkAt, hs] at joined
      replace joined : joinFormed j fs sts = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 joined).1).1
      rw [Option.some.injEq] at made
      subst made
      have all : ∀ y ∈ ins, ∀ s, stateAt (R.symbolic src) (R.derives src) y.1 = some s →
          s.actsFormed y.2 = true := by
        intro y mem s atS
        have one := List.all_eq_true.1 each y mem
        change ((stateAt (R.symbolic src) (R.derives src) y.1).map (·.actsFormed y.2)).getD true = true at one
        rw [atS] at one
        exact one
      have wfs : ∀ s ∈ sts, s.WellFormed = true := by
        intro s mem
        obtain ⟨y, hy, found⟩ := mapM_from ins sts hs s mem
        obtain ⟨s0, old, rfl⟩ := Option.map_eq_some_iff.1 found
        exact acts_wellFormed laws (wf _ _ old) (all y hy s0 old)
      obtain ⟨t, found, place⟩ := FormsProof.mapM_get ins sts hs i _ input
      replace found : (stateAt (R.symbolic src) (R.derives src) p).map (·.applyAll acts) = some t := found
      rw [at_, Option.map_some, Option.some.injEq] at found
      subst found
      have possible := input_possible laws joined wfs place cover (by simp)
      have same : p.fn = q.fn := incoming_fn know.reads (by
        rw [into]; exact List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? input))
      have base := (ih (same.trans fn) st at_).1.acts laws taken (wf _ _ at_)
        (all _ (List.mem_of_getElem? input) st at_)
      exact ⟨(base.joined laws joined wfs place possible _).measures laws (joinWF j fs sts joined wfs).1,
        by intro _ _ _ _ head; rw [into] at head; cases head⟩
  | headerEnter q p acts info st a b prior out into at_ _ taken _ _ _ _ _ _ _ ih =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made know.formed.1 state)
    have ok := FormalsApart.formed_nexts know.formed state
    rw [into] at made ok
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    subst made
    subst eq
    have same : p.fn = q.fn := incoming_fn know.reads (by rw [into]; exact List.mem_cons_self)
    have base := (ih (same.trans fn) st at_).1.acts laws taken (wf _ _ at_) ok.1.1.1
    have well := acts_wellFormed laws (wf _ _ at_) ok.1.1.1
    have vals : ∀ w, FromHeader (st.applyAll acts) (st.applyAll acts) info b out w →
        EntryValues (st.applyAll acts) w f.params := by
      rintro w ⟨v, held, cover, kept, _⟩
      exact (base.here v held cover).kept well well (fun _ h => h) kept
    refine ⟨header_entries laws _ well ok.1.1.2 vals, ?_⟩
    intro e xs h s head origin
    rw [into] at head
    cases head
    have found : R.stateAt src p = some st := at_
    rw [found] at origin
    cases origin
    exact vals
  | headerNext q p e acts xs info st est prev a b last prior out into _ entering _ first _ _ _ _ _ _ _ same _ _ ih _ =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made know.formed.1 state)
    have ok := FormalsApart.formed_nexts know.formed state
    have old := (ih fn T state).2 e xs info est into entering
    obtain ⟨_, u, before, hu, cover⟩ := know.covered _ _ _ first
    rw [state] at before
    cases before
    rw [into] at made ok
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    subst made
    subst eq
    have well := acts_wellFormed laws (wf _ _ entering) ok.1.1.1
    have hw := (headerWF _ info _ well ok.1.1.2).2.2.2.2.2
    have vals := entry_next (input := st.applyAll acts) (prior := out) (a := b) (prev := prev)
      (info := info) (derives := R.derives src) old ⟨u, hu, covers_down laws hw cover⟩
      (fun v hv cv => (same v hv cv).2)
    refine ⟨header_entries laws _ well ok.1.1.2 vals, ?_⟩
    intro e' ys h s head origin
    rw [into] at head
    cases head
    have found : R.stateAt src e = some est := entering
    rw [found] at origin
    cases origin
    exact vals
  | continuation q p pre post info st a b c d prior args out params result into at_ _ taken _ _ _ _ rest ih =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made know.formed.1 state)
    have ok := FormalsApart.formed_nexts know.formed state
    rw [into] at made ok
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    subst made
    subst eq
    have same : p.fn = q.fn := incoming_fn know.reads (by rw [into]; exact List.mem_cons_self)
    have base := (ih (same.trans fn) st at_).1.acts laws taken (wf _ _ at_) ok.1.1
    have well := acts_wellFormed laws (wf _ _ at_) ok.1.1
    have called := (callWF _ info well ok.1.2).2
    have after := (base.call laws well ok.1.2 c result.held).acts laws rest called ok.2
    exact ⟨after.measures laws (acts_wellFormed laws called ok.2),
      by intro _ _ _ _ head; rw [into] at head; cases head⟩
  | invariant q p acts inv site st a b prior out into at_ _ taken _ _ _ ih =>
    intro fn T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made know.formed.1 state)
    have ok := FormalsApart.formed_nexts know.formed state
    rw [into] at made ok
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    subst made
    subst eq
    have same : p.fn = q.fn := incoming_fn know.reads (by rw [into]; exact List.mem_cons_self)
    have base := (ih (same.trans fn) st at_).1.acts laws taken (wf _ _ at_) ok.1.1
    have well := acts_wellFormed laws (wf _ _ at_) ok.1.1
    exact ⟨(base.invariant laws well _ inv site).measures laws (invWF _ inv site well).2,
      by intro _ _ _ _ head; rw [into] at head; cases head⟩
  | others p a b inputs _ entry place _ _ ih =>
    intro fn T state
    obtain ⟨base, loop⟩ := ih fn T state
    exact ⟨base.others entry place, loop⟩

end Kernel.LedAlike
