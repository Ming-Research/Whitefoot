import Whitefoot.DescribeProof.HeldReferences.ProjectedNumbers

/-! # Recovering the length from an act on a transfer

The prefix induction gets a read place, rather than the witness used
to prove the act in the first place. A field on a run has no element
address, so the number branch must have supplied that place.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
  {tg : RefTarget} {name ref : String} {ty : σ.Ty} {m : Place} {es ks : List Place}

theorem taken_run_number (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true) (resolves : TemporarySelects σ st v a.store ref)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, true⟩ es ks)) :
    ∃ ver, NumberFound st a v ref [.field "len"] tg ver ⟨m, es.length, ks⟩ := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨_, read⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have canon := canon_of_has wf (has_of_isVal read)
  obtain ⟨_, _, valid, t, p, selected, place, _⟩ := taken
  obtain rfl : t = tg := List.singleton_inj.mp (selected.symm.trans one)
  have immune := FormsProof.run_immutable (s := a.store) (t := t) held "len" []
  unfold throughReadPlace at place
  rcases orElse_cases place with other | found
  · cases immune.symm.trans other
  dsimp only at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨g, hg, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨u, hu, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨q, physical, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ver, hv, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨word, number, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, check, _⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨both, table⟩ := Bool.and_eq_true_iff.mp (of_guard_some check)
  obtain ⟨addr, keys⟩ := Bool.and_eq_true_iff.mp both
  have src : t.capture.source (st.canon ref) = st.canon ref ∧ t.capture.below = [] := by
    cases cap : t.capture <;> try exact ⟨rfl, rfl⟩
    rw [cap] at run
    cases run
  have actual := number
  dsimp only [State.rangeSource] at actual
  rw [src.1, src.2, canon, held] at actual
  obtain ⟨present, _, _, view⟩ := FormsProof.number_range (path := [.field "len"]) rfl actual
  obtain ⟨_, eq, size, _⟩ := view_count view
  have identity : word = ⟨m, es.length, ks⟩ := by
    obtain ⟨base, elements, selectors⟩ := Held.range.inj eq
    have map := (RunBase.mk.inj base).1
    rw [map, elements, selectors, ← size]
  rw [← identity]
  refine ⟨ver, one, valid, resolves, fun plain => ?_, fun no => absurd run (by simp [no]),
    .inl run, canon, hv, present, ⟨g, u, hg, hu, ?_, eq_of_beq keys⟩, table, immune, ?_, number⟩
  · rw [plain] at run
    cases run
  · rw [eq_of_beq addr]
    exact physical
  · intro r address
    dsimp only [State.rangeSource] at address
    rw [src.1, src.2, canon, held] at address
    cases address

/-- For a projected run the act itself supplies the table. Formation
also determines the type of the new reference node. -/
theorem taken_projected (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true) (resolves : TemporarySelects σ st v a.store ref)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, true⟩ es ks))
    (place : v.place tg.root = some m) (base : (st.rootVer tg.root).bind st.tyOf =
      (st.tyOf (st.canon ref)).bind σ.referent)
    {c : String} (proj : st.projectionOf tg.root = some c)
    (parent : contentIn (evalAll σ v st) c = some (.range ⟨m, true⟩ es ks))
    (path : tg.path = []) :
    let next := st.perform (.refPart name ref [.field "len"] ty)
    let word : EntriesWord := ⟨m, es.length, ks⟩
    contentIn (evalAll σ v next) (next.canon name) = some word.held ∧
      SelectsLength next v b.store (next.canon name) word.place ks (σ.int 64 false) ∧
      TypedName next v b.store (next.canon name) := by
  obtain ⟨ver, found⟩ := taken_run_number wf formed taken one run resolves held
  rw [found.number.version, Option.bind_some] at base
  obtain ⟨_, value, sel, there⟩ := projected_borrow laws wf formed found run held place base proj parent path
  rw [taken.1]
  refine ⟨value, sel, ?_⟩
  intro g t u content typed refers _
  obtain rfl := Option.some.inj (value.symm.trans content)
  obtain ⟨_, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed rfl
  let next := st.perform (.refPart name ref [.field "len"] ty)
  let ts := (st.targetsOf st.nodes.length ref).filterMap (st.partTarget (st.canon ref) [.field "len"])
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨fresh, _⟩, _⟩, _⟩, _⟩, each⟩ := formed
  have node : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ next.nodes := by
    change _ ∈ (st.addValue name (.ref ts) ty).nodes
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self
  rw [canon_of_has well.wellFormed (has_of_mem node)] at typed
  obtain rfl := Option.some.inj ((tyOf_of_mem (wf_parts well.wellFormed).1 node).symm.trans typed)
  have mem := (List.mem_filter.mp (show tg ∈ (st.targetsOf st.nodes.length ref).filter
    (RefTarget.selected v (evalAll σ v st)) by rw [one]; exact List.mem_cons_self)).1
  obtain ⟨part, made, ok⟩ := (Option.any_eq_true _ _).mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each tg mem)).2
  have cap : part.capture = .element (st.canon ref) [.field "len"] := by
    unfold State.partTarget at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
    cases hc : tg.capture <;> try rfl
    all_goals rw [hc] at run; cases run
  unfold State.placeFormed at ok
  rw [cap] at ok
  obtain ⟨source, type, view⟩ := run_view found run held
  obtain ⟨_, _, _, _, len⟩ := view_count view
  have eq := any_typed laws (Bool.and_eq_true_iff.mp ok).2 refers
  simp [State.placeTy, cap, type, len] at eq
  rw [← eq]
  exact there

end Kernel.DescribeProof.HeldReferences
