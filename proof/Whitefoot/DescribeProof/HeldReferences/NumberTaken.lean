module

public import Whitefoot.DescribeProof.HeldReferences.NumberTracking
public import Whitefoot.DescribeProof.HeldReferences.ProjectedNumbers

/-! # Recovering the length from an act on a transfer

The prefix induction gets a read place, rather than the witness used
to prove the act in the first place. A field on a run has no element
address, so the number branch must have supplied that place.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
  {tg : RefTarget} {name ref : String} {ty : σ.Ty} {m : Place} {es ks : List Place}

theorem taken_run_at (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks)) :
    ∃ ver, NumberAt st v a.store ref tg [.field "len"] ver ⟨m, es.length, ks⟩ := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨_, read⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have canon := canon_of_has wf (has_of_isVal read)
  obtain ⟨_, _, _, t, p, selected, place, _⟩ := taken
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
  refine ⟨ver, .inl run, canon, hv, present, ⟨g, u, hg, hu, ?_, eq_of_beq keys⟩, table, immune, ?_, number⟩
  · rw [eq_of_beq addr]
    exact physical
  · intro r address
    dsimp only [State.rangeSource] at address
    rw [src.1, src.2, canon, held] at address
    cases address

theorem taken_run_number (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true) (resolves : TemporarySelects σ st v a.store ref)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks)) :
    ∃ ver, NumberFound st a v ref [.field "len"] tg ver ⟨m, es.length, ks⟩ := by
  obtain ⟨ver, at_⟩ := taken_run_at wf formed taken one run held
  exact ⟨ver, one, taken.2.2.1, resolves, (by intro plain; rw [plain] at run; cases run),
    fun no => absurd run (by simp [no]), at_⟩

/-- Formation determines the type of the new reference to the length of a run of entries. -/
theorem run_length_type (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks)) {ver : String}
    (found : NumberAt st v a.store ref tg [.field "len"] ver ⟨m, es.length, ks⟩) :
    let next := st.perform (.refPart name ref [.field "len"] ty)
    ∀ t u, next.tyOf (next.canon name) = some t → σ.referent t = some u → σ.int 64 false = u := by
  dsimp only
  intro t u typed refers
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
  obtain ⟨source, type, view⟩ := run_view_at found run held
  obtain ⟨_, _, _, _, len⟩ := view_count view
  have eq := any_typed laws (Bool.and_eq_true_iff.mp ok).2 refers
  simp [State.placeTy, cap, type, len] at eq
  exact eq

/-- For a projected run the act itself supplies the table. Formation
also determines the type of the new reference node. -/
theorem taken_projected_data (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks))
    (place : v.place tg.root = some m) (base : (st.rootVer tg.root).bind st.tyOf =
      (st.tyOf (st.canon ref)).bind σ.referent)
    {c : String} (proj : st.projectionOf tg.root = some c)
    (parent : contentIn (evalAll σ v st) c = some (.range ⟨m, none⟩ es ks))
    (path : tg.path = []) (apart : (Held.range ⟨m, none⟩ es ks).holds (m.below [Layout.lengths, es.length]) = false) :
    let next := st.perform (.refPart name ref [.field "len"] ty)
    let word : EntriesWord := ⟨m, es.length, ks⟩
    contentIn (evalAll σ v next) (next.canon name) = some word.held ∧
      SelectsLength next v b.store (next.canon name) word.place ks (σ.int 64 false) ∧
      TypedName next v b.store (next.canon name) ∧
      (∀ t u, next.tyOf (next.canon name) = some t → σ.referent t = some u → σ.int 64 false = u) ∧
      ∀ t ∈ (next.targetsOf next.nodes.length (next.canon name)).filter (RefTarget.selected v (evalAll σ v next)),
        t.path = [] ∧ t.root = tg.root ∧ t.projection = st.projectionOf tg.root := by
  obtain ⟨ver, found⟩ := taken_run_at wf formed taken one run held
  rw [found.version, Option.bind_some] at base
  obtain ⟨_, value, sel, there, empty⟩ := projected_borrow_at laws wf formed one taken.2.2.1 found run held
    place base proj parent path apart
  rw [taken.1]
  refine ⟨value, sel, ?_⟩
  have type := run_length_type laws wf formed one run held found
  refine ⟨fun g t u content typed refers _ => ?_, type, empty⟩
  obtain rfl := Option.some.inj (value.symm.trans content)
  rw [← type t u typed refers]
  exact there

theorem taken_projected_tracks (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks))
    (place : v.place tg.root = some m) (base : (st.rootVer tg.root).bind st.tyOf =
      (st.tyOf (st.canon ref)).bind σ.referent)
    {c : String} (proj : st.projectionOf tg.root = some c)
    (parent : contentIn (evalAll σ v st) c = some (.range ⟨m, none⟩ es ks))
    (path : tg.path = []) {A : Place → σ.Ty → Prop}
    (separate : ∀ y ∈ es, y.overlaps (m.below [Layout.lengths, es.length]) = false)
    (beside : Wordlike σ b.store A (m.below [Layout.lengths])) :
    let next := st.perform (.refPart name ref [.field "len"] ty)
    let word : EntriesWord := ⟨m, es.length, ks⟩
    contentIn (evalAll σ v next) (next.canon name) = some word.held ∧
      SelectsLength next v b.store (next.canon name) word.place ks (σ.int 64 false) ∧
      TypedName next v b.store (next.canon name) ∧
      TracksNumber next v b.store A (next.canon name) := by
  have apart : (Held.range ⟨m, none⟩ es ks).holds (m.below [Layout.lengths, es.length]) = false := by
    refine List.any_eq_false.mpr fun y hy over => ?_
    exact absurd (Bool.or_eq_true_iff.mpr (.inl over)) (Bool.eq_false_iff.mp (separate y hy))
  obtain ⟨value, sel, typed, type, empty⟩ :=
    taken_projected_data laws wf formed taken one run held place base proj parent path apart
  obtain ⟨quiet, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed rfl
  have has : st.has c = true := by
    cases e : st.has c with
    | true => rfl
    | false => rw [contentIn_of_not_has e] at parent; cases parent
  refine ⟨value, sel, typed, _, _, value, fun t u ht hr _ => ?_⟩
  rw [← type t u ht hr]
  refine ⟨sel, fun y mem => ⟨?_, fun z eq => ?_⟩⟩
  · obtain ⟨nil, root, recorded⟩ := empty y mem
    refine ⟨nil, ?_, c, _, ?_, (content_kept wf well.wellFormed quiet.adds.nodes (fun _ _ => rfl) has).trans parent, separate⟩
    all_goals unfold State.projectionOf; rw [quiet.formal?, root]
    · exact recorded
    · exact proj
  · obtain rfl := Kernel.WaysKept.MapPaths.held_inj (w := z)
      (show z.held = (EntriesWord.mk m es.length ks).held from eq)
    exact beside

theorem taken_projected (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true) (_resolves : TemporarySelects σ st v a.store ref)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks))
    (place : v.place tg.root = some m) (base : (st.rootVer tg.root).bind st.tyOf =
      (st.tyOf (st.canon ref)).bind σ.referent)
    {c : String} (proj : st.projectionOf tg.root = some c)
    (parent : contentIn (evalAll σ v st) c = some (.range ⟨m, none⟩ es ks))
    (path : tg.path = []) (apart : (Held.range ⟨m, none⟩ es ks).holds (m.below [Layout.lengths, es.length]) = false) :
    let next := st.perform (.refPart name ref [.field "len"] ty)
    let word : EntriesWord := ⟨m, es.length, ks⟩
    contentIn (evalAll σ v next) (next.canon name) = some word.held ∧
      SelectsLength next v b.store (next.canon name) word.place ks (σ.int 64 false) ∧
      TypedName next v b.store (next.canon name) := by
  obtain ⟨value, sel, typed, _⟩ := taken_projected_data laws wf formed taken one run held place base proj parent path apart
  exact ⟨value, sel, typed⟩

end Kernel.DescribeProof.HeldReferences
