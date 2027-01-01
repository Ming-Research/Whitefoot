module

public import Whitefoot.CallProof.InputOperands
public import Whitefoot.CallProof.InputReach

/-!
# The private references of a member stay as its launch bound them

A launch gives a member a private reference to each binding outside it that it
can name, in a binding of the member's own activation. No statement has such a
name, so as long as rows name no such binding (`RowsClear`), no step writes one:
neither a row, nor what a control or an owed step writes, which an earlier
control named (`kept`), nor the results of an activation, which go to places
that the control which began it named (`tidy`). The slot then changes only where
its activation begins or ends (`slotKept`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel.CallProof.InputSlots

open InputOperands (Unplaced)

/-- A place that is in no member's private reference. -/
def Clear (p : Place) : Prop := ∀ a n, p.root ≠ .binding a ("%arg." ++ n)

theorem clear_binding {a : ActId} {x : String} (h : Unplaced x) : Clear (Place.binding a x) := by
  intro b n eq
  exact h.apart n (Root.binding.inj eq).2

theorem clear_root {p q : Place} (same : q.root = p.root) (h : Clear p) : Clear q := by
  intro a n
  rw [same]
  exact h a n

theorem copy_unplaced (i : Nat) : Unplaced (copyName i) := by
  intro p
  unfold copyName at p
  rw [String.toList_append] at p
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append copyPrefix.toList _) with a | a
  · exact absurd a (by decide +kernel)
  · exact absurd a (by decide +kernel)

theorem clear_copy {p : Place} (h : CopyRoot p.root) : Clear p := by
  obtain ⟨a, i, root⟩ := h
  intro b n eq
  exact (copy_unplaced i).apart n (Root.binding.inj (root.symm.trans eq)).2

theorem clear_discarded (a : ActId) : Clear (discardedResultPlace a) :=
  clear_binding (x := "%spawn-result") (by unfold Unplaced; decide +kernel)

theorem clear_kind (k : ObjKind) (o : ObjId) (path : Path) : Clear ⟨k.root o, path⟩ := by
  intro a n eq
  cases k <;> cases eq

theorem overlaps_root {p q : Place} (h : p.overlaps q = true) : p.root = q.root := by
  unfold Place.overlaps at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (ov_covers_iff.mp h).1.symm
  · exact (ov_covers_iff.mp h).1

variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p t : Nat}

/-- Before turn `p` the rows that run name no private reference of a member. -/
def RowsClear (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ q, q < p → ∀ s st fr store evs ctl, RunningFrame c env (ms q) s st fr →
    execRow st.reach (Code.rowAt c fr.point fr.act) (ms q).store [] = .ok store evs ctl →
      (∀ a ∈ RowEvent.accesses evs, Clear a.place) ∧ ∀ d ∈ ctl.places, Clear d

theorem reached_clear (reach : Reaches c env (Machine.start c) (ms t)) {y : Strand P} (hy : y ∈ (ms t).strands)
    {q : Place} (h : Clear q) : Clear (y.reached q) := by
  rcases reached_or_copy reach hy q with same | copy
  · rw [same]
    exact h
  · exact clear_copy copy

/-- A place that an earlier control named is in no private reference. -/
theorem named_clear (run : RunTo c env ms p) (rows : RowsClear c env ms p) (le : t ≤ p)
    {names : Control P → List Place} (sub : ∀ ctl, ∀ q ∈ names ctl, q ∈ ctl.places) {a : ActId} {d : Place}
    (h : NamedAt names c env ms t a d) : Clear d := by
  obtain ⟨j, s, st, fr, ctl, less, _, ⟨running, store, evs, ran⟩, _, z, mem, eq⟩ := h
  have lt := Nat.lt_of_lt_of_le less le
  rw [eq]
  exact reached_clear (run.started (Nat.le_of_lt lt)) (List.mem_of_find?_eq_some running.2.2.1)
    ((rows j lt s st fr store evs ctl running ran).2 z (sub ctl z mem))

/-- The places a strand keeps for the results of its activations, and for the
cells it will join. -/
structure Tidy (y : Strand P) : Prop where
  dests : ∀ h ∈ y.frames, ∀ q ∈ h.dests, Clear q
  cells : ∀ ids cells k, y.mode = .joining ids cells k → ∀ x ∈ cells, Clear x.cell

theorem tidy (run : RunTo c env ms p) (rows : RowsClear c env ms p) :
    ∀ t, t ≤ p → ∀ y ∈ (ms t).strands, Tidy y := by
  intro t
  induction t with
  | zero =>
    intro _ y mem
    rw [run.1] at mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨fun h hh q hq => ?_, fun _ _ _ e => (by cases e)⟩
    rw [List.mem_singleton.mp hh] at hq
    cases hq
  | succ t ih =>
    intro upto y mem
    have less : t < p := upto
    have reach := run.started (Nat.le_of_lt less)
    have old := ih (Nat.le_of_lt less)
    obtain ⟨src, step⟩ := run.2 t less
    rcases step_turn reach step with keep | ⟨x, look, keep | ⟨X, _, _, _, turn, all⟩⟩
    · exact old y (keep y mem)
    · exact old y (keep y mem)
    have was := old x (List.mem_of_find?_eq_some look)
    rcases all y mem with rfl | ⟨here, _⟩ | ⟨_, mode, _, g, frames, dests, _, _⟩
    · rcases turn with ⟨f, fs, store, evs, ctl, ran, turn⟩ | turn
      · have clear := (rows t less _ x f store evs ctl
          ⟨reach, LateSteps.goingBefore step, look, ran.owes, ran.mode, fs, ran.frames⟩ ran.row).2
        have top : ∀ q ∈ f.dests, Clear q := was.dests f (by rw [ran.frames]; exact List.mem_cons_self)
        have below : ∀ h ∈ fs, ∀ q ∈ h.dests, Clear q := fun h hh =>
          was.dests h (by rw [ran.frames]; exact List.mem_cons_of_mem _ hh)
        refine ⟨?_, fun ids cells k mode x hx => ?_⟩
        · have R := turn.frames
          generalize y.frames = L at R ⊢
          intro h hh
          cases R with
          | goes _ _ _ =>
            rcases List.mem_cons.mp hh with rfl | hh
            · exact top
            · exact below h hh
          | called _ _ _ dests _ _ =>
            rcases List.mem_cons.mp hh with rfl | hh
            · exact fun q hq => clear q (InputReach.callWrites_places (dests q hq))
            · rcases List.mem_cons.mp hh with rfl | hh
              · exact top
              · exact below h hh
          | members _ _ each _ =>
            rcases List.mem_append.mp hh with hh | hh
            · rw [(each h hh).2.1]
              exact fun _ no => absurd no List.not_mem_nil
            · rcases List.mem_cons.mp hh with rfl | hh
              · exact top
              · exact below h hh
          | returned _ => exact below h hh
          | replaced _ _ dests _ _ =>
            rcases List.mem_cons.mp hh with rfl | hh
            · rw [dests]
              exact top
            · exact below h hh
        · rcases turn.cells ids cells k mode with empty | ⟨_, members, next, is⟩
          · rw [empty] at hx
            cases hx
          · refine clear x.cell ?_
            rw [is]
            exact List.mem_map.mpr ⟨x, hx, rfl⟩
      · refine ⟨?_, fun ids cells k mode => was.cells ids cells k (turn.joins ids cells k mode).1⟩
        rcases turn.frames with same | ⟨f, fs, pt, before, now⟩
        · rw [same]
          exact was.dests
        · intro h hh
          rw [now] at hh
          rcases List.mem_cons.mp hh with rfl | hh
          · exact was.dests f (by rw [before]; exact List.mem_cons_self)
          · exact was.dests h (by rw [before]; exact List.mem_cons_of_mem _ hh)
    · exact old y here
    · refine ⟨fun h hh q hq => ?_, fun _ _ _ e => ?_⟩
      · rw [frames] at hh
        rw [List.mem_singleton.mp hh, dests] at hq
        cases hq
      · rw [mode] at e
        cases e

/-- What a step writes is in no private reference. -/
theorem written_clear (run : RunTo c env ms p) (rows : RowsClear c env ms p) (lt : t < p) {k : Nat} {s : StrandId}
    {a : Access} (here : (stepAccesses (ms t) (ms (t + 1)))[k]? = some (s, a)) (writes : a.writes = true) :
    Clear a.place := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨_, _, y, look, why⟩ := cause reach step here
  have hy : y ∈ (ms t).strands := List.mem_of_find?_eq_some look
  have K := kept run t le y hy
  have T := tidy run rows t le y hy
  have calls : ∀ {b : ActId} {d : Place}, NamedAt Control.callWrites c env ms t b d → Clear d :=
    fun h => named_clear run rows le (fun _ _ => InputReach.callWrites_places) h
  have owns : ∀ {b : ActId} {d : Place}, NamedAt Control.ownPlaces c env ms t b d → Clear d :=
    fun h => named_clear run rows le (fun _ _ => InputReach.ownPlaces_places) h
  cases why with
  | @row f fs store evs ctl ran at_ =>
    obtain ⟨raw, atRaw, rfl⟩ := Option.map_eq_some_iff.mp at_
    exact (rows t lt s y f store evs ctl
      ⟨reach, LateSteps.goingBefore step, look, ran.owes, ran.mode, fs, ran.frames⟩ ran.row).1 raw
        (List.mem_of_getElem? atRaw)
  | @control f fs store evs ctl ran made _ =>
    have clear := (rows t lt s y f store evs ctl
      ⟨reach, LateSteps.goingBefore step, look, ran.owes, ran.mode, fs, ran.frames⟩ ran.row).2
    cases made with
    | named q mem _ =>
      exact reached_clear reach hy
        (clear q (mem.elim InputReach.callWrites_places InputReach.ownPlaces_places))
    | closed q mem _ => exact reached_clear reach hy (clear q (InputReach.ownPlaces_places mem))
    | returned q mem _ _ _ =>
      exact reached_clear reach hy (T.dests f (by rw [ran.frames]; exact List.mem_cons_self) q mem)
    | discarded _ _ => exact clear_discarded _
    | created kind _ _ _ _ _ => exact clear_kind kind _ _
  | late made =>
    cases made with
    | release owes =>
      rcases K.owed _ (by rw [owes]; exact List.mem_cons_self) with ⟨k, o, eq, _⟩ | ⟨b, _, h | eq⟩
      · rw [eq]
        exact clear_kind k o []
      · exact owns h
      · rw [eq]
        exact clear_discarded b
    | emptied _ _ => exact clear_kind _ _ _
    | given owes =>
      obtain ⟨b, _, h⟩ := K.owed _ (by rw [owes]; exact List.mem_cons_self)
      exact owns h
    | copied b i _ _ _ _ _ => exact clear_copy ⟨b, i, rfl⟩
    | reduced _ mode mem at_ _ =>
      obtain ⟨_, cell, found, of_⟩ := joinedParts_of mem
      rw [at_]
      refine reached_clear reach hy (clear_root ?_ (T.cells _ _ _ mode cell (List.mem_of_getElem? found)))
      exact of_.2.2.root
    | joined _ mode mem there to _ =>
      obtain ⟨f, rest, _, kids⟩ := K.joins _ _ _ mode
      exact calls (kids _ mem _ (List.mem_of_find?_eq_some there) (Lineage.foundId there) _ to)
    | word _ _ root =>
      intro b n eq
      have no := root.symm.trans eq
      cases no
    | test _ _ _ tested mem =>
      have read := StepWalk.evalTest_reads tested (fun _ h => by cases h) a mem
      simp [Access.writes, read] at writes
    | resumed _ mode _ =>
      obtain ⟨f, rest, _, named⟩ := K.hosts _ _ _ _ _ mode
      exact calls (named _ List.mem_cons_self)
    | produced mode mem _ =>
      obtain ⟨f, rest, _, named⟩ := K.hosts _ _ _ _ _ mode
      exact calls (named _ (List.mem_cons_of_mem _ mem))

/-- **A private reference stays through a step that neither begins nor ends its
activation.** -/
theorem slotKept (run : RunTo c env ms p) (rows : RowsClear c env ms p) (lt : t < p) {a : ActId}
    (old : a ∈ (ms t).store.acts) (new : a ∈ (ms (t + 1)).store.acts) (n : String) :
    (ms (t + 1)).store.root? (.binding a ("%arg." ++ n)) = (ms t).store.root? (.binding a ("%arg." ++ n)) := by
  have reach := run.started (Nat.le_of_lt lt)
  obtain ⟨src, step⟩ := run.2 t lt
  show (ms (t + 1)).store.get? ⟨.binding a ("%arg." ++ n), []⟩ = (ms t).store.get? ⟨.binding a ("%arg." ++ n), []⟩
  apply Classical.byContradiction
  intro diff
  rcases frameWrites _ _ c env _ _ src _ reach step diff with ⟨e, he, x, kind, writes, over⟩ | ⟨b, name, root, changed⟩
  · have mem : (e.strand, x) ∈ stepAccesses (ms t) (ms (t + 1)) := by
      unfold stepAccesses
      exact List.mem_filterMap.mpr ⟨e, he, by simp only [kind]⟩
    obtain ⟨k, here⟩ := List.mem_iff_getElem?.mp mem
    exact written_clear run rows lt here writes a n (overlaps_root over)
  · obtain ⟨rfl, _⟩ := Root.binding.inj root
    exact changed ⟨fun _ => new, fun _ => old⟩

/-- **A private reference stays as long as its activation does.** -/
theorem slotStays (run : RunTo c env ms p) (rows : RowsClear c env ms p) {j : Nat} {a : ActId} (n : String) :
    ∀ t, j ≤ t → t ≤ p → (∀ i, j ≤ i → i ≤ t → a ∈ (ms i).store.acts) →
      (ms t).store.root? (.binding a ("%arg." ++ n)) = (ms j).store.root? (.binding a ("%arg." ++ n)) := by
  intro t
  induction t with
  | zero =>
    intro le _ _
    obtain rfl := Nat.le_zero.mp le
    rfl
  | succ t ih =>
    intro le upto live
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · have before : j ≤ t := Nat.le_of_lt_succ lt
      exact (slotKept run rows upto (live t before (Nat.le_succ t)) (live (t + 1) le (Nat.le_refl _)) n).trans
        (ih before (Nat.le_of_succ_le upto) fun i lo hi => live i lo (Nat.le_succ_of_le hi))
    · rfl

#print axioms tidy
#print axioms slotStays

end Kernel.CallProof.InputSlots
