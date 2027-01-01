module

public import Whitefoot.ConcurrencyProof.JoinHistory

/-! # Values installed at an outer copy by completed inner work [WAIT-2]

Keep the actual puts alongside their events. Only the writes to the
selected binding need to be owned. In particular the final target of a
nested reduction may be the copy in an enclosing activation.
-/

@[expose] public section


namespace Kernel.JoinCopies
open FrameStep

variable {P : Type} {a m n : Machine P} {actor s : StrandId} {q p : Place}
  {hs : List ObjId} {v : Held} {r : StrandReach} {acts : List ActId}

structure CopyChanges (actor : StrandId) (a m : Machine P) (q : Place) : Prop where
  rel : FrameStep.Rel actor a m
  edits : Edits (fun p w => FrameStep.WrittenAt (stepEvents a m) p w ∧
    (p = q → ∃ v, w = some (.owned v))) q.root a.store m.store

namespace CopyChanges

theorem start (inv : Inv a) : CopyChanges actor a a q :=
  ⟨.refl inv, .refl⟩

theorem emit (h : CopyChanges actor a m q) (y : StrandId) (ks : List EvKind) :
    CopyChanges actor a (m.emit y ks) q := by
  refine ⟨h.rel.emit y ks, ?_⟩
  have trace : (m.emit y ks).trace.toList = m.trace.toList ++ emitted m y ks := by
    rw [emit_eq m y ks h.rel.now.record]
    exact trace_toList_append _ _
  rw [emit_store, stepEvents_extend h.rel.trace trace]
  exact h.edits.mono fun p w hw => ⟨FrameStep.WrittenAt.left p w hw.1, hw.2⟩

theorem write (h : CopyChanges actor a m q) (ok : lifecycleWrite m s hs p v = .ok n)
    (owned : p = q → ∃ u, v = .owned u) : CopyChanges actor a n q := by
  refine ⟨h.rel.write ok, ?_⟩
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t dfd put
  cases ok
  rw [emit_store]
  let acc : Access := { kind := .write, place := p }
  let ks := EvKind.ofWrite acc p v
  let u := { m with store := t }
  have trace : (u.emit s ks).trace.toList = m.trace.toList ++ emitted u s ks := by
    rw [emit_eq u s ks h.rel.now.record]
    exact trace_toList_append _ _
  change Edits (fun p w => FrameStep.WrittenAt (stepEvents a (u.emit s ks)) p w ∧
    (p = q → ∃ v, w = some (.owned v))) q.root a.store t
  rw [stepEvents_extend h.rel.trace trace]
  refine Edits.trans (h.edits.mono fun p w hw => ⟨FrameStep.WrittenAt.left p w hw.1, hw.2⟩)
    (Edits.of_put put ?_ _)
  obtain ⟨e, mem, kind⟩ := emitted_kind (m := u) (y := s) (access_mem_ofWrite acc p v)
  refine ⟨⟨e, List.mem_append_right _ mem, acc, kind, rfl, rfl, nofun⟩, fun eq => ?_⟩
  obtain ⟨value, rfl⟩ := owned eq
  exact ⟨value, rfl⟩

theorem pairs {ps : List (Place × Held)} (h : CopyChanges actor a m q)
    (ok : writePairs m s hs ps = .ok n)
    (owned : ∀ v, (q, v) ∈ ps → ∃ u, v = .owned u) : CopyChanges actor a n q := by
  induction ps generalizing m with
  | nil =>
    rw [writePairs] at ok
    cases ok
    exact h
  | cons pair ps ih =>
    obtain ⟨dest, value⟩ := pair
    rw [writePairs] at ok
    split at ok <;> try contradiction
    rename_i u first
    exact ih (h.write first (by rintro rfl; exact owned value List.mem_cons_self)) ok
      (fun v mem => owned v (List.mem_cons_of_mem _ mem))

theorem returned {ds : List Place} {vs : List Owned} (h : CopyChanges actor a m q)
    (ok : writePairs m s hs (ds.zip (vs.map Held.owned)) = .ok n) : CopyChanges actor a n q := by
  apply h.pairs ok
  intro v mem
  obtain ⟨u, _, eq⟩ := List.mem_map.mp (List.of_mem_zip mem).2
  exact ⟨u, eq.symm⟩

theorem part {x : CellPart} (h : CopyChanges actor a m q)
    (ok : reduceCell m s r acts x = .ok n) : CopyChanges actor a n q := by
  unfold reduceCell at ok
  dsimp only at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    exact (h.emit _ _).write ok (fun _ => ⟨_, rfl⟩)
  · split at ok
    · exact (h.emit _ _).write ok (fun _ => ⟨_, rfl⟩)
    · cases ok
      exact h.emit _ _

theorem reduced {cells : List Cell} (h : CopyChanges actor a m q)
    (ok : reduceCells m s r acts 0 cells = .ok n) : CopyChanges actor a n q :=
  reduceCells_each (R := fun u => CopyChanges actor a u q) ok
    (fun ks _ => h.emit s ks) (fun _ _ _ _ prior done => prior.part done)


theorem results {ids : List StrandId} (h : CopyChanges actor a m q)
    (ok : joinResults m s r ids = .ok n)
    (values : ∀ y st, m.strand? y = some st → ∀ v, st.result = some v → v.targets = none) :
    CopyChanges actor a n q := by
  induction ids generalizing m with
  | nil => cases ok; exact h
  | cons y ids ih =>
    rw [joinResults] at ok
    cases found : m.strand? y with
    | none => rw [found] at ok; exact ih h ok values
    | some st =>
      rw [found] at ok
      cases dest : st.resultTo with
      | none => simp only [dest] at ok; exact ih h ok values
      | some d =>
        cases result : st.result with
        | none => simp [dest, result] at ok
        | some value =>
          simp only [dest, result] at ok
          split at ok <;> try contradiction
          rename_i u first
          have own : ∃ v, value = .owned v := by
            have no := values y st found value result
            cases value <;> simp [Held.targets] at no ⊢
          apply ih (h.write first (fun _ => own)) ok
          simpa only [Machine.strand?, lifecycleWrite_strands first] using values

end CopyChanges

/-- Once a nested join has taken a step, even dropping its children
cannot remove a binding in the outer activation. -/
theorem joinedEdits {C : Type} [Code C P] {c : C} {env : Env} {last : Machine P}
    {st : Strand P} {ids : List StrandId} {cells : List Cell} {next : P}
    {z : StrandId} (state : Lineage.State c env last m)
    (reach : Reaches c env (Machine.start c) m) (step : stepBy c env m s = some n)
    (look : m.strand? s = some st) (pending : st.pending = [])
    (mode : st.mode = .joining ids cells next) (under : z <+: s) (x : CellPart) :
    Edits (fun p w => FrameStep.WrittenAt (stepEvents m n) p w ∧
      (p = x.copy (z, 0) → ∃ v, w = some (.owned v))) (x.copy (z, 0)).root m.store n.store := by
  obtain ⟨u, es, raw⟩ := stepBy_next step
  have done := ReplaySteps.commitOf step raw
  obtain ⟨live, ⟨t, found, active⟩, room⟩ := stepStrand_next_shape raw
  have eq := Option.some.inj (found.symm.trans look)
  subst t
  simp only [stepStrand, live, look, active, room, pending, mode, Bool.false_eq_true, ↓reduceIte] at raw
  split at raw <;> try contradiction
  split at raw <;> try contradiction
  rename_i mid first
  split at raw <;> try contradiction
  rename_i out second
  cases raw
  have changes := CopyChanges.start (actor := s) (q := x.copy (z, 0)) (inv_reaches reach (inv_start c))
  have red := (changes.emit _ _).reduced first
  have same := (Strands.reduceCells_strands _ _ _ _ first).trans (Machine.emit_strands _ _ _)
  have joined := red.results second (by
    intro y child get
    simp only [Machine.strand?, same] at get
    exact (state.get get).result.2)
  let acts : List ActId := ids.map fun y => (y, 0)
  let final := out.emit s (acts.flatMap (activationEnd out))
  have separate : ∀ act ∈ acts, ∀ name, (x.copy (z, 0)).root ≠ .binding act name := by
    intro act mem name eq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    have yz : z = y := (Prod.mk.inj (Root.binding.inj eq).1).1
    have sound := state.get look
    obtain ⟨_, j, child⟩ := (sound.joining _ _ _ mode).1 y hy
    rw [← Lineage.foundId look] at under
    have len := Lineage.lengthLe (ov_prefix_trans under sound.owner.under)
    rw [yz, child, List.length_append, List.length_singleton] at len
    omega
  rw [done]
  exact .same (joined.emit s (acts.flatMap (activationEnd out))).edits
    (SerialJoins.dropped_other (m := final) separate)

end Kernel.JoinCopies
