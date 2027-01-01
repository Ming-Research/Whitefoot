module

public import Whitefoot.Reachability

/-!
# Every object has the walk its creation gave (part L4)

A creation records its object and its walk together (`create`), and no step
removes either, so the machine's two lists name the same objects in the same
order. The end of life of an object reads its walk, so it always finds one
(`OwnProofs/Stops.lean`). It holds of any code, by the walk over the
operations a step composes (`StepWalk`).
-/

@[expose] public section


namespace Kernel
namespace ObjectWalks

variable {C P : Type} {a m n : Machine P} {y : StrandId} {hs : List ObjId} {x : ObjId} {p q : Place}
  {pend : List Pending} {receiver : Option Place} {walk : Owned → List ObjId}

/-- The machine records a walk for each object it records, in order. -/
def Keyed (m : Machine P) : Prop := m.objects.map Prod.fst = m.walks.map Prod.fst

theorem Keyed.keep (h : Keyed m) (objects : n.objects = m.objects) (walks : n.walks = m.walks) : Keyed n := by
  unfold Keyed at h ⊢
  rw [objects, walks]
  exact h

theorem Keyed.emit (h : Keyed m) (y : StrandId) (ks : List EvKind) : Keyed (m.emit y ks) := by
  unfold Machine.emit
  split <;> exact h

theorem Keyed.touch (h : Keyed m) (x : ObjId) (v : Obj) : Keyed (m.setObj x v) := by
  have keys : (m.setObj x v).objects.map Prod.fst = m.objects.map Prod.fst := by
    simp only [Machine.setObj, List.map_map]
    apply List.map_congr_left
    rintro ⟨i, b⟩ _
    simp only [Function.comp_apply]
    split <;> rfl
  unfold Keyed at h ⊢
  rw [keys]
  exact h

theorem Keyed.write (h : Keyed m) {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) : Keyed n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ _
    cases ok
    exact Keyed.emit (m := { m with store := t }) (h.keep rfl rfl) y _
  · cases ok

theorem Keyed.handle (h : Keyed m) (ok : endHandle m y x receiver = .ok (n, pend)) : Keyed n := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · rename_i ob look
    split at ok
    · cases ok
    · have next : Keyed ((m.setObj x { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit
          y [.handleEnd x]) := (h.touch _ _).emit _ _
      split at ok
      · cases ok
        exact next
      · cases ok
        exact next

theorem Keyed.handles : ∀ {os : List ObjId} {m n : Machine P} {pend : List Pending},
    Keyed m → endHandles m y os = .ok (n, pend) → Keyed n
  | [], _, _, _, h, ok => by
    cases ok
    exact h
  | o :: os, m, n, pend, h, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact Keyed.handles (h.handle first) rest

theorem Keyed.complete : ∀ {os : List ObjId} {m n : Machine P} {pend : List Pending},
    Keyed m → completeStatement m y os = .ok (n, pend) → Keyed n
  | [], _, _, _, h, ok => by
    cases ok
    exact h
  | o :: os, m, n, pend, h, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact Keyed.complete ((h.emit y [.atomicEnd o]).handle first) rest

theorem Keyed.begin (h : Keyed m) (ok : beginStatement m y x = .ok n) : Keyed n := by
  unfold beginStatement at ok
  split at ok
  · split at ok
    · cases ok
      exact (h.touch _ _).emit _ _
    · cases ok
  · cases ok

theorem Keyed.share (h : Keyed m) (ok : Kernel.share m y hs x p = .ok n) : Keyed n := by
  unfold Kernel.share at ok
  split at ok
  · split at ok
    · exact ((h.touch _ _).emit _ _).write ok
    · cases ok
  · cases ok

theorem Keyed.close (h : Keyed m) (ok : Kernel.close m y hs p q = .ok (n, pend)) : Keyed n := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i o t _ _ _ _
    exact Keyed.handle (Keyed.emit (m := { m with store := t }) (h.keep rfl rfl) y _) ok
  · cases ok
  · cases ok

theorem Keyed.release (h : Keyed m) (ok : Kernel.release walk m y p = .ok (n, pend)) : Keyed n := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i held t _ _
    have next : Keyed (({ m with store := t } : Machine P).emit y
        [.access { kind := .consume, place := p }]) :=
      Keyed.emit (m := { m with store := t }) (h.keep rfl rfl) y _
    cases held with
    | owned v =>
      simp only at ok
      split at ok
      · exact Keyed.handles next ok
      · exact Keyed.handles (next.emit y _) ok
    | _ =>
      cases ok
      exact next
  · cases ok

theorem Keyed.life (h : Keyed m) (ok : endOfLife m y x receiver = .ok (n, pend)) : Keyed n := by
  simp only [endOfLife] at ok
  split at ok
  · cases ok
  · rename_i ob look
    have next : Keyed ((m.setObj x { ob with live := false }).emit y
        [.endOfLife x receiver.isSome]) := (h.touch _ _).emit _ _
    split at ok
    · cases ok
    · cases receiver with
      | none =>
        simp only at ok
        split at ok
        · cases ok
          exact next
        · cases ok
      | some r =>
        simp only at ok
        split at ok
        · cases ok
        · split at ok
          · cases ok
          · split at ok
            · cases ok
            · rename_i t _
              cases ok
              exact Keyed.emit (m := { ((m.setObj x { ob with live := false }).emit y
                [.endOfLife x (some r).isSome]) with store := t }) (next.keep rfl rfl) y _

/-- A creation appends its object and its walk. -/
theorem Keyed.create (h : Keyed m) {k : ObjKind} {v : Owned}
    (ok : Kernel.create m y hs x k walk v p = .ok n) : Keyed n := by
  simp only [Kernel.create] at ok
  refine Keyed.write (Keyed.emit ?_ _ _) ok
  unfold Keyed at h ⊢
  simp only [List.map_append, List.map_cons, List.map_nil, h]

theorem Keyed.claims : ∀ (accs : List Access) {m : Machine P}, Keyed m → Keyed (m.noteClaims accs)
  | [], _, h => h
  | acc :: accs, m, h => by
    rw [FrameStep.noteClaims_cons]
    refine Keyed.claims accs ?_
    simp only [Machine.noteClaims, List.foldl]
    cases acc.claim <;> cases acc.place.root <;> dsimp only
    all_goals first
      | exact h
      | (rename_i w
         cases m.obj? w with
         | none => exact h
         | some ob => exact h.touch _ _)

theorem Keyed.launch (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Keyed m →
      Keyed (startMembers m y o site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    exact Keyed.launch y o site cells r rest _ (k + 1)
      (Keyed.emit (m := startBase m y o site cells r k entry args) (h.keep rfl rfl) y _)

theorem Keyed.inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Keyed m →
      Keyed (inOrderMembers m o site k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [inOrderMembers_cons]
    exact Keyed.inOrder o site rest _ (k + 1) (h.keep rfl rfl)

theorem Keyed.reduce (h : Keyed m) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Keyed n := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | exact (h.emit _ _).write ok
    | (cases ok; exact h.emit _ _)

theorem Keyed.reductions {r : StrandReach} {acts : List ActId} {cells : List Cell} {m n : Machine P} {i : Nat}
    (h : Keyed m) (ok : reduceCells m y r acts i cells = .ok n) : Keyed n :=
  reduceCells_keeps (R := Keyed) ok (fun _ _ => h.emit _ _) (fun _ _ _ _ g first => g.reduce first)

theorem Keyed.results {r : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, Keyed m → joinResults m y r ids = .ok n → Keyed n
  | [], _, _, h, ok => by
    cases ok
    exact h
  | i :: is, m, n, h, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact Keyed.results h ok
      | (rename_i _ hw; exact Keyed.results (h.write hw) ok)

theorem Keyed.pending (h : Keyed m) {st : Strand P} {owed : Pending} {es : List Effect}
    (ok : pendingStep m st owed = .next n es) : Keyed n := by
  cases owed <;> simp only [pendingStep] at ok <;> split at ok
  all_goals first
    | (cases ok; done)
    | (rename_i hr; cases ok; exact (h.release hr).keep rfl rfl)
    | (rename_i he; cases ok; exact (h.life he).keep rfl rfl)
    | (cases ok; exact (h.emit _ _).keep rfl rfl)

theorem stepWalk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (fun _ m : Machine P => Keyed m) where
  pending := fun h _ ok _ _ _ _ _ _ => h.pending ok
  row := by
    intro a r code t evs ctl y _ h _ _
    exact Keyed.claims _ (Keyed.emit (m := { a with store := t }) (h.keep rfl rfl) y _)
  set := fun h _ _ _ _ _ _ _ _ => h.keep rfl rfl
  emit := fun h _ _ => h.emit _ _
  ended := fun h => h.keep rfl rfl
  drop := fun h _ _ => h.keep rfl rfl
  note := fun h => h.keep rfl rfl
  write := fun h ok _ => h.write ok
  counts := fun h _ _ _ _ => h.keep rfl rfl
  call := by
    intro a m y o args h _ _
    exact Keyed.keep (Keyed.emit
      (m := { m with store := bindArgs m.store (o, (m.counts o).acts) args }) (h.keep rfl rfl) y _) rfl rfl
  start := by
    intro a m y o entry args dest walk h _ _ _
    refine Keyed.emit ?_ _ _
    exact h.keep rfl rfl
  launch := fun h _ _ => Keyed.launch _ _ _ _ _ _ _ _ h
  inOrder := fun h _ _ => Keyed.inOrder _ _ _ _ _ h
  create := fun h _ ok _ _ _ => (h.create ok).keep rfl rfl
  share := fun h ok _ _ => h.share ok
  close := fun h ok _ _ _ _ _ _ _ _ _ _ => (h.close ok).keep rfl rfl
  begin := fun h ok _ => h.begin ok
  complete := fun h ok _ _ _ _ _ _ _ _ => (h.complete ok).keep rfl rfl
  reduce := fun h ok _ => h.reductions ok
  results := fun h ok _ => h.results ok
  guardReturn := fun h _ _ _ _ _ _ _ _ _ _ _ _ _ ok =>
    h.keep (StepWalk.finish_tables ok).1 (StepWalk.finish_tables ok).2
  commit := fun h => h.keep rfl rfl

theorem host (s : StrandId) : HostWalk s (fun _ m : Machine P => Keyed m) where
  mark := fun h => h.keep rfl rfl
  produced := fun _ h _ _ _ => h.keep rfl rfl
  hostEnded := fun h => h.keep rfl rfl

theorem start [Code C P] (c : C) : Keyed (Machine.start c : Machine P) := by
  simp only [Keyed, Machine.start, Machine.startAt, List.map_map, Function.comp_def]

theorem reached [Code C P] {c : C} {env : Env} (path : Reaches c env (Machine.start c) m) : Keyed m := by
  refine reaches_invariant Keyed (start c) ?_ path
  intro u v src _ h step
  exact (stepWalk c env src.concerns).source (host src.concerns) h step

/-- An object the machine records has a walk. -/
theorem Keyed.walk? (h : Keyed m) {o : ObjId} {v : Obj} (found : m.obj? o = some v) :
    ∃ w, m.walk? o = some w := by
  unfold Machine.obj? at found
  obtain ⟨⟨i, b⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp found
  have key : i = o := by simpa using List.find?_some hf
  subst key
  have mem : i ∈ m.walks.map Prod.fst := by
    rw [← h]
    exact List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, rfl⟩
  obtain ⟨⟨j, w⟩, hw, rfl⟩ := List.mem_map.mp mem
  unfold Machine.walk?
  cases hz : m.walks.find? (·.1 == j) with
  | some e => exact ⟨e.2, rfl⟩
  | none =>
    have none := List.find?_eq_none.mp hz _ hw
    simp at none

end ObjectWalks

/-! ## At a machine of a run -/

section
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P}

theorem SeqRun.At.keyed (h : R.At m) : ObjectWalks.Keyed m := by
  refine h.invariant ObjectWalks.Keyed (ObjectWalks.start R.code) fun u v src here old goes => ?_
  exact StepWalk.goes (ObjectWalks.stepWalk R.code R.env src.concerns) (ObjectWalks.host src.concerns)
    old rfl rfl (here.steps goes) (fun _ _ k => k.keep rfl rfl) fun _ _ _ _ _ _ => old

end

end Kernel
