import Whitefoot.ConcurrencyProof.ReplayOwed
import Whitefoot.ConcurrencyProof.MemberPlaceFrame

/-! # The write that creates an object's root (#1679)

The step that gives an object its record also writes the object's whole root,
the root its kind names, and no later step changes the kind. So along a
strand's run alone, each object the last machine records was recorded at the
first, with the same kind, or the run's trace has the write of its whole
root (`alone`). The replay of a child reads this write when the object's
root is released (`ReplayRelease.lean`). The step's events also hold the
object's creation, which the exchange of two steps reads (`created`,
`StepSquare.lean`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ObjectBirths

variable {C P : Type} {a b m n : Machine P}

/-- The write that gives object `o` of kind `k` its root. -/
def rootWrite (k : ObjKind) (o : ObjId) : Access := { kind := .write, place := ⟨k.root o, []⟩ }

/-- From `a` to `m` the trace grows; each object `m` records has its kind from
`a`, or its creation and its root's write are among the new events; and each
release walk is `a`'s or its object's creation is among them. -/
structure Births (a m : Machine P) : Prop where
  record : m.record = true
  events : ∃ es : List Event, m.trace.toList = a.trace.toList ++ es ∧
    (∀ o ob, m.obj? o = some ob → (∃ ob', a.obj? o = some ob' ∧ ob'.kind = ob.kind) ∨
      ((∃ e ∈ es, e.kind = .access (rootWrite ob.kind o)) ∧ ∃ e ∈ es, e.kind = .create o)) ∧
    ∀ o, m.walk? o = a.walk? o ∨ ∃ e ∈ es, e.kind = .create o

theorem Births.refl (record : m.record = true) : Births m m :=
  ⟨record, [], (List.append_nil _).symm, fun _ ob h => .inl ⟨ob, h, rfl⟩, fun _ => .inl rfl⟩

/-- The relation goes on where the trace grows by `new`, each object the
next machine records had its kind or is created among `new`, and so for each
release walk. -/
theorem Births.extend (h : Births a m) (record : n.record = true) (new : List Event)
    (trace : n.trace.toList = m.trace.toList ++ new)
    (kinds : ∀ o ob, n.obj? o = some ob → (∃ ob', m.obj? o = some ob' ∧ ob'.kind = ob.kind) ∨
      ((∃ e ∈ new, e.kind = .access (rootWrite ob.kind o)) ∧ ∃ e ∈ new, e.kind = .create o))
    (walks : ∀ o, n.walk? o = m.walk? o ∨ ∃ e ∈ new, e.kind = .create o) : Births a n := by
  obtain ⟨_, es, tr, born, walked⟩ := h
  refine ⟨record, es ++ new, by rw [trace, tr, List.append_assoc], fun o ob look => ?_, fun o => ?_⟩
  · rcases kinds o ob look with ⟨ob', look', kind⟩ | ⟨⟨e, he, kind⟩, e', he', made⟩
    · rcases born o ob' look' with ⟨ob'', look'', kind'⟩ | ⟨⟨e, he, kind'⟩, e', he', made⟩
      · exact .inl ⟨ob'', look'', kind'.trans kind⟩
      · exact .inr ⟨⟨e, List.mem_append_left _ he, by rw [← kind]; exact kind'⟩,
          e', List.mem_append_left _ he', made⟩
    · exact .inr ⟨⟨e, List.mem_append_right _ he, kind⟩, e', List.mem_append_right _ he', made⟩
  · rcases walks o with same | ⟨e, he, made⟩
    · rcases walked o with old | ⟨e, he, made⟩
      · exact .inl (same.trans old)
      · exact .inr ⟨e, List.mem_append_left _ he, made⟩
    · exact .inr ⟨e, List.mem_append_right _ he, made⟩

theorem Births.trans (h : Births a m) (g : Births m n) : Births a n := by
  obtain ⟨record, new, trace, kinds, walks⟩ := g
  exact h.extend record new trace kinds walks

/-- A machine with the same record, trace, objects and release walks. -/
theorem Births.keep (h : Births a m) (record : n.record = m.record) (trace : n.trace = m.trace)
    (objects : n.objects = m.objects) (walks : n.walks = m.walks) : Births a n :=
  h.extend (record.trans h.record) [] (by rw [trace, List.append_nil]) (fun o ob look =>
    .inl ⟨ob, by unfold Machine.obj? at look ⊢; rw [← objects]; exact look, rfl⟩) fun o =>
    .inl (by unfold Machine.walk?; rw [walks])

theorem Births.emit (h : Births a m) (y : StrandId) (ks : List EvKind) : Births a (m.emit y ks) :=
  h.extend ((Machine.emit_record _ _ _).trans h.record) _ (PlaceFrame.emit_trace m y ks h.record)
    (fun o ob look => .inl ⟨ob, by rw [← ReplayOwed.emit_obj m y ks o]; exact look, rfl⟩)
    fun o => .inl (ReplayOwed.emit_walk m y ks o)

/-- An object's record replaced by one of the same kind. -/
theorem Births.touch (h : Births a m) {x : ObjId} {old v : Obj} (look : m.obj? x = some old)
    (kind : v.kind = old.kind) : Births a (m.setObj x v) := by
  refine h.extend h.record [] (List.append_nil _).symm (fun o ob found => .inl ?_) fun _ => .inl rfl
  rw [ReplayOwed.obj_set] at found
  by_cases e : o = x
  · subst e
    rw [look] at found
    simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at found
    exact ⟨old, look, by rw [← found, kind]⟩
  · cases hm : m.obj? o with
    | none =>
      rw [hm] at found
      cases found
    | some w =>
      rw [hm] at found
      simp only [Option.map_some, e, ↓reduceIte, Option.some.injEq] at found
      exact ⟨w, rfl, by rw [found]⟩

/-! ## The operations a step composes -/

variable {y : StrandId} {hs : List ObjId} {x : ObjId} {p q : Place} {pend : List Pending}
  {receiver : Option Place} {walk : Owned → List ObjId}

theorem Births.write (h : Births a m) {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) :
    Births a n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ _
    cases ok
    exact Births.emit (m := { m with store := t }) (h.keep rfl rfl rfl rfl) y _
  · cases ok

theorem Births.handle (h : Births a m) (ok : endHandle m y x receiver = .ok (n, pend)) :
    Births a n := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · rename_i ob look
    split at ok
    · cases ok
    · have next : Births a ((m.setObj x { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit
          y [.handleEnd x]) := by
        apply Births.emit
        exact h.touch look rfl
      split at ok
      · cases ok
        exact next
      · cases ok
        exact next

theorem Births.handles : ∀ {os : List ObjId} {m n : Machine P} {pend : List Pending},
    Births a m → endHandles m y os = .ok (n, pend) → Births a n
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
        exact Births.handles (h.handle first) rest

theorem Births.complete : ∀ {os : List ObjId} {m n : Machine P} {pend : List Pending},
    Births a m → completeStatement m y os = .ok (n, pend) → Births a n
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
        exact Births.complete ((h.emit y [.atomicEnd o]).handle first) rest

theorem Births.begin (h : Births a m) (ok : beginStatement m y x = .ok n) : Births a n := by
  unfold beginStatement at ok
  split at ok
  · rename_i ob look
    split at ok
    · cases ok
      apply Births.emit
      exact h.touch look rfl
    · cases ok
  · cases ok

theorem Births.share (h : Births a m) (ok : Kernel.share m y hs x p = .ok n) : Births a n := by
  unfold Kernel.share at ok
  split at ok
  · rename_i ob look
    split at ok
    · refine Births.write ?_ ok
      apply Births.emit
      exact h.touch look rfl
    · cases ok
  · cases ok

theorem Births.close (h : Births a m) (ok : Kernel.close m y hs p q = .ok (n, pend)) :
    Births a n := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i o t _ _ _ _
    exact Births.handle (Births.emit (m := { m with store := t }) (h.keep rfl rfl rfl rfl) y _) ok
  · cases ok
  · cases ok

theorem Births.release (h : Births a m) (ok : Kernel.release walk m y p = .ok (n, pend)) :
    Births a n := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i held t _ _
    have next : Births a (({ m with store := t } : Machine P).emit y
        [.access { kind := .consume, place := p }]) :=
      Births.emit (m := { m with store := t }) (h.keep rfl rfl rfl rfl) y _
    cases held with
    | owned v =>
      simp only at ok
      split at ok
      · exact Births.handles next ok
      · exact Births.handles (next.emit y _) ok
    | _ =>
      cases ok
      exact next
  · cases ok

theorem Births.life (h : Births a m) (ok : endOfLife m y x receiver = .ok (n, pend)) :
    Births a n := by
  simp only [endOfLife] at ok
  split at ok
  · cases ok
  · rename_i ob look
    have next : Births a ((m.setObj x { ob with live := false }).emit y
        [.endOfLife x receiver.isSome]) := by
      apply Births.emit
      exact h.touch look rfl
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
              exact Births.emit (m := { ((m.setObj x { ob with live := false }).emit y
                [.endOfLife x (some r).isSome]) with store := t }) (next.keep rfl rfl rfl rfl) y _

/-- A creation: the object's record comes with the write of its root. -/
theorem Births.create (h : Births a m) {k : ObjKind} {v : Owned}
    (ok : Kernel.create m y hs x k walk v p = .ok n) : Births a n := by
  simp only [Kernel.create] at ok
  refine Births.write ?_ ok
  let N : Machine P :=
    { m with store := m.store.setRoot (k.root x) (some (.owned v)),
             objects := m.objects ++ [(x, { kind := k, handles := 1 })],
             walks := m.walks ++ [(x, walk)] }
  have hr : N.record = true := h.record
  show Births a (N.emit y [.create x, .access (rootWrite k x)])
  refine h.extend ((Machine.emit_record _ _ _).trans hr) _ (PlaceFrame.emit_trace N y _ hr) ?_ ?_
  rotate_left
  · intro o
    rw [ReplayOwed.emit_walk]
    by_cases e : x = o
    · subst e
      exact .inr ⟨_, List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩, rfl⟩
    · left
      show ((m.walks ++ [((x, walk) : ObjId × (Owned → List ObjId))]).find?
          (fun p : ObjId × (Owned → List ObjId) => p.1 == o)).map
            (fun p : ObjId × (Owned → List ObjId) => p.2) =
        (m.walks.find? (fun p : ObjId × (Owned → List ObjId) => p.1 == o)).map
          (fun p : ObjId × (Owned → List ObjId) => p.2)
      cases hf : m.walks.find? (·.1 == o) with
      | some p => rw [FrameStep.find?_append_some hf]
      | none =>
        rw [FrameStep.find?_append_none hf]
        have miss : (x == o) = false := by simp [e]
        simp [List.find?, miss]
  intro o ob found
  rw [ReplayOwed.emit_obj] at found
  have found' : ((m.objects ++ [((x, { kind := k, handles := 1 }) : ObjId × Obj)]).find?
      (·.1 == o)).map (·.2) = some ob := found
  cases old : m.objects.find? (·.1 == o) with
  | some pair =>
    left
    rw [FrameStep.find?_append_some old] at found'
    exact ⟨ob, by unfold Machine.obj?; rw [old]; exact found', rfl⟩
  | none =>
    right
    rw [FrameStep.find?_append_none old] at found'
    by_cases e : x = o
    · subst e
      simp only [List.find?, beq_self_eq_true, Option.map_some, Option.some.injEq] at found'
      subst found'
      exact ⟨⟨_, List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩, rfl⟩,
        _, List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩, rfl⟩
    · have miss : (x == o) = false := by simp [e]
      simp [List.find?, miss] at found'

theorem Births.claims : ∀ (accs : List Access) {m : Machine P}, Births a m →
    Births a (m.noteClaims accs)
  | [], _, h => h
  | acc :: accs, m, h => by
    rw [FrameStep.noteClaims_cons]
    refine Births.claims accs ?_
    simp only [Machine.noteClaims, List.foldl]
    cases acc.claim <;> cases acc.place.root <;> dsimp only
    all_goals first
      | exact h
      | (rename_i w
         cases look : m.obj? w with
         | none => exact h
         | some ob => refine h.touch look ?_ <;> rfl)

theorem Births.launch (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Births a m →
      Births a (startMembers m y o site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    exact Births.launch y o site cells r rest _ (k + 1)
      (Births.emit (m := startBase m y o site cells r k entry args) (h.keep rfl rfl rfl rfl) y _)

theorem Births.inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Births a m →
      Births a (inOrderMembers m o site k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [inOrderMembers_cons]
    exact Births.inOrder o site rest _ (k + 1) (h.keep rfl rfl rfl rfl)

theorem Births.reduce (h : Births a m) {r : StrandReach} {acts : List ActId} {i : Nat} {cl : Cell}
    (ok : reduceCell m y r acts i cl = .ok n) : Births a n := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | exact (h.emit _ _).write ok
    | (cases ok; exact h.emit _ _)

theorem Births.reductions {r : StrandReach} {acts : List ActId} :
    ∀ {cells : List Cell} {m n : Machine P} {i : Nat}, Births a m →
      reduceCells m y r acts i cells = .ok n → Births a n
  | [], _, _, _, h, ok => by
    cases ok
    exact h
  | cl :: cs, m, n, i, h, ok => by
    rw [reduceCells] at ok
    split at ok
    · rename_i _ first
      exact Births.reductions (h.reduce first) ok
    · cases ok

theorem Births.results {r : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, Births a m → joinResults m y r ids = .ok n → Births a n
  | [], _, _, h, ok => by
    cases ok
    exact h
  | i :: is, m, n, h, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact Births.results h ok
      | (rename_i _ hw; exact Births.results (h.write hw) ok)

theorem Births.pending (h : Births a m) {st : Strand P} {owed : Pending} {es : List Effect}
    (ok : pendingStep m st owed = .next n es) : Births a n := by
  cases owed <;> simp only [pendingStep] at ok <;> split at ok
  all_goals first
    | (cases ok; done)
    | (rename_i hr; cases ok; exact (h.release hr).keep rfl rfl rfl rfl)
    | (rename_i he; cases ok; exact (h.life he).keep rfl rfl rfl rfl)
    | (cases ok; exact (h.emit _ _).keep rfl rfl rfl rfl)

/-- The relation is closed under every operation a strand's step composes. -/
theorem birthWalk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Births (P := P)) where
  pending := fun h _ ok _ _ _ _ _ _ => h.pending ok
  row := by
    intro a r code t evs ctl y h _ _
    exact Births.claims _ (Births.emit (m := { a with store := t }) (h.keep rfl rfl rfl rfl) y _)
  set := fun h _ _ _ _ _ _ _ _ => h.keep rfl rfl rfl rfl
  emit := fun h _ _ => h.emit _ _
  ended := fun h => h.keep rfl rfl rfl rfl
  drop := fun h _ _ => h.keep rfl rfl rfl rfl
  write := fun h ok _ => h.write ok
  counts := fun h _ _ _ _ => h.keep rfl rfl rfl rfl
  call := by
    intro a m y o args h _ _
    exact Births.keep (Births.emit
      (m := { m with store := bindArgs m.store (o, (m.counts o).acts) args }) (h.keep rfl rfl rfl rfl) y _)
      rfl rfl rfl rfl
  start := by
    intro a m y o entry args dest walk h _ _ _
    apply Births.emit
    exact h.keep rfl rfl rfl rfl
  launch := fun h _ _ => Births.launch _ _ _ _ _ _ _ _ h
  inOrder := fun h _ _ => Births.inOrder _ _ _ _ _ h
  create := fun h _ ok _ _ _ => (h.create ok).keep rfl rfl rfl rfl
  share := fun h ok _ _ => h.share ok
  close := fun h ok _ _ _ _ _ _ _ _ _ _ => (h.close ok).keep rfl rfl rfl rfl
  begin := fun h ok _ => h.begin ok
  complete := fun h ok _ _ _ _ _ _ _ _ => (h.complete ok).keep rfl rfl rfl rfl
  reduce := fun h ok _ => h.reductions ok
  results := fun h ok _ => h.results ok
  commit := fun h => h.keep rfl rfl rfl rfl
  note := fun h => h.keep rfl rfl rfl rfl

/-- The host's two steps create no object. -/
theorem birthHost (s : StrandId) : HostWalk s (Births (P := P)) where
  mark := by
    intro a m h
    obtain ⟨record, es, trace, born, walked⟩ := h
    have marked : ∀ {k : EvKind}, (∃ e ∈ es, e.kind = k) →
        ∃ e ∈ es.map fun e => { e with byHost := true }, e.kind = k :=
      fun ⟨e, he, hk⟩ => ⟨{ e with byHost := true }, List.mem_map_of_mem he, hk⟩
    exact ⟨record, _, Machine.markHost_append trace,
      fun o ob look => (born o ob look).imp id fun ⟨w, k⟩ => ⟨marked w, marked k⟩,
      fun o => (walked o).imp id marked⟩
  produced := fun _ h _ _ _ => h.keep rfl rfl rfl rfl
  hostEnded := by
    intro a m v h
    refine h.extend h.record [{ strand := [], kind := .hostTermination v, origin := [], byHost := true }] ?_
      (fun _ ob look => .inl ⟨ob, look, rfl⟩) fun _ => .inl rfl
    show (if m.record then m.trace.push _ else m.trace).toList = _
    rw [ite_eq_left h.record, Array.toList_push]

/-- Of a step of any source: an object it records that the machine before did
not, and a release walk it changes, is of an object one of its events
creates. -/
theorem created [Code C P] {c : C} {env : Env} {src : StepSource} (record : a.record = true)
    (step : stepAt c env a src = some m) {o : ObjId}
    (new : (a.obj? o = none ∧ m.obj? o ≠ none) ∨ m.walk? o ≠ a.walk? o) :
    ∃ e ∈ stepEvents a m, e.kind = .create o := by
  obtain ⟨_, es, trace, born, walked⟩ :=
    (birthWalk c env src.concerns).source (birthHost src.concerns) (.refl record) step
  have eq : stepEvents a m = es := by
    unfold stepEvents
    rw [trace, ← Array.length_toList, List.drop_left]
  rw [eq]
  rcases new with ⟨absent, here⟩ | changed
  · cases look : m.obj? o with
    | none => exact absurd look here
    | some ob =>
      rcases born o ob look with ⟨ob', old, _⟩ | ⟨_, made⟩
      · rw [absent] at old
        cases old
      · exact made
  · exact (walked o).resolve_left changed

/-- Along one strand's run, each object the last machine records has its kind
from the first or its root's write among the run's events. -/
theorem alone [Code C P] {c : C} {env : Env} {y : StrandId} {inside : Machine P → Prop}
    (record : a.record = true) (path : StepsAlone c env y inside a b) : Births a b := by
  induction path with
  | refl => exact .refl record
  | step a m b _ move _ ih =>
    have first := (birthWalk c env y).step (.refl record) move
    exact first.trans (ih first.record)

/-- An object the first machine of a strand's run does not record and the
last one does has the write of its whole root in the trace between them. -/
theorem written [Code C P] {c : C} {env : Env} {y : StrandId} {inside : Machine P → Prop}
    (record : a.record = true) (path : StepsAlone c env y inside a b) {o : ObjId} {ob : Obj}
    (absent : a.obj? o = none) (look : b.obj? o = some ob) :
    ∃ i e, a.trace.size ≤ i ∧ b.trace[i]? = some e ∧ e.kind = .access (rootWrite ob.kind o) := by
  obtain ⟨_, es, trace, born, _⟩ := alone record path
  rcases born o ob look with ⟨ob', old, _⟩ | ⟨⟨e, mem, kind⟩, _⟩
  · rw [absent] at old
    cases old
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
    refine ⟨a.trace.size + j, e, Nat.le_add_right _ _, ?_, kind⟩
    rw [← Array.getElem?_toList, trace, ← Array.length_toList,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hj

end ObjectBirths
end Kernel
