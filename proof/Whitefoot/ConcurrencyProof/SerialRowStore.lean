module

public import Whitefoot.ConcurrencyProof.SerialMemberCalls
public import Whitefoot.ConcurrencyProof.SerialRowShared

/-!
# What the control of a row writes

A control that goes on in the same activation writes a list of places
(`writes`), each with an event of its own, and nothing else of the store
(`control_wrote`). A control of the starter whose places are those the member's
stand for writes the same values there (`writes_stack`).
-/

@[expose] public section


namespace Kernel.SerialRowStore

open SerialMemberCalls (Logs logs_emit logs_silent logs_writes writeAt Puts puts_writes)
open SerialRowShared (goesOn same_writes)

variable {P : Type} {l m n u : Machine P} {y : StrandId} {hs : List ObjId} {ws ws' : List (Place × Held)}

/-- `n` is `m` after the writes `ws`, each access among its new events one of
them. -/
structure Wrote (m n : Machine P) (ws : List (Place × Held)) : Prop where
  record : n.record = m.record
  puts : Puts m.store ws n.store
  logs : Logs m n (ws.map fun x => writeAt x.1)

theorem wrote_keep (store : n.store = m.store) (trace : n.trace = m.trace) (record : n.record = m.record) :
    Wrote m n [] :=
  ⟨record, store, Logs.still trace⟩

theorem Wrote.trans (h : Wrote l m ws) (g : Wrote m n ws') : Wrote l n (ws ++ ws') := by
  refine ⟨g.record.trans h.record, h.puts.append g.puts, ?_⟩
  rw [List.map_append]
  exact h.logs.trans g.logs

theorem Wrote.keep (h : Wrote m u ws) (store : n.store = u.store) (trace : n.trace = u.trace)
    (record : n.record = u.record) : Wrote m n ws := by
  have all := h.trans (wrote_keep store trace record)
  rwa [List.append_nil] at all

theorem wrote_silent (y : StrandId) {ks : List EvKind} (record : m.record = true)
    (none : ∀ a, EvKind.access a ∉ ks) : Wrote m (m.emit y ks) [] := by
  exact ⟨Machine.emit_record m y ks, FrameStep.emit_store m y ks,
    logs_silent record y fun _ mem a eq => none a (eq ▸ mem)⟩

theorem wrote_writes (record : m.record = true) (ok : writePairs m y hs ws = .ok n) : Wrote m n ws :=
  ⟨(same_writes ok).record, puts_writes _ ok, logs_writes _ record ok⟩

theorem wrote_write {p : Place} {v : Held} (record : m.record = true) (ok : lifecycleWrite m y hs p v = .ok n) :
    Wrote m n [(p, v)] :=
  wrote_writes (y := y) (hs := hs) record (by simp only [writePairs, ok])

/-- An object is created with its state, whose root the step writes. -/
theorem wrote_created (y : StrandId) (record : m.record = true) (kind : ObjKind) (i : ObjId) (v : Owned)
    (objects : List (ObjId × Obj)) (walks : List (ObjId × (Owned → List ObjId))) :
    Wrote m (({ m with store := m.store.setRoot (kind.root i) (some (.owned v)), objects, walks } :
      Machine P).emit y [.create i, .access { kind := .write, place := ⟨kind.root i, []⟩ }])
      [(⟨kind.root i, []⟩, .owned v)] := by
  have only : ∀ a, a ∈ [({ kind := .write, place := ⟨kind.root i, []⟩ } : Access)] ↔
      EvKind.access a ∈ [EvKind.create i, .access { kind := .write, place := ⟨kind.root i, []⟩ }] := by
    intro a
    constructor
    · intro mem
      rw [List.mem_singleton.mp mem]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · intro mem
      rcases List.mem_cons.mp mem with no | mem
      · cases no
      · cases List.mem_singleton.mp mem
        exact List.mem_singleton_self _
  have live : m.store.placeExists ⟨kind.root i, []⟩ = true := by
    cases kind <;> simp [Store.placeExists, Store.rootExists, ObjKind.root]
  exact ⟨Machine.emit_record _ _ _, ⟨m.store.setRoot (kind.root i) (some (.owned v)), live,
    Store.put_root _ _ _, FrameStep.emit_store _ _ _⟩,
    logs_emit (m := { m with store := m.store.setRoot (kind.root i) (some (.owned v)), objects, walks })
      record y only⟩

/-! ## The writes of a control -/

/-- The writes of a control, where an activation of origin `o` that has used
`c` reaches a place by `r`. -/
def writes (env : Env) (r : Place → Place) (o : StrandId) (c : Counts) : Control P → List (Place × Held)
  | .create kind _ v d _ =>
    [(⟨kind.root (o, c.creations), []⟩, .owned v), (r d, .owned (.handle (o, c.creations)))]
  | .share x d _ => [(r d, .owned (.handle x))]
  | .host _ _ _ d ps _ =>
    (ps.map r).zip (env.inputs.hostWrites o c.hostCalls) ++ [(r d, env.inputs.hostOutcome o c.hostCalls)]
  | .input d _ => [(r d, env.inputs.inputValue o c.inputs)]
  | _ => []

theorem writes_env {env env' : Env} {r : Place → Place} {o : StrandId} {c : Counts} (ctl : Control P)
    (outcome : env'.inputs.hostOutcome = env.inputs.hostOutcome)
    (host : env'.inputs.hostWrites = env.inputs.hostWrites)
    (input : env'.inputs.inputValue = env.inputs.inputValue) : writes env' r o c ctl = writes env r o c ctl := by
  cases ctl <;> simp only [writes, outcome, host, input]

theorem control_wrote {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} {k : P} {rel : List (Place × (Owned → List ObjId))}
    (goes : goesOn ctl = some (k, rel)) (record : m.record = true)
    (h : applyControl env m st f fs ctl accs eff = .next n e) :
    Wrote m n (writes env st.reached f.origin (m.counts f.origin) ctl) := by
  cases ctl
  case goto k' =>
    simp only [applyControl] at h
    cases h
    exact wrote_keep rfl rfl rfl
  case create kind walk v d k' =>
    simp only [applyControl] at h
    split at h
    · rename_i u made
      cases h
      unfold Kernel.create at made
      have first := wrote_created st.id record kind (f.origin, (m.counts f.origin).creations) v
        (m.objects ++ [((f.origin, (m.counts f.origin).creations), { kind, handles := 1 })])
        (m.walks ++ [((f.origin, (m.counts f.origin).creations), walk)])
      exact (first.trans (wrote_write (first.record.trans record) made)).keep rfl rfl rfl
    · cases h
  case share x d k' =>
    simp only [applyControl] at h
    split at h
    · rename_i u made
      cases h
      unfold Kernel.share at made
      split at made
      · rename_i ob _
        split at made
        · have first : Wrote m ((m.setObj x { ob with handles := ob.handles + 1 }).emit st.id [.share x]) [] :=
            (wrote_keep (m := m) (n := m.setObj x { ob with handles := ob.handles + 1 }) rfl rfl rfl).trans
              (wrote_silent _ record fun a no => by cases List.mem_singleton.mp no)
          exact (first.trans (wrote_write (first.record.trans record) made)).keep rfl rfl rfl
        · cases made
      · cases made
    · cases h
  case scopeExit ends rel' k' =>
    simp only [applyControl] at h
    split at h
    · cases h
      have first : Wrote m (if (ends.map (Root.binding f.act)).isEmpty then m
          else m.emit st.id [.scopeEnd (ends.map (Root.binding f.act))]) [] := by
        split
        · exact wrote_keep rfl rfl rfl
        · exact wrote_silent _ record fun a no => by cases List.mem_singleton.mp no
      exact first.keep rfl rfl rfl
    · cases h
  case host fn args waits d ps k' =>
    cases waits
    · simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i v pairs
        split at h
        · rename_i v' write
          cases h
          have called := (wrote_keep (m := m)
            (n := m.setCounts f.origin { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 })
            rfl rfl rfl).trans (wrote_silent st.id
              (ks := [.hostNow fn args (m.counts f.origin).hostCalls
                (env.inputs.hostOutcome f.origin (m.counts f.origin).hostCalls)
                (((ps.map st.reached).zip (env.inputs.hostWrites f.origin (m.counts f.origin).hostCalls)).map
                  Prod.snd) accs]) record fun a no => by cases List.mem_singleton.mp no)
          have more := called.trans (wrote_writes (called.record.trans record) pairs)
          exact (more.trans (wrote_write (more.record.trans record) write)).keep rfl rfl rfl
        · cases h
    · cases goes
  case input d k' =>
    simp only [applyControl] at h
    split at h
    · rename_i u write
      cases h
      exact (wrote_write record write).keep rfl rfl rfl
    · cases h
  all_goals cases goes

/-- A write is of a place the control names or of the root of the object it
creates. -/
theorem writes_places {env : Env} {r : Place → Place} {o : StrandId} {c : Counts} {ctl : Control P}
    {x : Place × Held} (mem : x ∈ writes env r o c ctl) :
    (∃ p ∈ ctl.places, x.1 = r p) ∨ ∃ (kind : ObjKind) (i : ObjId), x.1 = ⟨kind.root i, []⟩ := by
  cases ctl
  case create kind walk v d k =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr ⟨kind, _, rfl⟩
    · rw [List.mem_singleton.mp mem]
      exact .inl ⟨d, List.mem_singleton_self _, rfl⟩
  case share i d k =>
    rw [List.mem_singleton.mp mem]
    exact .inl ⟨d, List.mem_singleton_self _, rfl⟩
  case host fn args waits d ps k =>
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨p, v⟩ := x
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp (List.of_mem_zip mem).1
      exact .inl ⟨q, List.mem_cons_of_mem _ hq, eq.symm⟩
    · rw [List.mem_singleton.mp mem]
      exact .inl ⟨d, List.mem_cons_self, rfl⟩
  case input d k =>
    rw [List.mem_singleton.mp mem]
    exact .inl ⟨d, List.mem_singleton_self _, rfl⟩
  all_goals cases mem

/-- A control reached at the places `g` gives makes the same writes there. -/
theorem writes_stack {env : Env} {g r r' : Place → Place} {o : StrandId} {c : Counts} {ctl : Control P}
    (places : ∀ p ∈ ctl.places, r' p = g (r p))
    (objects : ∀ (kind : ObjKind) (i : ObjId), g ⟨kind.root i, []⟩ = ⟨kind.root i, []⟩) :
    writes env r' o c ctl = (writes env r o c ctl).map fun x => (g x.1, x.2) := by
  cases ctl
  case create kind walk v d k =>
    simp only [writes, List.map_cons, List.map_nil, objects, places d (List.mem_singleton_self _)]
  case share i d k =>
    simp only [writes, List.map_cons, List.map_nil, places d (List.mem_singleton_self _)]
  case host fn args waits d ps k =>
    simp only [writes, List.map_append, List.map_cons, List.map_nil, places d List.mem_cons_self]
    rw [ReplayTurn.zipMap (σ := g) (a := r) (d := r') ps _ fun p hp => (places p (List.mem_cons_of_mem _ hp)).symm]
  case input d k =>
    simp only [writes, List.map_cons, List.map_nil, places d (List.mem_singleton_self _)]
  all_goals rfl

end Kernel.SerialRowStore
