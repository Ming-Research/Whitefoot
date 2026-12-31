module

public import Whitefoot.ConcurrencyProof.SerialLike
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.ReplayKeep

/-!
# What the control of a row does to what two levels share

A control that goes on in the same activation does one thing to the objects,
the counts and the host's history (`Deed`): it creates an object, takes a
further handle, makes a host call that does not wait, takes an input, or does
nothing to them (`control_does`). Two machines that share those parts share them
after the same deed (`like_run`). Two runs that agree on them before and after
did the same deed (`deed_same`), whatever values the two controls carry. So the
running member's control and its starter's do the same deed, since the two runs
alone of the member agree after each step.
-/

@[expose] public section


namespace Kernel.SerialRowShared

open SerialJoins (hostKind)

variable {P : Type}

/-! ## Machines that differ in their stores and in events no host makes -/

/-- `n` differs from `m` in its store, in the lifetimes of its bindings and in
events that are not the host's. -/
structure Same (m n : Machine P) : Prop where
  record : n.record = m.record
  ended : n.ended = m.ended ∧ n.endedByHost = m.endedByHost
  taken : n.shared = m.shared ∧ n.hostDone = m.hostDone ∧ n.ends = m.ends
  objects : n.objects = m.objects
  walks : n.walks = m.walks
  origins : n.origins = m.origins
  members : n.members = m.members
  strands : n.strands = m.strands
  history : (Kernel.history n.trace).map Event.proj = (Kernel.history m.trace).map Event.proj

variable {l m n u w : Machine P} {y o : StrandId} {hs : List ObjId}

theorem Same.refl (m : Machine P) : Same m m :=
  ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans (h : Same l m) (g : Same m n) : Same l n :=
  ⟨g.record.trans h.record, ⟨g.ended.1.trans h.ended.1, g.ended.2.trans h.ended.2⟩,
    ⟨g.taken.1.trans h.taken.1, g.taken.2.1.trans h.taken.2.1, g.taken.2.2.trans h.taken.2.2⟩,
    g.objects.trans h.objects, g.walks.trans h.walks, g.origins.trans h.origins, g.members.trans h.members,
    g.strands.trans h.strands, g.history.trans h.history⟩

theorem Same.setCounts (h : Same m n) (o : StrandId) (k : Counts) : Same (m.setCounts o k) (n.setCounts o k) :=
  ⟨h.record, h.ended, h.taken, h.objects, h.walks,
    congrArg (fun xs : List (StrandId × Counts) => (o, k) :: xs.filter (·.1 != o)) h.origins, h.members, h.strands,
    h.history⟩

theorem same_store (m : Machine P) (s : Store) : Same m { m with store := s } :=
  ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_emit (m : Machine P) (y : StrandId) {ks : List EvKind} (quiet : ∀ k ∈ ks, hostKind k = false) :
    Same m (m.emit y ks) := by
  have history := (SerialJoins.changed_emit (fun _ => False) m y quiet).history
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, congrArg (List.map Event.proj) history⟩ <;>
    (unfold Machine.emit; split <;> rfl)

theorem same_write {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) : Same m n := by
  obtain ⟨_, store, _, rfl⟩ := ReplayKeep.lifecycle_parts ok
  exact (same_store m store).trans (same_emit _ y (SerialJoins.quiet_write _ p v))

theorem same_writes : ∀ {ws : List (Place × Held)} {m n : Machine P}, writePairs m y hs ws = .ok n → Same m n
  | [], m, n, ok => by
    obtain rfl : m = n := by simpa [writePairs] using ok
    exact .refl m
  | (p, v) :: ws, m, n, ok => by
    simp only [writePairs] at ok
    split at ok
    · rename_i u first
      exact (same_write first).trans (same_writes ok)
    · cases ok

/-! ## What a control does -/

/-- What a control does to the objects, the counts of its origin and the host's
history. -/
inductive Deed where
  | quiet
  | input
  | made (kind : ObjKind) (walk : Owned → List ObjId)
  | shared (x : ObjId)
  | called (fn : HostFn) (args : List Owned) (v : Held) (ws : List Held)

/-- The machine with the deed done by an activation of origin `o`. -/
def Deed.run (d : Deed) (m : Machine P) (o : StrandId) : Machine P :=
  match d with
  | .quiet => m
  | .input => m.setCounts o { m.counts o with inputs := (m.counts o).inputs + 1 }
  | .made kind walk =>
    ({ m with objects := m.objects ++ [((o, (m.counts o).creations), { kind, handles := 1 })]
              walks := m.walks ++ [((o, (m.counts o).creations), walk)] } : Machine P).setCounts o
      { m.counts o with creations := (m.counts o).creations + 1 }
  | .shared x =>
    match m.obj? x with
    | some ob => m.setObj x { ob with handles := ob.handles + 1 }
    | none => m
  | .called fn args v ws =>
    { m.setCounts o { m.counts o with hostCalls := (m.counts o).hostCalls + 1 } with
      trace := m.trace ++
        [({ strand := o, kind := .hostNow fn args (m.counts o).hostCalls v ws [], origin := o } : Event)].toArray }

/-- What a control does, reached by an activation of origin `o` that has used
`c`. -/
def deed (env : Env) (o : StrandId) (c : Counts) : Control P → Deed
  | .create kind walk _ _ _ => .made kind walk
  | .share x _ _ => .shared x
  | .host fn args _ _ writes _ =>
    .called fn args (env.inputs.hostOutcome o c.hostCalls)
      ((writes.zip (env.inputs.hostWrites o c.hostCalls)).map Prod.snd)
  | .input _ _ => .input
  | _ => .quiet

theorem deed_env {env env' : Env} {o : StrandId} {c : Counts} (ctl : Control P)
    (outcome : env'.inputs.hostOutcome = env.inputs.hostOutcome)
    (writes : env'.inputs.hostWrites = env.inputs.hostWrites) : deed env' o c ctl = deed env o c ctl := by
  cases ctl <;> simp only [deed, outcome, writes]

/-- Where a control goes on in the same activation, and the places it releases.
There is none for a control that begins or ends an activation, waits, closes a
handle, or begins or ends an atomic statement. -/
def goesOn : Control P → Option (P × List (Place × (Owned → List ObjId)))
  | .goto k => some (k, [])
  | .create _ _ _ _ k => some (k, [])
  | .share _ _ k => some (k, [])
  | .scopeExit _ rel k => some (k, rel)
  | .host _ _ false _ _ k => some (k, [])
  | .input _ k => some (k, [])
  | _ => none

theorem still (u : Machine P) (st : Strand P) (frames : List (Frame P)) :
    u.setStrand { st with frames } = u.setStrand { st with
      frames
      pending := st.pending ++ ([] : List (Place × (Owned → List ObjId))).map fun x =>
        Pending.release (st.reached x.1) x.2 } := by
  rw [List.map_nil, List.append_nil]

theorem zip_snd {α β γ : Type} (g : α → β) (xs : List α) (zs : List γ) :
    ((xs.map g).zip zs).map Prod.snd = (xs.zip zs).map Prod.snd := by
  induction xs generalizing zs with
  | nil => rfl
  | cons x xs ih =>
    cases zs with
    | nil => rfl
    | cons z zs => exact congrArg (z :: ·) (ih zs)

theorem same_host {fn : HostFn} {args : List Owned} {v : Held} {ws : List Held} {accs : List Access}
    (record : m.record = true) (at_ : m.originOf y = o) :
    Same ((Deed.called fn args v ws).run m o)
      ((m.setCounts o { m.counts o with hostCalls := (m.counts o).hostCalls + 1 }).emit y
        [.hostNow fn args (m.counts o).hostCalls v ws accs]) := by
  rw [FrameStep.emit_eq _ _ _ (show (m.setCounts o _).record = true from record)]
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  show ((m.trace ++ [({ strand := y, kind := .hostNow fn args (m.counts o).hostCalls v ws accs
                        origin := m.originOf y } : Event)].toArray).toList.filter Event.host).map Event.proj =
    ((m.trace ++ [({ strand := o, kind := .hostNow fn args (m.counts o).hostCalls v ws []
                     origin := o } : Event)].toArray).toList.filter Event.host).map Event.proj
  rw [FrameStep.trace_toList_append, FrameStep.trace_toList_append, List.filter_append, List.filter_append,
    List.map_append, List.map_append, at_]
  rfl

/-- A control that goes on does its deed, sets its strand's record and changes
nothing else but the store, the lifetimes of bindings and events that are not
the host's. -/
theorem control_does {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} {k : P} {rel : List (Place × (Owned → List ObjId))}
    (goes : goesOn ctl = some (k, rel)) (record : m.record = true) (at_ : m.originOf st.id = f.origin)
    (h : applyControl env m st f fs ctl accs eff = .next n e) :
    ∃ u, n = u.setStrand { st with
        frames := { f with point := k } :: fs
        pending := st.pending ++ rel.map fun x => Pending.release (st.reached x.1) x.2 } ∧
      Same ((deed env f.origin (m.counts f.origin) ctl).run m f.origin) u ∧
      ∀ x, deed env f.origin (m.counts f.origin) ctl = .shared x → ∃ ob, m.obj? x = some ob := by
  cases ctl
  case goto k' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj goes)
    simp only [applyControl] at h
    cases h
    exact ⟨m, still _ _ _, .refl m, fun _ no => by cases no⟩
  case create kind walk v d k' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj goes)
    simp only [applyControl] at h
    split at h
    · rename_i u made
      cases h
      refine ⟨_, still _ _ _, ?_, fun _ no => by cases no⟩
      unfold Kernel.create at made
      have first : Same
          ({ m with objects := m.objects ++ [((f.origin, (m.counts f.origin).creations), { kind, handles := 1 })]
                    walks := m.walks ++ [((f.origin, (m.counts f.origin).creations), walk)] } : Machine P)
          { m with
            store := m.store.setRoot (kind.root (f.origin, (m.counts f.origin).creations)) (some (.owned v))
            objects := m.objects ++ [((f.origin, (m.counts f.origin).creations), { kind, handles := 1 })]
            walks := m.walks ++ [((f.origin, (m.counts f.origin).creations), walk)] } := same_store _ _
      exact ((first.trans (same_emit _ _ (SerialLike.quiet_two rfl rfl))).trans (same_write made)).setCounts _ _
    · cases h
  case share x d k' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj goes)
    simp only [applyControl] at h
    split at h
    · rename_i u made
      cases h
      unfold Kernel.share at made
      split at made
      · rename_i ob found
        split at made
        · refine ⟨u, still _ _ _, ?_, fun y eq => ?_⟩
          · show Same ((Deed.shared x).run m f.origin) u
            simp only [Deed.run, found]
            exact (same_emit _ _ (SerialLike.quiet_one rfl)).trans (same_write made)
          · cases eq
            exact ⟨ob, found⟩
        · cases made
      · cases made
    · cases h
  case scopeExit ends rel' k' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj goes)
    simp only [applyControl] at h
    split at h
    · cases h
      refine ⟨if (ends.map (Root.binding f.act)).isEmpty then m
        else m.emit st.id [.scopeEnd (ends.map (Root.binding f.act))], ?_, ?_, fun _ no => by cases no⟩
      · (simp only [List.map_map]) <;> rfl
      · show Same m _
        split
        · exact .refl m
        · exact same_emit _ _ (SerialLike.quiet_one rfl)
    · cases h
  case host fn args waits d writes k' =>
    cases waits
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj goes)
      simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i v pairs
        split at h
        · rename_i v' write
          cases h
          refine ⟨v', still _ _ _, ?_, fun _ no => by cases no⟩
          show Same ((Deed.called fn args (env.inputs.hostOutcome f.origin (m.counts f.origin).hostCalls)
            ((writes.zip (env.inputs.hostWrites f.origin (m.counts f.origin).hostCalls)).map Prod.snd)).run m
              f.origin) v'
          rw [← zip_snd st.reached writes]
          exact (same_host record at_).trans ((same_writes pairs).trans (same_write write))
        · cases h
    · cases goes
  case input d k' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj goes)
    simp only [applyControl] at h
    split at h
    · rename_i u write
      cases h
      exact ⟨_, still _ _ _, (same_write write).setCounts _ _, fun _ no => by cases no⟩
    · cases h
  all_goals cases goes

/-! ## Two runs that agree before and after did the same -/

/-- How far a deed advances the counts of inputs, creations and host calls. -/
def Deed.adds : Deed → Nat × Nat × Nat
  | .input => (1, 0, 0)
  | .made _ _ => (0, 1, 0)
  | .called _ _ _ _ => (0, 0, 1)
  | _ => (0, 0, 0)

theorem run_counts (d : Deed) (m : Machine P) (o : StrandId) :
    ((d.run m o).counts o).inputs = (m.counts o).inputs + d.adds.1 ∧
      ((d.run m o).counts o).creations = (m.counts o).creations + d.adds.2.1 ∧
      ((d.run m o).counts o).hostCalls = (m.counts o).hostCalls + d.adds.2.2 := by
  cases d with
  | quiet => exact ⟨rfl, rfl, rfl⟩
  | input =>
    have e : ((Deed.input).run m o).counts o = _ := StepWalk.counts_setCounts m o _
    rw [e]
    exact ⟨rfl, rfl, rfl⟩
  | made kind walk =>
    have e : ((Deed.made kind walk).run m o).counts o = _ := StepWalk.counts_setCounts _ o _
    rw [e]
    exact ⟨rfl, rfl, rfl⟩
  | shared x =>
    simp only [Deed.run]
    split <;> exact ⟨rfl, rfl, rfl⟩
  | called fn args v ws =>
    have e : ((Deed.called fn args v ws).run m o).counts o = _ := StepWalk.counts_setCounts m o _
    rw [e]
    exact ⟨rfl, rfl, rfl⟩

theorem run_shared {x : ObjId} {ob : Obj} (found : m.obj? x = some ob) (y : ObjId) :
    (((Deed.shared x).run m o).obj? y).map Obj.handles =
      if y = x then some (ob.handles + 1) else (m.obj? y).map Obj.handles := by
  have e : (Deed.shared x).run m o = m.setObj x { ob with handles := ob.handles + 1 } := by
    simp only [Deed.run, found]
  rw [e]
  by_cases h : y = x
  · subst h
    rw [HeldLive.obj?_setObj_self, found, ite_eq_left rfl]
    rfl
  · rw [FrameStep.obj?_setObj_other m _ h, ite_eq_right h]

/-- A further handle shows in the object's record. -/
theorem bumped {x : ObjId} {ob : Obj} {v : Option Obj} (found : w.obj? x = some ob)
    (handles : (w.obj? x).map Obj.handles = (u.obj? x).map Obj.handles)
    (after : ((Deed.shared x).run w o).obj? x = v) (kept : v.map Obj.handles = (u.obj? x).map Obj.handles) :
    False := by
  have more := run_shared (o := o) found x
  rw [ite_eq_left rfl, after, kept, ← handles, found] at more
  have more : ob.handles = ob.handles + 1 := Option.some.inj more
  omega

/-- Two deeds of one origin are the same where the machines agree before them
on the handles, the counts and the host's history, and after them on the walks
too. -/
theorem deed_same {d e : Deed} (origins : w.origins = u.origins)
    (handles : ∀ x, (w.obj? x).map Obj.handles = (u.obj? x).map Obj.handles)
    (known : ∀ x, d = .shared x → ∃ ob, u.obj? x = some ob)
    (known' : ∀ x, e = .shared x → ∃ ob, w.obj? x = some ob)
    (origins' : (e.run w o).origins = (d.run u o).origins) (objects' : (e.run w o).objects = (d.run u o).objects)
    (walks' : (e.run w o).walks = (d.run u o).walks)
    (history' : (Kernel.history (e.run w o).trace).map Event.proj =
      (Kernel.history (d.run u o).trace).map Event.proj) : e = d := by
  have same : e.adds = d.adds := by
    have left := run_counts d u o
    have right := run_counts e w o
    have before : w.counts o = u.counts o := by
      unfold Machine.counts
      rw [origins]
    have after : (e.run w o).counts o = (d.run u o).counts o := by
      unfold Machine.counts
      rw [origins']
    rw [after, before] at right
    exact Prod.ext (Nat.add_left_cancel (right.1.symm.trans left.1))
      (Prod.ext (Nat.add_left_cancel (right.2.1.symm.trans left.2.1))
        (Nat.add_left_cancel (right.2.2.symm.trans left.2.2)))
  have obj : ∀ x, (e.run w o).obj? x = (d.run u o).obj? x := by
    intro x
    unfold Machine.obj?
    rw [objects']
  cases d with
  | quiet =>
    cases e with
    | quiet => rfl
    | shared x =>
      obtain ⟨ob, found⟩ := known' x rfl
      exact (bumped found (handles x) (obj x) rfl).elim
    | _ => simp [Deed.adds] at same
  | input =>
    cases e with
    | input => rfl
    | _ => simp [Deed.adds] at same
  | shared x =>
    obtain ⟨ob, found⟩ := known x rfl
    cases e with
    | quiet => exact (bumped found (handles x).symm (obj x).symm rfl).elim
    | shared y =>
      by_cases eq : y = x
      · rw [eq]
      · obtain ⟨ob', found'⟩ := known' y rfl
        exact (bumped found' (handles y) (obj y) ((run_shared found y).trans (ite_eq_right eq))).elim
    | _ => simp [Deed.adds] at same
  | made kind walk =>
    cases e with
    | made kind' walk' =>
      have objects : w.objects ++ [((o, (w.counts o).creations), ({ kind := kind', handles := 1 } : Obj))] =
          u.objects ++ [((o, (u.counts o).creations), ({ kind, handles := 1 } : Obj))] := objects'
      have walked : w.walks ++ [((o, (w.counts o).creations), walk')] =
          u.walks ++ [((o, (u.counts o).creations), walk)] := walks'
      have kinds : kind' = kind := congrArg (fun x : ObjId × Obj => x.2.kind)
        (List.cons.inj (List.append_inj' objects rfl).2).1
      have orders : walk' = walk := congrArg (fun x : ObjId × (Owned → List ObjId) => x.2)
        (List.cons.inj (List.append_inj' walked rfl).2).1
      rw [kinds, orders]
    | _ => simp [Deed.adds] at same
  | called fn args v ws =>
    cases e with
    | called fn' args' v' ws' =>
      have history : ((w.trace ++ [({ strand := o, kind := .hostNow fn' args' (w.counts o).hostCalls v' ws' []
                                      origin := o } : Event)].toArray).toList.filter Event.host).map Event.proj =
          ((u.trace ++ [({ strand := o, kind := .hostNow fn args (u.counts o).hostCalls v ws []
                           origin := o } : Event)].toArray).toList.filter Event.host).map Event.proj := history'
      rw [FrameStep.trace_toList_append, FrameStep.trace_toList_append, List.filter_append, List.filter_append,
        List.map_append, List.map_append] at history
      have last := (List.append_inj' history rfl).2
      have kinds : EvKind.hostNow fn' args' (w.counts o).hostCalls v' ws' [] =
          .hostNow fn args (u.counts o).hostCalls v ws [] := congrArg Prod.snd (List.cons.inj last).1
      injection kinds with a b _ c d
      rw [a, b, c, d]
    | _ => simp [Deed.adds] at same

/-! ## Two machines that share the parts share them after the same deed -/

section like
variable {Z : Root → Prop} {K : StrandId → Prop} {G : StrandId → Bool} {L : Nat} {S : StrandId}

theorem like_run (h : SerialLike.Like Z K G L S m n) (d : Deed) (o : StrandId) :
    SerialLike.Like Z K G L S (d.run m o) (d.run n o) := by
  cases d with
  | quiet => exact h
  | input =>
    simp only [Deed.run, h.counts]
    exact h.setCounts _ _
  | made kind walk =>
    simp only [Deed.run, h.counts]
    exact (h.object _ _ _).setCounts _ _
  | shared x =>
    simp only [Deed.run, h.objects]
    split
    · exact h.setObj _ _
    · exact h
  | called fn args v ws =>
    simp only [Deed.run, h.counts]
    refine (h.setCounts o { n.counts o with hostCalls := (n.counts o).hostCalls + 1 }).trace ?_
    have old := h.history
    unfold Kernel.history at old ⊢
    rw [FrameStep.trace_toList_append, FrameStep.trace_toList_append, List.filter_append, List.filter_append,
      List.map_append, List.map_append, old]

/-- Neither side's store, nor events that are not the host's, enters what the
two share where no root is compared. -/
theorem like_same {m' n' : Machine P} (h : SerialLike.Like (fun _ => False) (fun _ => False) G L S m n)
    (a : Same m m') (b : Same n n') : SerialLike.Like (fun _ => False) (fun _ => False) G L S m' n' where
  recordL := a.record.trans h.recordL
  recordR := b.record.trans h.recordR
  ended := ⟨(a.ended.1.trans h.ended.1).trans b.ended.1.symm, (a.ended.2.trans h.ended.2).trans b.ended.2.symm⟩
  taken := ⟨(a.taken.1.trans h.taken.1).trans b.taken.1.symm,
    (a.taken.2.1.trans h.taken.2.1).trans b.taken.2.1.symm, (a.taken.2.2.trans h.taken.2.2).trans b.taken.2.2.symm⟩
  objects := fun x => by
    have old := h.objects x
    unfold Machine.obj? at old ⊢
    rw [a.objects, b.objects, old]
  walks := fun x => by
    have old := h.walks x
    unfold Machine.walk? at old ⊢
    rw [a.walks, b.walks, old]
  counts := fun x => by
    have old := h.counts x
    unfold Machine.counts at old ⊢
    rw [a.origins, b.origins, old]
  history := (a.history.trans h.history).trans b.history.symm
  roots := fun _ no => no.elim
  live := fun _ no => no.elim
  strands := fun _ no => no.elim
  gone := fun t g => (StrandOrigins.strand?_same a.strands t).trans (h.gone t g)
  members := fun x => by
    rw [a.members, b.members]
    exact h.members x
  level := fun t => by
    have old := h.level t
    unfold Machine.levelMember at old ⊢
    rw [b.members, old]
  here := by
    rw [StrandOrigins.strand?_same b.strands S]
    exact h.here

end like

end Kernel.SerialRowShared
