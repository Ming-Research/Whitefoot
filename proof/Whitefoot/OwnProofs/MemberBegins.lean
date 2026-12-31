module

public import Whitefoot.OwnProofs.MemberControls
public import Whitefoot.OwnProofs.MemberActions
public import Whitefoot.ConcurrencyProof.JoinLaunch
public import Whitefoot.ConcurrencyProof.CleanupMachines

/-!
# Beginning the members of a group one at a time

The machine begins the activations of all members in one step and records
their bindings afterwards. The induction begins one activation a step and
records its bindings at once. Both give the same machine. The row of a
launch does nothing else: its node has no events.
-/

@[expose] public section


namespace Kernel.InOrder

section
variable {Q : Type} {s o : StrandId} {site : Nat}

private theorem emit_on (m : Machine Q) (on : m.record = true) (ks : List EvKind) :
    m.emit s ks = { m with
      trace := m.trace ++ (ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)).toArray
      endedBindings := ks.foldl Machine.noteBindingEvent m.endedBindings } := by
  unfold Machine.emit
  rw [ite_eq_left on]
  rfl

private theorem emit_off (m : Machine Q) (off : m.record = false) (ks : List EvKind) :
    m.emit s ks = { m with endedBindings := ks.foldl Machine.noteBindingEvent m.endedBindings } := by
  unfold Machine.emit
  rw [ite_eq_right (by rw [off]; exact Bool.false_ne_true)]
  rfl

theorem emit_append (m : Machine Q) (xs ys : List EvKind) :
    (m.emit s xs).emit s ys = m.emit s (xs ++ ys) := by
  have joined (g : EvKind → Event) :
      m.trace ++ (xs.map g).toArray ++ (ys.map g).toArray = m.trace ++ ((xs ++ ys).map g).toArray := by
    apply Array.ext'
    simp
  have ends : ys.foldl Machine.noteBindingEvent (xs.foldl Machine.noteBindingEvent m.endedBindings) =
      (xs ++ ys).foldl Machine.noteBindingEvent m.endedBindings := List.foldl_append.symm
  have org : (m.emit s xs).originOf s = m.originOf s := by
    unfold Machine.originOf Machine.strand?
    rw [Machine.emit_strands]
  cases recorded : m.record with
  | true =>
    have on : (m.emit s xs).record = true := by
      rw [emit_on m recorded]
      exact recorded
    refine (emit_on _ on ys).trans ?_
    rw [org, emit_on m recorded xs, emit_on m recorded (xs ++ ys)]
    have both := congr (congrArg (fun (tr : Array Event) (e : List Root) =>
      ({ m with trace := tr, endedBindings := e } : Machine Q))
        (joined fun k => { strand := s, kind := k, origin := m.originOf s })) ends
    exact both
  | false =>
    have off : (m.emit s xs).record = false := by
      rw [emit_off m recorded]
      exact recorded
    refine (emit_off _ off ys).trans ?_
    rw [emit_off m recorded xs, emit_off m recorded (xs ++ ys)]
    exact congrArg (fun e : List Root => ({ m with endedBindings := e } : Machine Q)) ends

theorem next_emit (m : Machine Q) (i : Nat) (args : List (String × Held)) (ks : List EvKind) :
    inOrderNext (m.emit s ks) o site i args = (inOrderNext m o site i args).emit s ks := by
  unfold inOrderNext
  rw [StepWalk.counts_emit]
  cases recorded : m.record <;>
    simp [Machine.emit, Machine.noteBindings, Machine.setCounts, Machine.originOf, Machine.strand?, recorded]

theorem members_emit (ms : Launch.Entries Q) (m : Machine Q) (i : Nat) (ks : List EvKind) :
    inOrderMembers (m.emit s ks) o site i ms =
      ((inOrderMembers m o site i ms).1.emit s ks, (inOrderMembers m o site i ms).2) := by
  induction ms generalizing m i with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨entry, args⟩ := e
    simp only [inOrderMembers_cons, next_emit, ih, StepWalk.counts_emit]

/-- Begin the activation of one member and record its bindings. -/
def beginNext (s o : StrandId) (site : Nat) (m : Machine Q) (i : Nat) (args : List (String × Held)) : Machine Q :=
  (inOrderNext m o site i args).emit s (bindEvents (o ++ [(m.counts o).started], 0) args)

def beginEach (s o : StrandId) (site : Nat) : Machine Q → Nat → List (List (String × Held)) → Machine Q
  | m, _, [] => m
  | m, i, args :: rest => beginEach s o site (beginNext s o site m i args) (i + 1) rest

/-- The records of all members' bindings, as the machine makes them. -/
def boundBy (gs : List (Frame Q)) (ms : Launch.Entries Q) : List EvKind :=
  (gs.zip ms).flatMap fun (g, (_, args)) => bindEvents g.act args

theorem begins_real (ms : Launch.Entries Q) (m : Machine Q) (i : Nat) :
    (inOrderMembers m o site i ms).1.emit s (boundBy (inOrderMembers m o site i ms).2 ms) =
      beginEach s o site m i (ms.map Prod.snd) := by
  induction ms generalizing m i with
  | nil => exact Machine.emit_nil m s
  | cons e rest ih =>
    obtain ⟨entry, args⟩ := e
    have next := ih (beginNext s o site m i args) (i + 1)
    unfold beginNext at next
    simp only [members_emit, emit_append] at next
    rw [inOrderMembers_cons]
    exact next

theorem emit_note (m : Machine Q) (a : StrandId) (k : Nat) (pt : Q) (ks : List EvKind) :
    (m.noteLaunch a k pt).emit s ks = (m.emit s ks).noteLaunch a k pt := by
  unfold Machine.emit
  rw [show (m.noteLaunch a k pt).record = m.record from rfl]
  split <;> rfl

theorem each_note (as : List (List (String × Held))) (m : Machine Q) (i : Nat) (a : StrandId) (k : Nat) (pt : Q) :
    (beginEach s o site m i as).noteLaunch a k pt = beginEach s o site (m.noteLaunch a k pt) i as := by
  induction as generalizing m i with
  | nil => rfl
  | cons args rest ih =>
    have one : (beginNext s o site m i args).noteLaunch a k pt = beginNext s o site (m.noteLaunch a k pt) i args :=
      (emit_note (inOrderNext m o site i args) a k pt _).symm
    change (beginEach s o site (beginNext s o site m i args) (i + 1) rest).noteLaunch a k pt =
      beginEach s o site (beginNext s o site (m.noteLaunch a k pt) i args) (i + 1) rest
    rw [ih, one]

/-- The strand that launches keeps its record while the members begin. -/
theorem emit_set (m : Machine Q) (st : Strand Q) (ks : List EvKind)
    (same : (m.setStrand st).originOf s = m.originOf s) :
    (m.setStrand st).emit s ks = (m.emit s ks).setStrand st := by
  unfold Machine.emit
  rw [show (m.setStrand st).record = m.record from rfl]
  split
  · simp only [same] <;> rfl
  · rfl

theorem begin_set (m : Machine Q) (st : Strand Q) (i : Nat) (args : List (String × Held))
    (same : (m.setStrand st).originOf s = m.originOf s) :
    beginNext s o site (m.setStrand st) i args = (beginNext s o site m i args).setStrand st :=
  emit_set (inOrderNext m o site i args) st _ same

theorem begin_strands (m : Machine Q) (i : Nat) (args : List (String × Held)) :
    (beginNext s o site m i args).strands = m.strands := Machine.emit_strands _ _ _

theorem begin_ended (m : Machine Q) (i : Nat) (args : List (String × Held)) :
    (beginNext s o site m i args).ended = m.ended := by
  unfold beginNext Machine.emit
  split <;> rfl

theorem begin_objects (m : Machine Q) (i : Nat) (args : List (String × Held)) :
    (beginNext s o site m i args).objects = m.objects := by
  unfold beginNext Machine.emit
  split <;> rfl

theorem begin_started (m : Machine Q) (i : Nat) (args : List (String × Held)) :
    ((beginNext s o site m i args).counts o).started = (m.counts o).started + 1 := by
  unfold beginNext
  rw [StepWalk.counts_emit]
  exact congrArg Counts.started (StepWalk.counts_setCounts _ _ _)

/-- The machine at which the members begin: the site is counted and its
launch noted. -/
def noted (m : Machine Q) (o : StrandId) (pt : Q) : Machine Q :=
  (m.setCounts o { m.counts o with sites := (m.counts o).sites + 1 }).noteLaunch o (m.counts o).sites pt

end

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m w : Machine P} {t : Strand P} {f : Frame P}
  {fs : List (Frame P)} {ms : Launch.Entries P} {cells : List Cell} {next : P}

/-- What an execution in order leaves of a launch, begun a member at a time. -/
theorem launch_after (running : Launch.Running c env m t f fs m.store [] (.overlap ms cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = false) (step : stepBy c env m t.id = some w) :
    w = (beginEach t.id f.origin (m.counts f.origin).sites (noted m f.origin f.point) 0
      (ms.map Prod.snd)).setStrand { t with
        frames := (inOrderMembers (m.setCounts f.origin
          { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) f.origin
            (m.counts f.origin).sites 0 ms).2 ++ { f with point := next } :: fs
        steps := t.steps + 1 } := by
  let tick := { t with steps := t.steps + 1 }
  have frames : tick.frames = f :: fs := running.frames
  have ran : execRow tick.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok m.store [] (.overlap ms cells next) := running.row
  have unchanged : m.afterRow tick.id m.store [] = m := by
    unfold Machine.afterRow
    rw [List.map_nil, Machine.emit_nil]
    rfl
  rw [stepBy, running_at running.live running.lookup running.active running.room
    running.empty running.mode, row_control frames ran, unchanged] at step
  simp only [applyControl, choice, Bool.false_eq_true, ↓reduceIte] at step
  let counted := m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }
  let out := inOrderMembers counted f.origin (m.counts f.origin).sites 0 ms
  have eq : some (((out.1.emit t.id (boundBy out.2 ms)).noteLaunch f.origin (m.counts f.origin).sites f.point).setStrand
      { t with frames := out.2 ++ { f with point := next } :: fs, steps := t.steps + 1 }) = some w := step
  have body : (out.1.emit t.id (boundBy out.2 ms)).noteLaunch f.origin (m.counts f.origin).sites f.point =
      beginEach t.id f.origin (m.counts f.origin).sites (noted m f.origin f.point) 0 (ms.map Prod.snd) :=
    (congrArg (fun x : Machine P => x.noteLaunch f.origin (m.counts f.origin).sites f.point)
      (begins_real ms counted 0)).trans (each_note _ counted 0 _ _ _)
  rw [← body]
  exact (Option.some.inj eq).symm

end

/-! ## A row that records nothing -/

theorem same_store {P : Type} {r : StrandReach} {row : Row P} {s s' : Store} {ctl : Control P}
    (h : execRow r row s [] = .ok s' [] ctl) : s' = s := by
  refine (execRow_induction r row s s' [] ctl h (fun t es => es ≠ [] ∨ t = s) (.inr rfl) ?_).resolve_left
    fun ne => ne rfl
  intro row' t acc a added next u _ move _ _
  refine .inl fun e => ?_
  have one : RowEvent.accesses added = [a] := move.one_access
  rw [(List.append_eq_nil_iff.mp e).2] at one
  simp [RowEvent.accesses] at one

variable {P Ty : Type}

private theorem no_access {tc : TypeCells Ty} {val : Valuation} {entry : Store} {before : Nat → Option Store}
    {act : ActId} {dests : List Place} {xs : List Access}
    (h : accessesMatch tc val entry before act dests xs [] = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons => simp [accessesMatch] at h

private theorem no_record {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {begun : Root → List Place → RefSupport → Bool} {rows : List RowEvent} (none_ : RowEvent.accesses rows = [])
    (h : matchRefRecords tc val st act begun [] rows = true) (never : ∀ r ts b, begun r ts b = false) :
    rows = [] := by
  cases rows with
  | nil => rfl
  | cons e rest =>
    cases e with
    | access a v => simp [RowEvent.accesses] at none_
    | refBind r ts b => simp [matchRefRecords, never] at h

variable [PointReading P] [DecidableEq Ty] {n : NodeMap P Ty}

/-- The node of a launch has no events, so the row that launches makes no
access and records no reference. -/
theorem launch_silent {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {val : Valuation} {a : AState Ty}
    {node : Node Ty} {st store : Store} {before : Nat → Option Store} {f : Frame P} {rest : List (Frame P)}
    {started k g : Nat} {es : List RowEvent} {ctl : Control P} {b : Body Ty} {ms : Launch.Entries P} {next : P}
    (ok : checkedRow c fn prog n val a node st before f rest started (.ok store es ctl) = true)
    (check : MemberControl.launch store b g n f k node ms next = true) : es = [] := by
  have quiet : node.evs = [] := by
    simp only [MemberControl.launch, Bool.and_eq_true, List.isEmpty_iff] at check
    exact check.1.1.2.1
  have acts := (Bool.and_eq_true_iff.mp ok).2
  simp only [result, stepRealizesAt, Bool.and_eq_true] at acts
  obtain ⟨⟨does, leaves⟩, _⟩ := acts
  unfold stepActs at does
  rw [quiet] at does
  simp only [Bool.and_eq_true] at does
  have none_ : RowEvent.accesses es = [] := no_access does.1.2
  unfold stepLeaves at leaves
  rw [quiet] at leaves
  simp only [Bool.and_eq_true] at leaves
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, binds⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := leaves
  unfold refBindsMatch at binds
  simp only [Bool.and_eq_true] at binds
  exact no_record none_ binds.2 fun _ _ _ => rfl

end Kernel.InOrder
