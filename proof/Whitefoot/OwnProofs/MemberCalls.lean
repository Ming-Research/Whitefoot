import Whitefoot.OwnProofs.MemberActions

/-!
# Calling a function from a member

The member supplies the origin of the new activation. While the callee
runs, the starter's destinations and children stay in the waiting frame.
The projected return point also remembers the remaining members.
-/

namespace Kernel.InOrder

variable {P Ty : Type} [PointReading P]

section
variable {n : NodeMap P Ty}

private def resumePoint (k : Option (ActId × List (Frame P))) (p : P) : Point P :=
  match k with
  | none => .own p
  | some (a, fs) => .returning p a fs

private theorem checked_resume {b : Body Ty} {fn k : Nat} {node : Node Ty}
    {f : Frame P} {rest : List (Frame P)} {entry args dests resume seen}
    (member : f.readAct ≠ f.act)
    (read : MemberControl.read b fn n f rest k node (.call entry args dests resume) = some seen) :
    ({ f with point := resume } : Frame P).readAct = f.readAct ∧ (n.memberEnd resume).isSome = true := by
  have different := beq_eq_false_iff_ne.mpr member
  cases dests with
  | cons => simp [MemberControl.read, different] at read
  | nil =>
    cases rest with
    | nil => simp [MemberControl.read, different] at read
    | cons below tail =>
      simp only [MemberControl.read, different, Bool.false_eq_true, ↓reduceIte] at read
      split at read
      · rename_i ok
        obtain ⟨same, endAt⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨p, atEnd, _⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp endAt).2
        exact ⟨beq_iff_eq.mp same, Option.isSome_iff_exists.mpr ⟨p, atEnd⟩⟩
      · cases read

private theorem resume_stack {b : Body Ty} {fn k : Nat} {node : Node Ty}
    {f : Frame P} {rest : List (Frame P)} {entry args dests resume seen}
    (top : speaks n f rest)
    (read : MemberControl.read b fn n f rest k node (.call entry args dests resume) = some seen)
    (ordinary : f.readAct = f.act → ({ f with point := resume } : Frame P).readAct = f.act)
    {g : Frame (Point P)} {gs : List (Frame (Point P))}
    (shape : stack n (f :: rest) = g :: gs) :
    g.origin = f.origin ∧ stack n ({ f with point := resume } :: rest) =
      { g with point := resumePoint (saved n f rest) resume } :: gs := by
  change push n f (stack n rest) = _ at shape
  change _ ∧ push n { f with point := resume } (stack n rest) = _
  rcases top with same | ⟨diff, ds, cs, _, h, hs, tail, act⟩
  · rw [own_push n f _ same] at shape
    obtain ⟨rfl, rfl⟩ := List.cons.inj shape
    rw [own_push n _ _ (ordinary same), show saved n f rest = none by simp [saved, same]]
    exact ⟨rfl, rfl⟩
  · obtain ⟨reads, ends⟩ := checked_resume diff.symm read
    rw [tail, member_push n f h hs diff act ds cs] at shape
    obtain ⟨rfl, rfl⟩ := List.cons.inj shape
    have keep : saved n f rest = some (f.act, expand h) := by simp [saved, diff.symm, tail]
    rw [tail, member_push n { f with point := resume } h hs
      (fun eq => diff (eq.trans reads)) (reads.trans act) ds cs, keep]
    refine ⟨rfl, ?_⟩
    simp only [represent, ends, ↓reduceIte, reads, resumePoint]

end

variable (clock : Numbering) (n : NodeMap P Ty)

local notation "projected" => project clock n

theorem project_counts (m : Machine P) (o : StrandId) (c : Counts) :
    projected (m.setCounts o c) = (projected m).setCounts o c := rfl

theorem same_call (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (rest : List (Frame P)) (entry : P) (args : List (String × Held)) (dests : List Place)
    (resume : P) (accs : List Access) (eff : List Effect)
    {b : Body Ty} {fn k : Nat} {node : Node Ty} {seen : Control P}
    (top : speaks n f rest)
    (read : MemberControl.read b fn n f rest k node (.call entry args dests resume) = some seen)
    (ordinary : f.readAct = f.act → ({ f with point := resume } : Frame P).readAct = f.act)
    (callee : PointReading.act entry (f.origin, (m.counts f.origin).acts) =
      (f.origin, (m.counts f.origin).acts)) :
    SameControl clock n env m st f rest (.call entry args dests resume) accs eff := by
  intro g gs shape
  obtain ⟨origin, wait⟩ := resume_stack top read ordinary shape
  let a : ActId := (f.origin, (m.counts f.origin).acts)
  let child : Frame P := { point := entry, act := a, dests, origin := f.origin }
  have frames : stack n (child :: { f with point := resume } :: rest) =
      own child :: { g with point := resumePoint (saved n f rest) resume } :: gs := by
    change push n child (stack n _) = _
    rw [own_push n child _ callee, wait]
  have ctrl : control (saved n f rest) (.call entry args dests resume) =
      .call (.own entry) args dests (resumePoint (saved n f rest) resume) := by
    cases saved n f rest <;> rfl
  have emit := project_emit clock n { m with store := bindArgs m.store a args } st.id (bindEvents a args)
  simp only [ctrl, applyControl, projectStep, project_set, project_counts, origin, strand]
  unfold child a at frames
  unfold a at emit
  rw [frames, origin, ← emit]
  rfl


section Ordinary

variable (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
  (rest : List (Frame P)) (accs : List Access) (eff : List Effect)

theorem ordinary_head (here : f.readAct = f.act) :
    stack n (f :: rest) = own f :: stack n rest := own_push n _ _ here

theorem same_join (next : P) (here : f.readAct = f.act) :
    SameControl clock n env m st f rest (.join next) accs eff := by
  intro g gs shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans (ordinary_head n f rest here))
  have new := ordinary_head n { f with children := [] } rest here
  simp only [control, applyControl, projectStep, project_set, strand, new]
  rfl

private def resultChild {Q : Type} (u : Machine Q) (dest : Place) (i : StrandId) : Bool :=
  match u.strand? i with
  | some x => x.resultTo == some dest
  | none => false

theorem same_joinOne (dest : Place) (next : P) (here : f.readAct = f.act) :
    SameControl clock n env m st f rest (.joinOne dest next) accs eff := by
  intro g gs shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans (ordinary_head n f rest here))
  have test : resultChild (projected m) dest = resultChild m dest := by
    funext i
    unfold resultChild project
    rw [lookup]
    cases m.strand? i <;> rfl
  have child := congrArg (fun p => f.children.find? p) test
  simp only [control, applyControl, own]
  split <;> split
  · rename_i i hi _ j hj
    have eq := Option.some.inj (hi.symm.trans (child.trans hj))
    subst j
    have new := ordinary_head n { f with children := f.children.filter (· != i) } rest here
    simp only [projectStep, project_set, strand, new]
    rfl
  · rename_i hi _ hj
    cases hi.symm.trans (child.trans hj)
  · rename_i hi _ _ hj
    cases hi.symm.trans (child.trans hj)
  · rfl

private theorem project_if {p : Prop} [Decidable p] {x y : StrandStep P}
    {a b : StrandStep (Point P)}
    (yes : a = projectStep clock n x) (no : b = projectStep clock n y) :
    (if p then a else b) = projectStep clock n (if p then x else y) := by
  split
  · exact yes
  · exact no

theorem same_tail (entry : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId)))
    (here : f.readAct = f.act)
    (callee : PointReading.act entry (f.origin, (m.counts f.origin).acts) =
      (f.origin, (m.counts f.origin).acts)) :
    SameControl clock n env m st f rest (.tail entry args rel) accs eff := by
  intro g gs shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans (ordinary_head n f rest here))
  let a := (f.origin, (m.counts f.origin).acts)
  have new := ordinary_head n { point := entry, act := a, dests := f.dests, origin := f.origin } rest callee
  have emit := project_emit clock n { m with store := bindArgs m.store a args } st.id (bindEvents a args)
  unfold a at new emit
  simp only [control, applyControl, own, Strand.reached, Strand.writes, strand_reach]
  apply project_if
  · rfl
  · apply project_if
    · rfl
    · simp only [projectStep, project_set, project_counts, strand, new]
      rw [← emit]
      rfl

theorem same_scopeExit (ends : List String) (rel : List (Place × (Owned → List ObjId))) (next : P)
    (here : f.readAct = f.act) (there : ({ f with point := next } : Frame P).readAct = f.act) :
    SameControl clock n env m st f rest (.scopeExit ends rel next) accs eff := by
  intro g gs shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans (ordinary_head n f rest here))
  have new := ordinary_head n { f with point := next } rest there
  simp only [control, applyControl, own, Strand.reached, Strand.writes, strand_reach]
  apply project_if
  · cases (ends.map (Root.binding f.act)).isEmpty with
    | true =>
      simp only [↓reduceIte, projectStep, project_set, strand, new]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, projectStep, project_set, project_emit, strand, new]
      rfl
  · rfl

local notation "mapped" => strand Point.own (stack n) clock.number

theorem same_input (dest : Place) (next : P)
    (here : f.readAct = f.act) (there : ({ f with point := next } : Frame P).readAct = f.act) :
    SameControl clock n env m st f rest (.input dest next) accs eff := by
  intro g gs shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans (ordinary_head n f rest here))
  have new := ordinary_head n { f with point := next } rest there
  simp only [control, applyControl, own, show (mapped st).id = st.id from rfl,
    show (mapped st).writes = st.writes from rfl, show (mapped st).reached = st.reached from rfl,
    show (projected m).counts = m.counts from rfl, show (environment clock env).inputs = env.inputs from rfl,
    project_write]
  cases lifecycleWrite m st.id st.writes (st.reached dest) (env.inputs.inputValue f.origin (m.counts f.origin).inputs) with
  | error => rfl
  | ok u =>
    simp only [Except.map, projectStep, project_set, project_counts, strand, new]
    rfl

theorem same_endExecution (fn : HostFn) (args : List Owned) (status : Held) (dest : Option Place)
    (here : f.readAct = f.act) :
    SameControl clock n env m st f rest (.endExecution fn args status dest) accs eff := by
  intro g gs shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans (ordinary_head n f rest here))
  simp only [control, applyControl, own, show (mapped st).member = st.member from rfl]
  cases st.member with
  | true => rfl
  | false =>
    have emit := project_emit clock n { m with ended := some status } st.id
      [.hostCall fn args (m.counts f.origin).hostCalls, .ended]
    simp only [Bool.false_eq_true, ↓reduceIte, projectStep, project_counts]
    rw [← emit]
    rfl

theorem same_host (fn : HostFn) (args : List Owned) (waits : Bool) (dest : Place)
    (writes : List Place) (next : P) (here : f.readAct = f.act)
    (there : ({ f with point := next } : Frame P).readAct = f.act) :
    SameControl clock n env m st f rest (.host fn args waits dest writes next) accs eff := by
  intro g gs shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans (ordinary_head n f rest here))
  have new := ordinary_head n { f with point := next } rest there
  let k := (m.counts f.origin).hostCalls
  let u := m.setCounts f.origin { m.counts f.origin with hostCalls := k + 1 }
  have counted : (projected m).setCounts f.origin { m.counts f.origin with hostCalls := k + 1 } =
      projected u := rfl
  simp only [control, applyControl, own, show (mapped st).id = st.id from rfl,
    show (mapped st).writes = st.writes from rfl, show (mapped st).reached = st.reached from rfl,
    show (mapped st).member = st.member from rfl, show (projected m).counts = m.counts from rfl,
    show (environment clock env).inputs = env.inputs from rfl, counted, project_emit, project_pairs]
  cases waits with
  | true =>
    cases st.member with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, projectStep, project_set, strand, new]
      rfl
  | false =>
    let v := env.inputs.hostOutcome f.origin k
    let ws := (writes.map st.reached).zip (env.inputs.hostWrites f.origin k)
    generalize writePairs (u.emit st.id [.hostNow fn args k v (ws.map Prod.snd) accs])
      st.id st.writes ws = out
    cases out with
    | error => rfl
    | ok w =>
      simp only [Bool.false_eq_true, ↓reduceIte, Except.map, project_write]
      cases lifecycleWrite w st.id st.writes (st.reached dest) v with
      | error => rfl
      | ok z =>
        simp only [Except.map, projectStep, project_set, strand, new]
        rfl

end Ordinary

end Kernel.InOrder
