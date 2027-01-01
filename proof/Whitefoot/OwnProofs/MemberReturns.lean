module

public import Whitefoot.Realize
public import Whitefoot.OwnProofs.MemberObjects

/-!
# Starting a context and returning from an ordinary call

A started context has its own initial frame and its clock starts at zero.
The projected caller of an ordinary function may represent a whole group.
Only the presence of that caller matters when the function returns.
-/

@[expose] public section


namespace Kernel.InOrder

variable {P Ty : Type} [PointReading P] (clock : Numbering) (n : NodeMap P Ty)

local notation "projected" => project clock n
local notation "mapped" => strand Point.own (stack n) clock.number

private theorem project_child (m : Machine P) (store : Store) (s : StrandId)
    (entry : P) (dest : Option Place) (walk : Option (Owned → List ObjId))
    (child : PointReading.act entry (s, 0) = (s, 0)) :
    projected { m with store, strands := m.strands ++
      [{ id := s, frames := [{ point := entry, act := (s, 0), origin := s }],
         resultTo := dest, resultRelease := walk }] } =
    { projected m with store, strands := (projected m).strands ++
      [{ id := s, frames := [{ point := .own entry, act := (s, 0), origin := s }],
         resultTo := dest, resultRelease := walk }] } := by
  have head := ordinary_head n { point := entry, act := (s, 0), origin := s } [] child
  simp only [project, machine, List.map_append, List.map_cons, List.map_nil, strand, head, clock.start]
  rfl

private theorem project_end (m : Machine P) (s : StrandId) (a : ActId) :
    ((projected m).emit s (activationEnd (projected m) a)).dropActivation a =
      projected ((m.emit s (activationEnd m a)).dropActivation a) := by
  rw [show activationEnd (projected m) a = activationEnd m a from rfl, project_emit]
  rfl

private theorem project_last (m : Machine P) (s : StrandId) (a : ActId) :
    (projected m).lastReturn s a = projected (m.lastReturn s a) := by
  unfold Machine.lastReturn
  split
  · rfl
  · exact project_end clock n m s a

variable (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
  (rest : List (Frame P)) (accs : List Access) (eff : List Effect)

theorem same_start (entry : P) (args : List (String × Held)) (dest : Option Place)
    (next : P) (walk : Option (Owned → List ObjId)) (here : f.readAct = f.act)
    (there : ({ f with point := next } : Frame P).readAct = f.act)
    (child : ∀ s, PointReading.act entry (s, 0) = (s, 0)) :
    SameControl clock n env m st f rest (.start entry args dest next walk) accs eff := by
  intro g gs shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans (ordinary_head n f rest here))
  let s := f.origin ++ [(m.counts f.origin).started]
  have new := ordinary_head n { f with point := next, children := f.children ++ [s] } rest there
  have spawned := project_child clock n m (bindArgs m.store (s, 0) args) s entry dest walk (child s)
  unfold s at new spawned
  simp only [control, applyControl, own, show (projected m).counts = m.counts from rfl,
    show (projected m).store = m.store from rfl, projectStep, project_set, ← project_emit,
    project_counts, spawned, strand, new]

theorem same_ret (results : List Owned) (here : f.readAct = f.act) :
    SameControl clock n env m st f rest (.ret results) accs eff := by
  intro g gs shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans (ordinary_head n f rest here))
  simp only [control, applyControl, own, stack_empty, show (mapped st).id = st.id from rfl,
    show (mapped st).resultTo = st.resultTo from rfl, show (mapped st).redirect = st.redirect from rfl,
    show (projected m).store = m.store from rfl]
  apply project_if
  · rfl
  apply project_if
  · have emit := project_emit clock n
      { m with ended := some (results.map Held.owned) } st.id [.ended]
    exact congrArg (fun u => StrandStep.next u (eff ++ [.host, .ending])) emit
  apply project_if
  · rfl
  apply project_if
  · rfl
  cases rest with
  | cons c cs =>
    cases tail : stack n (c :: cs) with
    | nil =>
      have empty := stack_empty n (c :: cs)
      rw [tail] at empty
      contradiction
    | cons h hs =>
      apply project_if
      · rfl
      simp only [project_end, show (mapped st).writes = st.writes from rfl,
        show (mapped st).reached = st.reached from rfl, project_pairs]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases writePairs ((m.emit st.id (activationEnd m f.act)).dropActivation f.act)
          st.id st.writes (if !f.dests.isEmpty then
          (f.dests.map st.reached).zip (results.map Held.owned) else []) with
      | error => rfl
      | ok u =>
        simp only [Except.map, projectStep, project_set, strand, tail]
  | nil =>
    rw [show stack n [] = [] from rfl]
    apply project_if
    · apply project_if
      · rfl
      apply project_if
      · simp only [show (mapped st).resultRelease = st.resultRelease from rfl,
          show (mapped st).writes = st.writes from rfl, project_write]
        cases st.resultTo <;> cases st.resultRelease <;> try rfl
        cases lifecycleWrite m st.id st.writes (discardedResultPlace f.act)
            (.owned (packResults results)) with
        | error => rfl
        | ok u =>
          simp only [Except.map, projectStep, project_set, strand]
          rfl
      · rfl
    · simp only [project_last, projectStep, project_set]
      rfl

/-- The evidence needed to project one control without launching a
group. A member call needs its checked resume edge. Other controls
execute in their own activation. -/
def SingleControl (n : NodeMap P Ty) (f : Frame P) (rest : List (Frame P)) : Control P → Prop
  | .call p args dests resume =>
    ∃ store b fn k node seen, MemberControl.read store b fn n f rest k node (.call p args dests resume) = some seen
  | .overlap .. => False
  | _ => f.readAct = f.act

theorem SingleControl.of_read {points : NodeMap P Ty} {frame : Frame P} {below : List (Frame P)}
    {ctl seen : Control P} {store : Store} {b : Body Ty} {fn k : Nat} {node : Node Ty}
    (read : MemberControl.read store b fn points frame below k node ctl = some seen)
    (single : ∀ ms cells next, ctl ≠ .overlap ms cells next) :
    SingleControl points frame below ctl := by
  cases ctl with
  | call => exact ⟨store, b, fn, k, node, seen, read⟩
  | overlap => exact (single _ _ _ rfl).elim
  | _ =>
    change frame.readAct = frame.act
    apply Classical.byContradiction
    intro diff
    simp [MemberControl.read, beq_eq_false_iff_ne.mpr diff] at read

/-- A private control needs no source node. Exclude even an empty
overlap explicitly, since an empty member list alone cannot do so. -/
theorem SingleControl.of_supplied {points : NodeMap P Ty} {frame : Frame P} {below : List (Frame P)}
    {ctl : Control P} (own : frame.readAct = frame.act)
    (privateEnd : ownedByNoKind ctl ∨ ∃ values, ctl = .ret values)
    (single : ∀ ms cells next, ctl ≠ .overlap ms cells next) :
    SingleControl points frame below ctl := by
  cases ctl with
  | call =>
    rcases privateEnd with bad | ⟨_, bad⟩
    · exact False.elim bad
    · cases bad
  | overlap => exact (single _ _ _ rfl).elim
  | _ => exact own

/-- Every single control projects in one step, including the private
controls of supplied definitions. -/
theorem same_checked {ctl : Control P}
    (top : speaks n f rest)
    (here : SingleControl n f rest ctl)
    (entry : EntryReadsOwn ctl)
    (continues : f.readAct = f.act → ∀ p ∈ ctl.continuations,
      ({ f with point := p } : Frame P).readAct = f.act) :
    SameControl clock n env m st f rest ctl accs eff := by
  cases ctl with
  | overlap => exact False.elim here
  | call p args dests resume =>
    obtain ⟨_, _, _, _, _, _, read⟩ := here
    exact same_call clock n env m st f rest p args dests resume accs eff top read
      (fun here => continues here resume (by simp [Control.continuations])) (entry _)
  | goto next =>
    exact same_goto clock n env m st f rest next accs eff here
      (continues here next (by simp [Control.continuations]))
  | ret results =>
    exact same_ret clock n env m st f rest accs eff results here
  | tail p args rel =>
    exact same_tail clock n env m st f rest accs eff p args rel here (entry _)
  | start p args dest next walk =>
    exact same_start clock n env m st f rest accs eff p args dest next walk here
      (continues here next (by simp [Control.continuations])) (fun s => entry (s, 0))
  | join next =>
    exact same_join clock n env m st f rest accs eff next here
  | joinOne dest next =>
    exact same_joinOne clock n env m st f rest accs eff dest next here
  | create kind walk value dest next =>
    exact same_create clock n env m st f rest accs eff kind walk value dest next here
      (continues here next (by simp [Control.continuations]))
  | share o dest next =>
    exact same_share clock n env m st f rest accs eff o dest next here
      (continues here next (by simp [Control.continuations]))
  | close handle dest next =>
    exact same_close clock n env m st f rest accs eff handle dest next here
      (continues here next (by simp [Control.continuations]))
  | scopeExit ends rel next =>
    exact same_scopeExit clock n env m st f rest accs eff ends rel next here
      (continues here next (by simp [Control.continuations]))
  | atomicBegin o h next =>
    exact same_atomicBegin clock n env m st f rest accs eff o h next here
  | atomicEnd next =>
    exact same_atomicEnd clock n env m st f rest accs eff next here
      (continues here next (by simp [Control.continuations]))
  | host fn args waits dest writes next =>
    exact same_host clock n env m st f rest accs eff fn args waits dest writes next here
      (continues here next (by simp [Control.continuations]))
  | input dest next =>
    exact same_input clock n env m st f rest accs eff dest next here
      (continues here next (by simp [Control.continuations]))
  | endExecution fn args status dest =>
    exact same_endExecution clock n env m st f rest accs eff fn args status dest here

end Kernel.InOrder
