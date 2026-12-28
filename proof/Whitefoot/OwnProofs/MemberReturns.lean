import Whitefoot.OwnProofs.MemberObjects

/-!
# Starting a context and returning from an ordinary call

A started context has its own initial frame and its clock starts at zero.
The projected caller of an ordinary function may represent a whole group.
Only the presence of that caller matters when the function returns.
-/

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
  rfl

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
      { m with ended := some (.owned (results.head?.getD .unit)) } st.id [.ended]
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
        rfl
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

end Kernel.InOrder
