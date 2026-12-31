module

public import Whitefoot.OwnProofs.MemberEffects

/-!
# Projecting work owed before the next row

The walks of owned values and the pending work they produce do not
mention code points. Their events still use the origin of the strand.
-/

@[expose] public section


namespace Kernel.InOrder

variable {P Ty : Type} [PointReading P] (clock : Numbering) (n : NodeMap P Ty)

local notation "projected" => project clock n

def withPending (pair : Machine P × List Pending) : Machine (Point P) × List Pending :=
  (projected pair.1, pair.2)

theorem project_endHandle (m : Machine P) (s : StrandId) (o : ObjId) (r : Option Place) :
    endHandle (projected m) s o r = (endHandle m s o r).map (withPending clock n) := by
  have set : ∀ ob, (projected m).setObj o ob = projected (m.setObj o ob) := fun _ => rfl
  simp only [endHandle, show (projected m).obj? o = m.obj? o from rfl, set, project_emit]
  cases m.obj? o with
  | none => rfl
  | some ob =>
    dsimp only
    split
    · rfl
    split <;> rfl

theorem project_endHandles (m : Machine P) (s : StrandId) (os : List ObjId) :
    endHandles (projected m) s os = (endHandles m s os).map (withPending clock n) := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih =>
    rw [endHandles, endHandles, project_endHandle]
    cases endHandle m s o none with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨u, ps⟩
      simp only [Except.map, withPending, ih]
      cases endHandles u s os with
      | error => rfl
      | ok pair => cases pair; rfl

theorem project_release (walk : Owned → List ObjId) (m : Machine P) (s : StrandId) (p : Place) :
    release walk (projected m) s p = (release walk m s p).map (withPending clock n) := by
  simp only [release, show (projected m).store = m.store from rfl]
  cases m.store.get? p <;> cases m.store.put p none <;> try rfl
  rename_i h store
  have emitted := project_emit clock n { m with store } s [.access { kind := .consume, place := p }]
  cases h with
  | ref | range =>
    exact congrArg (fun x => Except.ok (ε := String) (x, ([] : List Pending))) emitted
  | owned v =>
    let u := ({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }]
    change endHandles (if v.allocations == 0 then (projected { m with store }).emit s
        [.access { kind := .consume, place := p }] else
        ((projected { m with store }).emit s [.access { kind := .consume, place := p }]).emit s
          [.free v.allocations]) s (walk v) =
      (endHandles (if v.allocations == 0 then u else u.emit s [.free v.allocations]) s (walk v)).map
        (withPending clock n)
    rw [emitted]
    split
    · exact project_endHandles clock n u s _
    · rw [project_emit, project_endHandles]

theorem project_endOfLife (m : Machine P) (s : StrandId) (o : ObjId) (r : Option Place) :
    endOfLife (projected m) s o r = (endOfLife m s o r).map (withPending clock n) := by
  have set : ∀ ob, (projected m).setObj o ob = projected (m.setObj o ob) := fun _ => rfl
  have storeEq : ∀ u : Machine P, (projected u).store = u.store := fun _ => rfl
  have walkEq : ∀ u : Machine P, (projected u).walk? o = u.walk? o := fun _ => rfl
  simp only [endOfLife, show (projected m).obj? o = m.obj? o from rfl, set, project_emit, storeEq, walkEq]
  cases m.obj? o with
  | none => rfl
  | some ob =>
    dsimp only
    split
    · rfl
    cases r with
    | none => dsimp only; split <;> rfl
    | some dest =>
      dsimp only
      split
      · rfl
      split
      · rfl
      split
      · rfl
      rename_i store _
      let u := (m.setObj o { ob with live := false }).emit s [.endOfLife o true]
      let root : Place := ⟨ob.kind.root o, []⟩
      exact congrArg (fun x => Except.ok (ε := String) (x, ([] : List Pending)))
        (project_emit clock n { u with store } s
          [.access { kind := .consume, place := root }, .access { kind := .write, place := dest }])

/-- Reading several frames as one still leaves a frame until the
last activation has returned. -/
theorem stack_empty (fs : List (Frame P)) : (stack n fs).isEmpty = fs.isEmpty := by
  cases fs with
  | nil => rfl
  | cons f rest =>
    change (push n f (stack n rest)).isEmpty = false
    cases stack n rest with
    | nil => rfl
    | cons g gs => rw [push]; split <;> rfl

def projectStep : StrandStep P → StrandStep (Point P)
  | .next u es => .next (projected u) es
  | .stop reason => .stop reason
  | .absent => .absent
  | .completed => .completed

local notation "mapped" => strand Point.own (stack n) clock.number

theorem project_pending (m : Machine P) (st : Strand P) (p : Pending) :
    pendingStep (projected m) (mapped st) p = projectStep clock n (pendingStep m st p) := by
  have idEq : (mapped st).id = st.id := rfl
  have storeEq : (projected m).store = m.store := rfl
  cases p with
  | release dest walk =>
    simp only [pendingStep, storeEq, idEq, project_release]
    cases release walk m st.id dest with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨u, ps⟩
      simp only [Except.map, withPending, projectStep, project_set]
      rfl
  | endOfLife o r =>
    simp only [pendingStep, idEq, project_endOfLife]
    cases endOfLife m st.id o r with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨u, ps⟩
      simp only [Except.map, withPending, projectStep, project_set]
      rfl
  | drop act =>
    have empty : (mapped st).frames.isEmpty = st.frames.isEmpty := stack_empty n st.frames
    simp only [pendingStep, storeEq, idEq, empty, project_emit]
    split
    · rfl
    simp only [projectStep, project_set]
    rfl

end Kernel.InOrder
