module

public import Whitefoot.RowCover
public import Whitefoot.StampedRow
public import Whitefoot.ViewsAgree

/-! Projections of an identified row batch and of a substituted declaration. -/

@[expose] public section


namespace Kernel.CallProof

def rowEventAt (s origin : StrandId) (k : EvKind) : Event :=
  { strand := s, origin, kind := k }

def accessOfEvent (e : Event) : Option (StrandId × Access) :=
  match e.kind with
  | .access a => some (e.strand, a)
  | _ => none

private theorem stampedAccesses (s origin : StrandId) (w : WindowStamp) (es : List RowEvent) :
    ((es.map w.kind).map (rowEventAt s origin)).filterMap accessOfEvent =
      (RowEvent.accesses es).map (fun a => (s, w.access a)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | access a _ => exact congrArg (List.cons (s, w.access a)) ih
    | refBind => exact ih

/-- Filtering out bindings and the optional boundary preserves every access index. -/
theorem stampedAccessAt {P : Type} {m n : Machine P} {s origin : StrandId}
    {w : WindowStamp} {es : List RowEvent} {later : List Event}
    {i : Nat} {raw : Access}
    (batch : stepEvents m n = (w.kinds es).map
      (fun k => ({ strand := s, origin, kind := k } : Event)) ++ later)
    (atRow : (RowEvent.accesses es)[i]? = some raw) :
    (stepAccesses m n)[i]? = some (s, w.access raw) := by
  change ((stepEvents m n).filterMap accessOfEvent)[i]? = _
  change stepEvents m n = (w.kinds es).map (rowEventAt s origin) ++ later at batch
  rw [batch, WindowStamp.kinds, List.map_append, List.append_assoc,
    List.filterMap_append, stampedAccesses,
    List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp atRow).1)]
  simp [atRow]

/-- The access index counts only accesses. The boundary index counts all row
events, including bindings. Subsequent control events may repeat an access. -/
theorem stampedRowAt {P : Type} {m n : Machine P} {s origin : StrandId}
    {w : WindowStamp} {b : WindowBoundary} {es : List RowEvent} {later : List Event}
    {i : Nat} {raw : Access}
    (batch : stepEvents m n = (w.kinds es).map
      (fun k => ({ strand := s, origin, kind := k } : Event)) ++ later)
    (boundary : w.boundary = some b) (atRow : (RowEvent.accesses es)[i]? = some raw) :
    (stepAccesses m n)[i]? = some (s, w.access raw) ∧
    (stepEvents m n)[es.length]? = some { strand := s, origin, kind := .window b } := by
  have split : stepEvents m n = (es.map w.kind).map (rowEventAt s origin) ++
      (rowEventAt s origin (.window b) :: later) := by
    rw [batch, WindowStamp.kinds, boundary, List.map_append, List.append_assoc]
    rfl
  refine ⟨stampedAccessAt batch atRow, ?_⟩
  rw [split, List.getElem?_append_right (by simp)]
  simp [rowEventAt]

/-- Project the chosen substitution only after retaining its argument and
declared steps. Membership in the projected list alone loses this information. -/
theorem substRow_contributes {T K : Type} {prog : Prog T K} {body : BodyView T}
    {i : Nat} {site : CallSite} {decl : Boundary T K} {effect : CallEffect}
    (called : (∃ next, body.node i = .call site next) ∨ (∃ facts, body.node i = .tail site facts))
    (found : boundaryOf prog site.callee = some decl)
    (sub : effect ∈ decl.substRow site.args) :
    effect.access ∈ nodeContributes prog body i := by
  have member : effect ∈ callAccesses decl site.args := List.mem_append_left _ sub
  rcases called with ⟨_, h⟩ | ⟨_, h⟩ <;>
    simp only [nodeContributes, h, found] <;>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨effect, member, rfl⟩)

end Kernel.CallProof
