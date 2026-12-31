module

public import Whitefoot.OwnProofs.ExitRowKept
public import Whitefoot.OwnProofs.RowEditShares
public import Whitefoot.OwnProofs.RowSelection
public import Whitefoot.OwnProofs.RowShares

/-!
# A binding a row moves owns its value (#2162)

Each consumption an event of a node states is at a written place, or names no
location at all (`named_event`): a move is of an operand [MOVE-1], an in-place
update takes the value of its target [OP-12], and an end take without a type
of its window has no location. So what a row consumes lies in a root the stack
types (`RowRoots.placed_root`), and a binding of the running activation it
consumes is one the body declares as an owner (`moved_own`). A reference
variable is never moved.
-/

@[expose] public section


namespace Kernel
namespace OwnedMoves

open RowShares

section Events
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths}

/-- A consumption with no written place has no location. -/
def Named (sa : SAccess Ty) : Prop := sa.kind = .consume → sa.place = none → sa.locs = []

omit [DecidableEq Ty] in
theorem named_read {sa : SAccess Ty} (h : sa.kind = .read) : Named sa := fun take => by
  rw [h] at take
  cases take

omit [DecidableEq Ty] in
theorem named_write {ls : List (Loc Ty)} {u : Bool} {pl : Option (RPlace Ty)} {subject : Option (Subject Ty)} :
    Named (⟨.write, ls, u, pl, subject⟩ : SAccess Ty) := fun take => by cases take

omit [DecidableEq Ty] in
theorem named_placed {k : AccessKind} {ls : List (Loc Ty)} {u : Bool} {p : RPlace Ty} {subject : Option (Subject Ty)} :
    Named (⟨k, ls, u, some p, subject⟩ : SAccess Ty) := fun _ none_ => by cases none_

omit [DecidableEq Ty] in
theorem named_resolve (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : AllOf Named (resolveAccesses kw c a p) :=
  AllOf.reads (fun _ h => named_read h) (RowEditEvents.allRead_resolveAccesses c a p)

omit [DecidableEq Ty] in
theorem named_valueRead (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : AllOf Named (valueRead kw c a p) :=
  fun _ h => named_read (valueRead_read h)

omit [DecidableEq Ty] in
theorem named_leaf (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) : AllOf Named (leafAccesses kw c a l) := by
  cases l with
  | lit => exact .nil
  | use p mode =>
    cases mode with
    | bare => exact .append (named_resolve c a p) (named_valueRead c a p)
    | move => exact .append (named_resolve c a p) (.cons named_placed .nil)

/-- Each consumption of an event is at a written place, or at no location. -/
theorem named_event (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) : AllOf Named (evAccesses kw c a k e) := by
  cases e with
  | call f args ws dest tail =>
    simp only [evAccesses]
    refine .flatMap fun arg _ => ?_
    cases arg with
    | own l => exact named_leaf c a l
    | ref q => exact named_resolve c a q
  | update p f args ws =>
    simp only [evAccesses]
    refine .append (.append (named_resolve c a p) (.cons named_placed .nil)) (.flatMap fun arg _ => ?_)
    cases arg with
    | own l => exact named_leaf c a l
    | ref q => exact named_resolve c a q
  | pop b x =>
    simp only [evAccesses]
    generalize c.body.placeTy c.tc b = t
    refine .append (named_resolve c a b) (.cons (named_read rfl) (.cons (named_read rfl) (.cons (named_read rfl)
      (.cons ?_ (.cons named_write (.cons named_write .nil))))))
    cases t with
    | none => exact fun _ _ => rfl
    | some t => exact named_placed
  | _ =>
    simp only [evAccesses]
    repeat' first
      | exact AllOf.nil
      | exact named_resolve _ _ _
      | exact named_valueRead _ _ _
      | exact named_leaf _ _ _
      | exact named_placed
      | exact named_write
      | exact named_read rfl
      | exact fun _ _ => rfl
      | exact (AllOf.flatMap fun l _ => named_leaf _ _ l)
      | refine AllOf.append ?_ ?_
      | refine AllOf.cons ?_ ?_
      | (refine AllOf.map ?_; intro _ _)
      | (refine AllOf.flatMap ?_; intro _ _)
      | split

end Events

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a row consumes lies in a root the stack types. -/
theorem consumed_typed {d : RowWhole C P Ty} (x : RowAccess d.toRowRun) (take : x.access.kind = .consume) :
    d.R.rootTy d.st.frames x.before x.access.place.root ≠ none := by
  obtain ⟨pre, e, post, left, sa, right, _, hacc, _, hmatch, hheld⟩ := x.matched
  cases hp : sa.place with
  | some p => exact RowRoots.placed_root x (by rw [take]; decide) hp hheld
  | none =>
    exfalso
    have mem : sa ∈ left ++ sa :: right := by simp
    rw [← hacc] at mem
    have found := matched_storage hmatch (matched_consume hmatch take)
    rw [named_event _ _ _ e sa mem ((matched_kind hmatch).1.symm.trans take) hp] at found
    simp at found

/-- A binding of the running activation that a row consumes whole is one the
body declares as an owner. -/
theorem moved_own (d : RowDone C P Ty) {a : Access} (mem : a ∈ RowEvent.accesses d.events) (take : a.kind = .consume)
    {y : String} (at_ : a.place = Place.binding d.f.act y) : ∃ t, d.b.decl? y = some (t, .own) := by
  obtain ⟨x, rfl⟩ := SelectionKept.access_of d.toRowRun mem
  have typed := consumed_typed (d := d.toRowWhole) x take
  rw [at_] at typed
  apply Classical.byContradiction
  intro none_
  exact typed (RowEditAccess.rootTy_none d.toRowContext.toInput x.before fun t decl => none_ ⟨t, decl⟩)

end OwnedMoves
end Kernel
