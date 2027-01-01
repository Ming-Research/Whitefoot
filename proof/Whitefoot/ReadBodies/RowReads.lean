module

public import Whitefoot.ReadBodies.PlainPlaces
public import Whitefoot.RowPrefix

/-!
# The reads of an operand, one by one

`Follows` says that the reads a row makes until it goes on past an operand are
those of a static list, in order. A row may stop on the way, for a reason it
gives or at a read the store does not allow. The reads before that, and the one
it stops at, are still those of the list. So the relation serves completed and
stopped rows alike, and no premise says that the operand or the row succeeds.

The reads leave the store as it is, and every one is judged in that store.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Q Ty : Type} {ok : Access → SAccess Ty → Prop} {r : StrandReach} {s : Store}
  {K K' : Row Q → Prop} {row : Row Q} {L L' : List (SAccess Ty)}

/-- The read a row makes at a place. -/
def readAt (r : StrandReach) (p : Place) : Access := { kind := .read, place := p.redirectBy r.redirect }

/-- From `row` in the store `s`, the reads of `L` come next, each standing in
`ok` to its static access, and then a row in `K`. -/
inductive Follows (ok : Access → SAccess Ty → Prop) (r : StrandReach) (s : Store) (K : Row Q → Prop) :
    Row Q → List (SAccess Ty) → Prop where
  | done {row : Row Q} : K row → Follows ok r s K row []
  | stop {why : String} {L : List (SAccess Ty)} : Follows ok r s K (.outside why) L
  | read {p : Place} {k : Held → Row Q} {sa : SAccess Ty} {L : List (SAccess Ty)} :
      ok (readAt r p) sa → (∀ v, s.get? (readAt r p).place = some v → Follows ok r s K (k v) L) →
      Follows ok r s K (.read p k) (sa :: L)

/-- One operand after another. -/
theorem Follows.append (h : Follows ok r s K row L)
    (next : ∀ row', K row' → Follows ok r s K' row' L') : Follows ok r s K' row (L ++ L') := by
  induction h with
  | done at_ => exact next _ at_
  | stop => exact .stop
  | read here _ ih => exact .read here fun v got => ih v got

theorem Follows.mono (h : Follows ok r s K row L) (sub : ∀ row', K row' → K' row') :
    Follows ok r s K' row L := by
  have := h.append (L' := []) fun row' at_ => .done (K := K') (sub row' at_)
  rwa [List.append_nil] at this

/-- The access a row attempts next is the list's next, completed or not. -/
theorem Follows.attempts (h : Follows ok r s K row L) {a : Access} {value : Option Held}
    (starts : row.attempt r = .access a value) :
    (K row ∧ L = []) ∨ ∃ sa rest, L = sa :: rest ∧ ok a sa := by
  cases h with
  | done at_ => exact .inl ⟨at_, rfl⟩
  | stop => cases starts
  | read here _ =>
    cases starts
    exact .inr ⟨_, _, rfl, here⟩

/-- The accesses of a list against static ones, in order. -/
inductive Paired (ok : Access → SAccess Ty → Prop) : List Access → List (SAccess Ty) → Prop where
  | nil : Paired ok [] []
  | cons {a : Access} {sa : SAccess Ty} {as : List Access} {L : List (SAccess Ty)} :
      ok a sa → Paired ok as L → Paired ok (a :: as) (sa :: L)

theorem Paired.snoc {as : List Access} {a : Access} {sa : SAccess Ty} (h : Paired ok as L) (last : ok a sa) :
    Paired ok (as ++ [a]) (L ++ [sa]) := by
  induction h with
  | nil => exact .cons last .nil
  | cons one _ ih => exact .cons one ih

private theorem accesses_snoc (es : List RowEvent) (a : Access) :
    RowEvent.accesses (es ++ [.access a none]) = RowEvent.accesses es ++ [a] := by
  simp [RowEvent.accesses, List.filterMap_append]

/-- Every cut of the row is within the operand, after a first part of its
reads and in the same store, or it comes after the whole operand. -/
theorem Follows.cut (h : Follows ok r s K row L) {now : Row Q} {t : Store} {acc : List RowEvent}
    (path : RowPrefix r row s now t acc) :
    (t = s ∧ ∃ L₁ L₂, L = L₁ ++ L₂ ∧ Paired ok (RowEvent.accesses acc) L₁ ∧ Follows ok r s K now L₂) ∨
    ∃ mid acc₁ acc₂, K mid ∧ acc = acc₁ ++ acc₂ ∧ Paired ok (RowEvent.accesses acc₁) L ∧
      RowPrefix r mid s now t acc₂ := by
  induction path with
  | entry => exact .inl ⟨rfl, [], L, rfl, .nil, h⟩
  | @step at_ u acc a added next t _ move ih =>
    rcases ih with ⟨rfl, L₁, L₂, split, before, left⟩ | ⟨mid, acc₁, acc₂, reached, split, before, past⟩
    · cases left with
      | done reached =>
        refine .inr ⟨at_, acc, added, reached, rfl, ?_, ?_⟩
        · rw [split, List.append_nil]
          exact before
        · exact RowPrefix.step .entry move
      | stop => cases move
      | @read p k sa rest here go =>
        cases move with
        | read ha hd hg =>
          subst ha
          refine .inl ⟨rfl, L₁ ++ [sa], rest, ?_, ?_, go _ hg⟩
          · rw [split, List.append_assoc, List.singleton_append]
          · rw [accesses_snoc]
            exact before.snoc here
    · refine .inr ⟨mid, acc₁, acc₂ ++ added, reached, ?_, before, past.step move⟩
      rw [split, List.append_assoc]

/-- The descriptor words of a slot [WIN-1]: both are read where the storage's
subscript depends on them, and the slot is computed from what they held. -/
theorem Follows.slot {sub : Subscript} {p : Place} {i : Nat} {k : Place → Row Q} {hd cp : SAccess Ty}
    (words : sub.reads = true → ok (readAt r (p.below [Layout.head])) hd ∧ ok (readAt r (p.below [Layout.cap])) cp)
    (read : ∀ h c : Int, sub.reads = true →
      s.get? (readAt r (p.below [Layout.head])).place = some (.owned (.int 64 false h)) →
      s.get? (readAt r (p.below [Layout.cap])).place = some (.owned (.int 64 false c)) →
      K (k (p.below (Layout.slotPath (sub.slot h.toNat c.toNat i)))))
    (fixed : sub.reads = false → K (k (p.below (Layout.slotPath (sub.slot 0 0 i))))) :
    Follows ok r s K (withSlot sub p i k) (if sub.reads then [hd, cp] else []) := by
  unfold withSlot
  cases reads : sub.reads with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .done (fixed reads)
  | true =>
    simp only [↓reduceIte]
    refine .read (words reads).1 fun h gotHead => ?_
    split
    · refine .read (words reads).2 fun c gotCap => ?_
      split
      · exact .done (read _ _ reads gotHead gotCap)
      · exact .stop
    · exact .stop

section
variable {prm : RowParams} {src : Source} {at_ : At Ty} {steps : List Tree} {es : List (StepR Ty)}
  {path : Path} {x : Tok} {b : String} {act : ActId} {scope : List (String × String)} {name : String}
  {fuel : Nat} {k : Held → Row Q}

/-- A place of fields read by value: one read, and then the value it found. -/
theorem Fields.valueRead {atom : String} {sa : SAccess Ty}
    (h : Fields prm src at_ (.node name (.node "pbase" [.leaf x] :: steps)) 0 steps es path)
    (node : at_.scope.lookup x.text = some b) (inScope : scope.lookup x.text = some b)
    (plain : measured? prm src (.node name (.node "pbase" [.leaf x] :: steps)) = none)
    (enough : steps.length + 2 < fuel)
    (here : ok (readAt r ((Place.binding act b).below path)) sa) :
    Follows ok r s (fun row => ∃ v, s.get? (readAt r ((Place.binding act b).below path)).place = some v ∧ row = k v)
      (withAtom prm src act scope fuel (.node atom [.node name (.node "pbase" [.leaf x] :: steps)]) k) [sa] := by
  cases fuel with
  | zero => cases enough
  | succ fuel =>
    have walk : withAtom prm src act scope (fuel + 1) (.node atom [.node name (.node "pbase" [.leaf x] :: steps)]) k =
        .read ((Place.binding act b).below path) k := by
      rw [withAtom]
      simp only [Tree.kids, plain]
      exact (h.place (m := {}) node inScope (Nat.lt_of_succ_lt_succ enough)).2
    rw [walk]
    exact .read here fun v got => .done ⟨v, got, rfl⟩

end

#print axioms Follows.cut
#print axioms Follows.slot
#print axioms Fields.valueRead

end Kernel.ReadBodies
