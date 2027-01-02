module

public import Whitefoot.ReadBodies.PlainPlaces
public import Whitefoot.Attempts
public import Whitefoot.OwnProofs.RowPart

/-!
# The accesses of an operand, one by one

`Follows` says that the accesses a row attempts until it goes on past an
operand are those of a static list, in order, each judged in the store before
it. A row may stop on the way, for a reason it gives or at an access the store
does not allow. The accesses before that, and the one it stops at, are still
those of the list. So the relation serves completed and stopped rows alike,
and no premise says that the operand or the row succeeds.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Q Ty : Type} {ok : Store → Access → Option Held → SAccess Ty → Prop} {r : StrandReach}
  {K K' : Row Q → Store → Prop} {row : Row Q} {s : Store} {L L' : List (SAccess Ty)}

/-- From `row` in the store `s`, the accesses of `L` come next, each standing
in `ok` to its static access, and then a row and a store in `K`. -/
inductive Follows (ok : Store → Access → Option Held → SAccess Ty → Prop) (r : StrandReach)
    (K : Row Q → Store → Prop) : Row Q → Store → List (SAccess Ty) → Prop where
  | done {row : Row Q} {s : Store} : K row s → Follows ok r K row s []
  | stop {why : String} {s : Store} {L : List (SAccess Ty)} : Follows ok r K (.outside why) s L
  | step {row : Row Q} {s : Store} {a : Access} {value : Option Held} {sa : SAccess Ty}
      {L : List (SAccess Ty)} :
      row.attempt r = .access a value → ok s a value sa →
      (∀ added next t, RowAdvance r row s a added next t → Follows ok r K next t L) →
      Follows ok r K row s (sa :: L)

/-- One operand after another, the later ones in the store the earlier leave. -/
theorem Follows.append (h : Follows ok r K row s L)
    (next : ∀ row' s', K row' s' → Follows ok r K' row' s' L') : Follows ok r K' row s (L ++ L') := by
  induction h with
  | done at_ => exact next _ _ at_
  | stop => exact .stop
  | step starts here _ ih => exact .step starts here fun added now t move => ih added now t move

theorem Follows.mono (h : Follows ok r K row s L) (sub : ∀ row' s', K row' s' → K' row' s') :
    Follows ok r K' row s L := by
  have all := h.append (L' := []) fun row' s' at_ => .done (K := K') (sub row' s' at_)
  rwa [List.append_nil] at all

/-- The access a row attempts next is the list's next, completed or not. -/
theorem Follows.attempts (h : Follows ok r K row s L) {a : Access} {value : Option Held}
    (starts : row.attempt r = .access a value) :
    (K row s ∧ L = []) ∨ ∃ sa rest, L = sa :: rest ∧ ok s a value sa := by
  cases h with
  | done at_ => exact .inl ⟨at_, rfl⟩
  | stop => cases starts
  | step own here _ =>
    cases own.symm.trans starts
    exact .inr ⟨_, _, rfl, here⟩

/-- Every cut of the row is within the operand, after as many accesses as the
list has before the next one, or it comes after the whole operand. -/
theorem Follows.cut (h : Follows ok r K row s L) {now : Row Q} {t : Store} {acc : List RowEvent}
    (path : RowPrefix r row s now t acc) :
    (∃ L₁ L₂, L = L₁ ++ L₂ ∧ (RowEvent.accesses acc).length = L₁.length ∧ Follows ok r K now t L₂) ∨
    ∃ mid u acc₁ acc₂, K mid u ∧ acc = acc₁ ++ acc₂ ∧ (RowEvent.accesses acc₁).length = L.length ∧
      RowPrefix r row s mid u acc₁ ∧ RowPrefix r mid u now t acc₂ := by
  induction path with
  | entry => exact .inl ⟨[], L, rfl, rfl, h⟩
  | @step at_ u acc a added next t before move ih =>
    rcases ih with ⟨L₁, L₂, split, count, left⟩ | ⟨mid, v, acc₁, acc₂, reached, split, count, first, past⟩
    · cases left with
      | done reached =>
        rw [List.append_nil] at split
        exact .inr ⟨at_, u, acc, added, reached, rfl, split ▸ count, before, .step .entry move⟩
      | stop => cases move
      | @step _ _ b value sa rest starts here go =>
        obtain ⟨_, attempted, _⟩ := move.attempted
        cases starts.symm.trans attempted
        refine .inl ⟨L₁ ++ [sa], rest, ?_, ?_, go _ _ _ move⟩
        · rw [split, List.append_assoc, List.singleton_append]
        · rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_append, count]
          rfl
    · refine .inr ⟨mid, v, acc₁, acc₂ ++ added, reached, ?_, count, first, past.step move⟩
      rw [split, List.append_assoc]

/-- The read a row makes at a place. -/
def readAt (r : StrandReach) (p : Place) : Access := { kind := .read, place := p.redirectBy r.redirect }

theorem Follows.read {p : Place} {k : Held → Row Q} {sa : SAccess Ty} (here : ok s (readAt r p) none sa)
    (go : ∀ v, s.get? (readAt r p).place = some v → Follows ok r K (k v) s L) :
    Follows ok r K (.read p k) s (sa :: L) := by
  refine .step rfl here fun added next t move => ?_
  cases move with
  | read _ _ hg => exact go _ hg

theorem Follows.consume {p : Place} {k : Held → Row Q} {sa : SAccess Ty} {mark : Bool}
    (here : ok s { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } none sa)
    (go : ∀ v t, s.get? (p.redirectBy r.redirect) = some v → s.put (p.redirectBy r.redirect) none = some t →
      Follows ok r K (k v) t L) :
    Follows ok r K (.consume p k mark) s (sa :: L) := by
  refine .step rfl here fun added next t move => ?_
  cases move with
  | consume _ _ hg hp => exact go _ _ hg hp

/-- The descriptor words of a slot [WIN-1]: both are read where the storage's
subscript depends on them, and the slot is computed from what they held. -/
theorem Follows.slot {sub : Subscript} {p : Place} {i : Nat} {k : Place → Row Q} {hd cp : SAccess Ty}
    (words : sub.reads = true →
      ok s (readAt r (p.below [Layout.head])) none hd ∧ ok s (readAt r (p.below [Layout.cap])) none cp)
    (read : ∀ h c : Int, sub.reads = true →
      s.get? (readAt r (p.below [Layout.head])).place = some (.owned (.int 64 false h)) →
      s.get? (readAt r (p.below [Layout.cap])).place = some (.owned (.int 64 false c)) →
      K (k (p.below (Layout.slotPath (sub.slot h.toNat c.toNat i)))) s)
    (fixed : sub.reads = false → K (k (p.below (Layout.slotPath (sub.slot 0 0 i)))) s) :
    Follows ok r K (withSlot sub p i k) s (if sub.reads then [hd, cp] else []) := by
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
variable [DecidableEq Ty] {prm : RowParams} {src : Source} {at_ : At Ty} {steps : List Tree}
  {es : List (StepR Ty)} {path : Path} {x : Tok} {b : String} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {k : Held → Row Q}

/-- An access and its static one agree on kind, mark, location and bounds. -/
def Matches (c : Ctx Ty) (val : Valuation) (entry : Store) (act : ActId) (now : Store) (a : Access)
    (_ : Option Held) (sa : SAccess Ty) : Prop :=
  accessMatches c.tc val entry now act [a.place] a sa = true

omit [DecidableEq Ty] in
private theorem notLength {prm : RowParams} {src : Source} {at_ : At Ty} {whole : Tree} {n : Nat}
    (h : Fields prm src at_ whole n steps es path) (tc : TypeCells Ty) (body : Body Ty) :
    isCapturedLength tc body ⟨.binding b, es⟩ = false := by
  cases h <;> rfl

/-- A place of fields read by value: the row makes the one read its leaf
lists, and goes on with the value found there. -/
theorem Fields.copies {atom : String} (kw : ReadWidths) (c : Ctx Ty) (val : Valuation) (entry : Store)
    (st : AState Ty) (straight : r.redirect = [])
    (h : Fields prm src at_ (.node "place" (.node "pbase" [.leaf x] :: steps)) 0 steps es path)
    (node : at_.scope.lookup x.text = some b) (inScope : scope.lookup x.text = some b)
    (plain : measured? prm src (.node "place" (.node "pbase" [.leaf x] :: steps)) = none)
    (enough : steps.length + 2 < fuel) :
    Follows (Matches c val entry act) r
      (fun row t => t = s ∧ ∃ v, s.get? ((Place.binding act b).below path) = some v ∧ row = k v)
      (withAtom prm src act scope fuel (.node atom [.node "place" (.node "pbase" [.leaf x] :: steps)]) k) s
      (leafAccesses kw c st (.use ⟨.binding b, es⟩ .bare)) := by
  have silent : resolveAccesses kw c st ⟨.binding b, es⟩ = [] :=
    h.silent (off := offsetReads kw c st) (r := .binding b) fun _ e => by cases e
  have list : leafAccesses kw c st (.use ⟨.binding b, es⟩ .bare) =
      [⟨.read, resolve st ⟨.binding b, es⟩, false, some ⟨.binding b, es⟩, none⟩] := by
    simp only [leafAccesses, silent, List.nil_append,
      Kernel.valueRead, lengthOmitted, notLength h, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have same : ∀ p : Place, p.redirectBy r.redirect = p := fun p => by rw [straight]; rfl
  cases fuel with
  | zero => cases enough
  | succ fuel =>
    have walk : withAtom prm src act scope (fuel + 1)
        (.node atom [.node "place" (.node "pbase" [.leaf x] :: steps)]) k =
        .read ((Place.binding act b).below path) k := by
      refine Eq.trans ?_ (h.place (m := {}) (k := fun q => .read q.place k) node inScope
        (Nat.lt_of_succ_lt_succ enough)).2
      rw [withAtom]
      dsimp only [Tree.kids]
      split
      · next e => cases e
      · next e => cases e
      · next e => simp at e
      · next e =>
        obtain rfl := (List.cons.inj e).1
        simp only [plain]
      · next _ _ _ none_ => exact absurd rfl (none_ _)
    rw [walk, list]
    refine .read ?_ fun v got => .done ⟨rfl, v, ?_, rfl⟩
    · unfold Matches
      simp only [readAt, same]
      exact h.matched c.tc val entry s act _ st b .read
    · simpa only [readAt, same] using got

/-- The same place moved out of: one consumption, and the rest of the row in
the store it leaves. -/
theorem Fields.moves {atom : String} {mv : Tok} (kw : ReadWidths) (c : Ctx Ty) (val : Valuation) (entry : Store)
    (st : AState Ty) (straight : r.redirect = [])
    (h : Fields prm src at_ (.node "place" (.node "pbase" [.leaf x] :: steps)) 0 steps es path)
    (node : at_.scope.lookup x.text = some b) (inScope : scope.lookup x.text = some b)
    (whole : savedOffset? mv (.node "place" (.node "pbase" [.leaf x] :: steps)) = none)
    (enough : steps.length + 2 < fuel) :
    Follows (Matches c val entry act) r
      (fun row t => ∃ v, s.get? ((Place.binding act b).below path) = some v ∧
        s.put ((Place.binding act b).below path) none = some t ∧ row = k v)
      (withAtom prm src act scope fuel (.node atom [.leaf mv, .node "place" (.node "pbase" [.leaf x] :: steps)]) k) s
      (leafAccesses kw c st (.use ⟨.binding b, es⟩ .move)) := by
  have silent : resolveAccesses kw c st ⟨.binding b, es⟩ = [] :=
    h.silent (off := offsetReads kw c st) (r := .binding b) fun _ e => by cases e
  have list : leafAccesses kw c st (.use ⟨.binding b, es⟩ .move) =
      [⟨.consume, resolve st ⟨.binding b, es⟩, false, some ⟨.binding b, es⟩, none⟩] := by
    simp only [leafAccesses, silent, List.nil_append]
  have same : ∀ p : Place, p.redirectBy r.redirect = p := fun p => by rw [straight]; rfl
  cases fuel with
  | zero => cases enough
  | succ fuel =>
    have walk : withAtom prm src act scope (fuel + 1)
        (.node atom [.leaf mv, .node "place" (.node "pbase" [.leaf x] :: steps)]) k =
        .consume ((Place.binding act b).below path) k := by
      rw [withAtom]
      simp only [Tree.kids, whole]
      exact (h.place (m := {}) node inScope (Nat.lt_of_succ_lt_succ enough)).2
    rw [walk, list]
    refine .consume ?_ fun v t got put => .done ⟨v, ?_, ?_, rfl⟩
    · unfold Matches
      simp only [same]
      exact h.matched c.tc val entry s act _ st b .consume
    · rwa [same] at got
    · rwa [same] at put

end

#print axioms Follows.cut
#print axioms Follows.slot
#print axioms Fields.copies
#print axioms Fields.moves

end Kernel.ReadBodies
