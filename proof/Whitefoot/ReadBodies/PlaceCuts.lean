module

public import Whitefoot.ReadBodies.ResolutionSteps
public import Whitefoot.OwnProofs.StateLanding

/-!
# Where a row stands in a place, and what its node names there

At each step of a place the row has one machine place and the node has a
written path. `Stands` says that one location the path resolves to selects
that machine place, within its bounds, in the store before the next access.
It is kept by every step that goes on to one place, and it gives the match of
the access made there. A subscript also needs the descriptor it selects by,
which the certificates and the typed store supply at the use.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty Q : Type} {tc : TypeCells Ty} {c : Ctx Ty} {val : Valuation}
  {entry s : Store} {act : ActId} {st : AState Ty} {p : RPlace Ty} {q q' : Place} {e : StepR Ty}
  {l : Loc Ty}

/-- The store a location is read in, at a cut with the store `s`. -/
def inStore (entry s : Store) (act : ActId) (l : Loc Ty) : Store := formationStore entry s act l.known.root

/-- A location selects one machine place, or covers it. -/
def selects (tc : TypeCells Ty) (val : Valuation) (t : Store) (act : ActId) (q : Place) : Loc Ty → Prop
  | .path p => concretize tc val t act p = some (.one q)
  | .cover a _ _ _ => (concretize tc val t act a).any (·.holds q) = true

/-- The written path names, among its locations, the machine place `q`. -/
def Stands (tc : TypeCells Ty) (val : Valuation) (entry s : Store) (act : ActId) (st : AState Ty)
    (p : RPlace Ty) (q : Place) : Prop :=
  ∃ l ∈ resolve st p, l.boundedAt tc val (inStore entry s act l) act = true ∧
    selects tc val (inStore entry s act l) act q l

private theorem take_last (p : RPlace Ty) (e : StepR Ty) : (p.extend [e]).take p.steps.length = p := by
  simp only [RPlace.take, RPlace.extend, List.take_left]

private theorem take_before {n : Nat} (lt : n < p.steps.length) : (p.extend [e]).take n = p.take n := by
  simp only [RPlace.take, RPlace.extend, List.take_append_of_le_length (Nat.le_of_lt lt)]

private theorem step_before {n : Nat} (lt : n < p.steps.length) : (p.extend [e]).steps[n]? = p.steps[n]? :=
  List.getElem?_append_left lt

private theorem step_last : (p.extend [e]).steps[p.steps.length]? = some e := by
  simp [RPlace.extend]

private theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) :
    ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

variable [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- A bounded path stays so over a step whose bound and shape hold at the
place it has reached. -/
theorem bounded_snoc {t : Store} (h : Loc.boundedAt tc val t act (.path p) = true)
    (here : concretize tc val t act p = some (.one q))
    (bound : (Sel.one q).stepBound tc val t e = true) (shape : (Sel.one q).stepShaped tc val t e = true) :
    Loc.boundedAt tc val t act (.path (p.extend [e])) = true := by
  obtain ⟨b, sh⟩ := Bool.and_eq_true_iff.mp h
  have length : (p.extend [e]).steps.length = p.steps.length + 1 := by simp [RPlace.extend]
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun n mem => ?_, List.all_eq_true.mpr fun n mem => ?_⟩
  · dsimp only [Loc.known] at mem ⊢
    rw [length] at mem
    have le := List.mem_range.mp mem
    by_cases lt : n < p.steps.length
    · rw [step_before lt, take_before lt]
      exact List.all_eq_true.mp b n (List.mem_range.mpr lt)
    · obtain rfl : n = p.steps.length := by omega
      have len : lenOf tc val t act p = (Sel.one q).len? t := by simp [lenOf, here, Sel.len?]
      rw [step_last, take_last]
      cases e <;> cases k : (Sel.one q).len? t <;>
        simp [Query.holds, Sel.stepBound, len, k, here] at bound ⊢ <;> exact bound
  · dsimp only [Loc.known] at mem ⊢
    rw [length] at mem
    have le := List.mem_range.mp mem
    by_cases lt : n < p.steps.length
    · rw [step_before lt, take_before lt]
      exact List.all_eq_true.mp sh n (List.mem_range.mpr lt)
    · obtain rfl : n = p.steps.length := by omega
      rw [step_last, take_last]
      simp only [here, Option.all_some, shape]

private theorem covers_on {a : Place} (h : a.covers q = true) (under : q.covers q' = true) : a.covers q' = true := by
  obtain ⟨r, pre⟩ := ov_covers_iff.mp h
  obtain ⟨r', pre'⟩ := ov_covers_iff.mp under
  exact ov_covers_iff.mpr ⟨r'.trans r, pre.trans pre'⟩

private theorem holds_on {x : Sel} (h : x.holds q = true) (under : q.covers q' = true) : x.holds q' = true := by
  unfold Sel.holds at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨a, mem, cov⟩ := List.any_eq_true.mp h
    exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨a, mem, covers_on cov under⟩))
  · refine Bool.or_eq_true_iff.mpr (.inr ?_)
    cases x with
    | one => cases h
    | elems b es =>
      obtain ⟨h, ne⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨keyed, cov⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨keyed, covers_on cov under⟩, ?_⟩
      refine bne_iff_ne.mpr fun eq => ?_
      rw [eq] at under
      exact (bne_iff_ne.mp ne) (covers_antisymm under cov)

/-- One more step on both sides. -/
theorem Stands.step (h : Stands tc val entry s act st p q) (plain : e ≠ .deref) (under : q.covers q' = true)
    (goes : ∀ root, formationStep tc val (formationStore entry s act root) (.one q) e = some (.one q')) :
    Stands tc val entry s act st (p.extend [e]) q' := by
  obtain ⟨l, mem, bounded, sel⟩ := h
  refine ⟨l.extend [e], ?_, ?_⟩
  · rw [← StateLanding.resolve_extend_step st p plain]
    exact List.mem_map.mpr ⟨l, mem, rfl⟩
  · cases l with
    | cover a t suf measured =>
      refine ⟨bounded, ?_⟩
      dsimp only [selects, Loc.extend, inStore, Loc.known] at sel ⊢
      obtain ⟨x, hx, holds⟩ := any_some sel
      rw [hx]
      exact holds_on holds under
    | path a =>
      have at_ := goes a.root
      unfold formationStep at at_
      split at at_
      · next ok =>
        obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp ok
        refine ⟨bounded_snoc bounded sel bound shape, ?_⟩
        show concretize tc val (formationStore entry s act a.root) act ⟨a.root, a.steps ++ [e]⟩ = _
        rw [ov_conc_snoc]
        have sel' : concretize tc val (formationStore entry s act a.root) act ⟨a.root, a.steps⟩ = some (.one q) := sel
        rw [sel']
        exact at_
      · cases at_

/-- A field, a payload field or a measure is under every place. -/
theorem Stands.below (h : Stands tc val entry s act st p q) {i : Nat}
    (part : e = .field i ∨ (∃ v, e = .payload v i) ∨ e = .measure i) :
    Stands tc val entry s act st (p.extend [e]) (q.below [i]) := by
  have under : q.covers (q.below [i]) = true := ov_covers_iff.mpr ⟨rfl, ⟨[i], rfl⟩⟩
  rcases part with rfl | ⟨v, rfl⟩ | rfl <;> exact h.step (by intro eq; cases eq) under fun _ => rfl

omit [DecidableEq Ty] in
/-- The read of the place a row stands at is the one its node lists. -/
theorem Stands.reads (h : Stands tc val entry s act st p q) {dests : List Place} {w : Option (RPlace Ty)} :
    accessMatches tc val entry s act dests { kind := .read, place := q } ⟨.read, resolve st p, false, w, none⟩ =
      true := by
  obtain ⟨l, mem, bounded, sel⟩ := h
  have reached : concretizesB tc val (inStore entry s act l) act l q = true := by
    cases l with
    | path a =>
      have sel' : concretize tc val (inStore entry s act (.path a)) act a = some (.one q) := sel
      simp [concretizesB, sel', Sel.places]
    | cover a t suf measured => exact sel
  have some_ : (resolve st p).any (fun l =>
      concretizesB tc val (formationStore entry s act l.known.root) act l q &&
        (l.boundedAt tc val (formationStore entry s act l.known.root) act &&
          (true || l.stored tc val (formationStore entry s act l.known.root) act q))) = true :=
    List.any_eq_true.mpr ⟨l, mem, Bool.and_eq_true_iff.mpr ⟨reached, Bool.and_eq_true_iff.mpr ⟨bounded, rfl⟩⟩⟩
  unfold accessMatches
  simpa using some_

/-- The read of a descriptor word of that place. -/
theorem Stands.word (h : Stands tc val entry s act st p q) {dests : List Place} (w : Nat) :
    accessMatches tc val entry s act dests { kind := .read, place := q.below [w] } (wordRead (resolve st p) p w) =
      true := by
  have at_ := (h.below (e := .measure w) (i := w) (.inr (.inr rfl))).reads (dests := dests)
    (w := some (p.extend [.measure w]))
  rwa [← StateLanding.resolve_extend_step st p (by intro eq; cases eq)] at at_

/-- A subscript of a place, after its offset [OP-4]: the row reads the words
its slot depends on, if any, as the node lists them, and both go on to one
slot. `kept` holds while a row has not written its parameters' entry copies. -/
theorem Stands.subscript (h : Stands c.tc val entry s act st p q) {t : Ty} {i : Sym} {r : StrandReach}
    {k : Place → Row Q} {n hd cp : Nat} (straight : r.redirect = [])
    (kept : ∀ root q, (formationStore entry s act root).get? q = s.get? q)
    (room : descriptor s q = some (n, hd, cp)) (below : val i < n) (fits : n ≤ cp)
    (whole : c.tc.segmented t = false)
    (flat : (c.tc.subscript t).reads = false → ∀ a b j, (c.tc.subscript t).slot a b j = (c.tc.subscript t).slot 0 0 j)
    (one : (resolve st p).any Loc.elems = false) :
    Follows (Matches c val entry act) r
      (fun row now => now = s ∧ ∃ q', row = k q' ∧ Stands c.tc val entry s act st (p.extend [.index t i]) q')
      (withSlot (c.tc.subscript t) q (val i) k) s
      (if !(resolve st p).any Loc.elems && (c.tc.subscript t).reads then
        [wordRead (resolve st p) p Layout.head, wordRead (resolve st p) p Layout.cap] else []) := by
  have same : ∀ p : Place, p.redirectBy r.redirect = p := fun p => by rw [straight]; rfl
  have words : wordAt s q Layout.len = some n ∧ wordAt s q Layout.head = some hd ∧ wordAt s q Layout.cap = some cp := by
    unfold descriptor at room
    split at room
    · next a b c => cases room; exact ⟨a, b, c⟩
    · cases room
  have word : ∀ root w, wordAt (formationStore entry s act root) q w = wordAt s q w := fun root w => by
    unfold wordAt
    rw [kept]
  have desc : ∀ root, descriptor (formationStore entry s act root) q = some (n, hd, cp) := fun root => by
    unfold descriptor
    rw [word, word, word, words.1, words.2.1, words.2.2]
  have next : Stands c.tc val entry s act st (p.extend [.index t i])
      (q.below (Layout.slotPath ((c.tc.subscript t).slot hd cp (val i)))) := by
    refine h.step (by intro eq; cases eq) (ov_covers_iff.mpr ⟨rfl, ⟨_, rfl⟩⟩) fun root => ?_
    have len : (Sel.one q).len? (formationStore entry s act root) = some n := by
      simp only [Sel.len?, word, words.1]
    simp [formationStep, Sel.stepBound, Sel.stepShaped, Sel.lenShaped, selStep, slotPlaces, len, desc, below,
      fits, whole]
  have list : (!(resolve st p).any Loc.elems && (c.tc.subscript t).reads) = (c.tc.subscript t).reads := by
    rw [one]; rfl
  rw [list]
  refine Follows.slot (fun _ => ⟨?_, ?_⟩) (fun a b reads gotHead gotCap => ?_) fun reads => ?_
  · unfold Matches
    simp only [readAt, same]
    exact h.word _
  · unfold Matches
    simp only [readAt, same]
    exact h.word _
  · simp only [readAt, same] at gotHead gotCap
    have ha : a.toNat = hd := by
      have := words.2.1
      simp only [wordAt, gotHead, Option.some.injEq] at this
      exact this
    have hb : b.toNat = cp := by
      have := words.2.2
      simp only [wordAt, gotCap, Option.some.injEq] at this
      exact this
    exact ⟨rfl, _, rfl, by rw [ha, hb]; exact next⟩
  · exact ⟨rfl, _, rfl, by rw [← flat reads hd cp]; exact next⟩

#print axioms Stands.step
#print axioms Stands.reads
#print axioms Stands.subscript

end Kernel.ReadBodies
