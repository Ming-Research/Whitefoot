module

public import Whitefoot.ReadBodies.PlaceCuts

/-!
# Where a row stands in a run of elements

A range step leaves the row at a run of elements and no single place, until a
subscript takes one of them [REF-4, OP-4]. `Along` says of a whole selection
what `Stands` says of one place: a location the written path resolves to makes
that selection, within its bounds, in the store before the next access. The
row checks the order of a run's endpoints and an offset against the elements
it holds, so a step over a run needs no fact about the store.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty Q : Type} {tc : TypeCells Ty} {c : Ctx Ty} {val : Valuation}
  {entry s : Store} {act : ActId} {st : AState Ty} {p : RPlace Ty} {q : Place} {e : StepR Ty}
  {x y : Sel} {b : RunBase} {es : List Place} {t : Ty} {i j : Sym}

/-- A location makes the selection `x`, or covers each place of it. -/
def selectsAll (tc : TypeCells Ty) (val : Valuation) (t : Store) (act : ActId) (x : Sel) : Loc Ty → Prop
  | .path p => concretize tc val t act p = some x
  | .cover a _ _ _ => ∀ q ∈ x.places, (concretize tc val t act a).any (·.holds q) = true

/-- The written path names, among its locations, the selection `x`. -/
def Along (tc : TypeCells Ty) (val : Valuation) (entry s : Store) (act : ActId) (st : AState Ty)
    (p : RPlace Ty) (x : Sel) : Prop :=
  ∃ l ∈ resolve st p, l.boundedAt tc val (inStore entry s act l) act = true ∧
    selectsAll tc val (inStore entry s act l) act x l

theorem Stands.along (h : Stands tc val entry s act st p q) : Along tc val entry s act st p (.one q) := by
  obtain ⟨l, mem, bounded, sel⟩ := h
  refine ⟨l, mem, bounded, ?_⟩
  cases l with
  | path a => exact sel
  | cover a t suf measured =>
    intro q' mem'
    obtain rfl := List.mem_singleton.mp mem'
    exact sel

theorem Along.stands (h : Along tc val entry s act st p (.one q)) : Stands tc val entry s act st p q := by
  obtain ⟨l, mem, bounded, sel⟩ := h
  refine ⟨l, mem, bounded, ?_⟩
  cases l with
  | path a => exact sel
  | cover a t suf measured => exact sel q (List.mem_singleton.mpr rfl)

private theorem covers_self (z : Place) : z.covers z = true := ov_covers_iff.mpr ⟨rfl, List.prefix_refl _⟩

private theorem any_holds {o : Option Sel} {a q : Place} (h : o.any (·.holds a) = true) (under : a.covers q = true) :
    o.any (·.holds q) = true := by
  cases o with
  | none => cases h
  | some z => exact holds_on (x := z) h under

section
variable [DecidableEq Ty]

/-- One more step of the written path, where the row goes on to what it
selects. -/
theorem Along.step (h : Along tc val entry s act st p x) (plain : e ≠ .deref)
    (under : ∀ z ∈ y.places, ∃ a ∈ x.places, a.covers z = true)
    (goes : ∀ root, formationStep tc val (formationStore entry s act root) x e = some y) :
    Along tc val entry s act st (p.extend [e]) y := by
  obtain ⟨l, mem, bounded, sel⟩ := h
  refine ⟨l.extend [e], ?_, ?_⟩
  · rw [← StateLanding.resolve_extend_step st p plain]
    exact List.mem_map.mpr ⟨l, mem, rfl⟩
  · cases l with
    | cover a t suf measured =>
      refine ⟨bounded, fun z mem' => ?_⟩
      obtain ⟨w, inside, cov⟩ := under z mem'
      exact any_holds (sel w inside) cov
    | path a =>
      have at_ := goes a.root
      unfold formationStep at at_
      split at at_
      · next ok =>
        obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp ok
        refine ⟨bounded_snoc bounded sel bound shape, ?_⟩
        show concretize tc val (formationStore entry s act a.root) act ⟨a.root, a.steps ++ [e]⟩ = _
        rw [ov_conc_snoc]
        have sel' : concretize tc val (formationStore entry s act a.root) act ⟨a.root, a.steps⟩ = some x := sel
        rw [sel']
        exact at_
      · cases at_

/-- A subscript of a run takes the element the row finds at its offset. -/
theorem Along.element (h : Along tc val entry s act st p (.elems b es)) (hit : es[val i]? = some q) :
    Stands tc val entry s act st (p.extend [.index t i]) q := by
  obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.mp hit
  refine (h.step (y := .one q) (by intro eq; cases eq) (fun z mem => ?_) fun root => ?_).stands
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨z, List.mem_of_getElem? hit, covers_self z⟩
  · simp [formationStep, Sel.stepBound, Sel.stepShaped, Sel.lenShaped, selStep, Sel.len?, lt, at_]

/-- A range step over a run keeps its base and takes its elements in order. -/
theorem Along.slice (h : Along tc val entry s act st p (.elems b es)) (keyed : b.keyed = false)
    (order : val i ≤ val j) (bound : val j ≤ es.length) :
    Along tc val entry s act st (p.extend [.range t i j])
      (.elems (b.advance (val i)) ((es.drop (val i)).take (val j - val i))) := by
  refine h.step (by intro eq; cases eq) (fun z mem => ?_) fun root => ?_
  · exact ⟨z, List.mem_of_mem_drop (List.mem_of_mem_take mem), covers_self z⟩
  · simp [formationStep, Sel.stepBound, Sel.stepShaped, Sel.lenShaped, selStep, Sel.len?, keyed, order, bound]

/-- A range step over the storage at one place selects its slots in logical
order. -/
theorem Stands.range (h : Stands tc val entry s act st p q) {n hd cp : Nat}
    (kept : ∀ root q, (formationStore entry s act root).get? q = s.get? q)
    (room : descriptor s q = some (n, hd, cp)) (order : val i ≤ val j) (bound : val j ≤ n) (fits : n ≤ cp)
    (whole : tc.segmented t = false) :
    Along tc val entry s act st (p.extend [.range t i j])
      (.elems (q.run.advance (val i)) (slotPlaces (tc.subscript t) q hd cp (offsets (val i) (val j)))) := by
  have word : ∀ root w, wordAt (formationStore entry s act root) q w = wordAt s q w := fun root w => by
    unfold wordAt
    rw [kept]
  have desc : ∀ root, descriptor (formationStore entry s act root) q = some (n, hd, cp) := fun root => by
    rw [← room]
    unfold descriptor
    rw [word, word, word]
  have len : ∀ root, wordAt (formationStore entry s act root) q Layout.len = some n := fun root => by
    have := desc root
    unfold descriptor at this
    split at this
    · next a _ _ => cases this; exact a
    · cases this
  refine h.along.step (by intro eq; cases eq) (fun z mem => ?_) fun root => ?_
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨q, List.mem_singleton.mpr rfl, ov_covers_iff.mpr ⟨rfl, ⟨_, rfl⟩⟩⟩
  · simp [formationStep, Sel.stepBound, Sel.stepShaped, Sel.lenShaped, selStep, Sel.len?, len root, desc root,
      order, bound, fits, whole]

end

/-- The read of one place of a selection is among what its path's read names. -/
theorem Along.reads (h : Along tc val entry s act st p x) (mem : q ∈ x.places) {dests : List Place}
    {w : Option (RPlace Ty)} {k : KeyRead} :
    accessMatches tc val entry s act dests { kind := .read, place := q }
      ⟨.read, resolve st p, false, w, some (.key k)⟩ = true := by
  obtain ⟨l, inside, bounded, sel⟩ := h
  have reached : concretizesB tc val (inStore entry s act l) act l q = true := by
    cases l with
    | path a =>
      have sel' : concretize tc val (inStore entry s act (.path a)) act a = some x := sel
      simp [concretizesB, sel', mem]
    | cover a t suf measured => exact sel q mem
  have some_ : (resolve st p).any (fun l =>
      concretizesB tc val (formationStore entry s act l.known.root) act l q &&
        (l.boundedAt tc val (formationStore entry s act l.known.root) act &&
          (true || l.stored tc val (formationStore entry s act l.known.root) act q))) = true :=
    List.any_eq_true.mpr ⟨l, inside, Bool.and_eq_true_iff.mpr ⟨reached, Bool.and_eq_true_iff.mpr ⟨bounded, rfl⟩⟩⟩
  unfold accessMatches
  simpa using some_

/-! ## The row's own walk over a run and a key -/

variable {ok : Store → Access → Option Held → SAccess Ty → Prop} {r : StrandReach} {K : Row Q → Store → Prop}

/-- The run of the storage at a place: the order of its endpoints is checked
first, and then the words its slots depend on are read [REF-4, WIN-1]. -/
theorem Follows.run {sub : Subscript} {keys : List Place} {lo hi : Int} {k : Held → Row Q} {hd cp : SAccess Ty}
    (words : sub.reads = true →
      ok s (readAt r (q.below [Layout.head])) none hd ∧ ok s (readAt r (q.below [Layout.cap])) none cp)
    (read : ∀ h c : Int, sub.reads = true → lo.toNat ≤ hi.toNat →
      s.get? (readAt r (q.below [Layout.head])).place = some (.owned (.int 64 false h)) →
      s.get? (readAt r (q.below [Layout.cap])).place = some (.owned (.int 64 false c)) →
      K (k (.range (q.run.advance lo.toNat) (slotPlaces sub q h.toNat c.toNat (offsets lo.toNat hi.toNat)) keys)) s)
    (fixed : sub.reads = false → lo.toNat ≤ hi.toNat →
      K (k (.range (q.run.advance lo.toNat) (slotPlaces sub q 0 0 (offsets lo.toNat hi.toNat)) keys)) s) :
    Follows ok r K (withRun (some sub) (.ref q keys) (.owned (.int 64 false lo)) (.owned (.int 64 false hi)) k) s
      (if sub.reads then [hd, cp] else []) := by
  by_cases order : hi.toNat < lo.toNat
  · simp only [withRun, ite_eq_left order]
    exact .stop
  · simp only [withRun, ite_eq_right order]
    have order := Nat.le_of_not_lt order
    cases reads : sub.reads with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .done (fixed reads order)
    | true =>
      simp only [↓reduceIte]
      refine .read (words reads).1 fun h gotHead => ?_
      split
      · refine .read (words reads).2 fun c gotCap => ?_
        split
        · exact .done (read _ _ reads order gotHead gotCap)
        · exact .stop
      · exact .stop

/-- A run taken of another run: no word is read, and the row stops where an
endpoint is past the elements [REF-4]. -/
theorem Follows.rerun {sub? : Option Subscript} {keys : List Place} {lo hi : Int} {k : Held → Row Q}
    (go : lo.toNat ≤ hi.toNat → hi.toNat ≤ es.length →
      K (k (.range (b.advance lo.toNat) ((es.drop lo.toNat).take (hi.toNat - lo.toNat)) keys)) s) :
    Follows ok r K (withRun sub? (.range b es keys) (.owned (.int 64 false lo)) (.owned (.int 64 false hi)) k) s
      ([] : List (SAccess Ty)) := by
  by_cases order : hi.toNat < lo.toNat
  · simp only [withRun, ite_eq_left order]
    exact .stop
  · by_cases bound : es.length < hi.toNat
    · simp only [withRun, ite_eq_right order, ite_eq_left bound]
      exact .stop
    · simp only [withRun, ite_eq_right order, ite_eq_right bound]
      exact .done (go (Nat.le_of_not_lt order) (Nat.le_of_not_lt bound))

/-- A range step over the storage at a place, after its endpoints: the row reads
the words its slots depend on, if any, as the node lists them, and both go on to
one run [REF-4]. -/
theorem Stands.sliced [DecidableEq Ty] (h : Stands c.tc val entry s act st p q) {k : Held → Row Q}
    {keys : List Place} {lo hi : Int} {n hd cp : Nat} (low : lo.toNat = val i) (high : hi.toNat = val j)
    (straight : r.redirect = []) (kept : ∀ root q, (formationStore entry s act root).get? q = s.get? q)
    (room : descriptor s q = some (n, hd, cp)) (bound : val j ≤ n) (fits : n ≤ cp)
    (whole : c.tc.segmented t = false)
    (flat : (c.tc.subscript t).reads = false → ∀ a b j, (c.tc.subscript t).slot a b j = (c.tc.subscript t).slot 0 0 j)
    (one : (resolve st p).any Loc.elems = false) :
    Follows (Matches c val entry act) r
      (fun row now => now = s ∧ ∃ b es, row = k (.range b es keys) ∧
        Along c.tc val entry s act st (p.extend [.range t i j]) (.elems b es))
      (withRun (some (c.tc.subscript t)) (.ref q keys) (.owned (.int 64 false lo)) (.owned (.int 64 false hi)) k) s
      (if !(resolve st p).any Loc.elems && (c.tc.subscript t).reads then
        [wordRead (resolve st p) p Layout.head, wordRead (resolve st p) p Layout.cap] else []) := by
  have same : ∀ p : Place, p.redirectBy r.redirect = p := fun p => by rw [straight]; rfl
  have words : wordAt s q Layout.len = some n ∧ wordAt s q Layout.head = some hd ∧ wordAt s q Layout.cap = some cp := by
    unfold descriptor at room
    split at room
    · next a b c => cases room; exact ⟨a, b, c⟩
    · cases room
  have list : (!(resolve st p).any Loc.elems && (c.tc.subscript t).reads) = (c.tc.subscript t).reads := by
    rw [one]; rfl
  rw [list]
  refine Follows.run (fun _ => ⟨?_, ?_⟩) (fun a b _ order gotHead gotCap => ?_) fun reads order => ?_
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
    rw [low, high] at order ⊢
    exact ⟨rfl, _, _, rfl, by rw [ha, hb]; exact h.range kept room order bound fits whole⟩
  · rw [low, high] at order ⊢
    have slots : slotPlaces (c.tc.subscript t) q 0 0 (offsets (val i) (val j)) =
        slotPlaces (c.tc.subscript t) q hd cp (offsets (val i) (val j)) := by
      unfold slotPlaces
      simp only [flat reads hd cp]
    exact ⟨rfl, _, _, rfl, by rw [slots]; exact h.range kept room order bound fits whole⟩

/-- The store holds the bytes of `key` at the places `ps`, in order. -/
def HoldsBytes (s : Store) : List Place → Prelude.MapKey → Prop
  | [], [] => True
  | p :: ps, b :: bs => (∃ v, s.get? p = some (.owned v) ∧ Prelude.KeySet.byte (some v) = some b) ∧ HoldsBytes s ps bs
  | _, _ => False

/-- The bytes of a key are read one by one, each listed where it is read
[OP-4]. -/
theorem Follows.bytes {ps : List Place} {sas : List (SAccess Ty)} {k : Prelude.MapKey → Row Q}
    (straight : r.redirect = []) (count : sas.length = ps.length)
    (each : ∀ (n : Nat) p sa, ps[n]? = some p → sas[n]? = some sa → ok s (readAt r p) none sa)
    (next : ∀ key, HoldsBytes s ps key → K (k key) s) : Follows ok r K (Row.readKeyBytes ps k) s sas := by
  induction ps generalizing sas k with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp count
    exact .done (next [] trivial)
  | cons p ps ih =>
    cases sas with
    | nil => cases count
    | cons sa sas =>
      rw [Row.readKeyBytes]
      refine .read (each 0 p sa rfl rfl) fun v got => ?_
      have at_ : s.get? p = some v := by
        rw [readAt, straight] at got
        exact got
      split
      · next w =>
        split
        · next b byte =>
          exact ih (Nat.succ.inj count) (fun n p' sa' hp hs => each (n + 1) p' sa' hp hs) fun key rest =>
            next (b :: key) ⟨⟨w, at_, byte⟩, rest⟩
        · exact .stop
      · exact .stop

#print axioms Along.step
#print axioms Along.element
#print axioms Along.slice
#print axioms Stands.range
#print axioms Along.reads
#print axioms Follows.run
#print axioms Follows.rerun
#print axioms Stands.sliced
#print axioms Follows.bytes

end Kernel.ReadBodies
