module

public import Whitefoot.ComparedCalls
public import Whitefoot.StateRows
public import Whitefoot.OwnProofs.Overlap

/-!
# The places of a call's signature are apart

`comparedApart_of_apart`: where chapter 9's judgment of a call holds in the
store (`ArgumentsApart`) and each place the states compare is chosen by an
effect chapter 9 compares (`chosen`), the states' comparison accepts. The two
views select which pairs to compare by the declared paths, each on its own
form of them (`overlapEverywhere`, `overlapAtEveryPosition`); `written_agree`
shows that one never compares a pair the other leaves out. A word a lookup
reads takes no part in the comparison (`ComparedPart.compatible`).

`DescribeProof.EntryArguments.direct_apart` uses the same separation lemmas
with individual path witnesses derived from the declaration and operands.
`SuppliedComparison.transfer` also handles a wider formal effect, with
separate layout evidence for internal pairs the formal does not compare.
-/

@[expose] public section


namespace Kernel

namespace StateProof.ComparedCalls

/-! ## The declared paths of the two views -/

/-- Two steps chapter 9 fixes as overlapping, the states do too. -/
theorem fixedOverlap_declared {a b : RStep} {x y : DeclaredStep} (ha : declaredStep a = some x)
    (hb : declaredStep b = some y) (h : fixedOverlap a b = true) :
    (DeclaredStep.fixedOverlap x y || DeclaredStep.fixedOverlap y x) = true := by
  rcases a with f | ⟨v, f⟩ | n | (_ | _ | _ | _) | k | k | ⟨lo, hi⟩ | ⟨head, holder⟩ <;>
    rcases b with f' | ⟨v', f'⟩ | n' | (_ | _ | _ | _) | k' | k' | ⟨lo', hi'⟩ | ⟨head', holder'⟩ <;>
    first
      | (simp [declaredStep] at ha; done)
      | (simp [declaredStep] at hb; done)
      | (simp [fixedOverlap, RStep.isPosition] at h; done)
      | (simp only [declaredStep, Option.some.injEq] at ha hb
         subst ha
         subst hb
         first
           | rfl
           | exact Bool.or_eq_true_iff.mpr (.inl h))

/-- Two declared paths chapter 9 leaves to the callee's body, the states leave
too. -/
theorem overlap_declared : ∀ (p q : List RStep) (dp dq : List DeclaredStep), p.map declaredStep = dp.map some →
    q.map declaredStep = dq.map some → overlapEverywhere p q = true → overlapAtEveryPosition dp dq = true
  | [], _, dp, _, hp, _, _ => by
    cases dp with
    | nil => simp [overlapAtEveryPosition]
    | cons _ _ => simp at hp
  | _ :: _, [], dp, dq, _, hq, _ => by
    cases dq with
    | nil => cases dp <;> simp [overlapAtEveryPosition]
    | cons _ _ => simp at hq
  | a :: p, b :: q, dp, dq, hp, hq, h => by
    cases dp with
    | nil => simp at hp
    | cons x dp =>
      cases dq with
      | nil => simp at hq
      | cons y dq =>
        simp only [List.map_cons, List.cons.injEq] at hp hq
        obtain ⟨ha, hp⟩ := hp
        obtain ⟨hb, hq⟩ := hq
        by_cases e : a = b
        · subst e
          have same : x = y := Option.some.inj (ha.symm.trans hb)
          subst same
          have tail : overlapEverywhere p q = true := by
            simpa [overlapEverywhere, firstDiff, List.isPrefixOf] using h
          simpa [overlapAtEveryPosition] using overlap_declared p q dp dq hp hq tail
        · have ne : x ≠ y := fun same =>
            e (declaredStep_injective (by rw [ha]; rfl) (ha.trans ((congrArg some same).trans hb.symm)))
          have fixed : fixedOverlap a b = true := by
            have e' : ¬ b = a := fun h => e h.symm
            simpa [overlapEverywhere, firstDiff, List.isPrefixOf, e, e'] using h
          simpa [overlapAtEveryPosition, ne] using fixedOverlap_declared ha hb fixed

theorem overlapAtEveryPosition_symm : ∀ xs ys : List DeclaredStep,
    overlapAtEveryPosition xs ys = overlapAtEveryPosition ys xs
  | [], [] => rfl
  | [], _ :: _ => by simp [overlapAtEveryPosition]
  | _ :: _, [] => by simp [overlapAtEveryPosition]
  | x :: xs, y :: ys => by
    by_cases e : x = y
    · subst e
      simpa [overlapAtEveryPosition] using overlapAtEveryPosition_symm xs ys
    · have e' : ¬ y = x := fun h => e h.symm
      simp [overlapAtEveryPosition, e, e', Bool.or_comm]

/-- What the states compare of two entries of one parameter, chapter 9
compares. -/
theorem written_agree {d d' : RowRegion} {p q : List RStep} (hd : writtenAs d p = true) (hd' : writtenAs d' q = true)
    (h : overlapAtEveryPosition d.declared d'.declared = false) :
    overlapEverywhere p q = false ∧ overlapEverywhere q p = false := by
  have ep := of_decide_eq_true hd
  have eq := of_decide_eq_true hd'
  constructor
  · cases c : overlapEverywhere p q with
    | false => rfl
    | true => rw [overlap_declared p q _ _ ep eq c] at h; cases h
  · cases c : overlapEverywhere q p with
    | false => rfl
    | true => rw [overlapAtEveryPosition_symm, overlap_declared q p _ _ eq ep c] at h; cases h

/-! ## Which pairs are compared -/

theorem overlapEverywhere_self (p : List RStep) : overlapEverywhere p p = true := by
  have self : p.isPrefixOf p = true := List.isPrefixOf_iff_prefix.mpr (List.prefix_refl p)
  unfold overlapEverywhere
  rw [self]
  rfl

private theorem ordered_compared {es fs ks : List CallEffect} {a b : CallEffect} {i j : Nat}
    (hi : es[i]? = some a) (hj : es[j]? = some b) (lt : i < j)
    (h : a.arg ≠ b.arg ∨ ∃ p q, a.declared = some p ∧ b.declared = some q ∧ overlapEverywhere p q = false) :
    (a, b) ∈ comparedPairs es fs ks := by
  have li : i < es.length := (List.getElem?_eq_some_iff.mp hi).1
  have lj : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
  unfold comparedPairs
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr li, List.mem_filterMap.mpr ⟨j, List.mem_range.mpr lj, ?_⟩⟩
  by_cases same : a.arg = b.arg
  · rcases h with h | ⟨p, q, ha, hb, hpq⟩
    · exact absurd same h
    · simp [hi, hj, lt, same, ha, hb, hpq]
  · simp [hi, hj, lt, same]

/-- Two accesses of a call that different arguments supply, or one argument by
declared paths that do not overlap at every position, are compared. -/
theorem own_compared {es fs ks : List CallEffect} {a b : CallEffect} (ha : a ∈ es) (hb : b ∈ es)
    (h : a.arg ≠ b.arg ∨ ∃ p q, a.declared = some p ∧ b.declared = some q ∧
      overlapEverywhere p q = false ∧ overlapEverywhere q p = false) :
    (a, b) ∈ comparedPairs es fs ks ∨ (b, a) ∈ comparedPairs es fs ks := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  rcases Nat.lt_trichotomy i j with lt | e | lt
  · exact .inl (ordered_compared hi hj lt (h.imp id fun ⟨p, q, x, y, z, _⟩ => ⟨p, q, x, y, z⟩))
  · subst e
    rw [hi] at hj
    cases hj
    rcases h with h | ⟨p, q, hp, hq, hpq, _⟩
    · exact absurd rfl h
    · rw [hp] at hq
      cases hq
      rw [overlapEverywhere_self] at hpq
      cases hpq
  · exact .inr (ordered_compared hj hi lt
      (h.imp (fun h e => h e.symm) fun ⟨p, q, x, y, _, z⟩ => ⟨q, p, y, x, z⟩))

theorem feet_compared {es fs ks : List CallEffect} {f e : CallEffect} (hf : f ∈ fs) (he : e ∈ es)
    (h : e.arg ≠ f.arg) : (f, e) ∈ comparedPairs es fs ks := by
  unfold comparedPairs
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, ?_⟩))
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, bne_iff_ne.mpr h⟩, rfl⟩

variable {T K P : Type}

/-- A contract read writes nothing. -/
theorem footprint_reads [TypeSys T] [ContractReads K] {callee : Boundary T K} {args : List CallArg} {e : CallEffect}
    (h : e ∈ footprint callee args) : e.access.write = false := by
  unfold footprint footprintAt at h
  obtain ⟨rd, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · cases h
  · split at h
    · obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      rfl
    · cases h

/-! ## The comparison -/

section Compared

variable [DecidableEq T] [TypeSys T] [ContractReads K] [PointReading P] (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String)
  (i : Nat) (site : CallSite) (callee : Boundary T K)

/-- Whether effect `e` of the call chooses the place `x` the states compare: it
is of the same argument, a contract read or an entry of the row by the same
declared path, and a write where `x` is one; and its path stands and selects
`x`'s place or one around it, or it ends in a range past the length and selects
that among the elements it has below it (`Realization.belowAt`), or, for the value a lookup was made in, a part of
its path does and ends at that value: its one place, or the base of its
range. -/
def chosenBy (x : ComparedPart) (e : CallEffect) : Bool :=
  callee.params.findIdx? (·.name == x.argument) == some e.arg &&
  (!x.writes || (!x.support && e.access.write)) &&
  (if x.contractRead then decide (e ∈ footprint callee site.args)
    else decide (e ∈ callAccesses callee site.args) && x.declared.any fun d => e.declared.any fun p => writtenAs d p) &&
  (if x.support then (List.range (e.access.path.steps.length + 1)).any fun n =>
      r.standsAt m fr fn i (e.access.path.upTo n) &&
        (r.selectedAt m fr fn i (e.access.path.upTo n)).any fun z => decide (z.storage = x.place)
    else (r.standsAt m fr fn i e.access.path && (r.placesAt m fr fn i e.access.path).any (·.covers x.place)) ||
      (r.belowAt m fr fn i e.access.path).any fun z => z.places.any (·.covers x.place))

/-- Whether an effect of the call chooses each place the states compare, but
for the words a lookup reads. -/
def chosen (parts : List ComparedPart) : Bool :=
  parts.all fun x => x.descriptor ||
    (callAccesses callee site.args ++ footprint callee site.args).any (chosenBy r m fr fn i site callee x)

variable {r m fr fn i site callee}

/-- A place below a formal effect, including the in-bounds part
of a range whose full extent does not stand. -/
def UnderEffect (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String) (i : Nat)
    (e : CallEffect) (p : Place) : Prop :=
  ∃ z, ((r.standsAt m fr fn i e.access.path = true ∧
    r.selectedAt m fr fn i e.access.path = some z) ∨ r.belowAt m fr fn i e.access.path = some z) ∧
      ∃ q ∈ z.places, q.covers p = true

/-- How a single effect reaches an observation. The declaration and argument
name are checked separately, so the same proof works for a covering formal
effect with a different parameter name. -/
structure Selection (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String) (i : Nat)
    (x : ComparedPart) (e : CallEffect) : Prop where
  writes : x.writes = true → x.support = false ∧ e.access.write = true
  support : x.support = true →
    (∃ n z, r.standsAt m fr fn i (e.access.path.upTo n) = true ∧
      r.selectedAt m fr fn i (e.access.path.upTo n) = some z ∧ z.storage = x.place) ∨
    UnderEffect r m fr fn i e x.place
  place : x.support = false → UnderEffect r m fr fn i e x.place

structure Chosen (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String) (i : Nat)
    (site : CallSite) (callee : Boundary T K) (x : ComparedPart) (e : CallEffect) : Prop where
  argument : callee.params.findIdx? (·.name == x.argument) = some e.arg
  writes : x.writes = true → x.support = false ∧ e.access.write = true
  contract : x.contractRead = true → e ∈ footprint callee site.args
  row : x.contractRead = false → e ∈ callAccesses callee site.args ∧
    ∃ d p, x.declared = some d ∧ e.declared = some p ∧ writtenAs d p = true
  support : x.support = true → ∃ n z, r.standsAt m fr fn i (e.access.path.upTo n) = true ∧
    r.selectedAt m fr fn i (e.access.path.upTo n) = some z ∧ z.storage = x.place
  place : x.support = false → ∃ z, ((r.standsAt m fr fn i e.access.path = true ∧
    r.selectedAt m fr fn i e.access.path = some z) ∨ r.belowAt m fr fn i e.access.path = some z) ∧
      ∃ q ∈ z.places, q.covers x.place = true

theorem Chosen.selection {a : ComparedPart} {e : CallEffect}
    (h : Chosen r m fr fn i site callee a e) : Selection r m fr fn i a e :=
  ⟨h.writes, fun hs => .inl (h.support hs), h.place⟩

private theorem of_any {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) :
    ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

omit [TypeSys T] in
private theorem selected_of {a : CodePath} {q : Place} (h : q ∈ r.placesAt m fr fn i a) :
    ∃ z, r.selectedAt m fr fn i a = some z ∧ q ∈ z.places := by
  have h : q ∈ ((r.selectedAt m fr fn i a).map Sel.places).getD [] := h
  cases e : r.selectedAt m fr fn i a with
  | none => rw [e] at h; cases h
  | some z => rw [e] at h; exact ⟨z, rfl, h⟩

private theorem chosen_of {x : ComparedPart} {e : CallEffect} (h : chosenBy r m fr fn i site callee x e = true) :
    Chosen r m fr fn i site callee x e := by
  unfold chosenBy at h
  obtain ⟨h, placed⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, kind⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨argument, writes⟩ := Bool.and_eq_true_iff.mp h
  refine
    { argument := eq_of_beq argument, writes := fun w => ?_, contract := fun c => ?_, row := fun c => ?_,
      support := fun s => ?_, place := fun s => ?_ }
  · rw [w] at writes
    simpa using writes
  · rw [c] at kind
    simpa using kind
  · rw [c] at kind
    simp only [Bool.false_eq_true, ↓reduceIte] at kind
    obtain ⟨inRow, declared⟩ := Bool.and_eq_true_iff.mp kind
    obtain ⟨d, hd, declared⟩ := of_any declared
    obtain ⟨p, hp, w⟩ := of_any declared
    exact ⟨of_decide_eq_true inRow, d, p, hd, hp, w⟩
  · rw [s] at placed
    simp only [↓reduceIte] at placed
    obtain ⟨n, _, at_⟩ := List.any_eq_true.mp placed
    obtain ⟨stands, ends⟩ := Bool.and_eq_true_iff.mp at_
    obtain ⟨z, hz, ends⟩ := of_any ends
    exact ⟨n, z, stands, hz, of_decide_eq_true ends⟩
  · rw [s] at placed
    simp only [Bool.false_eq_true, ↓reduceIte] at placed
    rcases Bool.or_eq_true_iff.mp placed with placed | placed
    · obtain ⟨stands, some_⟩ := Bool.and_eq_true_iff.mp placed
      obtain ⟨q, hq, cov⟩ := List.any_eq_true.mp some_
      obtain ⟨z, hz, hq⟩ := selected_of hq
      exact ⟨z, .inl ⟨stands, hz⟩, q, hq, cov⟩
    · obtain ⟨z, hz, some_⟩ := of_any placed
      exact ⟨z, .inr hz, List.any_eq_true.mp some_⟩

variable {args : List (String × Held)}

private theorem overlap_up {p q a b : Place} (hp : p.covers a = true) (hq : q.covers b = true)
    (h : p.overlaps q = false) : a.overlaps b = false := by
  have up : ∀ {c : Place}, p.covers c = true → q.covers c = true → False := fun {c} pc qc => by
    obtain ⟨ep, pp⟩ := ov_covers_iff.mp pc
    obtain ⟨eq, pq⟩ := ov_covers_iff.mp qc
    have : p.overlaps q = true := by
      rcases Nat.le_total p.path.length q.path.length with le | le
      · exact Bool.or_eq_true_iff.mpr
          (.inl (ov_covers_iff.mpr ⟨eq.symm.trans ep, List.prefix_of_prefix_length_le pp pq le⟩))
      · exact Bool.or_eq_true_iff.mpr
          (.inr (ov_covers_iff.mpr ⟨ep.symm.trans eq, List.prefix_of_prefix_length_le pq pp le⟩))
    rw [h] at this
    cases this
  cases c : a.overlaps b with
  | false => rfl
  | true =>
    rcases Bool.or_eq_true_iff.mp c with c | c
    · exact (up (ov_covers_trans hp c) hq).elim
    · exact (up hp (ov_covers_trans hq c)).elim

/-- A traversal reads the window root as support. A terminal observation
lies below the indicated branch, possibly below a slot in it. -/
def Branch (p : Place) (pre : Path) (u : Nat) (xs : Path) (a : ComparedPart) : Prop :=
  if a.support then a.place = p ∧ a.writes = false
  else (p.below (pre ++ u :: xs)).covers a.place = true

private theorem misses_root {p q : Place} {pre xs : Path} {u : Nat}
    (h : (p.below (pre ++ u :: xs)).covers q = true) : q.covers p = false := by
  cases e : q.covers p with
  | false => rfl
  | true =>
    have le := (ov_covers_iff.mp (ov_covers_trans h e)).2.length_le
    simp only [Place.below, List.length_append, List.length_cons] at le
    omega

/-- A single formal write of a window supplies no comparison of its own
slots with its length. Distinct branches of the storage do. For two
slots this requires distinct physical indices even if the row names
different logical positions. -/
theorem window_compatible {p : Place} {pre xs ys : Path} {u v : Nat} {a b : ComparedPart}
    (ha : Branch p pre u xs a) (hb : Branch p pre v ys b) (ne : u ≠ v) :
    a.compatible b = true := by
  unfold Branch at ha hb
  unfold ComparedPart.compatible
  split
  · rfl
  rename_i writes
  split
  · rfl
  split
  · rfl
  split at ha <;> split at hb
  · simp [ha.2, hb.2] at writes
  · rename_i sa sb
    simp [sa, ha.1, misses_root hb]
  · rename_i sa sb
    simp [sa, sb, hb.1, misses_root ha]
  · rename_i sa sb
    simp [sa, sb, overlap_up ha hb (ov_below_apart p pre xs ys ne)]

/-- What two effects of a compared pair select is apart, of a range past the
length what it has below. -/
private theorem chosen_apart (h : ComparedPathsApart r m fr fn i site callee) {ea eb : CallEffect}
    (pair : (ea, eb) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (eb, ea) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site))
    (write : (ea.access.write || eb.access.write) = true) {x y : Sel} {p q : Place}
    (hx : (r.standsAt m fr fn i ea.access.path = true ∧ r.selectedAt m fr fn i ea.access.path = some x) ∨
      r.belowAt m fr fn i ea.access.path = some x)
    (hy : (r.standsAt m fr fn i eb.access.path = true ∧ r.selectedAt m fr fn i eb.access.path = some y) ∨
      r.belowAt m fr fn i eb.access.path = some y) (hp : p ∈ x.places) (hq : q ∈ y.places) : p.overlaps q = false := by
  have turned : q.overlaps p = false → p.overlaps q = false := fun no => by
    rw [Place.overlaps, Bool.or_comm]
    exact no
  have write' : (eb.access.write || ea.access.write) = true := by rw [Bool.or_comm]; exact write
  have placed : ∀ {a : CodePath} {z : Sel} {o : Place}, r.selectedAt m fr fn i a = some z → o ∈ z.places →
      o ∈ r.placesAt m fr fn i a := fun {a z o} hz mem => by
    show o ∈ ((r.selectedAt m fr fn i a).map Sel.places).getD []
    rw [hz]
    exact mem
  rcases hx with ⟨sx, hx⟩ | hx
  · rcases hy with ⟨sy, hy⟩ | hy
    · rcases pair with pr | pr
      · exact h.apart ea eb pr write sx sy p (placed hx hp) q (placed hy hq)
      · exact turned (h.apart eb ea pr write' sy sx q (placed hy hq) p (placed hx hp))
    · exact turned ((h.below eb ea pair.symm write' y hy q hq).1 x (.inl ⟨sx, hx⟩) p hp)
  · exact (h.below ea eb pair write x hx p hp).1 y hy q hq

/-- What a writing effect selects covers no storage a part of the other's path
ends at. -/
private theorem chosen_around (h : ComparedPathsApart r m fr fn i site callee) {ea eb : CallEffect}
    (pair : (ea, eb) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (eb, ea) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site))
    (write : eb.access.write = true) {y z : Sel} {q : Place} {n : Nat}
    (hy : (r.standsAt m fr fn i eb.access.path = true ∧ r.selectedAt m fr fn i eb.access.path = some y) ∨
      r.belowAt m fr fn i eb.access.path = some y) (hq : q ∈ y.places)
    (stands : r.standsAt m fr fn i (ea.access.path.upTo n) = true)
    (hz : r.selectedAt m fr fn i (ea.access.path.upTo n) = some z) : q.covers z.storage = false := by
  rcases hy with ⟨sy, hy⟩ | hy
  · refine h.around ea eb pair write sy n z stands hz q ?_
    show q ∈ ((r.selectedAt m fr fn i eb.access.path).map Sel.places).getD []
    rw [hy]
    exact hq
  · exact (h.below eb ea pair.symm (by rw [write, Bool.true_or]) y hy q hq).2 n z stands hz

/-- The formal can stop before a traversal in the actual. In that
case the whole selected place protects the traversal too. -/
private theorem support_away (h : ComparedPathsApart r m fr fn i site callee) {a b : ComparedPart}
    {ea eb : CallEffect} (ha : Selection r m fr fn i a ea) (hb : Selection r m fr fn i b eb)
    (pair : (ea, eb) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (eb, ea) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site))
    (sa : a.support = true) (wb : b.writes = true) : b.place.covers a.place = false := by
  obtain ⟨sb, web⟩ := hb.writes wb
  obtain ⟨y, hy, q, hq, cov⟩ := hb.place sb
  rcases ha.support sa with ⟨n, z, stands, hz, ends⟩ | ⟨x, hx, p, hp, cover⟩
  · have no := chosen_around h pair web hy hq stands hz
    rw [ends] at no
    cases c : b.place.covers a.place with
    | false => rfl
    | true => rw [ov_covers_trans cov c] at no; cases no
  · have no := overlap_up cov cover (chosen_apart h pair.symm (by rw [web, Bool.true_or]) hy hx hq hp)
    exact (Bool.or_eq_false_iff.mp no).1

/-- Use the caller's pair only after establishing that it was compared.
Selection may be by a wider path than the actual declaration names. -/
theorem selected_apart (h : ComparedPathsApart r m fr fn i site callee) {a b : ComparedPart}
    {ea eb : CallEffect} (ha : Selection r m fr fn i a ea) (hb : Selection r m fr fn i b eb)
    (pair : (ea, eb) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (eb, ea) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site))
    (oneWrites : a.writes = true ∨ b.writes = true) :
    (if a.support then !b.place.covers a.place else if b.support then !a.place.covers b.place
      else !a.place.overlaps b.place) = true := by
  have write : (ea.access.write || eb.access.write) = true := by
    rcases oneWrites with w | w
    · rw [(ha.writes w).2, Bool.true_or]
    · rw [(hb.writes w).2, Bool.or_true]
  cases sa : a.support with
  | true =>
    have wa : a.writes = false := by
      cases w : a.writes with
      | false => rfl
      | true => rw [(ha.writes w).1] at sa; cases sa
    have wb : b.writes = true := oneWrites.resolve_left (by simp [wa])
    rw [support_away h ha hb pair sa wb]
    rfl
  | false =>
    cases sb : b.support with
    | true =>
      have wb : b.writes = false := by
        cases w : b.writes with
        | false => rfl
        | true => rw [(hb.writes w).1] at sb; cases sb
      have wa : a.writes = true := oneWrites.resolve_right (by simp [wb])
      rw [support_away h hb ha pair.symm sb wa]
      rfl
    | false =>
      obtain ⟨x, hx, p, hp, covA⟩ := ha.place sa
      obtain ⟨y, hy, q, hq, covB⟩ := hb.place sb
      have no := overlap_up covA covB (chosen_apart h pair write hx hy hp hq)
      show (!a.place.overlaps b.place) = true
      rw [no]
      rfl

private theorem compatible_of (h : ComparedPathsApart r m fr fn i site callee) {a b : ComparedPart}
    {ea eb : CallEffect} (ha : Chosen r m fr fn i site callee a ea) (hb : Chosen r m fr fn i site callee b eb) :
    a.compatible b = true := by
  unfold ComparedPart.compatible
  split
  · rfl
  rename_i writes
  split
  · rfl
  split
  · rfl
  rename_i same
  have oneWrites : a.writes = true ∨ b.writes = true := by
    cases wa : a.writes
    · cases wb : b.writes
      · rw [wa, wb] at writes
        exact absurd rfl writes
      · exact .inr rfl
    · exact .inl rfl
  -- The effects of the two parts are a compared pair.
  have pair : (ea, eb) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (eb, ea) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) := by
    by_cases arg : a.argument = b.argument
    · rw [arg, beq_self_eq_true, Bool.true_and] at same
      cases ca : a.contractRead with
      | true => rw [ca] at same; exact absurd rfl same
      | false =>
        cases cb : b.contractRead with
        | true => rw [ca, cb] at same; exact absurd rfl same
        | false =>
          obtain ⟨ia, d, p, hd, hp, wp⟩ := ha.row ca
          obtain ⟨ib, d', q, hd', hq, wq⟩ := hb.row cb
          have no : overlapAtEveryPosition d.declared d'.declared = false := by
            rw [ca, cb, hd, hd'] at same
            simpa using same
          obtain ⟨one, two⟩ := written_agree wp wq no
          exact own_compared ia ib (.inr ⟨p, q, hp, hq, one, two⟩)
    · have args_ : ea.arg ≠ eb.arg := by
        intro e
        obtain ⟨la, na, _⟩ := List.findIdx?_eq_some_iff_getElem.mp ha.argument
        obtain ⟨lb, nb, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hb.argument
        have na := eq_of_beq na
        have nb := eq_of_beq nb
        simp only [e] at na
        exact arg (na.symm.trans nb)
      cases ca : a.contractRead with
      | false =>
        cases cb : b.contractRead with
        | false => exact own_compared (ha.row ca).1 (hb.row cb).1 (.inl args_)
        | true => exact .inr (feet_compared (hb.contract cb) (ha.row ca).1 args_)
      | true =>
        cases cb : b.contractRead with
        | false => exact .inl (feet_compared (ha.contract ca) (hb.row cb).1 args_.symm)
        | true =>
          rcases oneWrites with w | w
          · exact absurd ((ha.writes w).2) (by rw [footprint_reads (ha.contract ca)]; simp)
          · exact absurd ((hb.writes w).2) (by rw [footprint_reads (hb.contract cb)]; simp)
  exact selected_apart h ha.selection hb.selection pair oneWrites

/-- Parts any two of which are compatible are separated. -/
theorem separated_of : ∀ {parts : List ComparedPart},
    (∀ a ∈ parts, ∀ b ∈ parts, a.compatible b = true) → ComparedPart.separated parts = true
  | [], _ => rfl
  | a :: rest, h => by
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun b hb => h a List.mem_cons_self b
      (List.mem_cons_of_mem _ hb), separated_of fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)⟩

/-- EFF-5's judgment of a call gives the states' comparison at the callee's
entry, where each place the states compare is chosen by an effect chapter 9
compares. `chosen` is of the step and not of the program alone: the states
take a place from the reference the step passed, and `chosen` asks that the
path the call's node names selects that place in this store, where it stands,
or has it among the elements below the length, where it ends in a range past
that (`Realization.belowAt`).

The proof of an activation's entry does not use this theorem:
`entryArgumentsApart` (`DescribeProof/EntryArguments.lean`) compares the places
at the function's own first point. The fixtures use it to go from the judgment
of one call to the states' comparison (`Fixtures/ComparedCalls.lean`,
`Fixtures/EntryRanges.lean`). -/
theorem comparedApart_of_paths {σ : StateSetting} {sig : EntrySig σ} {store : Store}
    {params : List (RootEntry σ.toRelSetting)} (h : ComparedPathsApart r m fr fn i site callee)
    (all : (comparisonParts σ sig store params).any (chosen r m fr fn i site callee) = true) :
    comparedApart σ sig store params = true := by
  unfold comparedApart
  cases e : comparisonParts σ sig store params with
  | none => rw [e] at all; cases all
  | some parts =>
    rw [e] at all
    show ComparedPart.separated (parts ++ []) = true
    rw [List.append_nil]
    have each : chosen r m fr fn i site callee parts = true := all
    unfold chosen at each
    have each := List.all_eq_true.mp each
    refine separated_of fun a ha b hb => ?_
    rcases Bool.or_eq_true_iff.mp (each a ha) with word | ha'
    · unfold ComparedPart.compatible
      rw [word]
      simp
    · rcases Bool.or_eq_true_iff.mp (each b hb) with word | hb'
      · unfold ComparedPart.compatible
        rw [word]
        simp
      · obtain ⟨ea, _, ha'⟩ := List.any_eq_true.mp ha'
        obtain ⟨eb, _, hb'⟩ := List.any_eq_true.mp hb'
        exact compatible_of h (chosen_of ha') (chosen_of hb')

theorem comparedApart_of_apart {σ : StateSetting} {sig : EntrySig σ} {store : Store}
    {params : List (RootEntry σ.toRelSetting)} (h : ArgumentsApart r m fr fn i site callee args)
    (all : (comparisonParts σ sig store params).any (chosen r m fr fn i site callee) = true) :
    comparedApart σ sig store params = true :=
  comparedApart_of_paths h.toComparedPathsApart all

end Compared

end StateProof.ComparedCalls

end Kernel
