import Whitefoot.ConcurrencyLemmas
import Whitefoot.RaceByEvents

/-!
# The order of the atomic statements on one object (#1932)

An atomic statement on object `o` runs from its `atomicEffect o` to its
`atomicEnd o`. An event is in the statement (`InStatement`) where it lies
between the two and its strand is the one that holds `o`, or is below it with
no started context between. The definition reads the trace and the machine's
contexts only, so a use of any object can be in a statement on `o`.

From what a trace says of the statements on `o` (`History`) and the order of
strands (`StrandsOrdered`), of two uses the earlier happens before the later
where they are in two statements on `o` (`between`), and where they are in one,
unless they execute for two members of a site whose permission was taken
(`within`). The creation of `o` happens before each use in a statement on it
(`created`), and each such use before the end of the life of `o` (`ending`).
The `handleEnd o` that follows the `atomicEnd o` of a statement is in no
statement: nothing orders it with another strand's next statement.

`conflicts` concludes `ConflictsOrdered Root.ofState` where each access to a
state is the write of its creation, in a statement on the object, or part of
the cleanup after its life (`Classified`).
-/

namespace Kernel
namespace StateOrder

variable {P : Type} {m n : Machine P} {o : ObjId} {i j k t t' : Nat} {a b e e' : Event}

/-! ## Single orders -/

theorem before_trans {u : Array Event} (h : HappensBefore u i j) (g : HappensBefore u j k) :
    HappensBefore u i k := (happensBeforeStrict u i j k).2 h g

theorem before_direct {u : Array Event} (hi : u[i]? = some a) (hj : u[j]? = some b) (lt : i < j)
    (h : directE a b = true) : HappensBefore u i j :=
  (hb_iff_transGen u i j).mpr (.single ((direct_eq_directE hi hj lt).trans h))

theorem before_strand {u : Array Event} (hi : u[i]? = some a) (hj : u[j]? = some b) (lt : i < j)
    (same : a.strand = b.strand) : HappensBefore u i j :=
  before_direct hi hj lt (by simp [directE, same])

/-- What a creation comes directly before, a later event of its strand does
too: the creation has direct orders along its strand and to its strand's join
only. -/
theorem direct_from_creation (made : a.kind = .create o) (same : a.strand = e.strand)
    (h : directE a b = true) : directE e b = true := by
  rcases a with ⟨s, ak, ao, ah⟩
  rcases b with ⟨s', bk, bo, bh⟩
  simp only at made same
  subst made same
  cases bk <;> simp_all [directE, Event.shared]
  rcases h with h | h <;> simp [h]

/-- What the creation of an object happens before, the next event of the trace
is or happens before, where the creation's strand made it. -/
theorem before_from_creation {u : Array Event} (hi : u[i]? = some a) (made : a.kind = .create o)
    (hn : u[i + 1]? = some e) (same : a.strand = e.strand) (h : HappensBefore u i j) :
    j = i + 1 ∨ HappensBefore u (i + 1) j := by
  have key : ∀ {k}, Relation.TransGen (fun x y => direct u x y = true) i k →
      k = i + 1 ∨ Relation.TransGen (fun x y => direct u x y = true) (i + 1) k := by
    intro k chain
    induction chain with
    | @single b hd =>
      obtain ⟨lt, size⟩ := direct_lt hd
      obtain ⟨w, hw⟩ : ∃ w, u[b]? = some w := ⟨_, Array.getElem?_eq_getElem size⟩
      by_cases eq : b = i + 1
      · exact .inl eq
      · refine .inr (.single ?_)
        rw [direct_eq_directE hi hw lt] at hd
        rw [direct_eq_directE hn hw (by omega)]
        exact direct_from_creation made same hd
    | tail _ hd ih =>
      rcases ih with rfl | ih
      · exact .inr (.single hd)
      · exact .inr (.tail ih hd)
  exact (key ((hb_iff_transGen u i j).mp h)).imp id (hb_iff_transGen u _ _).mpr

/-! ## Statements in a trace -/

/-- Event `i` of the trace of `n` is in the atomic statement on `o` that takes
effect at event `t`. -/
structure InStatement (n : Machine P) (o : ObjId) (t i : Nat) (z e : Event) : Prop where
  effect : n.trace[t]? = some z
  takes : z.kind = .atomicEffect o
  after : t ≤ i
  here : n.trace[i]? = some e
  /-- The statement has not ended before `i`. -/
  running : ∀ (d : Nat) (x : Event), t ≤ d → d < i → n.trace[d]? = some x → x.kind ≠ .atomicEnd o
  below : z.strand <+: e.strand
  /-- No started context lies between the strand that holds `o` and the
  event's strand. -/
  inside : ∀ x, IsContext n x → x <+: e.strand → x <+: z.strand

/-- What the trace of `n`, which a step from `m` leaves, says of the
statements on `o` and of the life of `o`. -/
structure History (m n : Machine P) (o : ObjId) : Prop where
  /-- A statement began in an earlier step than it takes effect. -/
  begun : ∀ (t : Nat) (z : Event), n.trace[t]? = some z → z.kind = .atomicEffect o →
    ∃ (b : Nat) (y : Event), b < t ∧ b < m.trace.size ∧ n.trace[b]? = some y ∧
      y.kind = .atomicBegin o ∧ y.strand = z.strand
  /-- A statement ends before another takes effect, and before `o` ends. -/
  ended : ∀ (t j : Nat) (z w : Event), t < j → n.trace[t]? = some z → n.trace[j]? = some w →
    z.kind = .atomicEffect o → (w.kind = .atomicEffect o ∨ ∃ r, w.kind = .endOfLife o r) →
    ∃ (d : Nat) (y : Event), t < d ∧ d < j ∧ n.trace[d]? = some y ∧ y.kind = .atomicEnd o ∧
      y.strand = z.strand
  /-- The end of a statement ends the handle it counts as. -/
  closes : ∀ (d : Nat) (y : Event), n.trace[d]? = some y → y.kind = .atomicEnd o →
    ∃ w, n.trace[d + 1]? = some w ∧ w.kind = .handleEnd o ∧ w.strand = y.strand
  /-- The creation of `o` is the first event that names it. -/
  first : ∀ (c i : Nat) (x w : Event) (g : Bool), n.trace[c]? = some x → x.kind = .create o →
    n.trace[i]? = some w → w.kind.objectUse = some (o, g) → c ≤ i
  /-- The end of the life of `o` follows the end of a handle in an earlier
  step. -/
  last : ∀ (k : Nat) (x : Event) (r : Bool), n.trace[k]? = some x → x.kind = .endOfLife o r →
    ∃ (h : Nat) (y : Event), h < k ∧ h < m.trace.size ∧ n.trace[h]? = some y ∧ y.kind = .handleEnd o
  /-- The life of `o` ends once. -/
  once : ∀ (k l : Nat) (x y : Event) (r r' : Bool), n.trace[k]? = some x → n.trace[l]? = some y →
    x.kind = .endOfLife o r → y.kind = .endOfLife o r' → k = l
  /-- No statement on `o` takes effect after its life. -/
  dead : ∀ (t k : Nat) (z x : Event) (r : Bool), n.trace[t]? = some z → n.trace[k]? = some x →
    z.kind = .atomicEffect o → x.kind = .endOfLife o r → t < k
  /-- A statement takes effect and ends under no taken member. -/
  lone : ∀ (t : Nat) (z : Event), n.trace[t]? = some z →
    (z.kind = .atomicEffect o ∨ z.kind = .atomicEnd o) →
    ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ n.members → k.taken = true → ¬ y <+: z.origin

/-- The conclusion of `StrandsOrdered` at one machine. -/
def StrandsOrderedAt (n : Machine P) : Prop :=
  ∀ (i j : Nat) (e e' : Event), i < j → n.trace[i]? = some e → n.trace[j]? = some e' →
    e.kind.isUse = true → e'.kind.isUse = true →
    HappensBefore n.trace i j ∨
    (∃ x, x ≠ [] ∧ IsContext n x ∧ ¬ (x <+: e.strand ↔ x <+: e'.strand)) ∨
    Apart n e.origin e'.origin

variable {z z' : Event}

namespace InStatement

/-- The effect of a statement is in it. -/
theorem start (h : InStatement n o t i z e) : InStatement n o t t z z :=
  ⟨h.effect, h.takes, Nat.le_refl _, h.effect, fun d x le lt => by omega, List.prefix_refl _,
    fun _ _ p => p⟩

/-- An event of the holder's strand up to the statement's end is in it. -/
theorem holder (h : InStatement n o t i z e) {d : Nat} {y : Event} (le : t ≤ d)
    (hy : n.trace[d]? = some y) (same : y.strand = z.strand)
    (running : ∀ (d' : Nat) (x : Event), t ≤ d' → d' < d → n.trace[d']? = some x →
      x.kind ≠ .atomicEnd o) : InStatement n o t d z y :=
  ⟨h.effect, h.takes, le, hy, running, by rw [same]; exact List.prefix_refl _,
    fun _ _ p => by rw [← same]; exact p⟩

end InStatement

/-! ## Uses in statements -/

/-- Two uses in one statement are ordered, or execute for two members of a
site whose permission was taken. -/
theorem within (strands : StrandsOrderedAt n) (hi : InStatement n o t i z e)
    (hj : InStatement n o t j z' e') (lt : i < j) (ui : e.kind.isUse = true)
    (uj : e'.kind.isUse = true) :
    HappensBefore n.trace i j ∨ Apart n e.origin e'.origin := by
  have same : z' = z := Option.some.inj (hj.effect.symm.trans hi.effect)
  subst same
  rcases strands i j e e' lt hi.here hj.here ui uj with before | ⟨x, _, context, one⟩ | apart
  · exact .inl before
  · exact absurd ⟨fun p => (hi.inside x context p).trans hj.below,
      fun p => (hj.inside x context p).trans hi.below⟩ one
  · exact .inr apart

theorem not_apart_left {x : StrandId}
    (lone : ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ n.members → k.taken = true → ¬ y <+: x)
    {y : StrandId} : ¬ Apart n x y := by
  rintro ⟨k, _, ⟨w, pre, mem⟩, _, taken, _⟩
  exact lone w k mem taken pre

theorem not_apart_right {x : StrandId}
    (lone : ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ n.members → k.taken = true → ¬ y <+: x)
    {y : StrandId} : ¬ Apart n y x := by
  rintro ⟨_, k, _, ⟨w, pre, mem⟩, _, taken, _⟩
  exact lone w k mem taken pre

/-- A statement's effect is, or happens before, each use in it. -/
theorem from_effect (strands : StrandsOrderedAt n) (history : History m n o)
    (hi : InStatement n o t i z e) (ui : e.kind.isUse = true) :
    t = i ∨ HappensBefore n.trace t i := by
  rcases Nat.eq_or_lt_of_le hi.after with eq | lt
  · exact .inl eq
  · refine .inr ((within strands hi.start hi lt ?_ ui).resolve_right
      (not_apart_left (history.lone t z hi.effect (.inl hi.takes))))
    rw [hi.takes]
    rfl

/-- A use in a statement is, or happens before, each later end of a statement
on the object that the holder's strand made. -/
theorem to_end (strands : StrandsOrderedAt n) (history : History m n o)
    (hi : InStatement n o t i z e) (ui : e.kind.isUse = true) {d : Nat} {y : Event} (lt : t < d)
    (hy : n.trace[d]? = some y) (kind : y.kind = .atomicEnd o) (same : y.strand = z.strand) :
    i = d ∨ HappensBefore n.trace i d := by
  have le : i ≤ d := Nat.le_of_not_lt fun less => hi.running d y (Nat.le_of_lt lt) less hy kind
  rcases Nat.eq_or_lt_of_le le with eq | less
  · exact .inl eq
  · refine .inr ?_
    rcases strands i d e y less hi.here hy ui (by rw [kind]; rfl) with
      before | ⟨x, _, context, one⟩ | apart
    · exact before
    · refine absurd ⟨fun p => ?_, fun p => ?_⟩ one
      · rw [same]
        exact hi.inside x context p
      · rw [same] at p
        exact p.trans hi.below
    · exact absurd apart (not_apart_right (history.lone d y hy (.inr kind)))

/-- Of two uses in two statements on one object, the earlier happens before
the later. -/
theorem between (strands : StrandsOrderedAt n) (history : History m n o)
    (hi : InStatement n o t i z e) (hj : InStatement n o t' j z' e') (ne : t ≠ t') (lt : i < j)
    (ui : e.kind.isUse = true) (uj : e'.kind.isUse = true) : HappensBefore n.trace i j := by
  rcases Nat.lt_or_gt_of_ne ne with less | less
  · obtain ⟨d, y, ht, hd, hy, kind, same⟩ :=
      history.ended t t' z z' less hi.effect hj.effect hi.takes (.inl hj.takes)
    have next : HappensBefore n.trace d t' :=
      before_direct hy hj.effect hd (by simp [directE, kind, hj.takes])
    have toEffect : HappensBefore n.trace i t' := by
      rcases to_end strands history hi ui ht hy kind same with rfl | before
      · exact next
      · exact before_trans before next
    rcases from_effect strands history hj uj with rfl | before
    · exact toEffect
    · exact before_trans toEffect before
  · -- The later statement would have ended before the earlier one began.
    obtain ⟨d, y, ht, hd, hy, kind, _⟩ :=
      history.ended t' t z' z less hj.effect hi.effect hj.takes (.inl hi.takes)
    have := hi.after
    exact absurd kind (hj.running d y (Nat.le_of_lt ht) (by omega) hy)

/-- A use in a statement on an object happens before a later end of the
object's life. -/
theorem ending (strands : StrandsOrderedAt n) (history : History m n o)
    (hi : InStatement n o t i z e) (ui : e.kind.isUse = true) {x : Event} {r : Bool}
    (hk : n.trace[k]? = some x) (life : x.kind = .endOfLife o r) : HappensBefore n.trace i k := by
  have lt := history.dead t k z x r hi.effect hk hi.takes life
  obtain ⟨d, y, ht, hd, hy, kind, same⟩ :=
    history.ended t k z x lt hi.effect hk hi.takes (.inr ⟨r, life⟩)
  obtain ⟨w, hw, closes, strand⟩ := history.closes d y hy kind
  have later : d + 1 < k := by
    refine Nat.lt_of_le_of_ne hd fun eq => ?_
    subst eq
    cases Option.some.inj (hw.symm.trans hk)
    rw [closes] at life
    cases life
  have tail : HappensBefore n.trace d k :=
    before_trans (before_strand hy hw (Nat.lt_succ_self d) strand.symm)
      (before_direct hw hk later (by simp [directE, closes, life]))
  rcases to_end strands history hi ui ht hy kind same with rfl | before
  · exact tail
  · exact before_trans before tail

/-- The uses of an object recorded at `m` are in order in the longer trace of
`n`. -/
theorem creation_first (pre : m.trace.toList <+: n.trace.toList) (handles : HandlesInOrder m)
    (hi : n.trace[i]? = some a) (made : a.kind = .create o) (hj : n.trace[j]? = some b)
    (use : b.kind.usesObject o = true) (lt : i < j) (old : j < m.trace.size) :
    HappensBefore n.trace i j := by
  have w := (handles o i j a b lt ((getElem?_of_prefix pre (Nat.lt_trans lt old)).symm.trans hi)
    ((getElem?_of_prefix pre old).symm.trans hj)).1 made use
  exact (hb_iff_transGen _ i j).mpr (transGen_of_extension pre ((hb_iff_transGen _ i j).mp w))

/-- The creation of an object happens before each use in a statement on it. -/
theorem created (strands : StrandsOrderedAt n) (history : History m n o)
    (pre : m.trace.toList <+: n.trace.toList) (handles : HandlesInOrder m)
    (hi : n.trace[i]? = some a) (made : a.kind = .create o)
    (hj : InStatement n o t j z e) (uj : e.kind.isUse = true) : HappensBefore n.trace i j := by
  obtain ⟨b, y, lt, old, hy, kind, strand⟩ := history.begun t z hj.effect hj.takes
  have le := history.first i b a y true hi made hy (by rw [kind]; rfl)
  have ne : i ≠ b := by
    rintro rfl
    cases Option.some.inj (hi.symm.trans hy)
    rw [made] at kind
    cases kind
  have toEffect : HappensBefore n.trace i t :=
    before_trans (creation_first pre handles hi made hy
        (by rw [kind]; simp [EvKind.usesObject, EvKind.objectUse]) (by omega) old)
      (before_strand hy hj.effect lt strand)
  rcases from_effect strands history hj uj with rfl | before
  · exact toEffect
  · exact before_trans toEffect before

/-- The creation of an object happens before the end of its life. -/
theorem created_ending (history : History m n o) (pre : m.trace.toList <+: n.trace.toList)
    (handles : HandlesInOrder m) (hi : n.trace[i]? = some a) (made : a.kind = .create o)
    {x : Event} {r : Bool} (hk : n.trace[k]? = some x) (life : x.kind = .endOfLife o r) :
    HappensBefore n.trace i k := by
  obtain ⟨h, y, lt, old, hy, kind⟩ := history.last k x r hk life
  have le := history.first i h a y false hi made hy (by rw [kind]; rfl)
  have ne : i ≠ h := by
    rintro rfl
    cases Option.some.inj (hi.symm.trans hy)
    rw [made] at kind
    cases kind
  exact before_trans (creation_first pre handles hi made hy
      (by rw [kind]; simp [EvKind.usesObject, EvKind.objectUse]) (by omega) old)
    (before_direct hy hk lt (by simp [directE, kind, life]))

/-! ## The accesses to a state -/

/-- What an access to the state of `o` at event `i` is: the write of the
creation, an access in a statement on `o`, or part of the cleanup after the
life of `o`. -/
inductive Classified (n : Machine P) (o : ObjId) (i : Nat) (e : Event) : Prop
  | creation {c : Nat} {x : Event} : i = c + 1 → n.trace[c]? = some x → x.kind = .create o →
      x.strand = e.strand → Classified n o i e
  | statement {t : Nat} {z : Event} : InStatement n o t i z e → Classified n o i e
  | cleanup {k : Nat} {x : Event} {r : Bool} : k < i → n.trace[k]? = some x →
      x.kind = .endOfLife o r → x.strand = e.strand → Classified n o i e

/-- An access to the state of `o` in a statement on it is no release of an
object that ended: the life of `o` has not ended. -/
theorem InStatement.no_release (history : History m n o) (h : InStatement n o t i z e)
    {acc : Access} (access : e.kind = .access acc) (root : acc.place.root = .state o) :
    n.objectReleaseAt i = false := by
  cases release : n.objectReleaseAt i with
  | false => rfl
  | true =>
    exfalso
    unfold Machine.objectReleaseAt at release
    rw [h.here] at release
    split at release
    · rename_i s p origin eq
      cases Option.some.inj eq
      cases access
      cases clean : n.cleanupObject? p with
      | none =>
        rw [clean] at release
        cases release
      | some o' => ?_
      rw [clean] at release
      have last := eq_of_beq (show (_ == _) = true from release)
      have here : o' = o := by
        unfold Machine.cleanupObject? at clean
        simp only at root
        rw [root] at clean
        simp only at clean
        split at clean <;> cases clean
        rfl
      subst here
      have found := List.mem_of_find?_eq_some last
      rw [List.mem_reverse] at found
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp found
      rw [List.getElem?_take] at hk
      split at hk
      · rename_i lt
        rw [Array.getElem?_toList] at hk
        have after := history.dead t k _ _ false h.effect hk h.takes rfl
        obtain ⟨d, y, ht, hd, hy, kind, _⟩ :=
          history.ended t k _ _ after h.effect hk h.takes (.inr ⟨false, rfl⟩)
        exact h.running d y (Nat.le_of_lt ht) (by omega) hy kind
      · cases hk
    · cases release

/-- Of two conflicting accesses to the state of an object, the earlier happens
before the later, where members of one site make no conflict. -/
theorem conflicts (strands : StrandsOrderedAt n) (history : History m n o)
    (pre : m.trace.toList <+: n.trace.toList) (handles : HandlesInOrder m)
    (separate : ∀ (i j : Nat) (e e' : Event), n.trace[i]? = some e → n.trace[j]? = some e' →
      Apart n e.origin e'.origin → n.objectReleaseAt i = false → n.objectReleaseAt j = false →
      conflict n.trace i j = false)
    (hi : n.trace[i]? = some e) (hj : n.trace[j]? = some e') (lt : i < j) {acc acc' : Access}
    (access : e.kind = .access acc) (access' : e'.kind = .access acc')
    (root : acc.place.root = .state o) (root' : acc'.place.root = .state o)
    (first : Classified n o i e) (later : Classified n o j e')
    (hc : conflict n.trace i j = true) : HappensBefore n.trace i j := by
  have ui : e.kind.isUse = true := by rw [access]; rfl
  have uj : e'.kind.isUse = true := by rw [access']; rfl
  have other : e.strand ≠ e'.strand := by
    intro same
    rw [conflict_eq_conflictE hi hj] at hc
    simp [conflictE, access, access', same] at hc
  -- What the creation comes before, its write comes before.
  have write : ∀ {c : Nat} {x : Event}, i = c + 1 → n.trace[c]? = some x → x.kind = .create o →
      x.strand = e.strand → HappensBefore n.trace c j → HappensBefore n.trace i j := by
    intro c x eq hx made same before
    subst eq
    rcases before_from_creation hx made hi same before with eq | after
    · omega
    · exact after
  cases first with
  | creation eq hx made same =>
    cases later with
    | creation eq' hx' made' _ =>
      have one := history.first _ _ _ _ false hx made hx' (by rw [made']; rfl)
      have two := history.first _ _ _ _ false hx' made' hx (by rw [made]; rfl)
      omega
    | statement inside => exact write eq hx made same (created strands history pre handles hx made inside uj)
    | cleanup less hk life strand =>
      exact write eq hx made same (before_trans (created_ending history pre handles hx made hk life)
        (before_strand hk hj less strand))
  | @statement t₀ z₀ inside =>
    cases later with
    | @creation c x' eq' hx' made' _ =>
      have le := history.first _ _ _ _ false hx' made' inside.effect (by rw [inside.takes]; rfl)
      have after := inside.after
      -- The access is after the creation and before the event that follows it.
      have here : i = c := Nat.le_antisymm (by omega) (Nat.le_trans le after)
      rw [here] at hi
      cases Option.some.inj (hi.symm.trans hx')
      rw [access] at made'
      cases made'
    | @statement t' z' inside' =>
      by_cases one : t₀ = t'
      · subst one
        refine (within strands inside inside' lt ui uj).resolve_right fun apart => ?_
        rw [separate i j e e' hi hj apart (inside.no_release history access root)
          (inside'.no_release history access' root')] at hc
        cases hc
      · exact between strands history inside inside' one lt ui uj
    | cleanup less hk life strand =>
      exact before_trans (ending strands history inside ui hk life) (before_strand hk hj less strand)
  | cleanup less hk life strand =>
    exfalso
    cases later with
    | creation eq' hx' made' _ =>
      have le := history.first _ _ _ _ false hx' made' hk (by rw [life]; rfl)
      omega
    | statement inside =>
      have after := history.dead _ _ _ _ _ inside.effect hk inside.takes life
      obtain ⟨d, y, ht, hd, hy, kind, _⟩ :=
        history.ended _ _ _ _ after inside.effect hk inside.takes (.inr ⟨_, life⟩)
      exact inside.running d y (Nat.le_of_lt ht) (by omega) hy kind
    | cleanup _ hk' life' strand' =>
      cases history.once _ _ _ _ _ _ hk hk' life life'
      cases Option.some.inj (hk.symm.trans hk')
      exact other (strand.symm.trans strand')

end StateOrder
end Kernel
