module

public import Whitefoot.ConcurrencyProof.HandlePlaces

/-!
# The order of the atomic statements on one object (#1932)

An atomic statement on object `o` runs from the event of its effect on `o` (`atomicEffect`)
to its `atomicEnd o`. An event is in the statement (`InStatement`) where it lies
between the two and its strand is the one that holds `o`, or is below it with
no started context between. The definition reads the trace and the machine's
contexts only, so a use of any object can be in a statement on `o`.

From what a trace says of the statements on `o` (`History`) and the order of
strands (`StrandsAt`), of two uses the earlier happens before the later
where they are in two statements on `o` (`between`), and where they are in one,
unless they execute for two members of a site whose permission was taken
(`within`). The creation of `o` happens before each use in a statement on it
(`created`), and each such use before the end of the life of `o` (`ending`).
The `handleEnd o` that follows the `atomicEnd o` of a statement is in no
statement: nothing orders it with another strand's next statement.

Each access to a state is the write of its creation, in a statement on the
object, or part of the cleanup after its life (`Classified`). An access that
comes later than a creation or than a use in a statement is ordered after it
(`creation_then`, `statement_then`), and none on another strand comes after a
cleanup (`cleanup_last`). `StateAccesses.lean` proves the history and the
classification of every execution, and the two statements from them.
-/

@[expose] public section


namespace Kernel
namespace StateOrder

open HandlePlaces (before_from_creation)
open StrandOrder (hb_trans same_hb)

variable {P : Type} {m n : Machine P} {o : ObjId} {i j k t t' : Nat} {a b e e' : Event}

/-! ## Single orders -/

theorem before_direct {u : Array Event} (hi : u[i]? = some a) (hj : u[j]? = some b) (lt : i < j)
    (h : directE a b = true) : HappensBefore u i j :=
  (hb_iff_transGen u i j).mpr (.single ((direct_eq_directE hi hj lt).trans h))

/-! ## Statements in a trace -/

/-- Event `i` of the trace of `n` is in the atomic statement on `o` that takes
effect at event `t`. -/
structure InStatement (n : Machine P) (o : ObjId) (t i : Nat) (z e : Event) : Prop where
  effect : n.trace[t]? = some z
  takes : ∃ point, z.kind = .atomicEffect o point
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
  begun : ∀ (t : Nat) (z : Event), n.trace[t]? = some z → (∃ point, z.kind = .atomicEffect o point) →
    ∃ (b : Nat) (y : Event), b < t ∧ b < m.trace.size ∧ n.trace[b]? = some y ∧
      y.kind = .atomicBegin o ∧ y.strand = z.strand
  /-- A statement ends before another takes effect, and before `o` ends. -/
  ended : ∀ (t j : Nat) (z w : Event), t < j → n.trace[t]? = some z → n.trace[j]? = some w →
    (∃ point, z.kind = .atomicEffect o point) → ((∃ point, w.kind = .atomicEffect o point) ∨ ∃ r, w.kind = .endOfLife o r) →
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
    (∃ point, z.kind = .atomicEffect o point) → x.kind = .endOfLife o r → t < k

/-- The order of the uses of strands at `n`, as `StrandsOrdered` gives it, and
that of two strands one of which is under the other no two uses execute for
two members of a site whose permission was taken. -/
structure StrandsAt (n : Machine P) : Prop where
  ordered : ∀ (i j : Nat) (e e' : Event), i < j → n.trace[i]? = some e → n.trace[j]? = some e' →
    e.kind.isUse = true → e'.kind.isUse = true →
    HappensBefore n.trace i j ∨
    (∃ x, x ≠ [] ∧ IsContext n x ∧ ¬ (x <+: e.strand ↔ x <+: e'.strand)) ∨
    Apart n e.origin e'.origin
  nested : ∀ (i j : Nat) (e e' : Event), n.trace[i]? = some e → n.trace[j]? = some e' →
    e.kind.isUse = true → e'.kind.isUse = true → e.strand <+: e'.strand →
    ¬ Apart n e.origin e'.origin ∧ ¬ Apart n e'.origin e.origin

theorem apart_symm {x y : StrandId} (h : Apart n x y) : Apart n y x := by
  obtain ⟨k, k', mem, mem', taken, taken', origin, site, index⟩ := h
  exact ⟨k', k, mem', mem, taken', taken, origin.symm, site.symm, index.symm⟩

theorem strandsAt {C : Type} [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) n) :
    StrandsAt n := by
  have log := StrandTrace.logged reach
  have nested : ∀ (i j : Nat) (e e' : Event), n.trace[i]? = some e → n.trace[j]? = some e' →
      e.kind.isUse = true → e'.kind.isUse = true → e.strand <+: e'.strand → ¬ Apart n e.origin e'.origin := by
    rintro i j e e' hi hj ui uj under ⟨k, k', ⟨v, above, mem⟩, ⟨w, above', mem'⟩, taken, taken', origin, site, ne⟩
    obtain ⟨y, hy, _⟩ := HandleOrder.taken_member reach v k mem taken
    have first : v <+: e.strand := (log.homes i e hi (StrandOrder.live_of ui)).longest v ⟨y, hy⟩ above
    have both : v <+: e'.origin :=
      (first.trans under).trans (log.homes j e' hj (StrandOrder.live_of uj)).under
    obtain ⟨_, a, b, rfl, rfl, diff⟩ := StrandOrder.taken_edges reach mem mem' taken taken' origin site ne
    exact diff (StrandOrder.one_edge both above')
  exact ⟨strandsOrdered C P c env n reach, fun i j e e' hi hj ui uj under =>
    ⟨nested i j e e' hi hj ui uj under, fun h => nested i j e e' hi hj ui uj under (apart_symm h)⟩⟩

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
theorem within (strands : StrandsAt n) (hi : InStatement n o t i z e)
    (hj : InStatement n o t j z' e') (lt : i < j) (ui : e.kind.isUse = true)
    (uj : e'.kind.isUse = true) :
    HappensBefore n.trace i j ∨ Apart n e.origin e'.origin := by
  have same : z' = z := Option.some.inj (hj.effect.symm.trans hi.effect)
  subst same
  rcases strands.ordered i j e e' lt hi.here hj.here ui uj with before | ⟨x, _, context, one⟩ | apart
  · exact .inl before
  · exact absurd ⟨fun p => (hi.inside x context p).trans hj.below,
      fun p => (hj.inside x context p).trans hi.below⟩ one
  · exact .inr apart

/-- A statement's effect is, or happens before, each use in it. -/
theorem from_effect (strands : StrandsAt n)
    (hi : InStatement n o t i z e) (ui : e.kind.isUse = true) :
    t = i ∨ HappensBefore n.trace t i := by
  rcases Nat.eq_or_lt_of_le hi.after with eq | lt
  · exact .inl eq
  · have use : z.kind.isUse = true := by obtain ⟨_, taken⟩ := hi.takes; rw [taken]; rfl
    exact .inr ((within strands hi.start hi lt use ui).resolve_right
      (strands.nested t i z e hi.effect hi.here use ui hi.below).1)

/-- A use in a statement is, or happens before, each later end of a statement
on the object that the holder's strand made. -/
theorem to_end (strands : StrandsAt n)
    (hi : InStatement n o t i z e) (ui : e.kind.isUse = true) {d : Nat} {y : Event} (lt : t < d)
    (hy : n.trace[d]? = some y) (kind : y.kind = .atomicEnd o) (same : y.strand = z.strand) :
    i = d ∨ HappensBefore n.trace i d := by
  have le : i ≤ d := Nat.le_of_not_lt fun less => hi.running d y (Nat.le_of_lt lt) less hy kind
  rcases Nat.eq_or_lt_of_le le with eq | less
  · exact .inl eq
  · refine .inr ?_
    have use : y.kind.isUse = true := by rw [kind]; rfl
    rcases strands.ordered i d e y less hi.here hy ui use with
      before | ⟨x, _, context, one⟩ | apart
    · exact before
    · refine absurd ⟨fun p => ?_, fun p => ?_⟩ one
      · rw [same]
        exact hi.inside x context p
      · rw [same] at p
        exact p.trans hi.below
    · exact absurd apart (strands.nested d i y e hy hi.here use ui (same ▸ hi.below)).2

/-- Of two uses in two statements on one object, the earlier happens before
the later. -/
theorem between (strands : StrandsAt n) (history : History m n o)
    (hi : InStatement n o t i z e) (hj : InStatement n o t' j z' e') (ne : t ≠ t') (lt : i < j)
    (ui : e.kind.isUse = true) (uj : e'.kind.isUse = true) : HappensBefore n.trace i j := by
  rcases Nat.lt_or_gt_of_ne ne with less | less
  · obtain ⟨d, y, ht, hd, hy, kind, same⟩ :=
      history.ended t t' z z' less hi.effect hj.effect hi.takes (.inl hj.takes)
    have next : HappensBefore n.trace d t' := by
      obtain ⟨_, taken⟩ := hj.takes
      exact before_direct hy hj.effect hd (by simp [directE, kind, taken])
    have toEffect : HappensBefore n.trace i t' := by
      rcases to_end strands hi ui ht hy kind same with rfl | before
      · exact next
      · exact hb_trans before next
    rcases from_effect strands hj uj with rfl | before
    · exact toEffect
    · exact hb_trans toEffect before
  · -- The later statement would have ended before the earlier one began.
    obtain ⟨d, y, ht, hd, hy, kind, _⟩ :=
      history.ended t' t z' z less hj.effect hi.effect hj.takes (.inl hi.takes)
    have := hi.after
    exact absurd kind (hj.running d y (Nat.le_of_lt ht) (by omega) hy)

/-- A use in a statement on an object happens before a later end of the
object's life. -/
theorem ending (strands : StrandsAt n) (history : History m n o)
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
    hb_trans (same_hb (Nat.lt_succ_self d) hy hw strand.symm)
      (before_direct hw hk later (by simp [directE, closes, life]))
  rcases to_end strands hi ui ht hy kind same with rfl | before
  · exact tail
  · exact hb_trans before tail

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
theorem created (strands : StrandsAt n) (history : History m n o)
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
    hb_trans (creation_first pre handles hi made hy
        (by rw [kind]; simp [EvKind.usesObject, EvKind.objectUse]) (by omega) old)
      (same_hb lt hy hj.effect strand)
  rcases from_effect strands hj uj with rfl | before
  · exact toEffect
  · exact hb_trans toEffect before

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
  exact hb_trans (creation_first pre handles hi made hy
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

/-- The creation of an object happens before each later access to its state but
its own write. -/
theorem creation_then (strands : StrandsAt n) (history : History m n o)
    (pre : m.trace.toList <+: n.trace.toList) (handles : HandlesInOrder m)
    (hi : n.trace[i]? = some a) (made : a.kind = .create o) (hj : n.trace[j]? = some e') (lt : i + 1 < j)
    (uj : e'.kind.isUse = true) (later : Classified n o j e') : HappensBefore n.trace i j := by
  cases later with
  | creation eq hx made' _ =>
    have := history.first _ _ _ _ false hx made' hi (by rw [made]; rfl)
    omega
  | statement inside => exact created strands history pre handles hi made inside uj
  | cleanup less hk life strand =>
    exact hb_trans (created_ending history pre handles hi made hk life) (same_hb less hk hj strand)

/-- A use in a statement on an object happens before each later access to the
object's state that does not execute beside it for a member of one site. -/
theorem statement_then (strands : StrandsAt n) (history : History m n o)
    (hi : InStatement n o t i z e) (ui : e.kind.isUse = true) (hj : n.trace[j]? = some e') (lt : i < j)
    (uj : e'.kind.isUse = true) (later : Classified n o j e')
    (separate : ∀ t z, InStatement n o t j z e' → ¬ Apart n e.origin e'.origin) :
    HappensBefore n.trace i j := by
  cases later with
  | @creation c x eq hx made _ =>
    have le := history.first _ _ _ _ false hx made hi.effect (by obtain ⟨_, taken⟩ := hi.takes; rw [taken]; rfl)
    have after := hi.after
    obtain rfl : t = c := by omega
    cases Option.some.inj (hi.effect.symm.trans hx)
    obtain ⟨_, this⟩ := hi.takes
    rw [made] at this
    cases this
  | @statement t' z' inside =>
    by_cases one : t = t'
    · subst one
      exact (within strands hi inside lt ui uj).resolve_right (separate _ _ inside)
    · exact between strands history hi inside one lt ui uj
  | cleanup less hk life strand =>
    exact hb_trans (ending strands history hi ui hk life) (same_hb less hk hj strand)

/-- No access of another strand to an object's state comes after one that is
part of its cleanup. -/
theorem cleanup_last (history : History m n o) {r : Bool} {x : Event} (hk : n.trace[k]? = some x)
    (life : x.kind = .endOfLife o r) (less : k < i) (lt : i < j) (other : x.strand ≠ e'.strand)
    (later : Classified n o j e') : False := by
  cases later with
  | creation eq hx made _ =>
    have := history.first _ _ _ _ false hx made hk (by rw [life]; rfl)
    omega
  | statement inside =>
    have after := history.dead _ _ _ _ _ inside.effect hk inside.takes life
    obtain ⟨d, y, ht, hd, hy, kind, _⟩ :=
      history.ended _ _ _ _ after inside.effect hk inside.takes (.inr ⟨_, life⟩)
    exact inside.running d y (Nat.le_of_lt ht) (by omega) hy kind
  | cleanup _ hk' life' strand =>
    cases history.once _ _ _ _ _ _ hk hk' life life'
    cases Option.some.inj (hk.symm.trans hk')
    exact other strand

end StateOrder
end Kernel
