import Whitefoot.CallProof.Covers
import Whitefoot.StateProof.AwayMidRow
import Whitefoot.StateProof.Extend.Acts
import Whitefoot.StateProof.RowPlaces

/-!
# The writes of one row, and what the other parameters observe

A row writes several places one after another. Each of them lies under what a
written entry of a parameter selects in the store the row began from (`Placed`), or
under a root the parameter at hand does not lead to (`Outside`). `placed_of_attributed` proves the
first of a write the state attributes to the row, from the same of the writes before
it. Then `RowApartOn` says at that one store that the write is apart from what the
paths of another parameter select, and `formal_spared` that the state's observations
of the other parameter are untouched, also where the row has written since.

No comparison made when the call began is read here.
-/

namespace Kernel
namespace StateProof
namespace UnderRow

open Writes PlacesAgree RegionReads PlacesSeen MidRow TypedPath OwnWrite

variable {σ : StateSetting} {T K : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation}

/-! ## The roots a path leads to -/

theorem stands_roots {st : Store} {x z : Sel} {ts : List (StepR T)} {ok : Root → Prop}
    (h : StandsFrom tc val st x ts z) (nd : .deref ∉ ts) (hx : x.RootsIn ok) : z.RootsIn ok :=
  CallProof.roots_under (RowComparison.encloses_steps nd (ViewsProof.stepsFrom_of_held h.1 h.2)
    (RowComparison.encloses_self x)) hx

theorem selects_roots {st : Store} {x y : Sel} {ts : List (StepR T)} {ok : Root → Prop}
    (h : SelectsNow tc val st x ts y) (nd : .deref ∉ ts) (hx : x.RootsIn ok) : ∀ e ∈ y.places, ok e.root := by
  rcases h with h | ⟨front, t, lo, hi, z, rfl, h, hy⟩
  · exact (stands_roots h nd hx).1
  · have hz := stands_roots h (fun hm => nd (List.mem_append.2 (Or.inl hm))) hx
    intro e he
    cases z with
    | one c =>
      have cov := below_under hy (q := c) (fun a ha => by rw [List.mem_singleton.1 ha]; exact ov_covers_refl c) e he
      rw [(ov_covers_iff.1 cov).1]
      exact hz.1 c List.mem_cons_self
    | elems b es =>
      simp only [Sel.rangeBelow] at hy
      split at hy
      · cases hy
      · cases hy
        exact hz.1 e (List.mem_of_mem_drop (List.mem_of_mem_take he))

theorem apart_roots {p q : Place} (h : p.root ≠ q.root) : p.overlaps q = false := by
  cases ho : p.overlaps q with
  | false => rfl
  | true =>
    rcases Bool.or_eq_true_iff.1 ho with hc | hc
    · exact absurd (ov_covers_iff.1 hc).1.symm h
    · exact absurd (ov_covers_iff.1 hc).1 h

/-- A place under a root the path cannot lead to is away from it. -/
theorem away_roots {st : Store} {x : Sel} {ts : List (StepR T)} {p : Place} (hx : x.RootsIn (· ≠ p.root))
    (nd : .deref ∉ ts) : Away tc val st p x ts := by
  refine ⟨fun y hy e he => apart_roots (selects_roots hy nd hx e he).symm, fun k w hw => ?_⟩
  have h := stands_roots hw (fun hm => nd (List.mem_of_mem_take hm)) hx
  exact (Bool.or_eq_false_iff.1 (apart_roots (h.1 w List.mem_cons_self).symm)).1

variable [ContractReads K]

/-! ## Where a write lies -/

/-- The place is one that a written entry of the parameter `y` selects now. -/
def Entered (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId) (y : String)
    (q : Place) : Prop :=
  ∃ c ts x X, (true, c) ∈ comparedCovers self ∧ o.resolve c = some (.path ⟨.refParam y, ts⟩) ∧ .deref ∉ ts ∧
    rootSel st act (.refParam y) = some x ∧ SelectsNow o.tc val st x ts X ∧ q ∈ X.places

/-- The place lies under what a written entry of the parameter `y` selects now. -/
def Placed (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId) (y : String)
    (p : Place) : Prop :=
  ∃ q, Entered self o val st act y q ∧ q.covers p = true

/-- The parameter `y` does not lead to the root the place is under. -/
def Outside (st : Store) (act : ActId) (y : String) (p : Place) : Prop :=
  ∀ x, rootSel st act (.refParam y) = some x → x.RootsIn (· ≠ p.root)

/-- A place a row writes, as the parameter `y` has it. -/
def Sourced (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId) (y : String)
    (p : Place) : Prop :=
  (∃ z, Placed self o val st act z p) ∨ Outside st act y p

variable {self : Boundary T K} {o : OverlapAt T} {s : Store} {act : ActId}

/-- What a written entry selects is away from each compared path of another
parameter. -/
theorem Entered.away {y y' : String} {q : Place} (h : Entered self o val s act y q)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (ne : y ≠ y') {b : Bool} {c : CodePath} {ts : List (StepR T)} (hc : (b, c) ∈ comparedCovers self)
    (res : o.resolve c = some (.path ⟨.refParam y', ts⟩)) (nd : .deref ∉ ts) {x : Sel}
    (root : rootSel s act (.refParam y') = some x) : Away o.tc val s q x ts := by
  obtain ⟨c', ps, x', X, hc', res', nd', root', now, hq⟩ := h
  exact away_of_rowApart whole below (rowApart_of ne hc' hc res' res nd' nd) (selects_of root' nd' now) hq root nd

/-- What a written entry selects is apart from a place that stands where the row
holds its parameters apart from every place of the kind. -/
theorem Entered.beside {y : String} {q : Place} (h : Entered self o val s act y q)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    {r : SRoot} {w : Place} (root : rootSel s act r = some (.one w))
    (apart : ∀ c ts, (true, c) ∈ comparedCovers self → o.resolve c = some (.path ⟨.refParam y, ts⟩) → .deref ∉ ts →
      rowApart self o ⟨.refParam y, ts⟩ ⟨r, []⟩ = true) : q.overlaps w = false := by
  obtain ⟨c, ts, x, X, hc, res, nd, hx, now, hq⟩ := h
  have stands : (⟨r, []⟩ : RPlace T).Stands o.tc val s act (.one w) :=
    stands_of root List.not_mem_nil ⟨rfl, rfl⟩
  have h : X.Apart (.one w) := by
    rcases selects_of hx nd now with h | h
    · exact (whole _ _ _ everyKept (Or.inl (apart c ts hc res nd)) stands).1 X h
    · exact (below _ _ X (Or.inl (apart c ts hc res nd)) h).1 _ (Or.inl stands)
  exact h.1 q (Sel.places_reach hq) w (Sel.places_reach (List.mem_singleton.2 rfl))

/-- A named constant is apart from a place under a written entry. -/
theorem Placed.constant {y : String} {p : Place} (h : Placed self o val s act y p)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act) (k : String) :
    p.overlaps ⟨.constant k, []⟩ = false := by
  obtain ⟨q, entered, cov⟩ := h
  refine ov_apart_of_covers (entered.beside whole below (r := .constant k) rfl fun c ts hc res nd => ?_) cov
    (ov_covers_refl _)
  have covers : o.covers c ⟨.refParam y, ts⟩ = true := by
    unfold OverlapAt.covers
    rw [res]
    refine Bool.and_eq_true_iff.2 ⟨decide_eq_true (Nat.le_refl _), ?_⟩
    rw [ViewsProof.take_whole, judge_self]
    rfl
  have one : (comparedCovers self).any (fun (w, c) => (!true || w) && o.covers c ⟨.refParam y, ts⟩) = true :=
    List.any_eq_true.2 ⟨_, hc, by simp only [covers, Bool.not_true, Bool.false_or, Bool.and_self]⟩
  show (!(⟨.refParam y, ts⟩ : RPlace T).hasDeref && !(⟨.constant k, []⟩ : RPlace T).hasDeref &&
    (comparedCovers self).any (fun (w, c) => (!true || w) && o.covers c ⟨.refParam y, ts⟩)) = true
  rw [CallProof.deref_of.2 nd, one]
  rfl

/-- The state an atomic statement of the function opened is apart from a place under
a written entry. -/
theorem Placed.opened {y : String} {p w : Place} (h : Placed self o val s act y p)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act) {b : String}
    (param : y ∈ self.refParams) (opens : b ∈ o.opened) (root : rootSel s act (.state b) = some (.one w)) :
    p.overlaps w = false := by
  obtain ⟨q, entered, cov⟩ := h
  refine ov_apart_of_covers (entered.beside whole below root fun c ts _ _ nd => ?_) cov (ov_covers_refl _)
  show (!(⟨.refParam y, ts⟩ : RPlace T).hasDeref && !(⟨.state b, []⟩ : RPlace T).hasDeref &&
    (!(⟨.refParam y, ts⟩ : RPlace T).hasDeref && !(⟨.state b, []⟩ : RPlace T).hasDeref &&
      (self.refParams.contains y && o.opened.contains b))) = true
  rw [CallProof.deref_of.2 nd, List.contains_iff_mem.2 param, List.contains_iff_mem.2 opens]
  rfl

/-- The root of a place under a written entry is one its parameter leads to. -/
theorem Placed.root {y : String} {p : Place} (h : Placed self o val s act y p) {ok : Root → Prop}
    (roots : ∀ x, rootSel s act (.refParam y) = some x → x.RootsIn ok) : ok p.root := by
  obtain ⟨q, ⟨_, _, x, _, _, _, nd, hx, now, hq⟩, cov⟩ := h
  rw [(ov_covers_iff.1 cov).1]
  exact selects_roots now nd (roots x hx) q hq

/-! ## A parameter's referent at a row -/

/-- What the state `S` knows of the parameter `d` at the arrival `a`, read with the
views of chapters 7 and 9 at the store `s` of the machine that runs the row.

- `listed`, `read`: its regions are the compared paths, each position with one value.
- `held`, `sel`, `root`, `mode`: what it holds, which is what the machine has for it.
- `elem`, `keyed`: the type `u` of the places it selects, `t` being its own.
- `fit`, `comes`: the values there fit their types in `s`, and what the row wrote
  since left them their types.
- `typed`: the parts the state observes of it are typed at the arrival. -/
structure FormalAt (σ : StateSetting) (tc : TypeCells T) (rt : Root → Option T) (val : Valuation) (own : Boundary T K)
    (o : OverlapAt T) (s : Store) (act : ActId) (S : State σ) (a : ArrivalAt σ) (d : FormalReads) (ty : σ.Ty) (t u : T)
    (h : Held) (x : Sel) : Prop where
  param : d.parameter ∈ own.refParams
  listed : ParameterListed σ tc own o d ty t
  read : CoversRead own o (positionTerms σ d) (frozenIndex S a.entry (a.inputs d) d) val
  held : a.capture d = some h
  sel : h.sel? = some x
  root : rootSel s act (.refParam d.parameter) = some x
  mode : heldRange h = d.mode.isSome
  elem : if d.mode.isSome then tc.elem t = some u else t = u
  keyed : ∀ b es ks, h = .range b es ks → tc.entryView t = none → b.keyed = false
  fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b → ownedAt s c = some v →
    ∃ m, fitsF tc m b v [] = true
  comes : ∀ q ∈ x.places, Comes tc rt s a.store q u
  typed : ∀ y ∈ observed S d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true

section Formal

variable {rt : Root → Option T} {S : State σ} {a : ArrivalAt σ} {d : FormalReads} {ty : σ.Ty} {t u : T} {h : Held}
  {x : Sel}

omit [DecidableEq T] in
/-- The path a region goes the way of, from what the parameter holds. -/
theorem goes_from {idx : String → Option Int} {r : ObservationPath} {ts : List (StepR T)}
    (goes : Goes σ tc d idx val ty t r ts) (sel : h.sel? = some x) (mode : heldRange h = d.mode.isSome)
    (elem : if d.mode.isSome then tc.elem t = some u else t = u)
    (keyed : ∀ b es ks, h = .range b es ks → tc.entryView t = none → b.keyed = false) :
    SeenFrom σ tc (Shaped tc) idx val ty r ts h ∧ FromTyped tc u x ts := by
  unfold Goes at goes
  cases hm : d.mode with
  | none =>
    rw [hm] at goes mode elem
    have same : t = u := elem
    subst same
    cases h with
    | owned => cases sel
    | range => exact absurd (show true = false from mode).symm Bool.false_ne_true
    | ref q ks =>
      cases sel
      exact ⟨goes.1, goes.2⟩
  | some m =>
    rw [hm] at goes mode elem
    have elem : tc.elem t = some u := elem
    cases h with
    | owned => cases sel
    | ref => exact absurd (show false = true from mode) Bool.false_ne_true
    | range b es ks =>
      cases sel
      obtain ⟨seen, ⟨u', hu, typed⟩, view⟩ := goes
      rw [elem] at hu
      cases hu
      exact ⟨⟨seen, fun c l h e => keyed b es ks rfl (view c l h e)⟩, typed⟩

/-- A write the state attributes to the row lies under what a written entry of the
parameter selects in the store the row began from. -/
theorem placed_of_attributed (lawful : LawfulCells tc) (cells : o.tc = tc) {D : List Place}
    (wrote : Wrote tc rt s D a.store) (F : FormalAt σ tc rt val self o s act S a d ty t u h x)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, Sourced self o val s act d.parameter e) {root ver : String} (hd : S.formal? root = some d)
    (hver : S.rootVer root = some ver) (hty : S.tyOf ver = some ty) {p : Place}
    (typed : (RowEdit.addressTy tc a.store rt p).isSome = true) (attributed : attributedWrite S a root p true = true) :
    Placed self o val s act d.parameter p := by
  subst cells
  unfold attributedWrite at attributed
  simp only [hd, F.held, hver, Option.bind_some, hty] at attributed
  obtain ⟨row, mem, found⟩ := List.any_eq_true.1 attributed
  obtain ⟨_, found⟩ := Bool.and_eq_true_iff.1 found
  obtain ⟨ps, places, found⟩ := (Option.any_eq_true _ _).1 found
  obtain ⟨z, hz, cov⟩ := List.any_eq_true.1 found
  obtain ⟨y, hy, plain, ht, at_⟩ : ∃ y ∈ observePath σ (fun n => frozenIndex S a.entry (a.inputs d) d (.name n))
      (row.region (frozenIndex S a.entry (a.inputs d) d)) [] ty (captureContents a.store h) (heldRange h),
      y.support = false ∧ y.typed = true ∧ physicalObservation h y = some z := by
    have opened : ((guard ((row.parts σ (fun n => frozenIndex S a.entry (a.inputs d) d (.name n)) ty
        (captureContents a.store h) (heldRange h)).all (fun x => x.typed && x.backed) = true) : Option Unit).bind
        fun _ => ((row.parts σ (fun n => frozenIndex S a.entry (a.inputs d) d (.name n)) ty
          (captureContents a.store h) (heldRange h)).filter fun x => !x.support).mapM (physicalObservation h)) =
        some ps := by
      rw [← places]
      cases h <;> rfl
    obtain ⟨_, all, map⟩ := Option.bind_eq_some_iff.1 opened
    obtain ⟨y, hy, at_⟩ := Extend.mapM_mem _ map z hz
    obtain ⟨hy, plain⟩ := List.mem_filter.1 hy
    have ok := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (of_guard_some all) y hy)
    exact ⟨y, hy, by simpa using plain, ok.1, at_⟩
  obtain ⟨c, ts, hc, res, goes⟩ := F.listed.written _ val F.read row mem
  obtain ⟨seen, path⟩ := goes_from goes F.sel F.mode F.elem F.keyed
  have nd : .deref ∉ ts := fun hm => Bool.false_ne_true (path.plain _ hm)
  have done : FoundBefore o.tc rt val s a.store D x ts y z → Placed self o val s act d.parameter p := by
    rintro ((lies | ⟨e, ⟨he, k, w, hw, at_⟩, cov'⟩) | ⟨_, word⟩)
    · rcases lies with ⟨hs, _⟩ | ⟨Y, now, e, he, cov'⟩
      · unfold ObservedPart.prefixOnly at hs
        rw [plain] at hs
        exact absurd hs Bool.false_ne_true
      · exact ⟨e, ⟨c, ts, x, Y, hc, res, nd, F.root, now, he⟩, ov_covers_trans cov' cov⟩
    · rcases since e he with ⟨y', q, entered, under⟩ | out
      · by_cases same : y' = d.parameter
        · rw [same] at entered
          exact ⟨q, entered, ov_covers_trans under (ov_covers_trans cov' cov)⟩
        · have no := (entered.away whole below same hc res nd F.root).2 k w hw
          rw [ov_covers_trans under at_] at no
          cases no
      · have no := (away_roots (tc := o.tc) (val := val) (st := s) (out x F.root) nd).2 k w hw
        rw [no] at at_
        cases at_
    · exfalso
      obtain ⟨k, c', b, e, i, rest, _, addr, elem, hi, rfl⟩ := word
      obtain ⟨U, tp⟩ := Option.isSome_iff_exists.1 typed
      have down : c'.covers p = true := ov_covers_trans (ov_covers_below c' _) cov
      have free : p.covers c' = false := Bool.eq_false_iff.2 fun hp => by
        have one := (ov_covers_iff.1 (ov_covers_trans cov hp)).2.length_le
        simp only [Place.below, List.length_append, List.length_cons] at one
        omega
      rcases under_window addr tp elem free with apart | ⟨j, more, rfl⟩
      · rw [(Bool.or_eq_false_iff.1 apart).2] at down
        cases down
      · have h : c'.path ++ i :: rest <+: c'.path ++ Layout.slots :: j :: more := (ov_covers_iff.1 cov).2
        exact hi (List.cons_prefix_cons.1 ((List.prefix_append_right_inj _).1 h)).1
  cases h with
  | owned => cases F.sel
  | ref b ks =>
    cases F.sel
    obtain ⟨r, hr, found⟩ := seen_before lawful wrote F.fit path F.comes seen [] y hy ht
    have e : z = b.below r := by
      have at' : some (⟨b.root, b.path ++ y.path⟩ : Place) = some z := at_
      rw [hr, List.nil_append] at at'
      exact (Option.some.inj at').symm
    rw [← e] at found
    exact done found
  | range b es ks =>
    cases F.sel
    exact done (run_before lawful wrote F.fit path F.comes seen.1 seen.2 y hy ht z at_)

/-- A row's write under no entry of the parameter `d` leaves what the state observes
of it. -/
theorem formal_spared (lawful : LawfulCells tc) (cells : o.tc = tc) {D : List Place}
    (wrote : Wrote tc rt s D a.store) (F : FormalAt σ tc rt val self o s act S a d ty t u h x)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, Sourced self o val s act d.parameter e) {ver : String} (hty : S.tyOf ver = some ty) {p : Place}
    (typed : (RowEdit.addressTy tc a.store rt p).isSome = true)
    (source : (∃ y, y ≠ d.parameter ∧ Placed self o val s act y p) ∨ Outside s act d.parameter p) :
    protectedApart S a d ver p = true := by
  subst cells
  obtain ⟨q, under, away⟩ : ∃ q, q.covers p = true ∧ ∀ b c ts, (b, c) ∈ comparedCovers self →
      o.resolve c = some (.path ⟨.refParam d.parameter, ts⟩) → .deref ∉ ts → Away o.tc val s q x ts := by
    rcases source with ⟨y, ne, q, entered, under⟩ | out
    · exact ⟨q, under, fun b c ts hc res nd => entered.away whole below ne hc res nd F.root⟩
    · exact ⟨p, ov_covers_refl p, fun b c ts _ _ nd => away_roots (out x F.root) nd⟩
  refine protectedApart_of F.held hty F.typed
    (observed_away (val := val) lawful wrote F.sel F.mode F.fit F.comes (fun r hr => ?_) under typed)
  rcases F.listed.read _ val F.read r hr with ⟨ranged, m, rest, rfl⟩ | ⟨b, c, ts, hc, res, goes⟩
  · -- the length of a range lies in no place
    have hm := F.mode
    rw [ranged] at hm
    cases h with
    | owned => cases F.sel
    | ref => exact absurd (show false = true from hm) Bool.false_ne_true
    | range b es ks =>
      cases F.sel
      have no : ∀ y, selStep o.tc val s (.elems b es) (.measure (Layout.len + 1)) ≠ some y := by
        intro y hy
        cases (show (none : Option Sel) = some y from hy)
      have never : ∀ k w, ¬ StandsFrom o.tc val s (.elems b es)
          (([.measure (Layout.len + 1)] : List (StepR T)).take k) (.one w) := by
        intro k w hw
        cases k with
        | zero => cases (show some (Sel.elems b es) = some (.one w) from hw.2)
        | succ k =>
          obtain ⟨y, hy, _⟩ := stands_step hw
          exact no y hy
      refine ⟨[.measure (Layout.len + 1)], ⟨RunSeen.measure m rest _, fun c l h e => (by cases e)⟩, RunTyped.measure _, ⟨?_, ?_⟩,
        fun e _ => Or.inl fun k w hw => absurd hw (never k w)⟩
      · intro Y hY
        rcases hY with hY | ⟨front, t', lo, hi, z, e, _⟩
        · obtain ⟨y, hy, _⟩ := stands_step hY
          exact absurd hy (no y)
        · have last := congrArg List.getLast? e
          rw [List.getLast?_concat] at last
          cases last
      · exact fun k w hw => absurd hw (never k w)
  · obtain ⟨seen, path⟩ := goes_from goes F.sel F.mode F.elem F.keyed
    have nd : .deref ∉ ts := fun hm => Bool.false_ne_true (path.plain _ hm)
    refine ⟨ts, seen, path, away b c ts hc res nd, fun e he => ?_⟩
    rcases since e he with ⟨y, q', entered, cov⟩ | out
    · by_cases same : y = d.parameter
      · rw [same] at entered
        obtain ⟨c', ts', x', X, hc', res', nd', root', now, hq⟩ := entered
        rw [F.root] at root'
        cases root'
        exact Or.inr fun z hz => ov_apart_of_covers ((away true c' ts' hc' res' nd').1 X now q' hq) (ov_covers_refl q)
          (ov_covers_trans cov hz)
      · refine Or.inl fun k w hw => Bool.eq_false_iff.2 fun h => ?_
        exact Bool.eq_false_iff.1 ((entered.away whole below same hc res nd F.root).2 k w hw) (ov_covers_trans cov h)
    · exact Or.inl (away_roots (out x F.root) nd).2

end Formal

end UnderRow
end StateProof
end Kernel
