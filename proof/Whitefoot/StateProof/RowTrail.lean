import Whitefoot.CallProof.Covers
import Whitefoot.StateProof.AwayMidRow
import Whitefoot.StateProof.Extend.Acts
import Whitefoot.StateProof.Reached
import Whitefoot.StateProof.RowPlaces

/-!
# The writes of one row, and what the other parameters observe

A row writes several places one after another. Each write through a parameter lies
under what a written entry of that parameter selects in the store the row began from
(`Placed`). `placed_of_attributed` proves it of a write the state attributes to the
row, from the same of such writes before it. Then `RowApartOn` says at that one store that the write is apart from what the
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

variable [TypeSys T] [ContractReads K]

/-! ## Where a write lies -/

/-- The place is one that a written entry of the parameter `y` selects now, its
path read as a call reaches it or not: a write of the row itself lies under the
path as it is, and one of a call the row makes under either. -/
def Entered (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId) (y : String)
    (q : Place) : Prop :=
  ∃ c ts us x X, (true, c) ∈ comparedCovers self ∧ o.resolve c = some (.path ⟨.refParam y, ts⟩) ∧ .deref ∉ ts ∧
    StepsReached ts us ∧ rootSel st act (.refParam y) = some x ∧ SelectsNow o.tc val st x us X ∧ q ∈ X.places

/-- The place lies under what a written entry of the parameter `y` selects now. -/
def Placed (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId) (y : String)
    (p : Place) : Prop :=
  ∃ q, Entered self o val st act y q ∧ q.covers p = true

variable {self : Boundary T K} {o : OverlapAt T} {s : Store} {act : ActId}

/-- What a written entry selects is away from each compared path of another
parameter, read as a call reaches it or not. -/
theorem Entered.away {y y' : String} {q : Place} (h : Entered self o val s act y q)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (ne : y ≠ y') {b : Bool} {c : CodePath} {ts : List (StepR T)} (hc : (b, c) ∈ comparedCovers self)
    (res : o.resolve c = some (.path ⟨.refParam y', ts⟩)) (nd : .deref ∉ ts) {us : List (StepR T)}
    (reached : StepsReached ts us) {x : Sel}
    (root : rootSel s act (.refParam y') = some x) : Away o.tc val s q x us := by
  obtain ⟨c', ps, ps', x', X, hc', res', nd', reached', root', now, hq⟩ := h
  exact away_of_rowApart whole below (rowApart_of ne hc' hc res' res nd' nd) reached' reached
    (selects_of root' (CallProof.reached_deref reached' nd') now) hq root (CallProof.reached_deref reached nd)

/-- What a written entry selects is apart from a place that stands where the row
holds its parameters apart from every place of the kind. -/
theorem Entered.beside {y : String} {q : Place} (h : Entered self o val s act y q)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    {r : SRoot} {w : Place} (root : rootSel s act r = some (.one w))
    (apart : ∀ c ts, (true, c) ∈ comparedCovers self → o.resolve c = some (.path ⟨.refParam y, ts⟩) → .deref ∉ ts →
      rowApart self o ⟨.refParam y, ts⟩ ⟨r, []⟩ = true) : q.overlaps w = false := by
  obtain ⟨c, ts, us, x, X, hc, res, nd, reached, hx, now, hq⟩ := h
  have stands : (⟨r, []⟩ : RPlace T).Stands o.tc val s act (.one w) :=
    stands_of root List.not_mem_nil ⟨rfl, rfl⟩
  have h : X.Apart (.one w) := by
    rcases selects_of hx (CallProof.reached_deref reached nd) now with h | h
    · exact (whole ⟨.refParam y, ts⟩ ⟨r, []⟩ us [] _ everyKept (Or.inl (apart c ts hc res nd)) reached (Or.inl rfl)
        stands).1 X h
    · exact (below ⟨.refParam y, ts⟩ ⟨r, []⟩ us [] X (Or.inl (apart c ts hc res nd)) reached (Or.inl rfl) h).1 _
        (Or.inl stands)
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

/-- The root of a place under a written entry is one its parameter leads to. -/
theorem Placed.root {y : String} {p : Place} (h : Placed self o val s act y p) {ok : Root → Prop}
    (roots : ∀ x, rootSel s act (.refParam y) = some x → x.RootsIn ok) : ok p.root := by
  obtain ⟨q, ⟨_, _, _, x, _, _, _, nd, reached, hx, now, hq⟩, cov⟩ := h
  rw [(ov_covers_iff.1 cov).1]
  exact selects_roots now (CallProof.reached_deref reached nd) (roots x hx) q hq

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

omit [DecidableEq T] [TypeSys T] in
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
parameter selects in the store the row began from: the entry as it is where the
write is of the row's own `step`, and as a call reaches it where it is a call's. -/
theorem placed_of_attributed (lawful : LawfulCells tc) (cells : o.tc = tc) {D : List Place}
    (wrote : Wrote tc rt s D a.store) (F : FormalAt σ tc rt val self o s act S a d ty t u h x)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, ∃ z, Placed self o val s act z e) {root ver : String} (hd : S.formal? root = some d)
    (hver : S.rootVer root = some ver) (hty : S.tyOf ver = some ty) {p : Place}
    {step : Bool} (attributed : attributedWrite S a root p step = true) :
    Placed self o val s act d.parameter p := by
  subst cells
  unfold attributedWrite at attributed
  simp only [hd, F.held, hver, Option.bind_some, hty] at attributed
  obtain ⟨row, mem, found⟩ := List.any_eq_true.1 attributed
  obtain ⟨_, found⟩ := Bool.and_eq_true_iff.1 found
  obtain ⟨ps, places, found⟩ := (Option.any_eq_true _ _).1 found
  obtain ⟨z, hz, cov⟩ := List.any_eq_true.1 found
  obtain ⟨c, ts0, hc, res, goes⟩ := F.listed.written _ val F.read row mem
  have nd : .deref ∉ ts0 := fun hm => Bool.false_ne_true ((goes_from goes F.sel F.mode F.elem F.keyed).2.plain _ hm)
  have way : ∃ ts, StepsReached ts0 ts ∧ Goes σ o.tc d (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) val ty t
      ((if step then row else row.reached).region (frozenIndex S a.entry (a.inputs d) d)) ts := by
    cases step with
    | true => exact ⟨ts0, Or.inl rfl, goes⟩
    | false =>
      refine ⟨_, Or.inr rfl, ?_⟩
      show Goes σ o.tc d _ val ty t (row.reached.region _) _
      rw [region_reached]
      exact goes_during goes
  obtain ⟨ts, reached, goes⟩ := way
  generalize (if step then row else row.reached) = row' at places goes
  obtain ⟨y, hy, plain, word_, ht, at_⟩ : ∃ y ∈ observePath σ (fun n => frozenIndex S a.entry (a.inputs d) d (.name n))
      (row'.region (frozenIndex S a.entry (a.inputs d) d)) [] ty (captureContents a.store h) (heldRange h),
      y.support = false ∧ y.descriptor = false ∧ y.typed = true ∧ physicalObservation h y = some z := by
    have opened : ((guard ((row'.parts σ (fun n => frozenIndex S a.entry (a.inputs d) d (.name n)) ty
        (captureContents a.store h) (heldRange h)).all (fun x => x.typed && x.backed) = true) : Option Unit).bind
        fun _ => ((row'.parts σ (fun n => frozenIndex S a.entry (a.inputs d) d (.name n)) ty
          (captureContents a.store h) (heldRange h)).filter fun x => !x.support).mapM (physicalObservation h)) =
        some ps := by
      rw [← places]
      cases h <;> rfl
    obtain ⟨_, all, map⟩ := Option.bind_eq_some_iff.1 opened
    obtain ⟨y, hy, at_⟩ := Extend.mapM_mem _ map z hz
    obtain ⟨hy, plain⟩ := List.mem_filter.1 hy
    have ok := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (of_guard_some all) y hy)
    have plain : y.support = false := by simpa using plain
    refine ⟨y, hy, plain, Bool.eq_false_iff.2 fun hd => ?_, ok.1, at_⟩
    rw [descriptor_support _ _ _ _ _ _ y hy hd] at plain
    cases plain
  obtain ⟨seen, path⟩ := goes_from goes F.sel F.mode F.elem F.keyed
  have done : FoundBefore o.tc rt val s a.store D x ts y z → Placed self o val s act d.parameter p := by
    rintro ((lies | ⟨e, ⟨he, k, w, hw, at_⟩, cov'⟩) | ⟨bad, _⟩)
    · rcases lies with ⟨hs, _⟩ | ⟨Y, now, e, he, cov'⟩
      · unfold ObservedPart.prefixOnly at hs
        rw [plain] at hs
        exact absurd hs Bool.false_ne_true
      · exact ⟨e, ⟨c, ts0, ts, x, Y, hc, res, nd, reached, F.root, now, he⟩, ov_covers_trans cov' cov⟩
    · obtain ⟨y', q, entered, under⟩ := since e he
      · by_cases same : y' = d.parameter
        · rw [same] at entered
          exact ⟨q, entered, ov_covers_trans under (ov_covers_trans cov' cov)⟩
        · have no := (entered.away whole below same hc res nd reached F.root).2 k w hw
          rw [ov_covers_trans under at_] at no
          cases no
    · rw [word_] at bad
      cases bad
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

/-- What `Entered.away` gives of a path of the parameter `d` when a written entry of
another parameter selects `q`: the entry is away from it, a place of `D` that the path
meets was written through `d` itself, and where a step of the path selects by a length,
the entry is away from a path to that length or to a place around it. -/
def Sidesteps (tc : TypeCells T) (val : Valuation) (s : Store) (D : List Place) (q : Place) (x : Sel)
    (ts : List (StepR T)) : Prop :=
  Away tc val s q x ts ∧
    (∀ e ∈ D, (∀ k w, StandsFrom tc val s x (ts.take k) (.one w) → e.covers w = false) ∨
      ∀ z, e.covers z = true → q.overlaps z = false) ∧
    ∀ k r, ts[k]? = some r → lengthStep r = true → ∃ us, Away tc val s q x us ∧
      (us = ts.take k ++ [.measure Layout.len] ∨ us <+: ts.take k)

/-- Each region of the parameter goes the way of a path that a written entry of another
parameter sidesteps. -/
theorem formal_paths {D : List Place} (F : FormalAt σ o.tc rt val self o s act S a d ty t u h x)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, ∃ z, Placed self o val s act z e) {y : String} (ne : y ≠ d.parameter) {q : Place}
    (entered : Entered self o val s act y q) :
    ∀ r ∈ d.regions σ (frozenIndex S a.entry (a.inputs d) d) false, ∃ ts,
      SeenFrom σ o.tc (Shaped o.tc) (fun n => frozenIndex S a.entry (a.inputs d) d (.name n)) val ty r ts h ∧
        FromTyped o.tc u x ts ∧ Sidesteps o.tc val s D q x ts := by
  have away : ∀ b c ts, (b, c) ∈ comparedCovers self → o.resolve c = some (.path ⟨.refParam d.parameter, ts⟩) →
      .deref ∉ ts → ∀ us, StepsReached ts us → Away o.tc val s q x us :=
    fun b c ts hc res nd us reached => entered.away whole below ne hc res nd reached F.root
  intro r hr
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
      refine ⟨[.measure (Layout.len + 1)], ⟨RunSeen.measure m rest _, fun c l h e => (by cases e)⟩, RunTyped.measure _,
        ⟨?_, ?_⟩, fun e _ => Or.inl fun k w hw => absurd hw (never k w), fun k r hr hl => ?_⟩
      · intro Y hY
        rcases hY with hY | ⟨front, t', lo, hi, z, e, _⟩
        · obtain ⟨y, hy, _⟩ := stands_step hY
          exact absurd hy (no y)
        · have last := congrArg List.getLast? e
          rw [List.getLast?_concat] at last
          cases last
      · exact fun k w hw => absurd hw (never k w)
      · cases k with
        | zero =>
          cases hr
          cases hl
        | succ k => cases hr
  · obtain ⟨seen, path⟩ := goes_from goes F.sel F.mode F.elem F.keyed
    have nd : .deref ∉ ts := fun hm => Bool.false_ne_true (path.plain _ hm)
    refine ⟨ts, seen, path, away b c ts hc res nd ts (Or.inl rfl), fun e he => ?_, fun k r hr hl => ?_⟩
    · obtain ⟨y, q', entered, cov⟩ := since e he
      by_cases same : y = d.parameter
      · rw [same] at entered
        obtain ⟨c', ts', us', x', X, hc', res', nd', reached', root', now, hq⟩ := entered
        rw [F.root] at root'
        cases root'
        exact Or.inr fun z hz => ov_apart_of_covers ((away true c' ts' hc' res' nd' us' reached').1 X now q' hq)
          (ov_covers_refl q) (ov_covers_trans cov hz)
      · refine Or.inl fun k w hw => Bool.eq_false_iff.2 fun h => ?_
        exact Bool.eq_false_iff.1 ((entered.away whole below same hc res nd (Or.inl rfl) F.root).2 k w hw)
          (ov_covers_trans cov h)
    · obtain ⟨b', c', us, hc', res', named⟩ := F.listed.lengths b c ts k r hc res hr hl
      refine ⟨us, away b' c' us hc' res' (fun hm => ?_) us (Or.inl rfl), named⟩
      rcases named with rfl | sub
      · rcases List.mem_append.1 hm with hm | hm
        · exact nd (List.mem_of_mem_take hm)
        · cases List.mem_singleton.1 hm
      · exact nd (List.mem_of_mem_take (sub.subset hm))

/-- A row's write under an entry of another parameter leaves what the state observes
of it. -/
theorem formal_spared (lawful : LawfulCells tc) (cells : o.tc = tc) {D : List Place}
    (wrote : Wrote tc rt s D a.store) (F : FormalAt σ tc rt val self o s act S a d ty t u h x)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, ∃ z, Placed self o val s act z e) {ver : String} (hty : S.tyOf ver = some ty) {p : Place}
    (typed : (RowEdit.addressTy tc a.store rt p).isSome = true)
    {y : String} (ne : y ≠ d.parameter) (source : Placed self o val s act y p) :
    protectedApart S a d ver p = true := by
  subst cells
  obtain ⟨q, entered, under⟩ := source
  refine protectedApart_of F.held hty F.typed
    (observed_away (val := val) lawful wrote F.sel F.mode F.fit F.comes (fun r hr => ?_) under typed)
  obtain ⟨ts, seen, path, away, met, _⟩ := formal_paths F whole below since ne entered r hr
  exact ⟨ts, seen, path, away, met⟩

end Formal

end UnderRow
end StateProof
end Kernel
