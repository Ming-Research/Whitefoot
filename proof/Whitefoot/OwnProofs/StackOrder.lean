import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.HostCalls
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.RowPrefixBindings
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.Strands
import Whitefoot.Reachability

/-!
# Stack order for the waiting frames of block F

Activations of one origin are ordered by number. A start passes only
values, so references in a binding can name only bindings of the same
origin at most as new as that activation, constants or shared state
(`Refs`). Entry copies and prepared arguments can name only strictly
older bindings. On one strand the frames share an origin and their numbers fall from the top, and each saved
destination lies strictly below its frame's activation (`Frames`). A row
forms its references in the snapshot of its row before their first access,
and the record order of `RowRun.source_records` puts each such snapshot no
later than the record's write. Neither fact depends on the validity of a
reference.
-/

namespace Kernel

variable {kw : ReadWidths}
namespace StackOrder

variable {C P Ty : Type}

/-! ## An order on activations -/

/-- Activation `b` is the same as or earlier than `a` on the same origin. -/
private def Le (b a : ActId) : Prop := b.1 = a.1 ∧ b.2 ≤ a.2

private theorem Le.refl (a : ActId) : Le a a := ⟨rfl, Nat.le_refl _⟩

private theorem Le.trans {a b c : ActId} (h : Le c b) (h' : Le b a) : Le c a :=
  ⟨h.1.trans h'.1, Nat.le_trans h.2 h'.2⟩

private theorem Le.of_lt {a b : ActId} (e : b.1 = a.1) (lt : b.2 < a.2) : Le b a :=
  ⟨e, Nat.le_of_lt lt⟩

/-- The shared objects a reference may name. The bounds below are proved for
any set of them that has each object an atomic statement begins on, so they
hold with every object admitted and also say that no reference names an object
not made yet (`unnamed`). -/
private class Named where
  admits : ObjId → Prop

/-- A root a reference held by activation `a` may have: a binding of the same
origin at most as new, a constant or the state of an admitted object. -/
private def Before [Named] (a : ActId) : Root → Prop
  | .binding b _ => b.1 = a.1 ∧ b.2 ≤ a.2
  | .state o => Named.admits o
  | .constant _ => True
  | _ => False

private theorem Before.accessible [Named] {a : ActId} {r : Root} (h : Before a r) :
    ExitFacts.accessible a r := by
  cases r with
  | binding => exact h
  | state => exact True.intro
  | constant => exact True.intro
  | frozen => exact h
  | word => exact h

/-- A root whose bindings are strictly below activation `a`. -/
private def Below [Named] (a : ActId) (r : Root) : Prop :=
  Before a r ∧ ∀ x, r ≠ .binding a x

private theorem Before.trans [Named] {a b : ActId} {r : Root} (h : Before b r) (le : Le b a) :
    Before a r := by
  cases r with
  | binding c _ =>
    have h' : Le c b := h
    exact h'.trans le
  | _ => exact h

private theorem Before.below [Named] {a b : ActId} {r : Root} (h : Before b r) (e : b.1 = a.1)
    (lt : b.2 < a.2) : Below a r := by
  refine ⟨h.trans (Le.of_lt e lt), ?_⟩
  rintro x rfl
  have le : Le a b := h
  exact Nat.not_le_of_lt lt le.2

private theorem Below.before [Named] {a : ActId} {r : Root} (h : Below a r) : Before a r := h.1

private theorem Below.outside [Named] {a : ActId} {p : Place} (h : Below a p.root) :
    outsideAct a p = true := by
  unfold outsideAct
  cases he : p.root with
  | binding b x =>
    have ne : b ≠ a := by
      rintro rfl
      exact h.2 x he
    simp [ne]
  | _ => rfl

/-! ## Where a selection can point -/

private def Targets [Named] (a : ActId) (ts : List Place) (base : Option RunBase) : Prop :=
  (∀ q ∈ ts, Before a q.root) ∧ ∀ b, base = some b → Before a b.root

private def Selected [Named] (a : ActId) : Option Sel → Prop
  | none => True
  | some (.one p) => Before a p.root
  | some (.elems b es) => Before a b.root ∧ ∀ q ∈ es, Before a q.root

private theorem Targets.trans [Named] {a b : ActId} {ts : List Place} {base : Option RunBase}
    (h : Targets b ts base) (le : Le b a) : Targets a ts base :=
  ⟨fun q hq => (h.1 q hq).trans le, fun p hp => (h.2 p hp).trans le⟩

private theorem Selected.trans [Named] {a b : ActId} {o : Option Sel} (h : Selected b o) (le : Le b a) :
    Selected a o := by
  cases o with
  | none => trivial
  | some sel =>
    cases sel with
    | one p =>
      have h' : Before b p.root := h
      exact h'.trans le
    | elems q es =>
      have h' : Before b q.root ∧ ∀ r ∈ es, Before b r.root := h
      exact ⟨h'.1.trans le, fun r hr => (h'.2 r hr).trans le⟩

private theorem selected_iff [Named] {a : ActId} {v : Held} {ts : List Place} (ht : v.targets = some ts) :
    Selected a v.sel? ↔ Targets a ts v.base := by
  cases v <;> simp [Held.targets] at ht
  all_goals subst ts; simp [Selected, Held.sel?, Targets, Held.base, and_comm]

private theorem Selected.of_none [Named] {a : ActId} {v : Held} (h : v.targets = none) : Selected a v.sel? := by
  cases v <;> first | trivial | simp [Held.targets] at h

private theorem Selected.map [Named] {a : ActId} {α : Type} {o : Option α} {f : α → Sel}
    (h : ∀ r, o = some r → Selected a (some (f r))) : Selected a (o.map f) := by
  cases o with
  | none => trivial
  | some r => exact h r rfl

/-- The key sets a reference depends on lie at most as new as `a` [PRE-1]. -/
private def Keys [Named] (a : ActId) (ks : List Place) : Prop := ∀ q ∈ ks, Before a q.root

private theorem Keys.trans [Named] {a b : ActId} {ks : List Place} (h : Keys b ks) (le : Le b a) :
    Keys a ks :=
  fun q hq => (h q hq).trans le

private theorem Keys.outside [Named] {a b : ActId} {ks : List Place} (h : Keys b ks) (e : b.1 = a.1)
    (lt : b.2 < a.2) : ks.all (outsideAct a) = true :=
  List.all_eq_true.mpr fun q hq => Below.outside ((h q hq).below e lt)

private theorem places_outside {a : ActId} {support : RefSupport}
    (base : support.base.all (fun b => outsideAct a b.toPlace) = true)
    (keys : support.selectors.all (outsideAct a) = true) :
    support.places.all (outsideAct a) = true := by
  simp only [RefSupport.places, List.all_append, Bool.and_eq_true]
  refine ⟨?_, keys⟩
  cases hb : support.base with
  | none => rfl
  | some q => simpa [hb] using base

/-- A held value's selection and the key sets it depends on lie at most as
new as `a`. -/
private def Bounded [Named] (a : ActId) (v : Held) : Prop := Selected a v.sel? ∧ Keys a v.selectors

private theorem Bounded.owned [Named] {a : ActId} (v : Owned) : Bounded a (.owned v) :=
  ⟨trivial, fun q hq => by simp [Held.selectors] at hq⟩

/-- Only parameter copies and argument temporaries have the strict bound.
Both are copied across a self transfer, including empty ranges and the key
sets a reference depends on. -/
private def Limits [Named] (a : ActId) (x : String) (ts : List Place) (support : RefSupport) : Prop :=
  Targets a ts support.base ∧ Keys a support.selectors ∧ ((isEntryName x || isArgName x) = true →
    ts.all (outsideAct a) = true ∧ support.places.all (outsideAct a) = true)

private theorem Targets.outside [Named] {a b : ActId} {ts : List Place} {base : Option RunBase}
    (h : Targets b ts base) (e : b.1 = a.1) (lt : b.2 < a.2) :
    ts.all (outsideAct a) = true ∧ base.all (fun b => outsideAct a b.toPlace) = true := by
  constructor
  · exact List.all_eq_true.mpr fun q hq => Below.outside ((h.1 q hq).below e lt)
  · cases hb : base with
    | none => rfl
    | some q => exact Below.outside ((h.2 q hb).below e lt)

private theorem Targets.passed [Named] {a b : ActId} {ts : List Place} {support : RefSupport}
    (h : Targets b ts support.base) (k : Keys b support.selectors) (e : b.1 = a.1) (lt : b.2 < a.2)
    (x : String) : Limits a x ts support :=
  ⟨h.trans (Le.of_lt e lt), k.trans (Le.of_lt e lt),
    fun _ => ⟨(h.outside e lt).1, places_outside (h.outside e lt).2 (k.outside e lt)⟩⟩

private theorem Limits.roots [Named] {a : ActId} {x : String} {ts : List Place} {support : RefSupport}
    (h : Limits a x ts support) : ExitFacts.rootsOf ts support (ExitFacts.accessible a) :=
  ⟨fun q hq => (h.1.1 q hq).accessible, fun q hq => by
    rcases List.mem_append.mp hq with hb | hk
    · obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
      exact (h.1.2 b (Option.mem_toList.mp hm)).accessible
    · exact (h.2.1 q hk).accessible⟩

/-- Where object `o` is not admitted, no root of the reference is its state. -/
private theorem Limits.unnamed {o : ObjId} {a : ActId} {x : String} {ts : List Place} {support : RefSupport}
    (h : @Limits ⟨(· ≠ o)⟩ a x ts support) : ExitFacts.rootsOf ts support (· ≠ .state o) := by
  let _ : Named := ⟨(· ≠ o)⟩
  have apart : ∀ r, Before a r → r ≠ .state o := by
    rintro r before rfl
    exact before rfl
  refine ⟨fun q hq => apart _ (h.1.1 q hq), fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hb | hk
  · obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
    exact apart _ (h.1.2 b (Option.mem_toList.mp hm))
  · exact apart _ (h.2.1 q hk)

/-- Every reference the store holds is in a binding and selects places at
most as new as that binding's activation; a range's base and the key sets
the reference depends on too. -/
private def Refs [Named] (s : Store) : Prop :=
  ∀ r v, (r, v) ∈ s.roots → ∀ ts, v.targets = some ts →
    ∃ b x, r = .binding b x ∧ Limits b x ts v.support

/-- Every reference these records put into a root has a bounded binding there. -/
private def RecordsIn [Named] (es : List RowEvent) : Prop :=
  ∀ r ts base, RowEvent.refBind r ts base ∈ es → ∃ b x, r = .binding b x ∧ Limits b x ts base

private theorem Refs.passed [Named] {s : Store} (h : Refs s) (act : ActId) :
    passedRefsOutside s act = true := by
  apply List.all_eq_true.mpr
  rintro ⟨r, v⟩ hv
  cases ht : v.targets with
  | none =>
    cases v <;> try cases ht
    cases r <;> simp [passedOutside, Held.targets, Held.base, Held.support, RefSupport.places,
      Held.selectors]
  | some ts =>
    obtain ⟨a, x, rfl, _, _, strict⟩ := h r v hv ts ht
    by_cases he : a = act
    · subst a
      cases hn : (isEntryName x || isArgName x) with
      | false => simp [passedOutside, hn]
      | true =>
        obtain ⟨places, sup⟩ := strict hn
        simp [passedOutside, hn, ht, places, sup]
    · simp [passedOutside, he]

/-- What a row of activation `a` reads through a root it can reach selects
places at most as new as `a`. -/
private def Closed [Named] (a : ActId) (s : Store) : Prop :=
  ∀ r v, (r, v) ∈ s.roots → Before a r → Selected a v.sel?

private theorem Refs.closed [Named] {s : Store} (h : Refs s) (a : ActId) : Closed a s := by
  intro r v hv hr
  cases ht : v.targets with
  | none => exact Selected.of_none ht
  | some ts =>
    obtain ⟨b, x, rfl, tg, _⟩ := h r v hv ts ht
    exact (selected_iff ht).mpr (tg.trans hr)

/-- The key sets a reference a row of activation `a` can reach depends on
lie at most as new as `a`. -/
private def KeysClosed [Named] (a : ActId) (s : Store) : Prop :=
  ∀ r v, (r, v) ∈ s.roots → Before a r → Keys a v.selectors

private theorem Refs.keys [Named] {s : Store} (h : Refs s) (a : ActId) : KeysClosed a s := by
  intro r v hv hr
  cases ht : v.targets with
  | none =>
    cases v <;> simp [Held.targets] at ht
    intro q hq
    simp [Held.selectors] at hq
  | some ts =>
    obtain ⟨b, x, rfl, _, keys, _⟩ := h r v hv ts ht
    exact keys.trans hr

section
variable [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s : Store} {a : ActId}

private theorem Closed.get [Named] (h : Closed a s) {p : Place} {v : Held} (hp : Before a p.root)
    (hg : s.get? p = some v) : Selected a v.sel? := by
  by_cases hq : p.path = []
  · have hr : s.root? p.root = some v := by simpa [Store.get?, hq] using hg
    exact h _ _ (ov_root?_mem hr) hp
  · obtain ⟨_, rfl⟩ := ov_get_deep hq hg
    trivial

private theorem Closed.root [Named] (h : Closed a s) {act : ActId} (ha : Le act a) (r : SRoot) :
    Selected a (rootSel s act r) := by
  cases r with
  | binding => exact ha
  | constant => trivial
  | state =>
    simp only [rootSel]
    split
    · rename_i q he
      exact h _ _ (ov_root?_mem he) ha
    · trivial
  | refParam =>
    simp only [rootSel]
    split
    · rename_i q he
      exact h _ _ (ov_root?_mem he) ha
    · rename_i b es he
      exact h _ _ (ov_root?_mem he) ha
    · trivial

/-- A reference parameter's root at a formation reads the store on entry, and
any other the store of the formation. -/
private theorem formation_root [Named] {entry : Store} (h : Closed a entry) {act : ActId} (ha : Le act a)
    {now : Store} {r : SRoot} (hn : Closed a now ∨ ∃ binder, r = .refParam binder) :
    Selected a (rootSel (formationStore entry now act r) act r) := by
  cases r with
  | binding => exact ha
  | constant => trivial
  | state =>
    rcases hn with closed | ⟨_, eq⟩
    · exact closed.root ha _
    · cases eq
  | refParam x =>
    simp only [formationStore, rootSel, Store.root?_setRoot_self]
    split
    · rename_i q he
      exact h _ _ (ov_root?_mem he) ha
    · rename_i b es he
      exact h _ _ (ov_root?_mem he) ha
    · trivial

/-- A step other than a referent step reads no reference. -/
private theorem Selected.plain [Named] {o : Option Sel} (ho : Selected a o) {k : StepR Ty} (hk : k ≠ .deref) :
    Selected a (ovStep tc val s o k) := by
  cases o with
  | none => trivial
  | some sel =>
    rw [ov_step_some]
    cases sel with
    | one p =>
      rcases ov_one_shape (tc := tc) (val := val) (st := s) p k hk with
        he | ⟨_, _, he⟩ | ⟨_, es, he, slots⟩
      · rw [he]; trivial
      · rw [he]; exact ho
      · rw [he]
        refine ⟨ho, fun q hq => ?_⟩
        obtain ⟨_, rfl⟩ := slots q hq
        exact ho
    | elems b es =>
      rcases ov_elems_shape (tc := tc) (val := val) (st := s) b es k hk with
        he | ⟨q, hq, he⟩ | ⟨_, sub, he⟩ | ⟨_, _, he⟩
      · rw [he]; trivial
      · rw [he]; exact ho.2 q hq
      · rw [he]; exact ⟨ho.1, fun q hq => ho.2 q (sub.subset hq)⟩
      · rw [he]; exact ho.1

private theorem Closed.step [Named] (h : Closed a s) {o : Option Sel} (ho : Selected a o) (k : StepR Ty) :
    Selected a (ovStep tc val s o k) := by
  by_cases hk : k = .deref
  · subst k
    cases o with
    | none => trivial
    | some sel =>
      rw [ov_step_some]
      cases sel with
      | one p =>
        simp only [selStep]
        split
        · rename_i q hg
          exact h.get ho hg
        · rename_i b es hg
          exact h.get ho hg
        · exact ho
      | elems b es => exact ho
  · exact ho.plain hk

private theorem Closed.path [Named] (h : Closed a s) {act : ActId} (ha : Le act a) (p : RPlace Ty) :
    Selected a (concretize tc val s act p) := by
  rw [ov_conc_fold]
  exact Joins.fold_inv (Selected a) (h.root ha p.root) (fun _ ho k _ => h.step ho k)

/-- A place with no referent step reads nothing but its root. -/
private theorem plain_path [Named] {act : ActId} {p : RPlace Ty} (hr : Selected a (rootSel s act p.root))
    (hp : p.hasDeref = false) : Selected a (concretize tc val s act p) := by
  rw [ov_conc_fold]
  refine Joins.fold_inv (Selected a) hr (fun _ ho k hk => ho.plain ?_)
  rintro rfl
  simp [RPlace.hasDeref, hk] at hp

private theorem places_of [Named] {act : ActId} {p : RPlace Ty} (hp : Selected a (concretize tc val s act p))
    {r : Place} (hr : r ∈ selPlaces tc val s act p) : Before a r.root := by
  rw [ov_selPlaces] at hr
  cases he : concretize tc val s act p with
  | none => rw [he] at hr; exact absurd hr ov_mem_none
  | some sel =>
    rw [he] at hp hr
    cases sel with
    | one => rw [ov_mem_one.mp hr]; exact hp
    | elems => exact hp.2 r hr

private theorem place_of [Named] {act : ActId} {l : Loc Ty} (hp : Selected a (concretize tc val s act l.known))
    {q : Place} (hq : concretizesB tc val s act l q = true) : Before a q.root := by
  cases l with
  | path p =>
    change Selected a (concretize tc val s act p) at hp
    change (selPlaces tc val s act p).contains q = true at hq
    exact places_of hp (by simpa using hq)
  | cover p _ _ _ =>
    change Selected a (concretize tc val s act p) at hp
    obtain ⟨r, hr, hc⟩ := Joins.under_iff.mp hq
    rw [(ov_covers_iff.mp hc).1]
    cases he : concretize tc val s act p with
    | none => rw [he] at hr; exact absurd hr ov_cell_none
    | some sel =>
      rw [he] at hp hr
      cases sel with
      | one => rw [ov_cell_one.mp hr]; exact hp
      | elems =>
        rcases ov_cell_elems.mp hr with hr | ⟨_, n, rfl⟩
        · exact hp.2 r hr
        · exact hp.1

/-- A range under a cover can keep the anchor's base even when it selects
no elements. -/
private theorem location_of [Named] {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (hp : Selected a (concretize tc val s act l.known))
    (hl : locHolds tc val s act l ts base = true) : Targets a ts base := by
  refine ⟨fun q hq => place_of hp (locHolds_concretizesB hl q hq), ?_⟩
  rintro b rfl
  have hs := (Bool.and_eq_true_iff.mp hl).1
  cases l with
  | path p =>
    change Selected a (concretize tc val s act p) at hp
    simp only [locSelects] at hs
    split at hs
    · rename_i walk he
      rw [he] at hp
      cases walk with
      | one q => simp [Sel.matchesCapture] at hs
      | elems b' es =>
        have eq := Option.some.inj (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hs).2)
        rw [eq]
        exact hp.1
    · cases hs
  | cover p _ _ _ =>
    simp only [locSelects, Bool.and_eq_true] at hs
    rcases Bool.or_eq_true_iff.mp hs.2 with hc | hb
    · exact place_of hp hc
    · split at hb
      · rename_i b' es he
        change Selected a (concretize tc val s act p) at hp
        rw [he] at hp
        rw [← beq_iff_eq.mp hb]
        exact hp.1
      · cases hb

private theorem argLoc_parts {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (h : argLocHolds tc val s act l ts base = true) :
    l.known.hasDeref = false ∧ locHolds tc val s act l ts base = true := by
  unfold argLocHolds at h
  simp only [Bool.and_eq_true] at h
  exact ⟨by simpa using h.1.1.1, h.2⟩

/-- A self-tail temporary has no referent step, so only its root reads a
store: the store on entry for a reference parameter's, and `now` for any
other's. -/
private theorem tail_targets [Named] {entry now : Store} {act : ActId} {l : Loc Ty} {ts : List Place}
    {base : Option RunBase} (hc : Closed a entry) (ha : Le act a)
    (hn : Closed a now ∨ ∃ binder, l.known.root = .refParam binder)
    (hl : argLocHolds tc val (formationStore entry now act l.known.root) act l ts base = true) :
    Targets a ts base := by
  obtain ⟨plain, holds⟩ := argLoc_parts hl
  exact location_of (plain_path (formation_root hc ha hn) plain) holds

/-- A key set a parameter brings in is one its entry copy depends on. -/
private theorem inherited_keys [Named] {entry : Store} (hk : KeysClosed a entry) {act : ActId}
    (ha : Le act a) {q : Place} {root : SRoot} (h : inheritedSelector entry act q root = true) :
    Before a q.root := by
  cases root with
  | refParam x =>
    cases hs : entry.root? (.binding act (entryName x)) with
    | none => simp [inheritedSelector, hs] at h
    | some v =>
      have hq : q ∈ v.selectors := by simpa [inheritedSelector, hs] using h
      exact hk _ _ (ov_root?_mem hs) ha q hq
  | _ => simp [inheritedSelector] at h

/-- Each key set an argument depends on is inherited from an entry copy or
selected without a referent step, so it lies at most as new as the
activation reading the store on entry. -/
private theorem argSelectors_keys [Named] {entry now : Store} (hc : Closed a entry) (hk : KeysClosed a entry)
    {act : ActId} (ha : Le act a) {sa : AState Ty} {p : RPlace Ty} {qs : List Place}
    (hn : Closed a now ∨ ∀ dep ∈ dependenciesOf sa p, ∃ binder, dep.selector.known.root = .refParam binder)
    (h : argSelectorsMatch tc val entry now act sa p qs = true) : Keys a qs := by
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h q hq) with target | dependency
  · obtain ⟨_, _, inherited⟩ := List.any_eq_true.mp target
    exact inherited_keys hk ha inherited
  obtain ⟨dep, member, found⟩ := List.any_eq_true.mp dependency
  rcases Bool.or_eq_true_iff.mp found with inherited | direct
  · exact inherited_keys hk ha inherited
  · exact (tail_targets hc ha (hn.imp id fun rooted => rooted dep member) direct).1 q List.mem_cons_self

omit [DecidableEq Ty] in
/-- The key sets a path inherits come from an earlier capture of the row or
from a binding of the activation. -/
private theorem pathSelectors_keys [Named] {st : Store} {act : ActId} {prior : String → Option (List Place)}
    (hk : KeysClosed a st) (ha : Le act a) (hp : ∀ r ks, prior r = some ks → Keys a ks)
    (p : RPlace Ty) : Keys a (pathSelectors st act prior p) := by
  have bound : ∀ y, Keys a (((st.root? (.binding act y)).map Held.selectors).getD []) := by
    intro y
    cases hg : st.root? (.binding act y) with
    | none => intro q hq; simp at hq
    | some v => exact hk _ _ (ov_root?_mem hg) ha
  unfold pathSelectors
  split
  · split
    · first
      | exact hp _ _ ‹prior _ = some _›
      | (rename_i keys hkeys; exact hp _ _ hkeys)
    · exact bound _
  · exact bound _
  · intro q hq
    simp at hq

private theorem lookup_mem {β : Type} {xs : List (String × β)} {k : String} {v : β}
    (h : xs.lookup k = some v) : ∃ k', (k', v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    obtain ⟨k', w⟩ := x
    simp only [List.lookup] at h
    split at h
    · cases h
      exact ⟨k', List.mem_cons_self⟩
    · obtain ⟨k'', hm⟩ := ih h
      exact ⟨k'', List.mem_cons_of_mem _ hm⟩

/-- A formation in a closed store, after earlier bindings whose selections
are bounded, selects places at most as new as the activation. -/
private theorem resolve_selected [Named] {c : Ctx Ty} {now : Store} {act : ActId}
    {refs : List (String × Option Sel)} (h : Closed a now) (ha : Le act a)
    (hr : ∀ y ∈ refs, Selected a y.2) (p : RPlace Ty) :
    Selected a (resolveFormation c val now act refs p) := by
  have one : ∀ (o : Option Sel) (k : StepR Ty), Selected a o →
      Selected a (o.bind fun sel => formationStep c.tc val now sel k) := by
    intro o k ho
    cases o with
    | none => trivial
    | some sel =>
      show Selected a (formationStep c.tc val now sel k)
      unfold formationStep
      split
      · exact h.step (tc := c.tc) (val := val) ho k
      · trivial
  have fold : ∀ (steps : List (StepR Ty)) (o : Option Sel), Selected a o →
      Selected a (steps.foldl (fun acc s => acc.bind fun sel => formationStep c.tc val now sel s) o) :=
    fun steps o ho => Joins.fold_inv (Selected a) ho (fun y hy k _ => one y k hy)
  have look : ∀ (q : String) (sel : Option Sel), refs.lookup q = some sel → Selected a sel := by
    intro q sel he
    obtain ⟨_, hk⟩ := lookup_mem he
    exact hr _ hk
  have bound : ∀ q, Selected a ((now.root? (.binding act q)).bind Held.sel?) := by
    intro q
    cases hg : now.root? (.binding act q) with
    | none => trivial
    | some v => exact h _ _ (ov_root?_mem hg) ha
  unfold resolveFormation resolvePlaceWith
  try dsimp only
  split
  · split
    · apply fold
      split
      · rename_i sel he
        exact look _ _ he
      · exact bound _
    · exact fold _ _ (h.root ha _)
  · exact fold _ _ (h.root ha _)

/-- The selection a record gives is the record's targets and base. -/
private theorem recordSel_targets [Named] {ts : List Place} {base : Option RunBase} {sel : Sel}
    (h : recordSel ts base = some sel) (hs : Selected a (some sel)) : Targets a ts base := by
  cases base with
  | some b =>
    simp only [recordSel, Option.some.injEq] at h
    subst h
    exact ⟨hs.2, fun b' hb => by cases hb; exact hs.1⟩
  | none =>
    rcases ts with _ | ⟨q, _ | ⟨q2, rest⟩⟩
    · simp [recordSel] at h
    · simp only [recordSel, Option.some.injEq] at h
      subst h
      exact ⟨fun q' hq => by rw [List.mem_singleton.mp hq]; exact hs, fun _ hb => by cases hb⟩
    · simp [recordSel] at h

omit [DecidableEq Ty] in
/-- An atomic statement's binding holds a reference to an object's state. -/
private theorem atomic_targets [Named] {act : ActId} {evs : List (Ev Ty)} {r : Root} {ts : List Place}
    {base : RefSupport} {x : String} (named : ∀ o, ts = [⟨.state o, []⟩] → Named.admits o)
    (h : atomicBindMatches act evs r ts base = true) :
    Limits act x ts base := by
  unfold atomicBindMatches at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨_, hb⟩, ht⟩ := h
    have plain : base = ⟨none, []⟩ := beq_iff_eq.mp hb
    subst plain
    rcases ts with _ | ⟨⟨root, path⟩, _ | ⟨q2, rest⟩⟩
    · simp at ht
    · cases root <;> cases path <;> try cases ht
      exact ⟨⟨fun q hq => by rw [List.mem_singleton.mp hq]; exact named _ rfl, by simp⟩,
        fun q hq => by simp at hq, fun _ => ⟨rfl, rfl⟩⟩
    · simp at ht
  · cases h

/-- Every selection the captures of a node's prefix hold is bounded, where
each snapshot they read, up to their access count, is closed. -/
private theorem formed_selected [Named] {c : Ctx Ty} {act : ActId} {s0 : CaptureState Ty}
    {snap : Option Store} {e : Ev Ty} {x : String} {now : Store} {sel : Sel}
    {reads : List (Nat × Place)} (ha : Le act a) (hs : ∀ y ∈ s0.refs, Selected a y.2)
    (closed : ∀ n, snap = some n → Closed a n)
    (hf : captureSelection c val act s0 snap e x = some (now, sel, reads)) : Selected a (some sel) := by
  unfold captureSelection at hf
  obtain ⟨n1, hb, hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨p, _, hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨sel', hr', hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨rs, _, hf⟩ := Option.bind_eq_some_iff.mp hf
  have same : (n1, sel', rs) = (now, sel, reads) := Option.some.inj hf
  cases same
  rw [← hr']
  exact resolve_selected (closed _ hb) ha hs p

private theorem captures_selected [Named] {c : Ctx Ty} {act : ActId} {before : Nat → Option Store}
    (ha : Le act a) :
    ∀ (evs : List (Ev Ty)) (s0 : CaptureState Ty), (∀ y ∈ s0.refs, Selected a y.2) →
      (∀ k now, k ≤ (evs.foldl (captureEvent c val act before) s0).accesses → before k = some now →
        Closed a now) →
      ∀ y ∈ (evs.foldl (captureEvent c val act before) s0).refs, Selected a y.2 := by
  intro evs
  induction evs with
  | nil => intro s0 hs _; exact hs
  | cons e evs ih =>
    intro s0 hs hk
    refine ih (captureEvent c val act before s0 e) ?_ hk
    have mono : (captureEvent c val act before s0 e).accesses ≤
        (evs.foldl (captureEvent c val act before) (captureEvent c val act before s0 e)).accesses := by
      obtain ⟨_, hacc, _⟩ := captureFold_positions c val act before (captureEvent c val act before s0 e) evs
      rw [hacc]
      exact Nat.le_add_right _ _
    have here : s0.accesses ≤ (captureEvent c val act before s0 e).accesses := by
      simp only [captureEvent]
      omega
    intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
      refine Selected.map (fun r hr => ?_)
      obtain ⟨now, sel, reads⟩ := r
      refine formed_selected ha hs (fun n hn => ?_) hr
      split at hn
      · cases hn
      · exact hk _ _ (Nat.le_trans here mono) hn
    · exact hs _ (List.mem_map_of_mem hb)

/-- The key sets a capture records: those its path inherits and, for an
entries reference, the selecting set resolved in the same snapshot. -/
private theorem captureSelectors_keys [Named] {c : Ctx Ty} {act : ActId} {s0 : CaptureState Ty}
    {snap : Option Store} {e : Ev Ty} {x : String} (ha : Le act a)
    (hs : ∀ y ∈ s0.refs, Selected a y.2) (hr : ∀ b ∈ s0.rev, Keys a b.selectors)
    (closed : ∀ n, snap = some n → Closed a n ∧ KeysClosed a n) :
    Keys a (captureSelectors c val act s0 snap e x) := by
  have prior : ∀ r ks, ((s0.rev.find? (·.name == r)).map (·.selectors)) = some ks → Keys a ks := by
    intro r ks h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hr b (List.mem_of_find?_eq_some hb)
  cases snap with
  | none =>
    intro q hq
    simp [captureSelectors] at hq
  | some now =>
    obtain ⟨cl, kc⟩ := closed now rfl
    have inh := pathSelectors_keys (Ty := Ty) (st := now) (act := act) kc ha prior
    cases hp : e.formedPlace c x with
    | none =>
      intro q hq
      simp [captureSelectors, hp] at hq
    | some p =>
      simp only [captureSelectors, hp]
      split
      · split
        · rename_i q' heq
          intro q hq
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with (hq | hq) | hq
          · exact inh _ q hq
          · exact inh _ q hq
          · rw [hq]
            show Selected a (some (Sel.one q'))
            rw [← heq]
            exact resolve_selected cl ha hs _
        · intro q hq
          simp at hq
      · exact inh _

private theorem captures_keys [Named] {c : Ctx Ty} {act : ActId} {before : Nat → Option Store}
    (ha : Le act a) :
    ∀ (evs : List (Ev Ty)) (s0 : CaptureState Ty), (∀ y ∈ s0.refs, Selected a y.2) →
      (∀ b ∈ s0.rev, Keys a b.selectors) →
      (∀ k now, k ≤ (evs.foldl (captureEvent c val act before) s0).accesses → before k = some now →
        Closed a now ∧ KeysClosed a now) →
      ∀ b ∈ (evs.foldl (captureEvent c val act before) s0).rev, Keys a b.selectors := by
  intro evs
  induction evs with
  | nil => intro s0 _ hr _; exact hr
  | cons e evs ih =>
    intro s0 hs hr hk
    have mono : (captureEvent c val act before s0 e).accesses ≤
        (evs.foldl (captureEvent c val act before) (captureEvent c val act before s0 e)).accesses := by
      obtain ⟨_, hacc, _⟩ := captureFold_positions c val act before (captureEvent c val act before s0 e) evs
      rw [hacc]
      exact Nat.le_add_right _ _
    have here : s0.accesses ≤ (captureEvent c val act before s0 e).accesses := by
      simp only [captureEvent]
      omega
    have hs' : ∀ y ∈ (captureEvent c val act before s0 e).refs, Selected a y.2 :=
      captures_selected (c := c) (before := before) ha [e] s0 hs (fun k now hk' hn => (hk k now (Nat.le_trans hk' mono) hn).1)
    refine ih (captureEvent c val act before s0 e) hs' ?_ hk
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
      refine captureSelectors_keys ha hs hr (fun n hn => ?_)
      split at hn
      · cases hn
      · exact hk _ _ (Nat.le_trans here mono) hn
    · exact hr _ hb

end

/-! ## References installed by a row -/

private theorem Refs.set [Named] {s : Store} (h : Refs s) (r : Root) (w : Option Held)
    (hw : ∀ v, w = some v → ∀ ts, v.targets = some ts → ∃ b x, r = .binding b x ∧ Limits b x ts v.support) :
    Refs (s.setRoot r w) := by
  intro q v hv
  cases w with
  | none => exact h q v (List.mem_filter.mp hv).1
  | some x =>
    rcases List.mem_cons.mp hv with eq | old
    · cases eq
      exact hw _ rfl
    · exact h q v (List.mem_filter.mp old).1

private theorem Refs.put [Named] {s t : Store} (h : Refs s) {p : Place} {w : Option Held}
    (hp : s.put p w = some t)
    (hw : ∀ v, w = some v → ∀ ts, v.targets = some ts → p.path = [] →
      ∃ b x, p.root = .binding b x ∧ Limits b x ts v.support) : Refs t := by
  simp only [Store.put] at hp
  split at hp
  · rename_i he
    cases hp
    exact h.set _ _ fun v hv ts ht => hw v hv ts ht he
  · split at hp
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact h.set _ _ (by simp [Held.targets])
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact h.set _ _ (by simp [Held.targets])
    · cases hp

private theorem Refs.put_plain [Named] {s t : Store} (h : Refs s) {p : Place} {w : Option Held}
    (hp : s.put p w = some t) (hw : ∀ v, w = some v → v.targets = none) : Refs t :=
  h.put hp fun v hv ts ht _ => by rw [hw v hv] at ht; cases ht

private theorem Refs.drop [Named] {s : Store} (h : Refs s) (act : ActId) : Refs (s.dropActivation act) :=
  fun r v hv ts ht => h r v (List.mem_filter.mp hv).1 ts ht

private theorem Refs.bind [Named] {s : Store} (h : Refs s) (a : ActId) (args : List (String × Held))
    (ha : ∀ z ∈ args, ∀ ts, z.2.targets = some ts → Limits a z.1 ts z.2.support) :
    Refs (bindArgs s a args) := by
  unfold bindArgs
  apply Joins.fold_inv Refs
  · exact fun r v hv => h r v hv
  · rintro u hu ⟨x, v⟩ hx
    apply hu.set
    intro y eq ts ht
    have := Option.some.inj eq
    subst y
    exact ⟨a, x, rfl, ha (x, v) hx ts ht⟩

/-- One instruction keeps `Refs` when a claim it makes writes no reference
and each reference it writes to a whole root is in a bounded binding. -/
private theorem advance_refs [Named] {r : StrandReach} {row next : Row P} {s t : Store} {a : Access}
    {added : List RowEvent} (step : RowAdvance r row s a added next t) (h : Refs s)
    (claim : ∀ w, RowEvent.access a (some w) ∈ added → a.claim = true → w.targets = none)
    (bind : ∀ root ts base, RowEvent.refBind root ts base ∈ added →
      ∃ b x, root = .binding b x ∧ Limits b x ts base) : Refs t := by
  cases step with
  | read => exact h
  | consume _ _ _ hp => exact h.put_plain hp (fun _ e => by cases e)
  | @write _ w _ _ _ _ _ _ hp =>
    apply h.put hp
    intro y eqv ts ht path
    cases eqv
    exact bind _ ts w.support (by simp [RowEvent.ofWrite, path, ht])
  | @claim _ _ _ _ _ _ value _ he _ _ _ hp =>
    cases value with
    | none =>
      simp only [Option.some.injEq] at hp
      subst hp
      exact h
    | some w =>
      apply h.put_plain hp
      intro y eqv
      cases eqv
      exact claim _ List.mem_cons_self (by rw [he])

/-- A row keeps `Refs` when every reference a claim of it writes is none
and every record it makes is bounded. -/
private theorem simple_row [Named] {r : StrandReach} {start : Row P} {s0 t : Store} {evs : List RowEvent}
    {ctl : Control P} (ok : execRow r start s0 [] = .ok t evs ctl) (h : Refs s0)
    (claim : ∀ a w, RowEvent.access a (some w) ∈ evs → a.claim = true → w.targets = none)
    (bind : ∀ root ts base, RowEvent.refBind root ts base ∈ evs →
      ∃ b x, root = .binding b x ∧ Limits b x ts base) : Refs t := by
  refine execRow_induction r start s0 t evs ctl ok (fun s _ => Refs s) h ?_
  intro row s acc a added next u _ step rest hs
  obtain ⟨more, ev⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  have inEvents : ∀ e ∈ added, e ∈ evs := fun e he => by
    rw [ev]
    exact List.mem_append_left _ (List.mem_append_right _ he)
  exact advance_refs step hs (fun w hm hc => claim a w (inEvents _ hm) hc)
    (fun root ts base hm => bind root ts base (inEvents _ hm))

section
variable [DecidableEq Ty]

/-- A claim cannot write a reference [SHARE-3]. -/
theorem claims_plain {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {frames : List (Frame P)} {val : Valuation} {st : Store}
    {act : ActId} {before : Nat → Option Store} {st0 : AState Ty} {node : Node Ty} {store : Store}
    {evs : List RowEvent} {ctl : Control P}
    (hx : stepActs c fn prog nodeOf frames val st act before st0 node store evs ctl = true) :
    ∀ acc w, RowEvent.access acc (some w) ∈ evs → acc.claim = true → w.targets = none := by
  intro acc w hm hc
  simp only [stepActs, Bool.and_eq_true] at hx
  have check := List.all_eq_true.mp hx.1.1.1 _ hm
  cases ht : w.targets with
  | none => rfl
  | some ts => simp [hc, ht] at check

/-- In a transfer row there is no call preparing temporaries. Every
reference binding is a copy of a reference read at a non-write access. -/
private theorem copied {c : Ctx Ty} {val : Valuation} {entry store : Store} {act : ActId}
    {st0 : AState Ty} {f n : Nat} {accs : List Access} {r : Root} {ts : List Place}
    {base : RefSupport}
    (hm : transferBindMatches c val entry store act st0 [.transfer f n] accs r ts base = true) :
    ∃ x, r = .binding act x ∧ ∃ acc ∈ accs, acc.kind ≠ .write ∧
      ∃ v, entry.get? acc.place = some v ∧ v.targets = some ts ∧ v.support = base := by
  cases r <;> try contradiction
  case binding b x =>
    simp only [transferBindMatches, tailCallArgs, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨rfl, _, hc⟩ := hm
    obtain ⟨acc, hacc, hw⟩ := List.any_eq_true.mp hc
    obtain ⟨kind, hv⟩ := Bool.and_eq_true_iff.mp hw
    have ne : acc.kind ≠ .write := by simpa using kind
    cases hg : entry.get? acc.place with
    | none => simp [hg] at hv
    | some v =>
      simp only [hg, Bool.and_eq_true, beq_iff_eq] at hv
      exact ⟨x, rfl, acc, hacc, ne, v, hg, hv.1, hv.2⟩

omit [DecidableEq Ty] in
/-- An access of a step is at a place one of its node's locations selects. -/
private theorem matched_static {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId}
    {dests : List Place} :
    ∀ {accs : List Access} {statics : List (SAccess Ty)} {before : Nat → Option Store},
      accessesMatch tc val entry before act dests accs statics = true → ∀ acc ∈ accs,
        ∃ sa ∈ statics, ∃ now, accessMatches tc val entry now act dests acc sa = true := by
  intro accs
  induction accs with
  | nil => intro _ _ _ acc hm; cases hm
  | cons x xs ih =>
    intro statics before h acc hm
    cases statics with
    | nil => simp [accessesMatch] at h
    | cons y ys =>
      simp only [accessesMatch, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨now, _, hn⟩ := any_witness h.1
        exact ⟨y, List.mem_cons_self, now, hn⟩
      · obtain ⟨sa, hs, now, hn⟩ := ih h.2 acc hm
        exact ⟨sa, List.mem_cons_of_mem _ hs, now, hn⟩

/-- Only consumption of a prepared argument can supply a copy. -/
private theorem transfer_source {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {dests : List Place} {c : Ctx Ty} {st0 : AState Ty} {f n : Nat} {sa : SAccess Ty} {acc : Access}
    (hs : sa ∈ nodeAccesses kw c st0 [Ev.transfer f n])
    (hm : accessMatches tc val entry now act dests acc sa = true) (read : acc.kind ≠ .write) :
    ∃ i, acc.place = Place.binding act (tempName "arg" i) := by
  simp only [accessMatches, Bool.and_eq_true] at hm
  have kind : acc.kind = sa.kind := beq_iff_eq.mp hm.1.1.1
  simp only [nodeAccesses, nodeAccessesFrom, List.append_nil, evAccesses, List.mem_flatMap] at hs
  obtain ⟨i, _, hs⟩ := hs
  rcases List.mem_cons.mp hs with rfl | hs
  · refine ⟨i, ?_⟩
    obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp hm.2
    rw [List.mem_singleton.mp hl] at hc
    simpa [bindingLoc, concretizesB, concretize, rootSel, Sel.places] using
      (Bool.and_eq_true_iff.mp hc).1
  · split at hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first
      | (rcases hs with rfl | rfl <;> exact (read kind).elim)
      | (subst sa; exact (read kind).elim)

private theorem transfer_captures {c : Ctx Ty} {val : Valuation} {act : ActId}
    {before : Nat → Option Store} {st0 : AState Ty} (f n : Nat) :
    nodeCaptures c val act before st0 [Ev.transfer f n] = [] := by
  first
    | rfl
    | simp [nodeCaptures, capturesThrough, captureEvent, Ev.boundRefs]

/-- What a preparation of an argument for a self call binds is bounded: its
locations are rooted at reference parameters, whose entry copies are. -/
private theorem tail_bounded [Named] [Code C P] (d : RowWhole C P Ty) (h : Refs d.m.store) {r : Root}
    {ts : List Place} {support : RefSupport}
    (record : transferBindMatches d.context (d.R.val d.m d.f) d.m.store d.store d.f.act d.input
      d.node.evs (RowEvent.accesses d.events) r ts support = true) :
    ∃ b x, r = .binding b x ∧ Limits b x ts support := by
  obtain ⟨k, _, _, hr, _, outside, baseOut, keysOut, ⟨l, rooted, hl⟩, sa, p, params, sels⟩ :=
    RowPrefixReferencesProof.tail_record d.toRowRun (h.passed d.f.act) record
  exact ⟨d.f.act, tempName "arg" k, hr, tail_targets (h.closed d.f.act) (Le.refl _) (.inr rooted) hl,
    argSelectors_keys (h.closed d.f.act) (h.keys d.f.act) (Le.refl _) (.inr params) sels,
    fun _ => ⟨outside, places_outside baseOut keysOut⟩⟩

/-- The control of an atomic statement's beginning names the object whose
state the binder refers to. -/
private theorem begun_state {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {store : Store} {act : ActId}
    {ctl : Control P} (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    {x : String} {q : RPlace Ty} {g : List (RPlace Ty)}
    (last : evs.getLast? = some (.atomicBegin x q g)) :
    ∃ o hd n, ctl = .atomicBegin o hd n ∧
      store.root? (.binding act x) = some (.ref ⟨.state o, []⟩) := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  cases ctl
  case atomicBegin o hd n =>
    simp only [last, Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨o, hd, n, rfl, hc.2.1.1⟩
  case create k w v dest n =>
    cases k <;> simp [last] at hc
  all_goals simp [last, Ev.goesOn, Ev.endsStep] at hc

/-- The row that begins an atomic statement installs one reference, to the
state of the object it begins on, and the store it leaves holds that one. A
record of another root is bounded. -/
private theorem beginRefs [Named] [Code C P] (d : RowWhole C P Ty) (h : Refs d.m.store) {x : String}
    {q : RPlace Ty} {g : List (RPlace Ty)} (last : d.node.evs.getLast? = some (.atomicBegin x q g))
    (named : ∀ o hd n, d.ctl = .atomicBegin o hd n → Named.admits o) :
    Refs d.store ∧ ∀ r ts base, RowEvent.refBind r ts base ∈ d.events →
      (∃ b y, r = .binding b y ∧ Limits b y ts base) ∨
        ∃ o hd n, d.ctl = .atomicBegin o hd n ∧ d.store.root? r = some (.ref ⟨.state o, []⟩) := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨o, hd, n, ctl, state⟩ := begun_state acts.2 last
  have clean : (d.store.roots.map Prod.fst).Nodup :=
    (Reachability.Clean.row _ (Reachability.reached d.runs.2.2.1).1 d.result).1
  have only : d.node.evs = [.atomicBegin x q g] := by
    have alone : d.node.evs.any Ev.standsAlone = true :=
      List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? last, rfl⟩
    have formed := d.toRowRun.binding_formed
    simp only [nodeFormed, Bool.and_eq_true, alone, Bool.not_true, Bool.false_or, beq_iff_eq] at formed
    obtain ⟨ev, one⟩ := List.length_eq_one_iff.mp formed.1.1.2
    have eq : ev = .atomicBegin x q g := by simpa [one] using last
    rw [one, eq]
  have made : ∀ (w : RowAccess d.toRowRun) {r : Root} {ts : List Place} {base : RefSupport},
      RowEvent.refBind r ts base ∈ w.added → (∃ b y, r = .binding b y ∧ Limits b y ts base) ∨
        (r = .binding d.f.act x ∧ atomicBindMatches d.f.act d.node.evs r ts base = true) := by
    intro w r ts base record
    rcases d.source_records.2 w _ _ _ record with tr | atm | ⟨pre, e, post, i, name, events, binder, _, _⟩
    · exact .inl (tail_bounded d h tr)
    · obtain ⟨y, p, guards, last', hr⟩ := atomicBindMatches_root atm
      obtain ⟨rfl, _⟩ := Ev.atomicBegin.inj (Option.some.inj (last'.symm.trans last))
      exact .inr ⟨hr, atm⟩
    · have mem : e ∈ d.node.evs := by rw [events]; simp
      rw [only] at mem
      cases List.mem_singleton.mp mem
      simp [Ev.boundRefs] at binder
  refine And.symm ⟨fun r ts base mem => ?_, ?_⟩
  · have reach : ∀ e ∈ d.events, ∃ w : RowAccess d.toRowRun, e ∈ w.added := by
      refine execRow_induction d.st.reach d.start d.m.store d.store d.events d.ctl d.result
        (fun _ acc => ∀ e ∈ acc, ∃ w : RowAccess d.toRowRun, e ∈ w.added)
        (fun _ none_ => absurd none_ List.not_mem_nil) ?_
      intro row s acc z added next t path step rest ih e mem
      rcases List.mem_append.mp mem with mem | mem
      · exact ih e mem
      · exact ⟨⟨row, s, acc, z, added, next, t, path, step, rest⟩, mem⟩
    obtain ⟨w, record⟩ := reach _ mem
    rcases made w record with bounded | ⟨rfl, _⟩
    · exact .inl bounded
    · exact .inr ⟨o, hd, n, ctl, state⟩
  intro r v hv ts ht
  have origin : d.m.store.root? r = some v ∨
      ∃ w : RowAccess d.toRowRun, RowEvent.refBind r ts v.support ∈ w.added := by
    refine execRow_induction d.st.reach d.start d.m.store d.store d.events d.ctl d.result
      (fun s _ => s.root? r = some v → d.m.store.root? r = some v ∨
        ∃ w : RowAccess d.toRowRun, RowEvent.refBind r ts v.support ∈ w.added) (fun old => .inl old) ?_
      (Store.root?_of_mem clean hv)
    intro row s acc z added next t path step rest ih look
    obtain ⟨_, events⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
    have claims k value (mem : RowEvent.access k value ∈ added) (claim : k.claim = true) :
        (value.bind Held.targets).isNone = true := by
      refine d.toRowRun.claims k value ?_ claim
      rw [events]
      exact List.mem_append_left _ (List.mem_append_right acc mem)
    rcases step.reference_origin claims look ht with prior | record
    · exact ih prior
    · exact .inr ⟨⟨row, s, acc, z, added, next, t, path, step, rest⟩, record⟩
  rcases origin with old | ⟨w, record⟩
  · exact h r v (ov_root?_mem old) ts ht
  rcases made w record with bounded | ⟨hr, atm⟩
  · exact bounded
  · refine ⟨d.f.act, _, hr, atomic_targets (fun o' eq => ?_) atm⟩
    have look := Store.root?_of_mem clean hv
    rw [hr, state] at look
    cases look
    cases ht
    cases eq
    exact named _ _ _ ctl

/-- The row of an ordinary node that begins no atomic statement: each reference
it writes and records was formed in a snapshot of the row before the write, which is closed by induction on the
number of accesses (`RowRun.source_records`). -/
private theorem runRefs [Named] [Code C P] (d : RowWhole C P Ty) (h : Refs d.m.store)
    (quiet : ∀ x q g, d.node.evs.getLast? ≠ some (.atomicBegin x q g)) : Refs d.store ∧ RecordsIn d.events := by
  have records := d.source_records
  have claims := claims_plain d.stepChecks.1
  suffices key : (∀ k s', k ≤ (RowEvent.accesses d.events).length → d.snapshot k = some s' → Refs s') ∧
      Refs d.store ∧ RecordsIn d.events from key.2
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun s acc => (∀ k s', k ≤ (RowEvent.accesses acc).length → d.snapshot k = some s' → Refs s') ∧
      Refs s ∧ RecordsIn acc) ⟨?_, h, fun _ _ _ none_ => absurd none_ List.not_mem_nil⟩ ?_
  · intro k s' hk hs
    have k0 : k = 0 := by simpa [RowEvent.accesses] using hk
    subst k0
    simp [RowRun.snapshot, Row.storeBefore] at hs
    subst hs
    exact h
  · intro row s acc a added next t path step rest q
    let x : RowAccess d.toRowRun := ⟨row, s, acc, a, added, next, t, path, step, rest⟩
    obtain ⟨more, ev⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
    have inEvents : ∀ e ∈ added, e ∈ d.events := fun e he => by
      rw [ev]
      exact List.mem_append_left _ (List.mem_append_right _ he)
    have count : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc).length + 1 := by
      have one := step.one_access
      unfold RowEvent.accesses at one ⊢
      rw [List.filterMap_append, one, List.length_append, List.length_singleton]
    have new : ∀ root ts base, RowEvent.refBind root ts base ∈ added →
        ∃ b x, root = .binding b x ∧ Limits b x ts base := by
      intro root ts base hm
      rcases records.2 x root ts base hm with tr | atm | ⟨pre, e, post, i, name, events, binder, hr, src⟩
      · exact tail_bounded d h tr
      · obtain ⟨_, _, _, last, _⟩ := atomicBindMatches_root atm
        exact absurd last (quiet _ _ _)
      · have written := d.source_name_written (x := name)
          (List.mem_flatMap.mpr ⟨e, by simp [events], List.mem_of_getElem? binder⟩)
        obtain ⟨entry, arg⟩ := RowPrefixReferencesProof.name_not_special written
        obtain ⟨le, hpos, _, s0, sel, reads, hsnap, hcap, hrec, hsel⟩ := src
        have hle' : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length := by omega
        have hle : (d.captures pre).accesses ≤ (RowEvent.accesses acc).length := hle'
        have caps := captures_selected (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
          (before := d.snapshot) (Le.refl d.f.act) pre ⟨d.input, 0, 0, []⟩
          (fun _ hy => by simp [CaptureState.refs] at hy)
          (fun k now hk hn => (q.1 k now (Nat.le_trans hk hle) hn).closed d.f.act)
        have keyCaps := captures_keys (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
          (before := d.snapshot) (Le.refl d.f.act) pre ⟨d.input, 0, 0, []⟩
          (fun _ hy => by simp [CaptureState.refs] at hy) (fun _ hb => by simp at hb)
          (fun k now hk hn => ⟨(q.1 k now (Nat.le_trans hk hle) hn).closed d.f.act,
            (q.1 k now (Nat.le_trans hk hle) hn).keys d.f.act⟩)
        have snapRefs := q.1 _ _ hle hsnap
        refine ⟨d.f.act, name, hr, recordSel_targets hrec (formed_selected (Le.refl _) caps
          (fun n hn => by cases hn; exact snapRefs.closed _) hcap), ?_, by simp [entry, arg]⟩
        rw [hsel]
        exact captureSelectors_keys (Le.refl _) caps keyCaps
          (fun n hn => by cases hn; exact ⟨snapRefs.closed _, snapRefs.keys _⟩)
    have ht : Refs t := advance_refs step q.2.1 (fun w hm hc => claims a w (inEvents _ hm) hc) new
    refine ⟨fun k s' hk hs => ?_, ht, fun root ts base hm => (List.mem_append.mp hm).elim (q.2.2 _ _ _) (new _ _ _)⟩
    rw [count] at hk
    rcases Nat.lt_or_eq_of_le hk with lt | eq
    · exact q.1 k s' (Nat.le_of_lt_succ lt) hs
    · have hb : d.snapshot (RowEvent.accesses (acc ++ added)).length = some t :=
        (RowPrefix.step path step).storeBefore
      rw [count, ← eq] at hb
      have same := hs.symm.trans hb
      cases same
      exact ht

/-- A running row installs only references its store admits, and records only
those, or the one to the state of the object it begins on. A self transfer's node
forms none and copies what its argument temporaries held on entry. -/
private theorem rowRecords [Named] [Code C P] {R : Realized C P Ty} {m : Machine P} {sid : StrandId}
    {st : Strand P} {f : Frame P} {t : Store} {evs : List RowEvent} {ctl : Control P}
    {K : Machine P → Prop} (h : R.ReachedWith K m) (run : RunningFrame R.code R.env m sid st f) (refs : Refs m.store)
    (named : ∀ o hd n, ctl = .atomicBegin o hd n → Named.admits o)
    (res : R.result m st f = .ok t evs ctl) :
    Refs t ∧ ∀ r ts base, RowEvent.refBind r ts base ∈ evs → (∃ b x, r = .binding b x ∧ Limits b x ts base) ∨
      ∃ o hd n, ctl = .atomicBegin o hd n ∧ t.root? r = some (.ref ⟨.state o, []⟩) := by
  obtain ⟨fn, j, hn, hz⟩ := realizes_at h.1 run
  have res' := res
  unfold Realized.result at res'
  rw [res'] at hz
  obtain ⟨c, st0, node, hat, hx, hl⟩ := stepRealizes_ok hz
  obtain ⟨b, hb, hi, hnd, rfl⟩ := nodeAt?_some hat
  cases htr : node.transfers with
  | false =>
    obtain ⟨_, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hb
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hnd
    let d : RowWhole C P Ty := StepRow.whole
      { R := R, m := m, strand := sid, st := st, f := f, fn := fn, j := j, b := b
        node := node, input := st0, output := _, store := t, events := evs, ctl := ctl
        runs := h.bare, running := run, point := hn, body := hb, atNode := hnd, ordinary := htr
        state := Realized.stateAt_of hb hi
        out := Realized.outAt_of (R := R) hb (pass.atNode lt).after
        result := res }
    by_cases begins : ∃ x q g, d.node.evs.getLast? = some (.atomicBegin x q g)
    · obtain ⟨_, _, _, last⟩ := begins
      exact beginRefs d refs last named
    · obtain ⟨after, records⟩ := runRefs d refs fun x q g last => begins ⟨x, q, g, last⟩
      exact ⟨after, fun _ _ _ mem => .inl (records _ _ _ mem)⟩
  | true =>
    have formed := nodeFormed_of_programFormed h.1.2.1 hat
    have single := SelfTransfer.singleton h.1.2.2.2.1 hb hnd formed htr
    have acts := hx
    simp only [stepActs, Bool.and_eq_true] at acts
    have matched := acts.1.2
    rw [single] at matched
    have recs := (stepLeaves_parts hl).refBindsMatch
    unfold refBindsMatch at recs
    simp only [Bool.and_eq_true] at recs
    have matchRec := recs.2
    rw [single, transfer_captures] at matchRec
    suffices bounded : ∀ root ts base, RowEvent.refBind root ts base ∈ evs →
        ∃ b x, root = .binding b x ∧ Limits b x ts base from
      ⟨simple_row res' refs (claims_plain hx) bounded, fun _ _ _ mem => .inl (bounded _ _ _ mem)⟩
    intro root ts base hm
    rcases matchRefRecords_origin matchRec hm with ⟨_, hb', _⟩ | ht
    · cases hb'
    · rcases Bool.or_eq_true_iff.mp ht with tr | atm
      · obtain ⟨y, hr, acc, hacc, read, v, hg, hv, hbase⟩ := copied tr
        obtain ⟨sa, hsa, now, hmt⟩ := matched_static matched acc hacc
        obtain ⟨i, hi⟩ := transfer_source hsa hmt read
        rw [hi] at hg
        have lookup : m.store.root? (.binding f.act (tempName "arg" i)) = some v := hg
        obtain ⟨a, x, eq, tg, keys, strict⟩ := refs _ _ (ov_root?_mem lookup) ts hv
        obtain ⟨rfl, rfl⟩ := Root.binding.inj eq
        rw [← hbase]
        exact ⟨f.act, y, hr, tg, keys, fun _ => strict (by simp [Creation.argument_name])⟩
      · obtain ⟨_, _, _, last, _⟩ := atomicBindMatches_root atm
        simp at last

/-- A running row installs only references its store admits. -/
private theorem rowRefs [Named] [Code C P] {R : Realized C P Ty} {m : Machine P} {sid : StrandId}
    {st : Strand P} {f : Frame P} {t : Store} {evs : List RowEvent} {ctl : Control P}
    {K : Machine P → Prop} (h : R.ReachedWith K m) (run : RunningFrame R.code R.env m sid st f) (refs : Refs m.store)
    (named : ∀ o hd n, ctl = .atomicBegin o hd n → Named.admits o)
    (res : R.result m st f = .ok t evs ctl) : Refs t := (rowRecords h run refs named res).1

/-! ## What a call or a start passes -/

private theorem copies [Named] {a : ActId} {xs ys : List Held} (len : xs.length = ys.length)
    (same : (xs.zip ys).all (fun (a, b) => a.sameRef b) = true)
    (hs : ∀ y ∈ ys, Bounded a y) : ∀ x ∈ xs, Bounded a x := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at same
      intro z hz
      rcases List.mem_cons.mp hz with hz | tail
      · subst x
        have eq := same.1
        simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at eq
        have hy := hs y List.mem_cons_self
        refine ⟨?_, by rw [eq.1.1.1]; exact hy.2⟩
        cases ht : z.targets with
        | none => simp [ht] at eq
        | some ts =>
          apply (selected_iff ht).mpr
          rw [eq.2]
          exact (selected_iff (eq.1.2.symm.trans ht)).mp hy.1
      · exact ih len same.2 (fun a ha => hs a (List.mem_cons_of_mem _ ha)) z tail

omit [DecidableEq Ty] in
private theorem entries [Named] {a : ActId} {b : Body Ty} {args : List (String × Held)}
    (he : entryArgsMatch b args = true)
    (hf : ∀ v ∈ (args.take b.params.length).map Prod.snd, Bounded a v) :
    ∀ z ∈ args, Bounded a z.2 := by
  simp only [entryArgsMatch, entriesPaired, Bool.and_eq_true, beq_iff_eq] at he
  have tail : ∀ y ∈ (args.drop b.params.length).map Prod.snd, Bounded a y := by
    apply copies he.2.1 he.2.2
    intro y hy
    obtain ⟨⟨p, x, v⟩, hp, hv⟩ := List.mem_filterMap.mp hy
    split at hv
    · cases hv
      exact hf _ (List.mem_map_of_mem (List.of_mem_zip hp).2)
    · cases hv
  intro z hz
  rw [← List.take_append_drop b.params.length args] at hz
  rcases List.mem_append.mp hz with hx | hx
  · exact hf _ (List.mem_map_of_mem hx)
  · exact tail _ (List.mem_map_of_mem hx)

private theorem args_of [Named] {a : ActId} {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId}
    {sa : AState Ty} (post : Closed a store) (keys : KeysClosed a store) (ha : Le act a) :
    ∀ {tys : List Ty} {written : List (Arg Ty)} {vs : List Held},
      argsMatch c val store act sa tys written vs = true → ∀ v ∈ vs, Bounded a v := by
  intro tys
  induction tys with
  | nil =>
    intro written vs hm
    cases written <;> cases vs <;> simp [argsMatch] at hm ⊢
  | cons ty tys ih =>
    intro written vs hm
    cases written with
    | nil => cases hm
    | cons arg rest =>
      cases vs with
      | nil => simp
      | cons v vs =>
        have pair : Bounded a v ∧ argsMatch c val store act sa tys rest vs = true := by
          cases arg with
          | own =>
            cases v <;> simp only [argsMatch, Bool.and_eq_true] at hm
            · exact ⟨Bounded.owned _, hm.2⟩
            · cases hm.1
            · cases hm.1
          | ref p =>
            simp only [argsMatch, Bool.and_eq_true] at hm
            refine ⟨⟨?_, argSelectors_keys post keys ha (.inl post) hm.1.2.2.2⟩, hm.2⟩
            have hl := hm.1.1.1.1.2
            cases ht : v.targets with
            | none => simp [ht] at hl
            | some qs =>
              simp only [ht, List.any_eq_true] at hl
              obtain ⟨l, _, he⟩ := hl
              exact (selected_iff ht).mpr (location_of (post.path ha l.known) (argLoc_parts he).2)
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact pair.1
        · exact ih pair.2 w hw

/-- A start passes the strand it starts only owned values [WAIT-3]. -/
private theorem owned_args {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId}
    {sa : AState Ty} :
    ∀ {tys : List Ty} {ls : List (Leaf Ty)} {vs : List Held},
      argsMatch c val store act sa tys (ls.map Arg.own) vs = true → ∀ v ∈ vs, v.targets = none := by
  intro tys
  induction tys with
  | nil =>
    intro ls vs h
    cases ls <;> cases vs <;> simp [argsMatch] at h ⊢
  | cons t tys ih =>
    intro ls vs h v hv
    cases ls with
    | nil => cases vs <;> simp [argsMatch] at h
    | cons l ls =>
      cases vs with
      | nil => cases hv
      | cons w ws =>
        simp only [List.map_cons, argsMatch, Bool.and_eq_true] at h
        have head : w.targets = none := by
          cases w with
          | owned => rfl
          | _ => simp at h
        rcases List.mem_cons.mp hv with rfl | hv
        · exact head
        · exact ih h.2 v hv

/-- What a step's control passes a new activation: a call's arguments and
the destinations it saves, bounded by the calling activation; the places a
host call names, where its outcome goes and those the host may write, bounded
alike; a start's values, which hold no reference. -/
private def Push [Named] (a : ActId) : Control P → Prop
  | .call _ args dests _ => (∀ z ∈ args, Bounded a z.2) ∧ ∀ d ∈ dests, Before a d.root
  | .host _ _ _ dest writes _ => ∀ q ∈ dest :: writes, Before a q.root
  | .start _ args _ _ _ => ∀ z ∈ args, z.2.targets = none
  | _ => True

omit [DecidableEq Ty] in
/-- A place a host call lets the host write is one an entry of the host
function's row selects of a value the call passes. -/
theorem host_write_target {tc : TypeCells Ty} {cb : Body Ty} {hs : List Held} {y : Place × Option Ty}
    (h : y ∈ hostWriteTargets tc cb hs) : ∃ v ∈ hs, ∃ e ∈ cb.row, y.1 ∈ heldRowPlaces e.path (some v) := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split at h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    cases held : (cb.params.findIdx? (·.1 == e.path.param)).bind (hs[·]?) with
    | none =>
      rw [held, heldRowPlaces_none] at hq
      cases hq
    | some v =>
      rw [held] at hq
      obtain ⟨i, _, at'⟩ := Option.bind_eq_some_iff.mp held
      exact ⟨v, List.mem_of_getElem? at', e, he, hq⟩
  · cases h

omit [DecidableEq Ty] in
private theorem written_of [Named] {a : ActId} {tc : TypeCells Ty} {cb : Body Ty} {hs : List Held}
    {y : Place × Option Ty} (bounded : ∀ v ∈ hs, Bounded a v) (h : y ∈ hostWriteTargets tc cb hs) :
    Before a y.1.root := by
  obtain ⟨v, hv, e, _, hq⟩ := host_write_target h
  obtain ⟨x, hx, eq⟩ := heldRowPlaces_target hq
  rw [eq]
  show Before a x.root
  cases ht : v.targets with
  | none => simp [ht] at hx
  | some ts =>
    rw [ht] at hx
    exact ((selected_iff ht).mp (bounded v hv).1).1 x hx

/-- An update may write through a reference, so its destination is read in
the store after the row. -/
private theorem pushOf [Named] {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent} {store : Store}
    {act : ActId} {ctl : Control P} (post : Closed act store) (keys : KeysClosed act store)
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    (hm : callArgsMatch c prog val store act st0 evs rows ctl = true) : Push act ctl := by
  cases ctl <;> try exact True.intro
  case host name args waits dest writes n =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨_, last⟩ := controlMatches_host hc
      rcases last with ⟨_, _, _, x, _, _, rfl⟩ | ⟨p, _, _, _, _, _, target⟩
      · exact Le.refl act
      · obtain ⟨l, _, hq⟩ := List.any_eq_true.mp target
        exact place_of (post.path (Le.refl act) l.known) (Bool.and_eq_true_iff.mp hq).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, places, _, passed⟩ := HostCalls.host_event hc hm
      rw [places] at hq
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      refine written_of (fun v hv => ?_) hy
      rcases passed v hv with ⟨w, rfl⟩ | ⟨_, _, vs, mem, matched, _⟩
      · exact Bounded.owned _
      · exact args_of post keys (Le.refl act) matched v mem
  case call entry args dests resume =>
    unfold controlMatches at hc
    generalize nodeReleases c st0 evs = z at hc
    obtain ⟨_, _⟩ := z
    have hh := (Bool.and_eq_true_iff.mp hc).2
    split at hh
    · rename_i f as ws d he
      constructor
      · cases hb : prog[f]? with
        | none => simp [callArgsMatch, he, hb] at hm
        | some b =>
          simp only [callArgsMatch, he, paramTys, hb, Option.map_some, Option.getD_some,
            List.length_map, Bool.and_eq_true] at hm
          exact entries hm.2 (args_of post keys (Le.refl act) hm.1)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hh
        rw [hh.1.2]
        intro p hp
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
        exact Le.refl act
    · rename_i p f as ws he
      constructor
      · cases hb : prog[f]? with
        | none => simp [callArgsMatch, he, hb] at hm
        | some b =>
          simp only [callArgsMatch, he, paramTys, hb, Option.map_some, Option.getD_some,
            List.length_map, Bool.and_eq_true] at hm
          apply entries hm.2
          have hu := hm.1.1
          split at hu
          · rename_i ty ts x v rest ht hf
            rw [hf, List.map_cons]
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact Bounded.owned _
            · exact args_of post keys (Le.refl act) (Bool.and_eq_true_iff.mp hu).2 w hw
          · cases hu
      · have hd := (Bool.and_eq_true_iff.mp hh).2
        rcases dests with _ | ⟨q, _ | ⟨q2, rest⟩⟩
        · simp at hd
        · obtain ⟨l, _, hq⟩ := List.any_eq_true.mp hd
          intro d hmem
          rw [List.mem_singleton.mp hmem]
          exact place_of (post.path (Le.refl act) l.known) (Bool.and_eq_true_iff.mp hq).1
        · simp at hd
    · cases hh
  case start entry args dest next walk =>
    unfold controlMatches at hc
    generalize nodeReleases c st0 evs = z at hc
    obtain ⟨_, _⟩ := z
    have hh := (Bool.and_eq_true_iff.mp hc).2
    split at hh
    · rename_i f eargs d he
      simp only [callArgsMatch, he] at hm
      intro z hz
      exact owned_args hm z.2 (List.mem_map_of_mem hz)
    · cases hh

end

/-! ## The frames of one strand -/

/-- Where the activations of a stack decrease, a frame is the first of the
stack with its own. -/
theorem find_frame : ∀ {fs : List (Frame P)}, fs.Pairwise (fun f g => g.act.2 < f.act.2) →
    ∀ g ∈ fs, fs.find? (·.act == g.act) = some g
  | [], _, g, hg => by cases hg
  | x :: xs, order, g, hg => by
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · have lt := first g hg
      have ne : (x.act == g.act) = false := by
        refine beq_false_of_ne fun eq => ?_
        rw [eq] at lt
        exact Nat.lt_irrefl _ lt
      simp only [List.find?_cons, ne]
      exact find_frame order g hg

/-- A binding of a stack's frame has a type where its function declares it to
own a value. -/
theorem own_declared {R : Realized C P Ty} {fs : List (Frame P)} {u : Store} {fn j : Nat}
    (order : fs.Pairwise (fun f g => g.act.2 < f.act.2)) {g : Frame P} (hg : g ∈ fs)
    {x : String} {T : Ty} (typed : R.rootTy fs u (.binding g.act x) = some T) {b : Body Ty}
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) : b.decl? x = some (T, .own) := by
  simp only [Realized.rootTy, stackRootTy, find_frame order g hg, point, Option.bind_some, body] at typed
  split at typed
  · rename_i t decl
    cases typed
    exact decl
  · cases typed

/-- The frames of one strand: each frame's origin is its activation's, the
destinations it saves lie strictly below its activation, and the frames
below it are earlier activations of the same origin. -/
private def Frames [Named] : List (Frame P) → Prop
  | [] => True
  | f :: fs => f.origin = f.act.1 ∧ (∀ d ∈ f.dests, Below f.act d.root) ∧
      (∀ g ∈ fs, g.act.1 = f.act.1 ∧ g.act.2 < f.act.2) ∧ Frames fs

private theorem Frames.order [Named] {fs : List (Frame P)} (h : Frames fs) :
    fs.Pairwise (fun f g => g.act.1 = f.act.1 ∧ g.act.2 < f.act.2) := by
  induction fs with
  | nil => exact .nil
  | cons _ _ ih =>
    obtain ⟨_, _, older, rest⟩ := h
    exact List.pairwise_cons.mpr ⟨older, ih rest⟩

private theorem Frames.origins [Named] {fs : List (Frame P)} (h : Frames fs) : ∀ g ∈ fs, g.origin = g.act.1 := by
  induction fs with
  | nil => intro g hg; cases hg
  | cons x xs ih =>
    intro g hg
    obtain ⟨origin, _, _, rest⟩ := h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact origin
    · exact ih rest g hg

private theorem Frames.dests [Named] {fs : List (Frame P)} (h : Frames fs) :
    ∀ g ∈ fs, ∀ d ∈ g.dests, Below g.act d.root := by
  induction fs with
  | nil => intro g hg; cases hg
  | cons x xs ih =>
    intro g hg
    obtain ⟨_, hd, _, rest⟩ := h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hd
    · exact ih rest g hg

private theorem Refs.outside [Named] {s : Store} (h : Refs s) {a f : ActId} (e : a.1 = f.1) (lt : a.2 < f.2)
    {v : Held} (hv : v ∈ s.activation a) :
    (v.targets.getD []).all (outsideAct f) = true ∧ v.base.toList.all (fun b => outsideAct f b.toPlace) = true := by
  obtain ⟨⟨r, w⟩, mem, eq⟩ := List.mem_filterMap.mp hv
  cases r with
  | binding b x =>
    change (if b == a then some w else none) = some v at eq
    split at eq
    · rename_i be
      have := Option.some.inj eq
      subst v
      have hb : b = a := beq_iff_eq.mp be
      subst hb
      cases ht : w.targets with
      | none =>
        cases w with
        | owned => exact ⟨rfl, rfl⟩
        | _ => cases ht
      | some ts =>
        obtain ⟨c, y, he, tg, _⟩ := h _ _ mem ts ht
        obtain ⟨rfl, rfl⟩ := Root.binding.inj he
        rw [Option.getD_some, List.all_eq_true, List.all_eq_true]
        refine ⟨fun q hq => Below.outside ((tg.1 q hq).below e lt), fun q hq => ?_⟩
        exact Below.outside ((tg.2 q (by simpa [Held.support] using hq)).below e lt)
    · cases eq
  | _ => cases eq

private theorem Frames.ordered [Named] {s : Store} {fs : List (Frame P)} (h : Frames fs) (refs : Refs s) :
    StackOrdered s fs := by
  intro younger g older cut
  have tail : Frames (g :: older) := by
    subst cut
    clear refs
    induction younger with
    | nil => exact h
    | cons x xs ih =>
      rw [List.cons_append, Frames] at h
      exact ih h.2.2.2
  obtain ⟨_, dg, below, rest⟩ := tail
  simp only [olderFramesOutside, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro x hx d hd
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Below.outside (dg d hd)
    · obtain ⟨e, lt⟩ := below x hm
      exact Below.outside ((rest.dests x hm d hd).before.below e lt)
  · intro x hx
    obtain ⟨e, lt⟩ := below x hx
    have ne : x.act ≠ g.act := by
      intro eq
      rw [eq] at lt
      exact Nat.lt_irrefl _ lt
    refine ⟨by simp [ne], fun v hv => ?_⟩
    simpa only [List.all_eq_true] using refs.outside e lt hv

/-- What one strand keeps: the order of its frames, each frame's activation
counted by its origin, a completed context's result holding no reference,
and no frame of the root context below activation `low`. -/
private structure Stack [Named] (low : Nat) (cnt : StrandId → Counts) (x : Strand P) : Prop where
  frames : Frames x.frames
  counted : ∀ g ∈ x.frames, g.act.2 < (cnt g.act.1).acts
  result : ∀ v, x.result = some v → v.targets = none
  floor : ∀ g ∈ x.frames, g.act.1 = [] → low ≤ g.act.2

private theorem Stack.grow [Named] {low : Nat} {cnt cnt' : StrandId → Counts} {x : Strand P} (h : Stack low cnt x)
    (g : ∀ y, (cnt y).acts ≤ (cnt' y).acts) : Stack low cnt' x :=
  ⟨h.frames, fun k hk => Nat.lt_of_lt_of_le (h.counted k hk) (g _), h.result, h.floor⟩

private theorem Stack.congr [Named] {low : Nat} {cnt : StrandId → Counts} {x y : Strand P} (h : Stack low cnt x)
    (hf : y.frames = x.frames) (hr : y.result = x.result) : Stack low cnt y :=
  ⟨by rw [hf]; exact h.frames, fun k hk => h.counted k (by rw [← hf]; exact hk),
    fun v hv => h.result v (by rw [← hr]; exact hv), fun k hk => h.floor k (by rw [← hf]; exact hk)⟩

/-- The running frame moved within its activation. -/
private theorem Stack.top [Named] {low : Nat} {cnt : StrandId → Counts} {x y : Strand P} {f g : Frame P}
    {fs : List (Frame P)} (h : Stack low cnt x) (hx : x.frames = f :: fs) (hy : y.frames = g :: fs)
    (ha : g.act = f.act) (ho : g.origin = f.origin) (hd : g.dests = f.dests)
    (hr : y.result = x.result) : Stack low cnt y := by
  have hf := h.frames
  rw [hx] at hf
  obtain ⟨o, d, below, rest⟩ := hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hy]
    exact ⟨by rw [ho, ha]; exact o, by rw [hd, ha]; exact d, by rw [ha]; exact below, rest⟩
  · intro k hk
    rw [hy] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [ha]
      exact h.counted f (by rw [hx]; exact List.mem_cons_self)
    · exact h.counted k (by rw [hx]; exact List.mem_cons_of_mem _ hk)
  · rw [hr]
    exact h.result
  · intro k hk
    rw [hy] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [ha]
      exact h.floor f (by rw [hx]; exact List.mem_cons_self)
    · exact h.floor k (by rw [hx]; exact List.mem_cons_of_mem _ hk)

private theorem stacks_set [Named] {low : Nat} {cnt : StrandId → Counts} {xs ys : List (Strand P)} {y : Strand P}
    (e : xs = ys) (old : ∀ x ∈ ys, Stack low cnt x) (new : Stack low cnt y) :
    ∀ x ∈ Strands.setL xs y, Stack low cnt x := by
  subst e
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  show Stack low cnt (if z.id == y.id then y else z)
  split
  · exact new
  · exact old z hz

/-- What every machine of a realized run keeps. -/
private def Inv [Named] (low : Nat) (m : Machine P) : Prop :=
  Refs m.store ∧ ∀ x ∈ m.strands, Stack low m.counts x

private theorem inv_start [Named] [Code C P] (c : C)
    (shared : ∀ (i : Nat) x, (Code.entryStart (P := P) c).objects[i]? = some x → x.kind = .shared) :
    Inv (Code.entryStart (P := P) c).act.2 (Machine.start c : Machine P) := by
  refine ⟨?_, ?_⟩
  · intro r v hv ts ht
    obtain ⟨x, rfl, _⟩ := Machine.start_reference hv ht
    have older : ∀ q : Place, q ∈ ts ∨ q ∈ v.support.places →
        Before (Code.entryStart (P := P) c).act q.root ∧
          outsideAct (Code.entryStart (P := P) c).act q = true := by
      intro q hq
      have admits := Machine.start_admits hv ht hq
      cases root : q.root with
      | binding a y =>
        obtain ⟨rfl, mem⟩ := EntryStart.admits_binding admits root
        rw [EntryStart.act_of_caller mem]
        refine ⟨⟨rfl, Nat.zero_le _⟩, ?_⟩
        simp [outsideAct, root]
      | constant y => exact ⟨True.intro, by simp [outsideAct, root]⟩
      | state o => rw [root] at admits; exact admits.elim
      | word o => rw [root] at admits; exact admits.elim
      | frozen o =>
        rw [root] at admits
        obtain ⟨i, y, _, get, kind⟩ := admits
        rw [shared i y get] at kind
        cases kind
    refine ⟨_, x, rfl, ⟨fun q hq => (older q (.inl hq)).1, fun b hb => (older b (.inr ?_)).1⟩,
      fun q hq => (older q (.inr (List.mem_append_right _ hq))).1,
      fun _ => ⟨List.all_eq_true.mpr fun q hq => (older q (.inl hq)).2,
        List.all_eq_true.mpr fun q hq => (older q (.inr hq)).2⟩⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨b, Option.mem_toList.mpr hb, rfl⟩)
  · intro x hx
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hx
    subst hx
    refine ⟨⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h, trivial⟩, ?_,
      fun _ h => by simp at h, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact (Machine.start_acts (EntryStart.act_mem (Code.entryStart c))).2
    · intro g hg _
      simp only [List.mem_singleton] at hg
      subst hg
      exact Nat.le_refl _

/-! ## Steps outside the row -/

private theorem setStrand_store (m : Machine P) (st : Strand P) : (m.setStrand st).store = m.store := rfl

private theorem setCounts_store (m : Machine P) (o : StrandId) (k : Counts) :
    (m.setCounts o k).store = m.store := rfl

private theorem setStrand_counts (m : Machine P) (st : Strand P) (o : StrandId) :
    (m.setStrand st).counts o = m.counts o := rfl

/-- Store changes in the machine controls that cannot install a reference.
Both stack order and the selection at an earlier call survive them. -/
inductive Plain (s : Store) : Store → Prop where
  | refl : Plain s s
  | put_plain {u t : Store} {p : Place} {w : Option Held} :
      Plain s u → u.put p w = some t → (∀ v, w = some v → v.targets = none) → Plain s t
  | drop {u : Store} : Plain s u → (a : ActId) → Plain s (u.dropActivation a)

/-- Store changes that put only values holding no reference, or end an
activation of `over`: those of every machine control but a release, which also
empties the place it takes. -/
inductive Filled (over : List ActId) (s : Store) : Store → Prop where
  | refl : Filled over s s
  | put {u t : Store} {p : Place} {v : Held} :
      Filled over s u → u.put p (some v) = some t → v.targets = none → Filled over s t
  | drop {u : Store} {a : ActId} : Filled over s u → a ∈ over → Filled over s (u.dropActivation a)

theorem Filled.plain {over : List ActId} {s t : Store} (h : Filled over s t) : Plain s t := by
  induction h with
  | refl => exact .refl
  | put _ hp hv ih => exact ih.put_plain hp (fun w e => by cases e; exact hv)
  | drop _ _ ih => exact ih.drop _

private theorem Plain.trans {s t u : Store} (h : Plain s t) (k : Plain t u) : Plain s u := by
  induction k with
  | refl => exact h
  | put_plain _ hp hv ih => exact ih.put_plain hp hv
  | drop _ a ih => exact ih.drop a

private theorem Refs.after [Named] {s t : Store} (h : Refs s) (steps : Plain s t) : Refs t := by
  induction steps with
  | refl => exact h
  | put_plain _ hp hv ih => exact ih.put_plain hp hv
  | drop _ a ih => exact ih.drop a

variable {initial : Store} {over : List ActId}

private theorem Filled.drops {s : Store} (h : Filled over initial s) :
    Filled over initial (over.foldl Store.dropActivation s) :=
  Joins.fold_inv (Filled over initial) h (fun _ hy _ ha => hy.drop ha)

private theorem Filled.lifecycle {m u : Machine P} (h : Filled over initial m.store) {sid : StrandId}
    {holding : List ObjId} {p : Place} {v : Held} (hw : lifecycleWrite m sid holding p v = .ok u)
    (hv : v.targets = none) : Filled over initial u.store := by
  simp only [lifecycleWrite] at hw
  split at hw
  · rename_i t hd hp
    cases hw
    rw [Machine.emit_store]
    exact h.put hp hv
  · cases hw

private theorem Filled.pairs {sid : StrandId} {holding : List ObjId} :
    ∀ {pairs : List (Place × Held)} {m u : Machine P}, (∀ q ∈ pairs, q.2.targets = none) →
      Filled over initial m.store → writePairs m sid holding pairs = .ok u → Filled over initial u.store := by
  intro pairs
  induction pairs with
  | nil =>
    intro m u _ h hw
    simp only [writePairs] at hw
    cases hw
    exact h
  | cons pv rest ih =>
    intro m u hv h hw
    obtain ⟨p, v⟩ := pv
    cases h1 : lifecycleWrite m sid holding p v with
    | error err => simp [writePairs, h1] at hw
    | ok m1 =>
      simp only [writePairs, h1] at hw
      exact ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
        (h.lifecycle h1 (hv (p, v) List.mem_cons_self)) hw

/-- The resume of a strand that waited on the host writes the outcome, which
holds no reference. -/
theorem Filled.resume [Code C P] {c : C} {env : Env} {m u : Machine P} {sid : StrandId} {st : Strand P}
    {e : List Effect} {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (h : Filled over initial m.store) (hend : m.ended = none) (hs : m.strand? sid = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .host k dest writes next produced) {o : StrandId}
    (vals : env.inputs.hostValues o k writes = true)
    (given : produced = none ∨ produced = some (env.inputs.hostOutcome o k))
    (hu : stepStrand c env m sid = .next u e) : Filled over initial u.store := by
  obtain ⟨v, m₁, out, hw, rfl⟩ := HostCalls.resume_step hend hs hc hx hp hm hu
  rcases given with none' | some'
  · rw [none'] at out
    cases out
  · rw [some'] at out
    cases out
    rw [setStrand_store]
    exact Filled.lifecycle (by rw [Machine.emit_store]; exact h) hw (HostCalls.host_pairs (at' := id) vals).1

/-- The host's production of an outcome writes values only. -/
theorem Filled.production [Code C P] {c : C} {env : Env} {m u : Machine P} {sid : StrandId}
    (h : Filled over initial m.store) (step : stepAt c env m (.host sid) = some u)
    (vals : ∀ x k dest writes next, m.strand? sid = some x → x.mode = .host k dest writes next none →
      env.inputs.hostValues x.origin k writes = true) : Filled over initial u.store := by
  obtain ⟨st, k, dest, writes, next, n, _, hs, _, hm, hn, rfl⟩ := Strands.stepAt_host step
  obtain ⟨w, hw, rfl⟩ := HostCalls.produce_step hn
  show Filled over initial w.store
  exact Filled.pairs (HostCalls.host_pairs (vals st k dest writes next hs hm)).2 (by rw [Machine.emit_store]; exact h) hw

/-- The value of an input holds no reference. -/
theorem Filled.input {env : Env} {m1 u : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {accs : List Access} {eff e : List Effect} {dest : Place} {n : P} (h : Filled over initial m1.store)
    (vals : HostCalls.supplied env m1 f.origin (.input dest n))
    (hc : applyControl env m1 st f callers (.input dest n) accs eff = .next u e) : Filled over initial u.store := by
  simp only [applyControl] at hc
  split at hc
  · rename_i m₃ hw
    cases hc
    simp only [setStrand_store, setCounts_store]
    exact h.lifecycle hw vals
  · cases hc

/-- What a call to the host writes in its own step, where it does not wait,
holds no reference. -/
theorem Filled.host {env : Env} {m1 u : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {accs : List Access} {eff e : List Effect} {name : String} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {n : P} (h : Filled over initial m1.store)
    (vals : HostCalls.supplied env m1 f.origin (.host name args waits dest writes n))
    (hc : applyControl env m1 st f callers (.host name args waits dest writes n) accs eff = .next u e) :
    Filled over initial u.store := by
  simp only [applyControl] at hc
  cases waits with
  | true =>
    simp only [↓reduceIte] at hc
    split at hc
    · cases hc
    · cases hc
      simp only [setStrand_store, Machine.emit_store, setCounts_store]
      exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    split at hc
    · cases hc
    · rename_i m₃ hw
      split at hc
      · rename_i m₄ hw'
        cases hc
        simp only [setStrand_store]
        exact Filled.lifecycle (Filled.pairs (HostCalls.host_pairs vals).2
          (by simp only [Machine.emit_store, setCounts_store]; exact h) hw) hw' (HostCalls.host_pairs
    (at' := id) vals).1
      · cases hc

theorem Plain.resume [Code C P] {c : C} {env : Env} {m u : Machine P} {sid : StrandId} {st : Strand P}
    {e : List Effect} {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (h : Plain initial m.store) (hend : m.ended = none) (hs : m.strand? sid = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .host k dest writes next produced) {o : StrandId}
    (vals : env.inputs.hostValues o k writes = true)
    (given : produced = none ∨ produced = some (env.inputs.hostOutcome o k))
    (hu : stepStrand c env m sid = .next u e) : Plain initial u.store :=
  h.trans (Filled.resume (over := []) .refl hend hs hc hx hp hm vals given hu).plain

theorem Plain.production [Code C P] {c : C} {env : Env} {m u : Machine P} {sid : StrandId}
    (h : Plain initial m.store) (step : stepAt c env m (.host sid) = some u)
    (vals : ∀ x k dest writes next, m.strand? sid = some x → x.mode = .host k dest writes next none →
      env.inputs.hostValues x.origin k writes = true) : Plain initial u.store :=
  h.trans (Filled.production (over := []) .refl step vals).plain

theorem Plain.input {env : Env} {m1 u : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {accs : List Access} {eff e : List Effect} {dest : Place} {n : P} (h : Plain initial m1.store)
    (vals : HostCalls.supplied env m1 f.origin (.input dest n))
    (hc : applyControl env m1 st f callers (.input dest n) accs eff = .next u e) : Plain initial u.store :=
  h.trans (Filled.input (over := []) .refl vals hc).plain

theorem Plain.host {env : Env} {m1 u : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {accs : List Access} {eff e : List Effect} {name : String} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {n : P} (h : Plain initial m1.store)
    (vals : HostCalls.supplied env m1 f.origin (.host name args waits dest writes n))
    (hc : applyControl env m1 st f callers (.host name args waits dest writes n) accs eff = .next u e) :
    Plain initial u.store :=
  h.trans (Filled.host (over := []) .refl vals hc).plain

/-- The end of the execution writes no place. -/
theorem end_store {env : Env} {m1 u : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {accs : List Access} {eff e : List Effect} {name : String} {args : List Owned} {status : Held} {dest : Option Place}
    (hc : applyControl env m1 st f callers (.endExecution name args status dest) accs eff = .next u e) :
    u.store = m1.store := by
  simp only [applyControl] at hc
  split at hc
  · cases hc
  · cases hc
    simp only [setCounts_store, Machine.emit_store]

private theorem owned_pairs {xs : List Place} {ys : List Owned} :
    ∀ q ∈ xs.zip (ys.map Held.owned), q.2.targets = none := by
  intro q hq
  obtain ⟨_, hy⟩ := List.of_mem_zip hq
  obtain ⟨y, _, hy⟩ := List.mem_map.mp hy
  rw [← hy]
  rfl

theorem Filled.share {m u : Machine P} (h : Filled over initial m.store) {sid : StrandId} {holding : List ObjId}
    {o : ObjId} {p : Place} (ok : Kernel.share m sid holding o p = .ok u) : Filled over initial u.store := by
  simp only [Kernel.share] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | exact Filled.lifecycle (by rw [Machine.emit_store]; exact h) ok rfl

theorem Plain.share {m u : Machine P} (h : Plain initial m.store) {sid : StrandId} {holding : List ObjId}
    {o : ObjId} {p : Place} (ok : Kernel.share m sid holding o p = .ok u) : Plain initial u.store :=
  h.trans (Filled.share (over := []) .refl ok).plain

private theorem endHandle_store {m u : Machine P} {sid : StrandId} {o : ObjId} {r : Option Place}
    {pend : List Pending} (h : endHandle m sid o r = .ok (u, pend)) : u.store = m.store := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact Machine.emit_store _ _ _)

theorem complete_store {sid : StrandId} (os : List ObjId) :
    ∀ {m u : Machine P} {ps : List Pending}, completeStatement m sid os = .ok (u, ps) →
      u.store = m.store := by
  induction os with
  | nil =>
    intro m u ps ok
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.1]
  | cons o os ih =>
    intro m u ps ok
    cases h1 : endHandle (m.emit sid [.atomicEnd o]) sid o none with
    | error e => simp [completeStatement, h1] at ok
    | ok r1 =>
      obtain ⟨m1, p⟩ := r1
      cases h2 : completeStatement m1 sid os with
      | error e => simp [completeStatement, h1, h2] at ok
      | ok r2 =>
        obtain ⟨m2, q⟩ := r2
        simp only [completeStatement, h1, h2, Except.ok.injEq, Prod.mk.injEq] at ok
        rw [← ok.1, ih h2, endHandle_store h1, Machine.emit_store]

theorem begin_store {m u : Machine P} {sid : StrandId} {o : ObjId}
    (ok : beginStatement m sid o = .ok u) : u.store = m.store := by
  simp only [beginStatement] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; rw [Machine.emit_store] <;> rfl)

theorem begins_store {m u : Machine P} {sid : StrandId} {os : List ObjId}
    (ok : beginStatements m sid os = .ok u) : u.store = m.store :=
  beginStatements_keeps (R := fun x => x.store = m.store) (fun _ kept one => (begin_store one).trans kept) rfl ok

/-- A release empties the place it takes and writes nothing else. -/
theorem release_put {m u : Machine P} {pend : List Pending} {p : Place} {walk : Owned → List ObjId}
    {sid : StrandId} (hr : Kernel.release walk m sid p = .ok (u, pend)) :
    m.store.put p none = some u.store := by
  unfold Kernel.release at hr
  split at hr
  · rename_i v t hg hp
    repeat' split at hr
    all_goals first
      | (rw [RootsExist.handles hr]; simp only [Machine.emit_store]; exact hp)
      | (cases hr; rw [Machine.emit_store]; exact hp)
  · cases hr

theorem Plain.release {m u : Machine P} {pend : List Pending} {p : Place}
    {walk : Owned → List ObjId} {sid : StrandId}
    (h : Plain initial m.store) (hr : Kernel.release walk m sid p = .ok (u, pend)) : Plain initial u.store :=
  h.put_plain (release_put hr) (fun _ e => by cases e)

/-- An object's root is not a binding, so even a close moving the entire
state into a receiver cannot install a reference. -/
private theorem Refs.object [Named] {s : Store} (h : Refs s) {k : ObjKind} {o : ObjId} {v : Held}
    (hg : s.get? ⟨k.root o, []⟩ = some v) : v.targets = none := by
  cases ht : v.targets with
  | none => rfl
  | some ts =>
    obtain ⟨_, _, eq, _⟩ := h _ _ (ov_root?_mem (r := k.root o) hg) ts ht
    cases k <;> cases eq

private theorem Refs.life [Named] {m u : Machine P} {pend : List Pending} {o : ObjId} {recv : Option Place}
    {sid : StrandId} (h : Refs m.store) (he : endOfLife m sid o recv = .ok (u, pend)) :
    Plain m.store u.store := by
  simp only [endOfLife, Machine.emit_store, Machine.setObj] at he
  split at he
  · cases he
  · split at he
    · cases he
    · split at he
      · split at he
        · cases he
          rw [Machine.emit_store]
          exact .refl
        · cases he
      · split at he
        · cases he
        · split at he
          · cases he
          · rename_i v hv
            split at he
            · cases he
            · rename_i hp
              cases he
              rw [Machine.emit_store]
              refine Plain.put_plain ?_ hp (fun _ e => by cases e; exact h.object hv)
              exact .put_plain .refl (Store.put_root _ _ none) (fun _ e => by cases e)

private theorem Filled.joined {sid : StrandId} {r : StrandReach} (ids : List StrandId) :
    ∀ {m u : Machine P}, (∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none) →
      Filled over initial m.store → joinResults m sid r ids = .ok u → Filled over initial u.store := by
  induction ids with
  | nil =>
    intro m u _ h hj
    simp only [joinResults] at hj
    cases hj
    exact h
  | cons i ids ih =>
    intro m u hres h hj
    simp only [joinResults] at hj
    cases hx : m.strand? i with
    | none =>
      simp only [hx] at hj
      exact ih hres h hj
    | some x =>
      simp only [hx] at hj
      cases hd : x.resultTo with
      | none =>
        simp only [hd] at hj
        exact ih hres h hj
      | some d =>
        cases hv : x.result with
        | none => (simp only [hd, hv] at hj) <;> cases hj
        | some v =>
          simp only [hd, hv] at hj
          cases h₃ : lifecycleWrite m sid r.writeHolding (d.redirectBy r.redirect) v with
          | error err => (simp only [h₃] at hj) <;> cases hj
          | ok m₃ =>
            simp only [h₃] at hj
            have xm : x ∈ m.strands := List.mem_of_find?_eq_some hx
            refine ih ?_ (h.lifecycle h₃ (hres x xm v hv)) hj
            rw [lifecycleWrite_strands h₃]
            exact hres

/-- A join writes each joined context's result, which holds no reference,
and drops the joined contexts' first activations. -/
theorem joining_filled [Code C P] {c : C} {env : Env} {m u : Machine P} {sid : StrandId}
    {st : Strand P} {e : List Effect} {ids : List StrandId} {next : P}
    (hend : m.ended = none) (hs : m.strand? sid = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .joining ids [] next)
    (results : ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none)
    (h : stepStrand c env m sid = .next u e) : Filled (ids.map fun i => (i, 0)) m.store u.store := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    split at h
    · rename_i m₄ h₄
      cases h
      simp only [setStrand_store, Machine.dropActivations, Machine.emit_store]
      refine Filled.drops ?_
      simp only [reduceCells_nil] at h₃
      cases h₃
      exact Filled.joined ids (by simpa only [Machine.emit_strands] using results)
        (by rw [Machine.emit_store]; exact .refl) h₄
    · cases h
  · cases h

theorem joining_store [Code C P] {c : C} {env : Env} {m u : Machine P} {sid : StrandId}
    {st : Strand P} {e : List Effect} {ids : List StrandId} {next : P}
    (hend : m.ended = none) (hs : m.strand? sid = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .joining ids [] next)
    (refs : Plain initial m.store) (results : ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none)
    (h : stepStrand c env m sid = .next u e) : Plain initial u.store :=
  refs.trans (joining_filled hend hs hc hx hp hm results h).plain

/-- A step of an atomic statement reads its guard's words or takes effect;
neither writes the store. -/
theorem atomic_store [Code C P] {c : C} {env : Env} {m u : Machine P} {sid : StrandId}
    {st : Strand P} {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (hend : m.ended = none) (hs : m.strand? sid = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next)
    (h : stepStrand c env m sid = .next u e) : u.store = m.store := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  simp only [atomicStep] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; simp only [setStrand_store, Machine.emit_store])

/-- A return writes only owned results, after dropping its activation. -/
theorem ret_filled {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {r : List Owned} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m1 st f callers (.ret r) accs eff = .next m₂ e) : Filled [f.act] m1.store m₂.store := by
  have refs : Filled [f.act] m1.store m1.store := .refl
  cases callers with
  | nil =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; simpa only [Machine.emit_store] using refs)
      | (rename_i hw; cases h; simp only [setStrand_store]; exact Filled.lifecycle refs hw rfl)
      | (cases h; exact refs)
      | (cases h
         simp only [setStrand_store, Machine.lastReturn_store]
         split
         · exact refs
         · exact refs.drop (List.mem_singleton_self _))
  | cons g rest =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; simpa only [Machine.emit_store] using refs)
      | (cases h
         simp only [setStrand_store]
         refine Filled.pairs (fun q hq => ?_) ?_ ‹writePairs _ _ _ _ = .ok _›
         · first
             | exact owned_pairs q hq
             | (simp at hq; done)
             | (simp at hq; exact owned_pairs q hq.2)
             | (split at hq
                · exact owned_pairs q hq
                · simp at hq)
         · simp only [Machine.dropActivation_store, Machine.emit_store]
           exact refs.drop (List.mem_singleton_self _))

theorem ret_store {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {r : List Owned} {accs : List Access} {eff e : List Effect}
    (refs : Plain initial m1.store) (h : applyControl env m1 st f callers (.ret r) accs eff = .next m₂ e) :
    Plain initial m₂.store :=
  refs.trans (ret_filled h).plain

/-- The control a row ends with keeps the invariant: it pushes a frame whose
saved destinations lie below its new activation, pops or moves the running
frame, starts a strand whose one frame begins its own origin, or writes
only owned values. -/
private theorem control [Named] {low : Nat} {env : Env} {m M1 u : Machine P} {x : Strand P} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (hc : applyControl env M1 x f callers ctl accs eff = .next u e)
    (hM1s : M1.strands = m.strands) (hM1c : ∀ o, M1.counts o = m.counts o) (refs : Refs M1.store)
    (stacks : ∀ y ∈ m.strands, Stack low m.counts y) (grow : ∀ y, (m.counts y).acts ≤ (u.counts y).acts)
    (pos : ∀ y, 0 < (u.counts y).acts) (hx : x.frames = f :: callers) (sx : Stack low m.counts x)
    (push : Push f.act ctl) (vals : HostCalls.supplied env m f.origin ctl)
    (ok : (ctl.realizable || ctl.concurrent) = true) : Inv low u := by
  have old : ∀ y ∈ m.strands, Stack low u.counts y := fun y hy => (stacks y hy).grow grow
  have sx' := sx.grow grow
  have hF := sx.frames
  rw [hx] at hF
  obtain ⟨ho, hd, below, rest⟩ := hF
  have top : f.act.2 < (M1.counts f.origin).acts := by
    rw [hM1c, ho]
    exact sx.counted f (by rw [hx]; exact List.mem_cons_self)
  cases ctl
  case goto n =>
    simp only [applyControl] at hc
    cases hc
    exact ⟨refs, by
      rw [Strands.setStrand_strands]
      exact stacks_set hM1s old (sx'.top hx rfl rfl rfl rfl rfl)⟩
  case scopeExit ends rel next =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      refine ⟨?_, ?_⟩
      · simp only [setStrand_store]
        split
        · exact refs
        · simpa only [Machine.emit_store] using refs
      · rw [Strands.setStrand_strands]
        refine stacks_set ?_ old (sx'.top hx rfl rfl rfl rfl rfl)
        split
        · exact hM1s
        · rw [Machine.emit_strands]
          exact hM1s
    · cases hc
  case call entry args dests resume =>
    simp only [applyControl] at hc
    cases hc
    have hpush : (∀ z ∈ args, Bounded f.act z.2) ∧ ∀ d ∈ dests, Before f.act d.root := push
    refine ⟨?_, ?_⟩
    · simp only [setStrand_store, setCounts_store, Machine.emit_store]
      exact refs.bind _ args fun z hz _ ht =>
        Targets.passed (support := z.2.support) ((selected_iff (a := f.act) ht).mp (hpush.1 z hz).1)
          (hpush.1 z hz).2 ho.symm top z.1
    · rw [Strands.setStrand_strands]
      refine stacks_set (by simp only [Strands.setCounts_strands, Machine.emit_strands, hM1s]) old
        ⟨⟨rfl, fun d hd' => (hpush.2 d hd').below ho.symm top, ?_, ho, hd, below, rest⟩, ?_,
          sx'.result, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨ho.symm, top⟩
        · obtain ⟨e1, l1⟩ := below k hk
          exact ⟨e1.trans ho.symm, Nat.lt_trans l1 top⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · simp only [setStrand_counts, StepWalk.counts_setCounts] <;> omega
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact sx'.counted f (by rw [hx]; exact List.mem_cons_self)
          · exact sx'.counted k (by rw [hx]; exact List.mem_cons_of_mem _ hk)
      · intro k hk root
        have here := sx.floor f (by rw [hx]; exact List.mem_cons_self)
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_trans (here (ho.symm.trans root)) (Nat.le_of_lt top)
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact here root
          · exact sx.floor k (by rw [hx]; exact List.mem_cons_of_mem _ hk) root
  case ret r =>
    refine ⟨refs.after (ret_store .refl hc), ?_⟩
    rcases Strands.ret_strands hc with h2 | ⟨_, res, hres, h2⟩ | ⟨_, _, _, h2⟩ | ⟨g, rest', hcn, h2⟩
    · rw [h2, hM1s]
      exact old
    · rw [h2]
      refine stacks_set hM1s old ⟨trivial, fun _ h => by simp at h, fun v hv => ?_, fun _ h => by simp at h⟩
      obtain ⟨w, rfl, _⟩ := hres v hv
      rfl
    · rw [h2]
      exact stacks_set hM1s old ⟨trivial, fun _ h => by simp at h, sx'.result, fun _ h => by simp at h⟩
    · rw [h2]
      subst hcn
      refine stacks_set hM1s old ⟨rest, fun k hk => ?_, sx'.result,
        fun k hk => sx'.floor k (by rw [hx]; exact List.mem_cons_of_mem _ hk)⟩
      exact sx'.counted k (by rw [hx]; exact List.mem_cons_of_mem _ hk)
  case create kind walk value dest next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i mc he
      cases hc
      refine ⟨?_, ?_⟩
      · simp only [setStrand_store, setCounts_store]
        exact (refs.set _ (some (.owned value))
          (fun v e ts ht => by cases e; simp [Held.targets] at ht)).put_plain
          (create_ok_store he) (fun w e => by cases e; rfl)
      · rw [Strands.setStrand_strands, Strands.setCounts_strands, create_strands he]
        exact stacks_set hM1s old (sx'.top hx rfl rfl rfl rfl rfl)
    · cases hc
  case start entry args dest next walk =>
    simp only [applyControl] at hc
    cases hc
    have hpush : ∀ z ∈ args, z.2.targets = none := push
    refine ⟨?_, ?_⟩
    · simp only [setStrand_store, Machine.emit_store, setCounts_store]
      refine refs.bind _ args ?_
      intro z hz ts ht
      rw [hpush z hz] at ht
      cases ht
    · rw [Strands.setStrand_strands]
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      show Stack _ _ (if z.id == _ then _ else z)
      split
      · exact sx'.top hx rfl rfl rfl rfl rfl
      · simp only [Machine.emit_strands, Strands.setCounts_strands, hM1s, List.mem_append,
          List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact old z hz
        · refine ⟨⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h, trivial⟩, ?_,
            fun _ h => by simp at h, ?_⟩
          · intro k hk
            simp only [List.mem_singleton] at hk
            subst hk
            exact pos _
          · intro k hk root
            simp only [List.mem_singleton] at hk
            subst hk
            simp at root
  case join next =>
    simp only [applyControl] at hc
    cases hc
    exact ⟨refs, by
      rw [Strands.setStrand_strands]
      exact stacks_set hM1s old (sx'.top hx rfl rfl rfl rfl rfl)⟩
  case joinOne dest next =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      exact ⟨refs, by
        rw [Strands.setStrand_strands]
        exact stacks_set hM1s old (sx'.top hx rfl rfl rfl rfl rfl)⟩
    · cases hc
  case share o dest next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i m₃ he
      cases hc
      refine ⟨by simp only [setStrand_store]; exact refs.after (Plain.share .refl he), ?_⟩
      rw [Strands.setStrand_strands, OwnStep.share_strands he]
      exact stacks_set hM1s old (sx'.top hx rfl rfl rfl rfl rfl)
    · cases hc
  case atomicBegin target header next =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    · split at hc
      · rename_i m₃ he
        cases hc
        refine ⟨by simp only [setStrand_store]; rw [begins_store he]; exact refs, ?_⟩
        rw [Strands.setStrand_strands, OwnStep.begins_strands he]
        exact stacks_set hM1s old (sx'.congr rfl rfl)
      · cases hc
  case atomicEnd next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i m₃ pend he
      cases hc
      refine ⟨by simp only [setStrand_store]; rw [complete_store _ he]; exact refs, ?_⟩
      rw [Strands.setStrand_strands, OwnStep.complete_strands _ he]
      exact stacks_set hM1s old (sx'.top hx rfl rfl rfl rfl rfl)
    · cases hc
  case input dest n =>
    refine ⟨refs.after (Plain.input .refl (HostCalls.supplied_counts (funext hM1c) vals) hc), ?_⟩
    rw [Strands.ctlInput_strands hc]
    exact stacks_set hM1s old (sx'.top hx rfl rfl rfl rfl rfl)
  case host name args waits dest writes n =>
    obtain ⟨mode, h2, _⟩ := Strands.ctlHost_strands hc
    refine ⟨refs.after (Plain.host .refl (HostCalls.supplied_counts (funext hM1c) vals) hc), ?_⟩
    rw [h2]
    exact stacks_set hM1s old (sx'.top hx rfl rfl rfl rfl rfl)
  case endExecution name args status dest =>
    exact ⟨by rw [end_store hc]; exact refs, by rw [Strands.ctlEnd_strands hc, hM1s]; exact old⟩
  all_goals simp [Control.realizable, Control.concurrent] at ok

/-! ## Execution induction and the two observation points -/

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-- Only a recorded object can be begun on. -/
theorem begun_recorded {env : Env} {m u : Machine P} {x : Strand P} {f : Frame P}
    {callers : List (Frame P)} {o : ObjId} {hd : Atomic} {n : P} {accs : List Access}
    {eff e : List Effect}
    (hc : applyControl env m x f callers (.atomicBegin o hd n) accs eff = .next u e) : m.obj? o ≠ none := by
  intro absent
  simp only [applyControl, Atomic.held, beginStatements, beginStatement, absent] at hc
  split at hc <;> cases hc

/-- Counting the claims of one-word cells gives no object a record. -/
private theorem claims_unrecorded : ∀ (accs : List Access) (m : Machine P) {o : ObjId}, m.obj? o = none →
    (m.noteClaims accs).obj? o = none
  | [], _, _, absent => absent
  | a :: as, m, o, absent => by
    have ih := fun n => claims_unrecorded as n (o := o)
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    refine ih _ ?_
    split
    · split
      · rename_i found
        rw [FrameStep.obj?_setObj_other m _ (fun same => by rw [same, found] at absent; cases absent)]
        exact absent
      · exact absent
    · exact absent

/-- Noting a row's claims gives no object a record. -/
theorem noted_recorded {m : Machine P} {t : Store} {y : StrandId} {ks : List EvKind}
    {accs : List Access} {o : ObjId}
    (h : ((({ m with store := t } : Machine P).emit y ks).noteClaims accs).obj? o ≠ none) :
    m.obj? o ≠ none := by
  intro absent
  refine h (claims_unrecorded accs _ ?_)
  unfold Machine.emit
  split <;> exact absent

/-- A step of one strand keeps the invariant; the other strands keep their
frames while their origins' counts grow. -/
private theorem strandStep [Named] {low : Nat} {m u : Machine P} {sid : StrandId} {e : List Effect}
    {K : Machine P → Prop} (h : R.ReachedWith K m)
    (named : ∀ n, K n → ∀ o, n.obj? o ≠ none → Named.admits o) (inv : Inv low m)
    (grow : ∀ y, (m.counts y).acts ≤ (u.counts y).acts) (pos : ∀ y, 0 < (u.counts y).acts)
    (hu : stepStrand R.code R.env m sid = .next u e) : Inv low u := by
  have shape := reached_strands h.1 h.2.2.1
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape hu
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have stk := inv.2 st hmem
  have old : ∀ x ∈ m.strands, Stack low u.counts x := fun x hx => (inv.2 x hx).grow grow
  have stk' := stk.grow grow
  cases hp : st.pending with
  | cons p ps =>
    rw [stepStrand_pending hend hs hc hex hp] at hu
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hu
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hu
        cases hu
        refine ⟨by simp only [setStrand_store]; exact inv.1.after (Plain.release .refl hr), ?_⟩
        rw [Strands.setStrand_strands]
        exact stacks_set (release_strands hr) old (stk'.congr rfl rfl)
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hu
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hu
        cases hu
        refine ⟨by simp only [setStrand_store]; exact inv.1.after (inv.1.life hr), ?_⟩
        rw [Strands.setStrand_strands]
        exact stacks_set (endOfLife_strands hr) old (stk'.congr rfl rfl)
    | drop act =>
      simp only [pendingStep] at hu
      split at hu
      · cases hu
      · cases hu
        refine ⟨?_, ?_⟩
        · simp only [setStrand_store, Machine.dropActivation_store, Machine.emit_store]
          exact inv.1.drop act
        · rw [Strands.setStrand_strands]
          exact stacks_set (by rw [Machine.dropActivation_strands, Machine.emit_strands]) old
            (stk'.congr rfl rfl)
  | nil =>
    rcases (shape.2.2 st hmem).mode with hmode | ⟨g, rest, ids, next, hfr, hmode, _⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, _, _⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hc hex hp hmode] at hu
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hu
      rw [hreach] at hu
      cases hfr : st.frames with
      | nil => simp [hfr] at hu
      | cons f callers =>
        have run : RunningFrame R.code R.env m sid st f := ⟨h.2.2.1, hend, hs, hp, hmode, callers, hfr⟩
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at hu
        | ok t evs ctl =>
          obtain ⟨fn, j, _, hrz⟩ := realizes_at h.1 run
          rw [res] at hrz
          obtain ⟨cx, st0, node, _, hacts, hleaves⟩ := stepRealizes_ok hrz
          simp only [stepActs, Bool.and_eq_true] at hacts
          have hcm := hacts.2
          simp only [hfr, res] at hu
          obtain ⟨M1, x, accs, eff, hM1s, hM1c, hM1o, hM1t, hxf, hxr, hu⟩ : ∃ (M1 : Machine P)
              (x : Strand P) (accs : List Access) (eff : List Effect), M1.strands = m.strands ∧
              (∀ o, M1.counts o = m.counts o) ∧
    (∀ o, M1.obj? o ≠ none → m.obj? o ≠ none) ∧ M1.store = t ∧ x.frames = st.frames ∧
              x.result = st.result ∧ applyControl R.env M1 x f callers ctl accs eff = .next u e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [Strands.noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              fun o => by exact noted_recorded,
              by simp only [Machine.noteClaims_store, Machine.emit_store], by simp [hfr], by rfl, hu⟩
          have post : Refs t := rowRefs h run inv.1 (fun o hd n eq => by
            rw [eq] at hu
            exact named m h.known o (hM1o o (begun_recorded hu))) res
          have pushed := pushOf (post.closed f.act) (post.keys f.act) hcm (stepLeaves_parts hleaves).callArgsMatch
          exact control hu hM1s hM1c (by rw [hM1t]; exact post) inv.2 grow pos (hxf.trans hfr)
            (stk.congr hxf hxr) pushed (HostCalls.supplied_at h.1 run hc res) (controlMatches_realizable hcm)
    · obtain ⟨st', h2, _, _, _, _, _, _, hres, _, hfr'⟩ :=
        Strands.joining_strands hend hs hc hex hp hmode hfr hu
      refine ⟨inv.1.after (joining_store hend hs hc hex hp hmode .refl (fun x hx => (inv.2 x hx).result) hu), ?_⟩
      rw [h2]
      exact stacks_set rfl old (stk'.top hfr hfr' rfl rfl rfl hres)
    · obtain ⟨st', h2, _, _, _, _, _, hres, hcase⟩ :=
        Strands.atomic_strands hend hs hc hex hp hmode hfr
          ((reached_strands h.1 h.2.2.1).held_alone hs hmode) hu
      refine ⟨by rw [atomic_store hend hs hc hex hp hmode hu]; exact inv.1, ?_⟩
      rw [h2]
      rcases hcase with ⟨_, hf', _⟩ | ⟨_, _, hf'⟩
      · exact stacks_set rfl old (stk'.congr hf' hres)
      · exact stacks_set rfl old (stk'.top hfr hf' rfl rfl rfl hres)
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting h.1 h.2.2.1 hmem hmode
      refine ⟨inv.1.after (Plain.resume .refl hend hs hc hex hp hmode vals given hu), ?_⟩
      rw [Strands.resume_strands hend hs hc hex hp hmode hu]
      refine stacks_set rfl old (stk'.congr ?_ ?_)
      · simp only [Strand.goto, hfr]
      · simp only [Strand.goto, hfr]

private theorem kept [Named] {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (named : ∀ n, K n → ∀ o, n.obj? o ≠ none → Named.admits o) : Inv (Code.entryStart (P := P) R.code).act.2 m := by
  refine h.invariant (Inv (Code.entryStart (P := P) R.code).act.2)
    (inv_start R.code fun i x get => ((StartState.realized h.1).objects i x get).1) ?_
  intro m m' src hr _ inv step
  have hrm := hr.2.2.1
  have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches hrm (FrameStep.inv_start R.code)) step
  cases src with
  | strand s =>
    have hstep : stepBy R.code R.env m s = some m' := step
    obtain ⟨u, e, hu⟩ := stepBy_next hstep
    have eq : m' = commit u e := by
      unfold stepBy at hstep
      simp only [hu] at hstep
      split at hstep
      · exact (Option.some.inj hstep).symm
      · cases hstep
    subst eq
    have grow : ∀ y, (m.counts y).acts ≤ (u.counts y).acts := fun y => (rel.grow y).1
    have pos : ∀ y, 0 < (u.counts y).acts := rel.now.first
    change Inv _ u
    exact strandStep hr named inv grow pos hu
  | host s =>
    obtain ⟨st, k, dest, writes, next, n, _, hs, _, _, hn, eq⟩ := Strands.stepAt_host step
    have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
    refine ⟨inv.1.after (Plain.production .refl step fun x k d w n hx mode =>
      (HostCalls.supplied_waiting h.1 hrm (List.mem_of_find?_eq_some hx) mode).1), ?_⟩
    have old : ∀ x ∈ m.strands, Stack _ m'.counts x := fun x hx => (inv.2 x hx).grow fun y => (rel.grow y).1
    have strands : m'.strands = Strands.setL m.strands { st with
        mode := .host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) } := by
      rw [eq]
      show (n.setStrand _).strands = _
      rw [Strands.setStrand_strands, Strands.produce_strands hn]
    rw [strands]
    exact stacks_set rfl old ((old st hmem).congr rfl rfl)
  | terminate =>
    obtain ⟨_, _, _, hs, _, _, hst, _⟩ := stepAt_terminate step
    refine ⟨by rw [hst]; exact inv.1, ?_⟩
    rw [hs]
    exact fun x hx => (inv.2 x hx).grow (fun y => (rel.grow y).1)

/-- What a row's control passes and saves, read in a store the row leaves that is
closed. -/
private theorem pushed_by [Named] {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (run : RunningFrame R.code R.env m sid st f) (res : R.result m st f = .ok t evs ctl)
    (closed : Closed f.act t) (keys : KeysClosed f.act t) : Push f.act ctl := by
  obtain ⟨fn, j, _, hz⟩ := realizes_at h.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, st0, node, _, acts, leaves⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  exact pushOf closed keys acts.2 (stepLeaves_parts leaves).callArgsMatch

/-- No reference names the state of an object that no machine passed has a
record of. -/
theorem unnamed {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {o : ObjId}
    (absent : ∀ n, K n → n.obj? o = none) {r : Root} {v : Held} {ts : List Place}
    (hv : (r, v) ∈ m.store.roots) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (· ≠ .state o) := by
  let _ : Named := ⟨(· ≠ o)⟩
  have inv := kept h fun n hn o' some => show o' ≠ o from
    fun eq => some (by rw [eq]; exact absent n hn)
  obtain ⟨_, _, _, lim⟩ := inv.1 r v hv ts ht
  exact lim.unnamed

/-- Nor does one of the store a row leaves that begins no atomic statement on
the object. -/
theorem unnamedAfterRow {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {o : ObjId}
    (absent : ∀ n, K n → n.obj? o = none) {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (run : RunningFrame R.code R.env m sid st f)
    (res : R.result m st f = .ok t evs ctl) (other : ∀ hd n, ctl ≠ .atomicBegin o hd n) {r : Root}
    {v : Held} {ts : List Place} (hv : (r, v) ∈ t.roots) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (· ≠ .state o) := by
  let _ : Named := ⟨(· ≠ o)⟩
  have inv := kept h fun n hn o' some => show o' ≠ o from
    fun eq => some (by rw [eq]; exact absent n hn)
  obtain ⟨_, _, _, lim⟩ := rowRefs h run inv.1 (fun o' hd n eq => show o' ≠ o from
    fun same => other hd n (by rw [eq, same])) res r v hv ts ht
  exact lim.unnamed

/-- Each record of a row binds a reference that does not name the object, or is
of the root at which the row begins an atomic statement on another one. -/
theorem unnamedRecords {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {o : ObjId}
    (absent : ∀ n, K n → n.obj? o = none) {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (run : RunningFrame R.code R.env m sid st f)
    (res : R.result m st f = .ok t evs ctl) (other : ∀ hd n, ctl ≠ .atomicBegin o hd n) {r : Root}
    {ts : List Place} {base : RefSupport} (mem : RowEvent.refBind r ts base ∈ evs) :
    ExitFacts.rootsOf ts base (· ≠ .state o) ∨
      ∃ o' hd n, ctl = .atomicBegin o' hd n ∧ t.root? r = some (.ref ⟨.state o', []⟩) := by
  let _ : Named := ⟨(· ≠ o)⟩
  have inv := kept h fun n hn o' some => show o' ≠ o from
    fun eq => some (by rw [eq]; exact absent n hn)
  rcases (rowRecords h run inv.1 (fun o' hd n eq => show o' ≠ o from
    fun same => other hd n (by rw [eq, same])) res).2 r ts base mem with ⟨_, _, _, lim⟩ | begins
  · exact .inl lim.unnamed
  · exact .inr begins

/-- No argument a row passes to the activation it begins names it. -/
theorem unnamedArgs {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {o : ObjId}
    (absent : ∀ n, K n → n.obj? o = none) {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (run : RunningFrame R.code R.env m sid st f)
    (res : R.result m st f = .ok t evs ctl) {args : List (String × Held)}
    (passes : (∃ e ds n, ctl = .call e args ds n) ∨ ∃ e d n w, ctl = .start e args d n w)
    {z : String × Held} (mem : z ∈ args) {ts : List Place} (ht : z.2.targets = some ts) :
    ExitFacts.rootsOf ts z.2.support (· ≠ .state o) := by
  let _ : Named := ⟨(· ≠ o)⟩
  have inv := kept h fun n hn o' some => show o' ≠ o from
    fun eq => some (by rw [eq]; exact absent n hn)
  have refs := rowRefs h run inv.1 (fun o' hd n eq => by
    rcases passes with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases eq) res
  have pushed := pushed_by h run res (refs.closed f.act) (refs.keys f.act)
  rcases passes with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · obtain ⟨selected, keys⟩ := pushed.1 z mem
    have bounded := (selected_iff ht).mp selected
    have lim : Limits (f.act.1, f.act.2 + 1) z.1 ts z.2.support :=
      Targets.passed (a := (f.act.1, f.act.2 + 1)) (b := f.act) (support := z.2.support) bounded keys rfl
        (Nat.lt_succ_self f.act.2) z.1
    exact lim.unnamed
  · rw [show z.2.targets = none from pushed z mem] at ht
    cases ht

/-- From here on every object may be named. -/
private abbrev everyObject : Named := ⟨fun _ => True⟩

attribute [local instance] everyObject

private theorem reached {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) :
    Inv (Code.entryStart (P := P) R.code).act.2 m :=
  kept h fun _ _ _ _ => trivial

/-- An access matched in the entry store can reach only roots accessible
to the activation. A reference parameter takes its entry copy from that
same store, so restoring the copy preserves the reference bounds. -/
theorem entry_accessible {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    {act : ActId} {l : Loc Ty} {q : Place} {val : Valuation}
    (hit : concretizesB R.tc val (formationStore m.store m.store act l.known.root) act l q = true) :
    ExitFacts.accessible act q.root := by
  have refs := (reached h).1
  have formed : Refs (formationStore m.store m.store act l.known.root) := by
    cases l.known.root with
    | refParam x =>
      apply refs.set
      intro v hv
      exact refs _ _ (ov_root?_mem hv)
    | _ => exact refs
  exact Before.accessible (place_of ((formed.closed act).path (Le.refl act) l.known) hit)

/-- Moving an object's contents at the end of its life cannot install a
reference without a binding event. -/
theorem object_owned {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {k : ObjKind} {o : ObjId} {v : Held}
    (hg : m.store.get? ⟨k.root o, []⟩ = some v) : v.targets = none :=
  (reached h).1.object hg

/-- The activation numbers strictly decrease along a strand's stack. -/
theorem activationOrder {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (mem : st ∈ m.strands) :
    st.frames.Pairwise (fun f g => g.act.1 = f.act.1 ∧ g.act.2 < f.act.2) :=
  ((reached h).2 st mem).frames.order

/-- No frame runs an activation numbered below the entry's. -/
theorem entryFirst {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (mem : st ∈ m.strands) :
    ∀ g ∈ st.frames, g.act.1 = [] → (Code.entryStart (P := P) R.code).act.2 ≤ g.act.2 :=
  ((reached h).2 st mem).floor

/-- The activation of the entry's caller, where the start has one. No frame
runs it (`callerAct_apart`). -/
def _root_.Kernel.CallerAct (R : Realized C P Ty) (a : ActId) : Prop :=
  a = ([], 0) ∧ (Code.entryStart (P := P) R.code).caller ≠ []

theorem callerAct_apart {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (mem : st ∈ m.strands)
    {g : Frame P} (hg : g ∈ st.frames) : ¬ CallerAct R g.act := by
  rintro ⟨eq, lent⟩
  have low := entryFirst h mem g hg (by rw [eq])
  have act : (Code.entryStart (P := P) R.code).act = ([], 1) := by
    unfold EntryStart.act
    cases some_ : (Code.entryStart (P := P) R.code).caller with
    | nil => exact absurd some_ lent
    | cons _ _ => rfl
  rw [act, eq] at low
  exact absurd low (by decide)

/-- A root the entry's caller types is a binding of its activation. -/
theorem callerAct_of_typed {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {a : ActId} {x : String}
    {t : Ty}
    (typed : R.nodeOf.callerTy (.binding a x) = some t) : CallerAct R a := by
  simp only [NodeMap.callerTy] at typed
  split at typed
  · rename_i eq
    refine ⟨eq, fun none_ => ?_⟩
    obtain ⟨v, mem⟩ := (StartState.realized h.1).typed x t typed
    rw [none_] at mem
    cases mem
  · cases typed

/-- A binding of a frame is none of the entry's caller's. -/
theorem callerTy_none {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (mem : st ∈ m.strands)
    {g : Frame P} (hg : g ∈ st.frames) (x : String) : R.nodeOf.callerTy (.binding g.act x) = none := by
  cases typed : R.nodeOf.callerTy (.binding g.act x) with
  | none => rfl
  | some t => exact absurd (callerAct_of_typed h typed) (callerAct_apart h mem hg)

/-- A frame's origin is its activation's. -/
theorem frameOrigin {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (mem : st ∈ m.strands) :
    ∀ g ∈ st.frames, g.origin = g.act.1 :=
  ((reached h).2 st mem).frames.origins

/-- The places a frame saves for its return lie strictly below its
activation: they are reachable from it and no binding of it. -/
theorem destsBelow {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (mem : st ∈ m.strands) :
    ∀ g ∈ st.frames, ∀ d ∈ g.dests,
      ExitFacts.accessible g.act d.root ∧ ∀ x, d.root ≠ .binding g.act x :=
  fun g hg d hd =>
    have below := ((reached h).2 st mem).frames.dests g hg d hd
    ⟨below.1.accessible, below.2⟩

private theorem Refs.accessible {s : Store} (refs : Refs s) {a : ActId} {x : String}
    {v : Held} {ts : List Place} (hv : s.root? (.binding a x) = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (ExitFacts.accessible a) := by
  obtain ⟨b, y, eq, lim⟩ := refs _ _ (ov_root?_mem hv) ts ht
  obtain ⟨rfl, rfl⟩ := Root.binding.inj eq
  exact lim.roots

/-- The bound includes a range's base even if the range is empty, and the
key sets the reference depends on. -/
theorem targetsAt {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {a : ActId} {x : String}
    {v : Held} {ts : List Place} (hv : m.store.root? (.binding a x) = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (ExitFacts.accessible a) :=
  (reached h).1.accessible hv ht

/-- Each reference of the store is held by a binding, and reaches what that
binding's activation may. -/
theorem refsIn {m : Machine P} (h : R.Reached m) {r : Root} {v : Held} {ts : List Place}
    (hv : (r, v) ∈ m.store.roots) (ht : v.targets = some ts) :
    ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible a) := by
  obtain ⟨a, x, eq, lim⟩ := (reached h).1 r v hv ts ht
  exact ⟨a, x, eq, lim.roots⟩

/-- Only bindings hold references. -/
theorem refsAt {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {r : Root} {v : Held} {ts : List Place}
    (hv : m.store.root? r = some v) (ht : v.targets = some ts) : ∃ b x, r = .binding b x := by
  obtain ⟨b, x, e, _⟩ := (reached h).1 _ _ (ov_root?_mem hv) ts ht
  exact ⟨b, x, e⟩

/-- Even a location referring to an entry copy by name, without the
parameter's position, reads a selection outside this activation. -/
theorem passedOutsideAt {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) (act : ActId) :
    passedRefsOutside m.store act = true := (reached h).1.passed act

/-- The entry and preparation copies cannot point into their activation.
This holds independently of the body, even between the prepare and transfer
rows and while another strand is running. -/
theorem parameterRoots {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) (act : ActId) (b : Body Ty) :
    ExitFacts.parameterRoots m.store act b := by
  intro i x t _ name hn v ts hv ht
  obtain ⟨a, y, eq, lim⟩ := (reached h).1 _ _ (ov_root?_mem hv) ts ht
  obtain ⟨ea, ey⟩ := Root.binding.inj eq
  subst a y
  have special : (isEntryName name || isArgName name) = true := by
    rcases List.mem_cons.mp hn with rfl | hn
    · simp [ov_isEntryName]
    · rw [List.mem_singleton.mp hn, Creation.argument_name, Bool.or_true]
  obtain ⟨places, sup⟩ := lim.2.2 special
  have roots := lim.roots
  have apart : ∀ q, outsideAct act q = true → ∀ z, q.root ≠ .binding act z := by
    intro q out z same
    simp [outsideAct, same] at out
  refine ⟨fun q hq => ⟨roots.1 q hq, apart q (List.all_eq_true.mp places q hq)⟩, ?_⟩
  intro q hq
  exact ⟨roots.2 q hq, apart q (List.all_eq_true.mp sup q hq)⟩

/-- What a row's control passes and saves, after the row. -/
private theorem pushed_at {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (run : RunningFrame R.code R.env m sid st f) (res : R.result m st f = .ok t evs ctl) : Push f.act ctl := by
  have refs := rowRefs h run (reached h).1 (fun _ _ _ _ => trivial) res
  exact pushed_by h run res (refs.closed f.act) (refs.keys f.act)

/-- The places a row's call to the host names are ones the running activation
reaches. -/
theorem hostPlaces {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {n : P} {K : Machine P → Prop} (h : R.ReachedWith K m) (run : RunningFrame R.code R.env m sid st f)
    (res : R.result m st f = .ok t evs (.host name args waits dest writes n)) :
    ∀ q ∈ dest :: writes, ExitFacts.accessible f.act q.root :=
  have pushed : ∀ q ∈ dest :: writes, Before f.act q.root := pushed_at h run res
  fun q hq => (pushed q hq).accessible

/-- The places the call a strand waits for the host at names are ones its
first frame's activation reaches. -/
theorem waitingPlaces {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (mem : st ∈ m.strands) {k : Nat}
    {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : st.mode = .host k dest writes next produced) :
    ∃ f rest, st.frames = f :: rest ∧ ∀ q ∈ dest :: writes, ExitFacts.accessible f.act q.root := by
  obtain ⟨m₀, _, s, x, f, callers, store, evs, name, args, d, ws, n, out, made, step, path, eq, _⟩ :=
    HostCalls.hostCall_made h.1 h.2.2.1 mem ⟨_, _, _, _, _, mode⟩
  subst eq
  have same : (Mode.host (m₀.counts f.origin).hostCalls d ws n out : Mode P) = .host k dest writes next produced :=
    mode
  cases same
  exact ⟨_, _, rfl, hostPlaces (st := x) (f := f) (h.earlier made.running.1 (.step _ _ _ (.strand _) step path)) made.running made.row⟩

/-- The place a strand waits for the host's outcome at is one its first
frame's activation reaches. -/
theorem awaitsReach {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (mem : st ∈ m.strands) :
    ∀ q ∈ st.awaited, ∃ f ∈ st.frames, ExitFacts.accessible f.act q.root := by
  intro q hq
  cases mode : st.mode with
  | host k dest writes next produced =>
    unfold Strand.awaited at hq
    rw [mode] at hq
    obtain ⟨f, rest, frames, reach⟩ := waitingPlaces h mem mode
    rw [List.mem_singleton.mp hq]
    exact ⟨f, by rw [frames]; exact List.mem_cons_self, reach dest List.mem_cons_self⟩
  | _ =>
    unfold Strand.awaited at hq
    rw [mode] at hq
    cases hq

/-- The same bound holds before the row's control runs. -/
theorem targetsAfterRow {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P}
    {t : Store} {evs : List RowEvent} {ctl : Control P} (h : R.Reached m)
    (run : RunningFrame R.code R.env m sid st f) (res : R.result m st f = .ok t evs ctl)
    {a : ActId} {x : String} {v : Held} {ts : List Place}
    (hv : t.root? (.binding a x) = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (ExitFacts.accessible a) :=
  (rowRefs h run (reached h).1 (fun _ _ _ _ => trivial) res).accessible hv ht

/-- A newly bound parameter cannot select a binding in the new frame, nor
depend on a key set there. -/
def ArgumentsOutside (a : ActId) (args : List (String × Held)) : Prop :=
  ∀ z ∈ args, ∀ ts, z.2.targets = some ts →
    ts.all (outsideAct a) = true ∧ z.2.support.places.all (outsideAct a) = true

def Passed (cnt : StrandId → Counts) (origin : StrandId) : Control P → Prop
  | .call _ args _ _ => ArgumentsOutside (origin, (cnt origin).acts) args
  | .start _ args _ _ _ => ∀ z ∈ args, z.2.targets = none
  | _ => True

theorem arguments (d : RowWhole C P Ty) : Passed d.m.counts d.f.origin d.ctl := by
  have refs := rowRefs d.reached d.running (reached d.reached).1 (fun _ _ _ _ => trivial) d.ran
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have pushed := pushOf (refs.closed d.f.act) (refs.keys d.f.act) acts.2 (stepLeaves_parts d.stepChecks.2).callArgsMatch
  obtain ⟨_, _, found, _, _, callers, frames⟩ := d.running
  have stack := (reached d.reached).2 d.st (List.mem_of_find?_eq_some found)
  have fr := stack.frames
  rw [frames] at fr
  have orig : d.f.origin = d.f.act.1 := fr.1
  have lt : d.f.act.2 < (d.m.counts d.f.origin).acts := by
    rw [orig]
    exact stack.counted d.f (by rw [frames]; exact List.mem_cons_self)
  cases ctl : d.ctl <;> rw [ctl] at pushed <;> try exact True.intro
  case call =>
    intro z hz ts ht
    have out : ts.all (outsideAct (d.f.origin, (d.m.counts d.f.origin).acts)) = true ∧
        z.2.base.all (fun b => outsideAct (d.f.origin, (d.m.counts d.f.origin).acts) b.toPlace) = true :=
      ((selected_iff (a := d.f.act) ht).mp (pushed.1 z hz).1).outside orig.symm lt
    have keys : z.2.selectors.all (outsideAct (d.f.origin, (d.m.counts d.f.origin).acts)) = true :=
      (pushed.1 z hz).2.outside orig.symm lt
    exact ⟨out.1, places_outside (support := z.2.support) out.2 keys⟩
  case start => exact fun z hz => pushed z hz

/-- Only bindings hold references in the store a row leaves, and each selects
places its activation can reach, a range's base and each key set it depends on
included. This covers every
entry of the store, also one no lookup reads. -/
theorem refsAfterRow {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P}
    {t : Store} {evs : List RowEvent} {ctl : Control P} (h : R.Reached m)
    (run : RunningFrame R.code R.env m sid st f) (res : R.result m st f = .ok t evs ctl)
    {r : Root} {v : Held} {ts : List Place} (hv : (r, v) ∈ t.roots) (ht : v.targets = some ts) :
    ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible a) := by
  obtain ⟨a, x, eq, lim⟩ := rowRefs h run (reached h).1 (fun _ _ _ _ => trivial) res r v hv ts ht
  exact ⟨a, x, eq, lim.roots⟩

/-- A call allocates the current count of its origin, above all frames
that already have this origin, including frames on other strands. -/
theorem counted {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {x : Strand P} (hx : x ∈ m.strands)
    {f : Frame P} (hf : f ∈ x.frames) : f.act.2 < (m.counts f.act.1).acts :=
  ((reached h).2 x hx).counted f hf

theorem result_plain {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) :
    ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none :=
  fun x hx => ((reached h).2 x hx).result

theorem life_plain {m u : Machine P} {pend : List Pending} {o : ObjId} {recv : Option Place}
    {sid : StrandId} (h : R.Reached m) (he : endOfLife m sid o recv = .ok (u, pend)) :
    Plain m.store u.store :=
  (reached h).1.life he

/-- The frames of a strand of a reached machine are in stack order. -/
theorem atStrand {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedWith K m) (mem : st ∈ m.strands) :
    StackOrdered m.store st.frames :=
  ((reached h).2 st mem).frames.ordered (reached h).1

/-- The frames of a running strand are in stack order in the store its row
leaves. -/
theorem afterRow {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (run : RunningFrame R.code R.env m sid st f)
    (res : R.result m st f = .ok t evs ctl) : StackOrdered t st.frames :=
  ((reached h).2 st (List.mem_of_find?_eq_some run.2.2.1)).frames.ordered
    (rowRefs h run (reached h).1 (fun _ _ _ _ => trivial) res)

end
end StackOrder

/-- Block F (#1146): `WaitingStackOrder`, by induction over execution. -/
theorem waitingStackOrder : WaitingStackOrder := by
  intro C P Ty _ _ R _ m h
  exact ⟨fun _ mem => StackOrder.atStrand h mem, fun _ _ _ _ _ _ => StackOrder.afterRow h⟩

end Kernel
