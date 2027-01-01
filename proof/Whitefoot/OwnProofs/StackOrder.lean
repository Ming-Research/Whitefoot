module

public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.OwnProofs.ExitFacts
public import Whitefoot.OwnProofs.HostCalls
public import Whitefoot.OwnProofs.ReachRoots
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.RowPrefixBindings
public import Whitefoot.OwnProofs.Strands
public import Whitefoot.Reachability
public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.OwnProofs.ExitExclusive
public import Whitefoot.OwnProofs.RowSnapshots

/-!
# Stack order for the waiting frames of block F

Activations of one origin are ordered by number. An entry reference can
name caller storage, a constant or a registered frozen object. A reference
in a binding can also name shared state opened by an atomic statement
(`Refs`). Entry copies can name only strictly older bindings. On one strand the frames share an origin and their numbers fall from the top, and each saved
destination lies strictly below its frame's activation (`Frames`). A row
forms its references in the snapshot of its row before their first access,
and the record order of `RowRun.source_records` puts each such snapshot no
later than the record's write. Neither fact depends on the validity of a
reference.
-/

@[expose] public section


namespace Kernel

variable {kw : ReadWidths}
namespace StackOrder

variable {C P Ty : Type} {ord : ActOrder}

/-! ## An order on activations -/

/-- Activation `b` is the same as or earlier than `a` on the strand that runs both. -/
def Le (ord : ActOrder) (b a : ActId) : Prop :=
  ord.home b.1 = ord.home a.1 ∧ (b = a ∨ ord.rank b < ord.rank a)

theorem Le.refl (a : ActId) : Le ord a a := ⟨rfl, .inl rfl⟩

theorem Le.trans {a b c : ActId} (h : Le ord c b) (h' : Le ord b a) : Le ord c a := by
  refine ⟨h.1.trans h'.1, ?_⟩
  rcases h.2 with rfl | lt
  · exact h'.2
  · rcases h'.2 with rfl | up
    · exact .inr lt
    · exact .inr (Nat.lt_trans lt up)

theorem Le.le {a b : ActId} (h : Le ord b a) : ord.rank b ≤ ord.rank a := by
  rcases h.2 with rfl | lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt lt

theorem Le.of_lt {a b : ActId} (e : ord.home b.1 = ord.home a.1) (lt : ord.rank b < ord.rank a) : Le ord b a :=
  ⟨e, .inr lt⟩


/-- The registered objects a reference may name. The bounds below are proved for
any set of them that has each object an atomic statement begins on, so they
hold with every object admitted and also say that no reference names an object
not made yet (`unnamed`). -/
class Named where
  admits : ObjId → Prop
  frozen : ObjId → Prop
  of_admits : ∀ o, admits o → frozen o

/-- Following a handle cannot introduce a shared state. Only the frozen
case needs to exclude that number from the results of handle walks. -/
@[instance_reducible]
def excluding (k : ObjKind) (o : ObjId) : Named where
  admits := (· ≠ o)
  frozen := fun i => k = .frozen → i ≠ o
  of_admits := fun _ ne _ => ne

/-- A root a reference held by activation `a` may have: a binding of the same
strand at most as new, a constant, or the state or frozen value of an admitted object. -/
def Before [Named] (ord : ActOrder) (a : ActId) : Root → Prop
  | .binding b _ => Le ord b a
  | .state o => Named.admits o
  | .frozen o => Named.frozen o
  | .constant _ => True
  | _ => False

theorem Before.accessible [Named] {a : ActId} {r : Root} (h : Before ord a r) :
    ExitFacts.accessible ord a r := by
  cases r with
  | binding => exact h
  | state => exact True.intro
  | constant => exact True.intro
  | frozen => exact True.intro
  | word => exact h

/-- A root whose bindings are strictly below activation `a`. -/
def Below [Named] (ord : ActOrder) (a : ActId) (r : Root) : Prop :=
  Before ord a r ∧ ∀ b x, r = .binding b x → ord.rank b < ord.rank a

theorem Before.trans [Named] {a b : ActId} {r : Root} (h : Before ord b r) (le : Le ord b a) :
    Before ord a r := by
  cases r with
  | binding c _ =>
    have h' : Le ord c b := h
    exact h'.trans le
  | _ => exact h

theorem Before.below [Named] {a b : ActId} {r : Root} (h : Before ord b r) (e : ord.home b.1 = ord.home a.1)
    (lt : ord.rank b < ord.rank a) : Below ord a r := by
  refine ⟨h.trans (Le.of_lt e lt), ?_⟩
  rintro c x rfl
  have le : Le ord c b := h
  exact Nat.lt_of_le_of_lt le.le lt

theorem Below.before [Named] {a : ActId} {r : Root} (h : Below ord a r) : Before ord a r := h.1

theorem Below.outside [Named] {a : ActId} {p : Place} (h : Below ord a p.root) :
    outsideAct a p = true := by
  unfold outsideAct
  cases he : p.root with
  | binding b x =>
    have ne : b ≠ a := by
      rintro rfl
      exact Nat.lt_irrefl _ (h.2 b x he)
    simp [ne]
  | _ => rfl

/-! ## Where a selection can point -/

def Targets [Named] (ord : ActOrder) (a : ActId) (ts : List Place) (base : Option RunBase) : Prop :=
  (∀ q ∈ ts, Before ord a q.root) ∧ ∀ b, base = some b → Before ord a b.root

def Selected [Named] (ord : ActOrder) (a : ActId) : Option Sel → Prop
  | none => True
  | some (.one p) => Before ord a p.root
  | some (.elems b es) => Before ord a b.root ∧ ∀ q ∈ es, Before ord a q.root

theorem Targets.trans [Named] {a b : ActId} {ts : List Place} {base : Option RunBase}
    (h : Targets ord b ts base) (le : Le ord b a) : Targets ord a ts base :=
  ⟨fun q hq => (h.1 q hq).trans le, fun p hp => (h.2 p hp).trans le⟩

theorem Selected.trans [Named] {a b : ActId} {o : Option Sel} (h : Selected ord b o) (le : Le ord b a) :
    Selected ord a o := by
  cases o with
  | none => trivial
  | some sel =>
    cases sel with
    | one p =>
      have h' : Before ord b p.root := h
      exact h'.trans le
    | elems q es =>
      have h' : Before ord b q.root ∧ ∀ r ∈ es, Before ord b r.root := h
      exact ⟨h'.1.trans le, fun r hr => (h'.2 r hr).trans le⟩

private theorem selected_iff [Named] {a : ActId} {v : Held} {ts : List Place} (ht : v.targets = some ts) :
    Selected ord a v.sel? ↔ Targets ord a ts v.base := by
  cases v <;> simp [Held.targets] at ht
  all_goals subst ts; simp [Selected, Held.sel?, Targets, Held.base, and_comm]

theorem Selected.of_none [Named] {a : ActId} {v : Held} (h : v.targets = none) : Selected ord a v.sel? := by
  cases v <;> first | trivial | simp [Held.targets] at h

theorem Selected.map [Named] {a : ActId} {α : Type} {o : Option α} {f : α → Sel}
    (h : ∀ r, o = some r → Selected ord a (some (f r))) : Selected ord a (o.map f) := by
  cases o with
  | none => trivial
  | some r => exact h r rfl

/-- The key sets a reference depends on lie at most as new as `a` [PRE-1]. -/
def Keys [Named] (ord : ActOrder) (a : ActId) (ks : List Place) : Prop := ∀ q ∈ ks, Before ord a q.root

theorem Keys.trans [Named] {a b : ActId} {ks : List Place} (h : Keys ord b ks) (le : Le ord b a) :
    Keys ord a ks :=
  fun q hq => (h q hq).trans le

theorem Keys.outside [Named] {a b : ActId} {ks : List Place} (h : Keys ord b ks) (e : ord.home b.1 = ord.home a.1)
    (lt : ord.rank b < ord.rank a) : ks.all (outsideAct a) = true :=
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
def Bounded [Named] (ord : ActOrder) (a : ActId) (v : Held) : Prop := Selected ord a v.sel? ∧ Keys ord a v.selectors

theorem Bounded.owned [Named] {a : ActId} (v : Owned) : Bounded ord a (.owned v) :=
  ⟨trivial, fun q hq => by simp [Held.selectors] at hq⟩

/-- Only parameters' entry copies have the strict bound, which covers empty
ranges and the key sets a reference depends on. A self-tail call passes
references formed from them alone, so what it passes outlives the activation
it replaces: while a strand owes the end of a replaced activation `c`, the
bindings of the activation `a` that took its place, which `old` relates to
it, name only what lies below `c`. -/
def Limits [Named] (ord : ActOrder) (old : ActId → ActId → Prop) (a : ActId) (x : String) (ts : List Place)
    (support : RefSupport) : Prop :=
  Targets ord a ts support.base ∧ Keys ord a support.selectors ∧ (isEntryName x = true →
    ts.all (outsideAct a) = true ∧ support.places.all (outsideAct a) = true) ∧
  ∀ c, old a c → ExitFacts.rootsOf ts support (Below ord c)

variable {old : ActId → ActId → Prop}

theorem Targets.outside [Named] {a b : ActId} {ts : List Place} {base : Option RunBase}
    (h : Targets ord b ts base) (e : ord.home b.1 = ord.home a.1) (lt : ord.rank b < ord.rank a) :
    ts.all (outsideAct a) = true ∧ base.all (fun b => outsideAct a b.toPlace) = true := by
  constructor
  · exact List.all_eq_true.mpr fun q hq => Below.outside ((h.1 q hq).below e lt)
  · cases hb : base with
    | none => rfl
    | some q => exact Below.outside ((h.2 q hb).below e lt)

theorem Targets.passed [Named] {a b : ActId} {ts : List Place} {support : RefSupport}
    (h : Targets ord b ts support.base) (k : Keys ord b support.selectors) (e : ord.home b.1 = ord.home a.1)
      (lt : ord.rank b < ord.rank a)
    (x : String) (owed : ∀ c, old a c → ExitFacts.rootsOf ts support (Below ord c)) :
    Limits ord old a x ts support :=
  ⟨h.trans (Le.of_lt e lt), k.trans (Le.of_lt e lt),
    fun _ => ⟨(h.outside e lt).1, places_outside (h.outside e lt).2 (k.outside e lt)⟩, owed⟩

theorem Limits.roots [Named] {a : ActId} {x : String} {ts : List Place} {support : RefSupport}
    (h : Limits ord old a x ts support) : ExitFacts.rootsOf ts support (ExitFacts.accessible ord a) :=
  ⟨fun q hq => (h.1.1 q hq).accessible, fun q hq => by
    rcases List.mem_append.mp hq with hb | hk
    · obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
      exact (h.1.2 b (Option.mem_toList.mp hm)).accessible
    · exact (h.2.1 q hk).accessible⟩

theorem Before.unnamed {k : ObjKind} {o : ObjId} {a : ActId} {r : Root}
    (before : @Before (excluding k o) ord a r) : r ≠ k.root o := by
  rintro rfl
  cases k with
  | shared => exact before rfl
  | frozen => exact before rfl rfl
  | word => exact before.elim

/-- Where object `o` is not admitted, no root of the reference is its state or frozen value. -/
theorem Limits.unnamed {k : ObjKind} {o : ObjId} {a : ActId} {x : String} {ts : List Place} {support : RefSupport}
    (h : @Limits (excluding k o) ord old a x ts support) : ExitFacts.rootsOf ts support (· ≠ k.root o) := by
  let _ : Named := excluding k o
  have apart := fun r (before : Before ord a r) => before.unnamed (k := k)
  refine ⟨fun q hq => apart _ (h.1.1 q hq), fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hb | hk
  · obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
    exact apart _ (h.1.2 b (Option.mem_toList.mp hm))
  · exact apart _ (h.2.1 q hk)

/-- Every reference the store holds is in a binding and selects places at
most as new as that binding's activation; a range's base and the key sets
the reference depends on too. -/
def Refs [Named] (ord : ActOrder) (old : ActId → ActId → Prop) (s : Store) : Prop :=
  ∀ r v, (r, v) ∈ s.roots → ∀ ts, v.targets = some ts →
    ∃ b x, r = .binding b x ∧ Limits ord old b x ts v.support

/-- The bound asks less where fewer replaced activations are left. -/
theorem Refs.fewer [Named] {less : ActId → ActId → Prop} {s : Store} (h : Refs ord old s)
    (sub : ∀ b c, less b c → old b c) : Refs ord less s := by
  intro r v hv ts ht
  obtain ⟨b, x, eq, tg, keys, strict, owed⟩ := h r v hv ts ht
  exact ⟨b, x, eq, tg, keys, strict, fun c hc => owed c (sub b c hc)⟩

theorem Refs.passed [Named] {s : Store} (h : Refs ord old s) (act : ActId) :
    passedRefsOutside s act = true := by
  apply List.all_eq_true.mpr
  rintro ⟨r, v⟩ hv
  cases ht : v.targets with
  | none =>
    cases v <;> try cases ht
    cases r <;> simp [passedOutside, Held.targets, Held.base, Held.support, RefSupport.places,
      Held.selectors]
  | some ts =>
    obtain ⟨a, x, rfl, _, _, strict, _⟩ := h r v hv ts ht
    by_cases he : a = act
    · subst a
      cases hn : isEntryName x with
      | false => simp [passedOutside, hn]
      | true =>
        obtain ⟨places, sup⟩ := strict hn
        simp [passedOutside, hn, ht, places, sup]
    · simp [passedOutside, he]

/-- A handle may be followed only with evidence for the object it names.
This includes handles inside frozen values when the path is a cover. -/
def Registered [Named] (s : Store) : Prop :=
  ∀ p o, HandleIn s p o → Named.frozen o

theorem Registered.formation [Named] {s : Store} (reg : Registered s) (act : ActId) (r : SRoot) :
    Registered (formationStore s s act r) := by
  cases r with
  | refParam x =>
    rintro p o ⟨v, get, mem⟩
    refine reg p o ⟨v, ?_, mem⟩
    simp only [formationStore, Store.get?] at get
    by_cases eq : p.root = .binding act (entryName x)
    · simpa only [Store.get?, eq, Store.root?_setRoot_self] using get
    · rw [Store.root?_setRoot_other _ _ eq] at get
      exact get
  | _ => exact reg

/-- What a row of activation `a` reads through a root it can reach selects
places at most as new as `a`. -/
def Closed [Named] (ord : ActOrder) (a : ActId) (s : Store) : Prop :=
  Registered s ∧ ∀ r v, (r, v) ∈ s.roots → Before ord a r → Selected ord a v.sel?

theorem Refs.closed [Named] {s : Store} (h : Refs ord old s) (a : ActId) (reg : Registered s) : Closed ord a s := by
  refine ⟨reg, ?_⟩
  intro r v hv hr
  cases ht : v.targets with
  | none => exact Selected.of_none ht
  | some ts =>
    obtain ⟨b, x, rfl, tg, _⟩ := h r v hv ts ht
    exact (selected_iff ht).mpr (tg.trans hr)

/-- A raw walk bounds activation and shared roots. Only the recorded
selection has a typing witness for its frozen root. -/
@[instance_reducible]
def Named.walk (n : Named) : Named :=
  ⟨n.admits, fun _ => True, fun _ _ => True.intro⟩

theorem Before.walk [n : Named] {a : ActId} {r : Root} (h : Before ord a r) :
    @Before n.walk ord a r := by
  cases r with
  | frozen => exact True.intro
  | _ => exact h

theorem Refs.walk [n : Named] {s : Store} (h : Refs ord old s) (a : ActId) :
    @Closed n.walk ord a s := by
  refine ⟨fun _ _ _ => True.intro, ?_⟩
  intro r v hv hr
  cases ht : v.targets with
  | none =>
    letI : Named := n.walk
    exact Selected.of_none ht
  | some ts =>
    obtain ⟨b, x, rfl, tg, _⟩ := h r v hv ts ht
    have bounds := tg.trans (show Le ord b a from hr)
    letI : Named := n.walk
    exact (selected_iff ht).mpr
      ⟨fun q mem => Before.walk (n := n) (bounds.1 q mem), fun z eq => Before.walk (n := n) (bounds.2 z eq)⟩

def TypedCut [Named] [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (st : Strand P) (s : Store) : Prop :=
  ∀ hs o t, RowEdit.reachTy R.tc s (R.rootTy st.frames s) hs (.frozen o) = some t → Named.frozen o

private theorem restore_selection [n : Named] [Code C P] [DecidableEq Ty] (d : RowRun C P Ty)
    {s : Store} {a : CaptureState Ty} {p : RPlace Ty} {t : Ty} {z : Sel}
    (reg : TypedCut d.R d.st s)
    (placed : RowEdit.selectionPlaced d.R.tc s (d.typesIn s a p) t z = true)
    (raw : @Selected n.walk d.R.order d.f.act (some z)) :
    Selected d.R.order d.f.act (some z) := by
  have restore (r : Root) (bound : @Before n.walk d.R.order d.f.act r)
      (typed : ∃ T, d.typesIn s a p r = some T) : Before d.R.order d.f.act r := by
    cases r with
    | frozen o =>
      obtain ⟨T, ty⟩ := typed
      unfold RowRun.typesIn RowEdit.writtenTy at ty
      exact reg _ o T ty
    | _ => exact bound
  cases z with
  | one q => exact restore _ raw (RowEdit.placed_of_selection placed).rooted
  | elems b es =>
    rw [selectionPlaced_elems] at placed
    simp only [RowEdit.selectionTyped, Bool.and_eq_true] at placed
    obtain ⟨storage, held⟩ := placed
    have base : Before d.R.order d.f.act b.root := by
      refine restore _ raw.1 ?_
      unfold RowEdit.storageAt RowEdit.addressTy at storage
      cases h : d.typesIn s a p b.root with
      | some u => exact ⟨u, rfl⟩
      | none => simp [h] at storage
    refine ⟨base, fun q hq => ?_⟩
    simp only [rangeHeldOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at held
    rw [held.1 q hq]
    exact base

/-- The key sets a reference a row of activation `a` can reach depends on
lie at most as new as `a`. -/
def KeysClosed [Named] (ord : ActOrder) (a : ActId) (s : Store) : Prop :=
  ∀ r v, (r, v) ∈ s.roots → Before ord a r → Keys ord a v.selectors

theorem Refs.keys [Named] {s : Store} (h : Refs ord old s) (a : ActId) : KeysClosed ord a s := by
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

theorem Closed.get [Named] (h : Closed ord a s) {p : Place} {v : Held} (hp : Before ord a p.root)
    (hg : s.get? p = some v) : Selected ord a v.sel? := by
  by_cases hq : p.path = []
  · have hr : s.root? p.root = some v := by simpa [Store.get?, hq] using hg
    exact h.2 _ _ (ov_root?_mem hr) hp
  · obtain ⟨_, rfl⟩ := ov_get_deep hq hg
    trivial

theorem Closed.root [Named] (h : Closed ord a s) {act : ActId} (ha : Le ord act a) (r : SRoot) :
    Selected ord a (rootSel s act r) := by
  cases r with
  | binding => exact ha
  | constant => trivial
  | state =>
    simp only [rootSel]
    split
    · rename_i q he
      exact h.2 _ _ (ov_root?_mem he) ha
    · trivial
  | refParam =>
    simp only [rootSel]
    split
    · rename_i q he
      exact h.2 _ _ (ov_root?_mem he) ha
    · rename_i b es he
      exact h.2 _ _ (ov_root?_mem he) ha
    · trivial

/-- A reference parameter's root at a formation reads the store on entry, and
any other the store of the formation. -/
private theorem formation_root [Named] {entry : Store} (h : Closed ord a entry) {act : ActId} (ha : Le ord act a)
    {now : Store} {r : SRoot} (hn : Closed ord a now ∨ ∃ binder, r = .refParam binder) :
    Selected ord a (rootSel (formationStore entry now act r) act r) := by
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
      exact h.2 _ _ (ov_root?_mem he) ha
    · rename_i b es he
      exact h.2 _ _ (ov_root?_mem he) ha
    · trivial

/-- A step other than a referent step reads no reference. -/
theorem Selected.plain [Named] {o : Option Sel} (ho : Selected ord a o) (reg : Registered s) {k : StepR Ty} (hk : k ≠ .deref) :
    Selected ord a (ovStep tc val s o k) := by
  cases o with
  | none => trivial
  | some sel =>
    rw [ov_step_some]
    cases sel with
    | one p =>
      by_cases hc : k = .content
      · subst hc
        rcases ov_content_shape (tc := tc) (val := val) (st := s) (.one p) with he | ⟨q, i, _, get, he⟩
        · rw [he]; trivial
        · rw [he]
          exact reg q i ⟨_, get, by simp [Owned.handles]⟩
      rcases ov_one_shape (tc := tc) (val := val) (st := s) p k hk hc with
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

theorem Closed.step [Named] (h : Closed ord a s) {o : Option Sel} (ho : Selected ord a o) (k : StepR Ty) :
    Selected ord a (ovStep tc val s o k) := by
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
          by_cases frozen : p.root.isFrozen = true
          · simp only [frozen, ↓reduceIte]
            exact ho
          · simp only [frozen, Bool.false_eq_true, ↓reduceIte]
            exact h.get ho hg
        · rename_i b es hg
          by_cases frozen : p.root.isFrozen = true
          · simp only [frozen, ↓reduceIte]
            exact ho
          · simp only [frozen, Bool.false_eq_true, ↓reduceIte]
            exact h.get ho hg
        · exact ho
      | elems b es => exact ho
  · exact ho.plain h.1 hk

theorem Closed.path [Named] (h : Closed ord a s) {act : ActId} (ha : Le ord act a) (p : RPlace Ty) :
    Selected ord a (concretize tc val s act p) := by
  rw [ov_conc_fold]
  exact Joins.fold_inv (Selected ord a) (h.root ha p.root) (fun _ ho k _ => h.step ho k)

/-- A place with no referent step reads nothing but its root. -/
private theorem plain_path [Named] (reg : Registered s) {act : ActId} {p : RPlace Ty} (hr : Selected ord a (rootSel s act p.root))
    (hp : p.hasDeref = false) : Selected ord a (concretize tc val s act p) := by
  rw [ov_conc_fold]
  refine Joins.fold_inv (Selected ord a) hr (fun _ ho k hk => ho.plain reg ?_)
  rintro rfl
  simp [RPlace.hasDeref, hk] at hp

private theorem places_of [Named] {act : ActId} {p : RPlace Ty} (hp : Selected ord a (concretize tc val s act p))
    {r : Place} (hr : r ∈ selPlaces tc val s act p) : Before ord a r.root := by
  rw [ov_selPlaces] at hr
  cases he : concretize tc val s act p with
  | none => rw [he] at hr; exact absurd hr ov_mem_none
  | some sel =>
    rw [he] at hp hr
    cases sel with
    | one => rw [ov_mem_one.mp hr]; exact hp
    | elems => exact hp.2 r hr

private theorem place_of [Named] (reg : Registered s) {act : ActId} {l : Loc Ty} (hp : Selected ord a (concretize tc val s act l.known))
    {q : Place} (hq : concretizesB tc val s act l q = true) : Before ord a q.root := by
  cases l with
  | path p =>
    change Selected ord a (concretize tc val s act p) at hp
    change (selPlaces tc val s act p).contains q = true at hq
    exact places_of hp (by simpa using hq)
  | cover p _ _ _ =>
    change Selected ord a (concretize tc val s act p) at hp
    rcases Joins.under_iff.mp hq with ⟨r, hr, hc⟩ | entered
    rotate_left
    · obtain ⟨_, _, _, o, root, chain⟩ := entered
      obtain ⟨atHandle, held⟩ := chain.held
      rw [root]
      exact reg atHandle o held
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
private theorem location_of [Named] (reg : Registered s) {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (hp : Selected ord a (concretize tc val s act l.known))
    (hl : locHolds tc val s act l ts base = true) : Targets ord a ts base := by
  refine ⟨fun q hq => place_of reg hp (locHolds_concretizesB hl q hq), ?_⟩
  rintro b rfl
  have hs := (Bool.and_eq_true_iff.mp hl).1
  cases l with
  | path p =>
    change Selected ord a (concretize tc val s act p) at hp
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
    · exact place_of reg hp hc
    · split at hb
      · rename_i b' es he
        change Selected ord a (concretize tc val s act p) at hp
        rw [he] at hp
        have same : b'.toPlace = b.toPlace := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hb).1
        rw [← same]
        exact hp.1
      · cases hb

private theorem argLoc_parts {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (h : argLocHolds tc val s act l ts base = true) :
    l.known.hasDeref = false ∧ locHolds tc val s act l ts base = true := by
  unfold argLocHolds at h
  simp only [Bool.and_eq_true] at h
  exact ⟨by simpa using h.1.1.1, h.2⟩

/-- A path with no referent step reads the store only at its root: the store
on entry for a reference parameter's. -/
private theorem plain_targets [Named] {entry : Store} {act : ActId} {l : Loc Ty} {ts : List Place}
    {base : Option RunBase} (hc : Closed ord a entry) (ha : Le ord act a)
    (hl : argLocHolds tc val (formationStore entry entry act l.known.root) act l ts base = true) :
    Targets ord a ts base := by
  obtain ⟨plain, holds⟩ := argLoc_parts hl
  exact location_of (hc.1.formation _ _) (plain_path (hc.1.formation _ _) (formation_root hc ha (.inl hc)) plain) holds

/-- A key set a parameter brings in is one its entry copy depends on. -/
private theorem inherited_keys [Named] {entry : Store} (hk : KeysClosed ord a entry) {act : ActId}
    (ha : Le ord act a) {q : Place} {root : SRoot} (h : inheritedSelector entry act q root = true) :
    Before ord a q.root := by
  cases root with
  | refParam x =>
    cases hs : entry.root? (.binding act (entryName x)) with
    | none => simp [inheritedSelector, hs] at h
    | some v =>
      have hq : q ∈ v.selectors := by simpa [inheritedSelector, hs] using h
      exact hk _ _ (ov_root?_mem hs) ha q hq
  | _ => simp [inheritedSelector] at h

/-- So is a handle a location crosses. -/
private theorem crossed_keys [Named] {entry : Store} {act : ActId} {q : Place} {l : Loc Ty}
    (hc : Closed ord a entry) (ha : Le ord act a) (h : selectorCrossed tc val entry entry act q l = true) :
    Before ord a q.root := by
  obtain ⟨k, _, holds⟩ := any_witness h
  exact (plain_targets (l := k) hc ha holds).1 q List.mem_cons_self

/-- Each key set an argument depends on is inherited from an entry copy or
selected without a referent step, so it lies at most as new as the
activation reading the store on entry. -/
private theorem argSelectors_keys [Named] {entry : Store} (hc : Closed ord a entry) (hk : KeysClosed ord a entry)
    {act : ActId} (ha : Le ord act a) {sa : AState Ty} {p : RPlace Ty} {qs : List Place}
    (h : argSelectorsMatch tc val entry entry act sa p qs = true) : Keys ord a qs := by
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h q hq) with target | dependency
  · obtain ⟨_, _, inherited⟩ := List.any_eq_true.mp target
    rcases Bool.or_eq_true_iff.mp inherited with inherited | crossed
    · exact inherited_keys hk ha inherited
    · exact crossed_keys hc ha crossed
  obtain ⟨dep, _, found⟩ := List.any_eq_true.mp dependency
  rcases Bool.or_eq_true_iff.mp found with found | crossed
  · rcases Bool.or_eq_true_iff.mp found with inherited | direct
    · exact inherited_keys hk ha inherited
    · exact (plain_targets hc ha direct).1 q List.mem_cons_self
  · exact crossed_keys hc ha crossed

omit [DecidableEq Ty] in
/-- The key sets a path inherits come from an earlier capture of the row or
from a binding of the activation. -/
private theorem pathSelectors_keys [Named] {st : Store} {act : ActId} {prior : String → Option (List Place)}
    (hk : KeysClosed ord a st) (ha : Le ord act a) (hp : ∀ r ks, prior r = some ks → Keys ord a ks)
    (p : RPlace Ty) : Keys ord a (pathSelectors st act prior p) := by
  have bound : ∀ y, Keys ord a (((st.root? (.binding act y)).map Held.selectors).getD []) := by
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

omit [DecidableEq Ty] in
/-- A resolution in a closed store, after earlier bindings whose selections are
bounded, selects places at most as new as the activation where each step does. -/
private theorem resolve_with [Named] {step : Sel → StepR Ty → Option Sel} {b : Body Ty} {now : Store} {act : ActId}
    {refs : List (String × Option Sel)}
    (each : ∀ (sel : Sel) (k : StepR Ty), Selected ord a (some sel) → Selected ord a (step sel k))
    (h : Closed ord a now) (ha : Le ord act a) (hr : ∀ y ∈ refs, Selected ord a y.2) (p : RPlace Ty) :
    Selected ord a (resolvePlaceWith step b now act refs p) := by
  have one : ∀ (o : Option Sel) (k : StepR Ty), Selected ord a o → Selected ord a (o.bind fun sel => step sel k) := by
    intro o k ho
    cases o with
    | none => trivial
    | some sel => exact each sel k ho
  have fold : ∀ (steps : List (StepR Ty)) (o : Option Sel), Selected ord a o →
      Selected ord a (steps.foldl (fun acc s => acc.bind fun sel => step sel s) o) :=
    fun steps o ho => Joins.fold_inv (Selected ord a) ho (fun y hy k _ => one y k hy)
  have look : ∀ (q : String) (sel : Option Sel), refs.lookup q = some sel → Selected ord a sel := by
    intro q sel he
    obtain ⟨_, hk⟩ := lookup_mem he
    exact hr _ hk
  have bound : ∀ q, Selected ord a ((now.root? (.binding act q)).bind Held.sel?) := by
    intro q
    cases hg : now.root? (.binding act q) with
    | none => trivial
    | some v => exact h.2 _ _ (ov_root?_mem hg) ha
  unfold resolvePlaceWith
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

/-- A formation in a closed store, after earlier bindings whose selections
are bounded, selects places at most as new as the activation. -/
private theorem resolve_selected [Named] {c : Ctx Ty} {now : Store} {act : ActId}
    {refs : List (String × Option Sel)} (h : Closed ord a now) (ha : Le ord act a)
    (hr : ∀ y ∈ refs, Selected ord a y.2) (p : RPlace Ty) :
    Selected ord a (resolveFormation c val now act refs p) := by
  unfold resolveFormation
  refine resolve_with (fun sel k ho => ?_) h ha hr p
  unfold formationStep
  split
  · exact h.step (tc := c.tc) (val := val) ho k
  · trivial

/-- A handle a formed reference crosses is one its place selects. -/
private theorem handle_keys [Named] {c : Ctx Ty} {now : Store} {act : ActId}
    {refs : List (String × Option Sel)} (h : Closed ord a now) (ha : Le ord act a)
    (hr : ∀ y ∈ refs, Selected ord a y.2) (p : RPlace Ty) :
    Keys ord a (crossedHandle c.tc c.body val now now act refs p) := by
  intro q hq
  unfold crossedHandle at hq
  split at hq
  · rename_i q' found
    split at hq
    · simp at hq
    · rw [List.mem_singleton.mp hq]
      obtain ⟨front, _, found⟩ := Option.bind_eq_some_iff.mp found
      show Selected ord a (some (Sel.one q'))
      rw [← found]
      exact resolve_with (fun sel k ho => h.step (tc := c.tc) (val := val) ho k) h ha hr _
  · simp at hq

/-- The selection a record gives is the record's targets and base. -/
private theorem recordSel_targets [Named] {ts : List Place} {base : Option RunBase} {sel : Sel}
    (h : recordSel ts base = some sel) (hs : Selected ord a (some sel)) : Targets ord a ts base := by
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
    {base : RefSupport} {x : String} (free : ∀ c, ¬ old act c)
    (named : ∀ o, ts = [⟨.state o, []⟩] → Named.admits o)
    (h : atomicBindMatches act evs r ts base = true) :
    Limits ord old act x ts base := by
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
        fun q hq => by simp at hq, fun _ => ⟨rfl, rfl⟩, fun c hc => (free c hc).elim⟩
    · simp at ht
  · cases h

/-- Every selection the captures of a node's prefix hold is bounded, where
each snapshot they read, up to their access count, is closed. -/
private theorem formed_selected [Named] {c : Ctx Ty} {act : ActId} {s0 : CaptureState Ty}
    {snap : Option Store} {e : Ev Ty} {x : String} {now : Store} {sel : Sel}
    {reads : List (Nat × Place)} (ha : Le ord act a) (hs : ∀ y ∈ s0.refs, Selected ord a y.2)
    (closed : ∀ n, snap = some n → Closed ord a n)
    (hf : captureSelection c val act s0 snap e x = some (now, sel, reads)) : Selected ord a (some sel) := by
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
    (ha : Le ord act a) :
    ∀ (evs : List (Ev Ty)) (s0 : CaptureState Ty), (∀ y ∈ s0.refs, Selected ord a y.2) →
      (∀ k now, k ≤ (evs.foldl (captureEvent c val act before) s0).accesses → before k = some now →
        Closed ord a now) →
      ∀ y ∈ (evs.foldl (captureEvent c val act before) s0).refs, Selected ord a y.2 := by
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

/-- Restore the key at its own formation cut. Earlier selectors already
have their full bounds in the records before the batch. -/
private theorem captureSelectors_keys [n : Named] [Code C P] (d : RowRun C P Ty)
    {pre post : List (Ev Ty)} {e : Ev Ty} {x : String} {now : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre now prior)
    (reg : TypedCut d.R d.st now) (refs : Refs d.R.order old now)
    (hs : ∀ y ∈ (d.captures pre).refs, @Selected n.walk d.R.order d.f.act y.2)
    (earlier : ∀ r ks, (d.captures pre).selectors r = some ks → Keys d.R.order d.f.act ks) :
    Keys d.R.order d.f.act (captureSelectors d.context (d.R.val d.m d.f) d.f.act
      (d.captures pre) (some now) e x) := by
  have cl := refs.walk d.f.act
  have inh := pathSelectors_keys (Ty := Ty) (st := now) (act := d.f.act)
    (prior := (d.captures pre).selectors) (refs.keys _) (Le.refl _) earlier
  have cross (p : RPlace Ty) : Keys d.R.order d.f.act
      (crossedHandle d.R.tc d.b (d.R.val d.m d.f) now now d.f.act (d.captures pre).refs p) := by
    intro q hq
    have raw : @Before n.walk d.R.order d.f.act q.root := by
      letI : Named := n.walk
      exact handle_keys (c := d.context) (val := d.R.val d.m d.f) cl (Le.refl _) hs p q hq
    have nf : q.root.isFrozen = false := by
      unfold crossedHandle at hq
      split at hq
      · split at hq
        · simp at hq
        · rename_i ne
          rw [List.mem_singleton.mp hq]
          exact Bool.eq_false_iff.mpr ne
      · simp at hq
    cases eq : q.root <;> rw [eq] at raw nf <;> first | exact raw | cases nf
  cases hp : e.formedPlace d.context x with
  | none => intro q hq; simp [captureSelectors, hp] at hq
  | some p =>
    simp only [captureSelectors, hp]
    split
    · rename_i y m keys i
      split
      · rename_i q' heq
        intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with ((hq | hq) | (hq | hq)) | hq
        · exact inh _ q hq
        · exact cross _ q hq
        · exact inh _ q hq
        · exact cross _ q hq
        · rw [hq]
          obtain ⟨_, _, _, _, typed⟩ := d.keys_checked events boundary heq
          refine restore_selection d (p := keys) (a := d.captures pre) (z := .one q') reg
            (placed_of_typed typed) ?_
          letI : Named := n.walk
          rw [← heq]
          exact resolve_selected cl (Le.refl _) hs _
      · intro q hq; simp at hq
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact inh _ q hq
      · exact cross _ q hq

end

/-! ## References installed by a row -/

theorem Refs.set [Named] {s : Store} (h : Refs ord old s) (r : Root) (w : Option Held)
    (hw : ∀ v, w = some v → ∀ ts, v.targets = some ts → ∃ b x, r = .binding b x ∧ Limits ord old b x ts v.support) :
    Refs ord old (s.setRoot r w) := by
  intro q v hv
  cases w with
  | none => exact h q v (List.mem_filter.mp hv).1
  | some x =>
    rcases List.mem_cons.mp hv with eq | old
    · cases eq
      exact hw _ rfl
    · exact h q v (List.mem_filter.mp old).1

theorem Refs.put [Named] {s t : Store} (h : Refs ord old s) {p : Place} {w : Option Held}
    (hp : s.put p w = some t)
    (hw : ∀ v, w = some v → ∀ ts, v.targets = some ts → p.path = [] →
      ∃ b x, p.root = .binding b x ∧ Limits ord old b x ts v.support) : Refs ord old t := by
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

theorem Refs.put_plain [Named] {s t : Store} (h : Refs ord old s) {p : Place} {w : Option Held}
    (hp : s.put p w = some t) (hw : ∀ v, w = some v → v.targets = none) : Refs ord old t :=
  h.put hp fun v hv ts ht _ => by rw [hw v hv] at ht; cases ht

theorem Refs.drop [Named] {s : Store} (h : Refs ord old s) (act : ActId) : Refs ord old (s.dropActivation act) :=
  fun r v hv ts ht => h r v (List.mem_filter.mp hv).1 ts ht

theorem Refs.bind [Named] {s : Store} (h : Refs ord old s) (a : ActId) (args : List (String × Held))
    (ha : ∀ z ∈ args, ∀ ts, z.2.targets = some ts → Limits ord old a z.1 ts z.2.support) :
    Refs ord old (bindArgs s a args) := by
  unfold bindArgs
  apply Joins.fold_inv (Refs ord old)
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
    {added : List RowEvent} (step : RowAdvance r row s a added next t) (h : Refs ord old s)
    (claim : ∀ w, RowEvent.access a (some w) ∈ added → a.claim = true → w.targets = none)
    (bind : ∀ root ts base, RowEvent.refBind root ts base ∈ added →
      ∃ b x, root = .binding b x ∧ Limits ord old b x ts base) : Refs ord old t := by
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

/-- What a running row installs, in a source body and in a library body: the
values its claims read have no targets, and a reference it records goes to a
binding of its own activation. -/
theorem row_installs {C : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hreal : R.RealizesOn on over) (run : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) (here : R.At m → on m := by realized_here) :
    (∀ acc w, RowEvent.access acc (some w) ∈ evs → acc.claim = true → w.targets = none) ∧
      ∀ r ts base, RowEvent.refBind r ts base ∈ evs → ∃ x, r = .binding f.act x := by
  rcases running_cases hreal run here with ⟨_, _, _, hz⟩ | library
  · unfold Realized.result at res
    rw [res] at hz
    obtain ⟨_, _, _, _, acts, leaves⟩ := stepRealizes_ok hz
    refine ⟨claims_plain acts, fun r ts base mem => ?_⟩
    have recs := (stepLeaves_parts leaves).refBindsMatch
    simp only [refBindsMatch, Bool.and_eq_true] at recs
    rcases matchRefRecords_origin recs.2 mem with ⟨_, _, eq, _⟩ | extra
    · exact ⟨_, eq⟩
    obtain ⟨_, _, _, _, eq⟩ := atomicBindMatches_root extra
    exact ⟨_, eq⟩
  · exact ⟨library.claims res, fun _ _ _ mem => (library.noBinds res mem).elim⟩

/-- The control of an atomic statement's beginning holds the object whose
state each binding of the statement refers to. -/
private theorem begun_state {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {store : Store} {act : ActId}
    {ctl : Control P} (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    {x : String} {q : RPlace Ty} {g : AtomicHead Ty}
    (last : evs.getLast? = some (.atomicBegin x q g)) :
    ∃ o hd n, ctl = .atomicBegin o hd n ∧ ∀ y ∈ (Ev.atomicBegin x q g).begun, ∃ i ∈ hd.held o,
      store.root? (.binding act y) = some (.ref ⟨.state i, []⟩) := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  cases ctl
  case atomicBegin o hd n =>
    simp only [last, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨_, ⟨⟨root, _⟩, len, zips⟩, _⟩ := hc
    refine ⟨o, hd, n, rfl, fun y hy => ?_⟩
    rcases Ev.mem_begun.mp hy with rfl | ⟨q', mem⟩
    · exact ⟨o, Atomic.mem_held.mpr (.inl rfl), root⟩
    · obtain ⟨i, held, both⟩ := zip_of_left len mem
      have here := List.all_eq_true.mp zips _ both
      simp only [Bool.and_eq_true, beq_iff_eq] at here
      exact ⟨i, Atomic.mem_held.mpr (.inr held), here.1⟩
  case create k w v dest n =>
    cases k <;> simp [last] at hc
  all_goals simp [last, Ev.goesOn, Ev.endsStep] at hc

/-- The row that begins an atomic statement installs a reference for each of
its bindings, to the state of an object it begins on, and the store it leaves
holds those. A record of another root is bounded. -/
private theorem beginRefs [Named] [Code C P] (d : RowWhole C P Ty) (free : ∀ c, ¬ old d.f.act c) (h : Refs d.R.order old d.m.store) {x : String}
    {q : RPlace Ty} {g : AtomicHead Ty} (last : d.node.evs.getLast? = some (.atomicBegin x q g))
    (named : ∀ o hd n, d.ctl = .atomicBegin o hd n → ∀ i ∈ hd.held o, Named.admits i) :
    Refs d.R.order old d.store ∧ ∀ r ts base, RowEvent.refBind r ts base ∈ d.events →
      (∃ b y, r = .binding b y ∧ Limits d.R.order old b y ts base) ∨
        atomicBindMatches d.f.act d.node.evs r ts base = true ∧
        ∃ o hd n, d.ctl = .atomicBegin o hd n ∧ ∃ i ∈ hd.held o, d.store.root? r = some (.ref ⟨.state i, []⟩) := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨o, hd, n, ctl, state⟩ := begun_state acts.2 last
  have clean : (d.store.roots.map Prod.fst).Nodup :=
    (Reachability.Clean.row _ ⟨d.runs.2.2.1.wellFormed.2.1, d.runs.2.2.1.activationIds_nodup⟩ d.result).1
  have only : d.node.evs = [.atomicBegin x q g] := by
    have alone : d.node.evs.any Ev.standsAlone = true :=
      List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? last, rfl⟩
    have formed := d.toRowRun.binding_formed
    simp only [nodeFormed, Bool.and_eq_true, alone, Bool.not_true, Bool.false_or, beq_iff_eq] at formed
    obtain ⟨ev, one⟩ := List.length_eq_one_iff.mp formed.1.1.2
    have eq : ev = .atomicBegin x q g := by simpa [one] using last
    rw [one, eq]
  have made : ∀ (w : RowAccess d.toRowRun) {r : Root} {ts : List Place} {base : RefSupport},
      RowEvent.refBind r ts base ∈ w.added → (∃ b y, r = .binding b y ∧ Limits d.R.order old b y ts base) ∨
        ((∃ y ∈ (Ev.atomicBegin x q g).begun, r = .binding d.f.act y) ∧
          atomicBindMatches d.f.act d.node.evs r ts base = true) := by
    intro w r ts base record
    rcases d.source_records.2 w _ _ _ record with atm | ⟨pre, e, post, i, name, events, binder, _, _⟩
    · obtain ⟨y, p, last', begun, hr⟩ := atomicBindMatches_root atm
      obtain rfl := Option.some.inj (last'.symm.trans last)
      exact .inr ⟨⟨y, begun, hr⟩, atm⟩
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
    rcases made w record with bounded | ⟨⟨y, begun, rfl⟩, atm⟩
    · exact .inl bounded
    · exact .inr ⟨atm, o, hd, n, ctl, state y begun⟩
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
  rcases made w record with bounded | ⟨⟨y, begun, hr⟩, atm⟩
  · exact bounded
  · obtain ⟨i, held, state⟩ := state y begun
    refine ⟨d.f.act, _, hr, atomic_targets free (fun o' eq => ?_) atm⟩
    have look := Store.root?_of_mem clean hv
    rw [hr, state] at look
    cases look
    cases ht
    cases eq
    exact named _ _ _ ctl i held

def RecordsIn [Named] (ord : ActOrder) (old : ActId → ActId → Prop) (es : List RowEvent) : Prop :=
  ∀ r ts base, RowEvent.refBind r ts base ∈ es → ∃ b x, r = .binding b x ∧ Limits ord old b x ts base

theorem RecordsIn.selectors [Named] {es prior : List RowEvent} {act : ActId}
    {x : String} {ks : List Place} (records : RecordsIn ord old es) (earlier : prior <+: es)
    (lookup : boundSelectors act prior x = some ks) : Keys ord act ks := by
  unfold boundSelectors at lookup
  obtain ⟨event, mem, got⟩ := List.exists_of_findSome?_eq_some lookup
  have member := earlier.subset (List.mem_reverse.mp mem)
  cases event with
  | access => cases got
  | refBind root ts support =>
    obtain ⟨b, y, rfl, lim⟩ := records _ _ _ member
    change (if b == act && y == x then some support.selectors else none) = some ks at got
    split at got
    · rename_i cond
      simp only [Bool.and_eq_true, beq_iff_eq] at cond
      cases got
      rw [← cond.1]
      exact lim.2.1
    · cases got

/-- The row of an ordinary node that begins no atomic statement: each reference
it writes and records was formed in a snapshot of the row before the write, which is closed by induction on the
number of accesses (`RowRun.source_records`). -/
private theorem runRefs [n : Named] [Code C P] (d : RowWhole C P Ty)
    (reg : ∀ n u, d.snapshot n = some u → TypedCut d.R d.st u) (free : ∀ c, ¬ old d.f.act c) (h : Refs d.R.order old d.m.store)
    (quiet : ∀ x q g, d.node.evs.getLast? ≠ some (.atomicBegin x q g)) : Refs d.R.order old d.store ∧ RecordsIn d.R.order old d.events := by
  have records := d.source_records
  have claims := claims_plain d.stepChecks.1
  suffices key : (∀ k s', k ≤ (RowEvent.accesses d.events).length → d.snapshot k = some s' → Refs d.R.order old s') ∧
      Refs d.R.order old d.store ∧ RecordsIn d.R.order old d.events from key.2
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun s acc => (∀ k s', k ≤ (RowEvent.accesses acc).length → d.snapshot k = some s' → Refs d.R.order old s') ∧
      Refs d.R.order old s ∧ RecordsIn d.R.order old acc) ⟨?_, h, fun _ _ _ none_ => absurd none_ List.not_mem_nil⟩ ?_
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
    have bound : ∀ root ts base, RowEvent.refBind root ts base ∈ added →
        ∃ b x, root = .binding b x ∧ Limits d.R.order old b x ts base := by
      intro root ts base hm
      rcases records.2 x root ts base hm with atm | ⟨pre, e, post, i, name, events, binder, hr, src⟩
      · obtain ⟨_, _, last, begun, _⟩ := atomicBindMatches_root atm
        obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun begun
        exact absurd last (quiet _ _ _)
      · have written := d.source_name_written (x := name)
          (List.mem_flatMap.mpr ⟨e, by simp [events], List.mem_of_getElem? binder⟩)
        have entry := RowPrefixReferencesProof.name_not_special written
        obtain ⟨le, hpos, _, s0, sel, reads, hsnap, hcap, hrec, hsel⟩ := src
        have hle' : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length := by omega
        have hle : (d.captures pre).accesses ≤ (RowEvent.accesses acc).length := hle'
        obtain ⟨snap, prior, boundary⟩ := d.boundary_exists pre ⟨e :: post, events.symm⟩
        have pos := d.position_of_boundary pre snap prior boundary
        have same : snap = s0 := Option.some.inj (pos.2.2.2.1.symm.trans hsnap)
        subst snap
        have bound := List.mem_of_getElem? binder
        obtain ⟨p, chosen, _, _, captured, _, _, ⟨_, _, layout⟩, _⟩ :=
          d.formation_checked events boundary name bound
        have sameSel : chosen = sel :=
          congrArg (fun pair => pair.2.1) (Option.some.inj (captured.symm.trans hcap))
        subst chosen
        have caps : ∀ y ∈ (d.captures pre).refs, @Selected n.walk d.R.order d.f.act y.2 := by
          letI : Named := n.walk
          exact captures_selected (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
            (before := d.snapshot) (Le.refl d.f.act) pre ⟨d.input, 0, 0, []⟩
            (fun _ hy => by simp [CaptureState.refs] at hy)
            (fun k now hk hn => Refs.walk (n := n) (q.1 k now (Nat.le_trans hk hle) hn) d.f.act)
        have snapRefs := q.1 _ _ hle hsnap
        have raw : @Selected n.walk d.R.order d.f.act (some sel) := by
          letI : Named := n.walk
          exact formed_selected (Le.refl _) caps (fun u hu => by cases hu; exact Refs.walk (n := n) snapRefs _) hcap
        have restored := restore_selection d.toRowRun (p := p) (a := d.captures pre)
          (reg _ _ hsnap) (placed_of_source layout) raw
        refine ⟨d.f.act, name, hr, recordSel_targets hrec restored, ?_, by simp [entry], fun c hc => (free c hc).elim⟩
        rw [hsel]
        refine captureSelectors_keys d.toRowRun events boundary (reg _ _ hsnap) snapRefs caps ?_
        intro r ks lookup
        have listed : name ∈ d.node.evs.flatMap Ev.boundRefs :=
          List.mem_flatMap.mpr ⟨e, by simp [events], bound⟩
        rw [← d.selectors_captured boundary (d.source_not_atomic listed)] at lookup
        have earlier : prior <+: acc := RowPrefix.prefix_of_le d.f.point boundary.2.2.choose_spec.1 path
          (by rw [← pos.2.1]; exact hle)
        exact q.2.2.selectors earlier lookup
    have ht : Refs d.R.order old t := advance_refs step q.2.1 (fun w hm hc => claims a w (inEvents _ hm) hc) bound
    refine ⟨fun k s' hk hs => ?_, ht, fun root ts base hm =>
      (List.mem_append.mp hm).elim (q.2.2 root ts base) (bound root ts base)⟩
    rw [count] at hk
    rcases Nat.lt_or_eq_of_le hk with lt | eq
    · exact q.1 k s' (Nat.le_of_lt_succ lt) hs
    · have hb : d.snapshot (RowEvent.accesses (acc ++ added)).length = some t :=
        (RowPrefix.step path step).storeBefore
      rw [count, ← eq] at hb
      have same := hs.symm.trans hb
      cases same
      exact ht

/-- A running row installs only references its store admits. -/
private theorem rowRecords [Named] [Code C P] {R : SeqRun C P Ty} {m : Machine P} {sid : StrandId}
    {st : Strand P} {f : Frame P} {t : Store} {evs : List RowEvent} {ctl : Control P}
    {K : Machine P → Prop} (h : R.ReachedWith K m) (run : R.Running m sid st f)
    (reg : ∀ n u, rowStoreBefore R.code m st f n = some u → TypedCut R st u)
    (free : ∀ c, ¬ old f.act c) (refs : Refs R.order old m.store)
    (named : ∀ o hd n, ctl = .atomicBegin o hd n → ∀ i ∈ hd.held o, Named.admits i)
    (res : R.result m st f = .ok t evs ctl) :
    Refs R.order old t ∧ ∀ r ts base, RowEvent.refBind r ts base ∈ evs → (∃ b x, r = .binding b x ∧ Limits R.order old b x ts base) ∨
      ∃ evs : List (Ev Ty), atomicBindMatches f.act evs r ts base = true ∧
        ∃ o hd n, ctl = .atomicBegin o hd n ∧ ∃ i ∈ hd.held o, t.root? r = some (.ref ⟨.state i, []⟩) := by
  rcases running_cases h.1 run with ⟨fn, j, hn, hz⟩ | library
  case inr =>
    refine ⟨fun r v mem ts ht => ?_, fun _ _ _ mem => (library.noBinds res mem).elim⟩
    have clean := (Reachability.Clean.row _ ⟨h.2.2.1.wellFormed.2.1, h.2.2.1.activationIds_nodup⟩ res).1
    have path : ∃ row, RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row t evs := by
      refine execRow_induction _ _ _ _ _ _ res (fun s acc => ∃ row,
        RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row s acc) ⟨_, .entry⟩ ?_
      exact fun path step _ _ => ⟨_, .step path step⟩
    obtain ⟨_, path⟩ := path
    have plain a (value : Option Held) (hm : RowEvent.access a value ∈ evs) (claim : a.claim = true) :
        (value.bind Held.targets).isNone = true := by
      cases value with
      | none => rfl
      | some w => simp [library.claims res a w hm claim]
    rcases path.reference_origin plain (Store.root?_of_mem clean mem) ht with prior | record
    · exact refs r v (ov_root?_mem prior) ts ht
    · exact (library.noBinds res record).elim
  have res' := res
  unfold Realized.result at res'
  rw [res'] at hz
  obtain ⟨c, st0, node, hat, hx, hl⟩ := stepRealizes_ok hz
  obtain ⟨b, hb, hi, hnd, rfl⟩ := nodeAt?_some hat
  obtain ⟨_, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hnd
  let d : RowWhole C P Ty := StepRow.whole
    { R := R, m := m, strand := sid, st := st, f := f, fn := fn, j := j, b := b
      node := node, input := st0, output := _, store := t, events := evs, ctl := ctl
      runs := h.bare, running := run, point := hn, body := hb, atNode := hnd
      state := Realized.stateAt_of hb hi
      out := SeqRun.outAt_of (R := R) hb (pass.atNode lt).after
      result := res }
  by_cases begins : ∃ x q g, d.node.evs.getLast? = some (.atomicBegin x q g)
  · obtain ⟨_, _, _, last⟩ := begins
    obtain ⟨after, records⟩ := beginRefs d free refs last named
    refine ⟨after, fun r ts base mem => ?_⟩
    exact (records r ts base mem).imp_right fun proof => ⟨d.node.evs, proof⟩
  · obtain ⟨after, records⟩ := runRefs d
      (fun n u hn => reg n u (by rw [d.snapshot_eq] at hn; exact hn)) free refs fun x q g last => begins ⟨x, q, g, last⟩
    exact ⟨after, fun _ _ _ mem => .inl (records _ _ _ mem)⟩

/-! ## What a call or a start passes -/

private theorem copies [Named] {a : ActId} {xs ys : List Held} (len : xs.length = ys.length)
    (same : (xs.zip ys).all (fun (a, b) => a.sameRef b) = true)
    (hs : ∀ y ∈ ys, Bounded ord a y) : ∀ x ∈ xs, Bounded ord a x := by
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
private theorem paired [Named] {a : ActId} {b : Body Ty} {args : List (String × Held)}
    (he : entriesPaired b args = true)
    (hf : ∀ v ∈ (args.take b.params.length).map Prod.snd, Bounded ord a v) :
    ∀ z ∈ args, Bounded ord a z.2 := by
  simp only [entriesPaired, Bool.and_eq_true, beq_iff_eq] at he
  have tail : ∀ y ∈ (args.drop b.params.length).map Prod.snd, Bounded ord a y := by
    apply copies he.1 he.2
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

omit [DecidableEq Ty] in
private theorem entries [Named] {a : ActId} {b : Body Ty} {args : List (String × Held)}
    (he : entryArgsMatch b args = true)
    (hf : ∀ v ∈ (args.take b.params.length).map Prod.snd, Bounded ord a v) :
    ∀ z ∈ args, Bounded ord a z.2 := by
  simp only [entryArgsMatch, Bool.and_eq_true] at he
  exact paired he.2 hf

private theorem args_of [Named] {a : ActId} {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId}
    {sa : AState Ty} (post : Closed ord a store) (keys : KeysClosed ord a store) (ha : Le ord act a) :
    ∀ {tys : List Ty} {written : List (Arg Ty)} {vs : List Held},
      argsMatch c val store act sa tys written vs = true → ∀ v ∈ vs, Bounded ord a v := by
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
        have pair : Bounded ord a v ∧ argsMatch c val store act sa tys rest vs = true := by
          cases arg with
          | own =>
            cases v <;> simp only [argsMatch, Bool.and_eq_true] at hm
            · exact ⟨Bounded.owned _, hm.2⟩
            · cases hm.1
            · cases hm.1
          | ref p =>
            simp only [argsMatch, Bool.and_eq_true] at hm
            refine ⟨⟨?_, argSelectors_keys post keys ha hm.1.2.2.2⟩, hm.2⟩
            have hl := hm.1.1.1.1.2
            cases ht : v.targets with
            | none => simp [ht] at hl
            | some qs =>
              simp only [ht, List.any_eq_true] at hl
              obtain ⟨l, _, he⟩ := hl
              exact (selected_iff ht).mpr (location_of post.1 (post.path ha l.known) (argLoc_parts he).2)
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

/-! ### What a self-tail transfer passes -/

/-- To use the inclusive selection lemmas at a strict bound, give a
different activation the same rank. A binding strictly below the bound is
still accessible there, while the activation being replaced is not. -/
private theorem below_level [Named] (ord : ActOrder) (act : ActId) :
    ∃ (cut : ActOrder) (a : ActId), (∀ r, Below ord act r → Before cut a r) ∧
      ∀ r, Before cut a r → ∀ x, r ≠ .binding act x := by
  let a : ActId := (act.1, act.2 + 1)
  have ne : act ≠ a := fun eq => Nat.ne_of_lt (Nat.lt_succ_self act.2) (congrArg Prod.snd eq)
  have first : ([], 0) ≠ a := by simp [a]
  let cut : ActOrder := ⟨ord.home, fun b => if b = a then ord.rank act else ord.rank b, by
    intro b
    rw [ite_eq_right first]
    split <;> exact ord.first _⟩
  refine ⟨cut, a, ?_, ?_⟩
  · intro r h
    cases r with
    | binding b x =>
      refine ⟨h.1.1, ?_⟩
      by_cases eq : b = a
      · exact .inl eq
      · exact .inr (by simpa [cut, eq] using h.2 b x rfl)
    | _ => exact h.1
  · rintro _ h x rfl
    rcases h.2 with eq | lt
    · exact ne eq
    · simp [cut, ne] at lt

theorem Before.strict [Named] {r : Root} {a : ActId} (h : Before ord a r)
    (off : ∀ x, r ≠ .binding a x) : Below ord a r := by
  refine ⟨h, ?_⟩
  rintro b x rfl
  exact h.2.resolve_left fun eq => off x (by rw [eq])

theorem Below.off [Named] {r : Root} {a : ActId} (h : Below ord a r) : ∀ x, r ≠ .binding a x := by
  rintro x rfl
  exact Nat.lt_irrefl _ (h.2 _ x rfl)

/-- An entry copy's selection lies below its activation. -/
theorem Refs.entry [Named] {s : Store} (h : Refs ord old s) {act a : ActId} {cut : ActOrder} (low : ∀ r, Below ord act r → Before cut a r)
    {x : String} {v : Held} (hv : s.root? (.binding act (entryName x)) = some v) : Bounded cut a v := by
  cases ht : v.targets with
  | none =>
    refine ⟨Selected.of_none ht, ?_⟩
    cases v <;> simp [Held.targets] at ht
    intro q hq
    simp [Held.selectors] at hq
  | some ts =>
    obtain ⟨b, y, eq, tg, keys, strict, _⟩ := h _ _ (ov_root?_mem hv) ts ht
    obtain ⟨rfl, rfl⟩ := Root.binding.inj eq
    obtain ⟨places, sup⟩ := strict (ov_isEntryName x)
    have apart : ∀ q : Place, outsideAct act q = true → ∀ z, q.root ≠ .binding act z := by
      intro q out z same
      simp [outsideAct, same] at out
    refine ⟨(selected_iff ht).mpr ⟨fun q hq => low _ ((tg.1 q hq).strict (apart q (List.all_eq_true.mp places q hq))),
      fun p hp => low _ ((tg.2 p hp).strict ?_)⟩,
      fun q hq => low _ ((keys q hq).strict (apart q (List.all_eq_true.mp sup q (List.mem_append_right _ hq))))⟩
    exact apart p.toPlace (List.all_eq_true.mp sup _
      (List.mem_append_left _ (List.mem_map.mpr ⟨p, Option.mem_toList.mpr hp, rfl⟩)))

omit [DecidableEq Ty] in
/-- A location under a reference parameter's target has the parameter's
root. -/
theorem param_known {l : Loc Ty} (h : l.fromRefParam = true) :
    ∃ x, l.known.root = .refParam x ∧ l.root = .refParam x := by
  cases l with
  | path p =>
    obtain ⟨r, _⟩ := p
    cases r <;> first | exact ⟨_, rfl, rfl⟩ | simp [Loc.fromRefParam] at h
  | cover p _ _ _ =>
    obtain ⟨r, _⟩ := p
    cases r <;> first | exact ⟨_, rfl, rfl⟩ | simp [Loc.fromRefParam] at h

/-- What a self-tail call's arguments name lies below its activation, since
each is formed from reference parameters alone (`tailArgsFromParams`)
[FN-10]. -/
private theorem tail_args [Named] {c : Ctx Ty} {val : Valuation} {store : Store} (reg : Registered store) {act a : ActId} {sa : AState Ty}
    (refs : Refs ord old store) {cut : ActOrder} (low : ∀ r, Below ord act r → Before cut a r) :
    ∀ {tys : List Ty} {written : List (Arg Ty)} {vs : List Held},
      (∀ p, Arg.ref p ∈ written → (resolve sa p).all Loc.fromRefParam = true ∧
        (dependenciesOf sa p).all (fun d => d.selector.fromRefParam) = true) →
      argsMatch c val store act sa tys written vs = true → ∀ v ∈ vs, Bounded cut a v := by
  have inherits : ∀ {q : Place} {x : String}, inheritedSelector store act q (.refParam x) = true →
      Before cut a q.root := by
    intro q x h
    cases hs : store.root? (.binding act (entryName x)) with
    | none => simp [inheritedSelector, hs] at h
    | some v =>
      have hq : q ∈ v.selectors := by simpa [inheritedSelector, hs] using h
      exact (refs.entry low hs).2 q hq
  have direct : ∀ {l : Loc Ty} {q : Place} {x : String}, l.known.root = .refParam x →
      argLocHolds c.tc val (formationStore store store act l.known.root) act l [q] none = true →
      Before cut a q.root := by
    intro l q x known h
    obtain ⟨plain, holds⟩ := argLoc_parts h
    refine (location_of (reg.formation _ _) (plain_path (reg.formation _ _) ?_ plain) holds).1 q List.mem_cons_self
    rw [known]
    simp only [formationStore, rootSel, Store.root?_setRoot_self]
    split
    · rename_i q found
      exact (refs.entry low found).1
    · rename_i b es found
      exact (refs.entry low found).1
    · trivial
  have crossed : ∀ {l : Loc Ty} {q : Place} {x : String}, l.known.root = .refParam x →
      selectorCrossed c.tc val store store act q l = true → Before cut a q.root := by
    intro l q x known h
    obtain ⟨k, part, holds⟩ := any_witness h
    exact direct ((Loc.handle_root part).trans known) holds
  intro tys
  induction tys with
  | nil =>
    intro written vs _ hm
    cases written <;> cases vs <;> simp [argsMatch] at hm ⊢
  | cons ty tys ih =>
    intro written vs params hm
    cases written with
    | nil => cases hm
    | cons arg rest =>
      cases vs with
      | nil => simp
      | cons v vs =>
        have pair : Bounded cut a v ∧ argsMatch c val store act sa tys rest vs = true := by
          cases arg with
          | own =>
            cases v <;> simp only [argsMatch, Bool.and_eq_true] at hm
            · exact ⟨Bounded.owned _, hm.2⟩
            · cases hm.1
            · cases hm.1
          | ref p =>
            obtain ⟨located, depends⟩ := params p List.mem_cons_self
            simp only [argsMatch, Bool.and_eq_true] at hm
            refine ⟨⟨?_, fun q hq => ?_⟩, hm.2⟩
            · have hl := hm.1.1.1.1.2
              cases ht : v.targets with
              | none => simp [ht] at hl
              | some qs =>
                simp only [ht, List.any_eq_true] at hl
                obtain ⟨l, mem, he⟩ := hl
                obtain ⟨x, root, _⟩ := param_known (List.all_eq_true.mp located l mem)
                obtain ⟨plain, holds⟩ := argLoc_parts he
                refine (selected_iff ht).mpr (location_of reg (plain_path reg ?_ plain) holds)
                rw [root]
                simp only [rootSel]
                split
                · rename_i q found
                  exact (refs.entry low found).1
                · rename_i b es found
                  exact (refs.entry low found).1
                · trivial
            · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hm.1.2.2.2 q hq) with target | dependency
              · obtain ⟨l, mem, inherited⟩ := List.any_eq_true.mp target
                obtain ⟨x, known, root⟩ := param_known (List.all_eq_true.mp located l mem)
                rcases Bool.or_eq_true_iff.mp inherited with prev | handle
                · rw [root] at prev
                  exact inherits prev
                · exact crossed known handle
              · obtain ⟨dep, mem, found⟩ := List.any_eq_true.mp dependency
                obtain ⟨x, known, root⟩ := param_known (List.all_eq_true.mp depends dep mem)
                rcases Bool.or_eq_true_iff.mp found with found | handle
                · rcases Bool.or_eq_true_iff.mp found with inherited | key
                  · rw [root] at inherited
                    exact inherits inherited
                  · exact direct known key
                · exact crossed known handle
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact pair.1
        · exact ih (fun p hp => params p (List.mem_cons_of_mem _ hp)) pair.2 w hw

/-- What a program's form says of the arguments of a node's self-tail
call. -/
theorem tail_params [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (real : R.RealizesOn on over) {fn j : Nat} {c : Ctx Ty}
    {st0 : AState Ty} {node : Node Ty} (hat : nodeAt? R.tc R.prog R.pr fn j = some (c, st0, node))
    {st : AState Ty} {written : List (Arg Ty)} (first : tailCallArgs c st0 node.evs = some (st, written)) :
    ∀ p, Arg.ref p ∈ written → (resolve st p).all Loc.fromRefParam = true ∧
      (dependenciesOf st p).all (fun d => d.selector.fromRefParam) = true := by
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some hat
  obtain ⟨pre, f, ws, d, post, events, rfl⟩ := RowPrefixReferencesProof.first_tail first
  have checked := ReleaseOwners.check_at _ real.2.2.2.2.1 hb hn (Realized.stateAt_of hb hi) events
  intro p hp
  have one := List.all_eq_true.mp checked (.ref p) hp
  exact Bool.and_eq_true_iff.mp one

/-- What a step's control passes a new activation: a call's arguments and
the destinations it saves, bounded by the calling activation; the places a
host call names, where its outcome goes and those the host may write, bounded
alike; a self-tail transfer's arguments, whose references lie below the
activation it replaces; a start's values, which hold no reference. -/
def Push [Named] (ord : ActOrder) (a : ActId) : Control P → Prop
  | .call _ args dests _ => (∀ z ∈ args, Bounded ord a z.2) ∧ ∀ d ∈ dests, Before ord a d.root
  | .host _ _ _ dest writes _ => ∀ q ∈ dest :: writes, Before ord a q.root
  | .tail _ args _ => ∀ z ∈ args, Bounded ord a z.2 ∧
      ∀ ts, z.2.targets = some ts → ExitFacts.rootsOf ts z.2.support (Below ord a)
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
    {y : Place × Option Ty} (bounded : ∀ v ∈ hs, Bounded ord a v) (h : y ∈ hostWriteTargets tc cb hs) :
    Before ord a y.1.root := by
  obtain ⟨v, hv, e, _, hq⟩ := host_write_target h
  obtain ⟨x, hx, eq⟩ := heldRowPlaces_target hq
  rw [eq]
  show Before ord a x.root
  cases ht : v.targets with
  | none => simp [ht] at hx
  | some ts =>
    rw [ht] at hx
    exact ((selected_iff ht).mp (bounded v hv).1).1 x hx

/-- An update may write through a reference, so its destination is read in
the store after the row. -/
private theorem pushOf [Named] {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent} {store : Store}
    {act : ActId} {ctl : Control P} (reg : Registered store) (refs : Refs ord old store)
    (tail : ∀ st written, tailCallArgs c st0 evs = some (st, written) →
      ∀ p, Arg.ref p ∈ written → (resolve st p).all Loc.fromRefParam = true ∧
        (dependenciesOf st p).all (fun d => d.selector.fromRefParam) = true)
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    (hm : callArgsMatch c prog val store act st0 evs rows ctl = true) : Push ord act ctl := by
  have post := refs.closed act reg
  have keys := refs.keys act
  cases ctl <;> try exact True.intro
  case host name args waits dest writes n =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨_, last⟩ := controlMatches_host hc
      rcases last with ⟨_, _, _, x, _, _, rfl⟩ | ⟨p, _, _, _, _, _, target⟩
      · exact Le.refl act
      · obtain ⟨l, _, hq⟩ := List.any_eq_true.mp target
        exact place_of post.1 (post.path (Le.refl act) l.known) (Bool.and_eq_true_iff.mp hq).1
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
          exact place_of post.1 (post.path (Le.refl act) l.known) (Bool.and_eq_true_iff.mp hq).1
        · simp at hd
    · cases hh
  case tail entry args rel =>
    cases first : tailCallArgs c st0 evs with
    | none => simp [callArgsMatch, first] at hm
    | some at' =>
      obtain ⟨st, written⟩ := at'
      simp only [callArgsMatch, first, Option.any_some, Bool.and_eq_true] at hm
      obtain ⟨cut, a, low, off⟩ := below_level ord act
      have near := paired hm.2 (args_of post keys (Le.refl act) hm.1)
      have far := paired hm.2 (tail_args reg refs low (tail st written first) hm.1)
      intro z hz
      refine ⟨near z hz, fun ts ht => ?_⟩
      have nearT := (selected_iff ht).mp (near z hz).1
      have farT := (selected_iff ht).mp (far z hz).1
      refine ⟨fun q hq => (nearT.1 q hq).strict (off _ (farT.1 q hq)), fun q hq => ?_⟩
      rcases List.mem_append.mp hq with hb | hk
      · obtain ⟨b, mem, rfl⟩ := List.mem_map.mp hb
        have base := Option.mem_toList.mp mem
        exact (nearT.2 b base).strict (off _ (farT.2 b base))
      · exact ((near z hz).2 q hk).strict (off _ ((far z hz).2 q hk))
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

/-- What a running row's control passes and saves, from the bound on the
references in the store the row leaves. A library body's control passes no
argument and saves no destination. -/
private theorem pushRow [Named] {C : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P} {sid : StrandId}
    {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {K : Machine P → Prop} (h : R.ReachedWith K m) (run : R.Running m sid st f)
    (res : R.result m st f = .ok store evs ctl) (reg : Registered store)
    (refs : Refs R.order old store) : Push R.order f.act ctl := by
  rcases running_cases h.1 run with ⟨_, _, _, hz⟩ | library
  · unfold Realized.result at res
    rw [res] at hz
    obtain ⟨_, _, _, hat, acts, leaves⟩ := stepRealizes_ok hz
    simp only [stepActs, Bool.and_eq_true] at acts
    exact pushOf reg refs (fun _ _ => tail_params h.1 hat) acts.2 (stepLeaves_parts leaves).callArgsMatch
  · have control := library.control res
    cases ctl <;> first | exact True.intro | exact (Bool.false_ne_true control).elim

end

/-! ## The frames of one strand -/

/-- Where the activations of a stack decrease, a frame is the first of the
stack with its own. -/
theorem find_frame {rank : ActId → Nat} : ∀ {fs : List (Frame P)},
    fs.Pairwise (fun f g => rank g.act < rank f.act) →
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
theorem own_declared {R : SeqRun C P Ty} {fs : List (Frame P)} {u : Store} {fn j : Nat} {rank : ActId → Nat}
    (order : fs.Pairwise (fun f g => rank g.act < rank f.act)) {g : Frame P} (hg : g ∈ fs)
    {x : String} {T : Ty} (typed : R.rootTy fs u (.binding g.act x) = some T) {b : Body Ty}
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) : b.decl? x = some (T, .own) := by
  simp only [SeqRun.rootTy, stackRootTy, find_frame order g hg, point, Option.bind_some, body] at typed
  split at typed
  · rename_i t decl
    cases typed
    exact decl
  · cases typed

/-- The frames of one strand: the strand that runs a frame's origin runs its
activation, the destinations it saves lie strictly below its activation, and
the frames below it are earlier activations of the same strand. -/
def Frames [Named] (ord : ActOrder) : List (Frame P) → Prop
  | [] => True
  | f :: fs => ord.home f.origin = ord.home f.act.1 ∧ (∀ d ∈ f.dests, Below ord f.act d.root) ∧
      (∀ g ∈ fs, ord.home g.act.1 = ord.home f.act.1 ∧ ord.rank g.act < ord.rank f.act) ∧ Frames ord fs

theorem Frames.order [Named] {fs : List (Frame P)} (h : Frames ord fs) :
    fs.Pairwise (fun f g => ord.home g.act.1 = ord.home f.act.1 ∧ ord.rank g.act < ord.rank f.act) := by
  induction fs with
  | nil => exact .nil
  | cons _ _ ih =>
    obtain ⟨_, _, older, rest⟩ := h
    exact List.pairwise_cons.mpr ⟨older, ih rest⟩

theorem Frames.origins [Named] {fs : List (Frame P)} (h : Frames ord fs) :
    ∀ g ∈ fs, ord.home g.origin = ord.home g.act.1 := by
  induction fs with
  | nil => intro g hg; cases hg
  | cons x xs ih =>
    intro g hg
    obtain ⟨origin, _, _, rest⟩ := h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact origin
    · exact ih rest g hg

theorem Frames.dests [Named] {fs : List (Frame P)} (h : Frames ord fs) :
    ∀ g ∈ fs, ∀ d ∈ g.dests, Below ord g.act d.root := by
  induction fs with
  | nil => intro g hg; cases hg
  | cons x xs ih =>
    intro g hg
    obtain ⟨_, hd, _, rest⟩ := h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hd
    · exact ih rest g hg

theorem Refs.outside [Named] {s : Store} (h : Refs ord old s) {a f : ActId} (e : ord.home a.1 = ord.home f.1) (lt : ord.rank a < ord.rank f)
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

theorem Frames.ordered [Named] {s : Store} {fs : List (Frame P)} (h : Frames ord fs) (refs : Refs ord old s) :
    StackOrdered s fs := by
  intro younger g older cut
  have tail : Frames ord (g :: older) := by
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

/-- Activation `a` ended below frame `g`, which took its place above the
frames `rest`: it is newer than theirs, and the places `g` returns to lie
below it. -/
def Replaced [Named] (ord : ActOrder) (a : ActId) (g : Frame P) (rest : List (Frame P)) : Prop :=
  ord.home a.1 = ord.home g.act.1 ∧ ord.rank a < ord.rank g.act ∧ (∀ h ∈ rest, ord.rank h.act < ord.rank a) ∧ ∀ d ∈ g.dests, Below ord a d.root

/-- What one strand keeps: the order of its frames, each frame's activation
counted by its origin, a completed context's result holding no reference, the
place of an activation a self-tail transfer replaced while its end is owed, and
no frame or such activation of the root context below activation `low`. -/
structure Stack [Named] (low : Nat) (ord : ActOrder) (cnt : StrandId → Counts) (x : Strand P) : Prop where
  frames : Frames ord x.frames
  counted : ∀ g ∈ x.frames, g.act.2 < (cnt g.act.1).acts
  above : ∀ g ∈ x.frames, ord.rank g.act < ord.rank (g.origin, (cnt g.origin).acts)
  result : ∀ v, x.result = some v → v.targets = none
  replaced : ∀ a g rest, Pending.drop a ∈ x.pending → x.frames = g :: rest →
    Replaced ord a g rest ∧ (a.1 = [] → low ≤ a.2)
  floor : low ≤ (cnt []).acts ∧ ∀ g ∈ x.frames, g.act.1 = [] → low ≤ g.act.2

def Owes (xs : List (Strand P)) (b a : ActId) : Prop :=
  ∃ x ∈ xs, ∃ g rest, x.frames = g :: rest ∧ g.act = b ∧ Pending.drop a ∈ x.pending

theorem Stack.grow [Named] {low : Nat} {cnt cnt' : StrandId → Counts} {x : Strand P} (law : ord.Lawful)
    (h : Stack low ord cnt x) (g : ∀ y, (cnt y).acts ≤ (cnt' y).acts) (one : ∀ y, 0 < (cnt y).acts) :
    Stack low ord cnt' x :=
  ⟨h.frames, fun k hk => Nat.lt_of_lt_of_le (h.counted k hk) (g _),
    fun k hk => Nat.lt_of_lt_of_le (h.above k hk) (law.mono _ (g _) (one _)), h.result, h.replaced,
    ⟨Nat.le_trans h.floor.1 (g _), h.floor.2⟩⟩

theorem Stack.congr [Named] {low : Nat} {cnt : StrandId → Counts} {x y : Strand P} (h : Stack low ord cnt x)
    (hf : y.frames = x.frames) (hr : y.result = x.result)
    (hp : ∀ a, Pending.drop a ∈ y.pending → Pending.drop a ∈ x.pending) : Stack low ord cnt y :=
  ⟨by rw [hf]; exact h.frames, fun k hk => h.counted k (by rw [← hf]; exact hk),
    fun k hk => h.above k (by rw [← hf]; exact hk), fun v hv => h.result v (by rw [← hr]; exact hv),
    fun a g rest mem eq => h.replaced a g rest (hp a mem) (hf.symm.trans eq),
    ⟨h.floor.1, fun k hk => h.floor.2 k (by rw [← hf]; exact hk)⟩⟩

/-- The running frame moved within its activation. -/
theorem Stack.top [Named] {low : Nat} {cnt : StrandId → Counts} {x y : Strand P} {f g : Frame P}
    {fs : List (Frame P)} (h : Stack low ord cnt x) (hx : x.frames = f :: fs) (hy : y.frames = g :: fs)
    (ha : g.act = f.act) (ho : g.origin = f.origin) (hd : g.dests = f.dests)
    (hr : y.result = x.result) (hp : ∀ a, Pending.drop a ∈ y.pending → Pending.drop a ∈ x.pending) :
    Stack low ord cnt y := by
  have hf := h.frames
  rw [hx] at hf
  obtain ⟨o, d, below, rest⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨h.floor.1, ?_⟩⟩
  · rw [hy]
    exact ⟨by rw [ho, ha]; exact o, by rw [hd, ha]; exact d, by rw [ha]; exact below, rest⟩
  · intro k hk
    rw [hy] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [ha]
      exact h.counted f (by rw [hx]; exact List.mem_cons_self)
    · exact h.counted k (by rw [hx]; exact List.mem_cons_of_mem _ hk)
  · intro k hk
    rw [hy] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [ha, ho]
      exact h.above f (by rw [hx]; exact List.mem_cons_self)
    · exact h.above k (by rw [hx]; exact List.mem_cons_of_mem _ hk)
  · rw [hr]
    exact h.result
  · intro a k ks mem eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj (hy.symm.trans eq)
    obtain ⟨⟨o', lt, above, ds⟩, from_⟩ := h.replaced a f fs (hp a mem) hx
    exact ⟨⟨by rw [ha]; exact o', by rw [ha]; exact lt, above, by rw [hd]; exact ds⟩, from_⟩
  · intro k hk
    rw [hy] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [ha]
      exact h.floor.2 f (by rw [hx]; exact List.mem_cons_self)
    · exact h.floor.2 k (by rw [hx]; exact List.mem_cons_of_mem _ hk)

private theorem stacks_set [Named] {low : Nat} {cnt : StrandId → Counts} {xs ys : List (Strand P)} {y : Strand P}
    (e : xs = ys) (old : ∀ x ∈ ys, Stack low ord cnt x) (new : Stack low ord cnt y) :
    ∀ x ∈ Strands.setL xs y, Stack low ord cnt x := by
  subst e
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  show Stack low ord cnt (if z.id == y.id then y else z)
  split
  · exact new
  · exact old z hz

/-- What every machine of a realized run keeps. -/
def Inv [Named] (low : Nat) (ord : ActOrder) (m : Machine P) : Prop :=
  Refs ord (Owes m.strands) m.store ∧ ∀ x ∈ m.strands, Stack low ord m.counts x

/-- A machine that replaced one strand and owes no end of a replaced
activation it did not owe before. -/
private theorem inv_set [Named] {low : Nat} {m u : Machine P} {xs : List (Strand P)} {y : Strand P}
    (h : u.strands = Strands.setL xs y) (e : xs = m.strands) (refs : Refs ord (Owes m.strands) u.store)
    (old : ∀ x ∈ m.strands, Stack low ord u.counts x) (new : Stack low ord u.counts y)
    (owed : ∀ a g rest, Pending.drop a ∈ y.pending → y.frames = g :: rest → Owes m.strands g.act a) :
    Inv low ord u := by
  refine ⟨refs.fewer fun b c owes => ?_, by rw [h]; exact stacks_set e old new⟩
  obtain ⟨x, hx, g, rest, frames, act, mem⟩ := owes
  rw [h, e] at hx
  obtain ⟨z, hz, eq⟩ := List.mem_map.mp hx
  have eq' : (if z.id == y.id then y else z) = x := eq
  split at eq'
  · subst eq'
    rw [← act]
    exact owed c g rest mem frames
  · subst eq'
    exact ⟨_, hz, g, rest, frames, act, mem⟩

/-- The object of an admitted frozen target, range base or selector is
already in the initial registry, with its actual kind. -/
theorem frozen_at_start [Code C P] {c : C} {o : ObjId}
    (admits : (Code.entryStart (P := P) c).admits (.frozen o)) :
    ∃ obj, (Machine.start c : Machine P).obj? o = some obj ∧ obj.kind = .frozen := by
  obtain ⟨i, x, rfl, get, kind⟩ := admits
  exact ⟨_, Machine.start_obj?_of_get get, kind⟩

private theorem inv_start [Named] [Code C P] (law : ord.Lawful) (root : ord.home [] = []) (c : C)
    (registered : ∀ o, (Machine.start c : Machine P).obj? o ≠ none → Named.admits o) :
    Inv (Code.entryStart (P := P) c).act.2 ord (Machine.start c : Machine P) := by
  have none : ∀ b a, ¬ Owes (Machine.start c : Machine P).strands b a := by
    rintro b a ⟨x, hx, _, _, _, _, mem⟩
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hx
    subst hx
    simp at mem
  refine ⟨?_, ?_⟩
  · intro r v hv ts ht
    obtain ⟨x, rfl, _⟩ := Machine.start_reference hv ht
    have older : ∀ q : Place, q ∈ ts ∨ q ∈ v.support.places →
        Before ord (Code.entryStart (P := P) c).act q.root ∧
          outsideAct (Code.entryStart (P := P) c).act q = true := by
      intro q hq
      have admits := Machine.start_admits hv ht hq
      cases at_ : q.root with
      | binding a y =>
        obtain ⟨rfl, mem⟩ := EntryStart.admits_binding admits at_
        rw [EntryStart.act_of_caller mem]
        refine ⟨⟨rfl, .inr (law.rises [] Nat.zero_lt_one (.inr root))⟩, ?_⟩
        simp [outsideAct, at_]
      | constant y => exact ⟨True.intro, by simp [outsideAct, at_]⟩
      | state o => rw [at_] at admits; exact admits.elim
      | word o => rw [at_] at admits; exact admits.elim
      | frozen o =>
        rw [at_] at admits
        obtain ⟨_, present, _⟩ := frozen_at_start admits
        refine ⟨Named.of_admits _ (registered _ ?_), by simp [outsideAct, at_]⟩
        rw [present]
        exact Option.some_ne_none _
    refine ⟨_, x, rfl, ⟨fun q hq => (older q (.inl hq)).1, fun b hb => (older b (.inr ?_)).1⟩,
      fun q hq => (older q (.inr (List.mem_append_right _ hq))).1,
      fun _ => ⟨List.all_eq_true.mpr fun q hq => (older q (.inl hq)).2,
        List.all_eq_true.mpr fun q hq => (older q (.inr hq)).2⟩, fun a ha => (none _ a ha).elim⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨b, Option.mem_toList.mpr hb, rfl⟩)
  · intro x hx
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hx
    subst hx
    have one := (Machine.start_acts (record := true) (EntryStart.act_mem (Code.entryStart (P := P) c))).2
    refine ⟨⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h, trivial⟩, ?_, ?_,
      fun _ h => by simp at h, fun _ _ _ h => by simp at h, ⟨Nat.le_of_lt one, ?_⟩⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact one
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact law.rises [] one (.inr root)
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

theorem Plain.trans {s t u : Store} (h : Plain s t) (k : Plain t u) : Plain s u := by
  induction k with
  | refl => exact h
  | put_plain _ hp hv ih => exact ih.put_plain hp hv
  | drop _ a ih => exact ih.drop a

theorem Refs.after [Named] {s t : Store} (h : Refs ord old s) (steps : Plain s t) : Refs ord old t := by
  induction steps with
  | refl => exact h
  | put_plain _ hp hv ih => exact ih.put_plain hp hv
  | drop _ a ih => exact ih.drop a

variable {initial : Store} {over : List ActId}

theorem Filled.drops {s : Store} (h : Filled over initial s) :
    Filled over initial (over.foldl Store.dropActivation s) :=
  Joins.fold_inv (Filled over initial) h (fun _ hy _ ha => hy.drop ha)

theorem Filled.lifecycle {m u : Machine P} (h : Filled over initial m.store) {sid : StrandId}
    {holding : List ObjId} {p : Place} {v : Held} (hw : lifecycleWrite m sid holding p v = .ok u)
    (hv : v.targets = none) : Filled over initial u.store := by
  simp only [lifecycleWrite] at hw
  split at hw
  · rename_i t hd hp
    cases hw
    rw [Machine.emit_store]
    exact h.put hp hv
  · cases hw

theorem Filled.pairs {sid : StrandId} {holding : List ObjId} :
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
          (by simp only [Machine.emit_store, setCounts_store]; exact h) hw) hw' (HostCalls.host_pairs (at' := id) vals).1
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

/-- A close empties the place of its handle and writes nothing else. -/
theorem Plain.close {m u : Machine P} {pend : List Pending} {p d : Place} {holding : List ObjId}
    {sid : StrandId}
    (h : Plain initial m.store) (hr : Kernel.close m sid holding p d = .ok (u, pend)) : Plain initial u.store :=
  h.put_plain (close_put hr).choose_spec.2 (fun _ e => by cases e)

/-- An object's root is not a binding, so even a close moving the entire
state into a receiver cannot install a reference. -/
theorem Refs.object [Named] {s : Store} (h : Refs ord old s) {k : ObjKind} {o : ObjId} {v : Held}
    (hg : s.get? ⟨k.root o, []⟩ = some v) : v.targets = none := by
  cases ht : v.targets with
  | none => rfl
  | some ts =>
    obtain ⟨_, _, eq, _⟩ := h _ _ (ov_root?_mem (r := k.root o) hg) ts ht
    cases k <;> cases eq

theorem Refs.life [Named] {m u : Machine P} {pend : List Pending} {o : ObjId} {recv : Option Place}
    {sid : StrandId} (h : Refs ord old m.store) (he : endOfLife m sid o recv = .ok (u, pend)) :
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
              refine Plain.put_plain ?_ hp (fun _ e => by cases e; exact (Held.received_targets _).trans (h.object hv))
              exact .put_plain .refl (Store.put_root _ _ none) (fun _ e => by cases e)

theorem Filled.joined {sid : StrandId} {r : StrandReach} (ids : List StrandId) :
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
private theorem control [Named] (law : ord.Lawful) {low : Nat} {env : Env} {m M1 u : Machine P} {x : Strand P} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (hc : applyControl env M1 x f callers ctl accs eff = .next u e)
    (hM1s : M1.strands = m.strands) (hM1c : ∀ o, M1.counts o = m.counts o) (refs : Refs ord (Owes m.strands) M1.store)
    (stacks : ∀ y ∈ m.strands, Stack low ord m.counts y) (grow : ∀ y, (m.counts y).acts ≤ (u.counts y).acts)
    (had : ∀ y, 0 < (m.counts y).acts) (pos : ∀ y, 0 < (u.counts y).acts)
    (homes : ∀ y ∈ u.strands, ord.home y.id = y.id) (hx : x.frames = f :: callers) (sx : Stack low ord m.counts x)
    (push : Push ord f.act ctl) (vals : HostCalls.supplied env m f.origin ctl)
    (idle : ∀ a, Pending.drop a ∉ x.pending)
    (fresh : ∀ z v, (Root.binding (f.origin, (M1.counts f.origin).acts) z, v) ∉ M1.store.roots)
    (ok : (ctl.realizable || ctl.concurrent) = true) : Inv low ord u := by
  have old : ∀ y ∈ m.strands, Stack low ord u.counts y := fun y hy => (stacks y hy).grow law grow had
  have sx' := sx.grow law grow had
  have hF := sx.frames
  rw [hx] at hF
  obtain ⟨ho, hd, below, rest⟩ := hF
  have top : ord.rank f.act < ord.rank (f.origin, (M1.counts f.origin).acts) := by
    rw [hM1c]
    exact sx.above f (by rw [hx]; exact List.mem_cons_self)
  have unused : ∀ c, ¬ Owes m.strands (f.origin, (M1.counts f.origin).acts) c := by
    rintro c ⟨y, hy, g, rest', frames, act, _⟩
    have lt := (stacks y hy).counted g (by rw [frames]; exact List.mem_cons_self)
    rw [act, ← hM1c] at lt
    exact Nat.lt_irrefl _ lt
  have begun : ∀ entry args rel, applyControl env M1 x f callers (.tail entry args rel) accs eff = .next u e →
      (M1.counts f.origin).acts < (u.counts f.origin).acts := by
    intro entry args rel hc
    simp only [applyControl] at hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases hc
    simp only [setStrand_counts, StepWalk.counts_setCounts] <;> omega
  have owed : ∀ {y : Strand P}, y.pending = x.pending → ∀ a g rest, Pending.drop a ∈ y.pending →
      y.frames = g :: rest → Owes m.strands g.act a := by
    intro y same a _ _ mem _
    rw [same] at mem
    exact (idle a mem).elim
  cases ctl
  case goto n =>
    simp only [applyControl] at hc
    cases hc
    exact inv_set (Strands.setStrand_strands _ _) hM1s refs old
      (sx'.top hx rfl rfl rfl rfl rfl fun _ h => h) (owed rfl)
  case scopeExit ends rel next =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      have none : ∀ a, Pending.drop a ∈ x.pending ++
          (rel.map fun (p, w) => (x.reached p, w)).map (fun (p, w) => Pending.release p w) →
          Pending.drop a ∈ x.pending := by
        intro a mem
        rcases List.mem_append.mp mem with old | new
        · exact old
        · obtain ⟨_, _, eq⟩ := List.mem_map.mp new
          cases eq
      refine inv_set (Strands.setStrand_strands _ _) ?_ ?_ old (sx'.top hx rfl rfl rfl rfl rfl none)
        fun a _ _ mem _ => (idle a (none a mem)).elim
      · split
        · exact hM1s
        · rw [Machine.emit_strands]
          exact hM1s
      · simp only [setStrand_store]
        split
        · exact refs
        · simpa only [Machine.emit_store] using refs
    · cases hc
  case call entry args dests resume =>
    simp only [applyControl] at hc
    cases hc
    have hpush : (∀ z ∈ args, Bounded ord f.act z.2) ∧ ∀ d ∈ dests, Before ord f.act d.root := push
    refine inv_set (Strands.setStrand_strands _ _)
      (by simp only [Strands.setCounts_strands, Machine.emit_strands, hM1s]) ?_ old
      ⟨⟨rfl, fun d hd' => (hpush.2 d hd').below ho.symm top, ?_, ho, hd, below, rest⟩, ?_, ?_,
          sx'.result, fun a _ _ mem _ => (idle a mem).elim, ⟨sx'.floor.1, ?_⟩⟩ (owed rfl)
    · simp only [setStrand_store, setCounts_store, Machine.emit_store]
      exact refs.bind _ args fun z hz _ ht =>
        Targets.passed (support := z.2.support) ((selected_iff (a := f.act) ht).mp (hpush.1 z hz).1)
          (hpush.1 z hz).2 ho.symm top z.1 fun c hc => (unused c hc).elim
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
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · refine law.rises _ ?_ (.inl (by rw [hM1c]; exact had _))
        simp only [setStrand_counts, StepWalk.counts_setCounts] <;> omega
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact sx'.above f (by rw [hx]; exact List.mem_cons_self)
        · exact sx'.above k (by rw [hx]; exact List.mem_cons_of_mem _ hk)
    · intro k hk root
      have here := sx.floor.2 f (by rw [hx]; exact List.mem_cons_self)
      rcases List.mem_cons.mp hk with rfl | hk
      · have root : f.origin = [] := root
        show low ≤ (M1.counts f.origin).acts
        rw [hM1c, root]
        exact sx.floor.1
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact here root
        · exact sx.floor.2 k (by rw [hx]; exact List.mem_cons_of_mem _ hk) root
  case tail entry args rel =>
    have hpush : ∀ z ∈ args, Bounded ord f.act z.2 ∧
        ∀ ts, z.2.targets = some ts → ExitFacts.rootsOf ts z.2.support (Below ord f.act) := push
    have strands := Strands.tail_strands hc
    have dropped : ∀ a, Pending.drop a ∈ x.pending ++ (rel.map fun z => (x.reached z.1, z.2)).map
        (fun z => Pending.release z.1 z.2) ++ [Pending.drop f.act] → a = f.act := by
      intro a mem
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact (idle a mem).elim
        · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
          cases eq
      · exact Pending.drop.inj (List.mem_singleton.mp mem)
    constructor
    · have wide : Refs ord (fun b c => Owes m.strands b c ∨
          (b = (f.origin, (M1.counts f.origin).acts) ∧ c = f.act)) u.store := by
        rw [Strands.tail_store hc]
        refine Refs.bind ?_ _ args fun z hz _ ht =>
          Targets.passed (support := z.2.support) ((selected_iff (a := f.act) ht).mp (hpush z hz).1.1)
            (hpush z hz).1.2 ho.symm top z.1 fun c hc => ?_
        · intro r v hv ts ht
          obtain ⟨b, y, eq, tg, keys, strict, owes⟩ := refs r v hv ts ht
          refine ⟨b, y, eq, tg, keys, strict, fun c hc => ?_⟩
          rcases hc with hc | ⟨rfl, _⟩
          · exact owes c hc
          · exact (fresh y v (eq ▸ hv)).elim
        · rcases hc with hc | ⟨_, rfl⟩
          · exact (unused c hc).elim
          · exact (hpush z hz).2 _ ht
      refine wide.fewer fun b c owes => ?_
      obtain ⟨y, hy, g, rest', frames, act, mem⟩ := owes
      rw [strands, hM1s] at hy
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp hy
      have eq' := eq
      split at eq'
      · subst eq'
        obtain ⟨rfl, _⟩ := List.cons.inj frames
        exact .inr ⟨act.symm, dropped c mem⟩
      · subst eq'
        exact .inl ⟨_, hz, g, rest', frames, act, mem⟩
    · rw [strands]
      refine stacks_set hM1s old ⟨⟨rfl, fun d hd' => (hd d hd').before.below ho.symm top, ?_, rest⟩, ?_, ?_,
        sx'.result, ?_, ⟨sx'.floor.1, ?_⟩⟩
      · intro k hk
        obtain ⟨e1, l1⟩ := below k hk
        exact ⟨e1.trans ho.symm, Nat.lt_trans l1 top⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact begun entry args rel hc
        · exact sx'.counted k (by rw [hx]; exact List.mem_cons_of_mem _ hk)
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact law.rises _ (begun entry args rel hc) (.inl (by rw [hM1c]; exact had _))
        · exact sx'.above k (by rw [hx]; exact List.mem_cons_of_mem _ hk)
      · intro a g rest' mem eq
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        rw [dropped a mem]
        exact ⟨⟨ho.symm, top, fun h hh => (below h hh).2, hd⟩,
          sx.floor.2 f (by rw [hx]; exact List.mem_cons_self)⟩
      · intro k hk root
        rcases List.mem_cons.mp hk with rfl | hk
        · have root : f.origin = [] := root
          show low ≤ (M1.counts f.origin).acts
          rw [hM1c, root]
          exact sx.floor.1
        · exact sx.floor.2 k (by rw [hx]; exact List.mem_cons_of_mem _ hk) root
  case ret r =>
    have after := refs.after (ret_store .refl hc)
    rcases Strands.ret_strands hc with h2 | ⟨_, res, hres, h2⟩ | ⟨_, _, _, h2⟩ | ⟨g, rest', hcn, h2⟩
    · exact ⟨by rw [h2, hM1s]; exact after, by rw [h2, hM1s]; exact old⟩
    · refine inv_set h2 hM1s after old ⟨trivial, fun _ h => by simp at h, fun _ h => by simp at h, fun v hv => ?_,
        fun _ _ _ _ eq => (by cases eq), ⟨sx'.floor.1, fun _ h => by simp at h⟩⟩ fun _ _ _ _ eq => by cases eq
      obtain ⟨w, rfl, _⟩ := hres v hv
      rfl
    · exact inv_set h2 hM1s after old ⟨trivial, fun _ h => by simp at h, fun _ h => by simp at h, sx'.result,
        fun _ _ _ _ eq => (by cases eq), ⟨sx'.floor.1, fun _ h => by simp at h⟩⟩ fun _ _ _ _ eq => by cases eq
    · subst hcn
      refine inv_set h2 hM1s after old ⟨rest, fun k hk => ?_,
        fun k hk => sx'.above k (by rw [hx]; exact List.mem_cons_of_mem _ hk), sx'.result,
        fun a _ _ mem _ => (idle a mem).elim,
        ⟨sx'.floor.1, fun k hk => sx'.floor.2 k (by rw [hx]; exact List.mem_cons_of_mem _ hk)⟩⟩ (owed rfl)
      exact sx'.counted k (by rw [hx]; exact List.mem_cons_of_mem _ hk)
  case create kind walk value dest next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i mc he
      cases hc
      refine inv_set (y := { x with frames := { f with point := next } :: callers }) ?_ hM1s ?_ old
        (sx'.top hx rfl rfl rfl rfl rfl fun _ h => h) (owed rfl)
      · rw [Strands.setStrand_strands, Strands.setCounts_strands, create_strands he]
      · simp only [setStrand_store, setCounts_store]
        exact (refs.set _ (some (.owned value))
          (fun v e ts ht => by cases e; simp [Held.targets] at ht)).put_plain
          (create_ok_store he) (fun w e => by cases e; rfl)
    · cases hc
  case start entry args dest next walk =>
    simp only [applyControl] at hc
    cases hc
    have hpush : ∀ z ∈ args, z.2.targets = none := push
    refine ⟨Refs.fewer (old := Owes m.strands) ?_ ?_, ?_⟩
    · simp only [setStrand_store, Machine.emit_store, setCounts_store]
      refine refs.bind _ args ?_
      intro z hz ts ht
      rw [hpush z hz] at ht
      cases ht
    · rw [Strands.setStrand_strands]
      rintro b c ⟨y, hy, g, rest', frames, act, mem⟩
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp hy
      have eq' := eq
      split at eq'
      · subst eq'
        exact (idle c mem).elim
      · subst eq'
        simp only [Machine.emit_strands, Strands.setCounts_strands, hM1s, List.mem_append,
          List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact ⟨_, hz, g, rest', frames, act, mem⟩
        · cases mem
    · rw [Strands.setStrand_strands]
      intro y hy
      have own := homes y (by rw [Strands.setStrand_strands]; exact hy)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      show Stack _ ord _ (if z.id == _ then _ else z)
      split
      · exact sx'.top hx rfl rfl rfl rfl rfl fun _ h => h
      · rename_i no
        rw [ite_eq_right no] at own
        simp only [Machine.emit_strands, Strands.setCounts_strands, hM1s, List.mem_append,
          List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact old z hz
        · refine ⟨⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h, trivial⟩, ?_, ?_,
            fun _ h => by simp at h, fun _ _ _ h => by simp at h, ⟨sx'.floor.1, ?_⟩⟩
          · intro k hk
            simp only [List.mem_singleton] at hk
            subst hk
            exact pos _
          · intro k hk
            simp only [List.mem_singleton] at hk
            subst hk
            exact law.rises _ (pos _) (.inr own)
          · intro k hk root
            simp only [List.mem_singleton] at hk
            subst hk
            simp at root
  case join next =>
    simp only [applyControl] at hc
    cases hc
    exact inv_set (Strands.setStrand_strands _ _) hM1s refs old
      (sx'.top hx rfl rfl rfl rfl rfl fun _ h => h) (owed rfl)
  case joinOne dest next =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      exact inv_set (Strands.setStrand_strands _ _) hM1s refs old
        (sx'.top hx rfl rfl rfl rfl rfl fun _ h => h) (owed rfl)
    · cases hc
  case share o dest next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i m₃ he
      cases hc
      exact inv_set (Strands.setStrand_strands _ _) ((OwnStep.share_strands he).trans hM1s)
        (by simp only [setStrand_store]; exact refs.after (Plain.share .refl he)) old
        (sx'.top hx rfl rfl rfl rfl rfl fun _ h => h) (owed rfl)
    · cases hc
  case close handle dest next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i m₃ pend he
      cases hc
      have none : ∀ a, Pending.drop a ∈ pend ++ x.pending → Pending.drop a ∈ x.pending := fun a mem =>
        (List.mem_append.mp mem).resolve_left (ReplaySteps.close_noDrop he a)
      exact inv_set (Strands.setStrand_strands _ _) ((OwnStep.close_strands he).trans hM1s)
        (by simp only [setStrand_store]; exact refs.after (Plain.close .refl he)) old
        (sx'.top hx rfl rfl rfl rfl rfl none) fun a _ _ mem _ => (idle a (none a mem)).elim
    · cases hc
  case atomicBegin target header next =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    · split at hc
      · rename_i m₃ he
        cases hc
        exact inv_set (Strands.setStrand_strands _ _) ((OwnStep.begins_strands he).trans hM1s)
          (by simp only [setStrand_store]; rw [begins_store he]; exact refs) old
          (sx'.congr rfl rfl fun _ h => h) (owed rfl)
      · cases hc
  case atomicEnd next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i m₃ pend he
      cases hc
      have none : ∀ a, Pending.drop a ∈ pend ++ x.pending → Pending.drop a ∈ x.pending := fun a mem =>
        (List.mem_append.mp mem).resolve_left (ReplaySteps.complete_noDrop _ he a)
      exact inv_set (Strands.setStrand_strands _ _) ((OwnStep.complete_strands _ he).trans hM1s)
        (by simp only [setStrand_store]; rw [complete_store _ he]; exact refs) old
        (sx'.top hx rfl rfl rfl rfl rfl none) fun a _ _ mem _ => (idle a (none a mem)).elim
    · cases hc
  case input dest n =>
    exact inv_set (Strands.ctlInput_strands hc) hM1s
      (refs.after (Plain.input .refl (HostCalls.supplied_counts (funext hM1c) vals) hc)) old
      (sx'.top hx rfl rfl rfl rfl rfl fun _ h => h) (owed rfl)
  case host name args waits dest writes n =>
    obtain ⟨mode, h2, _⟩ := Strands.ctlHost_strands hc
    exact inv_set h2 hM1s
      (refs.after (Plain.host .refl (HostCalls.supplied_counts (funext hM1c) vals) hc)) old
      (sx'.top hx rfl rfl rfl rfl rfl fun _ h => h) (owed rfl)
  case endExecution name args status dest =>
    exact ⟨by rw [end_store hc, Strands.ctlEnd_strands hc, hM1s]; exact refs, by rw [Strands.ctlEnd_strands hc, hM1s]; exact old⟩
  all_goals simp [Control.realizable, Control.concurrent] at ok

/-! ## Execution induction and the two observation points -/

section
variable [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

/-- A running strand owes nothing, and no other strand has a frame of its
activations. -/
private theorem idle {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P} {K : Machine P → Prop}
    (h : R.ReachedWith K m) (run : R.Running m sid st f) (c : ActId) :
    ¬ Owes m.strands f.act c := by
  rintro ⟨x, hx, g, rest, frames, act, mem⟩
  obtain ⟨shape, own⟩ := reached_inv1 h.1 h.2.2.1
  obtain ⟨_, _, found, empty, _, callers, stack⟩ := run
  have hst : st ∈ m.strands := List.mem_of_find?_eq_some found
  have one := (own x hx g (by rw [frames]; exact List.mem_cons_self)).1
  have two := (own st hst f (by rw [stack]; exact List.mem_cons_self)).1
  have byId := strand?_of_nodup shape.1 hx
  rw [one.symm.trans ((congrArg (fun a : ActId => R.order.home a.1) act).trans two), strand?_of_nodup shape.1 hst] at byId
  rw [← Option.some.inj byId, empty] at mem
  cases mem

/-- A statement begins only on recorded objects. -/
private theorem begins_recorded {s : StrandId} : ∀ {os : List ObjId} {m u : Machine P},
    beginStatements m s os = .ok u → ∀ i ∈ os, m.obj? i ≠ none
  | [], _, _, _, _, mem => absurd mem List.not_mem_nil
  | o :: os, m, u, ok, i, mem => by
    intro absent
    simp only [beginStatements] at ok
    split at ok
    · cases ok
    · rename_i m1 first
      unfold beginStatement at first
      split at first
      · rename_i ob found
        split at first
        · cases first
          rcases List.mem_cons.mp mem with rfl | mem
          · rw [absent] at found
            cases found
          · refine begins_recorded ok i mem ?_
            have set := (FrameStep.obj?_setObj_other m { ob with handles := ob.handles + 1 }
              (fun same => by rw [same, found] at absent; cases absent)).trans absent
            unfold Machine.emit
            split <;> exact set
        · cases first
      · cases first

/-- Only a recorded object can be begun on. -/
theorem begun_recorded {env : Env} {m u : Machine P} {x : Strand P} {f : Frame P}
    {callers : List (Frame P)} {o : ObjId} {hd : Atomic} {n : P} {accs : List Access}
    {eff e : List Effect}
    (hc : applyControl env m x f callers (.atomicBegin o hd n) accs eff = .next u e) {i : ObjId}
    (held : i ∈ hd.held o) : m.obj? i ≠ none := by
  simp only [applyControl] at hc
  split at hc
  · cases hc
  · split at hc
    · rename_i begun
      exact begins_recorded begun i held
    · cases hc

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
    (named : ∀ n, K n → ∀ o, n.obj? o ≠ none → Named.admits o)
    (registered : ∀ st f, R.Running m sid st f → ∀ t evs ctl, R.result m st f = .ok t evs ctl →
      Registered t ∧ ∀ n u, rowStoreBefore R.code m st f n = some u → TypedCut R st u)
    (inv : Inv low R.order m) (grow : ∀ y, (m.counts y).acts ≤ (u.counts y).acts) (pos : ∀ y, 0 < (u.counts y).acts)
    (homes : ∀ y ∈ u.strands, R.order.home y.id = y.id) (hu : stepStrand R.code R.env m sid = .next u e) : Inv low R.order u := by
  have shape := reached_strands h.1 h.2.2.1
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape hu
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have stk := inv.2 st hmem
  have old : ∀ x ∈ m.strands, Stack low R.order u.counts x := fun x hx => (inv.2 x hx).grow h.2.2.1.lawful grow h.2.2.1.inv.first
  have stk' := stk.grow h.2.2.1.lawful grow h.2.2.1.inv.first
  cases hp : st.pending with
  | cons p ps =>
    rw [stepStrand_pending hend hs hc hex hp] at hu
    have owes : ∀ a g rest, Pending.drop a ∈ ps → st.frames = g :: rest → Owes m.strands g.act a :=
      fun a g rest mem frames => ⟨st, hmem, g, rest, frames, rfl, by rw [hp]; exact .tail _ mem⟩
    have later : ∀ {qs : List Pending}, (∀ a, Pending.drop a ∉ qs) →
        ∀ a, Pending.drop a ∈ qs ++ ps → Pending.drop a ∈ ps := fun none a mem =>
      (List.mem_append.mp mem).resolve_left (none a)
    have queue := ReplaySteps.pending_strands hu
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hu
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hu
        cases hu
        rcases queue with ⟨qs, none, _, strands⟩ | ⟨_, eq, _⟩
        · exact inv_set strands rfl
            (by simp only [setStrand_store]; exact inv.1.after (Plain.release .refl hr)) old
            (stk'.congr rfl rfl fun a mem => by rw [hp]; exact .tail _ (later none a mem))
            fun a g rest mem => owes a g rest (later none a mem)
        · cases eq
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hu
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hu
        cases hu
        rcases queue with ⟨qs, none, _, strands⟩ | ⟨_, eq, _⟩
        · exact inv_set strands rfl
            (by simp only [setStrand_store]; exact inv.1.after (inv.1.life hr)) old
            (stk'.congr rfl rfl fun a mem => by rw [hp]; exact .tail _ (later none a mem))
            fun a g rest mem => owes a g rest (later none a mem)
        · cases eq
    | drop act =>
      simp only [pendingStep] at hu
      split at hu
      · cases hu
      · cases hu
        rcases queue with ⟨_, _, ne, _⟩ | ⟨_, _, strands⟩
        · exact (ne act rfl).elim
        · refine inv_set strands rfl ?_ old
            (stk'.congr rfl rfl fun a mem => by rw [hp]; exact .tail _ mem) owes
          simp only [setStrand_store, Machine.dropActivation_store, Machine.emit_store]
          exact inv.1.drop act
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
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at hu
        | ok t evs ctl =>
          have run : R.Running m sid st f := ⟨⟨h.2.2.1, h.2.2.1.busy_row res, h.2.2.1.calm hex⟩, hend, hs, hp, hmode, callers, hfr⟩
          simp only [hfr, res] at hu
          obtain ⟨finalStore, cuts⟩ := registered st f run t evs ctl res
          replace hu := h.plain run hfr hu
          have post := (rowRecords h run cuts (idle h run) inv.1 (fun o hd n eq i held => by
            rw [eq] at hu
            exact named m h.known i (noted_recorded (begun_recorded hu held))) res).1
          have pushed := pushRow h run res finalStore post
          have fresh : ∀ z v, (Root.binding (f.origin, (m.counts f.origin).acts) z, v) ∉ t.roots := by
            intro z v mem
            have now : FrameStep.Inv (m.afterRow st.id t evs) := by
              have rel := (FrameStep.Rel.refl (s := st.id) h.2.2.1.inv).row (y := st.id) (stamp := ⟨none, [], none⟩) res
              rw [WindowStamp.kinds_none] at rel
              exact rel.now
            have live : (t.root? (.binding (f.origin, (m.counts f.origin).acts) z)).isSome = true := by
              unfold Store.root?
              rw [Option.isSome_map, List.find?_isSome]
              exact ⟨_, mem, by simp⟩
            have lt := (now.acts _ (now.bound _ z (by rw [Machine.afterRow_store]; exact live))).1
            rw [Machine.afterRow_counts] at lt
            exact Nat.lt_irrefl _ lt
          obtain ⟨M1, x, accs, eff, hM1s, hM1c, hM1t, hxf, hxr, hxp, hu⟩ : ∃ (M1 : Machine P)
              (x : Strand P) (accs : List Access) (eff : List Effect), M1.strands = m.strands ∧
              (∀ o, M1.counts o = m.counts o) ∧ M1.store = t ∧ x.frames = st.frames ∧
              x.result = st.result ∧ x.pending = [] ∧ applyControl R.env M1 x f callers ctl accs eff = .next u e :=
            ⟨m.afterRow st.id t evs, { st with steps := st.steps + 1, frames := f :: callers }, _, _,
              Machine.afterRow_strands _ _ _ _, fun o => Machine.afterRow_counts _ _ _ _ o,
              Machine.afterRow_store _ _ _ _, hfr.symm, rfl, hp, hu⟩
          exact control h.2.2.1.lawful hu hM1s hM1c (by rw [hM1t]; exact post) inv.2 grow h.2.2.1.inv.first pos homes (hxf.trans hfr)
            (stk.congr hxf hxr fun a mem => by rw [hxp] at mem; cases mem) pushed
            (HostCalls.supplied_at h.1 run hc res) (fun a mem => by rw [hxp] at mem; cases mem)
            (by rw [hM1c, hM1t]; exact fresh) (admitted_control h.1 run res)
    · refine inv_set (ReplaySteps.joining_strands hend hs hc hex hp hmode hu) rfl
        (inv.1.after (joining_store hend hs hc hex hp hmode .refl (fun x hx => (inv.2 x hx).result) hu)) old
        (stk'.top (g := { g with point := next }) hfr ?_ rfl rfl rfl ?_ fun a mem => ?_) fun a _ _ mem _ => ?_
      · simp only [Strand.goto, hfr]
      · simp only [Strand.goto, hfr]
      · simp only [Strand.goto, hfr, hp, List.not_mem_nil] at mem
      · simp only [Strand.goto, hfr, hp, List.not_mem_nil] at mem
    · obtain ⟨st', h2, _, _, _, _, _, hres, owes, hcase⟩ :=
        Strands.atomic_record hend hs hc hex hp hmode hfr hu
      have none : ∀ a, Pending.drop a ∉ st'.pending := fun a mem => by rw [owes] at mem; cases mem
      refine inv_set h2 rfl (by rw [atomic_store hend hs hc hex hp hmode hu]; exact inv.1) old ?_
        fun a _ _ mem _ => (none a mem).elim
      rcases hcase with ⟨_, hf', _⟩ | ⟨_, _, hf'⟩
      · exact stk'.congr hf' hres fun a mem => (none a mem).elim
      · exact stk'.top hfr hf' rfl rfl rfl hres fun a mem => (none a mem).elim
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting h.1 h.2.2.1 hmem hmode
      refine inv_set (Strands.resume_strands hend hs hc hex hp hmode hu) rfl
        (inv.1.after (Plain.resume .refl hend hs hc hex hp hmode vals given hu)) old
        (stk'.congr ?_ ?_ fun a mem => ?_) fun a _ _ mem _ => ?_
      · simp only [Strand.goto, hfr]
      · simp only [Strand.goto, hfr]
      · simp only [Strand.goto, hfr, hp, List.not_mem_nil] at mem
      · simp only [Strand.goto, hfr, hp, List.not_mem_nil] at mem

/-- A shift keeps what every machine of a run keeps: the bindings it may add
refer to those of the running frame, which is below the activation begun. -/
private theorem shift_inv [Named] {low : Nat} {m m' : Machine P} {s : StrandId} {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} (real : R.RealizesOn on over) (here : R.At m)
    (inv : Inv low R.order m) (sh : R.Shift m s m')
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) : Inv low R.order m' := by
  have rel := (SeqRun.Steps.shift sh).rel here.inv
  have hmem : sh.st ∈ m.strands := List.mem_of_find?_eq_some sh.found
  have hid : sh.st.id = s := StepWalk.found_id sh.found
  have grow : ∀ y, (m.counts y).acts ≤ (m'.counts y).acts := fun y => (rel.grow y).1
  have stk := inv.2 _ hmem
  have frames := stk.frames
  rw [sh.frames] at frames
  obtain ⟨_, dests, below, rest⟩ := frames
  have top : sh.f ∈ sh.st.frames := by rw [sh.frames]; exact List.mem_cons_self
  have owned := ((reached_kept real here).2 _ hmem).1 _ top
  refine inv_set (sh.strands.trans (Strands.setStrand_strands _ _)) rfl ?_
    (fun x hx => (inv.2 x hx).grow here.lawful grow here.inv.first) ?_ (fun _ _ _ mem => by cases mem)
  · rcases sh.begun with ⟨store, _⟩ | ⟨args, _, refs, home, above, _, store, _⟩ | ⟨_, _, _, store, _⟩
    · rw [store]
      exact inv.1
    · rw [store]
      refine inv.1.bind _ args fun z hz ts ht => ?_
      have own : R.order.home sh.f.act.1 = s := owned.1.trans hid
      have lt := above _ List.mem_cons_self
      have source : Targets R.order sh.f.act ts z.2.support.base ∧
          Keys R.order sh.f.act z.2.support.selectors := by
        rcases refs z hz with ⟨y, eq⟩ | ⟨found, _⟩
        · rw [eq] at ht ⊢
          obtain rfl := Option.some.inj ht
          refine ⟨⟨fun q hq => ?_, fun _ h => by cases h⟩, fun _ h => by cases h⟩
          rw [List.mem_singleton.mp hq]
          exact ⟨rfl, .inl rfl⟩
        · obtain ⟨b, x, same, limits⟩ := inv.1 _ _ (EntryStart.mem_of_lookup found) ts ht
          obtain ⟨rfl, rfl⟩ := Root.binding.inj same
          exact ⟨limits.1, limits.2.1⟩
      refine Targets.passed (support := z.2.support) source.1 source.2 (own.trans home.symm) lt z.1 ?_
      rintro _ ⟨x, hx, g, rest, frames, act, _⟩
      exact (sh.fresh (here.allocated hx (f := g) (by rw [frames]; exact List.mem_cons_self)) act).elim
    · rw [store]
      exact inv.1.drop _
  · refine ⟨?_, ?_, ?_, stk.result, (fun _ _ _ mem => by cases mem),
      ⟨Nat.le_trans stk.floor.1 (grow _), ?_⟩⟩
    · refine ⟨?_, dests, below, rest⟩
      exact (sh.home (owned.2.trans hid)).trans (owned.1.trans hid).symm
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Nat.lt_of_lt_of_le (stk.counted sh.f top) (grow _)
      · exact Nat.lt_of_lt_of_le (stk.counted g (by rw [sh.frames]; exact List.mem_cons_of_mem _ hg)) (grow _)
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · show R.order.rank sh.f.act < R.order.rank (sh.origin, (m'.counts sh.origin).acts)
        rcases sh.above with same | above
        · rw [same]
          exact Nat.lt_of_lt_of_le (stk.above sh.f top) (here.lawful.mono _ (grow _) (here.inv.first _))
        · exact Nat.lt_of_lt_of_le above (here.lawful.mono _ (grow _) (here.inv.first _))
      · exact Nat.lt_of_lt_of_le (stk.above g (by rw [sh.frames]; exact List.mem_cons_of_mem _ hg))
          (here.lawful.mono _ (grow _) (here.inv.first _))
    · intro g hg root
      rcases List.mem_cons.mp hg with rfl | hg
      · exact stk.floor.2 sh.f top root
      · exact stk.floor.2 g (by rw [sh.frames]; exact List.mem_cons_of_mem _ hg) root

private theorem kept [Named] {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m)
    (registered : ∀ m, K m → ∀ sid st f, R.Running m sid st f →
      ∀ t evs ctl, R.result m st f = .ok t evs ctl →
        Registered t ∧ ∀ n u, rowStoreBefore R.code m st f n = some u → TypedCut R st u)
    (named : ∀ n, K n → ∀ o, n.obj? o ≠ none → Named.admits o) :
    Inv (Code.entryStart (P := P) R.code).act.2 R.order m := by
  refine h.invariant (Inv (Code.entryStart (P := P) R.code).act.2 R.order)
    (inv_start h.2.2.1.lawful h.2.2.1.root R.code
      (named _ (h.2.2.2.2.1.inclusive h.2.1 _ h.2.2.1.start h.2.2.1.2))) ?_
  intro m m' src hr _ inv goes
  have hrm := hr.2.2.1
  cases hrm.steps goes with
  | shift sh => exact shift_inv hr.1 hrm inv sh
  | honest step => ?_
  have rel := FrameStep.stepAt_rel hrm.inv step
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
    change Inv _ R.order u
    exact strandStep hr named (registered m hr.known s) inv grow pos (fun y hy => (hrm.tail goes).home hy) hu
  | host s =>
    obtain ⟨st, k, dest, writes, next, n, _, hs, _, _, hn, eq⟩ := Strands.stepAt_host step
    have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
    have old : ∀ x ∈ m.strands, Stack _ R.order m'.counts x := fun x hx =>
      (inv.2 x hx).grow hrm.lawful (fun y => (rel.grow y).1) hrm.inv.first
    have strands : m'.strands = Strands.setL m.strands { st with
        mode := .host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) } := by
      rw [eq]
      show (n.setStrand _).strands = _
      rw [Strands.setStrand_strands, Strands.produce_strands hn]
    exact inv_set strands rfl
      (inv.1.after (Plain.production .refl step fun x k d w n hx mode =>
        (HostCalls.supplied_waiting hr.1 hrm (List.mem_of_find?_eq_some hx) mode).1)) old
      ((old st hmem).congr rfl rfl fun _ mem => mem)
      fun a g rest mem frames => ⟨st, hmem, g, rest, frames, rfl, mem⟩
  | terminate =>
    obtain ⟨_, _, _, hs, _, _, hst, _⟩ := stepAt_terminate step
    refine ⟨by rw [hst, hs]; exact inv.1, ?_⟩
    rw [hs]
    exact fun x hx => (inv.2 x hx).grow hrm.lawful (fun y => (rel.grow y).1) hrm.inv.first

/-- Successful control arguments may follow any result handle. Intermediate
bindings need exclusion only for the roots typed at their own cut. -/
def ExcludesRows (R : SeqRun C P Ty) (o : ObjId) (m : Machine P) : Prop :=
  ∀ sid st f, R.Running m sid st f → ∀ t evs ctl, R.result m st f = .ok t evs ctl →
    (∀ p i, HandleIn t p i → i ≠ o) ∧
    ∀ n u, rowStoreBefore R.code m st f n = some u → ∀ hs i T,
      RowEdit.reachTy R.tc u (R.rootTy st.frames u) hs (.frozen i) = some T → i ≠ o

private theorem excluded_rows {K : Machine P → Prop} {o : ObjId} (k : ObjKind)
    (supply : ∀ m, K m → ExcludesRows R o m) :
    let _ : Named := excluding k o
    ∀ m, K m → ∀ sid st f, R.Running m sid st f → ∀ t evs ctl, R.result m st f = .ok t evs ctl →
      Registered t ∧ ∀ n u, rowStoreBefore R.code m st f n = some u → TypedCut R st u := by
  intro inst m hm sid st f run t evs ctl res
  obtain ⟨final, cuts⟩ := supply m hm sid st f run t evs ctl res
  exact ⟨fun p i h _ => final p i h, fun n u hn hs i T ty _ => cuts n u hn hs i T ty⟩

/-- No reference names the state of an object that no machine passed has a
record of. -/
theorem unnamed {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {o : ObjId}
    (absent : ∀ n, K n → n.obj? o = none) {r : Root} {v : Held} {ts : List Place}
    (hv : (r, v) ∈ m.store.roots) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (· ≠ .state o) := by
  let _ : Named := excluding .shared o
  have reg : ∀ s, Registered s := fun _ _ _ _ no => by cases no
  have inv := kept h (fun _ _ _ _ _ _ t _ _ _ => ⟨reg t, fun _ _ _ _ _ _ _ no => by cases no⟩) fun n hn o' some => show o' ≠ o from
    fun eq => some (by rw [eq]; exact absent n hn)
  obtain ⟨_, _, _, lim⟩ := inv.1 r v hv ts ht
  exact lim.unnamed (k := .shared)

/-- Nor does one of the store a row leaves that begins no atomic statement on
the object. -/
theorem unnamedAfterRow {k : ObjKind} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {o : ObjId}
    (absent : ∀ n, K n → n.obj? o = none) (supply : ∀ n, K n → ExcludesRows R o n)
    {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (run : R.Running m sid st f)
    (res : R.result m st f = .ok t evs ctl) (other : ∀ o' hd n, ctl = .atomicBegin o' hd n → o ∉ hd.held o') {r : Root}
    {v : Held} {ts : List Place} (hv : (r, v) ∈ t.roots) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (· ≠ k.root o) := by
  let _ : Named := excluding k o
  have rows := excluded_rows k supply
  have current := rows m h.known sid st f run t evs ctl res
  have inv := kept h rows fun n hn o' some => show o' ≠ o from
    fun eq => some (by rw [eq]; exact absent n hn)
  obtain ⟨_, _, _, lim⟩ := (rowRecords h run current.2 (idle h run) inv.1 (fun o' hd n eq i held => show i ≠ o from
    fun same => other o' hd n eq (same ▸ held)) res).1 r v hv ts ht
  exact lim.unnamed

/-- Each record of a row binds a reference that does not name the object, or is
of a binding of the atomic statement the row begins on others. -/
theorem unnamedRecords {k : ObjKind} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {o : ObjId}
    (absent : ∀ n, K n → n.obj? o = none) (supply : ∀ n, K n → ExcludesRows R o n)
    {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (run : R.Running m sid st f)
    (res : R.result m st f = .ok t evs ctl) (other : ∀ o' hd n, ctl = .atomicBegin o' hd n → o ∉ hd.held o') {r : Root}
    {ts : List Place} {base : RefSupport} (mem : RowEvent.refBind r ts base ∈ evs) :
    ExitFacts.rootsOf ts base (· ≠ k.root o) ∨
      ∃ o' hd n, ctl = .atomicBegin o' hd n ∧ ∃ i ∈ hd.held o', t.root? r = some (.ref ⟨.state i, []⟩) := by
  let _ : Named := excluding k o
  have rows := excluded_rows k supply
  have current := rows m h.known sid st f run t evs ctl res
  have inv := kept h rows fun n hn o' some => show o' ≠ o from
    fun eq => some (by rw [eq]; exact absent n hn)
  rcases (rowRecords h run current.2 (idle h run) inv.1 (fun o' hd n eq i held => show i ≠ o from
    fun same => other o' hd n eq (same ▸ held)) res).2 r ts base mem with ⟨_, _, _, lim⟩ | begins
  · exact .inl lim.unnamed
  · exact .inr begins.choose_spec.2

/-- No argument a row passes to the activation it begins names it. -/
theorem unnamedArgs {k : ObjKind} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {o : ObjId}
    (absent : ∀ n, K n → n.obj? o = none) (supply : ∀ n, K n → ExcludesRows R o n)
    {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (run : R.Running m sid st f)
    (res : R.result m st f = .ok t evs ctl) {args : List (String × Held)}
    (passes : (∃ e ds n, ctl = .call e args ds n) ∨ (∃ e d n w, ctl = .start e args d n w) ∨
      ∃ e rel, ctl = .tail e args rel)
    {z : String × Held} (mem : z ∈ args) {ts : List Place} (ht : z.2.targets = some ts) :
    ExitFacts.rootsOf ts z.2.support (· ≠ k.root o) := by
  let _ : Named := excluding k o
  have rows := excluded_rows k supply
  have current := rows m h.known sid st f run t evs ctl res
  have inv := kept h rows fun n hn o' some => show o' ≠ o from
    fun eq => some (by rw [eq]; exact absent n hn)
  have refs := (rowRecords h run current.2 (idle h run) inv.1 (fun o' hd n eq _ _ => by
    rcases passes with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases eq) res).1
  have pushed := pushRow h run res current.1 refs
  have bound : Bounded R.order f.act z.2 := by
    rcases passes with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact pushed.1 z mem
    · rw [show z.2.targets = none from pushed z mem] at ht
      cases ht
    · exact (pushed z mem).1
  have tg := (selected_iff (ord := R.order) (a := f.act) ht).mp bound.1
  have apart := fun r (before : Before R.order f.act r) => before.unnamed (k := k)
  refine ⟨fun q hq => apart _ (tg.1 q hq), fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hb | hk
  · obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
    exact apart _ (tg.2 b (Option.mem_toList.mp hm))
  · exact apart _ (bound.2 q hk)

/-- From here on every object may be named. -/
abbrev everyObject : Named := ⟨fun _ => True, fun _ => True, fun _ h => h⟩

attribute [local instance] everyObject

private theorem reached {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) :
    Inv (Code.entryStart (P := P) R.code).act.2 R.order m :=
  kept h (fun _ _ _ _ _ _ _ _ _ _ =>
    ⟨fun _ _ _ => True.intro, fun _ _ _ _ _ _ _ => True.intro⟩) fun _ _ _ _ => trivial

private theorem rowRefs {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (run : R.Running m sid st f) (free : ∀ c, ¬ old f.act c) (refs : Refs R.order old m.store)
    (res : R.result m st f = .ok t evs ctl) : Refs R.order old t :=
  (rowRecords h run (fun _ _ _ _ _ _ _ => True.intro) free refs (fun _ _ _ _ _ _ => trivial) res).1

/-- An access matched in the entry store can reach only roots accessible
to the activation. A reference parameter takes its entry copy from that
same store, so restoring the copy preserves the reference bounds. -/
theorem entry_accessible {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    {act : ActId} {l : Loc Ty} {q : Place} {val : Valuation}
    (hit : concretizesB R.tc val (formationStore m.store m.store act l.known.root) act l q = true) :
    ExitFacts.accessible R.order act q.root := by
  have refs := (reached h).1
  have formed : Refs R.order (Owes m.strands) (formationStore m.store m.store act l.known.root) := by
    cases l.known.root with
    | refParam x =>
      apply refs.set
      intro v hv
      exact refs _ _ (ov_root?_mem hv)
    | _ => exact refs
  exact Before.accessible (place_of (fun _ _ _ => True.intro) ((formed.closed act (fun _ _ _ => True.intro)).path (Le.refl act) l.known) hit)

/-- Moving an object's contents at the end of its life cannot install a
reference without a binding event. -/
theorem object_owned {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) {k : ObjKind} {o : ObjId} {v : Held}
    (hg : m.store.get? ⟨k.root o, []⟩ = some v) : v.targets = none :=
  (reached h).1.object hg

/-- The activations of a strand's stack are ones that strand runs, and their
ranks strictly decrease along it. -/
theorem activationOrder {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (mem : st ∈ m.strands) :
    st.frames.Pairwise (fun f g =>
      R.order.home g.act.1 = R.order.home f.act.1 ∧ R.order.rank g.act < R.order.rank f.act) :=
  ((reached h).2 st mem).frames.order

/-- No frame runs an activation numbered below the entry's. -/
theorem entryFirst {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (mem : st ∈ m.strands) :
    ∀ g ∈ st.frames, g.act.1 = [] → (Code.entryStart (P := P) R.code).act.2 ≤ g.act.2 :=
  ((reached h).2 st mem).floor.2

/-- The activation of the entry's caller, where the start has one. No frame
runs it (`callerAct_apart`). -/
def _root_.Kernel.CallerAct (R : SeqRun C P Ty) (a : ActId) : Prop :=
  a = ([], 0) ∧ (Code.entryStart (P := P) R.code).caller ≠ []

omit [DecidableEq Ty] in
private theorem caller_below {a : ActId} (caller : CallerAct R a)
    (low : a.1 = [] → (Code.entryStart (P := P) R.code).act.2 ≤ a.2) : False := by
  obtain ⟨rfl, lent⟩ := caller
  have act : (Code.entryStart (P := P) R.code).act = ([], 1) := by
    unfold EntryStart.act
    cases some_ : (Code.entryStart (P := P) R.code).caller with
    | nil => exact absurd some_ lent
    | cons _ _ => rfl
  have low := low rfl
  rw [act] at low
  exact absurd low (by decide)

theorem callerAct_apart {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (mem : st ∈ m.strands)
    {g : Frame P} (hg : g ∈ st.frames) : ¬ CallerAct R g.act := by
  exact fun caller => caller_below caller (entryFirst h mem g hg)

/-- Nor is it an activation a self-tail transfer replaced, while its end is
owed. -/
theorem callerAct_not_replaced {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m)
    (mem : st ∈ m.strands) {a : ActId} (owed : Pending.drop a ∈ st.pending)
    (left : ExitFacts.replaced R.order st.frames a) : ¬ CallerAct R a := by
  obtain ⟨g, rest, frames, _⟩ := left
  exact fun caller => caller_below caller (((reached h).2 st mem).replaced a g rest owed frames).2

/-- A root the entry's caller types is a binding of its activation. -/
theorem callerAct_of_typed {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) {a : ActId} {x : String} {t : Ty}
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
theorem callerTy_none {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (mem : st ∈ m.strands)
    {g : Frame P} (hg : g ∈ st.frames) (x : String) : R.nodeOf.callerTy (.binding g.act x) = none := by
  cases typed : R.nodeOf.callerTy (.binding g.act x) with
  | none => rfl
  | some t => exact absurd (callerAct_of_typed h typed) (callerAct_apart h mem hg)

/-- The strand that runs a frame's activation runs its origin. -/
theorem frameOrigin {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (mem : st ∈ m.strands) :
    ∀ g ∈ st.frames, R.order.home g.origin = R.order.home g.act.1 :=
  ((reached h).2 st mem).frames.origins

/-- The places a frame saves for its return lie strictly below its
activation: they are reachable from it, and a binding among them is of an
activation of a lesser rank. -/
theorem destsBelow {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (mem : st ∈ m.strands) :
    ∀ g ∈ st.frames, ∀ d ∈ g.dests,
      ExitFacts.accessible R.order g.act d.root ∧
        ∀ b x, d.root = .binding b x → R.order.rank b < R.order.rank g.act :=
  fun g hg d hd => by
    have below := ((reached h).2 st mem).frames.dests g hg d hd
    exact ⟨below.1.accessible, below.2⟩

theorem Refs.accessible {s : Store} (refs : Refs ord old s) {a : ActId} {x : String}
    {v : Held} {ts : List Place} (hv : s.root? (.binding a x) = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (ExitFacts.accessible ord a) := by
  obtain ⟨b, y, eq, lim⟩ := refs _ _ (ov_root?_mem hv) ts ht
  obtain ⟨rfl, rfl⟩ := Root.binding.inj eq
  exact lim.roots

/-- The bound includes a range's base even if the range is empty, and the
key sets the reference depends on. -/
theorem targetsAt {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) {a : ActId} {x : String}
    {v : Held} {ts : List Place} (hv : m.store.root? (.binding a x) = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (ExitFacts.accessible R.order a) :=
  (reached h).1.accessible hv ht

/-- Each reference of the store is held by a binding, and reaches what that
binding's activation may. -/
theorem refsIn {m : Machine P} (h : R.Reached m) {r : Root} {v : Held} {ts : List Place}
    (hv : (r, v) ∈ m.store.roots) (ht : v.targets = some ts) :
    ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible R.order a) := by
  obtain ⟨a, x, eq, lim⟩ := (reached h).1 r v hv ts ht
  exact ⟨a, x, eq, lim.roots⟩

/-- Only bindings hold references. -/
theorem refsAt {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) {r : Root} {v : Held} {ts : List Place}
    (hv : m.store.root? r = some v) (ht : v.targets = some ts) : ∃ b x, r = .binding b x := by
  obtain ⟨b, x, e, _⟩ := (reached h).1 _ _ (ov_root?_mem hv) ts ht
  exact ⟨b, x, e⟩

/-- Even a location referring to an entry copy by name, without the
parameter's position, reads a selection outside this activation. -/
theorem passedOutsideAt {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (act : ActId) :
    passedRefsOutside m.store act = true := (reached h).1.passed act

omit [DecidableEq Ty] in
/-- The entry copies cannot point into their activation. This holds
independently of the body, also while another strand is running. -/
theorem Refs.parameterRoots {s : Store} (refs : Refs ord old s) (act : ActId) (b : Body Ty) :
    ExitFacts.parameterRoots ord s act b := by
  intro x t _ v ts hv ht
  obtain ⟨a, y, eq, lim⟩ := refs _ _ (ov_root?_mem hv) ts ht
  obtain ⟨ea, ey⟩ := Root.binding.inj eq
  subst a y
  obtain ⟨places, sup⟩ := lim.2.2.1 (ov_isEntryName x)
  have roots := lim.roots
  have apart : ∀ q, outsideAct act q = true → ∀ z, q.root ≠ .binding act z := by
    intro q out z same
    simp [outsideAct, same] at out
  refine ⟨fun q hq => ⟨roots.1 q hq, apart q (List.all_eq_true.mp places q hq)⟩, ?_⟩
  intro q hq
  exact ⟨roots.2 q hq, apart q (List.all_eq_true.mp sup q hq)⟩

theorem parameterRoots {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (act : ActId) (b : Body Ty) :
    ExitFacts.parameterRoots R.order m.store act b := (reached h).1.parameterRoots act b

/-- So of the store a row leaves. -/
theorem parameterRootsAfterRow {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P}
    {t : Store} {evs : List RowEvent} {ctl : Control P} (h : R.Reached m)
    (run : R.Running m sid st f) (res : R.result m st f = .ok t evs ctl) (act : ActId) (b : Body Ty) :
    ExitFacts.parameterRoots R.order t act b := (rowRefs h run (idle h run) (reached h).1 res).parameterRoots act b

/-- What a row's control passes and saves, after the row. -/
private theorem pushed_at {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (run : R.Running m sid st f) (res : R.result m st f = .ok t evs ctl) : Push R.order f.act ctl := by
  exact pushRow h run res (fun _ _ _ => True.intro) (rowRefs h run (idle h run) (reached h).1 res)

/-- The places a row's call to the host names are ones the running activation
reaches. -/
theorem hostPlaces {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {n : P} {K : Machine P → Prop} (h : R.ReachedWith K m) (run : R.Running m sid st f)
    (res : R.result m st f = .ok t evs (.host name args waits dest writes n)) :
    ∀ q ∈ dest :: writes, ExitFacts.accessible R.order f.act q.root :=
  fun q mem => Before.accessible (pushed_at h run res q mem)

/-- The places the call a strand waits for the host at names are ones its
first frame's activation reaches. -/
theorem waitingPlaces {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m)
    (mem : st ∈ m.strands) {k : Nat}
    {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : st.mode = .host k dest writes next produced) :
    ∃ f rest, st.frames = f :: rest ∧ ∀ q ∈ dest :: writes, ExitFacts.accessible R.order f.act q.root := by
  obtain ⟨m₀, _, s, x, f, callers, store, evs, name, args, d, ws, n, out, made, step, path, eq, _⟩ :=
    HostCalls.hostCall_made h.1 h.2.2.1 mem ⟨_, _, _, _, _, mode⟩
  subst eq
  have same : (Mode.host (m₀.counts f.origin).hostCalls d ws n out : Mode P) = .host k dest writes next produced :=
    mode
  cases same
  exact ⟨_, _, rfl, hostPlaces (st := x) (f := f)
    (h.passed (src := .strand s) made.running.1.1 step path) made.running made.row⟩

/-- The place a strand waits for the host's outcome at is one its first
frame's activation reaches. -/
theorem awaitsReach {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (mem : st ∈ m.strands) :
    ∀ q ∈ st.awaited, ∃ f ∈ st.frames, ExitFacts.accessible R.order f.act q.root := by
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
    (run : R.Running m sid st f) (res : R.result m st f = .ok t evs ctl)
    {a : ActId} {x : String} {v : Held} {ts : List Place}
    (hv : t.root? (.binding a x) = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (ExitFacts.accessible R.order a) :=
  (rowRefs h run (idle h run) (reached h).1 res).accessible hv ht

/-- Whatever holds a reference before the row's control runs is a binding. -/
theorem referenceAfterRow {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P}
    {t : Store} {evs : List RowEvent} {ctl : Control P} (h : R.Reached m)
    (run : R.Running m sid st f) (res : R.result m st f = .ok t evs ctl)
    {r : Root} {v : Held} {ts : List Place} (hv : t.root? r = some v) (ht : v.targets = some ts) :
    ∃ a x, r = .binding a x := by
  obtain ⟨a, x, eq, _⟩ := rowRefs h run (idle h run) (reached h).1 res r v (ov_root?_mem hv) ts ht
  exact ⟨a, x, eq⟩

/-- A reference a row records selects only what its binding's activation may,
even where a later event of the row takes it out of the store. -/
theorem recordedByRow {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P}
    {t : Store} {evs : List RowEvent} {ctl : Control P} {K : Machine P → Prop} (h : R.ReachedWith K m)
    (run : R.Running m sid st f) (res : R.result m st f = .ok t evs ctl)
    {a : ActId} {x : String} {ts : List Place} {support : RefSupport}
    (mem : RowEvent.refBind (.binding a x) ts support ∈ evs) :
    ExitFacts.rootsOf ts support (ExitFacts.accessible R.order a) := by
  rcases (rowRecords h run (fun _ _ _ _ _ _ _ => True.intro) (idle h run) (reached h).1 (fun _ _ _ _ _ _ => trivial) res).2 _ _ _ mem with
    ⟨b, y, eq, lim⟩ | ⟨_, atm, _⟩
  · obtain ⟨rfl, rfl⟩ := Root.binding.inj eq
    exact lim.roots
  · obtain ⟨_, _, _, _, eq⟩ := atomicBindMatches_root atm
    obtain rfl := (Root.binding.inj eq).1
    exact (atomic_targets (ord := R.order) (x := x) (idle h run) (fun _ _ => trivial) atm).roots

/-- A frame with the next activation of a strand's first frame's origin replaces
that first frame. -/
theorem replaces {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) {x : Strand P}
    (hx : x ∈ m.strands) {f g : Frame P} {callers : List (Frame P)} (frames : x.frames = f :: callers)
    (act : g.act = (f.origin, (m.counts f.origin).acts)) : ExitFacts.replaced R.order (g :: callers) f.act := by
  have top : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
  have orig := frameOrigin h hx f top
  have order := activationOrder h hx
  rw [frames] at order
  refine ⟨g, callers, rfl, by rw [act]; exact orig.symm, ?_, fun k mem => (List.pairwise_cons.mp order).1 k mem |>.2⟩
  rw [act]
  exact ((reached h).2 x hx).above f top

/-- While a strand owes the end of an activation a self-tail transfer
replaced, that activation lies between its first frame's and the ones below,
and its first frame returns to places below it [FN-10]. -/
theorem replacedOrder {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) {x : Strand P}
    (hx : x ∈ m.strands) {a : ActId} {g : Frame P} {rest : List (Frame P)}
    (owed : Pending.drop a ∈ x.pending) (frames : x.frames = g :: rest) :
    (R.order.home a.1 = R.order.home g.act.1 ∧ R.order.rank a < R.order.rank g.act ∧ ∀ k ∈ rest, R.order.rank k.act < R.order.rank a) ∧
      ∀ d ∈ g.dests, ExitFacts.accessible R.order a d.root ∧ ∀ y, d.root ≠ .binding a y := by
  obtain ⟨⟨o, lt, above, dests⟩, _⟩ := ((reached h).2 x hx).replaced a g rest owed frames
  exact ⟨⟨o, lt, above⟩, fun d hd => ⟨(dests d hd).1.accessible, (dests d hd).off⟩⟩

/-- Meanwhile its first frame's references name only what lies below that
activation, since the transfer passed references formed from its parameters
alone (`tailArgsFromParams`). -/
theorem replacedRefs {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) {x : Strand P}
    (hx : x ∈ m.strands) {a : ActId} {g : Frame P} {rest : List (Frame P)}
    (owed : Pending.drop a ∈ x.pending) (frames : x.frames = g :: rest) {y : String} {v : Held}
    {ts : List Place} (hv : m.store.root? (.binding g.act y) = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support fun r => ExitFacts.accessible R.order a r ∧ ∀ z, r ≠ .binding a z := by
  obtain ⟨b, z, eq, _, _, _, bound⟩ := (reached h).1 _ _ (ov_root?_mem hv) ts ht
  obtain ⟨rfl, rfl⟩ := Root.binding.inj eq
  have below := bound a ⟨x, hx, g, rest, frames, rfl, owed⟩
  exact ⟨fun q hq => ⟨(below.1 q hq).1.accessible, (below.1 q hq).off⟩,
    fun q hq => ⟨(below.2 q hq).1.accessible, (below.2 q hq).off⟩⟩

/-- So do the references of the frames below, which began before it. -/
theorem replacedBelow {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) {x : Strand P}
    (hx : x ∈ m.strands) {a : ActId} (owed : Pending.drop a ∈ x.pending) (left : ExitFacts.replaced R.order x.frames a)
    {k : Frame P} (hk : k ∈ x.frames) {y : String} {v : Held} {ts : List Place}
    (hv : m.store.root? (.binding k.act y) = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support fun r => ExitFacts.accessible R.order a r ∧ ∀ z, r ≠ .binding a z := by
  obtain ⟨g, rest, frames, own, _, above⟩ := left
  have order := activationOrder h hx
  have mem := hk
  rw [frames] at order mem
  rcases List.mem_cons.mp mem with rfl | low
  · exact replacedRefs h hx owed frames hv ht
  have lt := above k low
  have same := ((List.pairwise_cons.mp order).1 k low).1
  have near : ∀ r, ExitFacts.accessible R.order k.act r → ExitFacts.accessible R.order a r ∧ ∀ z, r ≠ .binding a z := by
    intro r acc
    have pre : Before R.order k.act r := by
      cases r with
      | state => exact True.intro
      | _ => exact acc
    have below := Before.below pre (same.trans own.symm) lt
    exact ⟨below.1.accessible, below.off⟩
  have refs := targetsAt h hv ht
  exact ⟨fun q hq => near _ (refs.1 q hq), fun q hq => near _ (refs.2 q hq)⟩

/-- A newly bound parameter cannot select a binding in the new frame, nor
depend on a key set there. -/
def ArgumentsOutside (a : ActId) (args : List (String × Held)) : Prop :=
  ∀ z ∈ args, ∀ ts, z.2.targets = some ts →
    ts.all (outsideAct a) = true ∧ z.2.support.places.all (outsideAct a) = true

def Passed (cnt : StrandId → Counts) (origin : StrandId) : Control P → Prop
  | .call _ args _ _ | .tail _ args _ => ArgumentsOutside (origin, (cnt origin).acts) args
  | .start _ args _ _ _ => ∀ z ∈ args, z.2.targets = none
  | _ => True

/-- A library body's control passes nothing. -/
theorem Passed.library {cnt : StrandId → Counts} {origin : StrandId} {ctl : Control P}
    (h : ctl.suppliedRow = true) : Passed cnt origin ctl := by
  cases ctl <;> first | exact True.intro | exact (Bool.false_ne_true h).elim

theorem arguments (d : RowWhole C P Ty) : Passed d.m.counts d.f.origin d.ctl := by
  have pushed := pushed_at d.reached d.running d.ran
  obtain ⟨_, _, found, _, _, callers, frames⟩ := d.running
  have stack := (reached d.reached).2 d.st (List.mem_of_find?_eq_some found)
  have fr := stack.frames
  rw [frames] at fr
  have orig : d.R.order.home d.f.origin = d.R.order.home d.f.act.1 := fr.1
  have lt : d.R.order.rank d.f.act < d.R.order.rank (d.f.origin, (d.m.counts d.f.origin).acts) :=
    stack.above d.f (by rw [frames]; exact List.mem_cons_self)
  cases ctl : d.ctl <;> rw [ctl] at pushed <;> try exact True.intro
  case call =>
    intro z hz ts ht
    have out : ts.all (outsideAct (d.f.origin, (d.m.counts d.f.origin).acts)) = true ∧
        z.2.base.all (fun b => outsideAct (d.f.origin, (d.m.counts d.f.origin).acts) b.toPlace) = true :=
      ((selected_iff (a := d.f.act) ht).mp (pushed.1 z hz).1).outside orig.symm lt
    have keys : z.2.selectors.all (outsideAct (d.f.origin, (d.m.counts d.f.origin).acts)) = true :=
      (pushed.1 z hz).2.outside orig.symm lt
    exact ⟨out.1, places_outside (support := z.2.support) out.2 keys⟩
  case tail =>
    intro z hz ts ht
    have near := (pushed z hz).1
    have out : ts.all (outsideAct (d.f.origin, (d.m.counts d.f.origin).acts)) = true ∧
        z.2.base.all (fun b => outsideAct (d.f.origin, (d.m.counts d.f.origin).acts) b.toPlace) = true :=
      ((selected_iff (a := d.f.act) ht).mp near.1).outside orig.symm lt
    exact ⟨out.1, places_outside (support := z.2.support) out.2 (near.2.outside orig.symm lt)⟩
  case start => exact fun z hz => pushed z hz

/-- What a self-tail transfer passes lies outside the activation it replaces
[FN-10]. -/
theorem tail_outside (d : RowWhole C P Ty) {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry args rel) :
    ArgumentsOutside d.f.act args := by
  have pushed := pushed_at d.reached d.running d.ran
  rw [ctl] at pushed
  intro z hz ts ht
  have roots := (pushed z hz).2 ts ht
  exact ⟨List.all_eq_true.mpr fun q hq => (roots.1 q hq).outside,
    List.all_eq_true.mpr fun q hq => (roots.2 q hq).outside⟩

/-- What a self-tail transfer passes selects bindings of activations below the
one it replaces, so none begun since the callers stopped [FN-10]. -/
theorem tail_below {m : Machine P} {K : Machine P → Prop} {sid : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {evs : List RowEvent} {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (h : R.ReachedWith K m) (run : R.Running m sid st f)
    (res : R.result m st f = .ok store evs (.tail entry args rel)) :
    ∀ z ∈ args, ∀ ts, z.2.targets = some ts →
      ExitFacts.rootsOf ts z.2.support (Below R.order f.act) := by
  have pushed := pushed_at h run res
  intro z hz ts ht
  exact (pushed z hz).2 ts ht

/-- Only bindings hold references in the store a row leaves, and each selects
places its activation can reach, a range's base and each key set it depends on
included. This covers every
entry of the store, also one no lookup reads. -/
theorem refsAfterRow {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P}
    {t : Store} {evs : List RowEvent} {ctl : Control P} (h : R.Reached m)
    (run : R.Running m sid st f) (res : R.result m st f = .ok t evs ctl)
    {r : Root} {v : Held} {ts : List Place} (hv : (r, v) ∈ t.roots) (ht : v.targets = some ts) :
    ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible R.order a) := by
  obtain ⟨a, x, eq, lim⟩ := rowRefs h run (idle h run) (reached h).1 res r v hv ts ht
  exact ⟨a, x, eq, lim.roots⟩

/-- The activation a call allocates from a frame ranks above that frame's. -/
theorem above {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {x : Strand P} (hx : x ∈ m.strands)
    {f : Frame P} (hf : f ∈ x.frames) :
    R.order.rank f.act < R.order.rank (f.origin, (m.counts f.origin).acts) :=
  ((reached h).2 x hx).above f hf

/-- Every frame of a strand is below the activation its top frame's next call
begins. -/
theorem below_next {m : Machine P} {K : Machine P → Prop} (h : R.ReachedWith K m) {x : Strand P} (hx : x ∈ m.strands)
    {f : Frame P} {callers : List (Frame P)} (stack : x.frames = f :: callers) {g : Frame P} (hg : g ∈ x.frames) :
    R.order.rank g.act < R.order.rank (f.origin, (m.counts f.origin).acts) := by
  have bound := above h hx (show f ∈ x.frames by rw [stack]; exact List.mem_cons_self)
  have order := activationOrder h hx
  rw [stack] at order hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact bound
  · exact Nat.lt_trans ((List.pairwise_cons.mp order).1 g hg).2 bound

/-- A call allocates the current count of its origin, above all frames
that already have this origin, including frames on other strands. -/
theorem counted {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) {x : Strand P} (hx : x ∈ m.strands)
    {f : Frame P} (hf : f ∈ x.frames) : f.act.2 < (m.counts f.act.1).acts :=
  ((reached h).2 x hx).counted f hf

theorem result_plain {now : Prop} {m : Machine P} {K : Machine P → Prop} (h : R.ReachedOver now K m) :
    ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none :=
  fun x hx => ((reached h).2 x hx).result

theorem life_plain {now : Prop} {m u : Machine P} {pend : List Pending} {o : ObjId} {recv : Option Place}
    {sid : StrandId} {K : Machine P → Prop} (h : R.ReachedOver now K m)
    (he : endOfLife m sid o recv = .ok (u, pend)) : Plain m.store u.store :=
  (reached h).1.life he

/-- The frames of a strand of a reached machine are in stack order. -/
theorem atStrand {now : Prop} {m : Machine P} {st : Strand P} {K : Machine P → Prop} (h : R.ReachedOver now K m) (mem : st ∈ m.strands) :
    StackOrdered m.store st.frames :=
  ((reached h).2 st mem).frames.ordered (reached h).1

/-- The frames of a running strand are in stack order in the store its row
leaves. -/
theorem afterRow {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} {K : Machine P → Prop} (h : R.ReachedWith K m) (run : R.Running m sid st f)
    (res : R.result m st f = .ok t evs ctl) : StackOrdered t st.frames :=
  ((reached h).2 st (List.mem_of_find?_eq_some run.2.2.1)).frames.ordered
    (rowRefs h run (idle h run) (reached h).1 res)

end
end StackOrder

/-- Block F (#1146): `WaitingStackOrder`, by induction over execution. -/
theorem waitingStackOrder : WaitingStackOrder := by
  intro C P Ty _ _ R _ m h
  exact ⟨fun _ mem => StackOrder.atStrand h mem, fun _ _ _ _ _ _ => StackOrder.afterRow h⟩

end Kernel

namespace Kernel

namespace ReturnPlaces

open SeqRun (CallerFit)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-- No frame of a strand runs the caller's activation, so a stack gives a
binding of it the type the caller gave. -/
theorem caller_type (reach : R.Reached m) {st : Strand P} (mem : st ∈ m.strands) {gs : List (Frame P)}
    (sub : ∀ k ∈ gs, k ∈ st.frames) (lent : CallerAct R ([], 0)) (s : Store) (x : String) :
    R.rootTy gs s (callerRoot x) = R.nodeOf.callerTy (callerRoot x) := by
  have none_ : gs.find? (·.act == ([], 0)) = none := by
    rw [List.find?_eq_none]
    intro k hk same
    exact StackOrder.callerAct_apart reach mem (sub k hk) (by rw [beq_iff_eq.mp same]; exact lent)
  simp only [SeqRun.rootTy, stackRootTy, none_]

/-- The caller's storage at the start holds the values the caller gave it,
each of its type. -/
theorem start_kept (reach : R.Reached m) : CallerFit R (Machine.start R.code) := by
  intro y hy
  rw [List.mem_singleton.mp (show y ∈ [_] from hy)]
  refine ⟨fun k last => ?_, fun _ _ x t typed => ?_, fun _ => List.cons_ne_nil _ _⟩
  · obtain rfl := Option.some.inj last
    rfl
  · have real := StartState.realized reach.1
    have given : R.nodeOf.caller x = some t := by simpa [NodeMap.callerTy, callerRoot] using typed
    obtain ⟨v, held⟩ := real.typed x t given
    obtain ⟨t', given', fits⟩ := real.caller x v held
    obtain rfl := Option.some.inj (given.symm.trans given')
    have get : (Machine.start R.code : Machine P).store.get? ⟨callerRoot x, []⟩ = some (.owned v) :=
      Machine.start_root?_of_holds (.caller held)
    have none_ : exemptUnder ⟨callerRoot x, []⟩ [] = [] := rfl
    show holdsFitExcept R.tc _ t ⟨callerRoot x, []⟩ [] = true
    unfold holdsFitExcept
    simp only [none_, get, show ([] : List Path).contains [] = false from rfl, Bool.false_or]
    exact fits

/-- At every machine of an agreed run each binding of the entry's caller
holds a value of its type, every part filled but the places the root
context's frames write on their return and the one the outcome of its host
call goes to. -/
theorem callerFit (reach : R.Reached m) (run : R.AgreedRun m) : CallerFit R m := by
  cases run with
  | start _ _ => exact start_kept reach
  | step _ _ _ _ _ fits => exact fits.2

end ReturnPlaces

end Kernel
