module

public import Whitefoot.DescribeProof.HeldReferences.Written
public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.DescribeProof.Forms.Acts

/-!
# The arrival after a root comes or leaves

A new binding has a store root to itself (`alive_declare`). An atomic entry
either opens a separate state or names an unchanged state again at the same
type (`alive_atomic`). In both cases each reference keeps its target. A root that leaves takes the references
to its store root with it, and the others keep theirs (`alive_leave`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

/-! ## A root that comes -/

/-- The places read through, with that of a new root. -/
def With (p : Place) (ty : σ.Ty) (A : Place → σ.Ty → Prop) (x : Place) (tx : σ.Ty) : Prop :=
  A x tx ∨ (x = p ∧ tx = ty)

theorem with_off {p : Place} {ty : σ.Ty} {A : Place → σ.Ty → Prop} {x : Place} {tx : σ.Ty} (ne : x.root ≠ p.root) :
    With p ty A x tx ↔ A x tx :=
  ⟨fun h => h.elim id fun e => absurd (by rw [e.1]) ne, .inl⟩

/-- No root of the state is placed, and so none reads, in the store root `r`. -/
def Away (S : State σ) (a : ArrivalAt σ) (r : Root) : Prop :=
  ∀ rv ∈ S.roots, ∀ q, a.place rv.1 = some q → q.root ≠ r

theorem away_held {S : State σ} {u : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ S a u) {r : Root}
    (away : Away S a r) {s : Store} {tg : RefTarget} {h : Held} {ty : σ.Ty} (at_ : targetAt σ S u s tg h ty = true) :
    ∀ x, x ∈ anchors h ∨ x ∈ heldPlaces h → x.root ≠ r := by
  obtain ⟨p, ver, place, root, inside⟩ := target_root cover at_
  intro x mem
  rw [inside x mem]
  exact away (tg.root, ver) (mem_of_lookup _ root) p place

theorem away_inside {S : State σ} {u : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ S a u)
    {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S u a A track) {r : Root} (away : Away S a r) :
    ∀ x tx, A x tx → x.root ≠ r := by
  intro x tx one
  obtain ⟨y, mem, over⟩ := al.inside x tx one
  exact fun eq => Others.cover_roots (Z := (· ≠ r)) cover away y mem ((covers_iff.1 over).1.symm.trans eq)

/-- Off the root that may change, an opening adds no new typed place.
A repeated name adds none anywhere. -/
theorem with_kept {p x : Place} {r : Root} {ty tx : σ.Ty} {A : Place → σ.Ty → Prop}
    (opened : r = p.root ∨ A p ty) (ne : x.root ≠ r) : With p ty A x tx ↔ A x tx := by
  rcases opened with rfl | known
  · exact with_off ne
  · refine ⟨?_, .inl⟩
    rintro (old | ⟨rfl, rfl⟩)
    · exact old
    · exact known

theorem carried_open {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (formals : ∀ r, T.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took)
    (place : ∀ r, (S.rootVer r).isSome = true → w.place r = u.place r) {a b : ArrivalAt σ} (entry : b.entry = a.entry)
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} {p : Place}
    {changed : Root} (away : Away S a changed) (agree : AgreeOff changed a.store b.store)
    (stay : ∀ r k, S.rootVer r = some k → T.rootVer r = some k) (ty : σ.Ty) (opened : changed = p.root ∨ A p ty) :
    Carried σ S u a A T w b (With p ty A) fun _ => True := by
  refine ⟨wT, sub, keeps, entry, fun x has _ was => ?_, fun h _ inCover ty' y mem one => ?_⟩
  · refine tracked_move wS wT sub formals keeps took place has (fun tg h ty _ _ k b' hk hb => ⟨k, stay _ _ hk, ?_⟩) ?_
    · rw [tyOf_cases wS wT sub (.inl (has_of_isVer (wf_rootVer wS _ (mem_of_lookup _ hk))))]
      exact hb
    · intro h t ty' content typed ref known
      obtain ⟨tg, one, settled⟩ := was h t ty' content typed ref known
      exact ⟨tg, one, settled_off agree (fun _ _ ne => with_kept opened ne) (away_held cover away settled.at_) settled⟩
  · have ne : y.1.root ≠ changed :=
      Others.cover_roots (Z := (· ≠ changed)) cover away y.1 (inCover y.1 (places_held mem))
    refine ⟨one.imp .inl (WordBeside.map fun z over => wordlike_off agree (fun _ _ off => (with_kept opened off).1)
      fun e => ne ((covers_iff.1 over).1.trans e)), fun word => ?_⟩
    exact wordlike_off agree.symm (fun _ _ off => (with_kept opened off).2) ne word

/-- A new root and its version, possibly another name for a state already opened. -/
theorem aliveWith_open {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (formals : ∀ r, T.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took) {a b : ArrivalAt σ} (entry : b.entry = a.entry)
    (cover : CoversUnder σ S a u) (coverT : CoversUnder σ T b w) {A : Place → σ.Ty → Prop} {before after : String → Prop}
    (al : AliveWith σ S u a A before)
    {root ver : String} {p : Place} {ty : σ.Ty} (empty : p.path = []) (at_ : b.place root = some p)
    (places : ∀ r, r ≠ root → b.place r = a.place r) {changed : Root} (away : Away S a changed)
    (agree : AgreeOff changed a.store b.store) (opened : changed = p.root ∨ A p ty)
    (separate : ∀ rv ∈ S.roots, (S.formal? rv.1).isSome = true → ∀ q, a.place rv.1 = some q → q.root ≠ p.root)
    (newRoot : S.rootVer root = none) (own : S.formal? root = none)
    (roots : T.roots = (root, ver) :: S.roots.filter (·.1 != root)) (typed : T.tyOf ver = some ty)
    (named : ver ≠ entryVerName root)
    (still : ∀ rv ∈ S.roots, ∀ q h, a.place rv.1 = some q → a.store.get? q = some h → h.targets.isSome = true →
      σ.refValid b.history q.root = true → σ.refValid a.history q.root = true)
    (bound : BoundWith σ T w after root ver)
    (insert : ∀ x, Inactive T w x → after x)
    (move : (∀ r, (S.rootVer r).isSome = true → w.place r = u.place r) →
      (∀ r k, S.rootVer r = some k → T.rootVer r = some k) → ∀ x, S.has x = true → before x → after x)
    (unmarked : b.saved = none) :
    AliveWith σ T w b (With p ty A) after := by
  have off : ∀ {r v}, (r, v) ∈ S.roots → r ≠ root := by
    intro r v mem eq
    rw [eq] at mem
    exact lookup_ne_none (x := root) (b := v) _ mem newRoot
  have self : T.rootVer root = some ver := by
    unfold State.rootVer
    rw [roots, List.lookup_cons_self]
  have other : ∀ r, r ≠ root → T.rootVer r = S.rootVer r := by
    intro r ne
    unfold State.rootVer
    rw [roots, List.lookup_cons, show (r == root) = false from beq_eq_false_iff_ne.2 ne]
    exact lookup_filter_ne root r ne _
  have memT : ∀ {r v}, (r, v) ∈ S.roots → (r, v) ∈ T.roots := by
    intro r v mem
    rw [roots]
    exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem, by simpa using off mem⟩)
  have place : ∀ r, (S.rootVer r).isSome = true → w.place r = u.place r := by
    intro r some_
    rw [coverT.2.1, cover.2.1]
    refine places r fun eq => ?_
    rw [eq, newRoot] at some_
    cases some_
  have stay : ∀ r k, S.rootVer r = some k → T.rootVer r = some k := by
    intro r k here
    have ne : r ≠ root := fun eq => by
      rw [eq, newRoot] at here
      cases here
    rw [other r ne]
    exact here
  have old := carried_open wS wT sub formals keeps took place entry (A := A) cover (p := p) away agree stay ty opened
  have carried : CarriedWith σ S u a A T w b (With p ty A) (fun _ => True) before after :=
    ⟨wT, sub, keeps, entry, fun x has _ => move place stay x has, old.placed⟩
  have apart := away_inside cover al away
  refine aliveWith_next wS cover insert al carried ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ _ eq => by rw [unmarked] at eq; cases eq)
  · rcases opened with rfl | known
    · exact aligned_root (aligned_off agree al.aligned fun x tx one => ⟨apart x tx one, one⟩) apart
    · refine aligned_off agree al.aligned ?_
      rintro x tx (one | ⟨rfl, rfl⟩)
      · exact ⟨apart x tx one, one⟩
      · exact ⟨apart _ _ known, known⟩
  · rintro x tx (one | ⟨rfl, _⟩)
    · obtain ⟨y, mem, over⟩ := al.inside x tx one
      exact ⟨y, cover_kept wS wT sub keeps (fun r v root' => .inr ⟨⟨v, memT root'⟩, formals r, places r (off root')⟩) mem,
        over⟩
    · exact ⟨x, cover_mem.2 ⟨root, ver, by rw [roots]; exact List.mem_cons_self, .inl ⟨(formals root).trans own, at_⟩⟩,
        covers_self x⟩
  · intro r d formal
    rw [← formals r]
    exact formal
  · intro r old d _ _ entered
    have ne : d.parameter ≠ root := by
      intro eq
      rw [eq, self] at entered
      exact named (Option.some.inj entered)
    rw [other _ ne] at entered
    exact ⟨entered, places _ ne⟩
  · exact fun r v q h mem _ _ at' held refers valid => ⟨still (r, v) mem q h at' held refers valid, trivial⟩
  · intro r v mem
    rw [roots] at mem
    rcases List.mem_cons.1 mem with eq | mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have none_ := (formals r).trans own
      refine .inr ⟨?_, ?_, ?_, ?_, bound.1, .inr ⟨none_, ?_⟩, ?_⟩
      · intro _ q ty' at' typed'
        obtain rfl := Option.some.inj (at_.symm.trans at')
        exact ⟨empty, .inr ⟨rfl, Option.some.inj (typed'.symm.trans typed)⟩⟩
      · intro _ q _ _
        by_cases active : ∃ t, T.tyOf v = some t ∧ (σ.referent t).isSome = true ∧ T.placesKnown v = true
        · obtain ⟨t, ht, ref, known⟩ := active
          exact ((bound.2.resolve_left (by rw [known]; decide)) t ht ref).2.1
        · exact insert v fun _ t _ _ ht ref known => (active ⟨t, ht, by rw [ref]; rfl, known⟩).elim
      · intro t typed' ref known
        rcases bound.2 with one | one
        · rw [one] at known
          cases known
        · exact (one t typed' ref).2.2.1
      · intro t formal typed' ref
        rcases bound.2 with one | one
        · exact one
        · rw [(one t typed' ref).1.1, (one t typed' ref).1.2] at formal
          rcases formal with formal | formal <;> cases formal
      · intro q at' r' old q' mem' formal' place'
        obtain rfl := Option.some.inj (at_.symm.trans at')
        exact (separate (r', old) mem' formal' q' place').symm
      · intro t typed' ref known
        rcases bound.2 with one | one
        · rw [one] at known
          cases known
        · exact (one t typed' ref).2.2.2
    · have mem := (List.mem_filter.1 mem).1
      exact .inl ⟨mem, places r (off mem), formals r, fun _ _ _ _ _ one => .inl one⟩

theorem alive_open {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (formals : ∀ r, T.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took) {a b : ArrivalAt σ} (entry : b.entry = a.entry)
    (cover : CoversUnder σ S a u) (coverT : CoversUnder σ T b w) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A)
    {root ver : String} {p : Place} {ty : σ.Ty} (empty : p.path = []) (at_ : b.place root = some p)
    (places : ∀ r, r ≠ root → b.place r = a.place r) {changed : Root} (away : Away S a changed)
    (agree : AgreeOff changed a.store b.store) (opened : changed = p.root ∨ A p ty)
    (separate : ∀ rv ∈ S.roots, (S.formal? rv.1).isSome = true → ∀ q, a.place rv.1 = some q → q.root ≠ p.root)
    (newRoot : S.rootVer root = none) (own : S.formal? root = none)
    (roots : T.roots = (root, ver) :: S.roots.filter (·.1 != root)) (typed : T.tyOf ver = some ty)
    (named : ver ≠ entryVerName root)
    (still : ∀ rv ∈ S.roots, ∀ q h, a.place rv.1 = some q → a.store.get? q = some h → h.targets.isSome = true →
      σ.refValid b.history q.root = true → σ.refValid a.history q.root = true)
    (bound : Bound σ T w b.store (With p ty A) root ver) (unmarked : b.saved = none) :
    Alive σ T w b (With p ty A) := by
  refine aliveWith_open wS wT sub formals keeps took entry cover coverT al empty at_ places away agree opened
    separate newRoot own roots typed named still bound (fun _ => Inactive.tracked) ?_ unmarked
  intro place stay x has
  exact (carried_open wS wT sub formals keeps took place entry (A := A) cover (p := p) away agree stay ty opened).tracked
    x has (fun _ _ => trivial)

theorem agree_put {s t : Store} {p : Place} {h : Option Held} (put : s.put p h = some t) : AgreeOff p.root s t := by
  intro q ne
  refine get?_put_apart put ?_
  have none_ : ∀ {x y : Place}, x.root ≠ y.root → x.covers y = false := fun ne =>
    Bool.eq_false_iff.2 fun one => ne (covers_iff.1 one).1.symm
  rw [Place.overlaps, none_ ne, none_ ne.symm]
  rfl

/-- What the old bindings and the new version share at a declaration
or an atomic entry. Only the new root can have changed contents. -/
structure Opening (S : State σ) (a : ArrivalAt σ) (T : State σ) (b : ArrivalAt σ)
    (root ver : String) : Prop where
  roots : T.roots = (root, ver) :: S.roots.filter (·.1 != root)
  places : ∀ r, r ≠ root → b.place r = a.place r
  off : ∃ r, Away S a r ∧ AgreeOff r a.store b.store
  valid : ∀ rv ∈ S.roots, ∀ q h, a.place rv.1 = some q → a.store.get? q = some h → h.targets.isSome = true →
    σ.refValid b.history q.root = true → σ.refValid a.history q.root = true

/-- What a declaration uses of tracking. The new binding copies the
source and storage outside the fresh root agrees. -/
structure OpeningRules (tr : Tracking σ) : Prop where
  ordinary : ∀ {T w s B z}, Inactive T w z → tr T w s B z
  copy : ∀ {T w s B x y}, tr T w s B y →
    T.targetsOf T.nodes.length x = T.targetsOf T.nodes.length y →
    T.placesKnown x = T.placesKnown y → T.tyOf x = T.tyOf y →
    contentIn (evalAll σ w T) x = contentIn (evalAll σ w T) y → tr T w s B x
  source : ∀ {T w s B x}, tr T w s B x → ∀ h t ty, contentIn (evalAll σ w T) x = some h →
    T.tyOf x = some t → σ.referent t = some ty → T.placesKnown x = true → SelectedSource σ T w s x h ty
  move : ∀ {S T : State σ} {u w : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    {p : Place} {ty : σ.Ty} {changed : Root}, S.WellFormed = true → T.WellFormed = true →
    (∀ n ∈ S.nodes, n ∈ T.nodes) → (∀ r, T.formal? r = S.formal? r) →
    KeepsInputs S u w → w.took = u.took → (∀ r, (S.rootVer r).isSome = true → w.place r = u.place r) →
    b.entry = a.entry → CoversUnder σ S a u → Away S a changed → AgreeOff changed a.store b.store → (changed = p.root ∨ A p ty) →
    (∀ r k, S.rootVer r = some k → T.rootVer r = some k) →
    ∀ z, S.has z = true → tr S u a.store A z → tr T w b.store (With p ty A) z

theorem opening_ordinary : OpeningRules (σ := σ) (Tracked σ) := by
  refine ⟨Inactive.tracked, ?_, ?_, ?_⟩
  · intro T w s B x y old targets known types content
    unfold Tracked at *
    rw [targets, known, types, content]
    exact old
  · intro T w s B x old h t ty hc ht hr hk
    obtain ⟨tg, one, settled⟩ := old h t ty hc ht hr hk
    exact ⟨tg, one, settled.at_⟩
  · intro S T u w a b A p ty changed wf well sub formals keeps took place entry cover away agree opened stay z has
    exact (carried_open wf well sub formals keeps took place entry (A := A) cover (p := p) away agree stay ty
      opened).tracked z has (fun _ _ => trivial)

/-- What an act asks of a reference that a binding that comes to exist is given. -/
theorem aliveWith_declare {tr : Tracking σ} (rules : OpeningRules tr) (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {x root y ver : String}
    (formed : (Act.declare x root y ver).formedIn S = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : AliveWith σ S u a A (tr S u a.store A))
    (taken : ActTaken σ S u a b (.declare x root y ver)) (output : ActOutput S (.declare x root y ver) u w)
    (coverT : CoversUnder σ (S.perform (.declare x root y ver)) b w)
    (gives : ∀ t, S.tyOf (S.canon y) = some t → (σ.referent t).isSome = true → tr S u a.store A (S.canon y))
    (there : Present σ S u (S.canon y)) (plain : referentBinding root = none) :
    (∃ B, AfterWith tr S u a A (.declare x root y ver) w b B) ∧
    let T := S.perform (.declare x root y ver)
    Opening S a T b root ver ∧ (∃ t, S.tyOf (S.canon y) = some t ∧ T.node? ver = some ⟨ver, .ver (.value (S.canon y)), t⟩) := by
  have wf := wellFormed_iff.1 wS
  have wT := (perform_addsWF laws wf _ formed).2.wellFormed
  obtain ⟨p, at_, put, entry, took, places, _, beside, _, hist, empty, _, unmarked⟩ := taken
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨h1, h2⟩, h3⟩ := formed
  have fresh := fresh_name h1
  have valueS : S.isVal (S.canon y) = true := h3
  have hasS := has_of_isVal valueS
  obtain ⟨ty, ht⟩ := tyOf_of_has hasS
  have shape : S.perform (.declare x root y ver) =
      { (S.addNode ver (.ver (.value (S.canon y))) ty).setRoot root ver with names := (x, root) :: S.names } := by
    show S.declare x root y ver = _
    simp only [State.declare, ht]
  have node : (S.perform (.declare x root y ver)).node? ver = some ⟨ver, .ver (.value (S.canon y)), ty⟩ := by
    rw [shape]
    exact addNode_node?_self S ver _ ty fresh.new
  have nodes : (S.perform (.declare x root y ver)).nodes = ⟨ver, .ver (.value (S.canon y)), ty⟩ :: S.nodes := by
    rw [shape]
    exact addNode_nodes S ver _ ty fresh.new
  have rootsT : (S.perform (.declare x root y ver)).roots = (root, ver) :: S.roots.filter (·.1 != root) := by
    rw [shape]
    show (root, ver) :: (S.addNode ver _ ty).roots.filter (·.1 != root) = _
    rw [addNode_roots]
  have known : (S.perform (.declare x root y ver)).known = S.known := by
    rw [shape]
    exact addNode_known S ver _ ty
  have names : (S.perform (.declare x root y ver)).names = (x, root) :: S.names := by rw [shape]
  have own : S.formal? root = none := by
    cases e : S.formal? root with
    | none => rfl
    | some d => exact absurd rfl (known_ne_of_placed wf h2 _ (known_of_formal e))
  have formals : ∀ r, (S.perform (.declare x root y ver)).formal? r = S.formal? r := by
    intro r
    by_cases eq : r = root
    · rw [eq, own, formal?_eq, names]
      simp
    · rw [formal?_eq, formal?_eq, known, names, List.any_cons,
        show ((x, root).2 == r) = false from beq_eq_false_iff_ne.2 (Ne.symm eq), Bool.false_or]
  unfold AfterWith
  generalize S.perform (.declare x root y ver) = T at *
  have sub : ∀ n ∈ S.nodes, n ∈ T.nodes := fun n mem => by
    rw [nodes]
    exact List.mem_cons_of_mem _ mem
  have newRoot := (placementFresh_parts h2).1
  have away : Away S a p.root := by
    intro rv mem q at' eq
    have over := beside rv mem q at'
    have here : p.covers q = true := covers_iff.2 ⟨eq, by rw [empty]; exact List.nil_prefix⟩
    rw [Place.overlaps, here, Bool.or_true] at over
    cases over
  have agree := agree_put put
  have took' : w.took = u.took := by rw [coverT.1, cover.1, took]
  have place : ∀ r, (S.rootVer r).isSome = true → w.place r = u.place r := by
    intro r some_
    rw [coverT.2.1, cover.2.1]
    refine places r fun eq => ?_
    rw [eq, newRoot] at some_
    cases some_
  have stay : ∀ r k, S.rootVer r = some k → T.rootVer r = some k := by
    intro r k here
    have ne : r ≠ root := fun eq => by
      rw [eq, newRoot] at here
      cases here
    unfold State.rootVer at here ⊢
    rw [rootsT, List.lookup_cons, show (r == root) = false from beq_eq_false_iff_ne.2 ne]
    exact (lookup_filter_ne root r ne _).trans here
  have move := rules.move (A := A) (p := p) (ty := ty) wS wT sub formals output.1 took' place entry cover away agree (.inl rfl) stay
  have typed : T.tyOf ver = some ty := Extend.tyOf_of_node? node
  have still : ∀ rv ∈ S.roots, ∀ q h, a.place rv.1 = some q → a.store.get? q = some h → h.targets.isSome = true →
      σ.refValid b.history q.root = true → σ.refValid a.history q.root = true := by
    intro rv mem q h at' held refers valid
    unfold historyAfter at hist
    refine (valid_kept (Bool.and_eq_true_iff.1 hist).1 (r := rv.1) (ver := rv.2) mem at' ?_ held refers valid).1
    refine Bool.eq_false_iff.2 fun eq => ?_
    exact away rv mem q at' (by rw [eq_of_beq eq])
  refine ⟨?_, ⟨rootsT, places, ⟨p.root, away, agree⟩, still⟩, ⟨ty, ht, node⟩⟩
  refine ⟨With p ty A, aliveWith_open wS wT sub formals output.1 took' entry cover coverT al empty at_ places away agree
    (.inl rfl) (fun rv mem _ => away rv mem) newRoot
    own rootsT typed (ValueActs.fresh_ne_entry h1 root) still ⟨?_, ?_⟩ (fun _ => rules.ordinary)
        (fun _ _ => move) unmarked, fun z has _ => move z has⟩
  · intro n old z here kind
    rw [node] at here
    obtain rfl := Option.some.inj here
    cases kind
  · cases here : T.placesKnown ver with
    | false => exact .inl rfl
    | true =>
    right
    intro t typed' ref
    obtain rfl := Option.some.inj (typed.symm.trans typed')
    obtain ⟨targets, same⟩ := passes_on wT (node?_mem node).1 (.inr (.inl rfl))
    have still := move _ hasS (gives ty ht ref)
    have contents : contentIn (evalAll σ w T) ver = contentIn (evalAll σ w T) (S.canon y) :=
      Writes.content_node (wellFormed_iff.1 wT) w node rfl
    have typeT : T.tyOf (S.canon y) = some ty := by
      rw [tyOf_cases wS wT sub (.inl hasS)]
      exact ht
    have through : tr T w b.store (With p ty A) ver :=
      rules.copy still targets same (typed.trans typeT.symm) contents
    refine ⟨⟨(formals root).trans own, plain⟩, through, fun z content => ?_, ?_⟩
    rotate_left
    · rw [contents, content_kept wS wT sub output.1 hasS]
      exact there ty ht ref ((known_in wS wT sub hasS).symm.trans (same.symm.trans here))
    obtain ⟨el, ref'⟩ := Option.isSome_iff_exists.1 ref
    obtain ⟨tg, _, hit⟩ := rules.source through _ ty el content typed ref' here
    have := hit
    rw [target_refers] at this
    cases this

theorem alive_declare (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {x root y ver : String}
    (formed : (Act.declare x root y ver).formedIn S = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A)
    (taken : ActTaken σ S u a b (.declare x root y ver)) (output : ActOutput S (.declare x root y ver) u w)
    (coverT : CoversUnder σ (S.perform (.declare x root y ver)) b w)
    (gives : ∀ t, S.tyOf (S.canon y) = some t → (σ.referent t).isSome = true → Tracked σ S u a.store A (S.canon y))
    (there : Present σ S u (S.canon y)) (plain : referentBinding root = none) :
    (∃ B, After σ S u a A (.declare x root y ver) w b B) ∧
    let T := S.perform (.declare x root y ver)
    Opening S a T b root ver ∧ (∃ t, S.tyOf (S.canon y) = some t ∧ T.node? ver = some ⟨ver, .ver (.value (S.canon y)), t⟩) := by
  exact aliveWith_declare opening_ordinary laws wS formed cover al taken output coverT gives there plain

/-- When all reads agree, any root outside the finitely many placements
witnesses `Opening.off`. No new object is allocated. -/
private theorem unused_root (S : State σ) (a : ArrivalAt σ) : ∃ r, Away S a r := by
  have bound : ∀ xs : List (String × String), ∃ n : Nat, ∀ rv ∈ xs, ∀ q, a.place rv.1 = some q →
      ∀ k ≥ n, q.root ≠ .state ([], k) := by
    intro xs
    induction xs with
    | nil => exact ⟨0, fun _ mem => absurd mem List.not_mem_nil⟩
    | cons x xs ih =>
      obtain ⟨n, ih⟩ := ih
      let index : Root → Nat := fun r => match r with | .state o => o.2 | _ => 0
      let top := ((a.place x.1).map fun p => index p.root).getD 0
      refine ⟨n + top + 1, ?_⟩
      intro rv mem q at_ k large
      rcases List.mem_cons.1 mem with rfl | mem
      · intro eq
        have same : top = k := by simp [top, at_, eq, index]
        omega
      · exact ih rv mem q at_ k (by omega)
  obtain ⟨n, off⟩ := bound S.roots
  exact ⟨.state ([], n), fun rv mem q at_ => off rv mem q at_ n (Nat.le_refl n)⟩

/-- If an earlier name already stands under the object's root, it stands
at the whole state, at the type being opened, and no read changes. -/
private theorem atomic_off {S : State σ} {a b : ArrivalAt σ} {u : SValuation}
    {A : Place → σ.Ty → Prop} (wf : WF S) {tr : String → Prop} (al : AliveWith σ S u a A tr) {p : Place} {ty : σ.Ty}
    (empty : p.path = []) (matching : SameStateType S a p ty)
    (apart : StoreRootApart S a p.root ∨ b.store.root? p.root = a.store.root? p.root)
    (agree : AgreeOff p.root a.store b.store)
    (separate : ∀ rv ∈ S.roots, (S.formal? rv.1).isSome = true → ∀ q, a.place rv.1 = some q → q.root ≠ p.root) :
    ∃ r, Away S a r ∧ AgreeOff r a.store b.store ∧ (r = p.root ∨ A p ty) := by
  by_cases away : Away S a p.root
  · exact ⟨_, away, agree, .inl rfl⟩
  obtain ⟨rv, bad⟩ := Classical.not_forall.1 away
  obtain ⟨mem, bad⟩ := Classical.not_imp.1 bad
  obtain ⟨q, bad⟩ := Classical.not_forall.1 bad
  obtain ⟨placed, bad⟩ := Classical.not_imp.1 bad
  have eq : q.root = p.root := Classical.byContradiction bad
  have ordinary : S.formal? rv.1 = none := by
    cases f : S.formal? rv.1 with
    | none => rfl
    | some d => exact absurd eq (separate rv mem (by rw [f]; rfl) q placed)
  obtain ⟨n, _, node, _⟩ := isVer_iff.1 (wf.rootsVer rv mem)
  have path := (al.root rv.1 rv.2 q n.ty mem ordinary placed (tyOf_of_node? node)).1
  have same : q = p := by
    show Place.mk q.root q.path = Place.mk p.root p.path
    rw [eq, path, empty]
  subst q
  obtain ⟨r, off⟩ := unused_root S a
  refine ⟨r, off, ?_, .inr (al.root rv.1 rv.2 p ty mem ordinary placed (matching rv mem ordinary placed)).2⟩
  rcases apart with exclusive | unchanged
  · have test := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 exclusive rv mem)).1
    rw [placed, Option.all_some] at test
    simp at test
  · intro x _
    by_cases root : x.root = p.root
    · unfold Store.get?
      rw [root, unchanged]
    · exact agree x root

theorem aliveWith_atomic {tr : Tracking σ} (rules : OpeningRules tr) (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {root ver site : String} {ty : σ.Ty}
    (formed : (Act.atomic root ver ty site).formedIn S = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : AliveWith σ S u a A (tr S u a.store A))
    (taken : ActTaken σ S u a b (.atomic root ver ty site)) (output : ActOutput S (.atomic root ver ty site) u w)
    (coverT : CoversUnder σ (S.perform (.atomic root ver ty site)) b w) :
    (∃ B, AfterWith tr S u a A (.atomic root ver ty site) w b B) ∧
    let T := S.perform (.atomic root ver ty site)
    Opening S a T b root ver ∧ (T.placesKnown ver = false) := by
  have wf := wellFormed_iff.1 wS
  have grownS := perform_addsWF laws wf _ formed
  have wT := grownS.2.wellFormed
  have sub := grownS.1.nodes
  obtain ⟨p, ⟨at_, refs, apart⟩, _, entry, took, places, agree, _, _, _, _, hist, empty, matching, unmarked⟩ := taken
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩ := formed
  have fresh := fresh_name h1
  have grown : JoinStages.Grows
      { (S.addNode ver (.ver .base) ty).setRoot root ver with
        known := ((S.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }
      (S.perform (.atomic root ver ty site)) := by
    show JoinStages.Grows _ (S.atomicEntry root ver ty site)
    unfold State.atomicEntry
    dsimp only
    refine (JoinStages.readInto_grows _ _ _ _).trans (JoinStages.foldl_grows (fun s a => ?_) _ _)
    obtain ⟨c, i⟩ := a
    dsimp only
    split
    · exact JoinStages.addRead_grows _ _ _ _ _ _
    · exact JoinStages.Grows.refl _
  have mem : (⟨ver, .ver .base, ty⟩ : SNode σ) ∈ (S.perform (.atomic root ver ty site)).nodes :=
    grown.nodes.subset (List.mem_of_find?_eq_some (addNode_node?_self S ver (.ver .base) ty fresh.new))
  have rootsT : (S.perform (.atomic root ver ty site)).roots = (root, ver) :: S.roots.filter (·.1 != root) := by
    rw [grown.roots]
    show (root, ver) :: (S.addNode ver _ ty).roots.filter (·.1 != root) = _
    rw [addNode_roots]
  have known : (S.perform (.atomic root ver ty site)).known = S.known.filter (·.1 != root) := by
    rw [grown.known]
    show (S.addNode ver _ ty).known.filter (·.1 != root) = _
    rw [addNode_known]
  have names : (S.perform (.atomic root ver ty site)).names = S.names := by
    rw [grown.names]
    exact addNode_names S ver _ ty
  have others := known_ne_of_placed wf h2
  have own : S.formal? root = none := by
    cases e : S.formal? root with
    | none => rfl
    | some d => exact absurd rfl (others _ (known_of_formal e))
  have formals : ∀ r, (S.perform (.atomic root ver ty site)).formal? r = S.formal? r := by
    refine formal?_of_eq ?_ names
    rw [known, List.filter_eq_self.2 fun e he => by simpa using others e he]
  have typed : (S.perform (.atomic root ver ty site)).tyOf ver = some ty := tyOf_of_mem grownS.2.nodup mem
  unfold AfterWith
  generalize S.perform (.atomic root ver ty site) = T at *
  have newRoot := (placementFresh_parts h2).1
  have separate : ∀ rv ∈ S.roots, (S.formal? rv.1).isSome = true → ∀ q, a.place rv.1 = some q → q.root ≠ p.root := by
    intro rv here formal q at'
    have one := List.all_eq_true.1 refs rv here
    obtain ⟨d, found⟩ := Option.isSome_iff_exists.1 formal
    simpa [found, at'] using one
  obtain ⟨changed, away, off, opened⟩ := atomic_off (b := b) wf al empty matching apart agree separate
  have took' : w.took = u.took := by rw [coverT.1, cover.1, took]
  have place : ∀ r, (S.rootVer r).isSome = true → w.place r = u.place r := by
    intro r some_
    rw [coverT.2.1, cover.2.1]
    refine places r fun eq => ?_
    rw [eq, newRoot] at some_
    cases some_
  have stay : ∀ r k, S.rootVer r = some k → T.rootVer r = some k := by
    intro r k here
    have ne : r ≠ root := fun eq => by
      rw [eq, newRoot] at here
      cases here
    unfold State.rootVer at here ⊢
    rw [rootsT, List.lookup_cons, show (r == root) = false from beq_eq_false_iff_ne.2 ne]
    exact (lookup_filter_ne root r ne _).trans here
  have move := rules.move (A := A) (p := p) (ty := ty) wS wT sub formals output.1 took' place entry cover away off opened stay
  have still : ∀ rv ∈ S.roots, ∀ q h, a.place rv.1 = some q → a.store.get? q = some h → h.targets.isSome = true →
      σ.refValid b.history q.root = true → σ.refValid a.history q.root = true := by
    intro rv here q h at' held refers valid
    have one := List.all_eq_true.1 hist rv here
    dsimp only at one
    rw [at', Option.all_some, held, Option.all_some] at one
    have some_ : h.targets.isNone = false := by
      cases e : h.targets with
      | none => rw [e] at refers; cases refers
      | some _ => rfl
    rw [some_, Bool.false_or, valid, beq_iff_eq] at one
    exact one.symm
  refine ⟨?_, ⟨rootsT, places, ⟨changed, away, off⟩, still⟩, unknown_of_kind wT mem trivial⟩
  refine ⟨With p ty A, aliveWith_open wS wT sub formals output.1 took' entry cover coverT al empty at_ places away off opened separate newRoot
    own rootsT typed (ValueActs.fresh_ne_entry h1 root) still ⟨?_, .inl (unknown_of_kind wT mem trivial)⟩ (fun _ => rules.ordinary)
      (fun _ _ => move) unmarked, fun z has _ was => move z has was⟩
  · intro n old z here kind
    have same : T.node? ver = some ⟨ver, .ver .base, ty⟩ := node?_of_mem (wellFormed_iff.1 wT).nodup mem
    rw [same] at here
    obtain rfl := Option.some.inj here
    cases kind

theorem alive_atomic (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {root ver site : String} {ty : σ.Ty}
    (formed : (Act.atomic root ver ty site).formedIn S = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A)
    (taken : ActTaken σ S u a b (.atomic root ver ty site)) (output : ActOutput S (.atomic root ver ty site) u w)
    (coverT : CoversUnder σ (S.perform (.atomic root ver ty site)) b w) :
    (∃ B, After σ S u a A (.atomic root ver ty site) w b B) ∧
    let T := S.perform (.atomic root ver ty site)
    Opening S a T b root ver ∧ (T.placesKnown ver = false) := by
  exact aliveWith_atomic opening_ordinary laws wS formed cover al taken output coverT

/-! ## A root that leaves -/

theorem scope_off {h : Held} {rs : List Root} (kept : h.endedBy (.scopeEnd rs) = false) {r : Root} (mem : r ∈ rs) :
    ∀ x, x ∈ anchors h ∨ x ∈ heldPlaces h → x.root ≠ r := by
  unfold Held.endedBy at kept
  rw [Bool.or_eq_false_iff] at kept
  obtain ⟨targets, support⟩ := kept
  have off : ∀ x : Place, rs.any (fun s => x.root == s) = false → x.root ≠ r := by
    intro x none_ eq
    have := any_none none_ mem
    rw [eq, beq_self_eq_true] at this
    cases this
  have each : ∀ x ∈ h.targets.getD [], x.root ≠ r := fun x mem => off x (any_none targets mem)
  cases h with
  | owned _ =>
    rintro x (one | one) <;> cases one
  | ref _ _ => exact fun x one => each x (one.elim id id)
  | range b es ks =>
    rintro x (one | one)
    · rw [List.mem_singleton.1 one]
      have mem : b.toPlace ∈ (Held.range b es ks).support.places := List.mem_append_left _ List.mem_cons_self
      exact off b.toPlace (any_none (f := rangePathEnds _) support mem)
    · exact each x one

/-- On scope exit the store is unchanged. The aligned set retains
the places outside the scope. Each surviving target keeps its root. -/
def LeaveMove (tr : Tracking σ) : Prop :=
  ∀ {S T : State σ} {u w : SValuation} {s : Store} {A B : Place → σ.Ty → Prop} {x : String},
    S.WellFormed = true → T.WellFormed = true → (∀ n ∈ S.nodes, n ∈ T.nodes) →
    (∀ r, T.formal? r = S.formal? r) → KeepsInputs S u w → w.took = u.took → w.place = u.place →
    S.has x = true → (∀ tg h ty, contentIn (evalAll σ u S) x = some h → targetAt σ S u s tg h ty = true →
      ∀ k t, S.rootVer tg.root = some k → S.tyOf k = some t → ∃ y, T.rootVer tg.root = some y ∧ T.tyOf y = some t) →
    (∀ y ty, B y ty → A y ty) → (∀ tg h ty, contentIn (evalAll σ u S) x = some h →
      Settled σ S u s A tg h ty → Settled σ S u s B tg h ty) → tr S u s A x → tr T w s B x

theorem aliveWith_leave {tr : Tracking σ} (ordinary : ∀ {T w s B x}, Inactive T w x → tr T w s B x)
    (move : LeaveMove tr) {S : State σ} (wS : S.WellFormed = true) {root : String}
    (formed : (Act.leave root).formedIn S = true) (own : S.formal? root = none) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : AliveWith σ S u a A (tr S u a.store A))
    (taken : ActTaken σ S u a b (.leave root)) (output : ActOutput S (.leave root) u w)
    (coverT : CoversUnder σ (S.perform (.leave root)) b w) (wT : (S.perform (.leave root)).WellFormed = true) :
    ∃ B, AfterWith tr S u a A (.leave root) w b B := by
  obtain ⟨same, _, hist⟩ := taken
  have store : b.store = a.store := by rw [same]
  have entry : b.entry = a.entry := by rw [same]
  have places : b.place = a.place := by rw [same]
  have took : b.took = a.took := by rw [same]
  have formed : (S.rootVer root).isSome = true := formed
  obtain ⟨ver, here⟩ := Option.isSome_iff_exists.1 formed
  have memS := mem_of_lookup _ here
  obtain ⟨p, at_, _⟩ := cover.2.2.2.1 (root, ver) memS
  have at_ : a.place root = some p := at_
  obtain ⟨ty, typed⟩ := Writes.version_typed (wellFormed_iff.1 wS) here
  have empty := (al.root root ver p ty memS own at_ typed).1
  have leaving : a.leaving root = [p.root] := by
    unfold ArrivalAt.leaving
    rw [at_]
    obtain ⟨r, path⟩ := p
    dsimp only at empty
    rw [empty]
  have formals : ∀ r, (S.perform (.leave root)).formal? r = S.formal? r := by
    intro r
    by_cases eq : r = root
    · rw [eq, own]
      cases e : (S.perform (.leave root)).formal? root with
      | none => rfl
      | some d =>
        have one : (root, d) ∈ S.known.filter (·.1 != root) := known_of_formal e
        simpa using (List.mem_filter.1 one).2
    · exact FormsProof.leave_formal? eq
  have rootsT : (S.perform (.leave root)).roots = S.roots.filter (·.1 != root) := rfl
  have sub : ∀ n ∈ S.nodes, n ∈ (S.perform (.leave root)).nodes := fun _ mem => mem
  have ends : (Act.leave root).ends S u a = some (.scopeEnd [p.root]) := by
    show some (InvEv.scopeEnd (a.leaving root)) = _
    rw [leaving]
  unfold historyLeft at hist
  rw [leaving] at hist
  unfold AfterWith
  generalize S.perform (.leave root) = T at *
  have places' : w.place = u.place := by rw [coverT.2.1, cover.2.1, places]
  have took' : w.took = u.took := by rw [coverT.1, cover.1, took]
  have stay : ∀ {r v}, (r, v) ∈ S.roots → r ≠ root → (r, v) ∈ T.roots := by
    intro r v mem ne
    rw [rootsT]
    exact List.mem_filter.2 ⟨mem, by simpa using ne⟩
  -- What lies outside the root that left is covered still.
  have covered : ∀ {y : Place}, y ∈ coverPlaces σ S u a → y.root ≠ p.root → y ∈ coverPlaces σ T w b := by
    intro y mem ne
    refine cover_kept wS wT sub output.1 (fun r v root' => ?_) mem
    by_cases eq : r = root
    · rw [eq]
      refine .inl ⟨own, fun one => ne ?_⟩
      rw [Option.some.inj (at_.symm.trans one)]
    · exact .inr ⟨⟨v, stay root' eq⟩, formals r, by rw [places]⟩
  let B : Place → σ.Ty → Prop := fun x tx => A x tx ∧ ∃ y ∈ coverPlaces σ T w b, y.covers x = true
  have same' : ∀ x tx, x.root ≠ p.root → (B x tx ↔ A x tx) := by
    refine fun x tx ne => ⟨And.left, fun one => ⟨one, ?_⟩⟩
    obtain ⟨y, mem, over⟩ := al.inside x tx one
    exact ⟨y, covered mem fun eq => ne ((covers_iff.1 over).1.trans eq), over⟩
  have agree : AgreeOff p.root a.store b.store := fun q _ => by rw [store]
  have carried : CarriedWith σ S u a A T w b B (fun h => h.endedBy (.scopeEnd [p.root]) = false)
      (tr S u a.store A) (tr T w b.store B) := by
    refine ⟨wT, sub, output.1, entry, fun x has kept was => ?_, fun h kept _ ty' y mem one => ?_⟩
    · rw [store]
      refine move wS wT sub formals output.1 took' places' has ?_ (fun _ _ h => h.1) ?_ was
      · intro tg h ty contentS at' k b' hk hb
        have spared := scope_off (kept h contentS) List.mem_cons_self
        have ne : tg.root ≠ root := by
          intro eq
          obtain ⟨q, k', place, _, inside⟩ := target_root cover at'
          rw [eq, at_] at place
          obtain rfl := Option.some.inj place
          cases h with
          | owned z =>
            rw [target_refers] at at'
            cases at'
          | ref q ks => exact spared q (.inl List.mem_cons_self) (inside q (.inl List.mem_cons_self))
          | range q es ks =>
            exact spared q.toPlace (.inl List.mem_cons_self) (inside q.toPlace (.inl List.mem_cons_self))
        refine ⟨k, ?_, ?_⟩
        · unfold State.rootVer at hk ⊢
          rw [rootsT]
          exact (lookup_filter_ne root tg.root ne _).trans hk
        · rw [tyOf_cases wS wT sub (.inl (has_of_isVer (wf_rootVer wS _ (mem_of_lookup _ hk))))]
          exact hb
      · intro tg h ty content settled
        exact settled_off (fun _ _ => rfl) same' (scope_off (kept h content) List.mem_cons_self) settled
    · have ne := scope_off kept List.mem_cons_self y.1 (.inr (places_held mem))
      refine ⟨one.imp (same' _ _ ne).2 (WordBeside.map fun z over => wordlike_off agree (fun x tx off => (same' x tx off).1)
        fun e => ne ((covers_iff.1 over).1.trans e)), fun word => ?_⟩
      exact wordlike_off agree.symm (fun x tx off => (same' x tx off).2) ne word
  refine ⟨B, aliveWith_next wS cover (fun _ => ordinary) al carried ?_ (fun x tx one => one.2) ?_ ?_ ?_ ?_ ?_, fun x has kept was =>
    carried.tracked x has (fun h content => kept h content _ ends) was⟩
  · rw [store]
    exact aligned_sub al.aligned fun x t one => one.1
  · intro r d formal
    rw [← formals r]
    exact formal
  · intro r _ d _ _ entered
    refine ⟨?_, by rw [places]⟩
    have mem := mem_of_lookup _ entered
    rw [rootsT] at mem
    have ne : d.parameter ≠ root := by simpa using (List.mem_filter.1 mem).2
    unfold State.rootVer at entered ⊢
    rw [rootsT] at entered
    exact (lookup_filter_ne root _ ne _).symm.trans entered
  rotate_right
  · intro xs rs eq
    obtain ⟨within, _⟩ := al.saved xs rs (by rw [← eq, same])
    have some_ : ∀ r, (T.rootVer r).isSome = true → (S.rootVer r).isSome = true := by
      intro r one
      obtain ⟨z, at'⟩ := Option.isSome_iff_exists.1 one
      have mem := mem_of_lookup _ at'
      rw [rootsT] at mem
      cases e : S.rootVer r with
      | some _ => rfl
      | none => exact absurd e (lookup_ne_none (x := r) (b := z) _ (List.mem_filter.1 mem).1)
    refine ⟨fun r one => within r (some_ r one), fun all => ?_⟩
    obtain ⟨z, at'⟩ := Option.isSome_iff_exists.1 (all root (within root formed))
    have mem := mem_of_lookup _ at'
    rw [rootsT] at mem
    simp at mem
  · intro r v q h mem memT _ at' held refers still
    rw [rootsT] at memT
    exact valid_kept hist mem at' (by simpa using (List.mem_filter.1 memT).2) held refers still
  · intro r v mem
    have old := mem
    rw [rootsT] at old
    refine .inl ⟨(List.mem_filter.1 old).1, by rw [places], formals r, fun q ty' none_ at' _ one => ⟨one, q, ?_, covers_self q⟩⟩
    exact cover_mem.2 ⟨r, v, mem, .inl ⟨(formals r).trans none_, by rw [places]; exact at'⟩⟩

theorem alive_leave {S : State σ} (wS : S.WellFormed = true) {root : String}
    (formed : (Act.leave root).formedIn S = true) (own : S.formal? root = none) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A)
    (taken : ActTaken σ S u a b (.leave root)) (output : ActOutput S (.leave root) u w)
    (coverT : CoversUnder σ (S.perform (.leave root)) b w) (wT : (S.perform (.leave root)).WellFormed = true) :
    ∃ B, After σ S u a A (.leave root) w b B := by
  refine aliveWith_leave (tr := Tracked σ) Inactive.tracked ?_ wS formed own cover al taken output coverT wT
  intro S T u w s A B x wf well sub formals keeps took places has roots _ changeSet old
  refine tracked_move wf well sub formals keeps took (fun r _ => congrFun places r) has roots ?_
  intro h t ty content typed ref known
  obtain ⟨tg, one, settled⟩ := old h t ty content typed ref known
  exact ⟨tg, one, changeSet tg h ty content settled⟩

end HeldReferences
end DescribeProof
end Kernel
