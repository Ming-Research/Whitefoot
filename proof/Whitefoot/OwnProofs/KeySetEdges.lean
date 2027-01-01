module

public import Whitefoot.OwnProofs.TargetIdentities
public import Whitefoot.OwnProofs.SelectorIdentities
public import Whitefoot.OwnProofs.HandlePaths

/-!
# Part L4, block D. A reference's key sets across an edge [REF-1, PRE-1]

A key set a reference depends on before an edge is selected by one of the
reference's dependencies after it. Where the edge enters a head that may
rebind the reference, the head's identities take the values of this key set's
own location (`headerVal`), and the key set stands for the head's identity.
Another key set of the reference is read under another valuation, so the two
may share those identities. The map of target identities is renewed as it is
for the targets (`TargetIdentities.renew`).
-/

@[expose] public section


namespace Kernel
namespace KeySets

open Joins TargetIdentities SelectorIdentities

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val val' v w : Valuation} {s : Store}
  {rt : Root → Option Ty} {act : ActId} {G G' : TargetMap} {q : Place} {l : Loc Ty} {k : Nat} {g : String}

theorem atKey_machine {t : Nat × String} (h : machineName t.2 = true) : G.atKey q t = some (.one q) := by
  simp [TargetMap.atKey, h]

theorem atKey_other {t : Nat × String} (h : machineName t.2 = false) : G.atKey q t = G t := by
  simp [TargetMap.atKey, h]

/-- The clauses of `Loc.selectsKey`. -/
structure Reads (tc : TypeCells Ty) (v : Valuation) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (G : TargetMap) (q : Place) (l : Loc Ty) : Prop where
  known : l.known.steps.all StepR.placed = true
  suffix : ∀ p t suf crossed, l = .cover p t suf crossed → suf.all StepR.placed = true
  selects : locHolds tc v s act l [q] none = true
  typed : l.knownTyped tc v s rt act = true
  below : l.typedBelow tc v s rt (G.atKey q) (.ref q []) = true
  key : (RowEdit.addressTy tc s rt q).any tc.selects = true

theorem reads_iff : l.selectsKey tc v s rt act G q = true ↔ Reads tc v s rt act G q l := by
  unfold Loc.selectsKey
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    refine ⟨h.1.1, ?_, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩
    rintro p t suf _ rfl
    exact h.1.2
  · intro h
    simp only [Bool.and_eq_true]
    refine ⟨⟨h.known, ?_⟩, ⟨h.selects, h.typed⟩, h.below, h.key⟩
    cases l with
    | path => rfl
    | cover p t suf _ => exact h.suffix p t suf _ rfl

omit [DecidableEq Ty] in
theorem resolved_of_placed (h : l.known.steps.all StepR.placed = true) : Joins.Resolved l := by
  intro x hx eq
  have := List.all_eq_true.mp h x hx
  rw [eq] at this
  cases this

/-- A head's cover for the key set reads it with no suffix. -/
theorem own_below {p : RPlace Ty} {t : Nat × String} {crossed : PathCrossings} (h : machineName t.2 = true) :
    Loc.typedBelow tc v s rt (G.atKey q) (.ref q []) (.cover p t [] crossed) = true := by
  simp [Loc.typedBelow, Loc.readsBelow, atKey_machine h, stepsFrom, basesTyped, Sel.wellFormed,
    Sel.matchesCapture, Held.targets, Held.base]

theorem stable_reads {t : Nat × String} (h : machineName t.2 = true) :
    StableAt t (fun l => l.selectsKey tc v s rt act G q = true) := by
  intro l p _ hl hr hp hm
  have old := reads_iff.mp hl
  obtain ⟨tail, eq⟩ := id hp
  obtain ⟨_, held⟩ := stable_known tc v s rt act [q] none (t := t) (l := l) (p := p)
    ⟨resolved_of_placed old.known, Bool.and_eq_true_iff.mpr ⟨old.selects, old.typed⟩⟩ hr hp hm
  obtain ⟨selects, typed⟩ := Bool.and_eq_true_iff.mp held
  refine reads_iff.mpr ⟨?_, ?_, selects, typed, own_below h, old.key⟩
  · have known := old.known
    rw [← eq, List.all_append] at known
    exact (Bool.and_eq_true_iff.mp known).1
  · rintro _ _ _ _ eq'
    cases eq'
    rfl

omit [DecidableEq Ty] in
theorem placed_header (h : Nat) (g : String) (r : SRoot) (pre : List StepTag) (ss : List (StepR Ty)) :
    (headerSteps h g r pre ss).all StepR.placed = ss.all StepR.placed := by
  induction ss generalizing pre with
  | nil => rfl
  | cons x ss ih =>
    simp only [headerSteps, List.all_cons, ih]
    congr 1
    cases x <;> rfl

theorem reads_converted (hg : ∀ p t suf crossed, l = .cover p t suf crossed → machineName g = true)
    (h : Reads tc v s rt act G q l) : Reads tc (headerVal k g l.known v) s rt act G q (l.atHeader k g) := by
  refine ⟨?_, ?_, (locHolds_atHeader k g l [q] none).trans h.selects, (known_header k g l).trans h.typed, ?_, h.key⟩
  · rw [known_atHeader]
    exact (placed_header k g l.known.root [] l.known.steps).trans h.known
  · intro p t suf _ eq
    cases l with
    | path => cases eq
    | cover =>
      cases eq
      rfl
  · cases l with
    | path => rfl
    | cover p t suf crossed => exact own_below (hg p t suf crossed rfl)

theorem reads_header (hg : machineName g = true) (h : Reads tc v s rt act G q l) :
    Reads tc (headerVal k g l.known v) s rt act G q (l.atHeader k g) :=
  reads_converted (fun _ _ _ _ _ => hg) h

/-- A location reads the same key set under two valuations that agree on its
symbols, and under two maps that agree on its identity. -/
theorem reads_congr (hv : ∀ i ∈ l.syms, w i = v i)
    (hG : ∀ p t suf crossed, l = .cover p t suf crossed → G'.atKey q t = G.atKey q t)
    (h : Reads tc v s rt act G q l) : Reads tc w s rt act G' q l := by
  have known : ∀ i ∈ l.known.steps.flatMap StepR.syms, w i = v i := fun i hi => hv i (Loc.mem_syms_of_known hi)
  refine ⟨h.known, h.suffix, (locHolds_congr l [q] none known).trans h.selects, ?_, ?_, h.key⟩
  · have typed := h.typed
    unfold Loc.knownTyped at typed ⊢
    rw [bases_congr _ _ known]
    exact typed
  · cases l with
    | path => rfl
    | cover p t suf _ =>
      have below := h.below
      have hs : ∀ i ∈ suf.flatMap StepR.syms, w i = v i := fun i hi => hv i (List.mem_append.mpr (.inr hi))
      have hm := hG p t suf _ rfl
      cases hg : G.atKey q t with
      | none => simp [Loc.typedBelow, Loc.readsBelow, hg] at below
      | some sel =>
        have eq := stepsFrom_congr (tc := tc) (store := s) sel suf hs
        have eb := bases_congr (tc := tc) (store := s) (rt := rt) suf (some sel) hs
        simpa only [Loc.typedBelow, Loc.readsBelow, hm, hg, eq, eb] using below

omit [DecidableEq Ty] in
/-- After a head's conversion a location names only the head's identities. -/
theorem header_loc_syms (l : Loc Ty) : ∀ i ∈ (l.atHeader k g).syms, i.keyed = machineName g := by
  intro i hi
  cases l with
  | path p => exact header_syms k g p.root [] p.steps i hi
  | cover p t suf _ =>
    simp only [Loc.atHeader, Loc.syms, List.flatMap_nil, List.append_nil] at hi
    exact header_syms k g p.root [] p.steps i hi

/-- The frame's valuation after a step, with a key set's own values for the
identities of key sets. -/
def rekey (val' v : Valuation) : Valuation := fun i => if i.keyed then v i else val' i

theorem rekey_vals (val' v : Valuation) : KeyVals val' (rekey val' v) := by
  intro i hi
  simp [rekey, hi]

theorem rekey_keyed {i : Sym} (hi : i.keyed = true) : rekey val' v i = v i := by simp [rekey, hi]

omit [DecidableEq Ty] in
/-- An identity a key set's location names on entry to a head stands for the
same selection in the renewed map: it is a key set's, or an earlier head's. -/
theorem renewed (h : KeyLoc k l) : ∀ p t suf crossed, l = .cover p t suf crossed →
    (renew k s act G).atKey q t = G.atKey q t := by
  rintro p t suf _ rfl
  have either : (machineName t.2 = true ∧ suf = []) ∨ (machineName t.2 = false ∧ t.1 < k) := h
  rcases either with ⟨m, _⟩ | ⟨m, lt⟩
  · rw [atKey_machine m, atKey_machine m]
  · rw [atKey_other m, atKey_other m]
    simp [renew, Nat.ne_of_lt lt]

/-! ## The handle a location crosses -/

theorem handle_machine (x : String) : machineName ("$handle" ++ x) = true := by
  have h : ("$handle" ++ x).startsWith "$" = true := by
    rw [String.startsWith_string_iff, String.toList_append]
    exact ⟨['h', 'a', 'n', 'd', 'l', 'e'] ++ x.toList, rfl⟩
  unfold machineName
  exact Bool.or_eq_true_iff.mpr (Or.inl h)

/-- A cover of a prefix of a location reads what the location reads. -/
theorem shortened {t : Nat × String} (h : machineName t.2 = true) (old : Reads tc v s rt act G q l) {p : RPlace Ty}
    (hr : p.root = l.known.root) (hp : p.steps <+: l.known.steps) (crossed : PathCrossings) :
    Reads tc v s rt act G q (.cover p t [] crossed) := by
  have at' := reads_iff.mp (stable_reads h (reads_iff.mpr old) hr hp (.refl l.crossed))
  exact ⟨at'.known, fun _ _ _ _ e => (by cases e; rfl), at'.selects, at'.typed, own_below h, at'.key⟩

/-- A path, or a cover with a machine identity and no suffix, as a loop head
describes a key set's location or a handle's. -/
def Own (l : Loc Ty) : Prop :=
  ∀ p t suf crossed, l = .cover p t suf crossed → machineName t.2 = true ∧ suf = []

theorem stable_through {t : Nat × String} {A : SRoot → Prop} {B : Loc Ty → Prop}
    (hB : ∀ p i crossed, machineName i.2 = true → B (.cover p i [] crossed)) :
    StableAt t (fun l => ∃ m, l.handlePart = some m ∧ (A m.known.root ∧ B m) ∧ Reads tc v s rt act G q m) := by
  intro l p crossed hl hr hp hc
  obtain ⟨m, hm, ⟨root, kind⟩, reads⟩ := hl
  obtain ⟨m', hm', same | ⟨eq, root', pre⟩⟩ := handle_short (t := t) hm hr hp hc
  · rw [same] at hm'
    exact ⟨m, hm', ⟨root, kind⟩, reads⟩
  · rw [eq] at hm'
    refine ⟨_, hm', ⟨?_, hB _ _ _ (handle_machine _)⟩, shortened (handle_machine _) reads root' pre _⟩
    show A p.root
    rw [root']
    exact root

private theorem header_front {p : RPlace Ty} {bs : List (StepR Ty)} (cut : beforeContent p.steps = some bs)
    (reads : Reads tc v s rt act G q (.path ⟨p.root, bs⟩)) :
    beforeContent (p.atHeader k g).steps = some (headerSteps k g p.root [] bs) ∧
      Reads tc (headerVal k g p v) s rt act G q (.path ⟨p.root, headerSteps k g p.root [] bs⟩) := by
  constructor
  · show beforeContent (headerSteps k g p.root [] p.steps) = _
    rw [before_header, cut]
    rfl
  · have moved : Reads tc (headerVal k g ⟨p.root, bs⟩ v) s rt act G q
        (.path ⟨p.root, headerSteps k g p.root [] bs⟩) :=
      reads_converted (l := .path ⟨p.root, bs⟩) (fun _ _ _ _ e => by cases e) reads
    refine reads_congr (fun i hi => ?_) (fun _ _ _ _ e => by cases e) moved
    exact agree_syms (agree_prefix (before_front cut) (headerVal_agrees k g p v 0 [] p.steps rfl rfl))
      (headerVal_agrees k g ⟨p.root, bs⟩ v 0 [] bs rfl rfl) i hi

/-- The handle a location crosses is read as well after a head's conversion of
the location, under the identities' values it gives. -/
theorem handle_header {m : Loc Ty} (h : l.handlePart = some m) (reads : Reads tc v s rt act G q m) :
    ∃ m', (l.atHeader k g).handlePart = some m' ∧ Own m' ∧ m'.known.root = m.known.root ∧
      Reads tc (headerVal k g l.known v) s rt act G q m' := by
  cases l with
  | path p =>
    obtain ⟨bs, cut, rfl⟩ := Option.map_eq_some_iff.mp (show (beforeContent p.steps).map _ = some m from h)
    obtain ⟨cut', moved⟩ := header_front (k := k) (g := g) cut reads
    refine ⟨.path ⟨p.root, headerSteps k g p.root [] bs⟩, ?_, fun _ _ _ _ e => (by cases e), rfl, moved⟩
    show (beforeContent (p.atHeader k g).steps).map _ = _
    rw [cut']
    rfl
  | cover a t suf crossed =>
    cases cut : beforeContent a.steps with
    | some bs =>
      simp only [Loc.handlePart, cut] at h
      cases h
      obtain ⟨cut', moved⟩ := header_front (k := k) (g := g) cut reads
      refine ⟨.path ⟨a.root, headerSteps k g a.root [] bs⟩, ?_, fun _ _ _ _ e => (by cases e), rfl, moved⟩
      simp only [Loc.atHeader, Loc.handlePart, cut']
      rfl
    | none =>
      have known : m.known = a := by
        simp only [Loc.handlePart, cut] at h
        split at h
        · cases h
          rfl
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
          rfl
      have start : Reads tc v s rt act G q (.cover a (k, "$handle" ++ g) [] {}) :=
        shortened (handle_machine g) reads (by rw [known]) (by rw [known]; exact List.prefix_refl _) _
      have cut' : beforeContent (a.atHeader k g).steps = none := by
        show beforeContent (headerSteps k g a.root [] a.steps) = none
        rw [before_header, cut]
        rfl
      have entered : (Loc.cover a t suf crossed).crossed.content = true := handle_content h
      refine ⟨.cover (a.atHeader k g) (k, "$handle" ++ g) [] {}, ?_, ?_, by rw [known]; rfl,
        ⟨(placed_header k g a.root [] a.steps).trans start.known, fun _ _ _ _ e => (by cases e; rfl),
          (locHolds_atHeader k g (.cover a (k, "$handle" ++ g) [] {}) [q] none).trans start.selects,
          (known_header k g (.cover a (k, "$handle" ++ g) [] {})).trans start.typed,
          own_below (handle_machine g), start.key⟩⟩
      · simp only [Loc.atHeader, Loc.handlePart, cut', entered, ite_true]
      · rintro _ _ _ _ e
        cases e
        exact ⟨handle_machine g, rfl⟩

/-- What a head asks of a key set's or a handle's location (`Loc.standsAt`) is
its reading, whatever the map gives the targets' identities. -/
theorem stands_of_reads {b : Body Ty} (h : Reads tc v s rt act G q l) (own : Own l) (root : l.stateIn b) :
    l.standsAt tc b v s rt act q = true := by
  unfold Loc.standsAt
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩,
    Bool.and_eq_true_iff.mpr ⟨h.known, Bool.and_eq_true_iff.mpr ⟨h.selects, h.typed⟩⟩⟩
  · cases e : l.known.root with
    | state n => exact List.contains_iff_mem.mpr (root n e)
    | _ => rfl
  · cases l with
    | path => rfl
    | cover p t suf crossed =>
      obtain ⟨name, rfl⟩ := own p t suf crossed rfl
      exact Bool.and_eq_true_iff.mpr ⟨name, rfl⟩

theorem reads_of_stands {b : Body Ty} (h : l.standsAt tc b v s rt act q = true)
    (key : (RowEdit.addressTy tc s rt q).any tc.selects = true) :
    l.stateIn b ∧ Reads tc v s rt act G q l := by
  obtain ⟨front, back⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨root, own⟩ := Bool.and_eq_true_iff.mp front
  obtain ⟨known, back⟩ := Bool.and_eq_true_iff.mp back
  obtain ⟨selects, typed⟩ := Bool.and_eq_true_iff.mp back
  constructor
  · intro n e
    rw [e] at root
    exact List.contains_iff_mem.mp root
  · cases l with
    | path => exact ⟨known, fun _ _ _ _ e => (by cases e), selects, typed, rfl, key⟩
    | cover p t suf crossed =>
      obtain ⟨name, empty⟩ := Bool.and_eq_true_iff.mp own
      obtain rfl := List.isEmpty_iff.mp empty
      exact ⟨known, fun _ _ _ _ e => (by cases e; rfl), selects, typed, own_below name, key⟩

omit [DecidableEq Ty] in
/-- The renewed map gives the handle part of a key set's location the identity
the map gave it. -/
theorem renewed_handle (h : KeyLoc k l) {m : Loc Ty} (hm : l.handlePart = some m) :
    ∀ p t suf crossed, m = .cover p t suf crossed → (renew k s act G).atKey q t = G.atKey q t := by
  rintro p t suf crossed rfl
  cases l with
  | path u =>
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (show (beforeContent u.steps).map _ = _ from hm)
    cases e
  | cover a i ss c =>
    simp only [Loc.handlePart] at hm
    split at hm
    · cases hm
    · split at hm
      · cases hm
        rw [atKey_machine (handle_machine _), atKey_machine (handle_machine _)]
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hm
        cases e
        exact renewed h _ _ _ _ rfl

omit [DecidableEq Ty] in
/-- The same of the handle part of a target's location on entry to a node. -/
theorem renewed_target {rb : List String} {name : String} (own : OwnAt k rb name l) {m : Loc Ty}
    (hm : l.handlePart = some m) :
    ∀ p t suf crossed, m = .cover p t suf crossed → (renew k s act G).atKey q t = G.atKey q t := by
  rintro p t suf crossed rfl
  cases l with
  | path u =>
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (show (beforeContent u.steps).map _ = _ from hm)
    cases e
  | cover a i ss c =>
    simp only [Loc.handlePart] at hm
    split at hm
    · cases hm
    · split at hm
      · cases hm
        rw [atKey_machine (handle_machine _), atKey_machine (handle_machine _)]
      · obtain ⟨_, cut, e⟩ := Option.map_eq_some_iff.mp hm
        cases e
        have away : t.1 ≠ k := by
          intro e
          rw [(own.2.1 e).2] at cut
          cases cut
        cases name : machineName t.2 with
        | true => rw [atKey_machine name, atKey_machine name]
        | false =>
          rw [atKey_other name, atKey_other name]
          simp [renew, away]

/-! ## A frozen value and the handle it is read through -/

/-- What a location says of the frozen value its reference selects places in
(`FrozenAt`, `Loc.selectsFrozenKey`), under valuation `v` and map `G`. -/
def Crosses (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (b : Body Ty) (act : ActId) (held : Held)
    (v : Valuation) (G : TargetMap) (l : Loc Ty) : Prop :=
  (Joins.Resolved l ∧ locHolds tc v s act l (held.targets.getD []) held.base = true) ∧ l.crossesTo tc v s rt b act G held

/-- A frozen key set's location is one that selects the key set as a reference
to it would be, through a handle among `hs`. -/
theorem crosses_iff {b : Body Ty} {hs : List Place} (state : l.stateIn b) :
    l.selectsFrozenKey tc v s rt act G hs q = true ↔ Crosses tc s rt b act (.ref q hs) v G l := by
  unfold Loc.selectsFrozenKey
  constructor
  · intro h
    obtain ⟨front, through⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨plain, holds⟩ := Bool.and_eq_true_iff.mp front
    refine ⟨⟨fun x hx eq => ?_, holds⟩, ?_⟩
    · have := List.all_eq_true.mp plain x hx
      rw [eq] at this
      cases this
    rcases Bool.or_eq_true_iff.mp through with inside | crossed
    · exact Or.inl ((Option.any_eq_true _ _).mp inside)
    · obtain ⟨m, hm, chosen⟩ := (Option.any_eq_true _ _).mp crossed
      obtain ⟨p, hp, found⟩ := List.any_eq_true.mp chosen
      obtain ⟨found, enters⟩ := Bool.and_eq_true_iff.mp found
      obtain ⟨read, handle⟩ := Bool.and_eq_true_iff.mp found
      refine Or.inr ⟨m, p, hm, hp, fun n e => state n ((Loc.handle_root hm).symm.trans e), read, handle, ?_⟩
      rintro z (hz | hz)
      · rw [List.mem_singleton.mp (show z ∈ [q] from hz)]
        exact enters
      · cases hz
  · rintro ⟨⟨plain, holds⟩, through⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun x hx => ?_, holds⟩,
      Bool.or_eq_true_iff.mpr ?_⟩
    · cases x with
      | deref => exact absurd rfl (plain _ hx)
      | _ => rfl
    rcases through with inside | ⟨m, p, hm, hp, _, read, handle, enters⟩
    · exact .inl ((Option.any_eq_true _ _).mpr inside)
    · exact .inr ((Option.any_eq_true _ _).mpr ⟨m, hm, List.any_eq_true.mpr ⟨p, hp,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨read, handle⟩,
          enters q (.inl (List.mem_singleton_self q))⟩⟩⟩)

theorem stable_crosses {b : Body Ty} {held : Held} {t : Nat × String} :
    StableAt t (Crosses tc s rt b act held v G) := by
  intro l p crossed ⟨holds, crosses⟩ hr hp hc
  refine ⟨stable_holds tc v s act (held.targets.getD []) held.base (t := t) holds hr hp hc, ?_⟩
  rcases crosses with ⟨z, root, inside⟩ | ⟨m, z, hm, hz, root, reads, rest⟩
  · exact Or.inl ⟨z, by rw [show (Loc.cover p t [] crossed).known.root = l.known.root from hr]; exact root, inside⟩
  · obtain ⟨m', hm', ⟨root', _⟩, reads'⟩ := stable_through (tc := tc) (v := v) (s := s) (rt := rt) (act := act)
      (G := G) (q := z) (t := t) (A := fun r => ∀ n, r = .state n → n ∈ b.atomicBinders) (B := fun _ => True)
      (fun _ _ _ _ => trivial) ⟨m, hm, ⟨root, trivial⟩, reads_iff.mp reads⟩ hr hp hc
    exact Or.inr ⟨m', z, hm', hz, root', reads_iff.mpr reads', rest⟩

/-- A head's conversion of the location keeps it, its identities taking the
values of the location's own. -/
theorem header_crosses {b : Body Ty} {held : Held} (start : Crosses tc s rt b act held v G l) :
    Crosses tc s rt b act held (headerVal k g l.known v) G (l.atHeader k g) := by
  refine ⟨⟨resolved_atHeader start.1.1, (locHolds_atHeader k g l _ _).trans start.1.2⟩, ?_⟩
  have eq : (l.atHeader k g).known.root = l.known.root := by
    rw [known_atHeader]
    rfl
  rcases start.2 with inside | ⟨m, q, hm, hq, state, reads, rest⟩
  · exact Or.inl (by rw [eq]; exact inside)
  · obtain ⟨m', hm', _, rootM, reads'⟩ := handle_header (k := k) (g := g) hm (reads_iff.mp reads)
    exact Or.inr ⟨m', q, hm', hq, fun n e => state n (rootM.symm.trans e), reads_iff.mpr reads', rest⟩

/-- Only the values of the location's symbols and the meaning of its handle's
identity count. -/
theorem crosses_congr {b : Body Ty} {held : Held} (hv : ∀ i ∈ l.syms, w i = v i)
    (same : ∀ m, l.handlePart = some m → ∀ q p t suf crossed, m = .cover p t suf crossed →
      G'.atKey q t = G.atKey q t) (h : Crosses tc s rt b act held v G l) : Crosses tc s rt b act held w G' l := by
  refine ⟨⟨h.1.1, ?_⟩, h.2.imp_right ?_⟩
  · rw [locHolds_congr l _ _ fun i hi => hv i (Loc.mem_syms_of_known hi)]
    exact h.1.2
  · rintro ⟨m, q, hm, hq, state, reads, rest⟩
    exact ⟨m, q, hm, hq, state, reads_iff.mpr (reads_congr (fun i hi => hv i (handle_syms hm i hi))
      (same m hm q) (reads_iff.mp reads)), rest⟩

/-! ## A dependency across an edge -/

/-- What an edge keeps of one dependency's location, which its own values of
the key identities read: a statement about a valuation, a map of target
identities and a location that a join's shortening, a head's conversion and a
change of the other symbols and identities keep. -/
structure Carried (k : Nat) (s : Store) (act : ActId) (T : Valuation → TargetMap → Loc Ty → Prop) : Prop where
  stable : ∀ {v G t}, machineName t.2 = true → StableAt t (T v G)
  header : ∀ {v G l} (g : String), machineName g = true → T v G l → T (headerVal k g l.known v) G (l.atHeader k g)
  congr : ∀ {v w G l}, (∀ i ∈ l.syms, w i = v i) → T v G l → T w G l
  moved : ∀ {v G l}, KeyLoc k l → T v G l → T v (renew k s act G) l

theorem carried_reads (A : SRoot → Prop) :
    Carried (Ty := Ty) k s act fun v G l => A l.known.root ∧ Reads tc v s rt act G q l where
  stable hm := by
    intro l p crossed hl hr hp _
    exact ⟨hr ▸ hl.1, shortened hm hl.2 hr hp crossed⟩
  header {v G l} g hg h := by
    refine ⟨?_, reads_header hg h.2⟩
    rw [known_atHeader]
    exact h.1
  congr hv h := ⟨h.1, reads_congr hv (fun _ _ _ _ _ => rfl) h.2⟩
  moved hk h := ⟨h.1, reads_congr (fun _ _ => rfl) (renewed hk) h.2⟩

theorem carried_handle (A : SRoot → Prop) :
    Carried (Ty := Ty) k s act fun v G l => ∃ m, l.handlePart = some m ∧ A m.known.root ∧
      Reads tc v s rt act G q m where
  stable {v G t} _ := by
    intro l p crossed ⟨m, hm, root, reads⟩ hr hp hc
    obtain ⟨m', hm', ⟨root', _⟩, reads'⟩ := stable_through (tc := tc) (v := v) (s := s) (rt := rt) (act := act)
      (G := G) (q := q) (t := t) (A := A) (B := fun _ => True) (fun _ _ _ _ => trivial)
      ⟨m, hm, ⟨root, trivial⟩, reads⟩ hr hp hc
    exact ⟨m', hm', root', reads'⟩
  header g _ h := by
    obtain ⟨m, hm, root, reads⟩ := h
    obtain ⟨m', hm', _, eq, reads'⟩ := handle_header (k := k) (g := g) hm reads
    exact ⟨m', hm', eq ▸ root, reads'⟩
  congr hv h := by
    obtain ⟨m, hm, root, reads⟩ := h
    exact ⟨m, hm, root, reads_congr (fun i hi => hv i (handle_syms hm i hi)) (fun _ _ _ _ _ => rfl) reads⟩
  moved hk h := by
    obtain ⟨m, hm, root, reads⟩ := h
    exact ⟨m, hm, root, reads_congr (fun _ _ => rfl) (renewed_handle hk hm) reads⟩

/-- The key set and the handle it is read through keep one substitution
[REF-1]. -/
theorem carried_frozen (b : Body Ty) (held : Held) :
    Carried (Ty := Ty) k s act fun v G l => l.stateIn b ∧ Crosses tc s rt b act held v G l where
  stable _ := fun hl hr hp hc => ⟨fun n e => hl.1 n (hr.symm.trans e), stable_crosses hl.2 hr hp hc⟩
  header {v G l} g _ h := by
    refine ⟨fun n e => h.1 n ?_, header_crosses h.2⟩
    rw [known_atHeader] at e
    exact e
  congr hv h := ⟨h.1, crosses_congr hv (fun _ _ _ _ _ _ _ _ => rfl) h.2⟩
  moved hk h := ⟨h.1, crosses_congr (fun _ _ => rfl) (fun _ hm _ => renewed_handle hk hm) h.2⟩

/-- The holder an edge delivers a valid one of. -/
theorem edge_from {rb : List String} {o a : AState Ty} (tr : Transfer k (o.atHeader k rb) a) {x : Holder Ty}
    (hx : x ∈ a.holders) (hv : x.invalid = none) :
    ∃ y ∈ o.holders, y.name = x.name ∧ y.invalid = none ∧ Retains k (y.atHeader k rb) x := by
  obtain ⟨y', hy', hn, hvy, kept⟩ := tr.refs x hx hv
  have mem : y' ∈ o.holders.map (Holder.atHeader k rb) := hy'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
  rw [Holder.atHeader_name] at hn
  rw [Holder.atHeader_invalid] at hvy
  exact ⟨y, hy, hn, hvy, kept⟩

/-- A dependency before an edge has one after it that keeps the statement. -/
theorem dependency_kept {T : Valuation → TargetMap → Loc Ty → Prop} (carried : Carried k s act T)
    {rb : List String} {x y : Holder Ty} (hn : y.name = x.name) (kept : Retains k (y.atHeader k rb) x)
    (sep : ∀ d ∈ x.dependencies, KeyLoc k d.selector)
    (hc : x.name ∉ rb → ∀ d ∈ x.dependencies, ∀ i ∈ d.selector.syms, i.keyed = false → val' i = val i)
    (old : ∃ d ∈ y.dependencies, ∃ v, KeyVals val v ∧ T v G d.selector) :
    ∃ d ∈ x.dependencies, ∃ v, KeyVals val' v ∧ T v (renew k s act G) d.selector := by
  obtain ⟨d, hd, v, vals, reads⟩ := old
  have own := keys_machine x.name
  by_cases hm : x.name ∈ rb
  · have hmy : rb.contains y.name = true := by rw [hn]; exact List.contains_iff_mem.mpr hm
    let h := headerVal k ("$keys" ++ y.name) d.selector.known v
    have moved : T (rekey val' h) G (d.selector.atHeader k ("$keys" ++ y.name)) :=
      carried.congr (fun i hi => rekey_keyed ((header_loc_syms d.selector i hi).trans (keys_machine _)))
        (carried.header _ (keys_machine _) reads)
    obtain ⟨u, hu, at'⟩ := kept.2 (carried.stable (v := rekey val' h) (G := G) own)
      ((hasSet_atHeader hmy).mpr ⟨d, hd, moved⟩)
    exact ⟨u, hu, _, rekey_vals _ _, carried.moved (sep u hu) at'⟩
  · have hmy : ¬ rb.contains y.name = true := fun e => hm (hn ▸ List.contains_iff_mem.mp e)
    have same : y.atHeader k rb = y := by
      unfold Holder.atHeader
      rw [ite_eq_right hmy]
    rw [same] at kept
    obtain ⟨u, hu, at'⟩ := kept.2 (carried.stable (v := v) (G := G) own) ⟨d, hd, reads⟩
    refine ⟨u, hu, rekey val' v, rekey_vals _ _, carried.moved (sep u hu) (carried.congr ?_ at')⟩
    intro i hi
    cases hk : i.keyed with
    | true => exact rekey_keyed hk
    | false =>
      rw [rekey_vals val' v i hk, hc hm u hu i hi hk]
      exact (vals i hk).symm

/-- The joint selection at a rebound target (`holderWithHandle`) is what
`FrozenAt` asks of one of its locations. -/
theorem frozen_of_handle {b : Body Ty} {x : Holder Ty} {held : Held} (root : s.root? (.binding act x.name) = some held)
    (h : holderWithHandle tc b v s rt act x = true) : FrozenAt tc v s rt b act G x held := by
  unfold holderWithHandle at h
  rw [root] at h
  obtain ⟨_, hit⟩ := Bool.and_eq_true_iff.mp (show (held.intoFrozen && _) = true from h)
  obtain ⟨l, hl, sel⟩ := List.any_eq_true.mp hit
  obtain ⟨holds, through⟩ := Bool.and_eq_true_iff.mp sel
  refine ⟨l, hl, holds, ?_⟩
  rcases Bool.or_eq_true_iff.mp through with inside | crossed
  · exact Or.inl ((Option.any_eq_true _ _).mp inside)
  · obtain ⟨m, hm, chosen⟩ := (Option.any_eq_true _ _).mp crossed
    obtain ⟨q, hq, found⟩ := List.any_eq_true.mp chosen
    obtain ⟨front, enters⟩ := Bool.and_eq_true_iff.mp found
    obtain ⟨stands, typed⟩ := Bool.and_eq_true_iff.mp front
    obtain ⟨t, ht, kinds⟩ := (Option.any_eq_true _ _).mp typed
    obtain ⟨selects, handle⟩ := Bool.and_eq_true_iff.mp kinds
    obtain ⟨places, base⟩ := Bool.and_eq_true_iff.mp enters
    obtain ⟨state, reads⟩ := reads_of_stands (G := G) stands ((Option.any_eq_true _ _).mpr ⟨t, ht, selects⟩)
    refine Or.inr ⟨m, q, hm, hq, state, reads_iff.mpr reads, (Option.any_eq_true _ _).mpr ⟨t, ht, handle⟩, ?_⟩
    rintro p (hp | hp)
    · exact List.all_eq_true.mp places p hp
    · rw [hp] at base
      exact base

theorem handle_of_frozen {b : Body Ty} {x : Holder Ty} {held : Held} {l : Loc Ty}
    (root : s.root? (.binding act x.name) = some held) (inside : held.intoFrozen = true) (hl : l ∈ x.targets)
    (own : ∀ m, l.handlePart = some m → Own m)
    (holds : locHolds tc v s act l (held.targets.getD []) held.base = true) (crosses : l.crossesTo tc v s rt b act G held) :
    holderWithHandle tc b v s rt act x = true := by
  unfold holderWithHandle
  rw [root]
  show (held.intoFrozen && _) = true
  refine Bool.and_eq_true_iff.mpr ⟨inside,
    List.any_eq_true.mpr ⟨l, hl, Bool.and_eq_true_iff.mpr ⟨holds, Bool.or_eq_true_iff.mpr ?_⟩⟩⟩
  rcases crosses with start | ⟨m, q, hm, hq, state, reads, handle, enters⟩
  · exact .inl ((Option.any_eq_true _ _).mpr start)
  · have reads := reads_iff.mp reads
    obtain ⟨t, ht, selects⟩ := (Option.any_eq_true _ _).mp reads.key
    refine .inr ((Option.any_eq_true _ _).mpr ⟨m, hm, List.any_eq_true.mpr ⟨q, hq, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨stands_of_reads reads (own m hm) state,
        (Option.any_eq_true _ _).mpr ⟨t, ht, Bool.and_eq_true_iff.mpr ⟨selects, ?_⟩⟩⟩,
      Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun p hp => enters p (.inl hp), ?_⟩⟩⟩⟩)
    · rw [ht] at handle
      exact handle
    · cases hb : held.basePlace with
      | none => rfl
      | some p => exact enters p (.inr hb)

omit [DecidableEq Ty] in
/-- The handle part of a location a head describes for a rebound variable is
one the head describes. -/
theorem own_handle {rb : List String} {name : String} (own : OwnAt k rb name l) (named : name ∈ rb) {m : Loc Ty}
    (hm : l.handlePart = some m) : Own m := by
  rintro p t suf crossed rfl
  cases l with
  | path u =>
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (show (beforeContent u.steps).map _ = _ from hm)
    cases e
  | cover a i ss c =>
    simp only [Loc.handlePart] at hm
    split at hm
    · cases hm
    · split at hm
      · cases hm
        exact ⟨handle_machine _, rfl⟩
      · obtain ⟨_, cut, _⟩ := Option.map_eq_some_iff.mp hm
        rw [(own.2.1 (own.2.2 named)).2] at cut
        cases cut

/-- What the invariant says of one holder's key sets and handles, across an
edge or at the node the frame stays at. `y` is the holder before and `x` the
one after, which keeps what `y`'s locations and dependencies say. At a rebound
variable the arrival supplies the values that select each recorded handle
(`HeaderLayouts`). -/
theorem holder_kept {rb : List String} {b : Body Ty} {x y : Holder Ty} (hn : y.name = x.name)
    (steady : x.name ∉ rb → ∀ {P : Loc Ty → Prop}, StableAt (k, x.name) P → Has P y.targets → Has P x.targets)
    (rebound : x.name ∈ rb → ∀ {P : Valuation → Loc Ty → Prop}, (∀ v, StableAt (k, x.name) (P v)) →
      (∀ v l, P v l → P (headerVal k y.name l.known v) (l.atHeader k y.name)) →
      ∀ v, Has (P v) y.targets → ∃ w, Has (P w) x.targets)
    (deps : ∀ {T : Valuation → TargetMap → Loc Ty → Prop}, Carried k s act T →
      (∃ d ∈ y.dependencies, ∃ v, KeyVals val v ∧ T v G d.selector) →
      ∃ d ∈ x.dependencies, ∃ v, KeyVals val' v ∧ T v (renew k s act G) d.selector)
    (own : ∀ l ∈ x.targets, OwnAt k rb x.name l) (resolved : ∀ l ∈ y.targets, Joins.Resolved l)
    (hc : x.name ∉ rb → ∀ l ∈ x.targets, ∀ i ∈ l.syms, val' i = val i)
    (layouts : x.name ∈ rb → (b.isRef x.name = true → (∃ w, holderWithHandle tc b w s rt act x = true) →
      holderWithHandle tc b val' s rt act x = true) ∧ recordedCarried tc b val' s rt act x)
    (keys : HolderKeys tc val s rt b act G y) : HolderKeys tc val' s rt b act (renew k s act G) x := by
  intro held root
  obtain ⟨sets, frozen⟩ := keys held (by rw [hn]; exact root)
  let A : SRoot → Prop := fun r => ∀ n, r = .state n → n ∈ b.atomicBinders
  constructor
  · intro q hq
    rcases sets q hq with entry | selected
    · exact .inl entry
    by_cases nf : q.root.isFrozen = true
    · rw [ite_eq_left nf] at selected ⊢
      obtain ⟨d, hd, rooted, v, vals, reads⟩ := selected
      obtain ⟨d', hd', v', vals', rooted', reads'⟩ := deps
        (carried_frozen (tc := tc) (rt := rt) b (.ref q held.selectors))
        ⟨d, hd, v, vals, rooted, (crosses_iff rooted).mp reads⟩
      exact .inr ⟨d', hd', rooted', v', vals', (crosses_iff rooted').mpr reads'⟩
    · rw [ite_eq_right nf] at selected ⊢
      obtain ⟨l, hl, rooted, v, vals, reads⟩ := selected
      have reads := reads_iff.mp reads
      rcases List.mem_append.mp hl with set | part
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp set
        obtain ⟨d', hd', v', vals', rooted', reads'⟩ := deps (carried_reads (tc := tc) (rt := rt) (q := q) A)
          ⟨d, hd, v, vals, rooted, reads⟩
        exact .inr ⟨d'.selector, Holder.selector_supports hd', rooted', v', vals', reads_iff.mpr reads'⟩
      · obtain ⟨u, hu, hm⟩ := List.mem_filterMap.mp part
        rcases List.mem_append.mp hu with target | set
        · let P : Valuation → Loc Ty → Prop := fun v u => ∃ m, u.handlePart = some m ∧
            (A m.known.root ∧ True) ∧ Reads tc v s rt act G q m
          have stable (v : Valuation) : StableAt (k, x.name) (P v) :=
            stable_through (A := A) (B := fun _ => True) (fun _ _ _ _ => trivial)
          by_cases named : x.name ∈ rb
          · obtain ⟨w, z, hz, m', eq', ⟨root', _⟩, reads'⟩ := rebound named (P := P) stable
              (fun v l ⟨m, eq, ⟨start, _⟩, reads⟩ => by
                obtain ⟨m', eq', _, rootM, moved⟩ := handle_header (k := k) (g := y.name) eq reads
                exact ⟨m', eq', ⟨fun n e => start n (rootM.symm.trans e), trivial⟩, moved⟩)
              v ⟨u, target, l, hm, ⟨rooted, trivial⟩, reads⟩
            rcases (layouts named).2 held root q hq (by simpa using nf)
                ⟨w, z, hz, m', eq', stands_of_reads reads' (own_handle (own z hz) named eq') root'⟩ with
              entry | ⟨l', hl', w', valsW, stands⟩
            · exact .inl entry
            · obtain ⟨state, found⟩ := reads_of_stands (G := renew k s act G) stands reads.key
              exact .inr ⟨l', hl', state, w', valsW, reads_iff.mpr found⟩
          · obtain ⟨z, hz, m', eq', ⟨root', _⟩, reads'⟩ := steady named (stable v)
              ⟨u, target, l, hm, ⟨rooted, trivial⟩, reads⟩
            refine .inr ⟨m', List.mem_append_right _ (List.mem_filterMap.mpr
              ⟨z, List.mem_append_left _ hz, eq'⟩), root', rekey val' v, rekey_vals _ _, reads_iff.mpr
                (reads_congr (fun i hi => ?_) (renewed_target (own z hz) eq') reads')⟩
            cases hk : i.keyed with
            | true => exact rekey_keyed hk
            | false =>
              rw [rekey_vals val' v i hk, hc named z hz i (handle_syms eq' i hi)]
              exact (vals i hk).symm
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp set
          obtain ⟨d', hd', v', vals', m', eq', rooted', reads'⟩ := deps
            (carried_handle (tc := tc) (rt := rt) (q := q) A) ⟨d, hd, v, vals, l, hm, rooted, reads⟩
          exact .inr ⟨m', List.mem_append_right _ (List.mem_filterMap.mpr ⟨d'.selector,
            List.mem_append_right _ (List.mem_map.mpr ⟨d', hd', rfl⟩), eq'⟩), rooted', v', vals', reads_iff.mpr reads'⟩
  · intro inside ref
    obtain ⟨l, hl, holds, crosses⟩ := frozen inside (by rw [hn]; exact ref)
    let P : Valuation → Loc Ty → Prop := fun v l => Crosses tc s rt b act held v G l
    have before : Has (P val) y.targets := ⟨l, hl, ⟨resolved l hl, holds⟩, crosses⟩
    by_cases named : x.name ∈ rb
    · obtain ⟨w, z, hz, at'⟩ := rebound named (P := P) (fun _ => stable_crosses) (fun _ _ start => header_crosses start) val before
      exact frozen_of_handle root ((layouts named).1 ref
        ⟨w, handle_of_frozen root inside hz (fun _ hm => own_handle (own z hz) named hm) at'.1.2 at'.2⟩)
    · obtain ⟨z, hz, at'⟩ := steady named (P := P val) stable_crosses before
      have now := crosses_congr (G' := renew k s act G) (hc named z hz)
        (fun _ hm _ => renewed_target (own z hz) hm) at'
      exact ⟨z, hz, now.1.2, now.2⟩

/-- `keysShared` across an edge, for one holder. -/
theorem edge_keys {rb : List String} {o a : AState Ty} {b : Body Ty} (tr : Transfer k (o.atHeader k rb) a)
    (own : OnEntry k rb a.holders) (sep : AllSeparate (k + 1) k a.holders)
    (resolved : ∀ y ∈ o.holders, ∀ l ∈ y.targets, Joins.Resolved l) (hc : CapturesCarried tc rb a val val' s act)
    (layouts : HeaderLayouts tc b rb a val' s rt act) {x : Holder Ty} (hx : x ∈ a.holders) (hv : x.invalid = none) :
    ∃ y ∈ o.holders, y.name = x.name ∧ y.invalid = none ∧
      (HolderKeys tc val s rt b act G y → HolderKeys tc val' s rt b act (renew k s act G) x) := by
  obtain ⟨y, hy, hn, hvy, kept⟩ := edge_from tr hx hv
  refine ⟨y, hy, hn, hvy, holder_kept hn (fun hm => ?_) (fun hm => ?_)
    (fun carried => dependency_kept carried hn kept (sep x hx).selectors fun hm => ((hc x hx hv).2 hm).2)
    (own x hx) (resolved y hy) (fun hm => ((hc x hx hv).2 hm).1) (fun named => (layouts x hx hv named).2)⟩
  · have same : y.atHeader k rb = y := by
      unfold Holder.atHeader
      rw [ite_eq_right fun e => hm (hn ▸ List.contains_iff_mem.mp e)]
    intro P stable old
    refine kept.1 stable ?_
    rw [same]
    exact old
  · intro P stable header v ⟨l, hl, old⟩
    refine ⟨_, kept.1 (stable (headerVal k y.name l.known v)) ⟨l.atHeader k y.name, ?_, header v l old⟩⟩
    unfold Holder.atHeader
    rw [ite_eq_left (show rb.contains y.name = true by rw [hn]; exact List.contains_iff_mem.mpr hm)]
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)

end KeySets
end Kernel
