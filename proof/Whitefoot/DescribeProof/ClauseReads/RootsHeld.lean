module

public import Whitefoot.ClauseReadStatements
public import Whitefoot.CoverCheck
public import Whitefoot.DescribeProof.ClauseReads.RootsJudged
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.StateProof.Growing

/-!
# From a machine's bindings to an arrival's roots (part L8, #2028)

A way to a machine's arrival agrees at each of its arrivals with one moment of
the execution (`ValidIn`). So where the machine of that moment has what
chapter 7 says of a binding (`Stands`), the arrival has it of the binding's
root (`Shown`), and the root is live where a relation reads it
(`rootLive_of_shown`).

- `agreed` gives what the arrival's store holds at a root from the state that
  covers the arrival.
- `shown_of_stands` takes the machine's side to the arrival.
- `named_known` and `named_root` give what formation says of a name a relation
  reads: its root has a typed version, whose places are known where it is a
  reference.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.RootsLive

variable {σ : StateSetting}

/-! ## The roots of a state -/

/-- A root that a name stands for is no referent the state observes. -/
theorem formal_named {st : State σ} {y x : String} (named : st.names.lookup y = some x) : st.formal? x = none := by
  unfold State.formal?
  rw [ite_eq_left]
  rw [Bool.or_eq_true]
  exact .inr (List.any_eq_true.mpr ⟨(y, x), StateProof.mem_of_lookup _ named, by simp⟩)

/-- An ordinary root of a state that covers an arrival has a place, which holds
there what the root's version is. -/
theorem agreed {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {x ver : String}
    (root : st.rootVer x = some ver) (plain : st.formal? x = none) :
    ∃ p, a.place x = some p ∧ a.store.get? p = contentIn (evalAll σ v st) ver := by
  obtain ⟨p, place, agrees⟩ := covers.2.2.2.1 (x, ver) (StateProof.mem_of_lookup _ root)
  unfold RootAgreement at agrees
  simp only [plain] at agrees
  exact ⟨p, place, agrees.1⟩

/-- What formation says of a name a relation reads. -/
theorem named_known {st : State σ} {xs : List String} (known : st.namedPlacesKnown xs = true) {y x : String}
    (mem : y ∈ xs) (named : st.names.lookup y = some x) :
    ∃ ver ty, st.rootVer x = some ver ∧ st.tyOf ver = some ty ∧
      ((σ.referent ty).isSome = true → st.placesKnown ver = true) := by
  have one := List.all_eq_true.mp known y mem
  rw [named, Option.all_some] at one
  simp only [Option.any_eq_true] at one
  obtain ⟨ver, root, ty, typed, one⟩ := one
  refine ⟨ver, ty, root, typed, fun ref => ?_⟩
  rw [Bool.or_eq_true] at one
  refine one.resolve_left fun none_ => ?_
  rw [Option.isNone_iff_eq_none.mp none_] at ref
  cases ref

/-- A read of a clause begins at a name formation speaks of. -/
theorem read_named {s : Stated} {u : ReadUse} (mem : u ∈ s.readUses) (free : ∀ b ∈ u.scope, b.var ≠ u.root) :
    u.root ∈ s.readNames :=
  List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨mem, List.all_eq_true.mpr fun b hb => by simpa using free b hb⟩, rfl⟩

/-- The mode a body declares a root of a known type with. -/
theorem modeOf_root {st : State σ} {x ver : String} {ty : σ.Ty} (root : st.rootVer x = some ver)
    (typed : st.tyOf ver = some ty) : st.modeOf x = some (if (σ.referent ty).isSome then .ref else .own) := by
  unfold State.modeOf
  rw [root, Option.bind_some, typed, Option.map_some]

/-! ## An arrival's side -/

/-- What an arrival has of a binding a relation reads, `ref` saying whether it
is a reference: its place is the binding, which holds a value, or else a
reference its history counts as valid. -/
def Shown (a : ArrivalAt σ) (act : ActId) (x : String) (ref : Bool) : Prop :=
  a.place x = some (Place.binding act x) ∧ ∃ h, a.store.get? (Place.binding act x) = some h ∧ h.counted ∧
    ((ref = false ∧ ∃ w, h = .owned w) ∨ (ref = true ∧ σ.refValid a.history (.binding act x) = true))

variable {Ty : Type}

/-- An arrival that agrees with a moment (`ValidIn`) has of a root what the
moment's machine has of the binding. -/
theorem shown_of_stands {st : State σ} {a : ArrivalAt σ} {t : MomentView} {ends : List Root} {b : Body Ty}
    {act : ActId} {x ver : String} {m : BindMode}
    (stands : Stands t.store (t.trace.push ⟨[], .scopeEnd (endedIn st act ends), [], false⟩) b act x)
    (declared : (b.decl? x).map (·.2) = some m) (own : referentBinding x = none) (root : st.rootVer x = some ver)
    (plain : st.formal? x = none) (placed : Reader.bindingsPlaced st act a = true)
    (valid : Reader.validAt st act t.trace ends a = true) (held : Reader.holdsAt st t.store a = true)
    (counted : ∀ h, t.store.root? (.binding act x) = some h → h.counted) : Shown a act x (m == .ref) := by
  have mem := StateProof.mem_of_lookup _ root
  have place : a.place x = some (Place.binding act x) := by
    have one := List.all_eq_true.mp placed _ mem
    simpa [own] using one
  have keeps : ∀ h, t.store.root? (.binding act x) = some h → a.store.get? (Place.binding act x) = some h := by
    intro h there
    have one := List.all_eq_true.mp held _ mem
    dsimp only at one
    rw [plain, place] at one
    have got : t.store.get? (Place.binding act x) = some h := there
    simp only [Option.isSome_none, Bool.false_or, Option.all_some, got, Bool.and_eq_true] at one
    exact sameHeld_eq one.1
  refine ⟨place, ?_⟩
  rcases stands with ⟨is, w, there⟩ | ⟨is, h, ts, there, targets, still⟩
  · obtain ⟨ty, decl⟩ := RowEditEvents.isOwn_decl is
    rw [decl] at declared
    cases declared
    exact ⟨_, keeps _ there, counted _ there, .inl ⟨rfl, w, rfl⟩⟩
  · obtain ⟨ty, decl⟩ := RowOperands.isRef_decl is
    rw [decl] at declared
    cases declared
    refine ⟨_, keeps _ there, counted _ there, .inr ⟨rfl, ?_⟩⟩
    have one := List.all_eq_true.mp valid _ mem
    exact (beq_iff_eq.mp one).trans still

/-- A root an arrival shows is live where a relation reads it, through it only
where it is a reference. What a valid reference refers to is of its type. -/
theorem rootLive_of_shown {st : State σ} {a : ArrivalAt σ} {act : ActId} {x ver : String} {ty : σ.Ty}
    (root : st.rootVer x = some ver) (typed : st.tyOf ver = some ty)
    (shown : Shown a act x (σ.referent ty).isSome) {through : Bool}
    (is : through = true → (σ.referent ty).isSome = true)
    (there : through = true → ∀ h rty, σ.referent ty = some rty → a.store.get? (Place.binding act x) = some h →
      σ.refValid a.history (.binding act x) = true → ReferentThere σ a.store rty h) : RootLive σ st a x through := by
  obtain ⟨place, h, here, counted, kind⟩ := shown
  refine ⟨_, h, place, here, fun ver' ty' root' typed' none_ => ?_, fun yes => ?_⟩
  · cases root.symm.trans root'
    cases typed.symm.trans typed'
    rcases kind with ⟨_, owned⟩ | ⟨ref, _⟩
    · exact owned
    · rw [none_] at ref
      cases ref
  · obtain ⟨rty, ref⟩ := Option.isSome_iff_exists.mp (is yes)
    rcases kind with ⟨own, _⟩ | ⟨_, valid⟩
    · rw [ref] at own
      cases own
    · exact ⟨valid, counted, ver, ty, rty, root, typed, ref, there yes h rty ref here valid⟩

end DescribeProof.RootsLive
end Kernel
