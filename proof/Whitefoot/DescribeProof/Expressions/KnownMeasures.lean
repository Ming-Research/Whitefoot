module

public import Whitefoot.DescribeProof.Expressions.FoundMeasures
public import Whitefoot.DescribeProof.Expressions.ObservedMeasures

/-!
# A measure below a parameter that a contract names (part L8, #2181)

`measure_held` gives what a measure's act takes of the version of a parameter's referent
where the state knows the measure of the place and not the place (`MeasureHeld`), and
`measure_at_taken` takes the act.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-! ## The version and the store -/

/-- What the version of a parameter's referent has at a place whose measure the state
knows: a value of the place's type with the measure of what the store has there. -/
theorem measure_held (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {root m : String} {path : SPath} {q : Place} {u : Owned}
    (subscripts : path.subscripts.all st.readsVal = true) (got : a.store.get? q = some (.owned u))
    (measured : ∀ ty, st.versionType root path = some ty → ∃ z, σ.measure ty m u = some z)
    (below : ∀ d, st.formal? root = some d → FormalReadAt σ st v a root path q u d)
    (based : st.formal? root ≠ none → VersionTyped st v root) : MeasureHeld st v root path m u := by
  intro unread known ver ty at_ type
  cases formal : st.formal? root with
  | none =>
    rw [versionRead_none path formal] at unread
    cases unread
  | some d =>
    obtain ⟨_, _, _, captured, place⟩ := below d formal
    obtain ⟨z, value⟩ := measured ty type
    obtain ⟨ver', base, at', typed, pathType⟩ := versionType_spec type
    rw [at_] at at'
    cases at'
    have pathType := (pathTy_canonical st.canon path base).trans pathType
    have based := based (by rw [formal]; exact Option.some_ne_none d) ver base at_ typed
    obtain ⟨_, _, _, roots, _⟩ := covers
    obtain ⟨p, _, agrees⟩ := roots (root, ver) (StateProof.mem_of_lookup _ at_)
    dsimp only at agrees
    have holds := versionOf_of_agreement laws agrees
    have owned : ownedAt a.store q = some u := by
      unfold ownedAt
      rw [got]
    have has_ := subscripts_has subscripts
    have fixed : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.canon y = y :=
      fun y inside => canon_of_has well (has_ y inside)
    have known' : st.measureKnown root (path.canonical st.canon) m = true := by
      rw [← known]
      exact measureKnown_canonical fun y inside => canon_of_has well (has_ (st.canon y) (by
        rw [subscripts_canonical]
        exact List.mem_map_of_mem inside))
    obtain ⟨h, content, selected⟩ : ∃ h, contentIn (evalAll σ v st) d.capture = some h ∧
        selectedPlace σ a.store (contentIndex (evalAll σ v st)) base h (path.canonical st.canon) = some q := by
      unfold formalPlace at place
      obtain ⟨d', same, place⟩ := Option.bind_eq_some_iff.1 place
      cases formal.symm.trans same
      obtain ⟨ty', type', place⟩ := Option.bind_eq_some_iff.1 place
      rw [at_, Option.bind_some, typed] at type'
      cases type'
      obtain ⟨h, content, place⟩ := Option.bind_eq_some_iff.1 place
      exact ⟨h, captured.symm.trans content, place⟩
    have projection := projection_of_formal formal
    unfold rootPart
    cases mode : d.mode with
    | none =>
      rw [mode] at projection
      have none_ : st.projectionOf root = none := projection
      rw [none_] at based ⊢
      obtain ⟨ks, rfl⟩ : ∃ ks, h = .ref p ks := by
        have parts := holds
        unfold VersionOf at parts
        rw [formal] at parts
        obtain ⟨h', ty', content', _, captureOf, _⟩ := parts
        rw [content] at content'
        cases content'
        unfold captureTyped at captureOf
        rw [mode] at captureOf
        cases h with
        | ref q' sel =>
          simp only [Bool.and_eq_true, beq_iff_eq] at captureOf
          exact ⟨sel, by rw [captureOf.1.2]⟩
        | range _ _ => simp at captureOf
        | owned _ => cases captureOf
      obtain ⟨V, r, x, there, walk, part, fits, same⟩ := measure_version_at laws well holds typed based none_ known'
        fixed selected owned pathType value
      exact ⟨x, readContent_of there typed walk part, fits, same.trans value.symm⟩
    | some mode' =>
      rw [mode] at projection
      have some_ : st.projectionOf root = some d.capture := projection
      rw [some_] at based ⊢
      obtain ⟨hasCapture, refers⟩ := formal_base laws well agrees some_ typed
      have source : st.rangeSource root d.capture = ⟨root, d.capture, some d.capture, []⟩ := by
        unfold State.rangeSource
        rw [some_, canon_of_has well hasCapture]
      obtain ⟨V, r, x, there, address, part, fits, same⟩ := measure_version_slot (at0 := v.place root) laws well holds
        typed based formal (by rw [mode]; rfl) known' fixed content refers selected owned pathType value
      refine ⟨x, ?_, fits, same.trans value.symm⟩
      show (st.rangeSource root d.capture).read σ v (evalAll σ v st) st.tyOf ver (path.canonical st.canon) =
        some (.owned x)
      rw [source]
      unfold RangeSource.read
      simp only [Option.bind_eq_bind, Option.bind_some, there, content, address, part, Option.map_some]

/-- The inputs given to values the state does not have change nothing of what its
versions hold. -/
theorem _root_.Kernel.StateProof.VersionTyped.supply {st : State σ} {v : SValuation}
    {batch : List (String × Option Held)} {root : String}
    (based : VersionTyped st v root) (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) :
    VersionTyped st (v.supply batch) root := by
  unfold VersionTyped
  rw [evalAll_supply v st batch fresh]
  exact based

/-- A measure below a root is taken with some value for its private input, and with
whatever value it is taken, its name has the measure of what the store holds. -/
theorem measure_at_taken (laws : StateLaws σ)
    (counts : ∀ z : Int, inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true →
      σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} {name root m : String} {path : SPath}
    (formed : (Act.measureAt name root path m : Act σ).formedIn st = true) (covers : CoversUnder σ st a v) {q : Place}
    {u : Owned} {ty : σ.Ty} (place : placeUnder σ st v root path = some q) (got : a.store.get? q = some (.owned u))
    (type : st.versionType root path = some ty) (typed : σ.typed u ty = true) (measured : σ.hasMeasure ty m = true)
    (valid : formalValid st a root = true)
    (below : ∀ d, st.formal? root = some d → FormalReadAt σ st v a root path q u d)
    (based : st.formal? root ≠ none → VersionTyped st v root) :
    (∃ batch : List (String × Option Held), (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧
      ActTaken σ st (v.supply batch) a a (.measureAt name root path m)) ∧
    ∃ z, σ.measure ty m u = some z ∧
      ∀ batch : List (String × Option Held), (∀ n ∈ st.nodes, batch.lookup n.name = none) →
        ActTaken σ st (v.supply batch) a a (.measureAt name root path m) →
        contentIn (evalAll σ (v.supply batch) (st.perform (.measureAt name root path m)))
          ((st.perform (.measureAt name root path m)).canon name) = some (.owned (.int 64 false z)) ∧
        (st.perform (.measureAt name root path m)).isVal ((st.perform (.measureAt name root path m)).canon name) =
          true := by
  have capture : st.capturePath root path = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.2
  obtain ⟨z, value, _⟩ := laws.measure_present ty m u typed measured
  have given_ := fun (batch : List (String × Option Held)) (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) =>
    have covers := coversUnder_supply batch fresh covers
    have below : ∀ d, st.formal? root = some d → FormalReadAt σ st (v.supply batch) a root path q u d := fun d formal =>
      let ⟨fits, valid, holder, captured, leads⟩ := below d formal
      ⟨fits, valid, holder, by rw [evalAll_supply v st batch fresh]; exact captured,
        by rw [formalPlace_supply fresh]; exact leads⟩
    measure_at_given (v := v.supply batch) laws counts well formed covers (by rw [placeUnder_supply fresh]; exact place)
      got type typed measured valid below
      (measure_held laws well covers (capturePath_subscripts capture) got
        (fun ty' type' => by
          rw [type] at type'
          cases type'
          exact ⟨z, value⟩) below fun formal => (based formal).supply fresh)
  have new : st.has (st.measuredName name) = false := (fresh_parts (measured_fresh laws st name)).1
  constructor
  · have fresh : ∀ n ∈ st.nodes, ([(st.measuredName name, some (Held.owned u))] :
        List (String × Option Held)).lookup n.name = none := by
      intro n inside
      have other : (n.name == st.measuredName name) = false := by simpa using not_named new inside
      rw [List.lookup_cons, other]
      rfl
    exact ⟨_, fresh, (given_ _ fresh fun _ _ _ => by simp [SValuation.supply]).1⟩
  · refine ⟨z, value, fun batch fresh taken => ?_⟩
    obtain ⟨_, z', value', content, isVal⟩ := given_ batch fresh fun formal unread unknown => by
      obtain ⟨d, formal⟩ := Option.isSome_iff_exists.1 formal
      obtain ⟨_, _, _, known, _⟩ := taken
      rw [unread, unknown, Bool.or_self, Bool.false_or] at known
      unfold independentRead at known
      dsimp only at known
      rw [formalPlace_supply fresh, (below d formal).leads, Option.bind_some, got] at known
      simp only [Bool.and_eq_true, Option.any_eq_true] at known
      obtain ⟨_, _, _, _, same⟩ := known
      exact sameHeld_eq same
    rw [value] at value'
    cases value'
    exact ⟨content, isVal⟩

end FormsProof

end Kernel
