import Whitefoot.DescribeProof.Expressions.PartReads
import Whitefoot.DescribeProof.Expressions.LaterUses

/-!
# Where a parameter's referent is led to, and what its versions hold (part L8, #2181)

The lemmas at a found place ask, below a parameter's referent, that the version's path and the
capture's lead to one place (`leadsAlike`, `formalPlace`), and, for a measure, that each
version read has a content of its type (`VersionsTyped`). `led_forms` gives the first from
what the acts to come say of their paths (`ledAlike`), and `versions_typed` the second for
every root that is no parameter's referent.
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting}

/-- The place a parameter's referent has is the one its capture is of. -/
theorem referent_led (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {root : String} {d : FormalReads}
    (formal : st.formal? root = some d) (captured : a.capture d = contentIn (evalAll σ v st) d.capture) {p : Place}
    (is_ : placeUnder σ st v root [] = some p) : formalPlace σ st v a root [] = some p := by
  have is_ : placeAtPath σ st v root [] = some p := is_
  have whole := is_
  unfold placeAtPath at is_
  cases here : v.place root with
  | none =>
    rw [here] at is_
    cases is_
  | some p0 =>
    cases at_ : st.rootVer root with
    | none =>
      rw [here, at_] at is_
      cases is_
    | some ver =>
      rw [here, at_] at is_
      have plain := Writes.placeAtPath_nil laws well covers at_ whole
      dsimp only at is_
      rw [plain] at is_
      have is_ : some p0 = some p := is_
      cases is_
      obtain ⟨p', there, agrees⟩ := covers.2.2.2.1 (root, ver) (StateProof.mem_of_lookup _ at_)
      dsimp only at there agrees
      rw [covers.2.1, there] at here
      cases here
      have holds := versionOf_of_agreement laws agrees
      obtain ⟨h, content, selects⟩ := capture_selects holds formal (parent := .ref p) (by rw [plain]; rfl)
      unfold VersionOf at holds
      rw [formal] at holds
      obtain ⟨_, ty, _, typed, _⟩ := holds
      unfold formalPlace
      refine Option.bind_eq_some_iff.2 ⟨d, formal, Option.bind_eq_some_iff.2 ⟨ty, by
        rw [at_, Option.bind_some]
        exact typed, Option.bind_eq_some_iff.2 ⟨h, captured.trans content, ?_⟩⟩⟩
      rw [selects]
      rfl

/-- The place found below a parameter's referent is the one its capture leads to, where the acts
to come go there or below. -/
theorem led_forms (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    (covers : CoversUnder σ st a v) {later : List (Act σ)} (led : ledAlike σ st v a later = true) {act : Act σ}
    (mem : act ∈ later) {root : String} {path more : SPath} (goes : act.place? = some ⟨.root root, path ++ more⟩)
    {p : Place} (is_ : placeUnder σ st v root path = some p)
    (captured : ∀ d, st.formal? root = some d → a.capture d = contentIn (evalAll σ v st) d.capture) :
    leadsAlike σ st v a root path = true ∧
      ∀ d, st.formal? root = some d → formalPlace σ st v a root path = some p := by
  cases formal : st.formal? root with
  | none =>
    refine ⟨?_, fun d some_ => by cases some_⟩
    unfold leadsAlike
    rw [formal]
    rfl
  | some d =>
    have leads : formalPlace σ st v a root path = some p := by
      by_cases steps : path = []
      · subst steps
        exact referent_led laws well covers formal (captured d formal) is_
      · have both := ledAlike.place led mem goes (by rw [formal]; rfl) steps
        rw [is_] at both
        cases to_ : formalPlace σ st v a root path with
        | none =>
          rw [to_] at both
          cases both
        | some q =>
          rw [to_] at both
          simp only [Option.filter] at both
          split at both
          · exact both.symm
          · cases both
    refine ⟨?_, fun _ _ => leads⟩
    unfold leadsAlike
    rw [is_, leads, formal]
    simp

/-- A longer path below a parameter's referent leads to one place in the version and in the
store, where an act to come goes there and the store has a place where the capture leads. -/
theorem led_part {st : State σ} {a : ArrivalAt σ} {v : SValuation} {later : List (Act σ)}
    (led : ledAlike σ st v a later = true) {act : Act σ} (mem : act ∈ later) {root : String} {path more : SPath}
    (goes : act.place? = some ⟨.root root, path ++ more⟩) (steps : path ≠ []) {q : Place}
    (leads : formalPlace σ st v a root path = some q) (there : a.store.placeExists q = true) :
    leadsAlike σ st v a root path = true := by
  unfold leadsAlike
  cases formal : st.formal? root with
  | none => rfl
  | some d =>
    have both := ledAlike.place led mem goes (by rw [formal]; rfl) steps
    rw [leads] at both
    simp only [Option.filter, there, ↓reduceIte] at both
    rw [both, leads]
    simp

/-- Each version of a root that is no parameter's referent has a content of its type, so what a
measure takes of the versions is asked of the parameters' referents alone. -/
theorem versions_typed {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (referents : ∀ root d ver ty, st.formal? root = some d → st.rootVer root = some ver → st.tyOf ver = some ty →
      ReadBase σ ty (contentValue (evalAll σ v st) ver) (st.projectionOf root).isSome) :
    VersionsTyped st v := by
  intro root ver ty at_ typed
  cases own : st.formal? root with
  | some d => exact referents root d ver ty own at_ typed
  | none =>
    rw [unprojected own]
    show ReadBase σ ty _ false
    unfold ReadBase
    rw [ite_eq_right Bool.false_ne_true]
    intro w value
    obtain ⟨p, _, agrees⟩ := covers.2.2.2.1 (root, ver) (StateProof.mem_of_lookup _ at_)
    dsimp only at agrees
    unfold RootAgreement at agrees
    rw [own] at agrees
    have content : contentIn (evalAll σ v st) ver = some (.owned w) := by
      unfold contentValue at value
      split at value
      · next content =>
        cases value
        exact content
      · cases value
    exact typed_of_typedHeld (agrees.2.1 _ ty (agrees.1.trans content) typed)

end FormsProof

end Kernel
