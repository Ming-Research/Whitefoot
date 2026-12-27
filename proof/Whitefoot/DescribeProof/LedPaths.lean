import Whitefoot.DescribeProof.LedCaptures
import Whitefoot.DescribeProof.LedRuns

/-!
# From walks of owned values to paths below parameters (part L8, #2191)

An ordinary reference starts a walk at its referent. A run starts it
at the captured element, after consuming one subscript. In either case
only the rest of the path is a walk of two typed owned values.
-/

namespace Kernel.LedAlike

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-- Where the two walks start, indexed by the steps already consumed,
the type and the two contents. -/
inductive WalkStart (st : State σ) (v : SValuation) (a : ArrivalAt σ) (d : FormalReads)
    (ty : σ.Ty) (V : Owned) : SPath → σ.Ty → Owned → Owned → Prop where
  | plain {p ks X} : d.mode = none → a.capture d = some (.ref p ks) → ownedAt a.store p = some X →
      WalkStart st v a d ty V [] ty V X
  | run {b es ks i z p el W X} : d.mode.isSome = true → a.capture d = some (.range b es ks) →
      contentIndex (evalAll σ v st) (st.canon i) = some z → 0 ≤ z → es[z.toNat]? = some p →
      σ.element ty = some el → V.at? [z.toNat] = some W → ownedAt a.store p = some X →
      WalkStart st v a d ty V [.index i] el W X

/-- A projected path that does not start by selecting an element fails on
both sides. No bound or presence of an element is needed. -/
theorem no_element {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {root ver : String} {p : Place} {ty : σ.Ty} {d : FormalReads} {b : RunBase} {es ks : List Place}
    {s : SStep} {rest : SPath} (other : ∀ i, s ≠ .index i)
    (placed : v.place root = some p) (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (formal : st.formal? root = some d) (projection : st.projectionOf root = some d.capture)
    (fixed : st.canon d.capture = d.capture)
    (saved : contentIn (evalAll σ v st) d.capture = some (.range b es ks))
    (actual : a.capture d = some (.range b es ks)) :
    placeUnder σ st v root (s :: rest) =
      (formalPlace σ st v a root (s :: rest)).filter a.store.placeExists := by
  unfold placeUnder placeAtPath formalPlace
  rw [placed, at_, formal]
  simp only [projection, State.rangeSource, rangeAddress, fixed, saved, actual, Option.bind_eq_bind,
    Option.bind_some, typed]
  cases s with
  | index i => exact absurd rfl (other i)
  | field _ | payload _ _ => rfl

/-- One nonempty prefix of a direct use, given the agreement of the two
walks from each possible start. The presence condition concerns this
prefix only when it goes past a captured slot. -/
theorem path_of_walks (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {v : SValuation} {a : ArrivalAt σ} {root ver : String} {d : FormalReads}
    {ty : σ.Ty} {V : Owned} {path tail : SPath} {later : List (Act σ)} {act : Act σ}
    (covers : CoversUnder σ st a v) (projected : ProjectedElementsHeld σ st v a later)
    (live : ∀ r, (a.store.root? r).isSome = true → a.store.rootExists r = true)
    (mem : act ∈ later) (place : act.place? = some ⟨.root root, path ++ tail⟩) (steps : path ≠ [])
    (formal : st.formal? root = some d) (valid : formalValid st a root = true)
    (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (value : contentValue (evalAll σ v st) ver = some V)
    (based : ReadBase σ ty (some V) (st.projectionOf root).isSome)
    (capture : a.capture d = contentIn (evalAll σ v st) d.capture)
    (there : ∀ h, a.capture d = some h → ReferentThere σ a.store ty h)
    (walks : ∀ first rest el W X, path = first ++ rest → rest ≠ [] →
      WalkStart st v a d ty V first el W X → σ.typed W el = true → σ.typed X el = true →
      walkPath σ (contentIndex (evalAll σ v st)) W el (rest.canonical st.canon) =
        walkPath σ (contentIndex (evalAll σ v st)) X el (rest.canonical st.canon)) :
    placeUnder σ st v root path = (formalPlace σ st v a root path).filter a.store.placeExists := by
  obtain ⟨p, located, agrees⟩ := covers.2.2.2.1 (root, ver) (mem_of_lookup _ at_)
  dsimp only at located agrees
  have placed : v.place root = some p := by rw [covers.2.1, located]
  have holds := versionOf_of_agreement laws agrees
  cases mode : d.mode with
  | none =>
    have plain : st.projectionOf root = none := by rw [projection_of_formal formal, mode]; rfl
    rw [plain] at based
    have fitsV : σ.typed V ty = true := based V rfl
    unfold VersionOf at holds
    rw [formal] at holds
    obtain ⟨h, _, saved, _, held, _⟩ := holds
    have ref : ∃ ks, h = .ref p ks := by
      unfold captureTyped at held
      rw [mode] at held
      cases h with
      | owned _ => cases held
      | range _ _ _ => simp at held
      | ref q ks =>
        simp only [Bool.and_eq_true, beq_iff_eq] at held
        exact ⟨ks, by rw [held.1.2]⟩
    obtain ⟨ks, rfl⟩ := ref
    have cap := capture.trans saved
    obtain ⟨X, actual, typedX⟩ := there _ cap
    have fitsX := typed_of_typedHeld typedX
    exact plain_path laws steps formal plain at_ typed placed cap (root_of_owned live actual) value actual
      fitsV fitsX (walks [] path ty V X rfl steps (.plain mode cap actual) fitsV fitsX)
  | some m =>
    have run : d.mode.isSome = true := by rw [mode]; rfl
    have projection : st.projectionOf root = some d.capture := by
      rw [projection_of_formal formal, ite_eq_left run]
    rw [projection] at based
    cases path with
    | nil => exact absurd rfl steps
    | cons s rest =>
      by_cases index : ∃ i, s = .index i
      · obtain ⟨i, rfl⟩ := index
        apply projected_path laws well agrees formal run placed at_ typed value based capture there live
          (projected_prefix projected mem place formal run valid at_ value)
        intro b es ks cap z q offset low picked more el W X element first actual fitsW fitsX
        exact walks [.index i] rest el W X rfl more
          (.run run cap offset low picked element first actual) fitsW fitsX
      · obtain ⟨_, _, _, _, _, saved, _⟩ := versionOf_projected holds formal run typed
        have fixed := canon_of_has well (formal_base laws well agrees projection typed).1
        exact no_element (fun i eq => index ⟨i, eq⟩) placed at_ typed formal projection fixed saved (capture.trans saved)

/-- The converse to `ledAlike.place`, testing all and only the nonempty
prefixes. The split supplies the suffix for the check at each step. -/
theorem of_prefixes {st : State σ} {v : SValuation} {a : ArrivalAt σ} {later : List (Act σ)}
    (each : ∀ act ∈ later, ∀ root path tail, act.place? = some ⟨.root root, path ++ tail⟩ →
      path ≠ [] → ∀ d, st.formal? root = some d →
      placeUnder σ st v root path = (formalPlace σ st v a root path).filter a.store.placeExists) :
    ledAlike σ st v a later = true := by
  apply List.all_eq_true.2
  intro act mem
  cases place : act.place? with
  | none => rfl
  | some loc =>
    obtain ⟨base, path⟩ := loc
    cases base with
    | through _ => rfl
    | root r =>
      dsimp only
      cases formal : st.formal? r with
      | none => rfl
      | some d =>
        rw [Bool.or_eq_true]
        right
        apply List.all_eq_true.2
        intro n inside
        have lt := List.mem_range.1 inside
        have steps : path.take (n + 1) ≠ [] := by
          apply List.length_pos_iff.1
          rw [List.length_take]
          omega
        exact beq_iff_eq.2 (each act mem r (path.take (n + 1)) (path.drop (n + 1))
          (by rw [List.take_append_drop, place]) steps d formal)

end Kernel.LedAlike
