import Whitefoot.RowActsStatements.Evaluation
import Whitefoot.StateProof.Writes.Contents

/-!
# The captured reference at a cut of the acts (part L8, #2191)

The source fixes the parameter's binding, so the store typing at the
cut applies to its entry reference. The two starts supply that typing
at different arrivals. The comparison with the entry snapshot uses
only the current state's agreement.
-/

namespace Kernel.LedAlike

open StateProof

variable {σ : StateSetting}

/-- The conclusion of #2161 at the current cut, after applying
`TypesReferents` at a standing point or `TypesReferentsOnEdge` at
the actual prefix of the continuation. -/
def TypesAt (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  ∀ root ver p h t ty, (root, ver) ∈ st.roots → a.place root = some p →
    σ.refValid a.history p.root = true → contentIn (evalAll σ v st) ver = some h →
    st.tyOf ver = some t → σ.referent t = some ty → st.placesKnown ver = true →
    ReferentThere σ a.store ty h

/-- The parameter's root still has its entry version. Use the source name
of the parameter even if the act came from a copy. -/
theorem parameter_kept {st : State σ} {f : SourceFn} {pos : SPos} {root ver : String} {d : FormalReads}
    (rooted : st.formalsRooted = true) (known : KnownThere f pos st)
    (at_ : st.rootVer root = some ver) (formal : st.formal? root = some d)
    (fixed : referentAt f pos d.parameter = some root) :
    st.rootVer d.parameter = some (entryVerName d.parameter) := by
  have mem : (root, ver) ∈ st.roots := mem_of_lookup _ at_
  have roots := List.all_eq_true.1 (show st.roots.all _ = true from rooted) (root, ver) mem
  dsimp only at roots
  rw [formal] at roots
  have param := List.all_eq_true.1 (show (d.parameter :: d.params).all _ = true from roots)
    d.parameter List.mem_cons_self
  simp only [Bool.and_eq_true] at param
  obtain ⟨u, binding⟩ := Option.isSome_iff_exists.1 param.1.1
  have kept := (known d.parameter root u fixed binding).2
  simpa only [State.passedKept, formal, Option.all_some, beq_iff_eq] using kept

/-- Coverage identifies the entry reference with the capture, and the
unchanged binding lets the current store typing apply to that capture. -/
theorem capture_at (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {rootTy : String → Option σ.Ty} {pos : SPos} {phase : Nat}
    {root ver : String} {d : FormalReads} {ty : σ.Ty}
    (covers : CoversUnder σ st a v) (rooted : st.formalsRooted = true)
    (roots : RootsTyped prm sp src f rootTy pos phase st) (types : TypesAt st v a)
    (formal : st.formal? root = some d) (at_ : st.rootVer root = some ver)
    (typed : st.tyOf ver = some ty) (valid : formalValid st a root = true)
    (binding : d.parameter ∈ bindingRoots f)
    (name : root = referentName d.parameter ∨ referentAt f pos d.parameter = some root)
    (kept : st.rootVer d.parameter = some (entryVerName d.parameter))
    (places : st.placesKnown (entryVerName d.parameter) = true) :
    a.capture d = contentIn (evalAll σ v st) d.capture ∧
      ∀ h, a.capture d = some h → ReferentThere σ a.store ty h := by
  have mem : (root, ver) ∈ st.roots := mem_of_lookup _ at_
  obtain ⟨p, _, agrees⟩ := covers.2.2.2.1 (root, ver) mem
  dsimp only at agrees
  unfold RootAgreement at agrees
  rw [formal] at agrees
  obtain ⟨c, _, parts⟩ := Iterations.formalParts_of laws agrees
  have held : a.capture d = some c :=
    (Writes.parameters_held covers rooted mem formal d.parameter List.mem_cons_self).2.trans parts.parameter
  refine ⟨held.trans parts.capture.symm, ?_⟩
  intro h cap
  cases held.symm.trans cap
  simp only [formalValid, formal, Option.all_some, Option.any_eq_true] at valid
  obtain ⟨q, located, live⟩ := valid
  have refers := (roots.referents _ binding root name ver at_).symm.trans typed
  obtain ⟨t, declared, referent⟩ := Option.bind_eq_some_iff.1 refers
  exact types d.parameter (entryVerName d.parameter) q _ t ty (mem_of_lookup _ kept) located live parts.parameter
    ((roots.bindings _ binding _ kept).trans declared) referent places

end Kernel.LedAlike
