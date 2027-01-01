module

public import Whitefoot.DescribeProof.HeldReferences.Typed
public import Whitefoot.DescribeProof.EntryArguments

/-!
# The contents of a run just captured

The valuation supplies the run at formation. Each target the new node
can select reads that same run, whose elements the act has checked.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ} {made : List String}

theorem typed_run (laws : StateLaws σ) (wf : S.WellFormed = true) {act : Act σ}
    (formed : act.formedIn S = true) (quiet : act.quiet = true) {tr : Tracking σ} (lasts : LastsWith tr S v a made)
    (was : TypedWith S v a made) (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    {name : String} (makes : act.makesReference? = some name) {ts : List RefTarget} {t ty : σ.Ty}
    (node : (S.perform act).node? name = some ⟨name, .val (.ref ts), t⟩)
    (runs : ∀ tg ∈ ts, tg.capture.isRun = true) {g : Held}
    (own : v.own name = some g) (refers : σ.referent t = some ty) (there : ReferentThere σ a.store ty g) :
    TypedWith (S.perform act) w b (madeNext S made act) := by
  refine typed_quiet laws wf formed quiet lasts was taken output ?_
  intro x hx
  have eq := Option.some.inj (hx.symm.trans makes)
  subst x
  have well := (perform_quiet laws (wellFormed_iff.1 wf) act formed quiet).2.wellFormed
  have mem := (node?_mem node).1
  rw [canon_of_has well (has_of_mem mem)]
  intro h t' ty' content typed ref _
  obtain rfl := Option.some.inj ((tyOf_of_mem (wf_parts well).1 mem).symm.trans typed)
  obtain rfl := Option.some.inj (refers.symm.trans ref)
  have isVal : (S.perform act).isVal name = true := isVal_iff.2 ⟨_, _, node, rfl⟩
  have value := val_content well mem rfl ((output.2 name isVal).trans content)
  unfold nodeContent at value
  dsimp only at value
  split at value
  · next tg found =>
    rw [given_run (runs tg (List.mem_of_find?_eq_some found)) own value]
    exact there
  · cases value

theorem typed_slice (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name len ref lo hi : String} {mode : RangeMode} {t : σ.Ty} {e : Term}
    (formed : (Act.slice name len ref mode lo hi t e : Act σ).formedIn S = true)
    {tr : Tracking σ} (lasts : LastsWith tr S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.slice name len ref mode lo hi t e))
    (output : ActOutput S (.slice name len ref mode lo hi t e) v w) :
    TypedWith (S.perform (.slice name len ref mode lo hi t e)) w b
      (madeNext S made (.slice name len ref mode lo hi t e)) := by
  have ok := formed
  simp only [Act.formedIn, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
  have node : (S.perform (.slice name len ref mode lo hi t e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length ref).filterMap (S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi)))), t⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  have sliced := taken.2.2.1
  unfold sliceAt at sliced
  dsimp only at sliced
  split at sliced
  · next target b0 es ks refers _ =>
    simp only [Bool.and_eq_true] at sliced
    refine typed_run laws wf formed rfl lasts was taken output rfl node ?_ (sameHeld_eq sliced.1.2)
      refers (EntryArguments.there_of_captured sliced.1.1.2)
    intro tg mem
    obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 mem
    unfold State.sliceTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    rfl
  · cases sliced

theorem typed_formRange (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name len root : String} {path : SPath} {t : σ.Ty} {sel : Capture} {e : Term}
    (formed : (Act.formRange name len root path t sel e : Act σ).formedIn S = true)
    {tr : Tracking σ} (lasts : LastsWith tr S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.formRange name len root path t sel e))
    (output : ActOutput S (.formRange name len root path t sel e) v w) :
    TypedWith (S.perform (.formRange name len root path t sel e)) w b
      (madeNext S made (.formRange name len root path t sel e)) := by
  have ok := formed
  simp only [Act.formedIn, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _, selOk⟩ := ok
  obtain ⟨_, ver, _, _, _, _, _, _, hr, _, _, _, _, _, own, _, _, refers, _, captured⟩ :=
    rangeAt_parts taken.2.2.1
  have node : (S.perform (.formRange name len root path t sel e)).node? name = some ⟨name, .val (.ref
      [⟨[], root, ver, path.canonical S.canon, sel.canonical S.canon, S.projectionOf root, none, false, false, (S.formal? root).isNone⟩]), t⟩ := by
    show (S.formRange name len root path t sel (S.canonTerm e)).node? name = _
    unfold State.formRange
    rw [hr]
    exact RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  refine typed_run laws wf formed rfl lasts was taken output rfl node ?_ own refers
    (EntryArguments.there_of_captured captured)
  intro tg mem
  rw [List.mem_singleton.1 mem]
  cases sel <;> first | (cases selOk; done) | rfl

/-- All acts preserving the arrival, including the ones that introduce
a new reference name. -/
theorem typed_quiet_act (laws : StateLaws σ) (wf : S.WellFormed = true) (params : FormalTypes S)
    {act : Act σ} (formed : act.formedIn S = true) (coded : Coded S act) (quiet : act.quiet = true)
    (kept : ActKept S made act) (cover : CoversUnder σ S a v) (lasts : Lasts σ S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    (coverT : CoversUnder σ (S.perform act) b w) :
    TypedWith (S.perform act) w b (madeNext S made act) := by
  cases act with
  | read => exact typed_read laws wf formed cover lasts was taken output
  | form => exact typed_form laws wf params formed cover lasts was taken output coverT
  | refPart => exact typed_refPart laws wf formed coded kept cover lasts was taken output coverT
  | slice => exact typed_slice laws wf formed lasts was taken output
  | formRange => exact typed_formRange laws wf formed lasts was taken output
  | entries name len map set t e =>
    have ok := formed
    simp only [Act.formedIn, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
    obtain ⟨_, _, _, _, _, _, refers, _, _, _, _, _, captured, own, _⟩ := mapEntriesAt_parts taken.2.2
    have node : (S.perform (.entries name len map set t e)).node? name = some ⟨name, .val (.ref
        ((S.targetsOf S.nodes.length map).filterMap (S.entriesTarget (S.canon map) (S.canon set)))), t⟩ :=
      RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
    refine typed_run laws wf formed rfl lasts was taken output rfl node ?_ own refers
      (EntryArguments.there_of_captured captured)
    intro tg mem
    obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 mem
    unfold State.entriesTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    rfl
  | _ =>
    refine typed_quiet laws wf formed quiet lasts was taken output ?_
    intro _ eq
    cases eq

end Kernel.DescribeProof.HeldReferences
