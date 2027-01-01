module

public import Whitefoot.DescribeProof.Returns.BindingCuts
public import Whitefoot.DescribeProof.Returns.SavedSelection
public import Whitefoot.DescribeProof.Returns.WrittenBack

/-!
# A parameter's storage at a cut of the continuation

The roots that stand for referents are the caller's before the call, with the same
parameters observed (`referent_root_before`). So a place apart from what the other roots
read in the store the call left is apart from what they read at a cut of the
continuation that leaves the store alone (`reads_apart_at_cut`). The frozen offsets and
the captures are compared through the arguments' own valuation, which the continuation
carries (`OperandKept`), not through the result.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites RootsMade FormalsApart OwnWriteApart

section Roots

variable {σ : StateSetting}

private theorem referent_root_step (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) {act : Act σ}
    (formed : act.formedIn S = true) (shut : Opening.opening act = false) {r x : String}
    (ref : referentBinding r = some x) (has : HasRoot (S.perform act) r) :
    HasRoot S r ∧ (S.perform act).known.lookup r = S.known.lookup r := by
  by_cases keeps : keepsRoots act = true
  · have from_ := act_from laws wf formed keeps
    rcases from_.roots r has with old | own
    · exact ⟨old, by rw [from_.known]⟩
    · rw [own.1] at ref
      cases ref
  cases act with
  | declare y root v ver =>
    obtain ⟨_, _, _, hroots, _, _, hknown, _⟩ := declare_state formed
    have shut : (referentBinding root).isSome = false := shut
    have ne : r ≠ root := by
      intro eq
      rw [← eq, ref] at shut
      cases shut
    refine ⟨?_, by rw [hknown]⟩
    obtain ⟨u, mem⟩ := has
    rw [hroots] at mem
    rcases List.mem_cons.1 mem with eq | old
    · cases eq
      exact absurd rfl ne
    · exact ⟨u, (List.mem_filter.1 old).1⟩
  | atomic => cases shut
  | leave root =>
    obtain ⟨u, mem⟩ := has
    have mem : (r, u) ∈ S.roots.filter (·.1 != root) := mem
    have ne : r ≠ root := by simpa using (List.mem_filter.1 mem).2
    refine ⟨⟨u, (List.mem_filter.1 mem).1⟩, ?_⟩
    show (S.known.filter (·.1 != root)).lookup r = S.known.lookup r
    exact StateProof.lookup_filter_ne root r ne
  | _ => exact (keeps rfl).elim

/-- Acts that open no referent give a state no root of one that it did not have. -/
theorem referent_root_before (laws : StateLaws σ) {acts : List (Act σ)} {S : State σ} (wf : S.WellFormed = true)
    (formed : S.actsFormed acts = true) (shut : Opening.Closed acts) {r x : String}
    (ref : referentBinding r = some x) (has : HasRoot (S.applyAll acts) r) :
    HasRoot S r ∧ (S.applyAll acts).known.lookup r = S.known.lookup r := by
  induction acts generalizing S with
  | nil => exact ⟨has, rfl⟩
  | cons act acts ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨mid, later⟩ := ih (Identities.perform_ok laws wf formed.1).2 formed.2
      (fun a mem => shut a (List.mem_cons_of_mem _ mem)) has
    obtain ⟨old, one⟩ := referent_root_step laws wf formed.1 (shut act List.mem_cons_self) ref mid
    exact ⟨old, later.trans one⟩

end Roots

private theorem spared_part {p z : Place} {part : ObservedPart} (apart : PartApart p z part) : Spared p part z :=
  ⟨partApart_covers apart, partApart_overlaps apart⟩

variable {R : Reader} {src : SourceProgram} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
  {s : StrandId} {g : Frame SourcePt} {q : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
  {a1 a2 b : ArrivalAt (R.setting src)}

/-- The comparison after the call holds at a cut that leaves the store alone. The
written place is at the root of a referent's place. -/
theorem reads_apart_at_cut {w : Witness R} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause}
    {view : BodyView R.BodyTy} {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (reach : ParametersReach R w src made earlier s g body fn view n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src made earlier s g).entry g.readAct)
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (same : a1.sameBut a2) {held : Held} {first rest : List (Act (R.setting src))} (cut : after = first ++ rest)
    {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) first a2 b
      (FromCall (st.applyAll before) info a1 a2 held args) out)
    {u : SValuation} (hu : out u)
    (cov : CoversUnder (R.setting src) ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) b u)
    (rooted : ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first).formalsRooted = true)
    (store : b.store = a2.store) {root name : String} (ref : referentBinding root = some name)
    {base p : Place} (here : b.place root = some base) (under : p.root = base.root)
    (apart : ReadsApart (st.applyAll before) a2 root p) :
    PlaceApart ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) b root p := by
  obtain ⟨closed, formed⟩ := continuation_acts accepts reads at_
  rw [cut, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have shut : Opening.Closed first := fun act mem => closed act (by rw [cut]; exact List.mem_append_left _ mem)
  have places := closed_places taken shut (same.2.1.trans at_.place) ⟨u, hu, cov⟩
  have placed : RootsPlaced R src made earlier s g b := fun x => .inl (congrFun places x)
  have samePlace : b.place = a1.place := places.trans at_.place.symm
  have sameEntry : b.entry = a1.entry := (acts_keepConstants taken hu).2.1.trans same.1
  obtain ⟨called, transfer⟩ := CallWriteApart.call_formed accepts reads at_.into at_.state
  have wf0 := (RootTypes.applyAll_wf laws (Extend.wellFormed_iff.mp
    (Formed.accepted_wellFormed R src accepts reads laws _ _ at_.state))
    (transfers_formed R src accepts reads _ _ _ transfer)).wellFormed
  have rooted0 := CallWriteApart.formed_roots called
  have from_ := call_from laws wf0 called
  have wfC := (Extend.callContinuation_wf laws (Extend.wellFormed_iff.mp wf0) called).2.wellFormed
  have wf := FormsProof.acts_wellFormed laws wfC formed.1
  obtain ⟨v, hv, cov0, kept⟩ := continuation_operand accepts reads laws at_ cut taken hu
  have older : ∀ r x, referentBinding r = some x →
      HasRoot ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) r →
      HasRoot (st.applyAll before) r ∧
        ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first).formal? r =
          (st.applyAll before).formal? r := by
    intro r x ref has
    obtain ⟨mid, eq⟩ := referent_root_before laws wfC formed.1 shut ref has
    rw [Iterations.formal?_known wf, Iterations.formal?_known wf0, eq, from_.known]
    rcases from_.roots r mid with old | own
    · exact ⟨old, rfl⟩
    · rw [own.1] at ref
      cases ref
  refine List.all_eq_true.mpr fun ⟨r, ver⟩ mem => ?_
  show (r == root || match ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first).formal? r with
    | none => (b.place r).all fun q => !q.overlaps p
    | some d => protectedApart ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) b d ver p) = true
  by_cases eq : r = root
  · simp [eq]
  rw [beq_eq_false_iff_ne.mpr eq, Bool.false_or]
  have ne : root ≠ r := Ne.symm eq
  cases hd : ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first).formal? r with
  | none =>
    dsimp only
    cases hq : b.place r with
    | none => rfl
    | some z =>
      have off : p.overlaps z = false := by
        cases kind : referentBinding r with
        | none =>
          rw [overlaps_comm]
          refine apart_of_root ?_
          rw [under]
          exact value_state reach outside placed kind ref hq here
        | some x =>
          obtain ⟨⟨old, mem0⟩, alike⟩ := older r x kind ⟨ver, mem⟩
          exact apart.ordinary mem0 ne (alike.symm.trans hd) (by rw [same.2.1, ← samePlace]; exact hq)
      rw [Option.all_some, overlaps_comm, off]
      rfl
  | some d =>
    dsimp only
    cases kind : referentBinding r with
    | none =>
      rw [ordinary_at_cut accepts reads laws at_ kind formed.1] at hd
      cases hd
    | some x =>
    obtain ⟨⟨old, mem0⟩, alike⟩ := older r x kind ⟨ver, mem⟩
    have hd0 := alike.symm.trans hd
    obtain ⟨_, _, agree⟩ := cov.2.2.2.1 (r, ver) mem
    obtain ⟨_, _, agree0⟩ := cov0.2.2.2.1 (r, old) mem0
    dsimp only at agree agree0
    unfold RootAgreement at agree agree0
    rw [hd] at agree
    rw [hd0] at agree0
    dsimp only at agree agree0
    obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of laws agree
    obtain ⟨c0, ty0, parts0⟩ := Iterations.formalParts_of laws agree0
    obtain ⟨cap, idx⟩ := formal_frame cov rooted mem hd parts
    obtain ⟨cap0, idx0⟩ := formal_frame cov0 rooted0 mem0 hd0 parts0
    have known := fun y hy => (parameters_held cov0 rooted0 mem0 hd0 y hy).1
    have sameRef : c = c0 := Option.some.inj
      (parts.parameter.symm.trans ((kept.content (known d.parameter List.mem_cons_self)).trans parts0.parameter))
    have sameTy : ty = ty0 := Option.some.inj
      (parts.entryTy.symm.trans ((kept.type (has_of_isVer parts0.isEntry)).trans parts0.entryTy))
    subst c0 ty0
    have frozen : frozenIndex ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) b.entry
        (b.inputs d) d = frozenIndex (st.applyAll before) a1.entry (a1.inputs d) d := by
      rw [idx, idx0, sameEntry]
      exact frozenIndex_eq _ fun y hy => ⟨kept.type (known y (List.mem_cons_of_mem _ hy)),
        kept.content (known y (List.mem_cons_of_mem _ hy))⟩
    have cap2 : a2.capture d = some c := by
      unfold ArrivalAt.capture at cap0 ⊢
      rw [same.1, same.2.1]
      exact cap0
    have inputs2 : a2.inputs d = a1.inputs d := by
      unfold ArrivalAt.inputs
      rw [same.1, same.2.1]
    have alikeReads : observed ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) d
        (b.inputs d) b.entry ty (captureContents b.store c) =
          observed (st.applyAll before) d (a2.inputs d) a2.entry ty (captureContents a2.store c) := by
      unfold observed observedEach
      rw [frozen, inputs2, same.1, store]
    refine protectedApart_of cap parts.verTy ?_ ?_
    · intro y hy
      unfold observed observedEach at hy
      rw [idx] at hy
      obtain ⟨ps, hps, member⟩ := List.mem_flatten.mp hy
      exact parts.typed ps hps y member
    · intro y hy _ z hz
      rw [alikeReads] at hy
      exact spared_part (apart.formal mem0 ne hd0 cap2 parts0.verTy y hy z ((physical_placeOf c y).symm.trans hz))

end Kernel.DescribeProof.Returns
