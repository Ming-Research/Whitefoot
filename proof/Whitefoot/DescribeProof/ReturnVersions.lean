import Whitefoot.DescribeProof.VersionsKept
import Whitefoot.StateProof.Follows
import Whitefoot.StateProof.CallWrites

/-!
# The parts a version takes from a returning call (part L8, #2187)

A call can write several places at once. At or below a written path the
version takes the returned value. Above it both the version and the store
keep the aggregate's node. Beside it even a leaf keeps its value. The only
further differences allowed are those under another writable referent.
-/

namespace Kernel.DescribeProof.ReturnVersions

open StateProof StateProof.CallWrites StateProof.FollowsProof

private theorem node_of_shape {a b : Option Owned} (same : a.map Owned.shape = b.map Owned.shape)
    (agg : (b.map Owned.shape).join.isSome = true) : a.map Owned.node = b.map Owned.node := by
  cases b with
  | none => cases agg
  | some b =>
    cases b <;> try cases agg
    cases a with
    | none => cases same
    | some a =>
      cases a <;> simp_all [Owned.shape, Owned.node]

private theorem store_node {W : Place → Prop} {s t : Store} (changed : Changed W s t)
    {z : Place} (off : ∀ p, W p → p.covers z = false) :
    (ownedAt t z).map Owned.node = (ownedAt s z).map Owned.node := by
  by_cases above : ∃ p, W p ∧ z.covers p = true
  · obtain ⟨p, mem, cov⟩ := above
    have ne : z ≠ p := by
      rintro rfl
      have bad := off z mem
      rw [StateProof.covers_self] at bad
      cases bad
    obtain ⟨_, _, _, _, before, after, len⟩ := changed.above p mem z cov ne off
    rw [before, after]
    simp only [Option.map_some, Owned.node, len]
  · rw [changed.value fun p mem => ?_]
    unfold Place.overlaps
    rw [off p mem, Bool.false_or]
    exact Bool.eq_false_iff.mpr fun h => above ⟨p, mem, h⟩

variable {W F : Place → Prop} {Q : Path → Prop} {s t : Store} {c : Held} {free : Path → Bool}

/-- The node outside this root's written parts still agrees unless another
root wrote through a place that admits a difference here. -/
theorem outside (paths : OwnPaths W Q F c) (changed : Changed W s t)
    (other : ∀ x z, placeOf c x = some z → ∀ p, F p → p.covers z = true → free x = true)
    {old : Option Owned} (before : contentsFollow free old (captureContents s c) = true)
    (x : Path) (off : ∀ q, Q q → ¬ q <+: x) :
    (∃ r, r <+: x ∧ free r = true) ∨ nodeAt old x = nodeAt (captureContents t c) x := by
  by_cases allowed : free x = true
  · exact .inl ⟨x, List.prefix_refl _, allowed⟩
  have same : nodeAt (captureContents t c) x = nodeAt (captureContents s c) x := by
    refine node_of_place fun z below => store_node changed fun p mem => Bool.eq_false_iff.mpr fun cov => ?_
    have place : placeOf c x = some z := by cases c <;> cases x <;> exact below
    rcases paths.split p mem with ⟨q, hq, at_⟩ | h
    · exact off q hq (placeOf_order paths.apart at_ place cov)
    · exact allowed (other x z place p h cov)
  rw [same]
  exact follow_iff.mp before x

/-- Take the outermost written part even if a nested write names a
descendant the call has removed. -/
theorem mixed (paths : OwnPaths W Q F c) (changed : Changed W s t)
    (other : ∀ x z, placeOf c x = some z → ∀ p, F p → p.covers z = true → free x = true)
    {w p m : Owned} (before : contentsFollow free (some w) (captureContents s c) = true)
    (after : captureContents t c = some p) (parts : Mixed Q w p m) (due : ∀ q, Q q → Due Q w p q) :
    contentsFollow free (some m) (captureContents t c) = true := by
  refine follow_iff.mpr fun x => ?_
  by_cases inside : ∃ q, Q q ∧ q <+: x
  · obtain ⟨q, mem, le⟩ := inside
    obtain ⟨r, hr, pref, first⟩ := outermost q.length q (Nat.le_refl _) mem
    right
    rw [after]
    exact congrArg (Option.map Owned.node) (parts.under r x hr (due r hr first) (pref.trans le))
  have off : ∀ q, Q q → ¬ q <+: x := fun q mem le => inside ⟨q, mem, le⟩
  have old : nodeAt (some m) x = nodeAt (some w) x := by
    by_cases above : ∃ q, Q q ∧ x <+: q
    · obtain ⟨q, mem, le⟩ := above
      obtain ⟨r, hr, pref, first⟩ := outermost q.length q (Nat.le_refl _) mem
      have xr := (List.prefix_or_prefix_of_prefix le pref).resolve_right (off r hr)
      exact node_of_shape (parts.above x off)
        (((due r hr first).above x xr (fun eq => off r hr (by rw [eq]; exact List.prefix_refl _))).2)
    · exact congrArg (Option.map Owned.node) (parts.beside x fun q mem =>
        ⟨off q mem, fun le => above ⟨q, mem, le⟩⟩)
  rw [old]
  exact outside paths changed other before x off

open StateProof.Growing StateProof.Extend StateProof.Writes
open StateProof.Iterations (formalParts_of)

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a b : ArrivalAt σ} {u : SValuation}

private theorem below_of_place {x : Path} {z : Place} (place : placeOf c x = some z) :
    c.placeBelow x = some z := by cases c <;> cases x <;> exact place

/-- If another root wrote here it was a writable reference parameter.
A local binding cannot cover any part of the captured referent. -/
theorem other_admitted (laws : StateLaws σ) (hc : CoversUnder σ st a u)
    (hr : st.formalsRooted = true) (ret : Returned st info u a b) (beside : Beside st a)
    {r o : String} (mem : (r, o) ∈ st.roots) {d : FormalReads} (formal : st.formal? r = some d)
    (cap : a.capture d = some c) (x : Path) (z : Place) (place : placeOf c x = some z)
    (p : Place) (other : OtherAt st info u a.store r p) (cov : p.covers z = true) :
    admits (capturesOf st (evalAll σ u st)) r c x = true := by
  obtain ⟨e, he, target, ps, chosen, places, ne, hp⟩ := other
  obtain ⟨_, _, _, _, _, _, _, value, _, _, _, paths⟩ := rowPlaces_spec places
  obtain ⟨old, ver, _⟩ := Option.bind_eq_some_iff.mp value
  have root := mem_of_lookup _ ver
  obtain ⟨q, path, _⟩ := paths p hp
  obtain ⟨base, at_, agree⟩ := hc.2.2.2.1 (target.root, old) root
  have at_ : a.place target.root = some base := at_
  cases kind : st.formal? target.root with
  | none =>
    have localCap : Captured st u a b target.root (.ref base) :=
      captured_ordinary kind (by rw [hc.2.1]; exact at_) (by rw [ret.same.2.1]; exact at_)
    have under := localCap.path e.1 p q path
    have covers := placeOf_mono (c := .ref base) (y := []) (z' := base)
      (by simp [placeOf]) under List.nil_prefix
    obtain ⟨y, hy, above⟩ := placeBelow_held (below_of_place place)
    have apart := beside _ _ root kind base at_ _ mem d formal c cap y hy
    rw [overlaps_of_common (covers_trans covers cov) above] at apart
    cases apart
  | some written =>
    unfold RootAgreement at agree
    rw [kind] at agree
    dsimp only at agree
    obtain ⟨held, _, parts⟩ := formalParts_of laws agree
    obtain ⟨held', captured, actual⟩ := root_capture laws hc hr ret.same root
    obtain rfl : held' = held := Option.some.inj ((actual written kind).symm.trans
      (formal_frame hc hr root kind parts).1)
    obtain ⟨y, hy, above⟩ := placeBelow_held (below_of_place (captured.path e.1 p q path))
    have writes : written.writes.isEmpty = false := by
      cases ws : written.writes with
      | cons => rfl
      | nil =>
        have auth := ret.attributed e he target ps chosen places p hp
        unfold attributedWrite at auth
        simp [kind, actual written kind, ver, parts.verTy, ws] at auth
    refine admits_iff.mpr ⟨z, below_of_place place, (target.root, written, held'), ?_, ne, writes, y, hy,
      covers_trans above cov⟩
    exact List.mem_filterMap.mpr ⟨(target.root, old), root, by
      simp only [kind, Option.bind_some, parts.capture, Option.map_some]⟩

/-- Compare one formal's version, including a version left unchanged by
the row and one whose entire value disappeared. -/
theorem formal_written (laws : StateLaws σ) (hc : CoversUnder σ st a u)
    (hr : st.formalsRooted = true) (ret : Returned st info u a b) (beside : Beside st a)
    {r o : String} (mem : (r, o) ∈ st.roots) {d : FormalReads} (formal : st.formal? r = some d)
    (cap : a.capture d = some c) {new : Option Held}
    (version : Became (PathAt st info u a.store r) (PathAt st info u a.store r) (rootContent st b r)
      new (contentIn (evalAll σ u st) o))
    (before : contentsFollow (admits (capturesOf st (evalAll σ u st)) r c)
      (contentValue (evalAll σ u st) o) (captureContents a.store c) = true) :
    contentsFollow (admits (capturesOf st (evalAll σ u st)) r c)
      (ownedOf new) (captureContents b.store c) = true := by
  obtain ⟨c', captured, actual⟩ := root_capture laws hc hr ret.same mem
  obtain rfl : c' = c := Option.some.inj ((actual d formal).symm.trans cap)
  have other := other_admitted laws hc hr ret beside mem formal cap
  have paths := ownPaths_of (info := info) captured
  rw [contentValue_eq] at before
  rcases version with ⟨none_, rfl⟩ | ⟨empty, rfl⟩ | ⟨w, p, m, old, store, rfl, parts, due⟩
  · exact follow_iff.mpr fun x => outside paths ret.changed other before x fun q mem => absurd mem (none_ q)
  · rw [← captured.after, empty]
    rfl
  · rw [old] at before
    exact mixed paths ret.changed other before (captured.after.symm.trans store) parts due

/-- The facts and result names added after the writes preserve the
capture of each formal and the content of its new version. -/
private theorem written_follows (laws : StateLaws σ) (wf : st.WellFormed = true)
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (ret : Returned st info u a b)
    (beside : Beside st a) (before : versionsFollow σ st u a = true)
    {T S : State σ} (reached : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) T) (quiet : QuietWF T S) (after : CoversUnder σ S b u) :
    versionsFollow σ S u b = true := by
  have inv := reached.inv
  have same := Same.of_kept wf quiet.2.wellFormed (inv.rooted.adds.trans quiet.1.adds).nodes u
  have last := Same.of_kept inv.wf.wellFormed quiet.2.wellFormed quiet.1.adds.nodes u
  have formals := formal?_of_eq (quiet.1.known.trans inv.rooted.known) (quiet.1.names.trans inv.rooted.names)
  have kept := captures_kept wf same (fun r _ => formals r) (fun r hr => by
    unfold State.rootVer
    rw [quiet.1.roots]
    exact reached.rooted r hr)
  refine FormsProof.follows_core after fun r d n mem formal => ?_
  rw [quiet.1.roots] at mem
  obtain ⟨o, old, _, version⟩ := reached.mem (r, n) mem
  dsimp only at old version
  have was := FormsProof.follows_root before old
  have hf := (formals r).symm.trans formal
  obtain ⟨_, _, agree⟩ := hc.2.2.2.1 (r, o) old
  unfold RootAgreement at agree
  rw [hf] at agree
  dsimp only at agree
  obtain ⟨h, _, parts⟩ := formalParts_of laws agree
  have cap := (formal_frame hc hr old hf parts).1
  have has := has_of_isVal (wf_known wf (r, d) (known_of_formal hf)).2
  rw [rootFollows_formal hf parts.capture] at was
  rw [rootFollows_formal formal ((same.content _ has).trans parts.capture)]
  refine follow_mono (free := admits (capturesOf st (evalAll σ u st)) r h) ?_ ?_
  · intro q hq
    obtain ⟨z, at_, x, there, rest⟩ := admits_iff.mp hq
    exact admits_iff.mpr ⟨z, at_, x, kept x there, rest⟩
  · have first := Same.of_kept wf inv.wf.wellFormed inv.rooted.adds.nodes u
    rw [first.content o (has_of_isVer ((wellFormed_iff.mp wf).rootsVer _ old))] at version
    rw [contentValue_eq, last.content n (has_of_isVer (inv.wf.rootsVer _ mem))]
    exact formal_written laws hc hr ret beside old hf cap version was

/-- The remaining comparison for a table row with stored window results,
starting from the versions obtained by the ordinary write calculation. -/
def WindowFollows (σ : StateSetting) : Prop :=
  ∀ (st : State σ) (info : CallInfo σ) (a b : ArrivalAt σ) (u : SValuation)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting) op,
    σ.rowOp info.callee = some op → (tableCall st info op).windows ≠ [] →
    st.WellFormed = true → info.formedIn st = true →
    CoversUnder σ st a u → Returned st info u a b → Beside st a →
    versionsFollow σ st u a = true →
    rowExecuted σ info.callee params result a.store b.store = true →
    rowAgrees σ st info u a b params = true →
    Reached st u (rootContent st b) (PathAt st info u a.store) (PathAt st info u a.store)
      (callWritten σ st info) →
    CoversUnder σ (callContinuation σ st info) b u →
    versionsFollow σ (callContinuation σ st info) u b = true

/-- Each valuation at the continuation supplies the inputs of the written
versions. Only a table row with windows can then change those versions. -/
theorem body_follows (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (windows : WindowFollows σ) (beside : Beside st a)
    {args : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (returned : ∀ v, args v → CoversUnder σ st a v → CallReturned σ st info v a b params result)
    (before : ∀ v, args v → CoversUnder σ st a v → versionsFollow σ st v a = true)
    (input : FromCall st info a b result.held args u) (after : CoversUnder σ (callContinuation σ st info) b u) :
    versionsFollow σ (callContinuation σ st info) u b = true := by
  obtain ⟨⟨v, arg, cover, keeps⟩, _, inputs⟩ := input
  have w := wellFormed_iff.mp wf
  have call := returned v arg cover
  have he := evalAll_kept w keeps
  have hp := after.2.1.trans (call.1.2.1.trans cover.2.1.symm)
  have ht := after.1.trans (call.1.2.2.1.trans cover.1.symm)
  have ret := returned_of he hp ht call
  have hc := coversUnder_same he ht hp cover
  have hr := CallWrites.arguments_rooted formed
  have reached := reached_written laws w (callFormed_of formed) hc hr ret inputs
  have quiet := callContinuation_quiet laws w formed
  have was := versionsFollow_val he (before v arg cover)
  have ordinary (eq : callValued σ st info = callWritten σ st info) :
      versionsFollow σ (callContinuation σ st info) u b = true := by
    rw [eq] at quiet
    exact written_follows laws wf hc hr ret beside was reached quiet after
  cases row : σ.rowOp info.callee with
  | none => exact ordinary (by simp [callValued, row])
  | some op =>
    by_cases empty : (tableCall st info op).windows = []
    · exact ordinary (by simp [callValued, row, empty])
    refine windows st info a b u params result op row empty wf formed hc ret beside was
      call.2.2.2.2.2.2.2.2.2.1 ?_ reached after
    rw [rowAgrees_same he hp ht]
    exact call.2.2.2.2.2.2.2.2.2.2

end Kernel.DescribeProof.ReturnVersions
