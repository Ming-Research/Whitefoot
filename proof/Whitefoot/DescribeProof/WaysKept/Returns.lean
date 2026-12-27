import Whitefoot.DescribeProof.WaysKept.Callers
import Whitefoot.DescribeProof.WaysKept.Operands
import Whitefoot.DescribeProof.WaysKept.Returned
import Whitefoot.DescribeProof.ClauseReads.Joined

/-!
# What a call leaves of the ways of its caller's references (#2136)

The arrival after a call that ran a body has, at each place the call writes,
what the machine in which it ended holds, and elsewhere what the arrival before
it had. So the tag of a value above a place a reference holds is told by two
readings: where a written place covers the value, by the machine that made the
call and the one in which it ended, between which no such value changes its head
while the reference stays valid (`called_heads`); elsewhere by `tag_unwritten`. A call that
passes no reference, as each started one is, leaves the store (`joined_keeps`).
-/

namespace Kernel
namespace WaysKept

open DescribeProof DescribeProof.Formed StateProof.Extend StepHeads

/-! ## The places a reference holds -/

/-- The places a value holds are its targets, where it has any place. -/
theorem held_targets {h : Held} {z : Place} (mem : z ∈ heldPlaces h) : h.targets = some (heldPlaces h) := by
  cases h with
  | owned _ => cases mem
  | ref _ _ => rfl
  | range _ _ _ => rfl

/-- A place that covers another is above it. -/
theorem covers_lt {d z : Place} (above : d.covers z = true) (ne : d ≠ z) : d.path.length < z.path.length := by
  obtain ⟨root, pre⟩ := ov_covers_iff.mp above
  rcases Nat.lt_or_ge d.path.length z.path.length with lt | ge
  · exact lt
  · refine absurd ?_ ne
    have same := pre.eq_of_length_le ge
    cases d
    cases z
    simp only at root same
    subst root same
    rfl

/-- What two stores hold at a place they hold at each place below it. -/
theorem owned_below {s t : Store} {w d : Place} (same : t.get? w = s.get? w) (above : w.covers d = true) :
    ownedAt t d = ownedAt s d := by
  obtain ⟨root, rest, path⟩ := ov_covers_iff.mp above
  have at_ : d = ⟨w.root, w.path ++ rest⟩ := by
    cases d
    simp only at root path
    rw [root, path]
  have here : ownedAt t w = ownedAt s w := by
    unfold ownedAt
    rw [same]
  rw [at_, StateProof.ownedAt_suffix, StateProof.ownedAt_suffix, here]

/-! ## A call that passes no reference -/

/-- A return of a call that passes no reference leaves each target, each value a
reference refers to and each tag. -/
theorem unwritten_keeps {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation} {a a' : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (returned : CallReturned σ st info v a a' params result) (none_ : info.refs = []) {held : Held} :
    (∀ (t : RefTarget) (ty : σ.Ty), targetAt σ st v a.store t held ty = true →
        targetAt σ st v a'.store t held ty = true) ∧
      (∀ ty : σ.Ty, ReferentThere σ a.store ty held → ReferentThere σ a'.store ty held) ∧
      ∀ d : Place, tagAt a'.store d = tagAt a.store d := by
  have same := returned_unwritten returned none_
  exact ⟨fun t ty there => same.target.trans there, fun ty there => same.referent there, fun d => same.tag d⟩

/-- So does the join of a started call, which passes values alone [WAIT-3]. -/
theorem joined_keeps {R : Reader} {src : SourceProgram} (reads : R.Reads src) {q : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {prior : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {dest : Place} {next : SourcePt}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (row : CallRow R src prior s act made earlier g strand store events (.joinOne dest next))
    {st : State (R.setting src)} {v : SValuation} {a a' : ArrivalAt (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (returned : CallReturned (R.setting src) st info v a a' params result) {held : Held} :
    (∀ (t : RefTarget) (ty : (R.setting src).Ty), targetAt (R.setting src) st v a.store t held ty = true →
        targetAt (R.setting src) st v a'.store t held ty = true) ∧
      (∀ ty : (R.setting src).Ty, ReferentThere (R.setting src) a.store ty held →
        ReferentThere (R.setting src) a'.store ty held) ∧
      ∀ d : Place, tagAt a'.store d = tagAt a.store d :=
  unwritten_keeps returned (ClauseReads.joined_passes_none reads into row.row)

/-! ## A call that ran a body -/

section Body

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- Each value above a place a reference of the caller holds has its tag after a
call that ran a body, where the reference is valid before the call and after it. -/
theorem body_tags (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {s : StrandId}
    {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {passed : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {top : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier top rs atEnd)
    {a a1 a2 : ArrivalAt (R.setting src)} (from_ : a.store = made.store)
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {inputs args : SValuation → Prop} (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    (wf : WF st) (formed : st.actsFormed before = true) (reads : Operands before)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
    (history : a2.history = R.history src atEnd.trace)
    (written : ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      a2.store.get? x.2 = atEnd.store.get? x.2)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    {z : Place} (at_ : z ∈ heldPlaces held) {d : Place} (above : d.covers z = true) (ne : d ≠ z) :
    tagAt a2.store d = tagAt a1.store d := by
  by_cases over : ∃ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store, x.2.covers d = true
  · obtain ⟨x, hx, cover⟩ := over
    have refers := held_targets at_
    obtain ⟨ver', found⟩ : ∃ ver', (st.applyAll before).rootVer root = some ver' := by
      cases found : (st.applyAll before).rootVer root with
      | some ver' => exact ⟨ver', rfl⟩
      | none =>
        have none_ : (st.applyAll before).roots.lookup root = none := found
        have other := List.lookup_eq_none_iff.1 none_ _ mem
        simp at other
    obtain ⟨places, kept⟩ := operands_kept h.laws taken wf formed reads ⟨v, admits, covers⟩
    obtain ⟨_, back⟩ := kept root ver' found
    obtain ⟨before_, _, heads⟩ := back _ held _ ((places root).symm.trans place) holds refers valid1
    rw [from_] at before_ heads
    have atRoot : made.store.root? (.binding act root) = some held := before_
    have still : refValid atEnd.trace (.binding act root) = true := by
      rw [← (h.validity atEnd.trace _).1, ← history]
      exact valid2
    have ended := called_heads h free ex sub row ends atRoot refers still at_ above (covers_lt above ne)
    have here : tagAt a2.store d = tagAt atEnd.store d := by
      unfold tagAt
      rw [owned_below (written x hx) cover]
    exact here.trans ((head_tag ended).trans (head_tag (heads z at_ d above)).symm)
  · exact tag_unwritten returned fun x hx => Bool.eq_false_iff.2 fun cover => over ⟨x, hx, cover⟩

end Body

end WaysKept
end Kernel
