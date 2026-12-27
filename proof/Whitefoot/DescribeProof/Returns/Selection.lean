import Whitefoot.DescribeProof.Returns.Compared
import Whitefoot.OwnProofs.ConstantsKept
import Whitefoot.DescribeProof.InPlaceReturns

/-!
# The source of a reference read by a return clause

Use the caller's transfer at the argument evaluation, including for a
temporary reference. Only a read of the final store needs the path to
survive the body. Availability supplies a value at each of its targets.
-/

namespace Kernel.DescribeProof.Returns

/-- Use the calling row, even when the callee has no source entry point. -/
theorem selected_at_call {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {k : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start made earlier)
    (selects : SelectsReferences R src env start made earlier)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g k before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (values : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ReturnArgs (R.setting src) (st.applyAll before) info v params) :
    info.valueAccesses = [] ∧ (st.applyAll before).WellFormed = true ∧ StoresFold a1 ∧
    (∃ v, args v ∧ CoversUnder (R.setting src) (st.applyAll before) a1 v) ∧
    (∀ sig, comparedApart (R.setting src) sig a1.store params =
      comparedApart (R.setting src) sig store params) ∧
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → (R.setting src).referent e.ty = some ty →
      SelectedSource (R.setting src) (st.applyAll before) v a1.store r e.held ty ∧
        TargetKept (R.setting src) (st.applyAll before) v r := by
  have five := (InPlaceCalls.row_in_place h covered free so row (by intros _ _ eq; cases eq)
    ⟨k, before, info, after, at_.into⟩).1
  obtain ⟨declared, owed⟩ := InPlaceCalls.continuation_given h.accepts h.reads at_.into five
  have gives := passes (so.before _ row.before) s g strand row.ready row.running st before info inputs at_.state
    owed at_.traced store events _ passed row.row rfl a1 args given
  have transfer := EntryRows.owed_transfer h.reads owed at_.state
  obtain ⟨well, folds, someValue⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  refine ⟨InPlaceCalls.accesses_none declared, well, folds, someValue, ?_,
    fun v hv cov => EntryRows.passed_selection h selects at_.state owed at_.traced
    at_.taken gives hv cov (values v hv cov)⟩
  obtain ⟨v, hv, cov⟩ := someValue
  intro sig
  refine comparison_at_call sig gives hv cov (values v hv cov) ?_
  intro x ty k hk
  have kept := ConstantsKept.execRow_consts strand.reach (Code.rowAt (R.code src) g.point g.act) row.row x
  exact ((StateProof.acts_keepConstants at_.taken hv).2.2 x ty k hk).symm.trans kept.symm

/-- The result binder cannot be the source of a referent. For an exit
read, keep the very target selected at entry, including its backing root. -/
theorem selection {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {a b : ArrivalAt σ}
    {value : Owned} (owned : result.held = .owned value)
    (initial : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
      SelectedSource σ st v a.store r e.held ty ∧ TargetKept σ st v r)
    (keeps : ∀ e ∈ params, info.readsThrough e.name → σ.refValid b.history e.root = true →
      ∀ ty, σ.referent e.ty = some ty → (∀ p ∈ heldPlaces e.held, (ownedAt b.store p).isSome = true) →
      ∀ r, info.refs.lookup e.name = some r → st.readsTarget r = true →
      ∀ t, (st.targetsOf st.nodes.length r).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
        targetAt σ st v a.store t e.held ty = true → targetAt σ st v b.store t e.held ty = true)
    {cl : Stated} {tag : Option String} (hc : (cl, tag) ∈ info.returnClauses)
    {u : ReadUse} (hu : u ∈ cl.readUses)
    (available : u.available σ (returnFrame σ params result a.store b.store b.history)) :
    ReturnSelectionSource σ st info v (returnFrame σ params result a.store b.store b.history) u := by
  intro atEntry sel r refs reads
  unfold ReadUse.available at available
  rw [sel] at available
  obtain ⟨e, ty, w, look, valid, referent, content, shape, _⟩ := available
  have mem : e ∈ result :: params := List.mem_of_find?_eq_some look
  have name : e.name = u.root := by simpa using List.find?_some look
  rcases List.mem_cons.mp mem with eq | he
  · rw [eq, owned] at shape
    exact False.elim shape
  rw [← name] at refs
  obtain ⟨t, only, target⟩ := (initial e he r ty refs referent).1
  refine ⟨e, ty, look, referent, t, only, ?_⟩
  cases atEntry with
  | true => exact target
  | false =>
    refine keeps e he ⟨cl, tag, hc, u, hu, name.symm, by rw [sel]; rfl⟩ valid ty referent ?_
      r refs reads t only target
    intro p hp
    cases held : e.held with
    | ref q keys =>
      rw [held] at content hp
      obtain rfl := List.mem_singleton.mp hp
      exact Option.isSome_iff_exists.mpr ⟨w, content⟩
    | range base es keys =>
      rw [held] at shape hp
      obtain ⟨_, _, all⟩ := shape.2.2.1
      obtain ⟨v', at_, _⟩ := all p hp
      exact Option.isSome_iff_exists.mpr ⟨v', at_⟩
    | _ => rw [held] at hp; cases hp

end Kernel.DescribeProof.Returns
