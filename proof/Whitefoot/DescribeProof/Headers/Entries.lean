module

public import Whitefoot.DescribeProof.ClauseReads.Invariants
public import Whitefoot.DescribeProof.Headers.Apart
public import Whitefoot.DescribeProof.Headers.Binder
public import Whitefoot.DescribeProof.Headers.Chain
public import Whitefoot.DescribeProof.Headers.Took
public import Whitefoot.DescribeProof.Headers.Whole
public import Whitefoot.StateProof.Header.SummaryInputs

/-!
# What the joins and the entered headers on a way take (part L8, #2020)

`joinsAndEntries` puts the parts of `JoinsEnter` together. The record of the
joins is `Took.lean`'s, the binder at the lower endpoint `Binder.lean`'s and the
bindings apart `Apart.lean`'s. That the summaries describe the references an
arrival brings is `StateProof/Header/SummaryInputs.lean`'s, which asks for the
comparison with the first arrival at the header (`Chain.lean`) and for what the
state says of each reference: the clauses of `SelectsReferences` and
`TypesReferents` for the edge that leads there (`input_selects`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.Headers

open StateProof StateProof.HeaderArrived
open StateProof.Iterations (FromFirst headerParts_of)
open StateProof.HeaderSummary (headerFormed_of)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- What the state after an edge says of the references its roots hold. -/
theorem input_selects (select : SelectsReferences R src env start m prior) (types : TypesReferents R src env start m prior)
    {s : StrandId} {act : ActId} {p : SPt} {st : State (R.setting src)} {acts : List (Act (R.setting src))}
    {a a' : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (transfer : (p, stateAt (R.symbolic src) (R.derives src) p, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (state : R.stateAt src p = some st) (traced : R.Traced src s act (m :: prior) p a inputs)
    (taken : ActsTaken (R.setting src) st acts a a' inputs out) {v : SValuation} (hv : out v)
    (covers : CoversUnder (R.setting src) (st.applyAll acts) a' v) : InputSelects (st.applyAll acts) a' v := by
  have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
  rw [state'] at transfer
  obtain ⟨_, source, slots, counted, held⟩ := select s act p a inputs ⟨a, traced, Or.inl rfl⟩ st acts acts [] transfer
    state (List.append_nil _).symm a' out taken v hv covers
  have there := types s act p a inputs ⟨a, traced, Or.inl rfl⟩ st acts acts [] transfer state
    (List.append_nil _).symm a' out taken v hv covers
  refine ⟨fun r ver t hr ht ref known => held r ver t (StateProof.mem_of_lookup _ hr) ht ref known,
    fun r ver q g t ty hr hq valid hg ht href known _ => ?_⟩
  have mem : (r, ver) ∈ (st.applyAll acts).roots := StateProof.mem_of_lookup _ hr
  exact ⟨(source r ver q g t ty mem hq valid hg ht href known).1,
    slots r ver q g t ty mem hq valid hg ht href known,
    counted r ver q g t ty mem hq valid hg ht href known,
    there r ver q g t ty mem hq valid hg ht href known⟩

end DescribeProof.Headers

open DescribeProof DescribeProof.Headers StateProof StateProof.HeaderArrived
open StateProof.Iterations (FromFirst headerParts_of)
open StateProof.HeaderSummary (headerFormed_of)

theorem joinsAndEntries : JoinsAndEntries := by
  intro covered formed typed _ _ ways references referents led named R w permits src env start received h free m prior so
  have select := references covered formed ways R w permits src env start received h free m prior so
  have types := referents covered formed typed ways references R w permits src env start received h free m prior so
  have led := led covered formed typed ways references R w permits src env start received h free m prior so
  have named := named covered formed typed ways references R w permits src env start received h free m prior so
  refine ⟨?_, ?_, ?_, fun q p acts inv site st into state => invariant_apart h.static into state⟩
  · intro s f ready arrives start' from_ a0 from0 last to_ _ before way run _
    have runs := h.runsAt free (newest_reached so.execution)
    exact took_recorded runs.toLandsAt covered so.execution (Others.ready_plain runs ready) arrives from_ before way run
  · intro s f ready arrives q p acts i st a a' inputs out into state taken way
    obtain ⟨apart, describes, _⟩ := header_judged h.static into state
    obtain ⟨nexts, _, wf, formedIn, _, _, listing⟩ := RootsLive.header_formed h.static into state
    refine ⟨binder_enters covered h.static into state (traced_run way.1) taken, fun v hv covers => ?_, apart⟩
    have transfer := transfer_into (derives := R.derives src) (into_mem into fun p acts e => by cases e) (Or.inl ⟨i, rfl⟩)
    exact summaryInputs_of
      { laws := h.laws, wf := wf, formed := formedIn, listed := listing, source := .inl rfl
        shares := ⟨wf, rfl, fun rv mem => ⟨rv.2, mem, rfl⟩, fun _ _ _ _ => rfl⟩
        roots := fun _ ev _ root type => ⟨ev, root, type⟩
        covers := covers, first := FromFirst.first i covers, describes := describes, values := rfl }
      (input_selects select types transfer state way.1 taken hv covers)
      (led.enters s f ready arrives q p acts i st a a' inputs out into state taken way v hv covers)
      (named.enters s f ready arrives q p acts i st a a' inputs out into state taken way v hv covers)
  · intro s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way previous earlier
      run unwritten v hv covers ⟨u, admits, coversU, keeps⟩
    obtain ⟨nexts, listed, wf, formedIn, _, _, listing⟩ := RootsLive.header_formed h.static into stateE
    have mem := listed p acts st next state
    have parts := headerParts_of h.laws formedIn
    have ok := headerFormed_of formedIn
    have transfer := transfer_next (derives := R.derives src) next
    have wfI : (st.applyAll acts).WellFormed = true := by
      have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
      have transfer' := transfer
      rw [state'] at transfer'
      exact (transfer_covers (post := []) covered R src h.accepts h.reads h.laws h.sound
        (by rw [List.append_nil]; exact transfer') state (traced_run way.1) taken).1
    obtain ⟨a0, v0, F, _⟩ := run_from_first covered h.static into stateE wf formedIn run admits
    have rooted : ∀ x ∈ (est.applyAll eacts).known, ∀ y ∈ x.2.parameter :: x.2.params,
        ∃ ver, (y, ver) ∈ (est.applyAll eacts).roots := fun x hx y hy => (parts.params x hx y hy).1
    exact summaryInputs_of
      { laws := h.laws, wf := wf, formed := formedIn, listed := listing, source := .inr mem
        shares := ⟨wfI, parts.known _ mem, parts.roots _ mem, fun e he x hx => (parts.params e he x hx).2.2 _ mem⟩
        roots := by
          intro r ev ty root type
          obtain ⟨ver, ty1, ty2, h1, h2, h3, same⟩ := ok.incoming _ mem r ev (StateProof.mem_of_lookup _ root)
          obtain rfl := Option.some.inj (type.symm.trans h2)
          exact ⟨ver, h1, by rw [h3, h.laws.same_ty _ _ same]⟩
        covers := covers, first := F.next rooted keeps unwritten
        describes := (header_judged h.static into stateE).2.2 p acts st next state, values := rfl }
      (input_selects select types transfer state way.1 taken hv covers)
      (led.goesOn s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way v hv covers)
      (named.goesOn s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way v hv
        covers previous earlier run unwritten ⟨u, admits, coversU, keeps⟩)

/-- `JoinsAndHeaders` from what the parts leave open. -/
theorem joinsAndHeaders_of (ways : WaysKept) (references : ReferencesSelect) (referents : ReferentsTyped)
    (led : HeadersLedAlike) (named : SavedPlacesNamed) (parts : HeaderPartsFollow) (loops : LoopsGoOn) :
    JoinsAndHeaders :=
  joinsAndHeaders_of_parts ways references referents led named parts joinsAndEntries loops

end Kernel
