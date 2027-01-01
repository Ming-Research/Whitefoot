module

public import Whitefoot.SafetyProof.Ordered
public import Whitefoot.SafetyProof.ReaderWindows

/-! # The argument inputs beside the edges of one history

The edges come with a choice of effect rows made for this history. Nothing
is asked of the other histories of an earlier machine. -/

@[expose] public section


namespace Kernel.ArgumentValuesFixture
open PrefixInduction StateProof DescribeProof ReferentVersions SafetyAssembly JointInduction.ReaderCalls

variable {R : Reader} {i : Input R}

/-- Every covered valuation at the argument arrival is typed by the
caller's own row, whichever rows the edges were followed with. -/
theorem values_of_edges {w : Witness R} {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (rules : MeasureRules R i.src) (sound : DerivesSound (R.setting i.src) (R.derives i.src))
    (ex : Execution i.code i.env (m :: xs)) (none_ : NoneTaken m) (plain : i.Plain m xs)
    (edges : i.Edges m xs) (inputs : ArgumentInputs w i.src m xs)
    {s : StrandId} {g : Frame SourcePt} {strand : Strand SourcePt} (ready : Ready m s g)
    (found : m.strand? s = some strand) {store events entry given dests resume}
    (ran : execRow strand.reach (Code.rowAt (R.code i.src) g.point g.act) m.store [] =
      .ok store events (.call entry given dests resume))
    {q : SPt} {before after : List (Act (R.setting i.src))} {info : CallInfo (R.setting i.src)}
    {st : State (R.setting i.src)} {prior args : SValuation → Prop} {a1 : ArrivalAt (R.setting i.src)}
    (call : ArgumentsAt R i.src m xs s g q before info after st prior a1 args) :
    ∃ fn body, FnRow R w i.src fn body ∧ (SPt.of g.point).fn = fn.name ∧
      ValuesUnder body.row (fun _ => False) (st.applyAll before) a1 args := by
  obtain ⟨track, each⟩ := edges
  obtain ⟨fn, body, known, used, row, _, name, steps, support⟩ :=
    inputs s g ready strand found store events entry given dests resume ran q before info after st prior a1 args call
  have calls : ∀ n ∈ m :: xs, n.CallsOrLaunch (R.code i.src) := fun n mem => (plain n mem).orLaunch
  have newest := Machine.asStatements_callsOrLaunch (calls m List.mem_cons_self)
  have older := asStatements_callsOrLaunch (ms := xs) fun n mem => calls n (List.mem_cons_of_mem _ mem)
  have values := EdgeFacts.viewedValues (track := track) (s := s) (id := g.readAct)
    (p := SPt.of g.point) (a := R.reading i.src m xs s g) (prior := prior)
    (row := body.row) (known := known) (used := used)
    (Machine.asStatements (R.code i.src)) rules sound ex none_ each
    (by rw [newest, older]; exact call.walked) (by rw [newest, older]; exact steps)
  have know := FormalsApart.runsKnown_of_rules runsCovered acceptedCodeFormed
    rules.accepts rules.reads rules.laws sound
  have formed := (call_transfer rules.accepts rules.reads call.into call.state).2.1
  exact ⟨fn, body, row, name,
    support.apply rules.laws (know.states _ _ call.state) formed call.taken (values st call.state)⟩

#print axioms values_of_edges

end Kernel.ArgumentValuesFixture
