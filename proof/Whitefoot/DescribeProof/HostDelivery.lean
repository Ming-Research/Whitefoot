import Whitefoot.DescribeProof.BodyDelivery
import Whitefoot.DescribeProof.HostResult

/-!
# From the host's answer to the caller's next arrival (#2192)

The result is the value of the production or immediate response. Its
clauses are transferred to the arrival before the destination write.
For a host function there is no operation-table evaluation of a second
set of windows. The acts that receive the result and the walk from that
point use the same interface as a body return.
-/

namespace Kernel.DescribeProof.HostCalls

open FormsProof Arrivals _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

theorem host_goes_on (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made atEnd : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {host : HostFn}
    {owned : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.host host owned waits dest writes next))
    (closed : (R.symbolic src).opens (PointReading.statement g.point) = [])
    (moment : R.Moment src m prior s f m.view [])
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : e.dst = f.point)
    {c : SymCall (R.setting src)} (called : e.call = some c)
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args)
    (acts : ArgumentActs e.acts)
    (initial : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
      (R.reading src made earlier s g) inputs)
    (argued : ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events
      (.host host owned waits dest writes next) a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {t : CallTarget} {d : DeclaredFn (R.setting src)} {names : List String}
    (kind : t.kind = .host host names false)
    (agree : DeclarationAgrees R src t sig ty written d)
    (ordinary : t.closes = false) (supplied : d.ctx.supplied = true)
    (contract : c.info.contract = d.contract) (ctx : c.info.ctx = d.ctx) (type : c.info.resultTy = ty)
    (noRow : (R.setting src).rowOp c.info.callee = none)
    (fixed : ∀ x, dest.root ≠ .constant x)
    {value : Held} {values : List Held}
    (wrote : HostWrote (m :: prior) s made earlier g strand store events host owned waits dest writes next
      value values atEnd)
    (meets : ResultMeets (R.setting src) sig ty params (.binding g.act sig.contract.result) store
      (hostWritten store ((writes.map strand.reached).zip values)) (R.history src made.trace) value) :
    let result : RootEntry (R.setting src).toRelSetting :=
      { name := sig.contract.result, root := .binding g.act sig.contract.result, held := value, ty }

    StoreKept R src (m :: prior) s made earlier g store events
      (.host host owned waits dest writes next) (st.applyAll e.acts)
      c.info a1 args a2 params result atEnd →
    (ResultGiven R src c.info a1 a2 params result →
      ReceivesDelivery R src m prior s f e c st a1 args a2 result) →
    GoesOn R src m prior s f e.callPoint (st.applyAll e.acts) c.info (walkLeaves e c.after).2 a1 args a2 params result := by
  intro result kept takes
  have post : ResultGiven R src c.info a1 a2 params result :=
    delivered_result argued fixed wrote kept.same kind meets agree ordinary supplied contract ctx type
  refine ⟨post, delivered_way h covered formed free known parts so reads ready arrives row closed moment
    hf live source dst called at_ acts initial argued kept post ?_ (takes post)⟩
  intro v _ _ op rowOp
  rw [noRow] at rowOp
  cases rowOp

end Kernel.DescribeProof.HostCalls
