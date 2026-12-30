import Whitefoot.DescribeProof.ReferentVersions.HeaderDeclarations
import Whitefoot.DescribeProof.ReferentVersions.HeaderStatements

/-! # Structural writes at a partial loop overlay (#2263) -/

namespace HeaderContributions

open Kernel Kernel.DescribeProof Kernel.ReferentVersions Kernel.ReferentVersions.HeaderOrigins

example {T : Type} [DecidableEq T] {o : OverlapAt T} {l : Loc T} {x : String}
    {writes : List PathAccess} (same : o.sameAccess writes true true l = true)
    (root : l.root = .refParam x) :
    ∃ p : CodePath, (⟨true, p⟩ : PathAccess) ∈ writes ∧ p.root = .refParam x ∧ l ∈ o.reached true p :=
  HeaderOrigins.same_write same root

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
    {body : Body R.BodyTy} {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {st : State (R.setting src)} {d : FormalReads} {change : ChangedPlace}

/-- The entry view fixes the function. The contributing node can be elsewhere in its body. -/
private def Contributes (R : Reader) (w : Witness R) (src : SourceProgram) (g : SourceFn)
    (body : Body R.BodyTy) (d : FormalReads) (change : ChangedPlace) : Prop :=
  ∀ i j f b n o, w.nodeOf.node (entryOf g) = some (i, j) →
    (R.bodies src)[i]? = some body →
    viewAt (R.functions src) (R.nodeStates src) w.views i j = some (f, b, n, o) →
    ∃ k < b.nodes.length, ∃ p : CodePath,
      (⟨true, p⟩ : PathAccess) ∈ nodeContributes (R.functions src) b k ∧
      p.root = .refParam d.parameter ∧ staticSteps p.steps <+:
        (change.known.map SStep.code ++ change.word.toList.map RStep.measure)

variable (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : q.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st)
    (formal : (st.applyAll acts).formal? (referentName d.parameter) = some d)
    (mem : (referentName d.parameter, change) ∈ h.writes) (part : change.whole = false)

include row H hg name into entry formal mem part

example (dest : WithoutEdge (R.params src) (R.source src) g q.pos
    (Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) g) d.parameter change) :
    Contributes R w src g body d change :=
  HeaderOrigins.destination_contributes row H hg name into entry formal mem part dest

example {head : SourcePt} {input : SPt × List (Act (R.setting src))} {ref : String}
    {region : RowRegion} {hs : List (SPt × HeaderInfo)}
    (edge : OnEdge (R.params src) (R.source src) g q.pos head
      (Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) g) (.through input ref region))
    (round : FinalRound (buildFn (R.params src) (R.stateParams src) (R.source src) g []) (stepBound g) hs)
    (target : Located (buildFn (R.params src) (R.stateParams src) (R.source src) g []) hs input ref region
      (referentName d.parameter, change)) :
    Contributes R w src g body d change :=
  HeaderOrigins.located_contributes row H hg name into entry formal mem part edge round target

end HeaderContributions
