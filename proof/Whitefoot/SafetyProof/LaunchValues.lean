module

public import Whitefoot.SafetyProof.LaunchInputs
public import Whitefoot.SafetyProof.LaunchHeader
public import Whitefoot.CallProof.MemberInherited
public import Whitefoot.SourceSiblings

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- Correspondence of a use with the ownership node for the same member.
Only names actually required by that node need an original holder. -/
def Uses (w : Witness R) (src : SourceProgram) (pt : SourcePt)
    (c : Ctx R.BodyTy) (a : AState R.BodyTy) (place : RPlace R.BodyTy) (x : String) : Prop :=
  (∃ f j body node ev, w.nodeOf pt = some (f,j) ∧ (R.bodies src)[f]? = some body ∧
    body.nodes[j]? = some node ∧ ev ∈ node.evs ∧ place ∈ ev.memberPlaces body ∧
    c = ctxAt (R.cells src) (R.answers src f) body j ∧
    ((analyzeBody (R.cells src) (R.answers src f) body).pass.ins[j]?).bind id = some a) ∧
  holderOf c place = some x ∧ placeRejection c a place = none

def LoopInputs (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (j : Nat) (st : Strand SourcePt) (g : Frame SourcePt) : Prop :=
  ∀ s, code.code.siteAt g.point = some s → s.form ≠ .run →
    HeaderInput code env ms j st g ∧ ∃ f pi,
      code.code.base.source.fn? s.fn = some f ∧ posInfo f s.first = some pi ∧
      (loopBinder pi.stmt s.first).startsWith copyPrefix = false ∧
      loopBinder pi.stmt s.first ∉
        ((loopMember s.fn f g.point.inside g.act s.first pi (g.point.refs.map (·.1))).inputs ++
          g.point.refs).map Prod.fst

structure LaunchInputs (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (_run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k) : Prop where
  prep : Preparation (R.started src start received) env ms j st g
  loop : LoopInputs (R.started src start received) env ms j st g
  origins : ∀ x v prior rest, g.point.refs = prior ++ (x,v)::rest → x ∉ rest.map Prod.fst →
    ∀ c a place, Uses w src (es[k.index]'L.index).1 c a place x →
      ∃ root i ts, Origin w src (R.started src start received) env ms j st g x v c a place root i ts

structure BirthValues (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (_run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k) : Prop where
  accepted : sourceRejections (R.code src).base.params (R.code src).base.source (R.typing src) = []
  permitted : (R.views src g.point).permits (R.judges src) = true
  installed : Launch.Installed (ms j) (ms (j+1)) g.origin true es (Launch.copies cs) (ms j).store
  child : (ms (j+1)).strand? y = some (Launch.childStrand st.id g.origin cs st.reach
    (((ms j).counts g.origin).started + k.index) (es[k.index]'L.index))
  source : ∃ call, SourceMember (R.code src) g es k.index L.index call
  statement : ∀ s, (R.code src).siteAt g.point = some s → s.form = .run →
    ∃ f pos, (R.code src).base.source.fn? s.fn = some f ∧ s.positions[k.index]? = some pos ∧
      siteMember (R.code src).base.params (R.code src).base.source s f g.point.inside g.act
        g.point.refs pos = .ok (es[k.index]'L.index)
  iteration : ∀ s, (R.code src).siteAt g.point = some s → s.form ≠ .run →
    ∃ f pi lo hi refs inside,
      (R.code src).base.source.fn? s.fn = some f ∧ posInfo f s.first = some pi ∧
      g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
      (ms (j+1)).store.root? (.binding (y,0) (loopBinder pi.stmt s.first)) =
        some (.owned (.int 64 false (lo + k.index))) ∧
      lo ≤ lo + k.index ∧ lo + k.index < hi ∧ 0 ≤ lo + k.index ∧ lo + k.index < 2 ^ 64
  reference : ∀ x v prior rest, g.point.refs = prior ++ (x,v)::rest → x ∉ rest.map Prod.fst →
    ∀ c a place, Uses w src (es[k.index]'L.index).1 c a place x →
      ∃ root i ts, v.targets = some ts ∧
        Provenance w src (R.started src start received) env ms j st g x v root i ts ∧
        Selected root ts v.support i (ms (j+1)).trace ∧
        (ms (j+1)).store.root? (.binding (y,0) x) = some v ∧
        ∃ d, Selected (.binding (y,0) x) ts v.support d (ms (j+1)).trace

theorem launchValues {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {permits : HostPermits} (w : Witness R) (accepted : R.Accepts src)
    (base : R.TrustedBase permits src env start)
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (past : LaunchInputs w src start received run L) :
    BirthValues w src start received run L := by
  have reach := run.started (Nat.le_of_lt L.begins.lt)
  have ok := Launch.reachedValid reach
  obtain ⟨_, _, _, ready⟩ := L.running
  have left := Launch.takenExact ready L.choice L.begins.begins.step
  have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some ready.lookup)).1
    (List.getElem?_eq_getElem L.index)
  refine ⟨sourceJudged accepted, permittedLaunches_started (received := received) base.choice
    _ _ _ _ _ _ reach L.site L.choice, L.installed, ?_, sourceMemberAt L.site L.index, fun _ site form => runAt L site form, ?_, ?_⟩
  · exact (congrArg (ms (j+1)).strand? L.id).trans child
  · intro s site form
    obtain ⟨header, f, pi, fn, info, plain, distinct⟩ := past.loop s site form
    obtain ⟨lo, hi, refs, inside, saved, low, high⟩ := header.saved
    exact ⟨f, pi, lo, hi, refs, inside, fn, info, saved,
      installedIteration L site fn info form saved low high plain distinct⟩
  · intro x v prior rest saved last c a place use
    obtain ⟨root, i, ts, origin⟩ := past.origins x v prior rest saved last c a place use
    exact ⟨root, i, ts, origin.targets, savedSelection L past.prep origin saved last⟩

#print axioms launchValues

end Kernel.MemberEntry
