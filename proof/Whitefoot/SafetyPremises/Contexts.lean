module

public import Whitefoot.CallProof.PrefixComparison
public import Whitefoot.ConcurrencyProof.MemberConsequences
public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.ConcurrencyProof.WaitCalls
public import Whitefoot.ConcurrencyProof.WordInputs
public import Whitefoot.SafetyPremises.Common
public import Whitefoot.CallProof.MemberFrozen
public import Whitefoot.SourceCopies

@[expose] public section


namespace Kernel

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

/-- Every path into the endpoint supplies only its strict predecessors.
The comparison uses their original views and denotations. -/
def MemberPast {Q T : Type} [DecidableEq T] (c : Started SiteCode) (env : Env) (J : Judges Q)
    (r : LaunchReading SourcePt Q T) (m : Machine SourcePt) : Prop :=
  ∃ D : CellDomain, PrefixInduction.Before c env (fun u =>
    (¬ Race u.trace ∧ HandlesInOrder u) ∧
    (u ≠ Machine.start c → PrefixRoom.Cut env u ∧
      MemberFacts c env.noExhaustion J (viewsAt c r.views u)
        (denotesAt c env (launchDenotes r) u) D u)) m

theorem MemberPast.compare {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env} {J : Judges Q}
    {r : LaunchReading SourcePt Q T} {m u v : Machine SourcePt} {src : StepSource}
    (past : MemberPast c env J r m) (match_ : MemberPrefixesMatch)
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) (ne : u ≠ Machine.start c)
    {y : StrandId} {k : MemberKey} {st : Strand SourcePt}
    (member : (y, k) ∈ u.members) (taken : k.taken = true)
    (look : u.strand? y = some st) (active : st.completed = false) :
    MemberComparison c env u y k st := by
  obtain ⟨_, earlier⟩ := past
  obtain ⟨cut, facts⟩ := (earlier u v src reach step rest).2 ne
  exact cut.compare match_ facts member taken look active

/-! ## Chapter 12 -/

/-- What `ChapterTwelveRaceFree` takes beside the trusted base, part by part
(`ContextParts.lean`, part L12). None of it says what a member's copy or a
reduced cell holds at a join, which `ContextPremises` adds.

- `own7`, `facts` and `apart`: what the judges separate, OWN-7's judgment
  separates at the launch (#762); there the cells are lawful, the answers true
  of the values the two members compute, and the references well formed
  (`LaunchFactsHold`: #762 for the state, #2088 and #1881 for its answers,
  #2118 for them at a launch in an execution that has already overlapped
  members, whose states need not cover it, #814 for the references, #1967 for
  the induction that gives them of each launching machine); and two places of
  different roots the state answers apart are apart as the calls reach them
  (`WidenedApartHolds`, #2018). `launchesSeparate` proves from the three that
  what the judges separate is apart.
- `spared`: no place a view writes is a word that says where a place of the
  view is, a `head`, `cap` or boundary, which no program writes [TYPE-2]
  (`WritesSpareWords`, #762). `launchWordsApart` proves from it and the three
  above that no member writes what another reads to find a place.
- `launchCells`: the binding denoted at the actual launch on each path
  (#762). The endpoint reading in `cells` alone cannot identify its store.
- `members`: local row, state and call inputs on paths to the endpoint
  (`CallProof.MemberLocals`). The section on remaining inputs in
  `S5-PREMISES/2204.md` and the updates in `2254.md` and `2307.md` list
  the providers and outstanding reader obligations. L4's `EffectCover` stops at the first taken launch,
  so #2118 owes what they take of chapter 7 after it.
- `places`: rows name places of their frames (#1921).
- `layered`: a frozen value a step uses by a borrow, with no read of its
  handle, is kept by a route whose holders the views around the step leave
  alone. Before the first launch that takes its permission no site is taken,
  so `places` alone gives it (#2288). #2118 owes it thereafter.
- `tellsWaits` and `callsWait`: members' views
  retain the waiting flags by index, and calls obey WAIT-1 with terminating
  host instances declared waiting (#2169). Together with acceptance and
  `RowPremises.texts` and the exit restriction from `permitted` these give waiting coverage (#1922).
- `creations`: what the one-word cells take (`WordOrigins.WordInputs`): the
  creation history, the types of the occupied roots, and what each call of a
  member receives and lets out through its declared boundary. From it
  `WordInputs.words` proves that word calls are told (`S5-PREMISES/2275.md`
  lists each part with its owner).
- `counted`: the count of handles on the store, which part L4 gives
  (`reached_of_realizes`) where the frames agree (#814), the rows keep handles
  and their types (#1225), the source says which functions wait (`WaitsFormed`,
  #762) and no literal of the bodies holds a handle (#762). L4 gives this count through
  the first taken launch and #2118 owes it thereafter. #827 proves the
  liveness of held objects from that count.
- `permitted`: the reader uses only sites with permission (#762), as
  `sitesPermitted_of_sitesOf` proves for the derived sites.
- `sites` and `views`: the reader's sites are of statements and counted loops
  of the source, none of which starts a context, and the view it gives of each
  has their members (#762). With them and `cells` the launches fit their views
  (`siteCode_launchesFit`), and no member's first frame makes a self-tail
  transfer (`firstFramesMakeNoTail`); and no join stands between two members of
  a run (`sitesFollow_of_formed`).
- `cells`: each access the views tell as one of an accumulated cell names the
  place the launch lists, read by `launchDenotes` (#762).
- `names`: no name of the source, and none of a parameter of an instance the
  reader gives of a function with no source body, is one the machine keeps for
  a member's copy of a cell, the source has none of the construct table's
  temporaries and none the symbolic code gives an opened state (`OpenName`),
  and the reader releases no copy's place (#762).
  With it, with `places`, by which the host supplies values, and with the
  names of the caller's bindings the trusted base gives (`StartTyped`), no step
  names a copy (`siteCode_copiesUnnamed`).

No premise here is of a reason of chapter 12's. In an accepted source contexts are
joined, joins have results and no statement starts a host function
(`siteCode_joinsDefined`); acceptance and the ownership premises give that
statements begin on live objects outside every other, name at most one that
may change more than once and hold no self-tail call, and that guards only read (`statementStops_never`,
`guardStops_never`). No execution gives another, where the reader's parameters
give none (`RowPremises.texts`, `siteCode_contextStops`) and no member waits
(`noMemberWaits`).

That every start passes only values is proved of the code itself
(`siteCode_startArgsAreValues`), so it is no premise. -/
structure ContextFacts : Prop where
  own7 : SeparatesAsOwn7 (R.code src) (R.judges src) (w.launchReading src)
  facts : LaunchFactsHold (R.started src start received) env (R.judges src) (w.launchReading src)
  apart : WidenedApartHolds (R.started src start received) env (R.judges src) (w.launchReading src)
  spared : WritesSpareWords (R.started src start received) env (w.launchReading src)
  launchCells : CallProof.CellsAtLaunch (R.started src start received) env (w.launchReading src)
  prior :
    ∀ ms p, RunTo (R.started src start received) env ms p →
      CallProof.MemberEndpoint (R.started src start received) env (R.judges src) (w.launchReading src) (ms p) →
      ∀ before last, CallProof.TraceCut (ms p) before last →
        MemberPast (R.started src start received) env (R.judges src) (w.launchReading src) (ms p)
  members : letI := R.bodyTypes src;
    ∀ ms p, RunTo (R.started src start received) env ms p →
      CallProof.MemberEndpoint (R.started src start received) env (R.judges src) (w.launchReading src) (ms p) →
      ∀ before last, CallProof.TraceCut (ms p) before last →
        MemberPrefixesMatch → MemberPast (R.started src start received) env (R.judges src) (w.launchReading src) (ms p) →
        CallProof.MemberLocals (R.functions src) (R.started src start received) env
          (w.realization src) (R.judges src) (w.launchReading src) ms p
  places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env
  layered : RoutesLayered (R.started src start received) env (R.views src)
    (CallProof.physical (R.started src start received) (R.views src) (launchDenotes (w.launchReading src)))
  tellsWaits : ViewsTellWaits (R.code src) (R.views src)
  callsWait : CallsDeclareWaits (R.code src).base.params (R.code src).base.source = true
  creations : WordOrigins.WordInputs (R.started src start received) env (R.judges src) (R.views src) (R.cells src)
  counted : HandlesAreCounted (P := SourcePt) (R.started src start received) env
  permitted : SitesPermitted (R.code src)
  sites : SitesFormed (R.code src)
  views : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src)
  cells : CellsStandForThemselves (R.started src start received) env (R.views src) (launchDenotes (w.launchReading src))
  names : ReaderNames (R.code src).base.params (R.code src).base.source

/-- Supply the earlier facts for this cut, including for callers that
only project the ordinary row. -/
theorem ContextFacts.locals {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed}
    (h : ContextFacts w src env start received) :
    letI := R.bodyTypes src
    ∀ ms p, RunTo (R.started src start received) env ms p →
      CallProof.MemberEndpoint (R.started src start received) env (R.judges src) (w.launchReading src) (ms p) →
      ∀ before last, CallProof.TraceCut (ms p) before last →
        CallProof.MemberLocals (R.functions src) (R.started src start received) env
          (w.realization src) (R.judges src) (w.launchReading src) ms p :=
  fun ms p run endpoint before last cut =>
    h.members ms p run endpoint before last cut memberPrefixesMatch (h.prior ms p run endpoint before last cut)

/-- `ContextFacts`, with the one premise of a reason of chapter 12's.

- `reduces`: at a site's join an operation finds a value in each member's
  copy (#2431) and in the reduced cell (#2118). A mark can leave copies
  unwritten. `ContextFacts.copyStops` gives the first from `ContextFacts`
  and the member's source writes, without this premise. -/
structure ContextPremises : Prop extends ContextFacts w src env start received where
  reduces : ReductionsAreDefined (P := SourcePt) (R.started src start received) env

end Kernel
