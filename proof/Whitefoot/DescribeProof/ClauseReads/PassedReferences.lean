import Whitefoot.ConcurrencyProof.SourceJoins
import Whitefoot.DescribeProof.CallPath
import Whitefoot.DescribeProof.Others
import Whitefoot.EntryReturnStatements
import Whitefoot.OwnProofs.PassedFits

/-!
# The references a call passed, where its callee ends (part L8)

A call's return reads the references the call passed at their entry bindings, in
the machine in which the callee ended (`CalleeEnds`). `passed_to_end` says that
such a binding is of the activation the call began and is still valid there,
and that what it selects is of its parameter's type there and where the calling
row ended, from what chapter 7 gives over the call (`CallWrites.passed_kept`,
`CallWrites.passed_fits`) at the machines of the execution
(`DescribeProof.callee_path`).

A frame is read in the activation its point saves, which only a member of an
overlap site has. Chapter 7's relation of the code to the bodies admits no row
that launches a site (`row_inOrder`), so no point of an execution within it
saves one (`points_plain`), and each frame is read in its own activation.
-/

namespace Kernel

namespace ClauseReads

open DescribeProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-! ## No member runs -/

/-- No row an execution runs launches an overlap site, where the code realizes
chapter 7's bodies: no control of a node is a launch (`controlMatches`). -/
theorem row_inOrder (h : OwnershipPremises w src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {s : StrandId}
    {st : Strand SourcePt} {f : Frame SourcePt} {store : Store} {evs : List RowEvent}
    {ms : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (run : RunningFrame (R.started src start received) env m s st f) :
    execRow st.reach (Code.rowAt (R.started src start received) f.point f.act) m.store [] ≠
      .ok store evs (.overlap ms cells next) := by
  intro row
  obtain ⟨fn, j, _, real, _⟩ := (h.realizes free).2.2.2.2.1 m s st f run
  rw [row] at real
  unfold stepRealizes stepRealizesAt at real
  split at real
  · cases real
  · try dsimp only at real
    simp only [stepActs, Bool.and_eq_true] at real
    exact absurd real.1.1.2 Bool.false_ne_true

/-- No frame of an execution is at a point of a member. -/
theorem points_plain (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) :
    m.SettledIn fun pt : SourcePt => pt.caller = none := by
  refine SourceStops.settled_of_run (c := R.started src start received) (env := env) ?_ ?_ reach
  · show (R.code src).base.source.entryPt.caller = none
    unfold Source.entryPt
    split
    · exact RowReasons.entryWith_caller _
    · rfl
  · intro m s st f store evs ctl run plain row
    have settle := siteCode_rowsSettle (c := R.started src start received) h.accepts.contexts h.contexts.sites
      (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once
    have good : (R.code src).Good f.point := by
      obtain ⟨reach, _, found, _, _, _, frames⟩ := run
      exact (SourceStops.settled settle reach st (List.mem_of_find?_eq_some found)).1 f
        (by rw [frames]; exact List.mem_cons_self)
    have here : execRow st.reach ((R.code src).rowAt f.point f.act) m.store [] = .ok store evs ctl := row
    cases site : (R.code src).siteAt f.point with
    | none =>
      simp only [SiteCode.rowAt, site] at here
      exact (RowReasons.sourceRowWith_ends (G := fun pt : SourcePt => pt.caller = none) (mk := fun q _ => q)
        h.rows.texts (fun _ _ none_ => none_) posInfo plain
        (SourceJoins.rows_stand (c := R.code src) h.accepts.contexts h.rows.texts h.rows.once good plain) f.act).exec here
    | some s0 =>
      simp only [SiteCode.rowAt, site, plain] at here
      rcases siteRow_launches (R.code src).base.params (R.code src).base.source s0 f.act with
        ⟨why, stop⟩ | ⟨_, ms, next, _, _, launch⟩
      · rw [stop] at here
        cases here
      · rw [launch] at here
        cases here
        exact (row_inOrder h.ownership free run row).elim

/-- A frame that executes a row next is read in its own activation. -/
theorem ready_own (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) : f.readAct = f.act := by
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
  have plain : f.point.caller = none :=
    (points_plain h free reach st (List.mem_of_find?_eq_some found)).1 f (by rw [frames]; exact List.mem_cons_self)
  show f.point.caller.getD f.act = f.act
  rw [plain]
  rfl

/-! ## From the call to the callee's end -/

/-- The caller can still read the targets of an entry copy at the end
of the body. In particular a target cannot be a callee-local binding. -/
private theorem passed_roots {C P Ty : Type} [Code C P] [DecidableEq Ty] {real : Realized C P Ty}
    {call : CallWrites.Ongoing real} {first n : Machine P} {before store : Store}
    {args : List (String × Held)} {evs : List RowEvent} {ctl : Control P} {st : Strand P} {f : Frame P}
    (begun : CallWrites.Begun call first before args)
    (path : ReachesAbove real.code real.env call.call.strand call.call.depth first n)
    (reach : real.Reached n) (run : RunningFrame real.code real.env n call.call.strand st f)
    (ran : real.result n st f = .ok store evs ctl)
    {x : String} {v : Held} {ts : List Place} (given : (entryName x, v) ∈ args) (ht : v.targets = some ts) :
    ∀ under, (n.afterRow call.call.strand store evs).strand? call.call.strand = some under →
      ∀ q ∈ ts, KeptRoot call.call.strand under.holding call.call.act q.root := by
  obtain ⟨_, _, ready, act⟩ := begun.running
  have old := (begun.under.passed_old begun.reached ready act (begun.root given) ht).1
  have last := (begun.under.through begun.reached path reach run ran).1
  intro under found q hq
  rw [ExitOthers.afterRow_strand?] at found
  refine ⟨CallWrites.kept_readable last reach run.2.1 found (.inl (old q hq)), ?_⟩
  intro y eq
  have older := old q hq
  rw [eq] at older
  exact CallWrites.Ongoing.young (w := call) (a := call.call.act) (x := y) (Nat.le_refl _) older

/-- **A reference a call passed is valid where the callee ended**, at the entry
binding of the activation the call began, and selects values of its parameter's
type there and in the store the calling row left, where EFF-5 held what the callee's
other arguments write apart from the place a contract reads through it
(`CallWrites.ReadApart`). -/
theorem passed_to_end (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) {fn j callee : Nat} {b cb : Body R.BodyTy}
    {node : Node R.BodyTy} {e : Ev R.BodyTy} {writes : List (RPlace R.BodyTy)}
    (point : w.nodeOf g.point = some (fn, j)) (caller : (R.bodies src)[fn]? = some b)
    (atNode : b.nodes[j]? = some node) (last : node.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : (R.bodies src)[callee]? = some cb) {i : Nat} {x : String}
    {t : R.BodyTy} {v : Held} {ts : List Place} (param : cb.params[i + callOffset e]? = some (x, t, .ref))
    (given : (entryName x, v) ∈ passed) (ht : v.targets = some ts)
    (read : ∀ a, (w.realized src env start received).stateAt fn j = some a →
      CallWrites.ReadApart (ctxAt (R.cells src) (R.answers src fn) b j)
        (stateBeforeLast (ctxAt (R.cells src) (R.answers src fn) b j) a node.evs) cb (CallAccess.callActuals e)
        (callOffset e) i) :
    (∃ i, lastBind atEnd.trace (.binding k.act (entryName x)) = some (i, ts, v.support)) ∧
      refValid atEnd.trace (.binding k.act (entryName x)) = true ∧ v.counted ∧
      CallWrites.FitsAcross (R.cells src) store atEnd.store dests t v ts ∧
      ∀ y, atEnd.strand? s = some y → ∀ p ∈ ts, KeptRoot s y.holding k.act p.root := by
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [ready_own h free (newest_reached (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior)))) now,
      ready_own h free reach₀ row.ready, eq]
  obtain ⟨n₁, step, path⟩ := callee_path ex row returns after frames waits same
  obtain ⟨owned₀, run₀⟩ := Others.owned_reached h free reach₀
  have owned₁ := (Others.owned_reached h free (reach₀.tail (s := .strand s) step)).1
  have ownedₙ := (Others.owned_reached h free reachₙ).1
  have from_ : (w.realized src env start received).StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.2.2.2.2⟩
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans foundₙ)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  have began := CallWrites.callee_act from_ pending mode stack row.row point caller atNode last called path ownedₙ
    returns.running frames waits
  have kept := CallWrites.passed_kept from_ pending mode stack row.row point caller atNode last called body
    (h.tails cb (List.mem_of_getElem? body)) path ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ param given ht read
  obtain ⟨⟨r, bound⟩, fits⟩ := CallWrites.passed_fits from_ pending mode stack row.row point caller atNode last called
    body (h.tails cb (List.mem_of_getElem? body)) path ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ began param given ht read
  have counted := h.ownership.counted free n₁ (reach₀.tail (s := .strand s) step) ⟨r, []⟩ v
    ((Store.get?_root _ _).trans bound)
  rw [began, Machine.afterRow_store]
  obtain ⟨_, begun, _⟩ := CallWrites.call_checked from_ pending mode stack row.row point caller atNode last called body
  exact ⟨kept.1, kept.2, counted, fits, passed_roots begun path ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ given ht⟩

end ClauseReads
end Kernel
