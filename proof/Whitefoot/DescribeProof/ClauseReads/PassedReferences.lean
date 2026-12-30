import Whitefoot.DescribeProof.ClauseReads.WrittenChain
import Whitefoot.DescribeProof.Returns.CallerRoots
import Whitefoot.DescribeProof.CallPath
import Whitefoot.DescribeProof.EntryRows
import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeProof.Returns.EntryCopies

/-!
# The references a call passed, where its callee ends (part L8)

A call's return reads the references the call passed at their entry bindings, in
the machine in which the callee ended (`CalleeEnds`). `passed_to_end` says that
such a binding is of the activation the call began and is still valid there,
and that what it selects is of its parameter's type there and where the calling
row ended, from what chapter 7 gives over the call (`CallWrites.passed_kept`,
`CallWrites.passed_fits`) at the machines of the execution
(`DescribeProof.callee_path`).

A frame ready to execute a row is read in its own activation
(`Others.read_ready`). This identifies the caller across the call.
-/

namespace Kernel

namespace ClauseReads

open DescribeProof ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- The symbolic code rules out a self-tail row at each described machine.
This restricts the execution used by the return proofs, leaving chapter 7's
ownership relation free to realize self-tail calls. -/
theorem direct_before {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (covered : StepStaysCovered)
    {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior) :
    ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k := by
  intro k l sub
  constructor
  · intro s st f store evs entry args rel run res
    obtain ⟨callers, frames⟩ := run.2.2.2.2.2
    exact EntryRows.never_tails (h.earlier so.execution sub) covered (so.before _ sub) (s := s) (st0 := st) (f := f)
      (callers := callers) (store := store) (events := evs) (entry := entry) (args := args) (rel := rel)
      ⟨ready_of_running run, run.2.2.1, frames, res⟩

/-! ## From the call to the callee's end -/

/-- A waiting caller can read the selection it actually passed, including
when the returning frame has different bindings. The entry machine is the
immediate successor of the argument row in this execution. -/
theorem passed_selection {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId}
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
    let a := (g.origin, (made.counts g.origin).acts)
    ∃ n₁ f, (n₁ :: made :: earlier) <:+ prior ∧ Ready n₁ s f ∧ f.act = a ∧
      n₁.store.root? (.binding a (entryName x)) = some v ∧ v.counted ∧
      CallWrites.ContractSelection n₁.trace atEnd.trace (.binding a (entryName x)) ts v.support ∧
      CallWrites.FitsAcross (R.cells src) store atEnd.store dests t v ts ∧
      ∀ y, atEnd.strand? s = some y →
        (∀ q ∈ ts ++ v.support.places, KeptRoot s y.holding k.act q.root) ∧
        WaysKept.HeadsKept store atEnd.store v := by
  intro a
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  have runs₀ := h.earlier ex row.before
  have reach₀ := runs₀.reaches
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready (h.earlier ex there).toLandsAt now,
      Others.read_ready runs₀.toLandsAt row.ready, eq]
  obtain ⟨n₁, step, path, segment⟩ := callee_segment ex row returns after frames waits same
  obtain ⟨owned₀, run₀⟩ := runs₀.owned
  have ownedₙ := (h.earlier ex returns.before).source
  have before := segment.starts.trans returns.before
  have owned₁ := (h.earlier ex before).source
  have from_ : (w.realized src env start received).StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.edge reach₀ (src := .strand s) step⟩
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  have sameStrand := Option.some.inj (returns.running.symm.trans foundₙ)
  subst stₙ
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  obtain ⟨_, begun, checked, clear⟩ := CallWrites.call_checked from_ owned₁ pending mode stack row.row point caller
    atNode last called body
  obtain ⟨_, f, running, act₁⟩ := begun.running
  have bound : n₁.store.root? (.binding a (entryName x)) = some v := begun.root given
  have safe := (clear param given ht read).2
  have at₁ : UpTo (R.started src start received) env m n₁ :=
    .of_path owned₁.2.2.1 (reaches_newest ex (before.trans (List.suffix_cons _ _)))
  have runₙ : RunningFrame (R.started src start received) env n s under k :=
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩
  have selection := begun.ready.selection path ownedₙ runₙ resₙ given ht
    (fun c hc => (safe c hc).1) (fun c hc => (safe c hc).2)
  obtain ⟨number, le, current⟩ := begun.under.along owned₁.2.2.1 path ownedₙ
  obtain ⟨lastAct, lastStack, _⟩ := Returns.waiting_top current ownedₙ runₙ
    ⟨below, callers, frames, { g with point := resume }, List.mem_cons_self, waits⟩
  have endEx := execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior))
  have endsFit := written_chain (h.earlier ex returns.before) endEx segment begun.ready checked runₙ lastStack resₙ rfl
  have fits := begun.ready.fits_of_written checked path ownedₙ runₙ resₙ rfl
    ⟨number, le, current, lastAct⟩ (List.mem_of_getElem? param) given ht endsFit (fun c hc => (safe c hc).1)
  rw [Machine.afterRow_store]
  exact ⟨n₁, f, before, ready_of_running running, act₁, bound,
    h.counted n₁ at₁ ⟨.binding a (entryName x), []⟩ v ((Store.get?_root _ _).trans bound),
    selection, ⟨(clear param given ht read).1, ⟨.binding g.act x, checked.whole _ given _⟩, fits.1, fits.2⟩,
    Returns.copy_heads (st := under) (f := k) begun path ownedₙ
      ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ given ht selection⟩

/-- **A reference a call passed is valid where the callee ended**, at the entry
binding of the activation the call began, and selects values of its parameter's
type there and in the store the calling row left, where EFF-5 held what the callee's
other arguments write apart from the place a contract reads through it
(`CallWrites.ReadApart`). -/
theorem passed_to_end {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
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
      ∀ y, atEnd.strand? s = some y →
          (∀ p ∈ ts ++ v.support.places, KeptRoot s y.holding k.act p.root) ∧
          WaysKept.HeadsKept store atEnd.store v := by
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  have runs₀ := h.earlier ex row.before
  have reach₀ := runs₀.reaches
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready (h.earlier ex there).toLandsAt now,
      Others.read_ready runs₀.toLandsAt row.ready, eq]
  obtain ⟨n₁, step, path⟩ := callee_path ex direct row returns after frames waits same
  obtain ⟨owned₀, run₀⟩ := runs₀.owned
  have ownedₙ := (h.earlier ex returns.before).source
  have at₁ : UpTo (R.started src start received) env m n₁ := .of_path (reach₀.tail (s := .strand s) step)
    ((CallScope.reaches_of_above (R := w.realized src env start received) path.above).trans
      (reaches_newest ex (returns.before.trans (List.suffix_cons m prior))))
  have from_ : (w.realized src env start received).StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, (h.landed.upTo at₁).edge reach₀ (src := .strand s) step⟩
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  have sameStrand := Option.some.inj (returns.running.symm.trans foundₙ)
  subst stₙ
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  have began := CallWrites.callee_act from_ pending mode stack row.row point caller atNode last called path ownedₙ
    returns.running frames waits
  have kept := CallWrites.passed_kept from_ pending mode stack row.row point caller atNode last called body
    path ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ param given ht read
  obtain ⟨⟨r, bound⟩, fits⟩ := CallWrites.passed_fits from_ pending mode stack row.row point caller atNode last called
    body path ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ began param given ht read
  have counted := h.counted n₁ at₁ ⟨r, []⟩ v
    ((Store.get?_root _ _).trans bound)
  have runsₙ := h.earlier ex returns.before
  have owned₁ : (w.realized src env start received).Reached n₁ := by
    rcases UpTo.of_path (reach₀.tail (s := .strand s) step)
        (CallScope.reaches_of_above (R := w.realized src env start received) path.above) with before | ⟨_, eq⟩
    · exact (runsₙ.toLandsAt.before before).source
    · exact eq ▸ runsₙ.source
  rw [began, Machine.afterRow_store]
  obtain ⟨_, begun, _, clear⟩ := CallWrites.call_checked from_ owned₁ pending mode stack row.row point caller atNode last called
    body
  have safe := (clear param given ht read).2
  have selection := begun.ready.selection (st := under) (f := k) path.above ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ given ht
    (fun c hc => (safe c hc).1) (fun c hc => (safe c hc).2)
  have heads := Returns.copy_heads (st := under) (f := k) begun path.above ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ given ht selection
  rw [began] at heads
  exact ⟨kept.1, kept.2, counted, fits, heads⟩

end ClauseReads
end Kernel
