import Whitefoot.DescribeProof.CallPath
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

open DescribeProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-! ## From the call to the callee's end -/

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
      ∀ y, atEnd.strand? s = some y →
          (∀ p ∈ ts ++ v.support.places, KeptRoot s y.holding k.act p.root) ∧
          WaysKept.HeadsKept store atEnd.store v := by
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready h free (newest_reached (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior)))) now,
      Others.read_ready h free reach₀ row.ready, eq]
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
  exact ⟨kept.1, kept.2, counted, fits, Returns.copy_heads begun
    (h.tails cb (List.mem_of_getElem? body)) path ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ given ht kept.2⟩

end ClauseReads
end Kernel
