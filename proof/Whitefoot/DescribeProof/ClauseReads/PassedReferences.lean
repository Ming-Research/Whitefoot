import Whitefoot.DescribeProof.CallPath
import Whitefoot.DescribeProof.EntryRows
import Whitefoot.DescribeProof.Others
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

A frame ready to execute a row is read in its own activation
(`Others.read_ready`). This identifies the caller across the call.
-/

namespace Kernel

namespace CallWrites

variable {C P Ty : Type} [Code C P] {m n : Machine P}

theorem Direct.onRun (R : Realized C P Ty) (h : Direct R.code R.env m) : RunDirect R.run m :=
  ⟨fun _ _ _ _ _ _ _ _ run => h.rows (Realized.run_running.mp run), h.drops⟩

theorem DirectPath.onRun (R : Realized C P Ty) {s : StrandId} {d : Nat}
    (path : DirectPath R.code R.env s d m n) : RunDirectPath R.run s d m n := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src step deep direct _ ih => exact .step _ _ _ src step deep (direct.onRun R) ih

end CallWrites

namespace ClauseReads

open DescribeProof ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- A strand that runs rows and owes nothing executes its running frame's row
next. -/
theorem ready_of_running {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P}
    (run : RunningFrame c env m s st f) : Ready m s f := by
  obtain ⟨reach, live, found, pending, mode, rest, frames⟩ := run
  refine ⟨live, st, found, ?_, pending, mode, rest, frames⟩
  cases done : st.completed with
  | false => rfl
  | true =>
    have none_ := (FrameReach.struct_reaches reach).done st (List.mem_of_find?_eq_some found) done
    unfold FrameReach.owned FrameReach.keys at none_
    rw [frames] at none_
    simp at none_

/-- A live stack owes no activation end along a described execution. A
discard leaves no frame. A replacement would put a fresh activation on the
stack, whereas each frame kept by this step already had its activation. -/
private theorem live_drops (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior) :
    ∀ k l, (k :: l) <:+ prior → ∀ y ∈ k.strands, ∀ f ∈ y.frames, FrameReach.drops y.pending = [] := by
  intro k l
  induction l generalizing k with
  | nil =>
    intro sub y hy
    have startEq : k = Machine.start (R.started src start received) :=
      execution_suffix _ k [] so.execution (sub.trans (List.suffix_cons _ _))
    subst startEq
    have mem : y ∈ [({ id := [], frames := [StartState.frame (R.started src start received)] } :
        Strand SourcePt)] := hy
    obtain rfl := List.mem_singleton.mp mem
    exact fun _ _ => rfl
  | cons old l ih =>
    intro sub y hy f hf
    have ex := execution_suffix _ k (old :: l) so.execution (sub.trans (List.suffix_cons _ _))
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    have reach := newest_reached older
    have prior' := (List.suffix_cons k (old :: l)).trans sub
    rcases step_frames (EntryRows.never_tails h covered free older (so.before _ prior'))
        (never_overlaps h free old reach) step y hy with ⟨x, hx, sameId, kept⟩ | ⟨_, _, _, _, empty, _⟩
    · obtain ⟨g, hg, _⟩ := kept f hf
      have quiet := ih old prior' x hx g hg
      have look := strand?_of_nodup (strandIds_nodup reach) hx
      have now := strand?_of_nodup (strandIds_nodup (newest_reached ex)) hy
      rw [sameId] at now
      rcases FrameReach.record reach step look with same | ⟨X, _, _, _, found, moved⟩
      · obtain rfl : x = y := Option.some.inj (same.symm.trans now)
        exact quiet
      have eq : X = y := Option.some.inj (found.symm.trans now)
      subst X
      have turn := moved.turn
      clear moved
      cases turn with
      | same _ hd => exact hd.trans quiet
      | drop _ hd => rw [quiet] at hd; cases hd
      | push _ _ _ _ _ _ _ hp => rw [hp]; rfl
      | pop _ _ _ _ _ hp => rw [hp]; rfl
      | link _ _ _ _ hp => rw [hp]; rfl
      | joined _ _ hp => rw [hp]; rfl
      | discard _ _ _ empty =>
        have mem : FrameReach.key f ∈ FrameReach.keys y := List.mem_map.mpr ⟨_, hf, rfl⟩
        rw [empty] at mem
        cases mem
      | @tail a b A _ _ _ shape _ fresh =>
        have mem : (b, []) ∈ FrameReach.keys y := by rw [shape]; exact List.mem_cons_self
        obtain ⟨z, hz, eq⟩ := List.mem_map.mp mem
        obtain ⟨u, hu, act⟩ := kept z hz
        refine (fresh ((FrameReach.struct_reaches reach).allocated hx ?_)).elim
        exact List.mem_append_left _ (List.mem_map.mpr
          ⟨FrameReach.key u, List.mem_map.mpr ⟨u, hu, rfl⟩, act.trans (congrArg Prod.fst eq)⟩)
    · rw [empty]
      rfl

/-- The symbolic code rules out a self-tail row at each described machine.
This restricts the execution used by the return proofs, leaving chapter 7's
ownership relation free to realize self-tail calls. -/
theorem direct_before (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior) :
    ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k := by
  intro k l sub
  constructor
  · intro s st f store evs entry args rel run res
    obtain ⟨callers, frames⟩ := run.2.2.2.2.2
    have ex := execution_suffix _ k l so.execution (sub.trans (List.suffix_cons _ _))
    exact EntryRows.never_tails h covered free ex (so.before _ sub) (s := s) (st0 := st) (f := f)
      (callers := callers) (store := store) (events := evs) (entry := entry) (args := args) (rel := rel)
      ⟨ready_of_running run, run.2.2.1, frames, res⟩
  · intro st hs a owed
    cases frames : st.frames with
    | nil => rfl
    | cons f fs =>
      have quiet := live_drops h covered free so k l sub st hs f (by rw [frames]; exact List.mem_cons_self)
      have mem : a ∈ FrameReach.drops st.pending := List.mem_filterMap.mpr ⟨.drop a, owed, rfl⟩
      rw [quiet] at mem
      cases mem

/-! ## From the call to the callee's end -/

/-- **A reference a call passed is valid where the callee ended**, at the entry
binding of the activation the call began, and selects values of its parameter's
type there and in the store the calling row left, where EFF-5 held what the callee's
other arguments write apart from the place a contract reads through it
(`CallWrites.ReadApart`). -/
theorem passed_to_end (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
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
      CallWrites.FitsAcross (R.cells src) store atEnd.store dests t v ts := by
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready h free (newest_reached (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior)))) now,
      Others.read_ready h free reach₀ row.ready, eq]
  obtain ⟨n₁, step, path⟩ := callee_path ex direct row returns after frames waits same
  obtain ⟨owned₀, run₀⟩ := Others.owned_reached h free reach₀
  have owned₁ := (Others.owned_reached h free (reach₀.tail (s := .strand s) step)).1
  have ownedₙ := (Others.owned_reached h free reachₙ).1
  have from_ : (w.realized src env start received).run.StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.2.2.2.2, step⟩
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans foundₙ)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  have running := (Realized.run_running (R := w.realized src env start received)
    (m := n) (s := s) (st := under) (f := k)).mpr
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩
  have path := CallWrites.DirectPath.onRun (w.realized src env start received) path
  have began := CallWrites.callee_act from_ pending mode stack row.row point caller atNode last called path ownedₙ
    returns.running frames waits
  have kept := CallWrites.passed_kept from_ pending mode stack row.row point caller atNode last called body
    path ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ param given ht read
  obtain ⟨⟨r, bound⟩, fits⟩ := CallWrites.passed_fits from_ pending mode stack row.row point caller atNode last called
    body path ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ began param given ht read
  have counted := h.ownership.counted free n₁ (reach₀.tail (s := .strand s) step) ⟨r, []⟩ v
    ((Store.get?_root _ _).trans bound)
  rw [began, Machine.afterRow_store]
  exact ⟨kept.1, kept.2, counted, fits⟩

end ClauseReads
end Kernel
