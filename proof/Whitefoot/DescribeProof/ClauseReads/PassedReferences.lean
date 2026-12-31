module

public import Whitefoot.DescribeProof.CallPath
public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.Returns.EntryCopies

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

@[expose] public section


namespace Kernel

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
private theorem live_drops {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (covered : StepStaysCovered)
    {prior : List (Machine SourcePt)}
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
    rcases step_frames (EntryRows.never_tails (h.earlier so.execution prior') covered (so.before _ prior'))
        (never_overlaps (h.earlier so.execution prior')) step y hy with ⟨x, hx, sameId, kept⟩ | ⟨_, _, _, _, empty, _⟩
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
  · intro st hs a owed
    cases frames : st.frames with
    | nil => rfl
    | cons f fs =>
      have quiet := live_drops h covered so k l sub st hs f (by rw [frames]; exact List.mem_cons_self)
      have mem : a ∈ FrameReach.drops st.pending := List.mem_filterMap.mpr ⟨.drop a, owed, rfl⟩
      rw [quiet] at mem
      cases mem

/-! ## From the call to the callee's end -/

/-- Follow the given return witness. Its row fixes the last store and
events, before control writes any results back into the caller. -/
theorem path_to_return {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    {under : Strand SourcePt} {n : Machine SourcePt} {later : List (Machine SourcePt)}
    {below : Frame SourcePt} {callers : List (Frame SourcePt)}
    (returns : FrameReturns R src prior s under n later k rs atEnd)
    (after : earlier.length < later.length) (frames : under.frames = k :: below :: callers)
    (waits : below.act = g.act) :
    ∃ first, (w.realized src env start received).StepFrom made s strand first ∧
      UpTo (R.started src start received) env m first ∧
      (w.realized src env start received).Reached first ∧
      CallWrites.DirectPath (R.started src start received) env s strand.frames.length first n ∧
      (w.realized src env start received).Reached n ∧
      RunningFrame (R.started src start received) env n s under k := by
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
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans foundₙ)
  have runsₙ := h.earlier ex returns.before
  have owned₁ : (w.realized src env start received).Reached n₁ := by
    rcases UpTo.of_path (reach₀.tail (s := .strand s) step)
        (CallScope.reaches_of_above (R := w.realized src env start received) path.above) with before | ⟨_, eq⟩
    · exact (runsₙ.toLandsAt.before before).source
    · exact eq ▸ runsₙ.source
  exact ⟨n₁, from_, at₁, owned₁, path, ownedₙ,
    reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩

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
<<<<<<< HEAD
  obtain ⟨n₁, from_, at₁, owned₁, path, ownedₙ, runₙ⟩ :=
    path_to_return h ex direct row returns after frames waits
=======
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
    (path.reaches.trans
      (reaches_newest ex (returns.before.trans (List.suffix_cons m prior))))
  have from_ : (w.realized src env start received).run.StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, (h.landed.upTo at₁).edge reach₀ (src := .strand s) step, step⟩
>>>>>>> de7dcff8b2
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  have running := (Realized.run_running (R := w.realized src env start received)
    (m := n) (s := s) (st := under) (f := k)).mpr
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩
  have directPath := path
  have path := CallWrites.DirectPath.onRun (w.realized src env start received) path
  have began := CallWrites.callee_act from_ pending mode stack row.row point caller atNode last called path ownedₙ
    returns.running frames waits
  have kept := CallWrites.passed_kept from_ pending mode stack row.row point caller atNode last called body
<<<<<<< HEAD
    path ownedₙ
    runₙ resₙ param given ht read
  obtain ⟨⟨r, bound⟩, fits⟩ := CallWrites.passed_fits from_ pending mode stack row.row point caller atNode last called
    body path ownedₙ
    runₙ resₙ began param given ht read
  have counted := h.counted n₁ at₁ ⟨r, []⟩ v
    ((Store.get?_root _ _).trans bound)
  rw [began, Machine.afterRow_store]
  obtain ⟨_, begun, _⟩ := CallWrites.call_checked from_ owned₁ pending mode stack row.row point caller atNode last called
    body
  exact ⟨kept.1, kept.2, counted, fits, Returns.copy_heads begun path ownedₙ
    runₙ resₙ given ht kept.2⟩
=======
    path ownedₙ running resₙ param given ht read
  obtain ⟨⟨r, bound⟩, fits⟩ := CallWrites.passed_fits from_ pending mode stack row.row point caller atNode last called
    body path ownedₙ
    running resₙ began param given ht read
  have counted := h.counted n₁ at₁ ⟨r, []⟩ v
    ((Store.get?_root _ _).trans bound)
  have runsₙ := h.earlier ex returns.before
  have owned₁ : (w.realized src env start received).run.Reached n₁ := by
    rcases UpTo.of_path (reach₀.tail (s := .strand s) step)
        directPath.reaches with before | ⟨_, eq⟩
    · exact (runsₙ.toLandsAt.before before).source
    · exact eq ▸ runsₙ.source
  rw [began, Machine.afterRow_store]
  obtain ⟨_, begun, _⟩ := CallWrites.call_checked from_ owned₁ pending mode stack row.row point caller atNode last called
    body
  exact ⟨kept.1, kept.2, counted, fits, Returns.copy_heads begun directPath ownedₙ
    ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩ resₙ given ht kept.2⟩
>>>>>>> de7dcff8b2

end ClauseReads
end Kernel
