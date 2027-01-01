module

public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
public import Whitefoot.OwnProofs.WrittenFits
public import Whitefoot.DescribeProof.ClauseReads.WrittenChain
public import Whitefoot.DescribeProof.Returns.CallerRoots

/-!
# The arguments a call writes through, at its end

Chapter 8 lists what a call writes by the callee's row (`rowWrites`). The same
row in chapter 7 names the parameter (`writesParam`), so what the call passed
for it holds values of its type at the callee's end (`written_chain`), and the
values above it keep their shape (`ReadyArgs.written_shape`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open ClauseReads

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- The parameter a write of a function's row goes through in chapter 8 is one its
body writes through in chapter 7. Any node of the body shows it. -/
theorem row_written (h : StaticPremises w permits src env start received) {fa j : Nat} {cb : Body R.BodyTy}
    (body : (R.bodies src)[fa]? = some cb) {node : Node R.BodyTy} (atNode : cb.nodes[j]? = some node) :
    letI := R.bodyTypes src
    ∀ boundary, boundaryOf (R.functions src) (w.views.name fa) = some boundary →
      ∀ {name : String} {sig : EntrySig (R.setting src)} {tyOf : R.BodyTy → (R.setting src).Ty},
        CallViewsAgree name sig tyOf boundary →
      ∀ {x : String} {region : RowRegion}, (x, region) ∈ (R.setting src).rowWrites name →
        cb.writesParam x = true := by
  letI := R.bodyTypes src
  intro boundary of_name name sig tyOf agree x region writes
  obtain ⟨_, listed, _⟩ := regionsWritten_left (Bool.and_eq_true_iff.mp agree.regions).2 writes
  obtain ⟨e₉, inRow, eq⟩ := List.mem_map.mp listed
  obtain ⟨inRow, cat⟩ := List.mem_filter.mp inRow
  have cat : (e₉.cat == .writes) = true := cat
  obtain ⟨rfl, _⟩ := Prod.mk.inj eq
  obtain ⟨g₉, hg, rfl⟩ := Option.map_eq_some_iff.mp of_name
  have here := (Bool.and_eq_true_iff.mp (ViewsProof.functionsAll_at
    (ViewsProof.clauses h.ownership.views.agree.program).rows body hg)).1
  have rows := List.all_eq_true.mp here _ (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atNode).1)
  unfold OverlapAt.sameRow at rows
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp rows).1 e₉ inRow
  obtain ⟨e₇, he, entry⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp one).1
  unfold OverlapAt.sameEntry at entry
  simp only [Bool.and_eq_true] at entry
  obtain ⟨⟨cats, named⟩, _⟩ := entry
  rw [cat] at cats
  exact List.any_eq_true.mpr ⟨e₇, he, Bool.and_eq_true_iff.mpr ⟨named, beq_iff_eq.mp cats⟩⟩

/-- Each target of a selection of a parameter's type is the place of a part. -/
theorem selection_address {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {store : Store} {rt : Root → Option Ty} {t : Ty}
    {v : Held} {ts : List Place} {z : Sel} (targets : v.targets = some ts) (sel : v.sel? = some z)
    (typed : RowEdit.selectionTyped tc store rt t z = true) :
    ∀ p ∈ ts, (RowEdit.addressTy tc store rt p).isSome = true := by
  cases v with
  | owned => cases targets
  | ref q ks =>
    obtain rfl : Sel.one q = z := Option.some.inj sel
    obtain rfl : [q] = ts := Option.some.inj targets
    intro p hp
    obtain rfl := List.mem_singleton.1 hp
    have type : RowEdit.addressTy tc store rt p = some t := eq_of_beq typed
    rw [type]
    rfl
  | range base es ks =>
    obtain rfl : Sel.elems base es = z := Option.some.inj sel
    obtain rfl : es = ts := Option.some.inj targets
    intro p hp
    obtain ⟨_, _, _, _, _, _, types⟩ := RowEdit.range_types typed
    rw [types p hp]
    rfl

/-- What an argument selects is of its parameter's referent type at the call and at
the callee's end, where the callee's row writes through the parameter, and lies
apart from the destinations the call left empty. The values above it have the same
shape at both. The argument is located in the calling frames at the call, and each
place it selects is one of a part there. -/
theorem written_passed (h : DescribePremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    {k : Frame SourcePt} {rs : List Owned}
    {atEnd : Machine SourcePt} (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) {x : String}
    {region : RowRegion} (writes : (x, region) ∈ (R.setting src).rowWrites info.callee) {ty : (R.setting src).Ty}
    (param : (x, ty) ∈ info.ctx.params) {rty : (R.setting src).Ty} (referent : (R.setting src).referent ty = some rty)
    {v : Held} (given : (x, v) ∈ passed) :
    v.counted ∧ ∃ t ts, R.ownType src rty = some t ∧ v.targets = some ts ∧
      CallWrites.FitsAcross (R.cells src) store atEnd.store dests t v ts ∧
      ReferenceAt (R.cells src) store ((w.realized src env start received).run.rootTy strand.frames store) t v ∧
      (∀ p ∈ ts, ∀ z : Place, z.covers p = true → p.covers z = false →
        (atEnd.store.get? z).map Held.shape = (store.get? z).map Held.shape) ∧
      ∀ p ∈ ts, (RowEdit.addressTy (R.cells src) store ((w.realized src env start received).run.rootTy strand.frames store)
        p).isSome = true := by
  letI := R.bodyTypes src
  obtain ⟨under, n, later, below, callers, returns, afterRow, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready (h.lands free (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior)))) now,
      Others.read_ready (h.runsAt free reach₀).toLandsAt row.ready, eq]
  obtain ⟨n₁, step, path, segment⟩ := callee_segment ex row returns afterRow frames waits same
  obtain ⟨owned₀, run₀⟩ := (h.runsAt free reach₀).owned
  have owned₁ := (h.runsAt free (reach₀.tail (s := .strand s) step)).source
  have ownedₙ := (h.runsAt free reachₙ).source
  have from_ : (w.realized src env start received).run.StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.edge owned₀.2.2.1 (src := .strand s) step, step⟩
  obtain ⟨live, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans foundₙ)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  have running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env made s
      strand g := ⟨reach₀, live, row.running, pending, mode, rest, stack⟩
  have runₙ : RunningFrame (w.realized src env start received).code (w.realized src env start received).env n s
      under k := ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩
  obtain ⟨fn, j, b, node, e, fa, ws, cb, boundary, at_, caller, atNode, last, called, enter, callee, ⟨_, bound⟩,
    of_name, params, _⟩ := call_sides h.static owned₀ run₀ running stack row.row
  have runsAbove := (Realized.run_passesAbove (R := w.realized src env start received)).mpr path
  obtain ⟨_, begun, checked, clear, _⟩ := CallWrites.call_checked_with_destinations from_ owned₁ pending mode stack
    row.row at_ caller atNode last called callee
  obtain ⟨number, le, current⟩ := begun.under.along owned₁.2.2.1 runsAbove ownedₙ
  obtain ⟨lastAct, lastStack, i, inside⟩ := waiting_top current ownedₙ runₙ
    ⟨below, callers, frames, { g with point := resume }, List.mem_cons_self, waits⟩
  -- The function the symbolic code declares, and its boundary.
  have readyAt : g.point.caller = none := Others.ready_plain (h.runsAt free reach₀) row.ready
  obtain ⟨calledName, enters, _⟩ := EntryCalls.row_begins h.accepts h.reads readyAt state
    (EntryRows.source_begins (ph := 0) readyAt (by exact fun no => no) row.row)
  have viewed : w.views.name fa = calledName := CalleeNames.entry_name h.callees h.declarations enter enters
  obtain ⟨f, hf, begins, named⟩ := CalleeNames.source_of_node h enter enters
  have name : f.name = w.views.name fa := named.trans viewed.symm
  have point : entry.fn = f.name := by rw [begins]; exact (Formed.entry_point f).1
  have callee_name : info.callee = f.name :=
    (h.callees.calls g.point fn j b node e fa ws at_ caller atNode last called q before info after into).trans
      name.symm
  have of_f : boundaryOf (R.functions src) f.name = some boundary := by
    rw [name]
    exact of_name
  obtain ⟨_, _, agree, _, _, _, a, _, _, _, inBody, own⟩ :=
    param_view h.static code hf point enter callee bound.distinct into callee_name param referent boundary of_f params
  rw [callee_name] at writes
  have written : cb.writesParam x = true := by
    obtain ⟨_, _, _, _, _, _, place⟩ := SharesKept.at_of ownedₙ (Realized.run_running.mpr runₙ) resₙ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (inside.symm.trans place.point))
    obtain rfl := Option.some.inj (callee.symm.trans place.body)
    exact row_written h.static callee place.atNode boundary of_name agree writes
  obtain ⟨v', one, two, refers'⟩ := entry_pair bound.names bound.copies inBody
  obtain rfl : v = v' := Option.some.inj ((bound.lookup given).symm.trans (bound.lookup one))
  obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.1 refers'
  have counted := h.ownership.counted free n₁ (reach₀.tail (s := .strand s) step) ⟨_, []⟩ v
    ((Store.get?_root _ _).trans (begun.root given))
  rw [Machine.afterRow_store]
  have endEx := execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior))
  have fits := written_chain (h.runsAt free reachₙ) endEx segment begun.ready checked runₙ lastStack resₙ rfl
    x a.type inBody written v two
  obtain ⟨value, ranged⟩ := checked.values.reference x a.type inBody v one
  refine ⟨counted, a.type, ts, own, targets, ⟨clear _ _ inBody v ts two targets,
    ⟨.binding g.act x, checked.whole _ two _⟩, value.fits ranged, fits⟩, value, ?_, ?_⟩
  rotate_left
  · have res : (w.realized src env start received).run.result made strand g =
        .ok store events (.call entry passed dests resume) := row.row
    obtain ⟨_, _, _, _, _, _, place⟩ := SharesKept.at_of_outside owned₀ (Realized.run_running.mpr running) res
    obtain ⟨_, fa', cb', _, _, enter', callee', _, _, _, refs⟩ := rowCallArguments
      (SharesKept.contextOf owned₀ run₀ (Realized.run_running.mpr running) stack res place) rfl
    obtain rfl : fa' = fa := (Prod.mk.inj (Option.some.inj (Eq.trans (Eq.symm enter') enter))).1
    obtain rfl : cb' = cb := Option.some.inj (Eq.trans (Eq.symm callee') callee)
    obtain ⟨u, z, mem, _, sel, placed⟩ := refs x a.type inBody
    obtain rfl : u = v := Option.some.inj ((bound.lookup mem).symm.trans (bound.lookup given))
    have here : argPlaced (R.cells src) store ((w.realized src env start received).run.rootTy strand.frames store) _ x
      a.type z = true := placed
    exact selection_address targets sel (by simpa [argPlaced, written] using here)
  intro p hp z above strict
  have present : store.holds p = true := by
    obtain ⟨u, held⟩ := CallWrites.occupied_of value targets p hp
    unfold Store.holds
    rw [held]
    rfl
  exact begun.ready.written_shape checked runsAbove ownedₙ (Realized.run_running.mpr runₙ) resₙ rfl ⟨number, le, current, lastAct⟩
    two targets written hp present above strict

end Kernel.DescribeProof.Returns
