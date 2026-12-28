import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
import Whitefoot.DescribeProof.Returns.RootFits

/-!
# The arguments a call writes through, at its end

Chapter 8 lists what a call writes by the callee's row (`rowWrites`). The same
row in chapter 7 names the parameter (`writesParam`), so what the call passed
for it holds values of its type at the callee's end (`written_held`).
-/

namespace Kernel.DescribeProof.Returns

open ClauseReads

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- Each place an argument names holds a value of its type at the call and at the
callee's end, where the callee's row writes through the parameter, and lies
apart from the destinations the call left empty. -/
theorem written_passed (h : DescribePremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st) {k : Frame SourcePt} {rs : List Owned}
    {atEnd : Machine SourcePt} (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) {x : String}
    {region : RowRegion} (writes : (x, region) ∈ (R.setting src).rowWrites info.callee) {ty : (R.setting src).Ty}
    (param : (x, ty) ∈ info.ctx.params) {rty : (R.setting src).Ty} (referent : (R.setting src).referent ty = some rty)
    {v : Held} (given : (x, v) ∈ passed) {p : Place} (hp : p ∈ heldPlaces v) :
    letI := R.bodyTypes src
    (∃ A, typedAt (R.cells src) store ((w.realized src env start received).rootTy strand.frames store) A p = true ∧
      holdsFitExcept (R.cells src) store A p [] = true ∧ holdsFitExcept (R.cells src) atEnd.store A p [] = true) ∧
      ∀ d ∈ dests, store.get? d = none → d.overlaps p = false := by
  letI := R.bodyTypes src
  have refers : ((R.setting src).referent ty).isSome = true := by rw [referent]; rfl
  obtain ⟨under, n, later, below, callers, returns, afterRow, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready h free (newest_reached (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior)))) now,
      Others.read_ready h free reach₀ row.ready, eq]
  obtain ⟨n₁, step, path⟩ := callee_path ex direct row returns afterRow frames waits same
  obtain ⟨owned₀, run₀⟩ := Others.owned_reached h free reach₀
  have owned₁ := (Others.owned_reached h free (reach₀.tail (s := .strand s) step)).1
  have ownedₙ := (Others.owned_reached h free reachₙ).1
  have from_ : (w.realized src env start received).StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.2.2.2.2⟩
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
    of_name, params, _⟩ := call_sides h owned₀ run₀ running stack row.row
  have began := CallWrites.callee_act from_ pending mode stack row.row at_ caller atNode last called path ownedₙ
    returns.running frames waits
  -- The function the symbolic code declares, and its boundary.
  obtain ⟨f, hf, name, point⟩ := h.callees.functions entry fa 0 enter
  have callee_name : info.callee = f.name :=
    (h.callees.calls g.point fn j b node e fa ws at_ caller atNode last called q before info after into).trans
      name.symm
  obtain ⟨decl, declared, _, ctx⟩ := continuation_declared h.reads into
  rw [callee_name] at declared writes
  obtain ⟨tyOf, reading⟩ := h.callsRead
  have of_f : boundaryOf (R.functions src) f.name = some boundary := by
    rw [name]
    exact of_name
  obtain ⟨sig, entered, _, agreed⟩ := stateCallsAgree h.reads reading hf of_f
  have agree := agreed decl declared (entry_formed h.reads code hf entered)
  have inSig : (x, ty, ((R.setting src).referent ty).isSome) ∈ (decl.sig f.name).params := by
    rw [ctx] at param
    exact List.mem_map.2 ⟨_, param, rfl⟩
  obtain ⟨a, ha, aname⟩ : ∃ a ∈ boundary.params, a.name = x := by
    have mem : x ∈ boundary.params.map (·.name) := by
      rw [← agree.params]
      exact List.mem_map.2 ⟨_, inSig, rfl⟩
    exact List.mem_map.1 mem
  have amode : a.mode ≠ .owned := by
    have mode : ((R.setting src).referent ty).isSome = (a.mode != .owned) := agree.modes _ inSig a ha aname.symm
    rw [refers] at mode
    exact bne_iff_ne.1 mode.symm
  have inBody : (x, a.type, BindMode.ref) ∈ cb.params := by
    rw [params]
    exact List.mem_map.2 ⟨a, ha, by simp [aname, amode]⟩
  -- The entry of the row, in chapter 7's body.
  obtain ⟨steps, listed, _⟩ := regionsWritten_left (Bool.and_eq_true_iff.mp agree.regions).2 writes
  obtain ⟨e₉, inRow, eq⟩ := List.mem_map.mp listed
  obtain ⟨inRow, cat⟩ := List.mem_filter.mp inRow
  have cat : (e₉.cat == .writes) = true := cat
  obtain ⟨rfl, _⟩ := Prod.mk.inj eq
  obtain ⟨g₉, hg, rfl⟩ := Option.map_eq_some_iff.mp of_name
  have here := ViewsProof.functionsAll_at (ViewsProof.clauses h.ownership.views.agree.program).rows callee hg
  have written : cb.writesParam e₉.root = true := by
    obtain ⟨_, begun, _⟩ := CallWrites.call_checked_with_destinations from_ pending mode stack row.row at_ caller atNode
      last called callee
    obtain ⟨i, inside⟩ := begun.point path ownedₙ runₙ resₙ began
    obtain ⟨_, _, _, _, _, _, place⟩ := SharesKept.at_of ownedₙ runₙ resₙ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (inside.symm.trans place.point))
    obtain rfl := Option.some.inj (callee.symm.trans place.body)
    have rows := List.all_eq_true.mp here _ (List.mem_range.mpr (List.getElem?_eq_some_iff.mp place.atNode).1)
    unfold OverlapAt.sameRow at rows
    have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp rows).1 e₉ inRow
    obtain ⟨e₇, he, entry⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp one).1
    unfold OverlapAt.sameEntry at entry
    simp only [Bool.and_eq_true] at entry
    obtain ⟨⟨cats, named⟩, _⟩ := entry
    rw [cat] at cats
    exact List.any_eq_true.mpr ⟨e₇, he, Bool.and_eq_true_iff.mpr ⟨named, beq_iff_eq.mp cats⟩⟩
  obtain ⟨v', one, two, refers'⟩ := entry_pair bound.names bound.copies inBody
  obtain rfl : v = v' := Option.some.inj ((bound.lookup given).symm.trans (bound.lookup one))
  obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.1 refers'
  have mem : p ∈ ts := by
    cases v with
    | owned => cases targets
    | ref => cases targets; exact hp
    | range => cases targets; exact hp
  rw [Machine.afterRow_store]
  have fits := CallWrites.written_fits from_ pending mode stack row.row at_ caller atNode last called callee path ownedₙ
    runₙ resₙ began inBody two targets written
  exact ⟨CallWrites.written_held from_ pending mode stack row.row at_ caller atNode last called callee path ownedₙ runₙ
    resₙ began inBody two targets written mem, fun d hd gone => fits.taken d hd gone p mem⟩

end Kernel.DescribeProof.Returns
