import Whitefoot.OwnProofs.CaptureArrival
import Whitefoot.OwnProofs.CapturePrefix

/-! # Captures at the destination of a selected edge -/

namespace Kernel.CaptureArrival

variable {Ty : Type} [DecidableEq Ty]

/-- A frame can retain its previous assignment, with the actual selections
still located, or renew the assignment from the choices on a single edge.
Neither case asks that a comparison's answer already hold. -/
inductive FrameValues (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (j : Nat) (dest : AState Ty) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (old next : Valuation) : Prop where
  | kept
      (unchanged : next = old)
      (located : ∀ h ∈ dest.holders, h.invalid = none → h.name ∈ reboundAt b j →
        holderLocated tc old s rt act h = true)
  | renewed {incoming : AState Ty} {reads : List (Nat × Nat)}
      {chosen : Holder Ty → Option (RowSelection Ty)}
      (shape : CaptureFresh.sourceShape b = true)
      (compatible : CaptureFresh.compatible b j reads = true)
      (holders : Joins.Holders (fun _ => True) incoming.holders)
      (retained : Joins.Carries j (incoming.holders.map (Holder.atHeader j (reboundAt b j))) dest.holders)
      (choices : ∀ h ∈ incoming.holders, h.invalid = none →
        ∃ w, chosen h = some w ∧ w.Known tc old act s rt b h)
      (values : next = CaptureFresh.renew j (edgePick incoming chosen) reads old)

/-- On an ordinary join the incoming choices still describe the same
locations in the delivered store. The frame can keep its whole valuation. -/
theorem kept_at_join {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
    {j : Nat} {incoming dest : AState Ty} {s : Store} {rt : Root → Option Ty} {act : ActId}
    {G : TargetMap} {val : Valuation} {tracks : Holder Ty → Loc Ty → Prop}
    {edges : List (List (Holder Ty))}
    (predecessor : incoming.holders ∈ edges) (holders : dest.holders = joinEdges edges)
    (choices : RowBinding.Choices tracks tc val s rt act G incoming) :
    FrameValues tc pr b j dest s rt act val val := by
  have joined := choices_at_join (joined := dest) predecessor holders choices
  refine .kept rfl ?_
  intro h mem valid _
  obtain ⟨loc, member, _, sel, ks, stored, typed⟩ := joined h mem valid
  have targets : (sel.capture ks).targets = some sel.places := by cases sel <;> rfl
  have base : (sel.capture ks).base = sel.base? := by cases sel <;> rfl
  simp only [holderLocated, stored, targets, base]
  exact List.any_eq_true.mpr ⟨loc, member, Bool.and_eq_true_iff.mpr ⟨typed.selection.holds, typed.known⟩⟩

private theorem completed_transfer {C P : Type} [Code C P] (d : RowWhole C P Ty)
    {j : Nat} {dest : AState Ty}
    (edge : j ∈ d.node.succ ∨ d.node.back = some j)
    (landed : d.R.stateAt d.fn j = some dest) :
    Joins.Holders (fun _ => True) d.output.holders ∧
      Joins.Carries j (d.output.holders.map (Holder.atHeader j (reboundAt d.b j))) dest.holders := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have out := d.out
  simp only [Realized.outAt, Realized.analysis, d.body, Option.map_some, Option.bind_some] at out
  have transfer := Joins.edge_transfer pass d.reached.1.2.1 d.body d.atNode edge out
    (Realized.ins_of_stateAt d.body landed)
  have node := (List.getElem?_eq_some_iff.mp d.atNode).1
  exact ⟨(pass.outGood node out).holders, transfer.refs⟩

/-- The completed row already has the values of its written operands.
The selected control edge renews the destination's header identities
from those choices, with no new operand read during the conversion. -/
theorem completed_edge_values {C P : Type} [Code C P] (d : RowWhole C P Ty)
    {j : Nat} {dest : AState Ty} {s : Store} {rt : Root → Option Ty}
    {chosen : Holder Ty → Option (RowSelection Ty)}
    (edge : j ∈ d.node.succ ∨ d.node.back = some j)
    (landed : d.R.stateAt d.fn j = some dest)
    (shape : CaptureFresh.sourceShape d.b = true)
    (choices : ∀ h ∈ d.output.holders, h.invalid = none →
      ∃ w, chosen h = some w ∧ w.Known d.R.tc (d.R.val d.m d.f) d.f.act s rt d.b h) :
    FrameValues d.R.tc (d.R.pr d.fn) d.b j dest s rt d.f.act (d.R.val d.m d.f)
      (CaptureFresh.renew j (edgePick d.output chosen) [] (d.R.val d.m d.f)) := by
  obtain ⟨holders, retained⟩ := completed_transfer d edge landed
  exact .renewed shape rfl holders retained choices rfl


theorem FrameValues.carried {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
    {j : Nat} {dest : AState Ty} {s : Store} {rt : Root → Option Ty} {act : ActId} {old next : Valuation}
    (settled : (analyzeBody tc pr b).pass.ins[j]? = some (some dest))
    (arrival : FrameValues tc pr b j dest s rt act old next) :
    CapturesCarried tc (reboundAt b j) dest old next s act ∧ HeaderLayouts tc (reboundAt b j) dest next s rt act := by
  cases arrival with
  | kept unchanged located =>
    subst next
    refine ⟨fun h mem valid => ⟨?_, fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩,
      fun h mem valid rebound _ => located h mem valid rebound⟩
    intro rebound _
    have choice := located h mem valid rebound
    cases held : s.root? (.binding act h.name) with
    | none => simp [holderLocated, held] at choice
    | some current =>
      cases targets : current.targets with
      | none => simp [holderLocated, held, targets] at choice
      | some places =>
        simp only [holderLocated, held, targets] at choice
        simp only [holderSelected, held, targets]
        obtain ⟨l, belongs, fits⟩ := List.any_eq_true.mp choice
        exact List.any_eq_true.mpr ⟨l, belongs, (Bool.and_eq_true_iff.mp fits).1⟩
  | renewed shape compatible holders retained choices values =>
    rw [values]
    exact renew_after_edge shape settled compatible holders retained choices

/-- Choose once from the surviving formation histories of the completed
row. The next row's ordinary reads and every rebound path's positions
must agree with the very assignment used for both edge judgments. -/
theorem selected_row_values {C P : Type} [Code C P] (d : RowDone C P Ty)
    {j : Nat} {dest : AState Ty} {reads : List (Nat × Nat)}
    {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    (edge : j ∈ d.node.succ ∨ d.node.back = some j)
    (landed : d.R.stateAt d.fn j = some dest)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ n v, (n, v) ∈ reads → CaptureFresh.freshAt d.b j n = true)
    (same : ∀ n v w, (n, v) ∈ reads → (n, w) ∈ reads → v = w)
    (choices : RowBinding.Choices entry d.R.tc (d.R.val d.m d.f) d.m.store
      (d.R.rootTy d.st.frames d.m.store) d.f.act G d.input) :
    let old := d.R.val d.m d.f
    let rt := d.R.rootTy d.st.frames d.store
    let rb := reboundAt d.b j
    ∃ next, FrameValues d.R.tc (d.R.pr d.fn) d.b j dest d.store rt d.f.act old next ∧
      CapturesCarried d.R.tc rb dest old next d.store d.f.act ∧
      HeaderLayouts d.R.tc rb dest next d.store rt d.f.act ∧
      (∀ n v, (n, v) ∈ reads → next (.at n) = v) ∧
      ∀ x ∈ dest.holders, x.invalid = none → x.name ∈ rb →
        ∃ h ∈ d.output.holders, h.name = x.name ∧
          ∃ w, Tracked d G d.store d.events (history d entry d.node.evs.reverse) h w ∧
            Joins.HeaderAgree next old j x.name w.loc.known.root [] w.loc.known.steps ∧
            ∃ u ∈ x.targets, u.known.root = w.loc.known.root ∧
              u.known.steps <+: (w.loc.known.atHeader j x.name).steps ∧
              locHolds d.R.tc next d.store d.f.act u w.targets w.held.base = true ∧
              u.knownTyped d.R.tc next d.store rt d.f.act = true := by
  classical
  have selected := row_selections d choices
  let chosen := fun (h : Holder Ty) =>
    if ok : h ∈ d.output.holders ∧ h.invalid = none then
      some (selected h ok.1 ok.2).choose
    else none
  have pick (h : Holder Ty) (mem : h ∈ d.output.holders) (valid : h.invalid = none) :
      ∃ w, chosen h = some w ∧ Tracked d G d.store d.events (history d entry d.node.evs.reverse) h w := by
    refine ⟨_, ?_, (selected h mem valid).choose_spec⟩
    exact dite_eq_left (And.intro mem valid)
  have compatible := CaptureFresh.compatible_of_reads fresh same
  obtain ⟨holders, retained⟩ := completed_transfer d.toRowWhole edge landed
  let picked := edgePick d.output chosen
  let next := CaptureFresh.renew j picked reads (d.R.val d.m d.f)
  have frame : FrameValues d.R.tc (d.R.pr d.fn) d.b j dest d.store
      (d.R.rootTy d.st.frames d.store) d.f.act (d.R.val d.m d.f) next := by
    refine .renewed (chosen := chosen) shape compatible holders retained ?_ rfl
    intro h mem valid
    obtain ⟨w, hit, tr⟩ := pick h mem valid
    exact ⟨w, hit, tr.witness.1⟩
  obtain ⟨carried, layouts⟩ := frame.carried (Realized.ins_of_stateAt d.body landed)
  refine ⟨next, frame, carried, layouts, fun _ _ mem => CaptureFresh.formed compatible picked _ mem, ?_⟩
  intro x mem valid rebound
  obtain ⟨_, belongs, name, before, keep⟩ := retained x mem valid
  obtain ⟨h, hm, rfl⟩ := List.mem_map.mp belongs
  rw [Holder.atHeader_name] at name
  rw [Holder.atHeader_invalid] at before
  obtain ⟨w, hit, tr⟩ := pick h hm before
  have sel := tr.1
  have lookup : picked x.name = some w.loc := by
    unfold picked edgePick
    rw [← name, holders.lookup hm]
    simp [hit]
  have converted := converted_member j sel.member name rebound
  have stored : d.store.root? (.binding d.f.act x.name) = some w.held := by
    rw [← name]
    exact sel.root
  obtain ⟨eqs, u, member, _, root, steps, holds, typed, _⟩ :=
    CaptureTransport.together (v := next) (picked := picked) (fun _ _ _ _ => rfl)
      lookup stored sel.places
      (holders.paths h hm w.loc sel.member).known sel.selection sel.2.2 converted keep
  exact ⟨h, hm, name, w, tr, eqs, u, member, root, steps, holds, typed⟩

/-- Entry choices for the existing activation that runs or newly waits at
the destination of this edge. The destination's row has no role here. -/
def FrameLandings {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env)
    (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool)
    (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (m n : Machine P) (src : StepSource)
    (old renewed : ActId → Valuation) : Prop :=
  ∀ t t' st st' g g', Reaches c env (Machine.start c) m → NoneTaken n → src ≠ .terminate →
    stepAt c env m src = some n →
    m.strand? t = some st → g ∈ speakers st.frames → n.strand? t' = some st' → g'.readAct = g.readAct →
    ((∃ rest, speakers st'.frames = g' :: rest) ∨
      ∃ rest head rest', speakers st.frames = g :: rest ∧ speakers st'.frames = head :: rest' ∧ g' ∈ rest') →
    ∀ fn j b a, nodeOf.stateNode g'.point = some (fn, j) → prog[fn]? = some b →
    (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a) →
    FrameValues tc (pr fn) b j a n.store (stackRootTy prog nodeOf (readFrames nodeOf st'.frames) n.store)
      g'.readAct (old g.readAct) (CapturePrefix.nextValues m n old renewed g'.readAct)

/-- Running destinations and newly suspended callers consume the local
choices. A caller that remains suspended takes the previous frame's
entire assignment directly from the two machine stacks. -/
theorem captures_kept_on {C P : Type} [Code C P] [PointReading P] {c : C} {env : Env}
    {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Machine P → Frame P → Valuation} {m n : Machine P} {src : StepSource}
    {old renewed : ActId → Valuation}
    (sourceValues : ∀ f, val m f = old f.readAct)
    (targetValues : ∀ f, val n f = CapturePrefix.nextValues m n old renewed f.readAct)
    (landings : FrameLandings c env tc pr prog nodeOf m n src old renewed) :
    CapturesKeptOn c env tc pr prog nodeOf val m n src := by
  intro t t' st st' g g' reach none active step before mem after same
  have landed := landings t t' st st' g g' reach none active step before mem after same
  refine ⟨?_, ?_, ?_⟩
  · intro rest top fn j b a point body settled
    rw [sourceValues, targetValues]
    exact (landed (.inl ⟨rest, top⟩) fn j b a point body settled).carried settled
  · intro rest head rest' stack stack' pending fn j b a point body settled
    rw [sourceValues, targetValues]
    exact (landed (.inr ⟨rest, head, rest', stack, stack', pending⟩) fn j b a point body settled).carried settled
  · intro f rest f' rest' stack older stack' older'
    rw [sourceValues, targetValues]
    exact CapturePrefix.waiting_values before after stack stack' older older' same

/-- Install the values of this prefix in both views. Only its selected
sources owe edge evidence, including when a different source could reach
the same destination. -/
theorem captures_along {C P : Type} [Code C P] [PointReading P]
    (own : Realized C P Ty) (calls : Realization Ty P) (vm : ViewMap)
    (ownToCall : ∀ pt fn j, own.nodeOf pt = some (fn, j) → calls.site pt = some (vm.name fn, vm.node fn j))
    (callToOwn : ∀ pt name i, calls.site pt = some (name, i) → ∃ fn j, own.nodeOf pt = some (fn, j))
    {ms : Nat → Machine P} {sources : Nat → StepSource} {n : Nat}
    (start : ms 0 = Machine.start own.code)
    (steps : ∀ i < n, stepAt own.code own.env (ms i) (sources i) = some (ms (i + 1)))
    (initial : ActId → Valuation) (renew : Nat → (ActId → Valuation) → ActId → Valuation)
    (outside : Machine P → Frame P → Valuation)
    (landings : ∀ i < n, let old := CapturePrefix.valuesAlong ms initial renew i
      FrameLandings own.code own.env own.tc own.pr own.prog own.nodeOf (ms i) (ms (i + 1))
        (sources i) old (renew i old)) :
    let values := fun i (f : Frame P) => CapturePrefix.valuesAlong ms initial renew i f.readAct
    let val := CapturePrefix.valuation ms n values outside
    (∀ i < n, CapturesKeptOn own.code own.env own.tc own.pr own.prog own.nodeOf val
      (ms i) (ms (i + 1)) (sources i)) ∧
    RunsAgree vm own.nodeOf { calls with val } val := by
  have run : RunTo own.code own.env ms n := ⟨start, fun i hi => ⟨sources i, steps i hi⟩⟩
  refine ⟨?_, CapturePrefix.views_agree own calls vm ownToCall callToOwn ms n _ outside⟩
  intro i hi
  have old := CapturePrefix.valuation_at run (Nat.le_of_lt hi)
    (fun j (f : Frame P) => CapturePrefix.valuesAlong ms initial renew j f.readAct) outside
  have next := CapturePrefix.valuation_at run (Nat.succ_le_of_lt hi)
    (fun j (f : Frame P) => CapturePrefix.valuesAlong ms initial renew j f.readAct) outside
  exact captures_kept_on (congrFun old) (congrFun next) (landings i hi)

end Kernel.CaptureArrival
