module

public import Whitefoot.OwnProofs.CaptureArrival
public import Whitefoot.OwnProofs.CapturePrefix
public import Whitefoot.OwnProofs.HostSites

/-! # Captures at the destination of a selected edge -/

@[expose] public section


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
  | installed {reads : List (Nat × Nat)} {picked : String → Option (Loc Ty)}
      (shape : CaptureFresh.sourceShape b = true)
      (compatible : CaptureFresh.compatible b j reads = true)
      (values : next = CaptureFresh.renew j picked reads old)
      (located : ∀ h ∈ dest.holders, h.invalid = none → h.name ∈ reboundAt b j →
        holderLocated tc next s rt act h = true)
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
  obtain ⟨loc, member, _, sel, ks, stored, _, typed⟩ := joined h mem valid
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
    CapturesCarried tc (reboundAt b j) dest old next s act ∧ CaptureFresh.HolderLayouts tc (reboundAt b j) dest next s rt act := by
  have selected {v : Valuation} {h : Holder Ty} (choice : holderLocated tc v s rt act h = true) :
      holderSelected tc v s act h = true := by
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
  cases arrival with
  | kept unchanged located =>
    subst next
    refine ⟨fun h mem valid => ⟨?_, fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩,
      fun h mem valid rebound _ => located h mem valid rebound⟩
    intro rebound _
    have choice := located h mem valid rebound
    exact selected choice
  | installed shape compatible values located =>
    subst next
    exact ⟨fun h mem valid => ⟨fun rebound _ => selected (located h mem valid rebound),
      CaptureFresh.preserves shape settled compatible _ old mem⟩,
      fun h mem valid rebound _ => located h mem valid rebound⟩
  | renewed shape compatible holders retained choices values =>
    rw [values]
    exact renew_after_edge shape settled compatible holders retained choices

/-- A selection for each valid holder, with its own provenance. The
witness includes the mapped suffix, so it can cross suspended edits
and then supply the choices of the next row. -/
structure Paths (tracks : Holder Ty → Loc Ty → Prop) (tc : TypeCells Ty) (val : Valuation)
    (s : Store) (rt : Root → Option Ty) (act : ActId) (G : TargetMap) (b : Body Ty) (a : AState Ty) : Prop where
  good : Joins.Good (fun _ => True) a
  selected : ∀ h ∈ a.holders, h.invalid = none →
    ∃ w : RowSelection Ty, w.Witness tc val act G s rt b h ∧ tracks h w.loc

namespace Paths

variable {tracks : Holder Ty → Loc Ty → Prop} {tc : TypeCells Ty} {val : Valuation}
    {s t : Store} {rt rt' : Root → Option Ty} {act : ActId} {G : TargetMap} {b : Body Ty} {a : AState Ty}

theorem choices (paths : Paths tracks tc val s rt act G b a) (closed : RowEdit.ClosedTypes rt) :
    RowBinding.Choices tracks tc val s rt act G a :=
  projection_choices closed paths.good paths.selected

/-- A typed location selects no place of a frozen value. -/
theorem outside (paths : Paths tracks tc val s rt act G b a) (closed : RowEdit.ClosedTypes rt) :
    ∀ h ∈ a.holders, h.invalid = none → ∀ held, s.root? (.binding act h.name) = some held →
      held.intoFrozen = false := by
  intro h mem valid held stored
  obtain ⟨w, wit, _⟩ := paths.selected h mem valid
  obtain rfl : w.held = held := Option.some.inj (wit.1.1.symm.trans stored)
  exact RowEdit.known_unfrozen wit.1 closed

/-- The protected targets and range base are facts about the value in
the binding. Transfer that protection to the tracked witness, without
equating its path with the one in the waiting proof. -/
theorem waiting {k : StoreEdits.Limits} {tr tr' : History} {L L' : List Place}
    (paths : Paths tracks tc val s rt act G b a)
    (edits : WaitingKept.Carries k tc val rt rt s t tr tr' b act a L L') :
    Paths tracks tc val t rt act G b a := by
  refine ⟨paths.good, ?_⟩
  intro h mem valid
  obtain ⟨w, wit, origin⟩ := paths.selected h mem valid
  obtain ⟨other, known, targets, base⟩ := edits.known h mem valid
  have held := Option.some.inj (wit.1.1.symm.trans known.1)
  have positions := Option.some.inj
    (wit.1.2.1.symm.trans ((congrArg Held.targets held).trans known.2.1))
  have facts := paths.good.holders.paths h mem w.loc wit.1.2.2.1
  refine ⟨w, edits.chain.witness edits.law (fun bad => facts.known _ bad rfl) facts.suffix
    (WaitingKept.still_read (fun x ref => edits.still x (edits.ref_dead ref)) edits.named
      facts.known wit.1) ?_ ?_ wit, origin⟩
  · rw [positions]
    exact fun q hq => (targets q hq).1
  · rw [held]
    exact base

theorem keep_selection (good : Joins.Holders (fun _ => True) a.holders)
    (wf : rangesWellFormed s = true) (refs : SharesKept.RefsKept s t act)
    (same : ∀ h ∈ a.holders, h.invalid = none → ∀ r, ExitHistory.RootPoints s act h.name r →
      t.root? r = s.root? r)
    (types : ∀ h ∈ a.holders, h.invalid = none → ∀ r, ExitHistory.RootPoints s act h.name r →
      (∃ T, rt r = some T) → rt' r = rt r)
    {h : Holder Ty} (mem : h ∈ a.holders) (valid : h.invalid = none) {w : RowSelection Ty}
    (wit : w.Witness tc val act G s rt b h) : w.Witness tc val act G t rt' b h := by
  have facts := good.paths h mem w.loc wit.1.2.2.1
  obtain ⟨_, _, _, sel, typed⟩ := qualified_placed wit.1.2.2.2.2.1
  have points (q : Place) (hq : q ∈ w.targets ∨ w.held.basePlace = some q) :
      ExitHistory.Selects w.targets w.held.base q.root := by
    rcases hq with target | base
    · exact .inl ⟨q, target, rfl⟩
    · obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp base
      exact .inr ⟨r, hr, congrArg Place.root eq⟩
  have named (q : Place) (hq : q ∈ w.targets ∨ w.held.basePlace = some q) :
      ExitHistory.RootPoints s act h.name q.root :=
    ⟨w.held, w.targets, wit.1.1, wit.1.2.1, .inl (points q hq)⟩
  exact SharesKept.witness_kept wit facts.known facts.suffix wf refs
    (fun q hq => same h mem valid _ (named q hq))
    (fun q hq => types h mem valid _ (named q hq)
      (SharesKept.selects_typed wit.1.2.1 sel typed (points q hq)))

/-- Moving to a different stack or installing a new activation preserves
the selected path when the reference bindings and selected roots agree. -/
theorem kept (paths : Paths tracks tc val s rt act G b a)
    (wf : rangesWellFormed s = true) (refs : SharesKept.RefsKept s t act)
    (same : ∀ h ∈ a.holders, h.invalid = none → ∀ r, ExitHistory.RootPoints s act h.name r →
      t.root? r = s.root? r)
    (types : ∀ h ∈ a.holders, h.invalid = none → ∀ r, ExitHistory.RootPoints s act h.name r →
      (∃ T, rt r = some T) → rt' r = rt r) :
    Paths tracks tc val t rt' act G b a := by
  refine ⟨paths.good, ?_⟩
  intro h mem valid
  obtain ⟨w, wit, origin⟩ := paths.selected h mem valid
  exact ⟨w, keep_selection (a := a) paths.good.holders wf refs same types mem valid wit, origin⟩

theorem put {q : Place} {x : Option Held} {T : Ty} (paths : Paths tracks tc val s rt act G b a)
    (law : LawfulCells tc) (wf : rangesWellFormed s = true) (write : s.put q x = some t)
    (fixed : ∀ c, q.root ≠ .constant c) (typed : typedAt tc s rt T q = true)
    (clear : ∀ h ∈ a.holders, h.invalid = none → ∀ v, s.root? (.binding act h.name) = some v →
      v.selectsInside q = false)
    (free : ∀ n v ts, s.root? (.binding act n) = some v → v.targets = some ts → q.root ≠ .binding act n) :
    Paths tracks tc val t rt act G b a := by
  refine ⟨paths.good, ?_⟩
  intro h mem valid
  obtain ⟨w, wit, origin⟩ := paths.selected h mem valid
  have facts := paths.good.holders.paths h mem w.loc wit.1.2.2.1
  exact ⟨w, SharesKept.witness_put law wit facts.known facts.suffix wf write fixed typed
    (clear h mem valid _ wit.1.1) free, origin⟩

theorem located (paths : Paths tracks tc val s rt act G b a)
    (h : Holder Ty) (mem : h ∈ a.holders) (valid : h.invalid = none) :
    holderLocated tc val s rt act h = true := by
  obtain ⟨w, ⟨⟨stored, targets, member, holds, _, typed⟩, _⟩, _⟩ := paths.selected h mem valid
  simp only [holderLocated, stored, targets]
  exact List.any_eq_true.mpr ⟨w.loc, member, Bool.and_eq_true_iff.mpr ⟨holds, typed⟩⟩

theorem unchanged {pr : Nat → Query Ty → Bool} {j : Nat}
    (paths : Paths tracks tc val s rt act G b a) :
    FrameValues tc pr b j a s rt act val val :=
  .kept rfl (fun h mem valid _ => paths.located h mem valid)

/-- A control action can edit the row-end store or change the stack.
Use the surviving paths in that new store with the same renewal. -/
theorem relocate {pr : Nat → Query Ty → Bool} {j : Nat} {old : Valuation}
    (paths : Paths tracks tc val t rt' act G b a)
    (before : FrameValues tc pr b j a s rt act old val) :
    FrameValues tc pr b j a t rt' act old val := by
  have located := fun (h : Holder Ty) mem valid (_ : h.name ∈ reboundAt b j) => paths.located h mem valid
  cases before with
  | kept eq _ => subst old; exact paths.unchanged
  | installed shape comp eq _ => exact .installed shape comp eq located
  | renewed shape comp _ _ _ eq => exact .installed shape comp eq located

open TargetIdentities in
private theorem below {l : Loc Ty} {held : Held} {next : Valuation}
    (typed : l.typedBelow tc val s rt G held = true)
    (same : ∀ i ∈ l.syms, next i = val i) :
    l.typedBelow tc next s rt G held = true := by
  cases l with
  | path => rfl
  | cover p id suf crossed =>
    exact (readsAway (k := id.1 + 1) typed).carried same (Nat.ne_of_lt (Nat.lt_succ_self _))

/-- At a return the caller is already at its continuation. Keep its
chosen paths, even for a continuation that is itself a loop head. -/
theorem resume {pr : Nat → Query Ty → Bool} {j : Nat} {reads : List (Nat × Nat)}
    (paths : Paths tracks tc val s rt act G b a)
    (settled : (analyzeBody tc pr b).pass.ins[j]? = some (some a))
    (shape : CaptureFresh.sourceShape b = true)
    (fresh : ∀ i v, (i, v) ∈ reads → CaptureFresh.freshAt b j i = true)
    (same : ∀ i v w, (i, v) ∈ reads → (i, w) ∈ reads → v = w) :
    let next := CaptureFresh.renew j (fun _ => (none : Option (Loc Ty))) reads val
    FrameValues tc pr b j a s rt act val next ∧
      (∀ i v, (i, v) ∈ reads → next (.at i) = v) ∧ Paths tracks tc next s rt act G b a := by
  intro next
  have comp := CaptureFresh.compatible_of_reads fresh same
  have after : Paths tracks tc next s rt act G b a := by
    refine ⟨paths.good, ?_⟩
    intro h mem valid
    obtain ⟨w, ⟨⟨stored, targets, member, holds, qual, typed⟩, suffix⟩, origin⟩ :=
      paths.selected h mem valid
    have eq : ∀ i ∈ w.loc.syms, next i = val i :=
      CaptureFresh.resumed shape settled comp val mem member
    have known : ∀ i ∈ w.loc.known.steps.flatMap StepR.syms, next i = val i :=
      fun i hi => eq i (Loc.mem_syms_of_known hi)
    refine ⟨w, ⟨⟨stored, targets, member, ?_, qual, ?_⟩, below suffix eq⟩, origin⟩
    · rw [locHolds_congr w.loc w.targets w.held.base known]
      exact holds
    · unfold Loc.knownTyped
      rw [TargetIdentities.bases_congr _ _ known]
      exact typed
  exact ⟨.installed (picked := fun _ => none) shape comp rfl
    (fun h mem valid _ => after.located h mem valid),
    fun _ _ m => CaptureFresh.formed comp (fun _ => none) val m, after⟩

open StepShares SharesKept in
/-- A returning activation writes results at distinct roots. Track the
same witness through each write, using the caller's saved destinations
and the types in the shorter stack. -/
theorem results {C P : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P}
    {gs : List (Frame P)} {g : Frame P} {fn j : Nat} {u w : Store}
    (reach : R.Reached m)
    (order : gs.Pairwise fun f g => R.order.rank g.act < R.order.rank f.act)
    (names : ∀ h ∈ gs, ∀ i k c, R.nodeOf h.point = some (i, k) → R.prog[i]? = some c →
      ReferenceNames.Names u h.act c)
    (hg : g ∈ gs) (point : R.nodeOf g.point = some (fn, j))
    (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a)
    (ps : List (Place × Held)) (low : Low R m gs u w)
    (paths : Paths tracks R.tc val w (R.rootTy gs w) g.act G b a)
    (writes : Puts w ps t) (distinct : ps.Pairwise (fun p q => p.1.root ≠ q.1.root))
    (owned : ∀ p ∈ ps, ∃ v, p.2 = .owned v)
    (takes : ∀ p ∈ ps, StepShares.Takes R gs u p.1)
    (same : ∀ p ∈ ps, w.root? p.1.root = u.root? p.1.root) :
    Paths tracks R.tc val t (R.rootTy gs t) g.act G b a := by
  have law : LawfulCells R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := reach.1
    exact law
  induction ps generalizing w with
  | nil =>
    obtain rfl := writes
    exact paths
  | cons pair ps ih =>
    obtain ⟨d, x⟩ := pair
    obtain ⟨mid, fixed, put, rest⟩ := writes
    obtain ⟨first, later⟩ := List.pairwise_cons.mp distinct
    obtain ⟨v, eq⟩ := owned _ List.mem_cons_self
    have eq : x = .owned v := eq
    rw [eq] at put
    have ready : StepShares.Takes R gs u d := takes _ List.mem_cons_self
    have root : w.root? d.root = u.root? d.root := same _ List.mem_cons_self
    have next := low_put reach order names low put fixed ready root
    refine ih next ?_ rest later (fun p hp => owned p (List.mem_cons_of_mem _ hp))
      (fun p hp => takes p (List.mem_cons_of_mem _ hp)) ?_
    · obtain ⟨T, typed⟩ := ready.typed
      have atWrite : typedAt R.tc w (R.rootTy gs w) T d = true := by
        rw [low.types, CallFill.typed_root root]
        exact typed
      rw [next.types.trans low.types.symm]
      refine paths.put law low.ranges put fixed atWrite ?_ ?_
      · intro h mem valid held stored
        obtain ⟨sel, wit, _⟩ := paths.selected h mem valid
        have eq := Option.some.inj (stored.symm.trans wit.1.1)
        subst held
        exact ready.clear g hg _ _
          ⟨fn, j, b, a, point, body, state, h, mem, valid, rfl⟩
          (low.refs g hg _ _ _ wit.1.1 wit.1.2.1)
      · intro n held ts stored targets hit
        obtain ⟨_, declared⟩ := typed_some fixed atWrite
        rw [hit] at declared
        have own := StackOrder.own_declared order hg declared point body
        have now : ReferenceNames.Names w g.act b := by
          rintro y q ⟨z, places, hz, placesEq, sel⟩
          exact names g hg fn j b point body y q
            ⟨z, places, low.refs g hg y z places hz placesEq, placesEq, sel⟩
        exact own_free reach body own now n held ts stored targets rfl
    · intro p hp
      obtain ⟨z, set, _⟩ := RowShares.put_shape put
      rw [set, Store.root?_setRoot_other _ _ (Ne.symm (first p hp))]
      exact same p (List.mem_cons_of_mem _ hp)

open StepShares SharesKept in
/-- The returning row has finished. Drop the callee, then follow every
saved result write for any one caller. Only the running machine supplies
agreement and sharing. The caller can be deeper than the resume frame. -/
theorem returned {C P : Type} [Code C P] {R : SeqRun C P Ty} {m m1 : Machine P}
    {s : StrandId} {st : Strand P} {f g h : Frame P} {rest : List (Frame P)}
    {store : Store} {evs : List RowEvent} {r : List Owned} {e : List Effect}
    {i k : Nat}
    (reach : R.Reached m) (history : R.AgreedRun m) (agreed : R.AllAgree m) (shares : R.AllShare m)
    (run : R.Running m s st f) (hfr : st.frames = f :: g :: rest)
    (hres : R.result m st f = .ok store evs (.ret r))
    (step : applyControl R.env (m.afterRow s store evs)
      { st with steps := st.steps + 1, frames := f :: g :: rest } f (g :: rest) (.ret r)
      (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m1 e)
    (hh : h ∈ g :: rest) (point : R.nodeOf h.point = some (i, k))
    (body : R.prog[i]? = some b) (state : R.stateAt i k = some a)
    (paths : Paths tracks R.tc val store (R.rootTy st.frames store) h.act G b a) :
    Paths tracks R.tc val (commit m1 e).store (R.rootTy (g :: rest) (commit m1 e).store) h.act G b a := by
  have hp := run.2.2.2.1
  have hm := run.2.2.2.2.1
  have live := run.2.1
  have hs := run.2.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have top : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have straight : st.redirect = [] := (exitStackOrigins C P Ty R m s st reach live hs).1
  obtain ⟨low, names⟩ := ended_low reach history shares run hfr hres
  obtain ⟨_, puts⟩ := return_store step straight
  rw [Machine.afterRow_store] at puts
  obtain ⟨u, dropEq⟩ : ∃ u, u = store.dropActivation f.act := ⟨_, rfl⟩
  rw [← dropEq] at puts low names
  have puts : Puts u (f.dests.zip (r.map Held.owned)) (commit m1 e).store := puts
  have order := StackOrder.activationOrder reach mem
  rw [hfr] at order
  obtain ⟨first, order⟩ := List.pairwise_cons.mp order
  have sub : ∀ h ∈ g :: rest, h ∈ st.frames := fun h hh => by rw [hfr]; exact List.mem_cons_of_mem _ hh
  have other : ∀ q, (∀ x, q ≠ .binding f.act x) → u.root? q = store.root? q := fun q no => by
    rw [dropEq]
    exact RootKept.dropActivation_same store f.act no
  have bindings : ∀ h ∈ g :: rest, ∀ n, u.root? (.binding h.act n) = store.root? (.binding h.act n) :=
    fun h hh n => other _ fun x eq => by
      have lt := (first h hh).2
      rw [(Root.binding.inj eq).1] at lt
      exact Nat.lt_irrefl _ lt
  have agree : R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f (g :: rest) := by
    have ha := agreed.2 live s st hs
    rw [Strand.awaited_run hm, hp, hfr] at ha
    rw [hfr]
    exact ha
  have waits := suspendedFramesAgree C P Ty R m s st f (g :: rest) store evs (.ret r) reach run hfr agree.1
    agree.2 history hres
  have pending := waits
  simp only [SeqRun.SuspendedAgree] at pending
  obtain ⟨_, _, pending, _⟩ := pending
  have rowTypes : R.rootTy (g :: rest) u = R.rootTy (g :: rest) store := rootTy_same bindings
  have takes : ∀ d ∈ f.dests, StepShares.Takes R (g :: rest) u d := by
    intro d saved
    obtain ⟨_, _, T, _, _, _, position⟩ := pending.ready d saved
    rw [Machine.afterRow_store] at position
    have far := StackOrder.destsBelow reach mem f top d saved
    refine ⟨⟨T, ?_⟩, ?_, ?_⟩
    · rw [rowTypes, CallFill.typed_root (other d.root fun x eq => Nat.lt_irrefl _ (far.2 _ x eq))]
      exact (Bool.and_eq_true_iff.mp position).1
    · intro h hh y held reads root
      obtain ⟨i', k', c', x', point', body', state', reads⟩ := reads
      obtain ⟨z, hz, valid, rfl⟩ := reads
      obtain ⟨i2, k2, c2, x2, point2, body2, state2, clear⟩ :=
        UpdateReturn.pending_clear (d := d) (g :: rest) [] f (by simpa using saved) waits h hh
      have point2 : R.nodeOf h.point = some (i2, k2) := point2
      rw [point'] at point2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point2)
      have body2 : R.prog[i']? = some c2 := body2
      rw [body'] at body2
      obtain rfl := Option.some.inj body2
      have state2 : R.stateAt i' k' = some x2 := state2
      rw [state'] at state2
      obtain rfl := Option.some.inj state2
      refine clear z hz valid held ?_
      rw [Machine.afterRow_store, ← bindings h hh]
      exact root
    · intro h hh y held reads root key hk
      obtain ⟨i', k', c', x', point', body', state', reads⟩ := reads
      obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hk
      obtain ⟨z, hz, valid, rfl⟩ := reads
      have ne : h.act ≠ f.act := fun same => by
        have lt := (first h hh).2
        rw [same] at lt
        exact Nat.lt_irrefl _ lt
      rw [bindings h hh] at root
      exact SavedKeys.callers_clear reach history live hs hfr h hh key
        ⟨i', k', c', x', z, held, point', body', state', hz, valid,
          SavedKeys.RefsFrom.row reach run hres ne _ held ts root targets, hk⟩ d saved
  obtain ⟨fn, j, callerBody, node, input, out, at'⟩ := at_of reach run hres
  obtain ⟨z0, q0, last⟩ := ret_last (c := ctxAt R.tc (R.pr fn) callerBody j) at'.control
  have after := after_row reach history run hfr hres at' (at'.unbegun fun _ _ _ eq => by cases eq)
  have noBegin : ∀ y p q, Ev.atomicBegin y p q ∉ node.evs := by
    intro y p q begins
    have only : node.evs = [Ev.atomicBegin y p q] :=
      (contextOf reach history run hfr hres at').toRowRun.atomic_only begins
    rw [only] at last
    cases last
  have typesTop : R.rootTy st.frames store = R.rootTy st.frames m.store :=
    WaitingKept.types_kept reach run hres at'.point at'.body at'.atNode (fun _ h => h) fun _ _ _ => noBegin
  have typesLow : R.rootTy (g :: rest) store = R.rootTy (g :: rest) m.store :=
    WaitingKept.types_kept reach run hres at'.point at'.body at'.atNode sub fun _ _ _ => noBegin
  have back (x : Holder Ty) (hx : x ∈ a.holders) (ok : x.invalid = none) (q : Root)
      (hit : ExitHistory.RootPoints store h.act x.name q) : Named R m.store h q := by
    obtain ⟨held, ts, root, targets, sel⟩ := hit
    exact named_back live shares hs hfr after hh
      ⟨x.name, held, ts, root, targets, sel, i, k, b, a, point, body, state, x, hx, ok, rfl⟩
  have dropped : Paths tracks R.tc val u (R.rootTy (g :: rest) u) h.act G b a := by
    refine paths.kept after.ranges (.of_same (bindings h hh)) ?_ ?_
    · intro x hx ok q hit
      have acc := (named_at reach live hs (sub h hh) (back x hx ok q hit)).1
      refine other q ?_
      intro y eq
      subst q
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (first h hh).2 (ExitFacts.accessible.le acc))
    · intro x hx ok q hit _
      rw [rowTypes, typesLow, typesTop]
      exact shorter_types reach run hfr at'.point at'.body hh (back x hx ok q hit)
  refine results reach (order.imp fun lt => lt.2) names hh point body state _ low dropped puts
    (pairwise_zip _ _ pending.2.2) ?_ ?_ (fun _ _ => rfl)
  · intro p hp'
    obtain ⟨v, _, eq⟩ := List.mem_map.mp (List.of_mem_zip hp').2
    exact ⟨v, eq.symm⟩
  · intro p hp'
    exact takes p.1 (List.of_mem_zip hp').1

end Paths

/-- Keep the path before shortening and its actual row history. A fixed
holder uses its old positions. A rebound holder uses the new identities
at those positions, including positions lost from the known prefix. -/
def Arrived {C P : Type} [Code C P] (d : RowDone C P Ty) (j : Nat) (G : TargetMap)
    (entry : Holder Ty → Loc Ty → Prop) (next : Valuation) (x : Holder Ty) (u : Loc Ty) : Prop :=
  ∃ h ∈ d.output.holders, h.name = x.name ∧
    ∃ w, Tracked d G d.store d.events (history d entry d.node.evs.reverse) h w ∧
      u.known.root = w.loc.known.root ∧
      (x.name ∈ reboundAt d.b j →
        Joins.HeaderAgree next (d.R.val d.m d.f) j x.name w.loc.known.root [] w.loc.known.steps ∧
        u.known.steps <+: (w.loc.known.atHeader j x.name).steps) ∧
      (x.name ∉ reboundAt d.b j → u.known.steps <+: w.loc.known.steps ∧
        ∀ i ∈ u.syms, next i = d.R.val d.m d.f i)

open TargetIdentities in
private theorem fixed_path {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {act : ActId} {G : TargetMap} {old next : Valuation} {b : Body Ty} {j : Nat}
    {h x : Holder Ty} {w : RowSelection Ty}
    (wit : w.Witness tc old act G s rt b h) (resolved : Joins.Resolved w.loc)
    (keep : Joins.Retains j h x) (same : ∀ u ∈ x.targets, ∀ i ∈ u.syms, next i = old i) :
    ∃ u ∈ x.targets, u.known.root = w.loc.known.root ∧ u.known.steps <+: w.loc.known.steps ∧
      locHolds tc next s act u w.targets w.held.base = true ∧ u.knownTyped tc next s rt act = true ∧
      ReadsAway j tc next s rt G w.held u := by
  let Q := fun u : Loc Ty =>
    (Joins.Resolved u ∧ (locHolds tc old s act u w.targets w.held.base &&
      u.knownTyped tc old s rt act) = true) ∧ ReadsAway j tc old s rt G w.held u ∧
      u.known.root = w.loc.known.root ∧ u.known.steps <+: w.loc.known.steps
  have stable : Joins.StableAt (j, x.name) Q := by
    intro l p _ hu root pre measure
    exact ⟨stable_known tc old s rt act w.targets w.held.base (t := (j, x.name)) hu.1 root pre measure,
      fun ne => (ne rfl).elim, root.trans hu.2.2.1, pre.trans hu.2.2.2⟩
  obtain ⟨_, _, member, holds, _, typed⟩ := wit.1
  obtain ⟨u, mem, ⟨_, valid⟩, away, root, pre⟩ := keep.1 stable
    ⟨w.loc, member, ⟨resolved, Bool.and_eq_true_iff.mpr ⟨holds, typed⟩⟩,
      readsAway wit.2, rfl, List.prefix_refl _⟩
  have syms : ∀ i ∈ u.known.steps.flatMap StepR.syms, next i = old i :=
    fun i hi => same u mem i (Loc.mem_syms_of_known hi)
  have ok := Bool.and_eq_true_iff.mp valid
  refine ⟨u, mem, root, pre, ?_, ?_, away.carried (same u mem)⟩
  · rw [locHolds_congr u w.targets w.held.base syms]
    exact ok.1
  · unfold Loc.knownTyped
    rw [bases_congr _ _ syms]
    exact ok.2

/-- The choice function is fixed before any delivery writes. -/
theorem choose_output {C P : Type} [Code C P] (d : RowDone C P Ty)
    {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap} (shape : CaptureFresh.sourceShape d.b = true)
    (choices : RowBinding.Choices entry d.R.tc (d.R.val d.m d.f) d.m.store
      (d.R.rootTy d.st.frames d.m.store) d.f.act G d.input) :
    ∃ chosen : Holder Ty → Option (RowSelection Ty), ∀ h ∈ d.output.holders, h.invalid = none →
      ∃ w, chosen h = some w ∧ Tracked d G d.store d.events (history d entry d.node.evs.reverse) h w := by
  classical
  have selected := row_selections d shape choices
  let chosen := fun (h : Holder Ty) =>
    if ok : h ∈ d.output.holders ∧ h.invalid = none then
      some (selected h ok.1 ok.2).choose
    else none
  have pick (h : Holder Ty) (mem : h ∈ d.output.holders) (valid : h.invalid = none) :
      ∃ w, chosen h = some w ∧ Tracked d G d.store d.events (history d entry d.node.evs.reverse) h w := by
    refine ⟨_, ?_, (selected h mem valid).choose_spec⟩
    exact dite_eq_left (And.intro mem valid)
  exact ⟨chosen, pick⟩

/-- Convert exactly the choices of the entering row after delivery. The
trace and operands belong to the original row. Selection and layout must
hold again for those very witnesses after the control's writes. -/
theorem delivered_row_values {C P : Type} [Code C P] (d : RowDone C P Ty)
    {j : Nat} {dest : AState Ty} {reads : List (Nat × Nat)}
    {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    (edge : j ∈ d.node.succ ∨ d.node.back = some j)
    (landed : d.R.stateAt d.fn j = some dest)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ n v, (n, v) ∈ reads → CaptureFresh.freshAt d.b j n = true)
    (same : ∀ n v w, (n, v) ∈ reads → (n, w) ∈ reads → v = w)
    {store : Store} {roots : Root → Option Ty} (wf : rangesWellFormed store = true)
    (chosen : Holder Ty → Option (RowSelection Ty))
    (pick : ∀ h ∈ d.output.holders, h.invalid = none →
      ∃ w, chosen h = some w ∧ Tracked d G d.store d.events (history d entry d.node.evs.reverse) h w ∧
        w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G store roots d.b h) :
    let old := d.R.val d.m d.f
    let rt := roots
    let rb := reboundAt d.b j
    ∃ next, FrameValues d.R.tc (d.R.pr d.fn) d.b j dest store rt d.f.act old next ∧
      CapturesCarried d.R.tc rb dest old next store d.f.act ∧
      CaptureFresh.HolderLayouts d.R.tc rb dest next store rt d.f.act ∧
      (∀ n v, (n, v) ∈ reads → next (.at n) = v) ∧
      CaptureFresh.Renews d.b j reads old next ∧
      Paths (Arrived d j G entry next) d.R.tc next store rt d.f.act
        (TargetIdentities.renew j store d.f.act G) d.b dest := by
  have compatible := CaptureFresh.compatible_of_reads fresh same
  obtain ⟨holders, retained⟩ := completed_transfer d.toRowWhole edge landed
  let picked := edgePick d.output chosen
  let next := CaptureFresh.renew j picked reads (d.R.val d.m d.f)
  have frame : FrameValues d.R.tc (d.R.pr d.fn) d.b j dest store
      roots d.f.act (d.R.val d.m d.f) next := by
    refine .renewed (chosen := chosen) shape compatible holders retained ?_ rfl
    intro h mem valid
    obtain ⟨w, hit, _, wit⟩ := pick h mem valid
    exact ⟨w, hit, wit.1⟩
  obtain ⟨carried, layouts⟩ := frame.carried (Realized.ins_of_stateAt d.body landed)
  refine ⟨next, frame, carried, layouts, fun _ _ mem => CaptureFresh.formed compatible picked _ mem,
    ⟨shape, compatible, picked, rfl⟩, ?_⟩
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have state := Realized.ins_of_stateAt d.body landed
  obtain ⟨idx, onEntry⟩ := TargetIdentities.analysis_input state
  rw [(pass.atNode idx).before] at state
  have good : Joins.Good (fun _ => True) dest :=
    Option.some.inj (Option.some.inj state) ▸ (pass.goodAt idx).1
  refine ⟨good, ?_⟩
  intro x mem valid
  obtain ⟨_, belongs, name, before, keep⟩ := retained x mem valid
  obtain ⟨h, hm, rfl⟩ := List.mem_map.mp belongs
  rw [Holder.atHeader_name] at name
  rw [Holder.atHeader_invalid] at before
  obtain ⟨w, hit, tr, wit⟩ := pick h hm before
  obtain ⟨rootAt, places, atLoc, selection, qualifiedAt, typedAtLoc⟩ := wit.1
  have lookup : picked x.name = some w.loc := by
    unfold picked edgePick
    rw [← name, holders.lookup hm]
    simp [hit]
  have stored : store.root? (.binding d.f.act x.name) = some w.held := by
    rw [← name]
    exact rootAt
  have mark : h.targets.any (Loc.mayWord d.b) = true → x.targets.any (Loc.mayWord d.b) = true := by
    rw [← Joins.marks_atHeader j (reboundAt d.b j)]
    intro m
    obtain ⟨l, lm, marked⟩ := List.any_eq_true.mp m
    obtain ⟨z, zm, marked'⟩ := keep.1 (Joins.stable_mayWord d.b) ⟨l, lm, marked⟩
    exact List.any_eq_true.mpr ⟨z, zm, marked'⟩
  have qualified := qualified_moved name mark qualifiedAt
  have resolved := (holders.paths h hm w.loc atLoc).known
  by_cases rebound : x.name ∈ reboundAt d.b j
  · have converted := converted_member j atLoc name rebound
    obtain ⟨eqs, u, member, _, root, steps, holds, typed, _⟩ :=
      CaptureTransport.together (v := next) (picked := picked) (fun _ _ _ _ => rfl)
        lookup stored places resolved selection typedAtLoc converted keep
    have own := onEntry x mem u member
    exact ⟨⟨w.held, w.targets, u⟩,
      ⟨⟨stored, places, member, holds, qualified, typed⟩,
        TargetIdentities.reads_renewed stored places wf own (own.rebound rebound)⟩,
      h, hm, name, w, tr, root, fun _ => ⟨eqs, steps⟩, fun no => (no rebound).elim⟩
  · have unchanged : h.atHeader j (reboundAt d.b j) = h := by
      have no : ¬ (reboundAt d.b j).contains h.name = true := fun hit =>
        rebound (name ▸ List.contains_iff_mem.mp hit)
      unfold Holder.atHeader
      rw [ite_eq_right no]
    rw [unchanged] at keep
    have sameVals := ((carried x mem valid).2 rebound).1
    obtain ⟨u, member, root, steps, holds, typed, away⟩ := fixed_path wit resolved keep sameVals
    exact ⟨⟨w.held, w.targets, u⟩,
      ⟨⟨stored, places, member, holds, qualified, typed⟩,
        TargetIdentities.reads_renewed stored places wf (onEntry x mem u member) away⟩,
      h, hm, name, w, tr, root, fun yes => (rebound yes).elim, fun _ => ⟨steps, sameVals u member⟩⟩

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
      CaptureFresh.HolderLayouts d.R.tc rb dest next d.store rt d.f.act ∧
      (∀ n v, (n, v) ∈ reads → next (.at n) = v) ∧
      CaptureFresh.Renews d.b j reads old next ∧
      Paths (Arrived d j G entry next) d.R.tc next d.store rt d.f.act
        (TargetIdentities.renew j d.store d.f.act G) d.b dest := by
  obtain ⟨chosen, pick⟩ := choose_output d shape choices
  refine delivered_row_values d (G := G) (entry := entry) edge landed shape fresh same (SharesKept.ranges_after d)
    chosen ?_
  intro h mem valid
  obtain ⟨w, hit, tr⟩ := pick h mem valid
  exact ⟨w, hit, tr, tr.witness⟩

section Continuation

variable {C P : Type} [Code C P]

omit [DecidableEq Ty] in
private theorem continuation_edge {nodeOf : NodeMap P Ty} {fn : Nat} {node : Node Ty}
    {ctl : Control P} {n : P} (edge : Strands.ControlEdge nodeOf fn node ctl)
    (goes : n ∈ ctl.continuations) : Strands.EdgeTo nodeOf fn node n := by
  cases ctl <;> simp only [Control.continuations, List.mem_singleton, List.not_mem_nil] at goes
  all_goals first | contradiction | subst n
  all_goals first | exact edge.2 | exact edge.2.2 | exact edge.1 | exact False.elim edge

/-- The running row determines its own continuation, including the
resume point of an ordinary or host call. This is the store after the
row, before any effects of the control itself. -/
theorem continuation_values {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} {n : P}
    (reach : R.Reached m) (prior : R.AgreedRun m) (run : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl)
    (goes : n ∈ ctl.continuations) :
    ∃ fn j b node a out, ∃ site : SharesKept.At R m st f store evs ctl fn j b node a out,
      let d := SharesKept.contextOf reach prior run stack res site
      ∃ k dest, R.nodeOf n = some (fn, k) ∧ R.stateAt fn k = some dest ∧
        ∀ (G : TargetMap) (entry : Holder Ty → Loc Ty → Prop) (reads : List (Nat × Nat)),
          CaptureFresh.sourceShape b = true →
          (∀ i v, (i, v) ∈ reads → CaptureFresh.freshAt b k i = true) →
          (∀ i v w, (i, v) ∈ reads → (i, w) ∈ reads → v = w) →
          RowBinding.Choices entry R.tc (R.val m f) m.store (R.rootTy st.frames m.store) f.act G a →
          let rt := R.rootTy ({ f with point := n } :: callers) store
          ∃ next, FrameValues R.tc (R.pr fn) b k dest store rt f.act (R.val m f) next ∧
            CapturesCarried R.tc (reboundAt b k) dest (R.val m f) next store f.act ∧
            CaptureFresh.HolderLayouts R.tc (reboundAt b k) dest next store rt f.act ∧
            (∀ i v, (i, v) ∈ reads → next (.at i) = v) ∧
            CaptureFresh.Renews b k reads (R.val m f) next ∧
            Paths (Arrived d k G entry next) R.tc next store rt f.act
              (TargetIdentities.renew k store f.act G) b dest := by
  obtain ⟨fn, j, b, node, a, out, site⟩ := SharesKept.at_of reach run res
  let d := SharesKept.contextOf reach prior run stack res site
  obtain ⟨k, dest, point, edge, state, _⟩ :=
    HostSites.onward d (continuation_edge (RowControl.control_edge d) goes)
  refine ⟨fn, j, b, node, a, out, site, k, dest, point, state, ?_⟩
  intro G entry reads shape fresh same choices rt
  have types : rt = R.rootTy st.frames store := by
    unfold rt
    rw [stack]
    exact congrFun (stackRootTy_point (prog := R.prog) (f := f) (callers := callers)
      site.point point) store
  rw [types]
  exact selected_row_values d edge state shape fresh same choices

end Continuation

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
      g'.readAct (old g.readAct) (CapturePrefix.nextValues m n old renewed g'.readAct) ∧
    ∀ h ∈ a.holders, h.invalid = none → ∀ held, n.store.root? (.binding g'.readAct h.name) = some held →
      held.intoFrozen = false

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
    (ordinary : ∀ fn b, prog[fn]? = some b → CaptureFresh.ordinaryTargets tc (pr fn) b = true)
    (landings : FrameLandings c env tc pr prog nodeOf m n src old renewed) :
    CapturesKeptOn c env tc pr prog nodeOf val m n src := by
  intro t t' st st' g g' reach none active step before mem after same
  have landed := landings t t' st st' g g' reach none active step before mem after same
  refine ⟨?_, ?_, ?_⟩
  · intro rest top fn j b a point body settled
    rw [sourceValues, targetValues]
    obtain ⟨values, outside⟩ := landed (.inl ⟨rest, top⟩) fn j b a point body settled
    have both := values.carried settled
    exact ⟨both.1, both.2.full (CaptureFresh.ordinary_at (ordinary fn b body) settled) outside⟩
  · intro rest head rest' stack stack' pending fn j b a point body settled
    rw [sourceValues, targetValues]
    obtain ⟨values, outside⟩ :=
      landed (.inr ⟨rest, head, rest', stack, stack', pending⟩) fn j b a point body settled
    have both := values.carried settled
    exact ⟨both.1, both.2.full (CaptureFresh.ordinary_at (ordinary fn b body) settled) outside⟩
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
    (supplied : ∀ pt a, own.nodeOf.supplied pt = some a →
      own.nodeOf pt = none ∧ calls.supplied pt = some (vm.name a.fn) ∧
        (a.entry = true ↔ calls.entry (vm.name a.fn) = some pt))
    (marked : ∀ pt name, calls.supplied pt = some name → ∃ a, own.nodeOf.supplied pt = some a)
    {ms : Nat → Machine P} {sources : Nat → StepSource} {n : Nat}
    (start : ms 0 = Machine.start own.code)
    (steps : ∀ i < n, stepAt own.code own.env (ms i) (sources i) = some (ms (i + 1)))
    (initial : ActId → Valuation) (renew : Nat → (ActId → Valuation) → ActId → Valuation)
    (outside : Machine P → Frame P → Valuation)
    (ordinary : ∀ fn b, own.prog[fn]? = some b → CaptureFresh.ordinaryTargets own.tc (own.pr fn) b = true)
    (landings : ∀ i < n, let old := CapturePrefix.valuesAlong ms initial renew i
      FrameLandings own.code own.env own.tc own.pr own.prog own.nodeOf (ms i) (ms (i + 1))
        (sources i) old (renew i old)) :
    let values := fun i (f : Frame P) => CapturePrefix.valuesAlong ms initial renew i f.readAct
    let val := CapturePrefix.valuation ms n values outside
    (∀ i < n, CapturesKeptOn own.code own.env own.tc own.pr own.prog own.nodeOf val
      (ms i) (ms (i + 1)) (sources i)) ∧
    RunsAgree vm own.nodeOf { calls with val } val := by
  have run : RunTo own.code own.env ms n := ⟨start, fun i hi => ⟨sources i, steps i hi⟩⟩
  refine ⟨?_, CapturePrefix.views_agree own calls vm ownToCall callToOwn supplied marked ms n _ outside⟩
  intro i hi
  have old := CapturePrefix.valuation_at run (Nat.le_of_lt hi)
    (fun j (f : Frame P) => CapturePrefix.valuesAlong ms initial renew j f.readAct) outside
  have next := CapturePrefix.valuation_at run (Nat.succ_le_of_lt hi)
    (fun j (f : Frame P) => CapturePrefix.valuesAlong ms initial renew j f.readAct) outside
  exact captures_kept_on (congrFun old) (congrFun next) ordinary (landings i hi)

end Kernel.CaptureArrival
