module

public import Whitefoot.TypeProof.Closure
public import Whitefoot.TypeProof.EntryViews
public import Whitefoot.TypeProof.ModuleReports

/-!
# Entry checks under a change of entries, L3 piece 14's part 5

The closure walk reads the calls of definitions. The schedule reads the
program after hiding its entry list. Each inspection reads a definition
or an available signature, the names it resolves and the inventory.
Replacing the graph's entries changes none of these, so the run lists the
same functions, inspections and reports, and its schedule ends at the
same fuel [MOD-9].
-/

@[expose] public section


namespace Kernel
namespace EntryChange

open Modules (Program Params EntryDecl withEntries ModId FileId DeclRef DeclView Inst TyW
  ConstW Rejection)

/-! ## Calls and the closure walk -/

section Calls

variable (p : Program) (es : List EntryDecl)

theorem ownRootEq : (withEntries p es).ownRoot = p.ownRoot :=
  (sameData p es).ownRootEq

theorem implRecordsEq (m : ModId) : (withEntries p es).implRecords m = p.implRecords m := by
  simp only [Program.implRecords, (sameData p es).recordsOfEq, (sameData p es).bundleModuleEq]

theorem definitionOfEq (r : DeclRef) :
    Modules.definitionOf (withEntries p es) r = Modules.definitionOf p r := by
  cases r with
  | prel _ => rfl
  | decl n name => simp only [Modules.definitionOf, implRecordsEq, viewEq]

theorem resolveFnEq (pr : Params) (m : ModId) (f : FileId) (q : Modules.Path) :
    Modules.resolveFn pr (withEntries p es) m f q = Modules.resolveFn pr p m f q := by
  simp only [Modules.resolveFn, pathEq]

theorem callsOfEq (pr : Params) (i : Inst) :
    Modules.callsOf pr (withEntries p es) i = Modules.callsOf pr p i := by
  have step (m : ModId) (f : FileId) :
      Modules.stepOf pr (withEntries p es) m f i = Modules.stepOf pr p m f i := by
    funext c
    simp only [Modules.stepOf, resolveFnEq]
  simp only [Modules.callsOf, definitionOfEq, step]

theorem succsOfEq (pr : Params) (i : Inst) :
    Modules.succsOf pr (withEntries p es) i = Modules.succsOf pr p i := by
  simp only [Modules.succsOf, callsOfEq]

theorem closureLoopEq (pr : Params) (n : Nat) (qs : List Nat) (vs : List (Inst × Option Nat)) :
    Modules.closureLoop pr (withEntries p es) n qs vs = Modules.closureLoop pr p n qs vs := by
  induction n generalizing qs vs with
  | zero => cases qs <;> rfl
  | succ n ih =>
    cases qs with
    | nil => rfl
    | cons q qs => simp only [Modules.closureLoop, succsOfEq, ih]

theorem closureEq (pr : Params) (fuel : Nat) (r : DeclRef) :
    Modules.closure pr fuel (withEntries p es) r = Modules.closure pr fuel p r := by
  simp only [Modules.closure, closureLoopEq]

theorem requestingCallEq (pr : Params) (vs : List (Inst × Option Nat)) (k : Nat) :
    L3.requestingCall pr (withEntries p es) vs k = L3.requestingCall pr p vs k := by
  simp only [L3.requestingCall, callsOfEq]

end Calls

/-! ## Lists built step by step -/

theorem foldMap {α β : Type} (F F' : Nat × List (List β) → α → Nat × List (List β)) (g : β → β)
    (h : ∀ acc it, F' (acc.1, acc.2.map (List.map g)) it =
      ((F acc it).1, (F acc it).2.map (List.map g)))
    (xs : List α) (acc : Nat × List (List β)) :
    xs.foldl F' (acc.1, acc.2.map (List.map g)) =
      ((xs.foldl F acc).1, (xs.foldl F acc).2.map (List.map g)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, h, ih]

theorem flatRev {β : Type} (g : β → β) (L : List (List β)) :
    (L.map (List.map g)).reverse.flatten = L.reverse.flatten.map g := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.map_append, ih]

/-- A list gathered in reverse by a fold whose steps commute with `g`. -/
theorem stepsMap {α β : Type} (F F' : Nat × List (List β) → α → Nat × List (List β)) (g : β → β)
    (h : ∀ acc it, F' (acc.1, acc.2.map (List.map g)) it =
      ((F acc it).1, (F acc it).2.map (List.map g)))
    (xs : List α) (s : Nat) :
    (xs.foldl F' (s, [])).2.reverse.flatten = ((xs.foldl F (s, [])).2.reverse.flatten).map g :=
  (congrArg (fun r => r.2.reverse.flatten) (foldMap F F' g h xs (s, []))).trans (flatRev g _)

theorem zipMap {α β γ : Type} (f : β → γ) : ∀ (xs : List α) (l : List β),
    xs.zip (l.map f) = (xs.zip l).map fun x => (x.1, f x.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: l => by
    simp only [List.map_cons, List.zip_cons_cons, zipMap f xs l]

theorem indexedMap {α β : Type} (f : α → β) (l : List α) :
    Modules.indexed (l.map f) = (Modules.indexed l).map fun x => (x.1, f x.2) := by
  simp only [Modules.indexed, List.length_map, zipMap]

/-! ## Const arguments at an instance

A const argument's slot keeps the scope it is written in, so the slots
of a scope in the new program are the old slots with their scopes moved
into the new program. Nothing a slot's check reads differs between the two
scopes. -/

section Slots

variable (es : List EntryDecl) (sc : NameScope)

/-- A step whose scope is read in the program with the new entries. -/
def stepIn : ConstStep → ConstStep
  | .direct tok c => .direct tok c
  | .binding tok src k => .binding tok (inScope es src) k
  | .other => .other

/-- A slot whose source is read in the program with the new entries. -/
def slotIn (s : ConstSlot) : ConstSlot :=
  { s with source := inScope es s.source }

theorem nominalParamsEq (q : Modules.Path) (pt : Point) :
    nominalParams (inScope es sc) q pt = nominalParams sc q pt := by
  simp only [nominalParams, lookupEq, scopeOfEq]
  split
  · cases scopeOf sc ‹DeclRef› ‹DeclView› <;> simp only [Option.map_some, Option.map_none, paramsEq]
  all_goals rfl

theorem functionParamsEq (u : NameUse) : functionParams (inScope es sc) u = functionParams sc u := by
  simp only [functionParams, lookupEq, scopeOfEq, Option.map_map, Function.comp_def, paramsEq, scL3]

theorem constStepsEq (pt : Point) (start : Nat) (items : List TyW) :
    constSteps (inScope es sc) pt start items = (constSteps sc pt start items).map (stepIn es) := by
  simp only [constSteps]
  refine stepsMap _ _ (stepIn es) ?_ items start
  intro acc it
  simp only [List.map_cons, Prod.mk.injEq, List.cons.injEq, and_true, true_and]
  rcases it with _ | ⟨tok, rest⟩
  · rfl
  · cases tok with
    | prim _ => rfl
    | fnArg _ _ _ => rfl
    | run => rfl
    | const c => cases rest <;> rfl
    | name q k =>
      simp only [constItemSteps, groupTargetEq, introductionOfEq, forwardedEq, scopeOfEq]
      cases groupTarget sc pt default q with
      | none => rfl
      | some t =>
        cases t with
        | binding r b =>
          try dsimp only
          cases scopeOf sc r b with
          | none => cases b.bindsTo <;> rfl
          | some src =>
            cases b.bindsTo with
            | none => rfl
            | some x =>
              obtain ⟨target, _⟩ := x
              simp only [Option.map_some, nominalParamsEq, List.map_append, List.map_map,
                List.map_replicate] <;> rfl
        | iface r _ =>
          try dsimp only
          cases takeItems (rest.length + 1) k rest with
          | none => rfl
          | some x =>
            obtain ⟨args, tail⟩ := x
            cases tail with
            | cons _ _ => rfl
            | nil =>
              try dsimp only
              cases introductionOf sc r args with
              | none => rfl
              | some y =>
                obtain ⟨gi, g⟩ := y
                simp only [List.map_append, List.map_map, List.map_replicate]
                congr 1
                · apply List.map_congr_left
                  intro x _
                  obtain ⟨j, a⟩ := x
                  rcases a with _ | ⟨_ | _ | _ | _ | _, _ | _⟩ <;> rfl
                all_goals rfl

theorem bindingConstFromEq (n : Nat) (seen : List L3.FullArguments.Key) (src : NameScope) (j : Nat) :
    bindingConstFrom n seen (inScope es src) j =
      (bindingConstFrom n seen src j).map fun x => (inScope es x.1, x.2) := by
  induction n generalizing seen src j with
  | zero => rfl
  | succ n ih =>
    have same : L3.FullArguments.key (inScope es src) = L3.FullArguments.key src := rfl
    simp only [bindingConstFrom, scDecl, constStepsEq, same]
    by_cases hs : L3.FullArguments.key src ∈ seen
    · simp only [hs, ↓reduceIte, Option.map_none]
    · simp only [hs, ↓reduceIte]
      cases src.d.bindsTo with
      | none => rfl
      | some y =>
        obtain ⟨w, args⟩ := y
        simp only [Option.bind_eq_bind, Option.bind_some, List.getElem?_map]
        cases (constSteps src none 1 args)[j]? with
        | none => rfl
        | some s =>
          cases s with
          | direct tok c => rfl
          | binding t nxt k => exact ih _ nxt k
          | other => rfl

theorem bindingConstEq (n : Nat) (src : NameScope) (j : Nat) :
    bindingConst n (inScope es src) j = (bindingConst n src j).map fun x => (inScope es x.1, x.2) :=
  bindingConstFromEq es n [] src j

theorem applicationSlotsEq (pt : Point) (parent : Modules.Site) (root head : Nat) (ps : List XParam)
    (items : List TyW) :
    applicationSlots (inScope es sc) pt parent root head ps items =
      (applicationSlots sc pt parent root head ps items).map (slotIn es) := by
  simp only [applicationSlots, constStepsEq, indexedMap, List.filterMap_map, List.map_filterMap]
  apply congrArg (fun f => (Modules.indexed (constSteps sc pt (head + 1) items)).filterMap f)
  funext x
  obtain ⟨j, s⟩ := x
  cases s with
  | direct tok c => rfl
  | binding tok src k =>
    simp only [Function.comp_apply, stepIn, stepSlot, scDecl, scProgram, bindingBoundEq, bindingConstEq]
    cases bindingConst (L3.FullArguments.bound sc.p) src k with
    | none => rfl
    | some y =>
      obtain ⟨o, t, c⟩ := y
      rfl
  | other => rfl

theorem slotsInEq (pt : Point) (site : Modules.Site) (root head : Nat) (w : TyW) :
    slotsIn (inScope es sc) pt site root head w = (slotsIn sc pt site root head w).map (slotIn es) := by
  induction w generalizing head with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | name q k =>
      simp only [slotsIn, slotsAt, List.map_append, ih, groupTargetEq, nominalParamsEq, applicationSlotsEq]
      congr 1
      split <;> (try split) <;> (try split) <;> rfl
    | fnArg q k a =>
      cases a with
      | zero =>
        simp only [slotsIn, slotsAt, List.map_append, ih, functionParamsEq, applicationSlotsEq]
        congr 1
        split <;> (try split) <;> rfl
      | succ => simp [slotsIn, slotsAt, ih]
    | prim _ => simp only [slotsIn, List.map_append, ih] <;> rfl
    | const _ => simp only [slotsIn, List.map_append, ih] <;> rfl
    | run => simp only [slotsIn, List.map_append, ih] <;> rfl

theorem constSlotsEq (d : DeclView) :
    d.constSlots (inScope es sc) = (d.constSlots sc).map (slotIn es) := by
  simp only [Modules.DeclView.constSlots, List.map_flatMap]
  apply congrArg (fun f => (Modules.indexed d.constRoots).flatMap f)
  funext x
  obtain ⟨root, pt, w, s⟩ := x
  exact slotsInEq es sc pt s root 0 w

theorem ctermSymbolicEq (pt : Point) (site : Modules.Site) :
    ctermSymbolic (inScope es sc) pt site = ctermSymbolic sc pt site := by
  funext t
  cases t <;> simp only [ctermSymbolic, lookupEq]

theorem constNameIntEq (pt : Point) (site : Modules.Site) :
    constNameInt (inScope es sc) pt site = constNameInt sc pt site := by
  funext s
  simp only [constNameInt, lookupEq, constIntEq]

theorem const4FaultEq (pt : Point) (site : Modules.Site) (ty : Option Ty) (c : ConstW) (a : CArg) :
    const4Fault (inScope es sc) pt site ty c a = const4Fault sc pt site ty c a := by
  simp only [const4Fault, constNameIntEq]

theorem localQuestionsEq (ρ : List CArg) :
    L3.localConstQuestions (inScope es sc) ρ = L3.localConstQuestions sc ρ := by
  simp only [L3.localConstQuestions, scDecl, constSlotsEq, List.filterMap_map]
  apply congrArg (fun f => (sc.d.constSlots sc).filterMap f)
  funext slot
  simp only [Function.comp_apply, slotIn, ctermSymbolicEq, constEq, const4FaultEq]

theorem constQuestionsEq (ρ : List CArg) :
    L3.constQuestions (inScope es sc) ρ = L3.constQuestions sc ρ := by
  simp only [L3.constQuestions, scDecl, localQuestionsEq, groupScopeEq]
  apply congrArg (fun f => L3.localConstQuestions sc ρ ++ sc.d.header.generics.flatMap f)
  funext g
  cases groupScope sc g with
  | none => rfl
  | some a =>
    obtain ⟨r, isc⟩ := a
    simp only [Option.map_some, localQuestionsEq]

theorem placesAt (inv : Inventory) :
    fnPlaces (typeDecl (inScope es sc) inv).2 = fnPlaces (typeDecl sc inv).2 := by
  show fnPlaces (typeDeclState (inScope es sc) inv).2 = fnPlaces (typeDeclState sc inv).2
  rw [typeDeclEq]
  exact placesEq es _

theorem untypedEntries (p : Program) :
    (withEntries p es).untyped = withEntries p.untyped es := by
  cases h : p.main <;> simp [withEntries, Modules.Program.untyped, h]

theorem untypedForms {p : Program} (h : L3.GraphForms p) : L3.GraphForms p.untyped := by
  have same : L3.GraphForms p.untyped = L3.GraphForms p := by
    cases main : p.main <;>
      simp only [L3.GraphForms, show p.untyped.main = p.main from rfl, main,
        ReportModules.formation]
  exact same.symm ▸ h

theorem instanceScopeEq (p : Program) (pr : Params) (l3 : L3Params) (r : DeclRef) :
    L3.instanceScope pr l3 (withEntries p es) r =
      (L3.instanceScope pr l3 p r).map (inScope es) := by
  simp only [L3.instanceScope, definitionOfEq, ofEq, boundaryScopeEq]
  cases Modules.definitionOf p r with
  | none => rfl
  | some x => obtain ⟨m, f, d⟩ := x; rfl

/-- The instance selects the same definition or callable declaration.
Both its const checks and its ordered placement questions agree. -/
theorem instanceCheckEq (p : Program) (pr : Params) (l3 : L3Params)
    (hi : Inventory.ofProgram pr l3 (withEntries p.untyped es) = Inventory.ofProgram pr l3 p.untyped)
    (i : Inst) :
    chapter6InstanceCheck pr l3 (withEntries p es) i = chapter6InstanceCheck pr l3 p i := by
  simp only [chapter6InstanceCheck, untypedEntries, instanceScopeEq, hi]
  cases L3.instanceScope pr l3 p.untyped i.fn with
  | none => rfl
  | some src => simp only [Option.map_some, scDecl, constQuestionsEq, declarationQuestionsAt]

/-! ## Nominal requests -/

/-- A request as the schedule of `entryChecks` hands it to an inspection:
its scope is read in the program `src`. -/
def setScope (src : Program) (d : L3.NominalDemand) : L3.NominalDemand :=
  d.inProgram src

/-- A request whose scope is read in the program with the new entries. -/
def shift (d : L3.NominalDemand) : L3.NominalDemand :=
  { d with scope := inScope es d.scope }

theorem setScopeShift (p : Program) (d : L3.NominalDemand) :
    setScope (withEntries p es) d = shift es (setScope p d) := rfl

theorem nominalFaultsEq (inv : Inventory) (d : L3.NominalDemand) :
    L3.nominalFaults inv (shift es d) = L3.nominalFaults inv d := by
  simp only [L3.nominalFaults, shift, nominalPlacementQuestionsEq, constQuestionsEq]

theorem nominalQuestionsEq (p : Program) (inv : Inventory) (fn : DeclRef) (d : L3.NominalDemand) :
    L3.nominalQuestions inv fn (setScope (withEntries p es) d) =
      L3.nominalQuestions inv fn (setScope p d) := by
  rw [setScopeShift]
  simp only [L3.nominalQuestions, nominalFaultsEq] <;> rfl

end Slots

/-! ## Runs -/

theorem arrayMapGet {α β : Type} (g : α → β) (V : Array α) (k : Nat) :
    (V.map g)[k]? = V[k]?.map g := by
  first
  | (simp; done)
  | rw [← Array.getElem?_toList, Array.toList_map, List.getElem?_map, Array.getElem?_toList]

/-- Two runs over the same closure and the same schedule, each handing the
visits to its inspections in its own form, give the same trace when the
inspections agree and the forms keep each request's term and site. -/
theorem traceEq (C C' : Modules.InstanceChecks L3.NominalDemand) (P P' : Program)
    (vs : List (Inst × Option Nat)) (V : Array (List L3.NominalDemand))
    (f f' : L3.NominalDemand → L3.NominalDemand)
    (hn : ∀ k i, C.inspect P vs k i none = C'.inspect P' vs k i none)
    (hs : ∀ k i d, C.inspect P vs k i (some (f d)) = C'.inspect P' vs k i (some (f' d)))
    (hd : ∀ d, (f d).term = (f' d).term ∧ (f d).request = (f' d).request) :
    L3.inspectionTrace (Modules.inspectVisits C P vs (V.map (List.map f))) =
      L3.inspectionTrace (Modules.inspectVisits C' P' vs (V.map (List.map f'))) := by
  simp only [L3.inspectionTrace, Modules.inspectVisits, List.map_map]
  apply List.map_congr_left
  intro x _
  obtain ⟨k, i, parent⟩ := x
  simp only [Function.comp_apply, arrayMapGet, hn]
  cases V[k]? with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Option.getD_some, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp_apply, hs, (hd d).1, (hd d).2]

/-- The reports a trace lists, in order. -/
def traceReports {α β : Type} (t : List (List Rejection × List (α × β × List Rejection))) :
    List Rejection :=
  t.flatMap fun row => row.1 ++ row.2.flatMap fun x => x.2.2

theorem reportsOfTrace (run : Modules.EntryRun L3.NominalDemand) :
    run.reports = traceReports (L3.inspectionTrace run) := by
  obtain ⟨fs, rows⟩ := run
  simp only [Modules.EntryRun.reports, traceReports, L3.inspectionTrace]
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨fn, visits⟩ := row
    simp only [List.flatMap_cons, List.map_cons, ih]
    congr 2
    induction visits with
    | nil => rfl
    | cons x xs ih2 =>
      obtain ⟨d, rs⟩ := x
      simp only [List.flatMap_cons, List.map_cons, ih2]

theorem runIs {α : Type} (pr : Params) (fuel : Nat) (C : Modules.InstanceChecks α) (P : Program)
    (fn : DeclRef) :
    Modules.runEntry pr fuel C P fn =
      Modules.inspectVisits C P (Modules.closure pr fuel P fn)
        (C.schedule fuel P (Modules.closure pr fuel P fn)).1 := rfl

theorem endsIs {α : Type} (pr : Params) (fuel : Nat) (C : Modules.InstanceChecks α) (P : Program)
    (e : EntryDecl) :
    Modules.scheduleEnds pr fuel C P e =
      (C.schedule fuel P (Modules.closure pr fuel P (Modules.entryFunction P.ownRoot e))).2 := rfl

theorem scheduleIs (visit : L3.NominalVisits) (pr : Params) (l3 : L3Params) (src : Program)
    (fuel : Nat) (P : Program) (vs : List (Inst × Option Nat)) :
    (L3.entryChecks visit pr l3 src).schedule fuel P vs =
      ((visit pr l3 fuel (withEntries src []) vs).1.map (List.map (setScope src)),
        (visit pr l3 fuel (withEntries src []) vs).2) := rfl

end EntryChange

open EntryChange in
theorem allEntryChecksIndependent : AllEntryChecksIndependent := by
  intro visit pr fuel l3 p es e
  dsimp only
  intro hp hq
  have views := typedViewsEntryFree pr l3 p es hp hq
  try dsimp only at views
  obtain ⟨hi, ht, _⟩ := views
  have hT : Inventory.ofProgram pr l3 (Modules.withEntries (p.typed pr l3).untyped es) =
      Inventory.ofProgram pr l3 (p.typed pr l3).untyped := by
    rw [L3.untypedTyped]
    have forms := untypedForms hq
    rw [untypedEntries] at forms
    exact (typedViewsEntryFree pr l3 p.untyped es (untypedForms hp) forms).1.symm
  rw [ht, runIs, runIs, endsIs, endsIs, ownRootEq, closureEq, scheduleIs, scheduleIs, twice]
  generalize Modules.closure pr fuel (p.typed pr l3)
    (Modules.entryFunction (p.typed pr l3).ownRoot e) = vs
  generalize visit pr l3 fuel (Modules.withEntries p []) vs = V
  have hn : ∀ k i, (L3.entryChecks visit pr l3 p).inspect (p.typed pr l3) vs k i none =
      (L3.entryChecks visit pr l3 (Modules.withEntries p es)).inspect
        (Modules.withEntries (p.typed pr l3) es) vs k i none := by
    intro k i
    simp only [L3.entryChecks, instanceCheckEq es _ pr l3 hT, requestingCallEq]
  have hs : ∀ k i d, (L3.entryChecks visit pr l3 p).inspect (p.typed pr l3) vs k i
      (some (setScope p d)) =
      (L3.entryChecks visit pr l3 (Modules.withEntries p es)).inspect
        (Modules.withEntries (p.typed pr l3) es) vs k i
        (some (setScope (Modules.withEntries p es) d)) := by
    intro k i d
    simp only [L3.entryChecks, requestingCallEq, ← hi, nominalQuestionsEq]
  have trace := traceEq _ _ _ _ vs V.1 (setScope p) (setScope (Modules.withEntries p es)) hn hs
    (fun _ => ⟨rfl, rfl⟩)
  refine ⟨rfl, trace, ?_, rfl⟩
  rw [reportsOfTrace, reportsOfTrace]
  exact congrArg traceReports trace

end Kernel
