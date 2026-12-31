module

public import Whitefoot.TypeProof.TypingState

/-! # The stage filters of chapter 6

Inventory is a separate judgment. Every report of moduleChecks must reach
one of the other two judgments, including reports from nested checks. -/

@[expose] public section


namespace Kernel.ReportStages

open TypingState (Stages)
open Modules (DeclView ModId)

variable {α : Type} {xs ys : List Staged}

abbrev AtStage (x : Staged) : Prop := x.1 = .resolution ∨ x.1 = .semantic

abbrev Optional (o : Option Staged) : Prop :=
  ∀ x, o = some x → AtStage x

private theorem empty : Stages [] := by simp [Stages]

private theorem cons {x : Staged} (h : AtStage x) (hs : Stages xs) : Stages (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | mem
  · exact h
  · exact hs _ mem

private theorem append (h : Stages xs) (k : Stages ys) : Stages (xs ++ ys) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (k x)

private theorem filter (p : Staged → Bool) (h : Stages xs) : Stages (xs.filter p) :=
  fun x hx => h x (List.mem_filter.mp hx).1

private theorem flat (l : List α) {f : α → List Staged} (h : ∀ a, Stages (f a)) :
    Stages (l.flatMap f) := by
  intro x hx
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hx
  exact h a x ha

private theorem mapped (l : List α) {f : α → Staged} (h : ∀ a, AtStage (f a)) :
    Stages (l.map f) := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact h a

private theorem filtered (l : List α) {f : α → Option Staged} (h : ∀ a, Optional (f a)) :
    Stages (l.filterMap f) := by
  intro x hx
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hx
  exact h a x ha

private theorem optList {o : Option Staged} (h : Optional o) : Stages o.toList := by
  cases o with
  | none => exact empty
  | some x => exact cons (h x rfl) empty

private theorem optNone : Optional none := by simp [Optional]

private theorem optSome {x : Staged} (h : AtStage x) : Optional (some x) :=
  fun _ eq => Option.some.inj eq ▸ h

private theorem optMap (o : Option α) {f : α → Staged} (h : ∀ a, AtStage (f a)) :
    Optional (o.map f) := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact h a

private theorem optBind (o : Option α) {f : α → Option Staged} (h : ∀ a, Optional (f a)) :
    Optional (o.bind f) := by
  intro x hx
  obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp hx
  exact h a x ha

private theorem resolution (r : Modules.Rejection) : AtStage (.resolution, r) := .inl rfl
private theorem semantic (r : Modules.Rejection) : AtStage (.semantic, r) := .inr rfl

/-- Follow the operations that collect reports before splitting on the
conditions that produce them. Neither payloads nor predicates need evaluation. -/
local syntax "stage_step" : tactic
local macro_rules
  | `(tactic| stage_step) => `(tactic| first
      | with_reducible exact empty
      | with_reducible exact resolution _
      | with_reducible exact semantic _
      | with_reducible exact optNone
      | with_reducible refine cons ?_ ?_
      | with_reducible refine append ?_ ?_
      | with_reducible refine filter _ ?_
      | with_reducible refine flat _ (fun _ => ?_)
      | with_reducible refine mapped _ (fun _ => ?_)
      | with_reducible refine filtered _ (fun _ => ?_)
      | with_reducible refine optList ?_
      | with_reducible refine optSome ?_
      | with_reducible refine optMap _ (fun _ => ?_)
      | with_reducible refine optBind _ (fun _ => ?_)
      | dsimp only [Option.bind_eq_bind]
      | split)

private theorem lookupStages (sc : NameScope) (u : NameUse) : Stages (lookupFault sc u) := by
  unfold lookupFault
  repeat' stage_step

private theorem constStages (sc : NameScope) : Stages (constResolution sc) := by
  unfold constResolution
  repeat' first | with_reducible exact lookupStages _ _ | stage_step

private theorem groupStages (sc : NameScope) (d : DeclView) : Stages (groupFaults sc d) := by
  unfold groupFaults
  repeat' first | with_reducible exact lookupStages _ _ | stage_step

private theorem bindingStages (sc : NameScope) (d : DeclView) : Stages (bindingFaults sc d) := by
  unfold bindingFaults
  repeat' stage_step

private theorem cycleStages (ds : List (NameScope × DeclView)) : Stages (bindingCycles ds) := by
  unfold bindingCycles
  repeat' stage_step

private theorem fnArgNameStages (sc : NameScope) (q : Modules.Path) (pt : Point)
    (s qual : Modules.Site) (args : List Modules.TyW) (miss : Miss) :
    Stages (fnArgNameFaults sc q pt s qual args miss) := by
  unfold fnArgNameFaults
  repeat' stage_step

private theorem entryArgStages (sc : NameScope) (inv : Inventory) (e : Modules.BindEntry) :
    Stages (entryArgumentFaults sc inv e) := by
  unfold entryArgumentFaults
  repeat' first | with_reducible exact fnArgNameStages _ _ _ _ _ _ _ | stage_step

private theorem entryStages (sc : NameScope) (d : DeclView) : Stages (entryFaults sc d) := by
  unfold entryFaults
  repeat' stage_step

private theorem rawStages (sc : NameScope) (inv : Inventory) (pt : Point) (s : Modules.Site)
    (q : Modules.Path) (k a : Nat) (ts : Modules.TyW) (qual : Option Modules.Site) :
    Stages (rawArgFaults sc inv pt s q k a ts qual) := by
  unfold rawArgFaults
  repeat' first | with_reducible exact fnArgNameStages _ _ _ _ _ _ _ | stage_step

private theorem refineArgumentsStages (sc csc : NameScope) (pt : Point) (args : List (Modules.TyW × Modules.Site)) :
    Stages (refineArguments sc csc pt args) := by
  unfold refineArguments
  repeat' stage_step

private theorem refinementStages (sc : NameScope) (i : Nat) (c : Modules.CallW) :
    Stages (rawArgRefinement sc i c) := by
  unfold rawArgRefinement
  repeat' first | with_reducible exact refineArgumentsStages _ _ _ _ | stage_step

private theorem nestedRefinementStages (sc : NameScope) (pt : Point) (ordinal : Nat)
    (s : Modules.Site) (q : Modules.Path) (k a : Nat) (rest : Modules.TyW) :
    Stages (nestedArgRefinement sc pt ordinal s q k a rest) := by
  unfold nestedArgRefinement
  repeat' first | with_reducible exact refineArgumentsStages _ _ _ _ | stage_step

private theorem rawAll (sc : NameScope) (inv : Inventory) (d : DeclView) : Stages (rawArgsOf sc inv d) := by
  unfold rawArgsOf
  repeat' first
    | with_reducible exact rawStages _ _ _ _ _ _ _ _ _
    | with_reducible exact refinementStages _ _ _
    | with_reducible exact nestedRefinementStages _ _ _ _ _ _ _ _
    | stage_step

private theorem writtenStages (sc : NameScope) (inv : Inventory) :
    Stages (writtenType8Faults sc inv) := by
  unfold writtenType8Faults
  repeat' stage_step

private theorem applicationStages (sc : NameScope) (d : DeclView) :
    Stages (applicationFaults sc d) := by
  unfold applicationFaults introductionFault
  repeat' first
    | with_reducible exact typeApplicationStage _ _ _ _ _
    | stage_step

private theorem initializerStages (sc : NameScope) (inv : Inventory) :
    Stages (initializerArgumentFaults sc inv) := by
  unfold initializerArgumentFaults
  apply flat
  intro c
  have ok := TypingState.resolveStages (TCtx.of sc inv) none c
  generalize Id.run ((resolveCallee (TCtx.of sc inv) none c).run {}) = pair at ok ⊢
  obtain ⟨found, st⟩ := pair
  repeat' first | exact ok | exact .inr rfl | stage_step

private theorem boundStages (sc : NameScope) (inv : Inventory) (d : DeclView) :
    Stages (applicationBoundFaults sc inv d) := by
  intro x hx
  unfold applicationBoundFaults at hx
  dsimp only at hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact .inr rfl

private theorem argumentStages (sc : NameScope) (inv : Inventory) (typed : List Staged)
    (h : Stages typed) : Stages (argumentReports sc inv typed) := by
  unfold argumentReports
  repeat' first
    | with_reducible exact h
    | with_reducible exact constStages _
    | with_reducible exact groupStages _ _
    | with_reducible exact applicationStages _ _
    | with_reducible exact boundStages _ _ _
    | with_reducible exact entryArgStages _ _ _
    | with_reducible exact bindingStages _ _
    | with_reducible exact entryStages _ _
    | with_reducible exact rawAll _ _ _
    | with_reducible exact initializerStages _ _
    | with_reducible exact writtenStages _ _
    | stage_step

private theorem fnStages (es : List L3.Dependency) (m : ModId) :
    Stages (L3.WrittenGraph.faults es m) := by
  unfold L3.WrittenGraph.faults
  apply flat
  rintro ⟨e, i, a⟩
  exact mapped _ fun _ => .inr rfl

private theorem const2Stage (inv : Inventory) (cp : ConstProgram)
    {rule st site payload repair} (h : judgeConst2 inv cp = .reject rule st site payload repair) :
    st = .resolution ∨ st = .semantic := by
  simp only [judgeConst2] at h
  repeat' first | contradiction | (cases h; first | exact .inl rfl | exact .inr rfl) | split at h

private theorem constReportStages (inv : Inventory) (ds : List (Modules.FileId × DeclView))
    (written : List (String × Modules.Site)) (cp : ConstProgram) :
    Stages (constReports inv ds written cp) := by
  unfold constReports
  dsimp only
  split
  · rename_i h
    exact cons (const2Stage _ _ h) empty
  · exact empty

private theorem paramStages (sc : NameScope) : Stages (constParamFaults sc) := by
  refine flat _ fun g y hy => ?_
  dsimp only at hy
  repeat' split at hy
  all_goals first
    | (obtain rfl := List.mem_singleton.mp hy; exact .inr rfl)
    | exact absurd hy List.not_mem_nil

theorem checks (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (inv : Inventory) (ds : List (ModId × Modules.FileId × DeclView)) (order : Modules.FileId → Nat) :
    Stages (moduleChecks pr l3 p m inv ds order).staged := by
  simp only [ModuleChecks.staged, moduleChecks]
  refine append (append (append (append ?_ (cycleStages _)) ?_) ?_) (fnStages _ _)
  · intro x hx
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨sc, d⟩, _, rfl⟩ := List.mem_map.mp ha
    revert hx
    refine append (append (append ?_ ?_) ?_) (paramStages sc) x
    · exact argumentStages sc _ _ (TypingState.declarationOutputs sc _).1
    · exact flat _ fun a y hy => .inr (a.faultStage y hy)
    · exact mapped _ fun _ => .inr rfl
  · exact mapped _ fun _ => .inr rfl
  · unfold ModuleChecks.const2
    split <;> exact constReportStages _ _ _ _

end Kernel.ReportStages
