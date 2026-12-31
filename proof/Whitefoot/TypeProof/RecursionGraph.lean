module

public import Whitefoot.TypeProof.GraphEdges
public import Whitefoot.TypeProof.ExpansionSteps

/-! # FN-6's written graph read in another program (#1561)

A dependency, request, supply and template of the written graph holds
the scope it was written in. Reading every template's scope in another
program (`ModuleInput.onto`) reads every such scope there too, as long as
each template's written edges and calls through formals stay the same
(`Same`). FN-6's reports read a scope only through its module and its
expanded header, so they stay the same when the headers do. -/

@[expose] public section


namespace Kernel.L3.WrittenGraph

open Modules (ModId DeclRef Site)
open ModuleInput (onto)

section Lists
variable {α β γ δ : Type}

private theorem fm_congr {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      fm_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A flatMap over a mapped list, given each image as a mapped list. -/
private theorem fm_map {f : α → β} {F : β → List γ} {G : α → List δ} {g : δ → γ} :
    ∀ {l : List α}, (∀ x ∈ l, F (f x) = (G x).map g) → (l.map f).flatMap F = (l.flatMap G).map g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, h x List.mem_cons_self,
      fm_map fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem fm_comp {f : α → β} {F : β → List γ} {G : α → List γ} :
    ∀ {l : List α}, (∀ x ∈ l, F (f x) = G x) → (l.map f).flatMap F = l.flatMap G
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      fm_comp fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem fmap_map {f : α → β} {F : β → Option γ} {G : α → Option δ} {g : δ → γ} :
    ∀ {l : List α}, (∀ x ∈ l, F (f x) = (G x).map g) →
      (l.map f).filterMap F = (l.filterMap G).map g
  | [], _ => rfl
  | x :: xs, h => by
    have ih := fmap_map (l := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self]
    cases hg : G x with
    | none => exact ih
    | some v => exact congrArg (List.cons (g v)) ih

private theorem fmap_out {F : α → Option γ} {G : α → Option δ} {g : δ → γ} :
    ∀ {l : List α}, (∀ x ∈ l, F x = (G x).map g) → l.filterMap F = (l.filterMap G).map g
  | [], _ => rfl
  | x :: xs, h => by
    have ih := fmap_out (l := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self]
    cases hg : G x with
    | none => exact ih
    | some v => exact congrArg (List.cons (g v)) ih

private theorem fmap_comp {f : α → β} {F : β → Option γ} {G : α → Option γ} :
    ∀ {l : List α}, (∀ x ∈ l, F (f x) = G x) → (l.map f).filterMap F = l.filterMap G
  | [], _ => rfl
  | x :: xs, h => by
    have ih := fmap_comp (l := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self]
    cases hg : G x with
    | none => exact ih
    | some v => exact congrArg (List.cons v) ih

private theorem positions_map {xs : List α} {f : Nat → α → List β} {g : β → γ} :
    (Discovery.positions xs f).map g = Discovery.positions xs fun i a => (f i a).map g := by
  unfold Discovery.positions
  rw [List.map_flatMap]
  apply fm_congr
  intro i _
  cases hx : xs[i]? <;> rfl

end Lists

variable (q : Modules.Program)

/-- A template read in program `q`. -/
abbrev ontoT (t : Template) : Template := (t.1, onto q t.2)

abbrev ontoW (w : WrittenUse) : WrittenUse := (ontoT q w.1, w.2)

abbrev ontoSup (s : Supplier) : Supplier := (onto q s.1, s.2)

abbrev ontoS (x : Slot × Supplier) : Slot × Supplier := (x.1, ontoSup q x.2)

abbrev ontoR (r : Request) : Request := { r with owner := onto q r.owner }

abbrev ontoD (e : Dependency) : Dependency :=
  { e with scope := onto q e.scope, receiver := onto q e.receiver }

/-- Each template writes the same edges and calls the same formals when
read in `q`. -/
def Same (ts : List Template) : Prop :=
  ∀ t ∈ ts, edgesOf (ontoT q t).2 = edgesOf t.2 ∧
    Discovery.calls FullArguments.read (ontoT q t).2 = Discovery.calls FullArguments.read t.2

variable {q}

theorem atKey_ontoT (ts : List Template) (k : DeclRef) :
    atKey (ts.map (ontoT q)) k = (atKey ts k).map (onto q) := by
  unfold atKey
  refine fmap_map fun t _ => ?_
  obtain ⟨r, sc⟩ := t
  by_cases h : r = k <;> simp [h]

theorem atKey_ontoS (xs : List (Slot × Supplier)) (k : Slot) :
    atKey (xs.map (ontoS q)) k = (atKey xs k).map (ontoSup q) := by
  unfold atKey
  refine fmap_map fun x _ => ?_
  obtain ⟨s, sup⟩ := x
  by_cases h : s = k <;> simp [h]

theorem writes_onto {ts : List Template} (h : Same q ts) :
    writes (ts.map (ontoT q)) = (writes ts).map (ontoW q) := by
  unfold writes
  refine fm_map fun t ht => ?_
  rw [(h t ht).1, List.map_map] <;> rfl

theorem slots_onto (ws : List WrittenUse) :
    slots (ws.map (ontoW q)) = (slots ws).map fun x => (ontoW q x.1, x.2) := by
  unfold slots
  refine fm_map fun w _ => ?_
  rw [positions_map] <;> rfl

theorem seeds_onto (ss : List (WrittenUse × Nat × Argument)) :
    seeds (ss.map fun x => (ontoW q x.1, x.2)) = (seeds ss).map (ontoS q) := by
  unfold seeds
  refine fmap_map fun x _ => ?_
  obtain ⟨w, j, a⟩ := x
  cases a <;> rfl

theorem forwardsTo_onto (ss : List (WrittenUse × Nat × Argument)) :
    forwardsTo (ss.map fun x => (ontoW q x.1, x.2)) = forwardsTo ss := by
  unfold forwardsTo
  refine fmap_comp fun x _ => ?_
  obtain ⟨w, j, a⟩ := x
  cases a <;> rfl

theorem calls_onto {ts : List Template} (h : Same q ts) : calls (ts.map (ontoT q)) = calls ts := by
  unfold calls
  refine fm_comp fun t ht => ?_
  obtain ⟨r, sc⟩ := t
  have e := (h _ ht).2
  simp only at e ⊢
  rw [e]

theorem supplies_onto (ws : List WrittenUse) (qs : List Slot) :
    supplies (ws.map (ontoW q)) qs = (supplies ws qs).map (ontoS q) := by
  unfold supplies
  dsimp only
  rw [slots_onto, seeds_onto, forwardsTo_onto, List.map_flatMap]
  apply fm_congr
  intro row _
  obtain ⟨⟨s, x⟩, path⟩ := row
  dsimp only
  rw [atKey_ontoS, List.map_map, List.map_map] <;> rfl

theorem requests_onto {ts : List Template} (h : Same q ts) :
    requests (ts.map (ontoT q)) = (requests ts).map (ontoR q) := by
  unfold requests
  dsimp only
  rw [writes_onto h, calls_onto h, supplies_onto, List.map_append, List.map_map, List.map_map,
    List.map_flatMap]
  -- `congr` closes the written requests by `rfl`; the supplied ones remain.
  congr 1
  apply fm_congr
  intro c _
  obtain ⟨⟨r, j⟩, s⟩ := c
  dsimp only
  rw [atKey_ontoS, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x _
  obtain ⟨o, origin, dst, args⟩ := x
  rfl

/-- The graph of templates read in `q` is the graph of the templates,
each scope read in `q`. -/
theorem build_onto {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {ms : List ModId}
    (ht : templates pr l3 q ms = (templates pr l3 p ms).map (ontoT q))
    (hs : Same q (templates pr l3 p ms)) :
    build pr l3 q ms = (build pr l3 p ms).map (ontoD q) := by
  unfold build
  dsimp only
  rw [ht, requests_onto hs]
  refine fm_map fun e _ => ?_
  rw [atKey_ontoT, List.map_map, List.map_map] <;> rfl

theorem changes_onto {e : Dependency} (hs : header (onto q e.scope) = header e.scope)
    (hr : header (onto q e.receiver) = header e.receiver) : changes (ontoD q e) = changes e := by
  unfold changes
  simp only [hs, hr]

theorem candidates_onto {m : ModId} :
    ∀ {es : List Dependency}, (∀ e ∈ es, header (onto q e.scope) = header e.scope ∧
      header (onto q e.receiver) = header e.receiver) →
    candidates (es.map (ontoD q)) m = (candidates es m).map fun x => (ontoD q x.1, x.2) := by
  intro es h
  unfold candidates
  refine fm_map fun e he => ?_
  have hc := changes_onto (h e he).1 (h e he).2
  simp only [ontoD, ModuleInput.onto_m] at hc ⊢
  rw [hc]
  by_cases hm : e.scope.m = m
  · simp only [hm, ↓reduceIte, List.map_map] <;> rfl
  · simp only [hm, ↓reduceIte, List.map_nil]

/-- FN-6's reports read a scope only through its module and header. -/
theorem faults_onto {es : List Dependency} {m : ModId}
    (h : ∀ e ∈ es, header (onto q e.scope) = header e.scope ∧
      header (onto q e.receiver) = header e.receiver) :
    faults (es.map (ontoD q)) m = faults es m := by
  unfold faults
  rw [candidates_onto h]
  dsimp only
  have hr : paths ((es.map (ontoD q)).map fun e => (e.src, e.dst))
      (((candidates es m).map fun x => (ontoD q x.1, x.2)).map fun b => b.1.src) =
      paths (es.map fun e => (e.src, e.dst)) ((candidates es m).map fun b => b.1.src) := by
    simp only [List.map_map] <;> rfl
  rw [hr]
  refine fm_comp fun x _ => ?_
  obtain ⟨e, i, a⟩ := x
  rfl

theorem restricted_faults {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
    (ht : templates pr l3 q [m] = (templates pr l3 p [m]).map (ontoT q))
    (hs : Same q (templates pr l3 p [m]))
    (hh : ∀ e ∈ build pr l3 p [m], header (onto q e.scope) = header e.scope ∧
      header (onto q e.receiver) = header e.receiver) :
    faults (build pr l3 q [m]) m = faults (build pr l3 p [m]) m := by
  rw [build_onto ht hs]
  exact faults_onto hh

end Kernel.L3.WrittenGraph
