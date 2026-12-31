module

public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.StateProof.CallReads
public import Whitefoot.Permission

/-! # Finite walks of declared calls and boundaries (CALL-6, PAR-1) -/

@[expose] public section


namespace Kernel.ReadProgram

section Walk

variable {α : Type} (step : List α → List α) (edge : α → α → Prop)

def rounds : Nat → List α → List α
  | 0, xs => xs
  | n + 1, xs => rounds n (step xs)

private theorem invariant (p : α → Prop) (advance : ∀ xs, (∀ x ∈ xs, p x) → ∀ x ∈ step xs, p x)
    (n : Nat) (xs : List α) (start : ∀ x ∈ xs, p x) : ∀ x ∈ rounds step n xs, p x := by
  induction n generalizing xs with
  | zero => exact start
  | succ _ ih => exact ih _ (advance xs start)

/-- A round that has not reached closure expands at least one remaining
source of edges. Targets with no outgoing edges need no place in the bound. -/
private theorem closed [DecidableEq α] (one : ∀ xs y, y ∈ step xs ↔ y ∈ xs ∨ ∃ x ∈ xs, edge x y)
    (n : Nat) (xs todo : List α) (bound : todo.length ≤ n)
    (left : ∀ x y, edge x y → x ∈ todo ∨ y ∈ xs) :
    ∀ x ∈ rounds step n xs, ∀ y, edge x y → y ∈ rounds step n xs := by
  induction n generalizing xs todo with
  | zero =>
    have nil : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst todo
    exact fun x _ y h => (left x y h).resolve_left (by simp)
  | succ n ih =>
    by_cases gap : ∃ x ∈ xs, ∃ y, edge x y ∧ y ∉ xs
    · obtain ⟨x, hx, y, h, out⟩ := gap
      have mem := (left x y h).resolve_right out
      apply ih (step xs) (todo.erase x) (by rw [List.length_erase_of_mem mem]; omega)
      intro a b hab
      by_cases eq : a = x
      · subst a
        exact .inr ((one xs b).mpr (.inr ⟨x, hx, hab⟩))
      exact (left a b hab).imp (List.mem_erase_of_ne eq).mpr fun hb => (one xs b).mpr (.inl hb)
    · have stable : ∀ x ∈ xs, ∀ y, edge x y → y ∈ xs := fun x hx y h =>
        Classical.byContradiction fun out => gap ⟨x, hx, y, h, out⟩
      have back := invariant step (· ∈ xs) (fun ys sub b hb => by
        rcases (one ys b).mp hb with old | ⟨a, ha, h⟩
        · exact sub b old
        · exact stable a (sub a ha) b h) (n+1) xs (fun _ h => h)
      intro x hx y h
      have hy := stable x (back x hx) y h
      clear back hx
      generalize n + 1 = k
      suffices ∀ (l : List α), y ∈ l → y ∈ rounds step k l from this xs hy
      induction k with
      | zero => exact fun _ h => h
      | succ _ prev => exact fun l hl => prev _ ((one l y).mpr (.inl hl))

end Walk

def more (next : String → List String) (xs : List String) :=
  xs ++ (xs.flatMap next).eraseDups.filter (!xs.contains ·)

private theorem toRounds (next : String → List String) (n : Nat) (xs : List String) :
    reachable next n xs = rounds (more next) n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ _ ih => exact ih (more next xs)

private theorem leads_iff (next : String → List String) (nodes : List String)
    (R : String → String → Prop) (edge : ∀ x y, y ∈ next x ↔ R x y)
    (domain : ∀ x y, R x y → x ∈ nodes) (a b : String) :
    b ∈ reachable next nodes.length (next a) ↔ Relation.TransGen R a b := by
  have one : ∀ xs y, y ∈ more next xs ↔ y ∈ xs ∨ ∃ x ∈ xs, R x y := by
    intro xs y
    by_cases h : y ∈ xs <;> simp [more, h, edge]
  rw [toRounds]
  constructor
  · exact invariant (more next) (Relation.TransGen R a) (fun xs path y hy => by
      rcases (one xs y).mp hy with old | ⟨x, hx, e⟩
      · exact path y old
      · exact .tail (path x hx) e) _ _ (fun y hy => .single ((edge a y).mp hy)) b
  · intro path
    induction path with
    | single e =>
      have start := (edge _ _).mpr e
      generalize nodes.length = n
      generalize next a = xs at start ⊢
      induction n generalizing xs with
      | zero => exact start
      | succ _ ih => exact ih _ ((one xs _).mpr (.inl start))
    | tail _ e ih =>
      exact closed (more next) R one nodes.length (next a) nodes (Nat.le_refl _)
        (fun x y h => .inl (domain x y h)) _ ih _ e

private theorem lookup_map (fs : List SourceFn) (unique : (fs.map SourceFn.name).Nodup)
    (v : SourceFn → List String) (x y : String) :
    y ∈ (((fs.map fun f => (f.name, v f)).lookup x).getD []) ↔ ∃ f ∈ fs, f.name = x ∧ y ∈ v f := by
  constructor
  · intro hy
    cases h : (fs.map fun f => (f.name, v f)).lookup x with
    | none => simp [h] at hy
    | some ys =>
      obtain ⟨f, hf, eq⟩ := List.mem_map.mp (StateProof.mem_of_lookup _ h)
      exact ⟨f, hf, (Prod.mk.inj eq).1, by simpa [h, (Prod.mk.inj eq).2] using hy⟩
  · rintro ⟨f, hf, rfl, hy⟩
    rw [StateProof.CallReads.lookup_of_mem (l := fs.map fun d => (d.name, v d)) (by simpa [Function.comp_def] using unique)
      (List.mem_map.mpr ⟨f, hf, rfl⟩)]
    exact hy

/-- The setting's component is exactly mutual reachability, including
the function itself even when it makes no calls. -/
theorem component_iff (b : Built) (o : Outer) (prm : RowParams)
    (unique : (b.source.fns.map SourceFn.name).Nodup) (f : SourceFn) (hf : f ∈ b.source.fns) (g : String) :
    g ∈ (chapterInput b o prm).chapterSetting.component f.name ↔
      g = f.name ∨ (Relation.TransGen (SourceCalls prm b.source) f.name g ∧
        Relation.TransGen (SourceCalls prm b.source) g f.name) := by
  let fs := b.source.fns
  let out := fun d => (calledFns prm b.source d).eraseDups
  let next := fun x => ((fs.map fun d => (d.name, out d)).lookup x).getD []
  let via := fun d => reachable next fs.length (out d)
  have edge : ∀ x y, y ∈ next x ↔ SourceCalls prm b.source x y := by
    intro x y
    simpa [next, out, SourceCalls, fs] using lookup_map fs unique out x y
  have get : ∀ d ∈ fs, next d.name = out d := by
    intro d hd
    unfold next
    rw [StateProof.CallReads.lookup_of_mem (l := fs.map fun d => (d.name, out d)) (by simpa [Function.comp_def, fs] using unique)
      (List.mem_map.mpr ⟨d, hd, rfl⟩)]
    rfl
  have path (d : SourceFn) (hd : d ∈ fs) (y : String) :
      y ∈ via d ↔ Relation.TransGen (SourceCalls prm b.source) d.name y := by
    have p := leads_iff next (fs.map SourceFn.name) _ edge (by
      rintro x z ⟨a, ha, rfl, _⟩
      exact List.mem_map.mpr ⟨a, ha, rfl⟩) d.name y
    rw [List.length_map, get d hd] at p
    exact p
  let graph := fs.map fun d => (d.name, via d)
  have back : f.name ∈ ((graph.lookup g).getD []) ↔ Relation.TransGen (SourceCalls prm b.source) g f.name := by
    rw [lookup_map fs unique via]
    constructor
    · rintro ⟨d, hd, rfl, h⟩
      exact (path d hd _).mp h
    · intro h
      have origin : ∀ x y, Relation.TransGen (SourceCalls prm b.source) x y → ∃ d ∈ fs, d.name = x := by
        intro x y p
        induction p with
        | single e => obtain ⟨d, hd, eq, _⟩ := e; exact ⟨d, hd, eq⟩
        | tail _ _ ih => exact ih
      obtain ⟨d, hd, eq⟩ := origin _ _ h
      exact ⟨d, hd, eq, (path d hd _).mpr (eq.symm ▸ h)⟩
  have shape : components prm b.source = graph.map fun (x, ys) =>
      (x, x :: ys.filter fun y => y != x && ((graph.lookup y).getD []).contains x) := by
    simp only [components, List.map_map, Function.comp_def, List.length_map, graph, via, next, out, fs]
  change g ∈ (((components prm b.source).lookup f.name).getD [f.name]) ↔ _
  have here : (f.name, f.name :: (via f).filter fun y => y != f.name &&
      ((graph.lookup y).getD []).contains f.name) ∈ components prm b.source := by
    rw [shape]
    exact List.mem_map.mpr ⟨(f.name, via f), List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩
  rw [StateProof.CallReads.lookup_of_mem (by
    rw [shape]
    simpa [graph, Function.comp_def, fs] using unique) here]
  by_cases self : g = f.name <;> simp [self, path f hf, back]

/-- The parallel check includes every declared boundary reachable from
a call, provided the graph lists all sources of edges. -/
theorem boundary_reach {Q : Type} (J : Judges Q) (start : List BNode)
    (listed : ∀ x y, y ∈ J.next x → x ∈ J.nodes) {a b : BNode} (ha : a ∈ start)
    (path : Relation.TransGen (fun x y => y ∈ J.next x) a b) : b ∈ J.reach start := by
  let step := fun xs : List BNode => xs ++ ((xs.flatMap J.next).filter fun n => !xs.contains n).eraseDups
  have one : ∀ xs y, y ∈ step xs ↔ y ∈ xs ∨ ∃ x ∈ xs, y ∈ J.next x := by
    intro xs y
    by_cases h : y ∈ xs <;> simp [step, h]
  have fold (ns : List Nat) (xs : List BNode) :
      ns.foldl (fun ys _ => step ys) xs = rounds step ns.length xs := by
    induction ns generalizing xs with
    | nil => rfl
    | cons _ _ ih => exact ih (step xs)
  have startIn (n : Nat) (xs : List BNode) (h : a ∈ xs) : a ∈ rounds step n xs := by
    induction n generalizing xs with
    | zero => exact h
    | succ _ ih => exact ih _ ((one xs a).mpr (.inl h))
  unfold Judges.reach
  rw [fold, List.length_range]
  have next := closed step (fun x y => y ∈ J.next x) one (J.nodes.length + 1)
    start.eraseDups J.nodes (by omega) (fun x y h => .inl (listed x y h))
  induction path with
  | single e => exact next a (startIn _ _ (List.mem_eraseDups.mpr ha)) _ e
  | tail _ e ih => exact next _ ih _ e

end Kernel.ReadProgram
