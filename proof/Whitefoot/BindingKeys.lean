module

public import Whitefoot.Modules.Selection
public import Whitefoot.TypeShapes

/-! # Binding identities shared by argument expansion and const tracing

A file can belong to several modules. Each module gives the declaration
its own lookup scope, even when the file and declaration are identical. -/

@[expose] public section


namespace Kernel.L3.FullArguments

open Modules (DeclRef DeclView FileId ModId)

/-- Within one program a binding's own scope determines both its lists.
Keep the declaration itself even when the inventory has duplicate names. -/
structure Key where
  m : ModId
  f : FileId
  d : DeclView
  deriving DecidableEq

def key (sc : NameScope) : Key := ⟨sc.m, sc.f, sc.d⟩

def Key.scope (k : Key) (sc : NameScope) : NameScope :=
  NameScope.of sc.pr sc.l3 sc.p k.m k.f k.d

/-! ## A finite cover independent of graph validity -/

def homes (p : Modules.Program) (f : FileId) : List ModId :=
  ⟨p.ownRoot, []⟩ :: (List.range (f.1.length + 1)).map fun i => ⟨f.1.take i, f.1.drop i⟩

def keys (p : Modules.Program) : List Key :=
  p.records.flatMap fun (f, v) =>
    (homes p f).flatMap fun m => v.decls.map fun d => ⟨m, f, d⟩

theorem key_count (p : Modules.Program) : (keys p).length = bound p := by
  have row (f : FileId) (ds : List DeclView) (ms : List ModId) :
      (ms.flatMap fun m => ds.map fun d => Key.mk m f d).length = ms.length * ds.length := by
    induction ms with
    | nil => simp
    | cons m ms ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  unfold keys bound
  generalize p.records = rs
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨f, v⟩ := a
    simp only [List.flatMap_cons, List.length_append, row, ih, List.map_cons, List.sum_cons]
    simp [homes]

private theorem home {p : Modules.Program} {m : ModId} {f : FileId}
    (h : f ∈ p.recordsOf m) : m ∈ homes p f := by
  apply List.mem_cons.mpr
  unfold Modules.Program.recordsOf at h
  split at h
  · left
    rename_i hb
    unfold Modules.Program.isBundleModule at hb
    split at hb
    · exact eq_of_beq hb
    · contradiction
  · right
    have hd : f.1 = m.pkg ++ m.path := by
      rcases List.mem_append.mp h with hi | hi
      · split at hi
        · cases List.mem_singleton.mp hi
          rfl
        · contradiction
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
        rfl
    apply List.mem_map.mpr
    refine ⟨m.pkg.length, List.mem_range.mpr ?_, ?_⟩
    · rw [hd, List.length_append]
      omega
    · simp [hd]

private theorem stored {rs : List (FileId × Modules.RecordView)} {f : FileId}
    {v : Modules.RecordView} (h : rs.lookup f = some v) : (f, v) ∈ rs := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    obtain ⟨g, w⟩ := a
    by_cases eq : f = g
    · subst g
      simp at h
      simp [h]
    · have ne : (f == g) = false := by simp [eq]
      exact List.mem_cons_of_mem _ (ih (by simpa only [List.lookup, ne] using h))

variable {sc src : NameScope} {r : DeclRef} {b : DeclView}

private theorem source_keys (h : scopeOf sc r b = some src) :
    src.d = b ∧ (key src).scope sc = src ∧ key src ∈ keys sc.p ∧ r = .decl src.m b.name := by
  obtain ⟨⟨m, f⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨rfl, rfl, ?_⟩
  cases r with
  | prel => contradiction
  | decl n name =>
    unfold declSource at found
    obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    have mem := List.find?_some hg
    obtain ⟨d, hd, same⟩ := List.any_eq_true.mp mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at same
    have he : d = b := same.2
    subst d
    refine ⟨?_, congrArg (DeclRef.decl m) (eq_of_beq same.1).symm⟩
    unfold Modules.Program.view at hd
    cases hv : sc.p.records.lookup f with
    | none =>
      rw [hv] at hd
      exact (List.not_mem_nil hd).elim
    | some v =>
      rw [hv] at hd
      unfold keys
      exact List.mem_flatMap.mpr ⟨(f, v), stored hv,
        List.mem_flatMap.mpr ⟨m, home (List.mem_of_find?_eq_some hg), List.mem_map.mpr ⟨b, hd, rfl⟩⟩⟩

theorem source_key (h : scopeOf sc r b = some src) :
    src.d = b ∧ (key src).scope sc = src ∧ key src ∈ keys sc.p := by
  obtain ⟨hd, hs, mem, _⟩ := source_keys h
  exact ⟨hd, hs, mem⟩

/-- A declaration of one of a module's records has its scope's key. -/
theorem decl_key {p : Modules.Program} {m : ModId} {f : FileId} {d : DeclView}
    (hf : f ∈ p.recordsOf m) (hd : d ∈ (p.view f).decls) (pr : Modules.Params) (l3 : L3Params) :
    key (NameScope.of pr l3 p m f d) ∈ keys p := by
  unfold Modules.Program.view at hd
  cases hv : p.records.lookup f with
  | none =>
    rw [hv] at hd
    exact (List.not_mem_nil hd).elim
  | some v =>
    rw [hv] at hd
    unfold keys
    exact List.mem_flatMap.mpr ⟨(f, v), stored hv,
      List.mem_flatMap.mpr ⟨m, home hf, List.mem_map.mpr ⟨d, hd, rfl⟩⟩⟩

/-- The checker keys both binding memos by reference and declaration.
Projecting the cover can repeat a key without losing any lookup. -/
def bindingKeys (p : Modules.Program) : List BindingKey :=
  (keys p).map fun k => ⟨.decl k.m k.d.name, k.d⟩

theorem bindingKeys_length (p : Modules.Program) : (bindingKeys p).length = bound p := by
  rw [bindingKeys, List.length_map, key_count]

theorem bindingKeys_mem (h : scopeOf sc r b = some src) : BindingKey.mk r b ∈ bindingKeys sc.p := by
  obtain ⟨hd, _, mem, ref⟩ := source_keys h
  exact List.mem_map.mpr ⟨key src, mem, by simp only [key, hd, ref]⟩

end Kernel.L3.FullArguments
