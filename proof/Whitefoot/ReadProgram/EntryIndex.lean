module

public import Whitefoot.ReadProgram.ViewParts
public import Whitefoot.ReadProgram.Table

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
open Modules (Inst closureLoop)

private theorem root_first (x : Inst) (xs : List Inst) :
    ∃ tail, Modules.dedup (x :: xs) = x :: tail := by
  suffices ∀ ys, ∃ tail, xs.foldl (fun acc z => if acc.contains z then acc else acc ++ [z])
      (x :: ys) = x :: tail from this []
  induction xs with
  | nil => exact fun ys => ⟨ys,rfl⟩
  | cons z zs ih =>
    intro ys
    rw [List.foldl_cons]
    split
    · exact ih ys
    · exact ih (ys ++ [z])

private theorem walk_first (g : Given) (p : Modules.Program) (x : Inst × Option Nat)
    (fuel : Nat) (qs : List Nat) (xs : List (Inst × Option Nat)) :
    ∃ tail, (closureLoop g.modules p fuel qs (x :: xs)).1 = x :: tail := by
  induction fuel generalizing qs xs with
  | zero => cases qs <;> exact ⟨xs,rfl⟩
  | succ n ih =>
    cases qs with
    | nil => exact ⟨xs,rfl⟩
    | cons q qs =>
      rw [closureLoop]
      split
      · exact ih _ _
      · simp only [List.cons_append]
        exact ih _ _

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem first_instance (ok : (reader g std).Accepts p) :
    let b := partsOf g p
    ∃ i tail, b.instances = i :: tail ∧ b.name i = "main" := by
  obtain ⟨entry, chosen⟩ := Option.isSome_iff_exists.mp (selected_entry ok)
  let i : Inst := ⟨entry,[],[]⟩
  have first : ∃ xs, roots g (typedProgram g p) = i :: xs := by
    unfold roots
    rw [chosen]
    exact root_first i _
  obtain ⟨xs,root⟩ := first
  obtain ⟨tail,rest⟩ := walk_first g (typedProgram g p) (i,none) g.fuel
    (List.range (i :: xs).length) (xs.map (·,none))
  refine ⟨i,tail.map Prod.fst,?_,?_⟩
  · change instancesOf g (typedProgram g p) = _
    unfold instancesOf walk
    rw [root,List.map_cons,rest]
    rfl
  · change (match entryOf g (typedProgram g p) with
      | some r => ReadRecords.unitName ⟨r, [], []⟩ i
      | none => ReadRecords.instanceName i) = _
    rw [chosen]
    exact ReadRecords.unitName_main.mpr rfl

private theorem first_callable (ok : (reader g std).Accepts p) {c : Callable}
    (mem : c ∈ (project g p).built.callables) (name : c.name = "main") :
    ∃ cs, (project g p).built.callables = c :: cs := by
  rw [(parallelSource (projected ok).1).1] at mem ⊢
  obtain ⟨first,tail,head,named⟩ := first_instance ok
  unfold builtOf assembledOf Built.binding calledOf at mem ⊢
  dsimp only at mem ⊢
  obtain ⟨i,_,read⟩ := List.mem_filterMap.mp mem
  have eq : c.name = (partsOf g p).name i := by
    obtain ⟨⟨m,f,d⟩, _, found⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at found
    unfold callableAt at found
    split at found <;> cases found
    rfl
  have same : i = first := name_injective (eq.symm.trans (name.trans named.symm))
  subst i
  rw [head,List.filterMap_cons,read]
  exact ⟨_,rfl⟩

/-- The source lookup follows from the entry signature in TrustedBase. -/
theorem entry_callable (ok : (reader g std).Accepts p)
    (source : (((reader g std).source p).fn? "main").isSome = true) :
    ∃ c cs bd, (project g p).built.callables = c :: cs ∧ c.name = "main" ∧
      c.bodied = true ∧ (project g p).built.boundary? c = some bd := by
  have present : ((project g p).built.source.fn? "main").isSome = true := by
    rw [(parallelSource (projected ok).1).1,← source_read ok]
    exact source
  obtain ⟨f,get⟩ := Option.isSome_iff_exists.mp present
  have fn : f.name = "main" := by simpa using List.find?_some get
  obtain ⟨_,c,atName,defined,bd⟩ := sourceView (calls_read ok) (List.mem_of_find?_eq_some get)
  have name : c.name = f.name := by simpa using List.find?_some atName
  have mem := List.mem_of_find?_eq_some atName
  have bodied := (callable_source ok mem).2.2.1.trans defined
  obtain ⟨d,boundary⟩ := Option.isSome_iff_exists.mp bd
  obtain ⟨cs,head⟩ := first_callable ok mem (name.trans fn)
  exact ⟨c, cs, d, head, name.trans fn, bodied, boundary⟩

theorem entry_index (ok : (reader g std).Accepts p)
    (source : (((reader g std).source p).fn? "main").isSome = true) :
    (project g p).mapping.name 0 = "main" := by
  obtain ⟨_, _, _, head, name, bodied, boundary⟩ := entry_callable ok source
  have keys := (point_keys (functions_read (calls_read ok)).2.1).1
  have first := congrArg (fun xs : List String => xs[0]?) keys
  simp only [functionsOf, head, List.filterMap_cons, bodied, ite_true, boundary,
    Option.map_some, List.cons_append, List.map_cons, List.getElem?_cons_zero,
    List.getElem?_map, name] at first
  unfold Parallel.mapping
  dsimp only
  rw [first]
  rfl

end Kernel.ReadProgram
