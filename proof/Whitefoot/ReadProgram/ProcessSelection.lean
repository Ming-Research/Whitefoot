module

public import Whitefoot.ReadProgram.ReaderLinks

/-! # The build selection and the first callable [PROG-3, MOD-9] -/

@[expose] public section

namespace Kernel.ReadProgram.Declarations

open Modules (Inst DeclRef)

private theorem dedupFirst (i : Inst) (is : List Inst) :
    ∃ rest, Modules.dedup (i :: is) = i :: rest := by
  suffices ∀ tail : List Inst, ∃ rest, is.foldl
      (fun acc x => if acc.contains x then acc else acc ++ [x]) (i :: tail) = i :: rest by
    exact this []
  induction is with
  | nil => exact fun tail => ⟨tail, rfl⟩
  | cons x xs ih =>
    intro tail
    rw [List.foldl_cons]
    split
    · exact ih tail
    · exact ih (tail ++ [x])

private theorem walkFirst (pr : Modules.Params) (p : Modules.Program)
    (i : Inst × Option Nat) (fuel : Nat) (queue : List Nat) (tail : List (Inst × Option Nat)) :
    ∃ rest, (Modules.closureLoop pr p fuel queue (i :: tail)).1 = i :: rest := by
  induction fuel generalizing queue tail with
  | zero => cases queue <;> exact ⟨tail, rfl⟩
  | succ n ih =>
    cases queue with
    | nil => exact ⟨tail, rfl⟩
    | cons q qs =>
      rw [Modules.closureLoop]
      split
      · exact ih qs tail
      · rw [List.cons_append]
        exact ih _ _

theorem selectedFirst {g : Given} {p : Modules.Program} {r : DeclRef}
    (selected : entryOf g p = some r) :
    ∃ rest, instancesOf g p = ⟨r, [], []⟩ :: rest := by
  have first : ∃ rest, roots g p = ⟨r, [], []⟩ :: rest := by
    unfold roots
    rw [selected]
    exact dedupFirst _ _
  obtain ⟨tail, head⟩ := first
  unfold instancesOf walk
  rw [head, List.map_cons]
  obtain ⟨rest, reached⟩ := walkFirst g.modules p (⟨r, [], []⟩, none) g.fuel
    (List.range (tail.length + 1)) (tail.map (·, none))
  exact ⟨rest.map Prod.fst, congrArg (List.map Prod.fst) reached⟩

private theorem firstMapped {A B : Type} {xs : List A} {f : A → Option B}
    {x : A} {y : B} (first : ∃ rest, xs = x :: rest) (made : f x = some y) :
    ∃ rest, xs.filterMap f = y :: rest := by
  obtain ⟨rest, rfl⟩ := first
  exact ⟨rest.filterMap f, by rw [List.filterMap_cons, made]⟩

/-- A successful source lookup of main gives the build-selected instance,
its definition and the head of the very same callable table. -/
theorem processCallable {g : Given} {src : SourceProgram} {f : SourceFn}
    (found : (builtOf g src).source.fn? "main" = some f) :
    ∃ r c rest, entryOf g (typedProgram g src) = some r ∧
      (builtOf g src).callables = c :: rest ∧ c.name = "main" ∧
      c.inst = ⟨r, [], []⟩ ∧ c.bodied = true ∧
      ∃ m file d, Modules.definitionOf (ReadRecords.readProgram src) r = some (m,file,d) := by
  have main : f.name = "main" := by simpa using List.find?_some found
  obtain ⟨t, ht, fn, rfl⟩ := functions g src f (List.mem_of_find?_eq_some found)
  obtain ⟨c, hc, name, _, body, m, file, d, _, defn, _⟩ := callable (g := g) (p := src) ht fn
  have named := name.trans main
  have mem := List.mem_of_find?_eq_some hc
  unfold builtOf at mem
  obtain ⟨i, _, made⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨_,_,_⟩, _, built⟩ := Option.bind_eq_some_iff.mp made
  have key := keyOf built
  have spelled : (partsOf g src).name i = "main" := key.1.symm.trans named
  change (match entryOf g (typedProgram g src) with
    | some r => ReadRecords.unitName ⟨r, [], []⟩ i
    | none => ReadRecords.instanceName i) = "main" at spelled
  cases selected : entryOf g (typedProgram g src) with
  | none =>
    rw [selected] at spelled
    exact absurd spelled (ReadRecords.instanceName_apart i (by decide))
  | some r =>
    rw [selected] at spelled
    have eq : i = ⟨r, [], []⟩ := ReadRecords.unitName_main.mp spelled
    have actual := key.2.2.2.1.trans eq
    rw [actual] at defn
    have first : ∃ rest, (builtOf g src).callables = c :: rest := by
      unfold builtOf
      refine firstMapped ?_ made
      rw [eq]
      exact selectedFirst selected
    obtain ⟨rest, head⟩ := first
    exact ⟨r,c,rest,rfl,head,named,actual,body,m,file,d,defn⟩

end Kernel.ReadProgram.Declarations

#print axioms Kernel.ReadProgram.Declarations.processCallable
