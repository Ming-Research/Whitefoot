import Whitefoot.Chapter6Statements

/-! # Const arguments at their written type and in instance keys

The two prefix readers leave the tokens of every subsequent argument intact.
This also gives symbolic identity, by reading equal encodings with the same
fuel. Only the outer instance reader requires an empty tail.
-/

namespace Kernel

open Modules (TyRef)

/-! ## CONST-1 at the written argument -/

-- The checker reports only the first type fault before considering the value.
private theorem afterTypeFaults {α : Type} {faults rest : List α}
    (h : (if !faults.isEmpty then faults.take 1 else rest) = []) : rest = [] := by
  cases faults <;> simp_all

theorem constArgInRange : ConstArgInRange := by
  intro sc c ty pt site a r concrete clean elaborated value
  unfold const1Faults at clean
  have sem := (List.append_eq_nil_iff.mp clean).2
  change (if (c.op.map (·.2.1)).getD "" != "" then _ else _) = [] at sem
  split at sem
  · contradiction
  have checked := afterTypeFaults sem
  simp only [concrete, Bool.false_eq_true, ↓reduceIte, elaborated] at checked
  have good : const4Fault sc pt site (some ty) c a = none := by
    cases h : const4Fault sc pt site (some ty) c a with
    | none => rfl
    | some bad => simp [h] at checked
  cases r with
  | error f => simp [const4Fault, evalConstArg, value, Except.bind] at good
  | ok n =>
    refine ⟨n, rfl, ?_⟩
    intro bits signed range
    cases test : inRange bits signed n with
    | true => rfl
    | false => simp [const4Fault, evalConstArg, value, Except.bind, range, test] at good

/-! ## Reading a const argument -/

private theorem readConstPrefix (nt : Nat) (a : CArg) (tail : TyRef) (fuel : Nat)
    (fits : (a.toTyRef nt).length < fuel) :
    CArg.ofTyRef nt fuel (a.toTyRef nt ++ tail) = some (a, tail) := by
  induction a generalizing tail fuel with
  | lit n | param n | named n =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [CArg.toTyRef, CArg.ofTyRef]
  | op o a b left right =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have tag : ("const " ++ o).startsWith "const " = true := by
        rw [String.startsWith_string_iff, String.toList_append]
        exact ⟨_, rfl⟩
      have spelling : String.ofList (("const " ++ o).toList.drop 6) = o := by
        rw [String.toList_append, show "const ".toList = ['c', 'o', 'n', 's', 't', ' '] by decide]
        change String.ofList o.toList = o
        simp
      simp only [CArg.toTyRef, List.cons_append, List.length_cons, List.length_append,
        List.append_assoc] at fits ⊢
      simp only [CArg.ofTyRef, if_pos tag, left (b.toTyRef nt ++ tail) fuel (by omega),
        Option.bind_some, right tail fuel (by omega), Option.map_some, spelling]

private theorem constPrefixUnique (nt : Nat) (a b : CArg) (s t : TyRef)
    (same : a.toTyRef nt ++ s = b.toTyRef nt ++ t) : a = b ∧ s = t := by
  let fuel := (a.toTyRef nt).length + (b.toTyRef nt).length + 1
  have eq := congrArg (CArg.ofTyRef nt fuel) same
  rw [readConstPrefix nt a s fuel (by unfold fuel; omega),
      readConstPrefix nt b t fuel (by unfold fuel; omega)] at eq
  exact Prod.mk.inj (Option.some.inj eq)

theorem constArgSymbolicIdentity : ConstArgSymbolicIdentity := by
  intro nt a b same
  exact (constPrefixUnique nt a b [] [] (by rw [same])).1

/-! ## Resolving a nominal head by its spelling -/

private theorem findByText (ds : List (DeclId × Decl)) (id : DeclId) (d : Decl)
    (distinct : (ds.map fun x => x.1.text).Nodup) (mem : (id, d) ∈ ds) :
    ds.find? (·.1.text == id.text) = some (id, d) := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with eq | later
    · subst x
      simp [List.find?_cons]
    · have ne : x.1.text ≠ id.text := fun eq =>
        distinct.1 (List.mem_map.mpr ⟨(id, d), later, eq.symm⟩)
      simp [List.find?_cons, ne, ih distinct.2 later]

private theorem declarationMem {inv : Inventory} {id : DeclId} {d : Decl}
    (found : inv.find? id = some d) : (id, d) ∈ inv.decls := by
  unfold Inventory.find? at found
  cases h : inv.decls.find? (·.1 == id) with
  | none => simp [h] at found
  | some x =>
    have key : x.1 = id := by simpa using List.find?_some h
    have val : x.2 = d := by simpa [h] using found
    rw [← key, ← val]
    exact List.mem_of_find?_eq_some h

-- Program names contain a module separator. Check the two fixed inventories
-- against the same primitive and run spellings the reader tests first.
private theorem nominalHead {inv : Inventory} {id : DeclId} {d : Decl}
    (program : L3.ProgramInventory inv) (mem : (id, d) ∈ inv.decls) :
    primTy id.text = none ∧ (id.text == "[]" || id.text == "Run") = false := by
  obtain ⟨own, eq⟩ := program
  rw [eq] at mem
  rcases List.mem_append.mp mem with fixed | localDecl
  · have checked : (Prelude.decls ++ Host.decls).all (fun x =>
        (primTy x.1.text).isNone && !(x.1.text == "[]" || x.1.text == "Run")) = true := by
      decide +kernel
    simpa using List.all_eq_true.mp checked (id, d) fixed
  · obtain ⟨⟨m, n, decl⟩, _, same⟩ := List.mem_map.mp localDecl
    have key : DeclId.program m n = id := congrArg Prod.fst same
    subst id
    have colon : ':' ∈ (DeclId.program m n).text.toList := by
      simp [DeclId.text, Modules.DeclRef.text, String.toList_append,
        show ":".toList = [':'] by decide, show "::".toList = [':', ':'] by decide]
    have miss : primitiveTable.find? (·.1 == (DeclId.program m n).text) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      have keywords : primitiveTable.all (fun row => !row.1.toList.contains ':') = true := by decide
      have noColon : ':' ∉ x.1.toList := by simpa using List.all_eq_true.mp keywords x hx
      have ne : x.1 ≠ (DeclId.program m n).text := fun e => noColon (e.symm ▸ colon)
      simp [ne]
    have plain : (DeclId.program m n).text ≠ "[]" := by
      intro e
      rw [e] at colon
      exact (by decide : ':' ∉ "[]".toList) colon
    have paged : (DeclId.program m n).text ≠ "Run" := by
      intro e
      rw [e] at colon
      exact (by decide : ':' ∉ "Run".toList) colon
    simp [primTy, miss, plain, paged]

/-! ## Reading the arguments following a nominal head -/

private theorem readConsts (nt nT fuel : Nat) (readTy : TyRef → Option (Ty × TyRef))
    (ts : List Ty) (prev cs : List CArg) (tail : TyRef) (j : Nat) (atConst : nT ≤ j)
    (fits : (cs.flatMap (CArg.toTyRef nt)).length < fuel) :
    (List.range' j cs.length).foldl (Ty.readArg nt nT fuel readTy)
      (some (ts, prev, cs.flatMap (CArg.toTyRef nt) ++ tail)) = some (ts, prev ++ cs, tail) := by
  induction cs generalizing j prev with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append] at fits
    rw [List.length_cons, List.range'_succ, List.foldl_cons, List.flatMap_cons, List.append_assoc]
    simp only [Ty.readArg, Option.bind_some, if_neg (Nat.not_lt.mpr atConst),
      readConstPrefix nt c (cs.flatMap (CArg.toTyRef nt) ++ tail) fuel (by omega), Option.map_some]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (prev ++ [c]) (j + 1) (by omega) (by omega)

private theorem readArgs (nt nT fuel : Nat) (readTy : TyRef → Option (Ty × TyRef))
    (prev ts : List Ty) (cs : List CArg) (tail : TyRef) (arity : prev.length + ts.length = nT)
    (fits : (cs.flatMap (CArg.toTyRef nt)).length < fuel)
    (reads : ∀ t ∈ ts, ∀ rest : TyRef, readTy (t.toTyRef nt ++ rest) = some (t, rest)) :
    (List.range' prev.length (ts.length + cs.length)).foldl (Ty.readArg nt nT fuel readTy)
      (some (prev, [], Ty.toTyRefList nt ts ++ (cs.flatMap (CArg.toTyRef nt) ++ tail))) =
        some (prev ++ ts, cs, tail) := by
  induction ts generalizing prev with
  | nil =>
    simpa [Ty.toTyRefList] using readConsts nt nT fuel readTy prev [] cs tail prev.length
      (by simp at arity; omega) fits
  | cons t ts ih =>
    rw [List.length_cons] at arity
    rw [List.length_cons, Nat.succ_add, List.range'_succ, List.foldl_cons,
      Ty.toTyRefList, List.append_assoc]
    simp only [Ty.readArg, Option.bind_some, if_pos (show prev.length < nT by omega),
      reads t List.mem_cons_self, Option.map_some]
    simpa only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] using
      ih (prev ++ [t]) (by simp; omega) (fun u hu => reads u (List.mem_cons_of_mem _ hu))

private theorem childTokens (nt : Nat) (ts : List Ty) (t : Ty) (mem : t ∈ ts) :
    (t.toTyRef nt).length ≤ (Ty.toTyRefList nt ts).length ∧
    ∀ x ∈ t.withArgs, x ∈ Ty.withArgsList ts := by
  induction ts with
  | nil => contradiction
  | cons u ts ih =>
    rw [Ty.toTyRefList, List.length_append, Ty.withArgsList]
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨by omega, fun _ h => List.mem_append.mpr (.inl h)⟩
    · obtain ⟨le, sub⟩ := ih later
      exact ⟨by omega, fun x h => List.mem_append.mpr (.inr (sub x h))⟩

/-! ## Type prefixes and complete instance arguments -/

private theorem readTypePrefix {inv : Inventory} {root : Ty}
    (decls : L3.Declarations inv) (app : L3.Applied inv root) (nt fuel : Nat)
    (t : Ty) (tail : TyRef) (sub : ∀ x ∈ t.withArgs, x ∈ root.withArgs)
    (fits : (t.toTyRef nt).length < fuel) :
    Ty.ofTyRef inv nt fuel (t.toTyRef nt ++ tail) = some (t, tail) := by
  induction fuel generalizing t tail with
  | zero => omega
  | succ fuel ih =>
    have self : t ∈ root.withArgs := sub t (by cases t <;> simp [Ty.withArgs])
    cases t with
    | int b s =>
      have prim : primTy (Ty.int b s).text = some (.int b s) := app.2.1 _ self
      simp [Ty.toTyRef, Ty.ofTyRef, prim]
    | float b =>
      have prim : primTy (Ty.float b).text = some (.float b) := app.2.1 _ self
      simp [Ty.toTyRef, Ty.ofTyRef, prim]
    | unit => rfl
    | param k => rfl
    | run p e =>
      rw [Ty.withArgs] at sub
      rw [Ty.toTyRef, List.length_cons] at fits
      have elem := ih e tail (fun x hx => sub x (List.mem_cons_of_mem _ hx)) (by omega)
      cases p <;> simp [Ty.toTyRef, Ty.ofTyRef, elem,
        show primTy "[]" = none by rfl, show primTy "Run" = none by rfl]
    | named id ts cs =>
      obtain ⟨d, found, arity, _⟩ := app.2.2 id ts cs self
      have mem := declarationMem found
      obtain ⟨prim, run⟩ := nominalHead decls.1 mem
      have lookup := findByText inv.decls id d decls.2.2.1 mem
      rw [Ty.withArgs] at sub
      simp only [Ty.toTyRef, List.cons_append, List.length_cons, List.length_append,
        List.append_assoc] at fits ⊢
      have args := readArgs nt d.tparams.length fuel (Ty.ofTyRef inv nt fuel) [] ts cs tail
        (by simpa using arity) (by omega) (by
          intro t ht rest
          obtain ⟨le, incl⟩ := childTokens nt ts t ht
          exact ih t rest (fun x hx => sub x (List.mem_cons_of_mem _ (incl x hx))) (by omega))
      simp only [List.length_nil, List.nil_append] at args
      simp only [Ty.ofTyRef, prim, run, Bool.false_eq_true, ↓reduceIte, lookup,
        List.range_eq_range', args, Option.map_some]

theorem constReadback : ConstReadback := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nt a tail extra
    exact readConstPrefix nt a tail _ (by omega)
  · intro inv nt nc t tail extra decls app _
    exact readTypePrefix decls app nt _ t tail (fun _ h => h) (by omega)
  · intro inv nt r tail x read more
    cases tail with
    | nil => contradiction
    | cons tok rest =>
      simp [instanceArgs, List.mapM_cons, read, readWhole]
  · intro inv r tail a read more
    cases tail with
    | nil => contradiction
    | cons tok rest =>
      simp [instanceArgs, List.mapM_cons, read, readWhole]

end Kernel
