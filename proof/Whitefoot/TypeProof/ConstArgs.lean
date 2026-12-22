import Whitefoot.Chapter6Statements
import Whitefoot.TypeProof.Subst

/-! # Const arguments at their written type and in instance keys

The prefix readers leave the tokens of every subsequent argument intact.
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
      simp only [CArg.toTyRef, List.cons_append, List.length_cons, List.length_append,
        List.append_assoc] at fits ⊢
      simp only [CArg.ofTyRef, left (b.toTyRef nt ++ tail) fuel (by omega),
        Option.bind_some, right tail fuel (by omega), Option.map_some]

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
      simp
    · have ne : x.1.text ≠ id.text := fun eq =>
        distinct.1 (List.mem_map.mpr ⟨(id, d), later, eq.symm⟩)
      simp [ne, ih distinct.2 later]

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
      simp [DeclId.text, Modules.DeclRef.text, Modules.declarationKey, String.toList_append,
        show (":").toList = [':'] by rfl]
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

section Lists

variable (nt nT nC fuel : Nat) (readTy : TyRef → Option (Ty × TyRef))
  (readFn : TyRef → Option (FnTy × TyRef))

private theorem readFns (ts : List Ty) (cs : List CArg) (fas : List FnTy) (prev fs : List FnTy) (tail : TyRef) (j : Nat)
    (past : nT + nC ≤ j)
    (reads : ∀ g ∈ fs, ∀ rest : TyRef, readFn (g.toTyRef nt ++ rest) = some (g, rest)) :
    (List.range' j fs.length).foldl (Ty.readArg nt nT nC fuel readTy readFn)
      (some (ts, cs, fas, prev, FnTy.toTyRefList nt fs ++ tail)) = some (ts, cs, fas, prev ++ fs, tail) := by
  induction fs generalizing j prev with
  | nil => simp [FnTy.toTyRefList]
  | cons g fs ih =>
    rw [List.length_cons, List.range'_succ, List.foldl_cons, FnTy.toTyRefList, List.append_assoc]
    simp only [Ty.readArg, Option.bind_some, ite_eq_right (show ¬ j < nT by omega),
      ite_eq_right (show ¬ j < nT + nC by omega), reads g List.mem_cons_self, Option.map_some]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (prev ++ [g]) (j + 1) (by omega) (fun h hh => reads h (List.mem_cons_of_mem _ hh))

private theorem readConsts (ts : List Ty) (prev cs : List CArg) (fs : List FnTy) (tail : TyRef) (j : Nat)
    (atConst : nT ≤ j) (last : j + cs.length ≤ nT + nC)
    (fits : (cs.flatMap (CArg.toTyRef nt)).length < fuel) :
    (List.range' j cs.length).foldl (Ty.readArg nt nT nC fuel readTy readFn)
      (some (ts, prev, fs, cs.flatMap (CArg.toTyRef nt) ++ tail)) = some (ts, prev ++ cs, fs, tail) := by
  induction cs generalizing j prev with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append] at fits
    rw [List.length_cons] at last
    rw [List.length_cons, List.range'_succ, List.foldl_cons, List.flatMap_cons, List.append_assoc]
    simp only [Ty.readArg, Option.bind_some, ite_eq_right (Nat.not_lt.mpr atConst),
      ite_eq_left (show j < nT + nC by omega),
      readConstPrefix nt c (cs.flatMap (CArg.toTyRef nt) ++ tail) fuel (by omega), Option.map_some]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (prev ++ [c]) (j + 1) (by omega) (by omega) (by omega)

private theorem readTypes (prev ts : List Ty) (cs : List CArg) (fas : List FnTy) (fs : List FnTy) (tail : TyRef)
    (arity : prev.length + ts.length = nT)
    (reads : ∀ t ∈ ts, ∀ rest : TyRef, readTy (t.toTyRef nt ++ rest) = some (t, rest)) :
    (List.range' prev.length ts.length).foldl (Ty.readArg nt nT nC fuel readTy readFn)
      (some (prev, cs, fs, Ty.toTyRefList nt ts ++ tail)) = some (prev ++ ts, cs, fas, fs, tail) := by
  induction ts generalizing prev with
  | nil => simp [Ty.toTyRefList]
  | cons t ts ih =>
    rw [List.length_cons] at arity
    rw [List.length_cons, List.range'_succ, List.foldl_cons, Ty.toTyRefList, List.append_assoc]
    simp only [Ty.readArg, Option.bind_some, ite_eq_left (show prev.length < nT by omega),
      reads t List.mem_cons_self, Option.map_some]
    simpa only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] using
      ih (prev ++ [t]) (by simp; omega) (fun u hu => reads u (List.mem_cons_of_mem _ hu))

private theorem readArgs (ts : List Ty) (cs : List CArg) (fas : List FnTy) (fs : List FnTy) (tail : TyRef)
    (fits : (cs.flatMap (CArg.toTyRef nt)).length < fuel)
    (types : ∀ t ∈ ts, ∀ rest : TyRef, readTy (t.toTyRef nt ++ rest) = some (t, rest))
    (fns : ∀ g ∈ fs, ∀ rest : TyRef, readFn (g.toTyRef nt ++ rest) = some (g, rest)) :
    (List.range (ts.length + cs.length + fs.length)).foldl
      (Ty.readArg nt ts.length cs.length fuel readTy readFn)
      (some ([], [], [], Ty.toTyRefList nt ts ++
        (cs.flatMap (CArg.toTyRef nt) ++ (FnTy.toTyRefList nt fs ++ tail)))) =
        some (ts, cs, fas, fs, tail) := by
  have one := readTypes nt ts.length cs.length fuel readTy readFn [] ts [] []
    (cs.flatMap (CArg.toTyRef nt) ++ (FnTy.toTyRefList nt fs ++ tail)) (by simp) types
  have two := readConsts nt ts.length cs.length fuel readTy readFn ts [] cs []
    (FnTy.toTyRefList nt fs ++ tail) ts.length (Nat.le_refl _) (Nat.le_refl _) fits
  have three := readFns nt ts.length cs.length fuel readTy readFn ts cs fas [] fs tail
    (ts.length + cs.length) (Nat.le_refl _) fns
  simp only [List.length_nil, List.nil_append] at one two three
  have parts : List.range (ts.length + cs.length + fs.length) =
      List.range' 0 ts.length ++ (List.range' ts.length cs.length ++
        List.range' (ts.length + cs.length) fs.length) := by
    rw [List.range_eq_range', Nat.add_assoc, ← List.range'_append_1, ← List.range'_append_1, Nat.zero_add]
  rw [parts, List.foldl_append, List.foldl_append, one, two, three]

/-! ## The same three lists inside a function argument -/

private theorem type_starts {nc : Nat} {t : Ty} (scope : L3.Scoped nt nc t) (rest : TyRef) :
    ((t.toTyRef nt ++ rest).head?.map (constToken nt)).getD false = false := by
  cases t with
  | param k =>
    have lt : k < nt := scope.1 k (by simp [Ty.paramsIn])
    simp [Ty.toTyRef, constToken, lt]
  | _ => rfl

private theorem const_starts (c : CArg) (rest : TyRef) :
    ((c.toTyRef nt ++ rest).head?.map (constToken nt)).getD false = true := by
  cases c <;> simp [CArg.toTyRef, constToken]

private theorem readFnTypes {nc : Nat} (prev ts : List Ty) (cs : List CArg) (fas : List FnTy) (tail : TyRef) (j : Nat)
    (scope : ∀ t ∈ ts, L3.Scoped nt nc t)
    (reads : ∀ t ∈ ts, ∀ rest : TyRef, readTy (t.toTyRef nt ++ rest) = some (t, rest)) :
    (List.range' j ts.length).foldl (FnTy.readArg nt fuel readTy)
      (some (prev, cs, Ty.toTyRefList nt ts ++ tail)) = some (prev ++ ts, cs, fas, tail) := by
  induction ts generalizing prev j with
  | nil => simp [Ty.toTyRefList]
  | cons t ts ih =>
    rw [List.length_cons, List.range'_succ, List.foldl_cons, Ty.toTyRefList, List.append_assoc]
    simp only [FnTy.readArg, Option.bind_some, type_starts nt (scope t List.mem_cons_self),
      Bool.false_eq_true, ↓reduceIte, reads t List.mem_cons_self, Option.map_some]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (prev ++ [t]) (j + 1) (fun u hu => scope u (List.mem_cons_of_mem _ hu))
        (fun u hu => reads u (List.mem_cons_of_mem _ hu))

private theorem readFnConsts (ts : List Ty) (prev cs : List CArg) (tail : TyRef) (j : Nat)
    (fits : (cs.flatMap (CArg.toTyRef nt)).length < fuel) :
    (List.range' j cs.length).foldl (FnTy.readArg nt fuel readTy)
      (some (ts, prev, cs.flatMap (CArg.toTyRef nt) ++ tail)) = some (ts, prev ++ cs, tail) := by
  induction cs generalizing j prev with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append] at fits
    rw [List.length_cons, List.range'_succ, List.foldl_cons, List.flatMap_cons, List.append_assoc]
    simp only [FnTy.readArg, Option.bind_some, const_starts nt c, ↓reduceIte,
      readConstPrefix nt c (cs.flatMap (CArg.toTyRef nt) ++ tail) fuel (by omega), Option.map_some]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (prev ++ [c]) (j + 1) (by omega)

private theorem readFnNext (prev fs : List FnTy) (tail : TyRef) (j : Nat)
    (reads : ∀ g ∈ fs, ∀ rest : TyRef, readFn (g.toTyRef nt ++ rest) = some (g, rest)) :
    (List.range' j fs.length).foldl (FnTy.readNext readFn)
      (some (prev, FnTy.toTyRefList nt fs ++ tail)) = some (prev ++ fs, tail) := by
  induction fs generalizing j prev with
  | nil => simp [FnTy.toTyRefList]
  | cons g fs ih =>
    rw [List.length_cons, List.range'_succ, List.foldl_cons, FnTy.toTyRefList, List.append_assoc]
    simp only [FnTy.readNext, Option.bind_some, reads g List.mem_cons_self, Option.map_some]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (prev ++ [g]) (j + 1) (fun h hh => reads h (List.mem_cons_of_mem _ hh))

private theorem readFnArgs {nc : Nat} (ts : List Ty) (cs : List CArg) (fas : List FnTy) (tail : TyRef)
    (scope : ∀ t ∈ ts, L3.Scoped nt nc t)
    (fits : (cs.flatMap (CArg.toTyRef nt)).length < fuel)
    (types : ∀ t ∈ ts, ∀ rest : TyRef, readTy (t.toTyRef nt ++ rest) = some (t, rest)) :
    (List.range (ts.length + cs.length)).foldl (FnTy.readArg nt fuel readTy)
      (some ([], [], Ty.toTyRefList nt ts ++ (cs.flatMap (CArg.toTyRef nt) ++ tail))) =
        some (ts, cs, fas, tail) := by
  have one := readFnTypes nt fuel readTy [] ts [] (cs.flatMap (CArg.toTyRef nt) ++ tail) 0 scope types
  have two := readFnConsts nt fuel readTy ts [] cs tail ts.length fits
  simp only [List.nil_append] at one two
  rw [List.range_eq_range', ← List.range'_append_1, Nat.zero_add, List.foldl_append, one, two]

end Lists

private theorem type_tokens (nt : Nat) {ts : List Ty} {t : Ty} (mem : t ∈ ts) :
    (t.toTyRef nt).length ≤ (Ty.toTyRefList nt ts).length := by
  induction ts with
  | nil => contradiction
  | cons u ts ih =>
    rw [Ty.toTyRefList, List.length_append]
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · have := ih later
      omega

private theorem fn_tokens (nt : Nat) {fs : List FnTy} {g : FnTy} (mem : g ∈ fs) :
    (g.toTyRef nt).length ≤ (FnTy.toTyRefList nt fs).length := by
  induction fs with
  | nil => contradiction
  | cons u fs ih =>
    rw [FnTy.toTyRefList, List.length_append]
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · have := ih later
      omega

/-! ## Type prefixes and complete instance arguments -/

private theorem readPrefixes {inv : Inventory} (decls : L3.Declarations inv) (nt nc fuel : Nat) :
    (∀ (t : Ty) (tail : TyRef), L3.Applied inv t → L3.Scoped nt nc t → (t.toTyRef nt).length < fuel →
      Ty.ofTyRef inv nt fuel (t.toTyRef nt ++ tail) = some (t, tail)) ∧
    ∀ (g : FnTy) (tail : TyRef), L3.AppliedFn inv g → L3.ScopedFn nt nc g → (g.toTyRef nt).length < fuel →
      FnTy.ofTyRef inv nt fuel (g.toTyRef nt ++ tail) = some (g, tail) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ fuel ih =>
    constructor
    · intro t tail app scope fits
      cases t with
      | int b s =>
        have prim : primTy (Ty.int b s).text = some (.int b s) := app.2.1 _ (by simp [Ty.withArgs])
        simp [Ty.toTyRef, Ty.ofTyRef, prim]
      | float b =>
        have prim : primTy (Ty.float b).text = some (.float b) := app.2.1 _ (by simp [Ty.withArgs])
        simp [Ty.toTyRef, Ty.ofTyRef, prim]
      | unit => rfl
      | param k => rfl
      | run p e =>
        rw [Ty.toTyRef, List.length_cons] at fits
        have elem := ih.1 e tail (L3.applied_run.mp app) (L3.scoped_run.mp scope) (by omega)
        cases p <;> simp [Ty.toTyRef, Ty.ofTyRef, elem,
          show primTy "[]" = none by rfl, show primTy "Run" = none by rfl]
      | named id ts cs fas fs =>
        obtain ⟨⟨d, found, arity, _, farity⟩, types, fns⟩ := L3.applied_named.mp app
        obtain ⟨stypes, _, sfns⟩ := L3.scoped_named.mp scope
        have mem := declarationMem found
        obtain ⟨prim, run⟩ := nominalHead decls.1 mem
        have lookup := findByText inv.decls id d decls.2.2.1 mem
        simp only [Ty.toTyRef, List.cons_append, List.length_cons, List.length_append,
          List.append_assoc] at fits ⊢
        have args := readArgs nt fuel (Ty.ofTyRef inv nt fuel) (FnTy.ofTyRef inv nt fuel) ts cs fas fs tail
          (by omega)
          (fun t ht rest => ih.1 t rest (types t ht) (stypes t ht)
            (by have := type_tokens nt ht; omega))
          (fun g hg rest => ih.2 g rest (fns g hg) (sfns g hg)
            (by have := fn_tokens nt hg; omega))
        have count : ts.length + cs.length + fs.length - d.tparams.length - d.fparams = cs.length := by omega
        simp only [Ty.ofTyRef, prim, run, Bool.false_eq_true, ↓reduceIte, lookup, count, ← arity,
          args, Option.map_some]
    · intro g tail app scope fits
      cases g with
      | param k => rfl
      | fn r ts cs fas fs =>
        obtain ⟨types, fns⟩ := L3.applied_fn.mp app
        obtain ⟨stypes, _, sfns⟩ := L3.scoped_fn.mp scope
        simp only [FnTy.toTyRef, List.cons_append, List.length_cons, List.length_append,
          List.append_assoc] at fits ⊢
        have args := readFnArgs nt fuel (Ty.ofTyRef inv nt fuel) ts cs fas (FnTy.toTyRefList nt fs ++ tail)
          stypes (by omega)
          (fun t ht rest => ih.1 t rest (types t ht) (stypes t ht)
            (by have := type_tokens nt ht; omega))
        have more := readFnNext nt (FnTy.ofTyRef inv nt fuel) [] fs tail 0
          (fun g hg rest => ih.2 g rest (fns g hg) (sfns g hg)
            (by have := fn_tokens nt hg; omega))
        rw [List.nil_append, ← List.range_eq_range'] at more
        simp only [FnTy.ofTyRef, args, Option.bind_some, more, Option.map_some]

/-- A function argument reads back whole, whatever follows it. -/
theorem functionReads {inv : Inventory} (decls : L3.Declarations inv) {nt nc : Nat} {g : FnTy}
    (app : L3.AppliedFn inv g) (scope : L3.ScopedFn nt nc g) (tail : TyRef) (extra : Nat) :
    FnTy.ofTyRef inv nt ((g.toTyRef nt).length + 1 + extra) (g.toTyRef nt ++ tail) = some (g, tail) :=
  (readPrefixes decls nt nc _).2 g tail app scope (by omega)

theorem constReadback : ConstReadback := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nt a tail extra
    exact readConstPrefix nt a tail _ (by omega)
  · intro inv nt nc t tail extra decls app scope
    exact (readPrefixes decls nt nc _).1 t tail app scope (by omega)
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
