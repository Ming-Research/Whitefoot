module

import all Init.ShareCommon
public import Whitefoot.Modules.HeapComponents
public import Whitefoot.Modules.Locality
public import Whitefoot.Modules.ResolutionProof

/-!
# What an accepted entry's closure holds (part L13)

Every instance an accepted entry's closure reaches is of a function the
unit declares, so its definition exists or the build supplies it; when the
entry states the no-heap requirement none of them uses the heap; and the
other entries of the graph take no part.
-/

@[expose] public section


namespace Kernel.Modules

/-! ## Acceptance -/

private theorem composes_accept {α : Type} {pr : Params} {fuel : Nat} {sel : Select}
    {others : List ModuleJudgment} {checks : InstanceChecks α} {supplied : DeclRef → Bool}
    {p : Program} {u : BoundUnit} {e : EntryDecl}
    (h : composes pr fuel sel others checks supplied p u e = .accept) :
    unitVerdicts pr sel others p u.modules [] = none ∧
      (walkEntry pr fuel checks p e).ended = true ∧
      sel (finishEntry pr checks supplied p u (walkEntry pr fuel checks p e)) = none := by
  simp only [composes, composeEntries] at h
  split at h <;> try contradiction
  rename_i passed
  split at h
  · rename_i ended
    split at h <;> try contradiction
    rename_i quiet
    refine ⟨passed, by simpa using ended, ?_⟩
    simpa using quiet
  · contradiction

private theorem judged_empty {pr : Params} {sel : Select} {others : List ModuleJudgment} {p : Program}
    {ms : List ModId} (hs : SelectsByContent sel) (h : unitVerdicts pr sel others p ms [] = none)
    {m : ModId} (hm : m ∈ ms) {j : ModuleJudgment} (hj : j ∈ chapter5Judgments pr)
    (stage : (j.stage != .semantic) = true) : j.judge p m = [] := by
  unfold unitVerdicts at h
  dsimp only at h
  split at h
  · contradiction
  rename_i none
  have empty := (hs.2.2 _).mp none
  rw [List.nil_append] at empty
  cases rs : j.judge p m with
  | nil => rfl
  | cons r rs' =>
    exfalso
    have mem : (j.stage, r) ∈ (ms.flatMap fun m => tagged (chapter5Judgments pr ++ others) p m).filter
        (·.1 != .semantic) := by
      refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨m, hm, List.mem_flatMap.mpr
        ⟨j, List.mem_append_left _ hj, List.mem_map.mpr ⟨r, by rw [rs]; exact List.mem_cons_self, rfl⟩⟩⟩, ?_⟩
      exact stage
    rw [empty] at mem
    cases mem

/-! ## The functions a closure's instances name -/

mutual
/-- The functions an instance and its function-kind actuals name. -/
def Inst.refs : Inst → List DeclRef
  | ⟨r, _, fns⟩ => r :: Inst.refsList fns

def Inst.refsList : List Inst → List DeclRef
  | [] => []
  | i :: is => Inst.refs i ++ Inst.refsList is
end

def Within (D : DeclRef → Prop) (i : Inst) : Prop := ∀ r ∈ i.refs, D r

private theorem within_list {D : DeclRef → Prop} :
    ∀ {xs : List Inst}, (∀ r ∈ Inst.refsList xs, D r) ↔ ∀ i ∈ xs, Within D i
  | [] => by simp [Inst.refsList]
  | x :: xs => by
    simp only [Inst.refsList, List.mem_append, List.mem_cons, forall_eq_or_imp]
    rw [← within_list (xs := xs)]
    exact ⟨fun h => ⟨fun r hr => h r (.inl hr), fun r hr => h r (.inr hr)⟩,
      fun h r hr => hr.elim (h.1 r) (h.2 r)⟩

private theorem within_mk {D : DeclRef → Prop} {r : DeclRef} {tys : List TyRef} {fns : List Inst} :
    Within D ⟨r, tys, fns⟩ ↔ D r ∧ ∀ i ∈ fns, Within D i := by
  rw [← within_list]
  simp only [Within, Inst.refs, List.mem_cons, forall_eq_or_imp]

private theorem within_fns {D : DeclRef → Prop} {i : Inst} (h : Within D i) : D i.fn ∧ ∀ j ∈ i.fns, Within D j := by
  obtain ⟨r, tys, fns⟩ := i
  exact within_mk.mp h

def MemoOk (D : DeclRef → Prop) (memo : ActualMemo) : Prop := ∀ x ∈ memo, Within D x.2

section actuals
variable {D : DeclRef → Prop} {i : Inst}

private theorem run_ref (r : DeclRef) (tys : List TyRef) (fns : List FnArg) (memo : ActualMemo) :
    (fnActual i (.ref r tys fns)).run memo =
      (some ⟨r, tys.map (substTy i), ((fnActualsWith i fns).run memo).1⟩, ((fnActualsWith i fns).run memo).2) := by
  rw [fnActual]
  rfl

private theorem run_cons (a : FnArg) (as : List FnArg) (memo : ActualMemo) :
    (fnActualsWith i (a :: as)).run memo =
      match memo.lookup a with
      | some j => (j :: ((fnActualsWith i as).run memo).1, ((fnActualsWith i as).run memo).2)
      | none =>
        match (fnActual i a).run memo with
        | (some j, next) =>
          (j :: ((fnActualsWith i as).run ((a, j) :: next)).1, ((fnActualsWith i as).run ((a, j) :: next)).2)
        | (none, next) => (fnActualsWith i as).run next := by
  rw [fnActualsWith]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases memo.lookup a with
  | some j => rfl
  | none =>
    simp only [StateT.run_bind]
    rcases (fnActual i a).run memo with ⟨_ | j, next⟩ <;> rfl

mutual
private theorem actual_within (hi : ∀ j ∈ i.fns, Within D j) : ∀ (a : FnArg) (memo : ActualMemo),
    (∀ r ∈ FnArg.refs a, D r) → MemoOk D memo →
    (∀ j, ((fnActual i a).run memo).1 = some j → Within D j) ∧ MemoOk D ((fnActual i a).run memo).2
  | .formal k, memo, _, hm => by
    rw [fnActual]
    exact ⟨fun j h => hi j (List.mem_of_getElem? h), hm⟩
  | .ref r tys fns, memo, ha, hm => by
    simp only [FnArg.refs, List.mem_cons, forall_eq_or_imp] at ha
    obtain ⟨list, memo'⟩ := actuals_within hi fns memo ha.2 hm
    rw [run_ref]
    refine ⟨fun j h => ?_, memo'⟩
    cases h
    exact within_mk.mpr ⟨ha.1, list⟩

private theorem actuals_within (hi : ∀ j ∈ i.fns, Within D j) : ∀ (as : List FnArg) (memo : ActualMemo),
    (∀ r ∈ FnArg.refsList as, D r) → MemoOk D memo →
    (∀ j ∈ ((fnActualsWith i as).run memo).1, Within D j) ∧ MemoOk D ((fnActualsWith i as).run memo).2
  | [], memo, _, hm => by
    rw [fnActualsWith]
    exact ⟨fun _ h => (nomatch h), hm⟩
  | a :: as, memo, ha, hm => by
    simp only [FnArg.refsList, List.mem_append] at ha
    rw [run_cons]
    cases found : memo.lookup a with
    | some j =>
      obtain ⟨list, memo'⟩ := actuals_within hi as memo (fun r h => ha r (.inr h)) hm
      refine ⟨fun x hx => ?_, memo'⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm _ (Selection.lookup_mem found)
      · exact list x hx
    | none =>
      obtain ⟨one, step⟩ := actual_within hi a memo (fun r h => ha r (.inl h)) hm
      dsimp only
      rcases eq : (fnActual i a).run memo with ⟨_ | j, next⟩
      · rw [eq] at step
        exact actuals_within hi as next (fun r h => ha r (.inr h)) step
      · rw [eq] at one step
        have good := one j rfl
        obtain ⟨list, memo'⟩ := actuals_within hi as ((a, j) :: next) (fun r h => ha r (.inr h))
          (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact good
            · exact step x hx)
        refine ⟨fun x hx => ?_, memo'⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact good
        · exact list x hx
end

private theorem fnActuals_within (hi : ∀ j ∈ i.fns, Within D j) {as : List FnArg}
    (ha : ∀ r ∈ FnArg.refsList as, D r) : ∀ j ∈ fnActuals i as, Within D j :=
  (actuals_within hi as [] ha fun _ h => nomatch h).1

end actuals

/-! ## The closure -/

theorem closureLoop_all {pr : Params} {p : Program} (P : Inst → Prop)
    (step : ∀ i, P i → ∀ j ∈ succsOf pr p i, P j) :
    ∀ (fuel : Nat) (qs : List Nat) (vs : List (Inst × Option Nat)), (∀ x ∈ vs, P x.1) →
      ∀ x ∈ (closureLoop pr p fuel qs vs).1, P x.1 := by
  intro fuel
  induction fuel with
  | zero => intro qs vs h; cases qs <;> exact h
  | succ k ih =>
    intro qs vs h
    cases qs with
    | nil => exact h
    | cons q qs =>
      simp only [closureLoop]
      split
      · exact ih qs vs h
      · rename_i iv got
        refine ih _ _ fun x hx => ?_
        rcases List.mem_append.mp hx with hx | hx
        · exact h x hx
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
          exact step iv.1 (h iv (List.mem_of_getElem? got)) j (List.mem_filter.mp hj).1

private theorem definition_found {p : Program} {n : ModId} {name : String} {x : ModId × FileId × DeclView}
    (h : definitionOf p (.decl n name) = some x) :
    x.1 = n ∧ x.2.1 ∈ p.recordsOf n ∧ x.2.2 ∈ (p.view x.2.1).decls := by
  unfold definitionOf at h
  obtain ⟨f, hf, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, (List.mem_filter.mp hf).1, List.mem_of_find?_eq_some hd⟩

private theorem function_domain {k : DeclKind} (h : k.domain = .callable) : k = .func := by
  cases k <;> first | rfl | cases h

theorem call_reference {p : Program} {m : ModId} {f : FileId} {d : DeclView} (hd : d ∈ (p.view f).decls)
    {c : CallView} (hc : c ∈ (d.typingIn m).calls) {q : Path} {tys : List TyRef} {fns : List FnArg}
    (h : c.callee = .func q tys fns) : q ∈ (p.view f).references m := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, ?_⟩)
  unfold DeclView.pathsIn
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, by rw [h]; exact List.mem_cons_self⟩)

/-- A call of an instance of declared functions gives one again. -/
private theorem call_within {pr : Params} {p : Program} {u : BoundUnit} (hu : boundUnit p = .ok u)
    (args : CallArgumentsDeclared p u.modules) {i : Inst} (hi : Within (FunctionDeclared p u.modules) i) :
    ∀ j ∈ succsOf pr p i, Within (FunctionDeclared p u.modules) j := by
  intro j hj
  obtain ⟨own, fns⟩ := within_fns hi
  obtain ⟨s, hs, hj⟩ := List.mem_filterMap.mp ((L3.mem_dedup j _).mp hj)
  cases s with
  | op => cases hj
  | inst j' site =>
    cases hj
    unfold callsOf at hs
    split at hs
    · cases hs
    next n f d found =>
      cases hr : i.fn with
      | prel s => rw [hr] at found; cases found
      | decl n' name =>
        rw [hr] at found own
        obtain ⟨rfl, hf, hd⟩ := definition_found found
        obtain ⟨c, hc, hs⟩ := List.mem_filterMap.mp hs
        unfold stepOf at hs
        split at hs
        · obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.mp hs
          cases eq
          exact fns _ (List.mem_of_getElem? ha)
        next q tys as callee =>
          obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp hs
          cases eq
          refine within_mk.mpr ⟨?_, fnActuals_within fns (args _ own.1 _ hf _ hd _ hc _ _ _ callee)⟩
          unfold resolveFn at hr
          split at hr
          next r' d' target =>
            cases hr
            obtain ⟨k, name, rfl, hk, x, hx, dom, nm⟩ := path_declared hu own.1 hf
              (.inr (call_reference hd hc callee)) target
            exact ⟨hk, x, hx, function_domain dom, nm⟩
          · cases hr
            trivial
          · cases hr
        · cases hs

/-- The closure may start at several source functions. Each root has
no function arguments, and every later step preserves declaration. -/
theorem closure_declared {pr : Params} {p : Program} {u : BoundUnit}
    (hu : boundUnit p = .ok u) (args : CallArgumentsDeclared p u.modules)
    {roots : List Inst} (initial : ∀ i ∈ roots, i.fns = [] ∧ FunctionDeclared p u.modules i.fn)
    {fuel : Nat} {qs : List Nat} {x : Inst × Option Nat}
    (mem : x ∈ (closureLoop pr p fuel qs (roots.map (·, none))).1) :
    FunctionDeclared p u.modules x.1.fn := by
  refine (within_fns (D := FunctionDeclared p u.modules) (i := x.1) ?_).1
  refine closureLoop_all _ (fun i hi => call_within hu args hi) fuel qs _ ?_ x mem
  intro y hy
  obtain ⟨⟨r, ts, fs⟩, start, rfl⟩ := List.mem_map.mp hy
  obtain ⟨empty, declared⟩ := initial _ start
  change fs = [] at empty
  subst fs
  exact within_mk.mpr ⟨declared, fun _ h => nomatch h⟩

/-- A declared function of an accepted unit has its definition or is
supplied. -/
private theorem declared_defined {_pr : Params} {p : Program} {supplied : DeclRef → Bool} {ms : List ModId}
    (forms : ∀ m ∈ ms, mod7 p m = []) (pend : ∀ m ∈ ms, pendingDecls p supplied m = [])
    {n : ModId} {name : String} (h : FunctionDeclared p ms (.decl n name)) :
    (definitionOf p (.decl n name)).isSome = true ∨ supplied (.decl n name) = true := by
  obtain ⟨hn, ⟨f, d⟩, hx, kind, nm⟩ := h
  dsimp only at kind nm
  subst nm
  obtain ⟨f', hf, hd⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1
  obtain ⟨d', hd, eq⟩ := List.mem_map.mp hd
  cases eq
  cases iface : p.isInterfaceOf n f with
  | false =>
    left
    have body : d.body = true := by
      have none := List.flatMap_eq_nil_iff.mp (forms n hn) f hf
      dsimp only at none
      have here := List.filterMap_eq_nil_iff.mp none d
        (List.mem_filter.mpr ⟨hd, by rw [kind]; rfl⟩)
      cases b : d.body with
      | true => rfl
      | false => simp [iface, b] at here
    have impl : f ∈ p.implRecords n := by
      refine List.mem_filter.mpr ⟨hf, ?_⟩
      unfold Program.isInterfaceOf at iface
      cases a : isInterface f <;> cases b : p.isBundleModule n <;> simp_all
    unfold definitionOf
    rw [List.findSome?_isSome_iff]
    refine ⟨f, impl, ?_⟩
    rw [Option.isSome_map, List.find?_isSome]
    exact ⟨d, hd, by simp [kind, body, show (DeclKind.func == DeclKind.func) = true from rfl]⟩
  | true =>
    unfold Program.isInterfaceOf at iface
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at iface
    have at_ : f = n.interfaceFile := by
      have dir : f.1 = n.dir := by
        simp only [Program.recordsOf, iface.2, Bool.false_eq_true, ↓reduceIte] at hf
        rcases List.mem_append.mp hf with hf | hf
        · split at hf
          · rw [List.mem_singleton.mp hf]; rfl
          · cases hf
        · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
          rfl
      exact Prod.ext dir (eq_of_beq iface.1)
    subst at_
    have none := pend n hn
    unfold pendingDecls at none
    simp only [iface.2, Bool.false_eq_true, ↓reduceIte] at none
    have here := List.filterMap_eq_nil_iff.mp none d (List.mem_filter.mpr ⟨hd, by rw [kind]; rfl⟩)
    split at here
    · rename_i ok
      simpa using ok
    · cases here

/-- The same closure argument works with all nongeneric definitions as
roots. Their function arguments are empty at the start of the walk. -/
theorem declared_closure {pr : Params} {p : Program} {u : BoundUnit}
    (unit : boundUnit p = .ok u) (args : CallArgumentsDeclared p u.modules)
    {seeds : List Inst} (roots : ∀ i ∈ seeds, FunctionDeclared p u.modules i.fn ∧ i.fns = [])
    (fuel : Nat) (queue : List Nat) :
    ∀ x ∈ (closureLoop pr p fuel queue (seeds.map (·,none))).1,
      FunctionDeclared p u.modules x.1.fn := by
  intro x hx
  have good : Within (FunctionDeclared p u.modules) x.1 := by
    refine closureLoop_all _ (fun i hi => call_within unit args hi) fuel queue _ (fun y hy => ?_) x hx
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hy
    obtain ⟨own,empty⟩ := roots i mem
    rcases i with ⟨fn,tys,fs⟩
    change fs = [] at empty
    subst fs
    exact within_mk.mpr ⟨own,fun _ h => nomatch h⟩
  exact (within_fns good).1

theorem composedClosureDefined : ComposedClosureDefined := by
  intro α pr fuel sel others checks supplied p u e hs hu entry args accepted x hx
  obtain ⟨verdicts, _, quiet⟩ := composes_accept accepted
  have forms : ∀ m ∈ u.modules, mod7 p m = [] := fun m hm =>
    judged_empty hs verdicts hm (j := mod7Judgment) (by simp [chapter5Judgments]) rfl
  have pend : ∀ m ∈ u.modules, pendingDecls p supplied m = [] := by
    have empty := (hs.2.2 _).mp quiet
    unfold finishEntry at empty
    have empty := List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.map_eq_nil_iff.mp empty)).1
    exact fun m hm => List.flatMap_eq_nil_iff.mp empty.1 m hm
  have good : Within (FunctionDeclared p u.modules) x.1 := by
    refine closureLoop_all _ (fun i hi => call_within hu args hi) fuel [0] _ (fun y hy => ?_) x hx
    rw [List.mem_singleton.mp hy]
    exact within_mk.mpr ⟨entry, fun _ h => nomatch h⟩
  have own := (within_fns good).1
  cases hr : x.1.fn with
  | prel n => exact .inr (.inr ⟨n, rfl⟩)
  | decl n name =>
    rw [hr] at own
    exact (declared_defined (_pr := pr) forms pend own).imp_right .inl

/-! ## The heap -/

theorem noHeapReportUsesHeap : NoHeapReportUsesHeap := by
  intro pr fuel p e r h
  unfold noHeapReport chooseHeapReport at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  next kv found =>
    have user := List.find?_some found
    simp only [Bool.and_eq_true, List.contains_iff_mem] at user
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp user.2
    obtain ⟨hy, yes⟩ := List.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    dsimp only at eq yes
    refine ⟨x, hx, eq_of_beq yes, ?_⟩
    rw [eq, ← Option.some.inj h]
    rfl

theorem noHeapClosureSound : NoHeapClosureSound := by
  intro α pr fuel sel others checks supplied p u e hs _ heap accepted x hx
  obtain ⟨_, ended, quiet⟩ := composes_accept accepted
  let fn := entryFunction p.ownRoot e
  have flags : closureEnds pr fuel p fn = true ∧
      ∀ y ∈ heapAnswers pr fuel p (closure pr fuel p fn), y.2.isSome = true := by
    unfold walkEntry at ended
    simp only [heap, ↓reduceIte, Bool.and_eq_true, Option.all_some, List.all_eq_true] at ended
    exact ⟨ended.1.1, ended.2⟩
  have silent : noHeapReport pr fuel p fn = none := by
    have empty := (hs.2.2 _).mp quiet
    unfold finishEntry at empty
    have empty := (List.append_eq_nil_iff.mp (List.map_eq_nil_iff.mp empty)).2
    simp only [walkEntry, heap, ↓reduceIte, Option.bind_some, Option.toList_eq_nil_iff] at empty
    exact empty
  obtain ⟨nd, closed, report⟩ := closureWalk_closed pr p fn fuel flags.1
  have decided := flags.2 (x.1, usesHeapOnOwn pr fuel p x.1) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  cases answer : usesHeapOnOwn pr fuel p x.1 with
  | none => simp [answer] at decided
  | some b =>
    cases b with
    | false => rfl
    | true =>
      exfalso
      have inside : x.1 ∈ (closure pr fuel p fn).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
      have member : x.1 ∈ ((closure pr fuel p fn).map Prod.fst).filter
          fun i => usesHeapOnOwn pr fuel p i == some true :=
        List.mem_filter.mpr ⟨inside, by rw [answer]; rfl⟩
      have nd' := List.Nodup.sublist (List.filter_sublist
        (p := fun i => usesHeapOnOwn pr fuel p i == some true)) nd
      have sub : ((closure pr fuel p fn).map Prod.fst).filter
          (fun i => usesHeapOnOwn pr fuel p i == some true) ⊆ (closure pr fuel p fn).map Prod.fst :=
        fun _ h => (List.mem_filter.mp h).1
      have ne := List.ne_nil_of_mem member
      rw [silent] at report
      unfold L3.heapReport at report
      dsimp only at report
      cases first : ((closure pr fuel p fn).map Prod.fst).find? (fun i =>
          introduces (succsOf pr p) (requiresSet (succsOf pr p)
            (((closure pr fuel p fn).map Prod.fst).filter
              fun i => usesHeapOnOwn pr fuel p i == some true) ((closure pr fuel p fn).map Prod.fst))
            (componentOf (succsOf pr p) ((closure pr fuel p fn).map Prod.fst) i)) with
      | none =>
        obtain ⟨i, hi, ok⟩ := HeapComponents.introducing_exists closed nd' sub ne
        exact absurd ok (List.find?_eq_none.mp first i hi)
      | some i =>
        rw [first] at report
        simp only [Option.bind_eq_bind, Option.bind_some] at report
        have introduced := List.find?_some first
        obtain ⟨w, inC, user⟩ := HeapComponents.introducing_user closed nd' sub ne
          (List.mem_of_find?_eq_some first) introduced
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (sub user)
        obtain ⟨k, hk, at_⟩ := List.mem_iff_getElem.mp hy
        have pos : (k, y) ∈ indexed (closure pr fuel p fn) := by
          unfold indexed
          refine List.mem_iff_getElem.mpr ⟨k, by simpa using hk, ?_⟩
          simp [at_]
        cases last : (indexed (closure pr fuel p fn)).find? (fun x =>
            (componentOf (succsOf pr p) ((closure pr fuel p fn).map Prod.fst) i).contains x.2.1 &&
              (((closure pr fuel p fn).map Prod.fst).filter
                fun i => usesHeapOnOwn pr fuel p i == some true).contains x.2.1) with
        | none =>
          refine absurd ?_ (List.find?_eq_none.mp last _ pos)
          rw [Bool.and_eq_true]
          exact ⟨List.contains_iff_mem.mpr inC, List.contains_iff_mem.mpr user⟩
        | some z =>
          rw [last] at report
          simp at report

/-! ## The other entries -/

section entries
variable (p : Program) (es : List EntryDecl)

private theorem entries_agree (m : ModId) : Agree (withEntries p es) p m :=
  .ofGraph (EntryChange.sameData p es) (fun f _ => EntryChange.viewEq p es f)
    fun n _ => EntryChange.viewEq p es n.interfaceFile

private theorem definition_eq (r : DeclRef) : definitionOf (withEntries p es) r = definitionOf p r := by
  cases r with
  | prel _ => rfl
  | decl n name => simp only [definitionOf, (entries_agree p es n).implEq, EntryChange.viewEq]

private theorem calls_eq (pr : Params) (i : Inst) : callsOf pr (withEntries p es) i = callsOf pr p i := by
  have fn (n : ModId) (f : FileId) (q : Path) :
      resolveFn pr (withEntries p es) n f q = resolveFn pr p n f q := by
    simp only [resolveFn, EntryChange.pathEq]
  have step (n : ModId) (f : FileId) : stepOf pr (withEntries p es) n f i = stepOf pr p n f i := by
    funext c
    simp only [stepOf, fn]
  simp only [callsOf, definition_eq, step]

private theorem succs_eq (pr : Params) (i : Inst) : succsOf pr (withEntries p es) i = succsOf pr p i := by
  simp only [succsOf, calls_eq]

private theorem loop_eq (pr : Params) (n : Nat) (qs : List Nat) (vs : List (Inst × Option Nat)) :
    closureLoop pr (withEntries p es) n qs vs = closureLoop pr p n qs vs := by
  induction n generalizing qs vs with
  | zero => cases qs <;> rfl
  | succ n ih =>
    cases qs with
    | nil => rfl
    | cons q qs => simp only [closureLoop, succs_eq, ih]

private theorem types_eq (i : Inst) : typesOf (withEntries p es) i = typesOf p i := by
  unfold typesOf
  rw [definition_eq]

private theorem uses_eq (pr : Params) (fuel : Nat) (i : Inst) :
    usesHeapOnOwn pr fuel (withEntries p es) i = usesHeapOnOwn pr fuel p i := by
  unfold usesHeapOnOwn
  rw [calls_eq, types_eq]

private theorem answers_eq (pr : Params) (fuel : Nat) (vs : List (Inst × Option Nat)) :
    heapAnswers pr fuel (withEntries p es) vs = heapAnswers pr fuel p vs := by
  simp only [heapAnswers, uses_eq]

private theorem choose_eq (pr : Params) (vs : List (Inst × Option Nat)) (xs : List (Inst × Option Bool)) :
    chooseHeapReport pr (withEntries p es) vs xs = chooseHeapReport pr p vs xs := by
  simp only [chooseHeapReport, succs_eq, declSite, definition_eq]

private theorem pending_eq (supplied : DeclRef → Bool) (m : ModId) :
    pendingDecls (withEntries p es) supplied m = pendingDecls p supplied m := by
  simp only [pendingDecls, (entries_agree p es m).bundle, EntryChange.viewEq, definition_eq]

private theorem verdicts_eq (pr : Params) (sel : Select) {others : List ModuleJudgment}
    (ho : ∀ j ∈ others, ∀ m, j.judge (withEntries p es) m = j.judge p m) (ms : List ModId)
    (front : List (Stage × Rejection)) :
    unitVerdicts pr sel others (withEntries p es) ms front = unitVerdicts pr sel others p ms front := by
  have same : ∀ m, tagged (chapter5Judgments pr ++ others) (withEntries p es) m =
      tagged (chapter5Judgments pr ++ others) p m := by
    intro m
    refine EntryChange.flatMap_agree fun j hj => ?_
    rcases List.mem_append.mp hj with hj | hj
    · rw [(entries_agree p es m).chapter5 pr j hj]
    · rw [ho j hj m]
  simp only [unitVerdicts, same]

end entries

theorem entriesIndependent : EntriesIndependent := by
  intro α pr fuel sel others left right supplied p u e es
  dsimp only
  rintro ⟨ho, runs, ends⟩
  have root : (withEntries p es).ownRoot = p.ownRoot := (EntryChange.sameData p es).ownRootEq
  have walk := loop_eq p es pr fuel [0] [(⟨entryFunction p.ownRoot e, [], []⟩, none)]
  have ended : entryWalksEnd pr fuel left p e = entryWalksEnd pr fuel right (withEntries p es) e := by
    simp only [scheduleEnds, closure, root, walk] at ends
    simp only [entryWalksEnd, walkEntry, root, walk, answers_eq, ends]
  have conditions : entryConditions pr fuel left supplied p u e =
      entryConditions pr fuel right supplied (withEntries p es) u e := by
    have runs : (inspectVisits left p (walkEntry pr fuel left p e).functions
          (walkEntry pr fuel left p e).visits).reports =
        (inspectVisits right (withEntries p es) (walkEntry pr fuel right (withEntries p es) e).functions
          (walkEntry pr fuel right (withEntries p es) e).visits).reports := runs
    unfold entryConditions finishEntry
    dsimp only
    rw [runs]
    simp only [walkEntry, root, walk, answers_eq, funext (pending_eq p es supplied),
      funext (choose_eq p es pr _)]
  refine ⟨ended, conditions, ?_⟩
  unfold entryWalksEnd at ended
  unfold entryConditions at conditions
  simp only [composes, composeEntries, verdicts_eq p es pr sel ho, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, ended, List.flatMap_cons, List.flatMap_nil, conditions]

/-- Recover the signature from the same declaration the signature stage
read. This also covers a private function the build selects by name. -/
theorem check_processSignature {α : Type} {pr : Params} {fuel : Nat} {sel : Select}
    {others : List ModuleJudgment} {checks : InstanceChecks α} {supplied : DeclRef → Bool}
    {p : Program} {selected : Option DeclRef} (hs : SelectsByContent sel)
    (ha : check pr fuel sel others checks supplied p selected = .accept)
    {r : DeclRef} (chosen : r ∈ entryCandidates p selected)
    {m : ModId} {f : FileId} {d : DeclView} (decl : entryDeclaration p r = some (m, f, d)) :
    processSignature pr p m f d = true := by
  simp only [check] at ha
  split at ha <;> try contradiction
  split at ha <;> try contradiction
  rename_i passed
  unfold unitVerdicts at passed
  dsimp only at passed
  split at passed
  · contradiction
  rename_i quiet
  have empty := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp ((hs.2.2 _).mp quiet)).1).2
  unfold entrySignatureReports at empty
  have clean := List.map_eq_nil_iff.mp empty
  cases fit : processSignature pr p m f d with
  | true => rfl
  | false =>
    have report : ∃ a, entrySignatureFailure pr p r = some a := by
      simp [entrySignatureFailure, decl, fit]
    obtain ⟨a, found⟩ := report
    have mem : a ∈ (entryCandidates p selected).filterMap (entrySignatureFailure pr p) :=
      List.mem_filterMap.mpr ⟨r, chosen, found⟩
    rw [clean] at mem
    contradiction

end Kernel.Modules
