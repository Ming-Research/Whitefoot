module

public import Whitefoot.ReadProgram.ContractReads
public import Whitefoot.ReadProgram.InstancesProof
public import Whitefoot.StateCallLengths
public import Whitefoot.TypeProof.InstanceKeys

/-!
# What acceptance gives of a boundary's parameters and row (TYPE-8, FN-2, EFF-1)

The referent of a plain reference is no run: its written type is none, since a run
below `&` makes the parameter one over a run, and no type argument of the instance
is one (`InstanceKeys`). A name that chapter 9 takes for a run has an element in the
signature, as its formation asks. And EFF-1 refuses a write of a page count.
-/

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Contracts

open Modules (Inst)
open L3.InstanceKeys (Clean root_clean arguments_no_run)

local instance : DecidableEq Ty := Ty.decEq

/-! ## The instances of the walk -/

private theorem loop_clean {pr : Modules.Params} {p : Modules.Program}
    (step : ∀ i, Clean i → ∀ j ∈ Modules.succsOf pr p i, Clean j) :
    ∀ (fuel : Nat) (qs : List Nat) (vs : List (Inst × Option Nat)), (∀ x ∈ vs, Clean x.1) →
      ∀ x ∈ (Modules.closureLoop pr p fuel qs vs).1, Clean x.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro qs vs all
    cases qs with
    | nil => simpa [Modules.closureLoop] using all
    | cons q qs => simpa [Modules.closureLoop] using all
  | succ n ih =>
    intro qs vs all
    cases qs with
    | nil => simpa [Modules.closureLoop] using all
    | cons q qs =>
      rw [Modules.closureLoop]
      split
      · exact ih _ _ all
      · rename_i now found
        refine ih _ _ fun x hx => ?_
        rcases List.mem_append.mp hx with old | new
        · exact all x old
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp new
          exact step _ (all _ (List.mem_of_getElem? found)) j (List.mem_filter.mp hj).1

/-- No instance a program is read for has a run for a type argument. -/
theorem instances_clean {g : Given} {p : SourceProgram} {sel : Modules.Select} {u : Modules.BoundUnit}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram p) u) :
    ∀ i ∈ (partsOf g p).instances, Clean i := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  refine loop_clean (fun _ clean _ => L3.InstanceKeys.called passed clean) _ _ _ (fun y hy => ?_) x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ((L3.mem_dedup _ _).mp hj)
  exact root_clean r

/-! ## The referents of a callable -/

private theorem subst_no_run {σ : List Ty} {ρ : List CArg} {φ : List FnTy}
    (args : ∀ t ∈ σ, ∀ q e, t ≠ .run q e) {t : Ty} (own : ∀ q e, t ≠ .run q e) : ∀ q e, t.subst σ ρ φ ≠ .run q e := by
  intro q e eq
  cases t with
  | run q' e' => exact own q' e' rfl
  | param k =>
    rw [Ty.subst, List.getD_eq_getElem?_getD] at eq
    cases found : σ[k]? with
    | none =>
      rw [found] at eq
      have eq : Ty.param k = .run q e := eq
      cases eq
    | some v =>
      rw [found] at eq
      exact args v (List.mem_of_getElem? found) q e eq
  | _ =>
    rw [Ty.subst] at eq
    cases eq

private theorem written_referent {sc : NameScope} {x : Modules.Param} {t : Ty} (h : paramMT sc x = .ref (.one t)) :
    ∀ q e, t ≠ .run q e := by
  rintro q e rfl
  unfold paramMT at h
  split at h
  · rename_i v _
    split at h
    · cases v <;> simp [RefKind.ofReferent] at h
    · cases h
  · cases h

/-- A plain reference of a callable refers to no run. -/
theorem referent_no_run {g : Given} {p : SourceProgram} {sel : Modules.Select} {u : Modules.BoundUnit}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram p) u) {c : Callable}
    (mem : c ∈ (builtOf g p).callables) {x : String} {t : Ty} (param : (x, MT.ref (.one t)) ∈ c.params) :
    ∀ q e, t ≠ .run q e := by
  have clean : Clean c.inst := by
    obtain ⟨i, hi, got⟩ := List.mem_filterMap.mp mem
    obtain ⟨⟨_, _, _⟩, _, call⟩ := Option.bind_eq_some_iff.mp got
    rw [(keyOf call).2.2.2.1]
    exact instances_clean passed i hi
  obtain ⟨_, _, m, file, d, tree, _, made⟩ := callableOf mem
  unfold callableAt at made
  dsimp only at made
  split at made
  · rename_i σ ρ φ args fns
    have params := (congrArg Callable.params (Option.some.inj made)).symm
    rw [params] at param
    obtain ⟨w, _, eq⟩ := List.mem_map.mp param
    have typed := (Prod.mk.inj eq).2
    cases written : paramMT (NameScope.of (builtOf g p).parts.given.modules (builtOf g p).parts.given.types
        (builtOf g p).parts.raw m file d) w with
    | owned v =>
      rw [written] at typed
      cases typed
    | unread =>
      rw [written] at typed
      cases typed
    | ref k =>
      rw [written] at typed
      cases k with
      | run =>
        rw [MT.subst] at typed
        cases typed
      | one v =>
        rw [MT.subst] at typed
        cases typed
        exact subst_no_run (arguments_no_run clean args) (written_referent written)
  · cases made

/-! ## The names taken for runs -/

private theorem run_row (inv : Inventory) (ts : List Ty) (cs : List CArg) (fs : List FnTy) :
    L3.slotType inv (.named (.prelude "Run") ts cs fs) = none := by
  have unnamed : namedRow (.prelude "Run") cs = none := by
    first
      | (simp [namedRow]; done)
      | (cases cs <;> rfl)
  have row : (rowOf inv (.named (.prelude "Run") ts cs fs)).parts = .fieldsOwned ∨
      (rowOf inv (.named (.prelude "Run") ts cs fs)).parts = .payloadFieldsOwned ∨
      (rowOf inv (.named (.prelude "Run") ts cs fs)).parts = .noStep := by
    simp only [rowOf, unnamed]
    split
    · unfold classRow
      split
      · exact .inr (.inl rfl)
      · split
        · exact .inl rfl
        · split
          · exact .inr (.inr rfl)
          · exact .inl rfl
    · exact .inl rfl
  unfold L3.slotType elementType
  rcases row with e | e | e <;> simp [e]

private theorem bare_entries (inv : Inventory) (cs : List CArg) (fs : List FnTy) :
    L3.slotType inv (.named (.prelude "Entries") [] cs fs) = none := by
  unfold L3.slotType elementType
  simp [Ranges.entries_parts]

/-- An element of a type that is no run makes its name one of a run's. -/
theorem element_referent (J : ChapterInput) {t : Ty} (plain : ∀ q e, t ≠ .run q e)
    (element : (J.chapterSetting.element (MT.owned t)).isSome = true) : Ranges.Referent t := by
  have slot : L3.slotType J.inv t ≠ none := by
    intro no
    have none_ : J.chapterSetting.element (MT.owned t) = none := by
      change (if J.cells.keyed t then none else (L3.slotType J.inv t).bind partMode) = none
      rw [no]
      split <;> rfl
    rw [none_] at element
    cases element
  cases t with
  | run q e => exact absurd rfl (plain q e)
  | named d ts cs fs =>
    cases d with
    | prelude n =>
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact slot (run_row ..)
      · rintro rfl rfl
        exact slot (bare_entries ..)
    | _ => trivial
  | _ => trivial

/-- `Ranges.Referent` of each plain reference of a boundary. A parameter whose type's
name is a run's is among the ranges of the signature, where its formation asks for an
element. -/
theorem referents {g : Given} {p : SourceProgram} {r : Parallel} (read : readParallel g p = .ok r)
    (clear : r.unread = []) {sel : Modules.Select} {u : Modules.BoundUnit}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram p) u) {t : Tree}
    (mem : t ∈ r.built.source.decls) (fn : t.prod = "fn_decl") {sig : EntrySig r.input.chapterSetting}
    (entry : r.params.entry (readFn t) = some sig) (formed : sig.formed = true) {bd : Boundary Ty RelClause}
    (selected : boundaryOf r.calls.functions (readFn t).name = some bd) :
    ∀ q ∈ bd.params, q.mode = .ref → Ranges.Referent q.type := by
  obtain ⟨same, _, _, _, ok⟩ := parallelOrigin read
  have hf : readFn t ∈ r.built.source.fns := by
    have mem := mem
    rw [same] at mem ⊢
    change readFn t ∈ (assemble ((builtOf g p).units.filterMap (·.2))).fns
    rw [assemble_fns]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr fn⟩, rfl⟩
  obtain ⟨c, bd', hc, hb, at_, _⟩ := parallelBoundary read hf
  cases Option.some.inj (at_.symm.trans selected)
  have signed : signatureOf r.built r.outer r.input.chapterSetting some c = some sig := by
    have entry := entry
    rw [stateEntry, hc] at entry
    exact entry
  obtain ⟨names_, runs⟩ := formed_parts formed
  have params := (signatureParams signed).2
  have ranges := (signatureClauses signed).2
  have distinct : (readFn t).params.Nodup := by
    have mem := mem
    have hc := hc
    rw [same] at mem hc
    rw [← (names (g := g) (p := p) t mem fn c hc).1, ← signatureNames signed]
    exact names_
  have source : unreadSource g p = [] := by
    have none_ := ok clear
    simp only [unreadData, List.append_eq_nil_iff] at none_
    exact none_.1
  intro q hq mode
  obtain ⟨k, atQ⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨v, atC, kind⟩ := ((boundaryParams hb).2 k).1 q atQ
  have inC := List.mem_of_getElem? atC
  have listed : Ranges.over true q = (writtenRanges t).any (·.1 == q.name) := by
    have mem := mem
    have hc := hc
    have hb := hb
    rw [same] at mem hc hb
    exact Ranges.boundaryRanges source mem fn distinct hc hb q hq
  have written : c.tree = some t := by
    have mem := mem
    have hc := hc
    rw [same] at mem hc
    obtain ⟨c', hc', _, tree, _⟩ := callable mem fn
    cases Option.some.inj (hc'.symm.trans hc)
    exact tree
  cases kind with
  | owned | run => cases mode
  | one x v =>
    have noRun : ∀ a e, v ≠ .run a e := by
      refine referent_no_run (c := c) passed ?_ inC
      have hc := hc
      rw [same] at hc
      exact (callable_mem hc).1
    by_cases over : Ranges.over true ({ name := x, mode := .ref, type := v } : BoundaryParam Ty) = true
    · have marked := listed.symm.trans over
      obtain ⟨e, he, name⟩ := List.any_eq_true.mp marked
      have ranged : e ∈ sig.ranges := by
        rw [ranges, written]
        exact he
      obtain ⟨y, hy, called, element⟩ := runs e ranged
      have inS : (x, MT.ref (.one v), true) ∈ sig.params := by
        rw [params]
        exact List.mem_map.mpr ⟨_, inC, rfl⟩
      have once := named_once (key := Prod.fst) names_ hy inS (called.trans (eq_of_beq name))
      rw [once] at element
      have element : (r.input.chapterSetting.element (MT.owned v)).isSome = true := element
      exact element_referent r.input noRun element
    · have off : Ranges.ranged true v = false := Bool.eq_false_iff.mpr over
      cases v with
      | run a e => exact absurd rfl (noRun a e)
      | named d ts cs fs =>
        cases d with
        | prelude n =>
          refine ⟨?_, ?_⟩
          · rintro rfl
            simp [Ranges.ranged] at off
          · rintro rfl _
            simp [Ranges.ranged] at off
        | _ => trivial
      | _ => trivial

/-! ## The page counts of a row -/

/-- EFF-1 refuses a write of a page count, whose path ends at the length. -/
theorem counts_read {g : Given} {p : SourceProgram} {r : Parallel} (read : readParallel g p = .ok r) {f : SourceFn}
    (hf : f ∈ r.built.source.fns) {bd : Boundary Ty RelClause}
    (selected : boundaryOf r.calls.functions f.name = some bd)
    (row : letI := r.built.typeSys; eff1Check bd.params bd.row = none) :
    ∀ e ∈ bd.row, e.pageCount = true → e.cat = .reads := by
  letI := r.built.typeSys
  obtain ⟨same, _⟩ := parallelOrigin read
  obtain ⟨c, bd', hc, hb, at_, _⟩ := parallelBoundary read hf
  cases Option.some.inj (at_.symm.trans selected)
  intro e he flag
  have last : e.steps.getLast? = some (.measure "len") := by
    rw [same] at hc hb
    exact counted_last hc hb e he flag
  obtain ⟨root, fixed, _⟩ := eff1Check_entry row he
  obtain ⟨q, hq, name⟩ := List.mem_map.mp root
  have found : ∃ x, bd.params.find? (·.name == e.root) = some x := by
    cases h : bd.params.find? (·.name == e.root) with
    | some x => exact ⟨x, rfl⟩
    | none => exact absurd (beq_iff_eq.mpr name) (List.find?_eq_none.mp h q (List.mem_filter.mp hq).1)
  obtain ⟨x, found⟩ := found
  have no := fixed x found
  cases cat : e.cat with
  | reads => rfl
  | writes =>
    unfold Entry.writesOtherMeasure at no
    rw [cat, last, flag] at no
    cases no

/-! ## The boundary of an accepted program -/

/-- `CallReading.boundary` of `StateCallsAgree.lean`, at a function of the source of a
program whose modules and rows are accepted. -/
theorem acceptedBoundaryRead {g : Given} {p : SourceProgram} {r : Parallel} (read : readParallel g p = .ok r)
    (clear : r.unread = []) {sel : Modules.Select} {u : Modules.BoundUnit}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram p) u) {t : Tree}
    (mem : t ∈ r.built.source.decls) (fn : t.prod = "fn_decl") {sig : EntrySig r.input.chapterSetting}
    (entry : r.params.entry (readFn t) = some sig) (formed : sig.formed = true)
    (refs : ∀ q ∈ sig.params, q.2.2 = (readFn t).refParams.contains q.1) {bd : Boundary Ty RelClause}
    (selected : boundaryOf r.calls.functions (readFn t).name = some bd)
    (row : letI := r.built.typeSys; eff1Check bd.params bd.row = none) :
    letI := r.built.typeSys
    BoundaryRead t sig (MT.owned : Ty → r.input.chapterSetting.Ty) bd := by
  have hf : readFn t ∈ r.built.source.fns := by
    have same := (parallelOrigin read).1
    rw [same] at mem ⊢
    change readFn t ∈ (assemble ((builtOf g p).units.filterMap (·.2))).fns
    rw [assemble_fns]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr fn⟩, rfl⟩
  exact parallelBoundaryRead read clear mem fn entry formed refs selected
    (referents read clear passed mem fn entry formed selected) (counts_read read hf selected row)

/-- `DescribePremises.callsRead`, from the acceptance of the modules and of the calls. `signatures`
is the state reading's: each signature is formed and marks the parameters written with `&`. -/
theorem acceptedCallReading {g : Given} {p : SourceProgram} {r : Parallel} (read : readParallel g p = .ok r)
    (clear : r.unread = []) {sel : Modules.Select} {u : Modules.BoundUnit}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram p) u)
    (signatures : ∀ f ∈ r.built.source.fns, ∀ sig, r.params.entry f = some sig →
      sig.formed = true ∧ ∀ q ∈ sig.params, q.2.2 = f.refParams.contains q.1)
    {states : String → Nat → OverlapAt Ty} (accepted : letI := r.built.typeSys; Accepted r.calls.functions states) :
    letI := r.built.typeSys
    Kernel.CallReading r.built.source r.params (MT.owned : Ty → r.input.chapterSetting.Ty) r.calls.functions := by
  letI := r.built.typeSys
  refine ⟨parallelOnce read, fun t mem fn sig entry bd selected => ?_⟩
  have hf : readFn t ∈ r.built.source.fns := by
    have same := (parallelOrigin read).1
    rw [same] at mem ⊢
    change readFn t ∈ (assemble ((builtOf g p).units.filterMap (·.2))).fns
    rw [assemble_fns]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr fn⟩, rfl⟩
  obtain ⟨formed, refs⟩ := signatures _ hf sig entry
  have row : eff1Check bd.params bd.row = none := by
    have selected := selected
    unfold boundaryOf at selected
    obtain ⟨f, found, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact fnCheck_row (accepted f (List.mem_of_find?_eq_some found))
  exact acceptedBoundaryRead read clear passed mem fn entry formed refs selected row

end Kernel.ReadProgram.Declarations.Contracts
