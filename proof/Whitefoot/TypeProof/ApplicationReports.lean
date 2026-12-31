module

public import Whitefoot.TypeProof.ArgumentChecks
public import Whitefoot.TypeProof.ConstSources
public import Whitefoot.TypeProof.ModuleResolution
public import Whitefoot.TypeProof.SelectedItems

/-! # Reports of the written applications in a module -/

@[expose] public section


namespace Kernel.L3.ApplicationReports
open Modules (Params ModId FileId DeclView Site TyW WTok)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
  {f : FileId} {d : DeclView} {sc : NameScope}

/-- Reuse the very typing state whose staged list feeds argumentReports. -/
theorem staged_mem (hd : (f, d) ∈ moduleDecls p m) {bad : Staged}
    (h : bad ∈ argumentFaults (NameScope.of pr l3 p m f d)) :
    bad ∈ moduleStaged pr l3 p m := by
  let scope := NameScope.of pr l3 p m f d
  let inv := Inventory.ofProgram pr l3 p
  unfold moduleStaged
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(scope, d, typeDeclState scope inv), ?_, ?_⟩))))
  · exact List.mem_map.mpr ⟨(scope, d), List.mem_map.mpr ⟨(f, d), hd, rfl⟩, rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

/-- The filter only drops a resolution candidate with a matching
CONST-1 payload. Keep the precise occurrence in that case. -/
theorem typed_mem {inv : Inventory} {typed : List Staged} {stage : Modules.Stage}
    {r : Modules.Rejection} (h : (stage, r) ∈ typed) :
    (stage, r) ∈ argumentReports sc inv typed ∨
    (stage = .resolution ∧ r.rule = "CONST-1" ∧ ∃ precise ∈ constResolution sc,
      precise.2.payload = r.payload ∧ precise ∈ argumentReports sc inv typed) := by
  by_cases replaced : (stage == .resolution && r.rule == "CONST-1" &&
      (constResolution sc).any fun (_, precise) => precise.payload == r.payload) = true
  · have stageEq : (stage == .resolution) = true ↔ stage = .resolution := by
      cases stage <;> decide
    simp only [Bool.and_eq_true, List.any_eq_true, stageEq, beq_iff_eq] at replaced
    obtain ⟨⟨s, rule⟩, precise, mem, payload⟩ := replaced
    exact .inr ⟨s, rule, precise, mem, payload, List.mem_append_right _ mem⟩
  · left
    unfold argumentReports
    refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, ?_⟩)
    · simp only [List.mem_append, h, true_or]
    · simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr replaced

theorem typed_semantic {r : Modules.Rejection}
    (h : (Modules.Stage.semantic, r) ∈
      (typeDecl sc (Inventory.ofProgram sc.pr sc.l3 sc.p)).1) :
    (Modules.Stage.semantic, r) ∈ argumentFaults sc := by
  exact (typed_mem (sc := sc) (inv := Inventory.ofProgram sc.pr sc.l3 sc.p) h).resolve_right
    (fun bad => by cases bad.1)

private theorem application_mem {r : Modules.Rejection}
    (h : (Modules.Stage.semantic, r) ∈ applicationFaults sc sc.d) :
    (Modules.Stage.semantic, r) ∈ argumentFaults sc := by
  unfold argumentFaults argumentReports
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, rfl⟩)
  simp only [List.mem_append, h, or_true, true_or]

theorem introduction_reports (sc : NameScope) : IntroductionReports sc := by
  intro root pt parent pre q k rest written role r d group items tail take missing
  let site := (sc.d.sitesAt root pre.length parent).argument
  let bad := (Modules.Stage.semantic, condRej "FN-3" 3 site
    [q.text, "the application names no introduction in scope"])
  have localFault : introductionFault sc site r q k rest = some bad := by
    simp only [introductionFault, take, Option.bind_some, missing] <;> rfl
  have skip : (root == 0 && pre.length == 0 && sc.d.bindsTo.isSome) = false := by
    rcases role with h | h | h <;> simp [h]
  have report : bad ∈ applicationFaults sc sc.d := by
    unfold applicationFaults
    refine List.mem_flatMap.mpr ⟨_, indexed_iff.mpr written,
      List.mem_filterMap.mpr ⟨pre.length, List.mem_range.mpr ?_, ?_⟩⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · simp only [List.drop_left, skip, Bool.false_eq_true, ite_false, group]
      exact localFault
  exact ⟨localFault, report, application_mem report⟩

private theorem binding_use_report {root j : Nat} {pt : Point} {w : TyW} {parent : Site} {q n r b}
    (written : sc.d.constRoots[root]? = some (pt, w, parent)) (pos : 0 < j)
    (hit : w[j]? = some (WTok.name q n))
    (group : groupTarget sc pt parent q = some (.binding r b)) (nonempty : n ≠ 0) :
    Cites (argumentFaults sc) (sc.d.sitesAt root j parent).argument "FN-3" 3 := by
  refine ⟨[q.text, "a binding name takes no arguments"], application_mem ?_⟩
  unfold applicationFaults
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
  refine List.mem_flatMap.mpr ⟨_, indexed_iff.mpr written,
    List.mem_filterMap.mpr ⟨j, List.mem_range.mpr lt, ?_⟩⟩
  rw [List.drop_eq_getElem_cons lt, eq]
  simp [Nat.ne_of_gt pos, group, nonempty]

theorem binding_uses (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m) :
    let scope := NameScope.of pr l3 p m f d
    BindingUses scope (argumentFaults scope) := by
  intro scope root j pt w parent q n r b written pos hit target
  have refused := binding_use_report (sc := scope) written pos hit target
  refine ⟨?_, refused⟩
  intro pass
  by_cases h : n = 0
  · exact h
  obtain ⟨payload, mem⟩ := refused h
  have clean : argumentFaults scope = [] := ((pass m hm).2.2 f d hd).2.2
  rw [clean] at mem
  contradiction

/-! ## Filtered resolution and semantic reports -/

private theorem miss_not_const {u : NameUse} {miss : Miss} {r : Modules.Rejection}
    (h : missRejection u miss = some r) (rule : u.rule ≠ "CONST-1") :
    r.rule ≠ "CONST-1" := by
  cases miss <;> cases tag : (u.rule == "TYPE-6") <;>
    simp only [missRejection, tag, Bool.false_eq_true, ↓reduceIte] at h <;>
    cases h <;> first | exact rule | exact (by decide : "TYPE-6" ≠ "CONST-1")

private theorem name_fault_rule {pt s q qs qualifier miss bad}
    (h : bad ∈ fnArgNameFaults sc q pt s qs qualifier miss) : bad.2.rule ≠ "CONST-1" := by
  have nameRule (site : Site) : (fnArgNameUse q pt site).rule ≠ "CONST-1" := by
    unfold fnArgNameUse
    split <;> exact (by decide : "FN-3" ≠ "CONST-1")
  unfold fnArgNameFaults at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | contradiction
    | (rw [List.mem_singleton.mp h]
       exact (by decide : "FN-3" ≠ "CONST-1"))
    | (rw [Option.mem_toList] at h
       obtain ⟨r, failed, rfl⟩ := Option.map_eq_some_iff.mp h
       exact miss_not_const failed (nameRule _))

private theorem additional_mem {bad : Staged}
    (h : bad ∈ sc.d.entries.flatMap (entryArgumentFaults sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) ∨
      bad ∈ bindingFaults sc sc.d ∨ bad ∈ entryFaults sc sc.d ∨
      bad ∈ rawArgsOf sc (Inventory.ofProgram sc.pr sc.l3 sc.p) sc.d ∨
      bad ∈ initializerArgumentFaults sc (Inventory.ofProgram sc.pr sc.l3 sc.p))
    (keep : bad.2.rule ≠ "CONST-1") : bad ∈ argumentFaults sc := by
  unfold argumentFaults argumentReports
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, ?_⟩)
  · rcases h with h | h | h | h | h <;> simp only [List.mem_append, h, or_true, true_or]
  · obtain ⟨stage, r⟩ := bad
    change r.rule ≠ "CONST-1" at keep
    have neq : (r.rule == "CONST-1") = false := by simp [keep]
    simp only [neq, Bool.and_false] <;> rfl

private theorem raw_mem {ordinal pt s q k a rest bad}
    (token : (rawTokens sc.d)[ordinal]? = some (pt, s, q, k, a, rest))
    (h : bad ∈ rawArgFaults sc (Inventory.ofProgram sc.pr sc.l3 sc.p) pt s q k a rest
      (sc.d.rawQualifierSites.lookup ordinal))
    (keep : bad.2.rule ≠ "CONST-1") : bad ∈ argumentFaults sc := by
  refine additional_mem (.inr (.inr (.inr (.inl ?_)))) keep
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨(ordinal, pt, s, q, k, a, rest), indexed_iff.mpr token, List.mem_append_left _ h⟩)

private theorem entry_mem {e bad} (he : e ∈ sc.d.entries)
    (h : bad ∈ entryArgumentFaults sc (Inventory.ofProgram sc.pr sc.l3 sc.p) e) (keep : bad.2.rule ≠ "CONST-1") :
    bad ∈ argumentFaults sc :=
  additional_mem (.inl (List.mem_flatMap.mpr ⟨e, he, h⟩)) keep

/-! ## Constructor applications in initializers -/

def CalleeReports (m : TM (Option CalleeIs)) : Prop :=
  ∀ bad ∈ (Id.run (m.run {})).2.staged,
    (Id.run (m.run {})).1 = none ∧ bad.2.rule ≠ "CONST-1"

private theorem noReport (v : Option CalleeIs) : CalleeReports (pure v) := by
  intro bad h
  exact False.elim (List.not_mem_nil h)

private theorem failedCallee (r : Modules.Rejection) (hr : r.rule ≠ "CONST-1") :
    CalleeReports (do emit .resolution r; pure none) := by
  intro bad h
  change bad ∈ [(Modules.Stage.resolution, r)] at h
  rw [List.mem_singleton.mp h]
  exact ⟨rfl, hr⟩

private theorem calleeReports (cx : TCtx) (pt : Point) (c : Modules.CallW) :
    CalleeReports (resolveCallee cx pt c) := by
  unfold resolveCallee
  repeat' first
    | exact noReport _
    | (apply failedCallee
       rename_i failed
       first
       | have hr := miss_not_const failed (by decide : "TYPE-6" ≠ "CONST-1")
         exact hr
       | have hr := miss_not_const failed (by decide : "OP-7" ≠ "CONST-1")
         exact hr)
    | dsimp only
    | split

/-- The same ordered comparison is used by expressions and cvalues.
An incorrect written list can also fail the earlier syntax check. -/
theorem construction_mismatch (encoding : ArgumentEncoding) {pt : Point}
    {c : Modules.CallW} {id : DeclId} {xs : List Argument} {ks : List Kind}
    (read : Expands sc pt c.site c.bare xs)
    (expected : nominalHeader sc id = some ks) (wrong : xs.map Argument.kind ≠ ks) :
    ∃ actual hdr payload, argumentKinds sc pt c.site c.bare = some actual ∧
      constructionHeader sc id = some hdr ∧
      constructionFault c id hdr actual = some (condRej "TYPE-5" 6 c.site payload) := by
  obtain ⟨_, law⟩ := encoding
  obtain ⟨args, actual, kinds⟩ := law.expandedKinds read
  unfold nominalHeader at expected
  obtain ⟨hdr, found, rfl⟩ := Option.map_eq_some_iff.mp expected
  have mismatch : (hdr.kinds == args.map XArg.kindOf) = false := by
    rw [kinds]
    exact Bool.eq_false_iff.mpr (fun eq => wrong (beq_iff_eq.mp eq).symm)
  refine ⟨args.map XArg.kindOf, hdr, ?_⟩
  unfold constructionFault
  rw [mismatch]
  split <;> exact ⟨_, Scope.argumentKinds_of (congrArg Prod.fst actual), found, rfl⟩

theorem initializer_refusal (sc : NameScope) (encoding : ArgumentEncoding) :
    InitializerRefusal sc (argumentFaults sc) := by
  intro c member
  constructor
  · intro bad reported
    obtain ⟨noneFound, rule⟩ := calleeReports (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p))
      none c bad reported
    refine additional_mem (.inr (.inr (.inr (.inr ?_)))) rule
    unfold initializerArgumentFaults
    refine List.mem_flatMap.mpr ⟨c, member, ?_⟩
    generalize Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p))
      none c).run {}) = pair at noneFound reported ⊢
    obtain ⟨found, st⟩ := pair
    change found = none at noneFound
    subst found
    exact reported
  · rintro id xs ks ⟨⟨v, resolved⟩, read⟩ expected wrong
    obtain ⟨_, hdr, payload, actual, found, fault⟩ :=
      construction_mismatch encoding read expected wrong
    refine ⟨payload, additional_mem (.inr (.inr (.inr (.inr ?_))))
      (by decide : "TYPE-5" ≠ "CONST-1")⟩
    unfold initializerArgumentFaults
    refine List.mem_flatMap.mpr ⟨c, member, ?_⟩
    generalize Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p))
      none c).run {}) = pair at resolved ⊢
    obtain ⟨callee, st⟩ := pair
    change callee = some (.construct id v) at resolved
    subst callee
    simp only [actual, found, fault]
    exact List.mem_append_left _ (List.mem_cons_self ..)

/-- A constructor in an initializer whose written variant no source enum
declares has a report. -/
theorem initializer_variant {c : Modules.CallW} {id : DeclId} {v : Option String} {r : Modules.Rejection}
    (member : c ∈ sc.d.initializerCalls)
    (resolved : (Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) none c).run {})).1 =
      some (.construct id v))
    (fault : variantFault (Inventory.ofProgram sc.pr sc.l3 sc.p) c id = some r) (keep : r.rule ≠ "CONST-1") :
    (Modules.Stage.semantic, r) ∈ argumentFaults sc := by
  refine additional_mem (.inr (.inr (.inr (.inr ?_)))) keep
  unfold initializerArgumentFaults
  refine List.mem_flatMap.mpr ⟨c, member, ?_⟩
  generalize Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p))
    none c).run {}) = pair at resolved ⊢
  obtain ⟨callee, st⟩ := pair
  change callee = some (.construct id v) at resolved
  subst callee
  refine List.mem_append_right _ ?_
  rw [fault]
  exact List.mem_cons_self ..

/-! ## Ordinary function arguments and binding entries -/

-- A direct exchange or window operation obtains its parameters from its
-- operands. As a function argument, a prelude function receives the
-- written parameters of its PRE-1 signature, as a source function does.
def callableParams (sc : NameScope) (q : Modules.Path) (pt : Point) (s : Site) :
    FnArgTarget → List XParam
  | .prelude _ | .source .. => functionParams sc (fnArgUse q pt s)
  | _ => []

def CallableHeaders (sc : NameScope) : Prop :=
  ∀ q ∈ sc.d.paths, ∀ pt s qualifier target r ks,
    fnArgTarget sc q pt s qualifier = .ok target → target.ordinaryRef = some r →
    functionHeader sc r = some ks → (callableParams sc q pt s target).map kindOf = ks

theorem mismatch {pt s items xs ks ps} (encoding : ArgumentEncoding)
    (read : Expands sc pt s items xs) (expected : List.map kindOf ps = ks)
    (wrong : xs.map Argument.kind ≠ ks) :
    ∃ actual, argumentKinds sc pt s items = some actual ∧ (ps.map kindOf == actual) = false := by
  obtain ⟨_, law⟩ := encoding
  obtain ⟨args, actual, kinds⟩ := law.expandedKinds read
  refine ⟨args.map XArg.kindOf, Scope.argumentKinds_of (congrArg Prod.fst actual), ?_⟩
  rw [kinds, expected]
  exact Bool.eq_false_iff.mpr fun eq => wrong (beq_iff_eq.mp eq).symm

theorem binding_refusal (encoding : ArgumentEncoding) (locals : sc.locals = localsOf sc.d) :
    BindingRefusal sc (argumentFaults sc) := by
  rintro q items written dst xs ⟨⟨r, i, group, scope⟩, read⟩ wrong
  have found := Resolution.binding_interface locals group
  have decl : dst.d = i := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
    rfl
  let ps := expandParams dst i.header.generics
  have expected : ps.map kindOf = header dst := by rw [header_eq, decl]
  obtain ⟨as, actual, different⟩ := mismatch encoding read expected wrong
  refine ⟨[q.text, s!"{ps.map XParam.kind}", s!"{as.map Kind.text}"],
    additional_mem (.inr (.inl ?_)) (by decide : "FN-3" ≠ "CONST-1")⟩
  simp only [bindingFaults, written, found, scope, Option.map_some, Option.getD_some, actual,
    ps, different, Bool.not_false, ↓reduceIte]
  <;> exact List.mem_cons_self ..

theorem binding_entries_of (encoding : ArgumentEncoding) (headers : CallableHeaders sc) :
    BindingEntries sc (argumentFaults sc) := by
  constructor
  · intro e he
    cases selected : fnArgTarget sc e.fn none e.site e.qualifier with
    | error miss =>
      intro bad h
      refine entry_mem he ?_ (name_fault_rule h)
      simpa only [entryArgumentFaults, selected] using h
    | ok target =>
      constructor
      · intro closed written
        have args := Bool.eq_false_iff.mpr (fun h => written (List.isEmpty_iff.mp h))
        refine entry_mem he ?_ (by decide : "FN-3" ≠ "CONST-1")
        simp only [entryArgumentFaults, selected, extraFnArgs, closed, args]
        exact List.mem_cons_self ..
      · intro takes r xs ks ref read expected wrong
        have path : e.fn ∈ sc.d.paths :=
          Selection.written_stream he _ List.mem_cons_self _ List.mem_cons_self
        obtain ⟨as, actual, different⟩ :=
          mismatch encoding read (headers _ path _ _ _ _ _ _ selected ref expected) wrong
        let ps := callableParams sc e.fn none e.site target
        refine ⟨[e.fn.text, s!"{ps.map XParam.kind}", s!"{as.map Kind.text}"],
          entry_mem he ?_ (by decide : "FN-2" ≠ "CONST-1")⟩
        simp only [entryArgumentFaults, selected, extraFnArgs, takes, Bool.not_true,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, actual]
        cases target <;> simp only [ps, callableParams] at different ⊢ <;>
          rw [different] <;> exact List.mem_cons_self ..
  · intro bad h
    obtain ⟨rule, origin⟩ := entryFaults_origin h
    exact ⟨additional_mem (.inr (.inr (.inl h))) (by rw [rule]; decide), origin⟩

theorem raw_checks_of (encoding : ArgumentEncoding) (headers : CallableHeaders sc) :
    RawChecks sc (argumentFaults sc) := by
  dsimp only [RawChecks]
  rintro pt s qs q qualifier items ⟨ordinal, k, a, rest, tail, token, rfl, parsed⟩
  have lift : (∃ payload, (Modules.Stage.semantic, condRej "FN-3" 6 s (q.text :: payload)) ∈
      rawArgFaults sc (Inventory.ofProgram sc.pr sc.l3 sc.p) pt s q k a rest
        (sc.d.rawQualifierSites.lookup ordinal)) →
      ∃ payload, (Modules.Stage.semantic, condRej "FN-3" 6 s (q.text :: payload)) ∈
        argumentFaults sc := by
    rintro ⟨payload, h⟩
    exact ⟨payload, raw_mem token h (by decide : "FN-3" ≠ "CONST-1")⟩
  cases selected : fnArgTarget sc q pt s qualifier with
  | error miss =>
    dsimp only
    split
    next op =>
      apply lift
      refine ⟨["an operation"], ?_⟩
      simp only [rawArgFaults, parsed, Option.getD_some, selected, op, ↓reduceIte]
      exact List.mem_cons_self ..
    next ordinary =>
      intro bad h
      refine raw_mem token ?_ (name_fault_rule h)
      simpa only [rawArgFaults, parsed, Option.getD_some, selected, ordinary,
        Bool.false_eq_true, ↓reduceIte] using h
  | ok target =>
    constructor
    · intro closed written
      have args := Bool.eq_false_iff.mpr (fun h => written (List.isEmpty_iff.mp h))
      refine raw_mem token ?_ (by decide : "FN-3" ≠ "CONST-1")
      simp only [rawArgFaults, parsed, Option.getD_some, selected, extraFnArgs, closed, args]
      exact List.mem_cons_self ..
    · rintro takes ⟨r, xs, ks, ref, read, expected, wrong⟩
      obtain ⟨_, _, _, hw, hit⟩ := Resolution.raw_origin (List.mem_of_getElem? token)
      have path : q ∈ sc.d.paths := Selection.written_raw hw _ hit _ List.mem_cons_self
      obtain ⟨as, actual, different⟩ :=
        mismatch encoding read (headers _ path _ _ _ _ _ _ selected ref expected) wrong
      apply lift
      simp only [rawArgFaults, parsed, Option.getD_some, selected, extraFnArgs, takes,
        Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, actual]
      cases target with
      | formal | member => cases ref
      | source =>
        unfold callableParams at different
        simp only [different, Bool.not_false, ↓reduceIte]
        split <;> exact ⟨_, List.mem_cons_self ..⟩
      | prelude =>
        simp only [callableParams] at different
        simp only [different, Bool.not_false, ↓reduceIte]
        split <;> exact ⟨_, List.mem_cons_self ..⟩

end Kernel.L3.ApplicationReports
