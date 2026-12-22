import Whitefoot.TypeProof.InputDecl
import Whitefoot.TypeProof.InputExpand

/-! # What a retained declaration's calls read (#1560)

`InputTyping.CallReads` for each call a retained declaration writes. A
callee's path is covered (`SourceRecord.paths`), so its lookup agrees
between the two scopes and finds the target module's declaration or a
request's interface declaration, whose signature reads the same in both
programs. A constructed identity is in `key`, and its header agrees. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site Param CallW)
open ModuleTables (Known)
open InputTyping (KnownMT Reads CallReads CalleeOK SigReads MemberReads calleeUse typeNamed
  paramMem memberMem writtenMem)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## Coverage of a written call -/

theorem type_cov {f : FileId} {r : Modules.RecordView} {q : Modules.Path} {pt : Point}
    {member : Option String} {s : Site}
    (h : SourceRecord.roleCovered f r (groupUse q none default) = true) :
    SourceRecord.roleCovered f r (typeCalleeUse q pt member s) = true := by
  cases member <;> exact h

theorem type_domains {q : Modules.Path} {pt : Point} {member : Option String} {s : Site} :
    (typeCalleeUse q pt member s).domain.moduleDomains = [.typeName] := by
  cases member <;> rfl

/-- A written call's callee path is covered in its role. -/
theorem call_cov (S : SourceFormat p) {f : FileId} {d : DeclView} (hd : d ∈ (p.view f).decls)
    {j : Nat} {c : CallW} (hc : (j, c) ∈ d.writtenCalls) :
    (typeNamed c = true →
      SourceRecord.roleCovered f (p.view f) (groupUse c.callee none default) = true) ∧
    (typeNamed c = false →
      SourceRecord.roleCovered f (p.view f) (fnArgUse c.callee none default) = true) := by
  have all := S.paths f d hd
  simp only [SourceRecord.paths, Bool.and_eq_true, and_assoc] at all
  have call := List.all_eq_true.mp all.2.2.2.2.2.2.2.1 (j, c) hc
  dsimp only at call
  constructor
  · intro ht
    split at call
    · exact call
    · rename_i hn
      exact absurd ht hn
  · intro hf
    split at call
    · rename_i hy
      exact absurd (hy.symm.trans hf) (by decide)
    · exact call

/-- A written call's items are raw items at its statement. -/
theorem call_mem {d : DeclView} {j : Nat} {c : CallW} (hc : (j, c) ∈ d.writtenCalls)
    {w : Modules.TyW} (hw : w ∈ c.bare ++ c.targs) : (some j, w, c.site) ∈ rawItems d := by
  apply writtenMem
  unfold Modules.DeclView.writtenTypes
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(j, c), hc, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)

/-! ## Constructed identities -/

/-- A prelude variant's enum is no program declaration. -/
theorem owner_not_program {nm : String} {e : DeclId} {dd : Decl}
    (h : Prelude.variantOwner nm = some (e, dd)) (k : ModId) (name : String) :
    e ≠ .program k name := by
  intro he
  subst he
  have mem : (DeclId.program k name, dd) ∈ Prelude.decls := List.mem_of_find?_eq_some h
  have fixed : Prelude.decls.all
      (fun x => match x.1 with | .program .. => false | _ => true) = true := by rfl
  have bad : false = true := List.all_eq_true.mp fixed _ mem
  contradiction

variable {u0 : Modules.BoundUnit}

/-- An identity in `key` has one construction header in the two scopes. -/
theorem header_any (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {id : DeclId} (hk : key p m id) (n : ModId) (f : FileId) (d : DeclView) :
    L3.constructionHeader (NameScope.of pr l3 (read p m).program n f d) id =
      L3.constructionHeader (NameScope.of pr l3 p n f d) id := by
  cases id with
  | program k nm => exact header_agree C L E hm hk n f d
  | _ => rfl

theorem construct_ok (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {n : ModId} {f : FileId} {d : DeclView} {id : DeclId}
    (hk : key p m id) (v : Option String) :
    CalleeOK (key p m) (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 p n f d)
      (some (.construct id v)) :=
  ⟨hk, header_any C L E hm hk n f d⟩

theorem owner_ok (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {n : ModId} {f : FileId} {d : DeclView} {nm : String} {e : DeclId}
    {dd : Decl} (h : Prelude.variantOwner nm = some (e, dd)) (v : Option String) :
    CalleeOK (key p m) (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 p n f d)
      (some (.construct e v)) := by
  refine construct_ok C L E hm ?_ v
  cases e with
  | program k name => exact absurd rfl (owner_not_program h k name)
  | _ => trivial

/-- An interface found by a covered lookup has its members' signatures
read the same in the two scopes. -/
theorem member_reads (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {u : NameUse}
    (cov : SourceRecord.roleCovered f (p.view f) u = true) {r : DeclRef} {d' : DeclView}
    {cls : DeclClass} (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl r d') cls)) :
    MemberReads (key p m) (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 p n f d)
      r d' := by
  cases r with
  | prel name =>
    exact ⟨fun _ => rfl, fun _ hb => (by simp [scopeOf, declSource] at hb),
      fun _ hb => (by simp [scopeOf, declSource] at hb)⟩
  | decl k name =>
    obtain ⟨named, _, place⟩ := found_retained C L h cov hl rfl
    obtain ⟨g, src, hret⟩ := source_retained named place
    have src' : declSource (read p m).program (.decl k name) d' = some (k, g) := by
      have e := (L.names k g d' hret).2.2.1
      rw [named] at e
      rw [e, src]
    have sa : scopeOf (NameScope.of pr l3 (read p m).program n f d) (.decl k name) d' =
        some (NameScope.of pr l3 (read p m).program k g d') := by
      simp only [scopeOf, NameScope.of, src'] <;> rfl
    have sb : scopeOf (NameScope.of pr l3 p n f d) (.decl k name) d' =
        some (NameScope.of pr l3 p k g d') := by
      simp only [scopeOf, NameScope.of, src] <;> rfl
    refine ⟨fun hn => (by rw [sb] at hn; cases hn), fun isb hb => ?_, fun isb hb => ?_⟩
    · rw [sb] at hb
      cases hb
      exact ⟨_, sa, fun _ hm' _ hx => paramAt E hret (memberMem hm' hx)⟩
    · rw [sb] at hb
      cases hb
      exact fun _ hm' _ hx => member_known C L hret hm' (List.mem_append_right _ hx)

/-- What a type-named callee resolves to reads the same in the two scopes. -/
theorem typed_reads (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d)
    {pt : Point} {q : Modules.Path} {member : Option String} {s : Site}
    (cov : SourceRecord.roleCovered f (p.view f) (typeCalleeUse q pt member s) = true)
    {x : Option CalleeIs} (hx : typeCallee (NameScope.of pr l3 p n f d) pt q member s = .ok x) :
    CalleeOK (key p m) (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 p n f d) x := by
  unfold typeCallee at hx
  split at hx
  · cases hx
  · rename_i found hl
    cases hx
    cases found with
    | «local» l => cases member <;> trivial
    | target t cls =>
      cases t with
      | module k => cases member <;> trivial
      | decl r d' =>
        cases member with
        | some v =>
          dsimp only
          split
          · exact member_reads C L E h cov hl
          · exact construct_ok C L E hm (found_key C L h cov type_domains hl rfl) _
        | none => exact construct_ok C L E hm (found_key C L h cov type_domains hl rfl) _
      | variant r d' v' =>
        cases member with
        | some v => trivial
        | none =>
          cases cls
          all_goals first
            | trivial
            | (refine construct_ok C L E hm ?_ _
               cases r with
               | prel => trivial
               | decl k name => exact placed_key C L type_domains (variant_retained C hm h cov hl rfl))
      | prelude nm dm =>
        cases member with
        | some v => exact construct_ok (id := .prelude nm) C L E hm trivial _
        | none =>
          cases cls
          all_goals first
            | exact construct_ok (id := .prelude nm) C L E hm trivial _
            | (dsimp only
               split
               · rename_i e dd ho
                 exact owner_ok C L E hm ho _
               · trivial)

/-! ## The reads of a written call -/

/-- Every field of `CallReads` for a call a retained declaration writes. -/
theorem call_reads (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d)
    {j : Nat} {c : CallW} (hc : (j, c) ∈ d.writtenCalls) :
    CallReads (key p m) (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 p n f d)
      (some j) c where
  typeUse ht := (L.names n f d h).2.2.2.2 (typeCalleeUse c.callee (some j) c.member c.site)
    (type_cov ((call_cov C.source (decls_file (retained_decls h)).2 hc).1 ht))
  fnUse hf := (L.names n f d h).2.2.2.2 (calleeUse c (some j))
    ((call_cov C.source (decls_file (retained_decls h)).2 hc).2 hf)
  source := by
    intro hf r dv cls hl
    cases r with
    | prel => rfl
    | decl k name =>
      have cov : SourceRecord.roleCovered f (p.view f) (calleeUse c (some j)) = true :=
        (call_cov C.source (decls_file (retained_decls h)).2 hc).2 hf
      obtain ⟨named, _, place⟩ := found_retained C L h cov hl rfl
      obtain ⟨g, _, hret⟩ := source_retained named place
      have e := (L.names k g dv hret).2.2.1
      rw [named] at e
      exact e
  typed := by
    intro ht x hx
    exact typed_reads C L E hm h
      (type_cov ((call_cov C.source (decls_file (retained_decls h)).2 hc).1 ht)) hx
  callee := by
    intro hf r dv cls m' f' hl hs
    cases r with
    | prel => simp [declSource] at hs
    | decl k name =>
      have cov : SourceRecord.roleCovered f (p.view f) (calleeUse c (some j)) = true :=
        (call_cov C.source (decls_file (retained_decls h)).2 hc).2 hf
      obtain ⟨named, _, place⟩ := found_retained C L h cov hl rfl
      obtain ⟨g, src, hret⟩ := source_retained named place
      have hs' : declSource p (.decl k name) dv = some (m', f') := hs
      rw [src] at hs'
      cases hs'
      exact (⟨params_eq C L E hret, fun _ hx => paramAt E hret (paramMem hx),
        fun _ hx => header_known C L hret (List.mem_append_right _ hx)⟩ :
        SigReads (key p m) _ _ dv)
  targs := ((E.scopes n f d h).2.2.2.2.1 j c hc).1.1
  targsRead := ((E.scopes n f d h).2.2.2.2.1 j c hc).1.2.2.1
  targsKinds := ((E.scopes n f d h).2.2.2.2.1 j c hc).1.2.2.2.1
  targsJudged := ((E.scopes n f d h).2.2.2.2.1 j c hc).1.2.2.2.2
  targsJudgedKnown xs hx :=
    judged_known C L h (fun _ hw => raw_covered C.source (decls_file (retained_decls h)).2
      (call_mem hc (List.mem_append_right _ hw))) xs hx
  bareKinds := ((E.scopes n f d h).2.2.2.2.1 j c hc).2.2.2.2.1
  bareRead := ((E.scopes n f d h).2.2.2.2.1 j c hc).2.2.2.1
  bare := ((E.scopes n f d h).2.2.2.2.1 j c hc).2.1
  targsKnown xs hx :=
    expanded_known C L h (fun _ hw => call_mem hc (List.mem_append_right _ hw)) xs hx
  bareKnown xs hx :=
    expanded_known C L h (fun _ hw => call_mem hc (List.mem_append_left _ hw)) xs hx

/-- `InputTyping.Reads` for a retained declaration. -/
theorem retained_reads (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (T : Tables pr l3 p m) (O : Operations l3) (hm : m ∈ p.unitModules)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) :
    Reads (key p m) (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 p n f d)
      ((read p m).inventory pr l3) (Inventory.ofProgram pr l3 p) :=
  reads C L E T O hm h fun _ _ hc => call_reads C L E hm h hc

end Kernel.L3.ModuleInput
