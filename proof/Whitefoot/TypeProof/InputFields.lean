module

public import Whitefoot.TypeProof.InputScopes

/-! # Fields of the restricted walk's reads at a retained declaration (#1560)

The written types, headers, function-kind formals and destructuring
lookups of a retained declaration, read in its restricted and original
scopes. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef TyW WTok Site Param)
open ModuleTables (Known)
open InputInventory (known_unit)
open InputTyping (KnownMT DestrReads destrUse paramKnown paramMem formalMem memberMem)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-- `elabTy!` gives what some site's elaboration gives, or the unit type. -/
theorem bang_known {key : DeclId → Prop} {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
    (h : ∀ t, elabTy sc pt s w = .ok t → Known key t) : Known key (elabTy! sc pt w) := by
  have e := PartTypes.type_site sc pt s default w
  unfold elabTy!
  cases hd : elabTy sc pt default w with
  | error => exact known_unit
  | ok t =>
    apply h
    cases hs : elabTy sc pt s w with
    | error => rw [hs, hd] at e; cases e
    | ok t' =>
      rw [hs, hd] at e
      cases e
      rfl

variable {u0 : Modules.BoundUnit}

theorem bang_written (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {pt : Point} {w : TyW} {s : Site}
    (hw : (pt, w, s) ∈ rawItems d) : Known (key p m) (elabTy! (NameScope.of pr l3 p n f d) pt w) :=
  bang_known fun _ ht => written_known C L h hw ht

theorem header_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {x : Param} (hx : x ∈ d.header.params ++ d.header.results) :
    KnownMT (key p m) (paramMT (NameScope.of pr l3 p n f d) x) :=
  paramKnown (bang_written C L h (paramMem hx))

theorem formal_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {g : Modules.Generic} {s : Modules.FnSigW} {x : Param}
    (hg : g ∈ d.header.generics) (hs : g.fnSig = some s) (hx : x ∈ s.params ++ s.results) :
    KnownMT (key p m) (paramMT (NameScope.of pr l3 p n f d) x) :=
  paramKnown (bang_written C L h (formalMem hg hs hx))

theorem member_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {mem : Modules.MemberView} {x : Param}
    (hm : mem ∈ d.members) (hx : x ∈ mem.sig.params ++ mem.sig.results) :
    KnownMT (key p m) (paramMT (NameScope.of pr l3 p n f d) x) :=
  paramKnown (bang_written C L h (memberMem hm hx))

/-- A destructuring's type-name lookup is covered: it agrees between the
two scopes and finds an identity in `key`. -/
theorem destr_reads (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {i : Nat} {st : Modules.StmtW}
    (hs : (i, st) ∈ Modules.indexed d.stmts) {q : Modules.Path} {bare bs rest src moved}
    (hk : st.kind = .letDestr q bare bs rest src moved) :
    DestrReads (key p m) (NameScope.of pr l3 (read p m).program n f d) (NameScope.of pr l3 p n f d)
      (some i) q st.site := by
  have hd := (decls_file (retained_decls h)).2
  have all := C.source.paths f d hd
  simp only [SourceRecord.paths, Bool.and_eq_true, and_assoc] at all
  have stmt := List.all_eq_true.mp all.2.2.2.2.2.2.2.2 st (List.of_mem_zip hs).2
  rw [hk] at stmt
  have cov : SourceRecord.roleCovered f (p.view f) (destrUse q (some i) st.site) = true := stmt
  refine ⟨(L.names n f d h).2.2.2.2 _ cov, fun r dv cls hl => ?_⟩
  exact found_key C L h cov rfl hl rfl

end Kernel.L3.ModuleInput
