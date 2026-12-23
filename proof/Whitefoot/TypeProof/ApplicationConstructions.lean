import Whitefoot.TypeProof.ApplicationDirect
import Whitefoot.TypeProof.ModuleFields

/-! # Outer construction reports

The body walk consults the inventory before comparing the written kinds.
The selected callee gives the module, and the header supplies a row there.
Only existence is needed, even when two rows have the same identity. -/

namespace Kernel.L3.ApplicationReports

open Modules (BoundUnit CallW DeclRef Site)
open TypingState (Reports)

variable {sc : NameScope} {u : BoundUnit} {id : DeclId} {c : CallW}

/-- A construction or type name selects a program nominal of a unit module under its own identity. -/
def SelectedId (sc : NameScope) : DeclId → Prop
  | .program m n =>
    m ∈ sc.p.unitModules ∧ DeclId.ofRef sc.p.stdRoot (.decl m n) = .program m n
  | _ => True

theorem selectedId_ref (unit : Selection.InUnit u sc) {r : DeclRef}
    (home : Selection.Home u r) : SelectedId sc (DeclId.ofRef sc.p.stdRoot r) := by
  cases eq : DeclId.ofRef sc.p.stdRoot r with
  | host | prelude => trivial
  | program m n =>
    have ref := DeclId.toRef_ofRef sc.p.stdRoot r
    rw [eq] at ref
    change DeclRef.decl m n = r at ref
    subst r
    exact ⟨by rw [Modules.Program.unitModules, unit.formed]; exact home, eq⟩

private theorem selectedOwner {n d} (h : Prelude.variantOwner n = some (id, d)) :
    SelectedId sc id := by
  have mem : (id, d) ∈ Prelude.decls := List.mem_of_find?_eq_some h
  cases id with
  | host | prelude => trivial
  | program m name =>
    have fixed : Prelude.decls.all
        (fun x => match x.1 with | .program .. => false | _ => true) = true := by rfl
    have bad : false = true := List.all_eq_true.mp fixed _ mem
    contradiction

private theorem pureResult (x : Option CalleeIs) :
    (Id.run ((pure x : TM (Option CalleeIs)).run {})).1 = x := rfl

private theorem declHome {r : DeclRef} {d : Modules.DeclView}
    (h : (Modules.Target.decl r d).inUnit u.modules) : Selection.Home u r := by
  cases r <;> exact h

private theorem variantHome {r : DeclRef} {d : Modules.DeclView} {n : String}
    (h : (Modules.Target.variant r d n).inUnit u.modules) : Selection.Home u r := by
  cases r <;> exact h

-- Every discriminant of typeCallee's match is made a constructor, so each
-- arm reduces and leaves the identity it builds.
theorem selectedId_construct {cx : TCtx} {pt : Point} {v : Option String}
    (unit : Selection.InUnit u cx.sc) (path : c.callee ∈ cx.sc.d.paths)
    (h : (Id.run ((resolveCallee cx pt c).run {})).1 = some (.construct id v)) :
    SelectedId cx.sc id := by
  simp only [resolveCallee] at h
  split at h
  · cases get : lookup cx.sc (typeCalleeUse c.callee pt c.member c.site) with
    | error miss =>
      simp only [typeCallee, get] at h
      split at h <;> change none = some (CalleeIs.construct id v) at h <;> cases h
    | ok x =>
      simp only [typeCallee, get, pureResult] at h
      cases hm : c.member <;> rcases x with l | ⟨t, cls⟩ <;> (try cases t) <;> (try cases cls) <;>
        (try simp only [hm] at h)
      all_goals (repeat' split at h)
      all_goals (try cases h)
      all_goals (try subst_vars)
      all_goals first
        | exact True.intro
        | exact selectedId_ref unit
            (declHome (unit.look (use := typeCalleeUse c.callee pt c.member c.site) (Or.inr path) get))
        | exact selectedId_ref unit
            (variantHome (unit.look (use := typeCalleeUse c.callee pt c.member c.site) (Or.inr path) get))
        | (apply selectedOwner; assumption)
  · split at h
    · split at h <;> simp only [pureResult] at h <;> cases h
    · split at h <;> simp only [pureResult] at h <;> cases h
    · simp only [pureResult] at h; cases h
    · simp only [pureResult] at h; cases h
    · split at h
      · simp only [pureResult] at h; cases h
      · split at h <;> change none = some (CalleeIs.construct id v) at h <;> cases h

private theorem rowExists {inv : Inventory} {d : Decl} (mem : (id, d) ∈ inv.decls) :
    ∃ a, inv.find? id = some a := by
  cases get : inv.find? id with
  | some a => exact ⟨a, rfl⟩
  | none =>
    unfold Inventory.find? at get
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp get) (id, d) mem
    simp at no

private theorem constructorRow {hdr : ConstructionHeader} (sel : SelectedId sc id)
    (header : constructionHeader sc id = some hdr) :
    ∃ d, (Inventory.ofProgram sc.pr sc.l3 sc.p).find? id = some d := by
  cases id with
  | prelude | host =>
    simp only [constructionHeader] at header
    obtain ⟨d, get, _⟩ := Option.map_eq_some_iff.mp header
    exact ⟨d, ModuleFields.fixed_find get⟩
  | program m name =>
    obtain ⟨home, ref⟩ := sel
    simp only [constructionHeader, inventoryScope] at header
    cases get : (Modules.inventory sc.p m).find? (fun x =>
        x.2.name == name && (x.2.kind == .struct || x.2.kind == .enum)) with
    | none => simp [get] at header
    | some entry =>
      obtain ⟨file, decl⟩ := entry
      have src : (file, decl) ∈ moduleDecls sc.p m :=
        (List.mem_filter.mp (List.mem_of_find?_eq_some get)).1
      have matched := List.find?_some get
      simp only [Bool.and_eq_true, beq_iff_eq] at matched
      obtain ⟨rfl, kind⟩ := matched
      have nominal : (m, file, decl) ∈ sc.p.nominals :=
        List.mem_flatMap.mpr ⟨m, List.mem_eraseDups.mpr home,
          List.mem_map.mpr ⟨(file, decl), List.mem_filter.mpr ⟨src, kind⟩, rfl⟩⟩
      apply rowExists (d := elaborate (NameScope.of sc.pr sc.l3 sc.p m file decl) decl)
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨(m, file, decl), nominal,
        by simp only [ref, NameScope.of]⟩)

private theorem afterStep {α β : Type} {m : TM α} {k : α → TM β} {bad : Staged}
    (h : ∀ a, Reports (k a) bad) : Reports (m >>= k) bad :=
  ⟨fun s => (h (m.run s).1).run (m.run s).2⟩

private theorem mapResult {α β : Type} {m : TM α} {f : α → β} {bad : Staged}
    (h : Reports m bad) : Reports (m >>= fun a => pure (f a)) bad :=
  ⟨fun s => h.run s⟩

theorem outer (encoding : ArgumentEncoding) (unit : Selection.InUnit u sc) :
    ∀ s id xs ks, Construction sc s id xs → nominalHeader sc id = some ks →
      xs.map Argument.kind ≠ ks → Cites (argumentFaults sc) s "TYPE-5" 6 := by
  rintro s id xs ks ⟨pt, c, calls, rfl, ⟨v, found⟩, read⟩ expected wrong
  rcases calls with ⟨i, rfl, written⟩ | ⟨rfl, init⟩
  · let inv := Inventory.ofProgram sc.pr sc.l3 sc.p
    have selected := selectedId_construct (cx := TCtx.of sc inv) unit
      (Selection.written_callee written) found
    obtain ⟨_, hdr, payload, actual, header, bad⟩ := construction_mismatch encoding read expected wrong
    obtain ⟨decl, row⟩ := constructorRow (sc := sc) selected header
    refine ⟨payload, fromCall written ?_⟩
    intro b ls
    let cx := TCtx.mk sc inv b ls
    unfold callTy
    refine reportsResolved (cx := cx) found ?_
    refine mapResult (m := constructionTy cx (some i) c id v)
      (f := fun r => (r.map ([·]), true)) ?_
    simp only [constructionTy, cx, inv, row]
    split
    · simp only [actual, header, Option.bind_eq_bind, Option.bind_some, bad]
      exact afterStep fun _ => reportOnly
    · simp only [actual, header, Option.bind_some, bad]
      exact afterStep fun _ => reportChecked
  · exact (initializer_refusal sc encoding c init).2 id xs ks ⟨⟨v, found⟩, read⟩ expected wrong

end Kernel.L3.ApplicationReports
