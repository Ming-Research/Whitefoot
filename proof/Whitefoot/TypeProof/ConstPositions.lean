module

public import Whitefoot.TypeProof.ConstApplications
public import Whitefoot.TypeProof.ConstPaths
public import Whitefoot.TypeProof.ForwardedTokens
public import Whitefoot.TypeProof.ModuleInputCompose

/-! # Sources and positions of constant arguments in accepted modules

The name of a forwarded constant is visible throughout the declaration.
A competing candidate would have produced a resolution report on that
very token. Neither the receiving parameter nor evaluation of the slot
is needed to determine its position. -/

@[expose] public section


namespace Kernel
namespace L3

open Modules (DeclView TyW WTok Site)

variable {sc : NameScope} {pt : Point} {s : Site} {root head : Nat}
  {dom : Modules.Domain} {q : Modules.Path} {items : List TyW}

private theorem binder_candidate {g : Modules.Generic} {n : String}
    (locals : sc.locals = localsOf sc.d)
    (introMem : g ∈ sc.d.header.generics) (kind : g.kind = "interface")
    (mem : n ∈ g.binders) (lower : Modules.isTypeId n = false) (pt : Point) :
    ∃ l, Found.local l ∈ sc.candidates (constNameUse n pt default) := by
  let b : Modules.LocalName :=
    { name := n, domain := some .value, sort := .constParam, pos := .header, site := sc.d.site }
  have here : b ∈ sc.d.localDecls := by
    unfold DeclView.localDecls
    iterate 5 apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨g, introMem, ?_⟩
    simp only [kind, beq_self_eq_true, ↓reduceIte]
    exact List.mem_map.mpr ⟨n, mem, by simp [Modules.groupBinder, lower, b]⟩
  have visible : b.decl ∈ sc.locals := by
    rw [locals]
    exact List.mem_map_of_mem here
  refine ⟨b.decl, ?_⟩
  have single : (constNameUse n pt default).path.single? = some n := rfl
  simp only [NameScope.candidates, single]
  refine List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨visible, ?_⟩)), rfl⟩
  change (n == n && true && Region.generic.covers sc.d.stmts pt) = true
  cases pt <;> simp [Region.covers, Region.coversHeader, Region.coversStmt]

private theorem binder_lookup {w : TyW} {n : String}
    (lookups : ConstLookups sc []) (hw : sc.d.constRoots[root]? = some (pt, w, s))
    (token : WTok.const {left := .name n} ∈ w)
    (candidate : ∃ l, Found.local l ∈ sc.candidates (constNameUse n pt default)) :
    ∃ l, lookup sc (constNameUse n pt default) = .ok (.local l) := by
  cases found : lookup sc (constNameUse n pt default) with
  | error miss =>
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp token
    let sites := sc.d.sitesAt root j s
    obtain ⟨_, _, bad⟩ := lookups root j pt w s _ hw hj n (sites.left.getD sites.argument)
      (.inl ⟨rfl, rfl⟩) miss found
    contradiction
  | ok x =>
    obtain ⟨l, hl⟩ := candidate
    have single : (constNameUse n pt default).path.single? = some n := rfl
    have lexical : ((constNameUse n pt default).domain == .label) = false := rfl
    have unique : sc.candidates (constNameUse n pt default) = [x] := by
      simp only [lookup, single, lexical, Bool.false_eq_true, ↓reduceIte] at found
      split at found
      · cases found
        assumption
      · split at found <;> cases found
    rw [unique] at hl
    exact ⟨l, congrArg Except.ok (List.mem_singleton.mp hl).symm⟩

private theorem forwarding (locals : sc.locals = localsOf sc.d)
    (shape : SourceRecord.shape sc.d = true) (lookups : ConstLookups sc [])
    (app : ConstApplication sc root head pt s dom q items) :
    ConstPaths.Forwarding sc pt items := by
  obtain ⟨w, pre, rest, tail, hw, _, take, syntaxHead⟩ := app
  have within : items.flatten ⊆ w.tail := by
    intro t ht
    have h : t ∈ rest := by
      rw [← Selection.partition_items take]
      exact List.mem_append_left _ ht
    rcases syntaxHead with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> cases pre <;> simp [h]
  intro path args r i g mem found
  have sub : args.flatten ⊆ w.tail := by
    intro t ht
    exact within (List.mem_flatten.mpr ⟨_, mem, List.mem_cons_of_mem _ ht⟩)
  have spellings : g.binders.map some = args.map itemName := by
    unfold introductionOf at found
    simpa using List.find?_some found
  have written := ForwardedTokens.ordered shape (List.mem_of_getElem? hw) sub spellings
  refine ⟨written, ?_⟩
  intro n hn lower
  have token : WTok.const {left := .name n} ∈ w := by
    have incl : w.tail ⊆ w := by cases w <;> simp
    apply incl
    apply sub
    rw [written]
    refine List.mem_flatten.mpr ⟨binderItem n, List.mem_map_of_mem hn, ?_⟩
    simp [binderItem, lower]
  have introMem : (i, g) ∈ introductions sc r := List.mem_of_find?_eq_some found
  obtain ⟨index, good⟩ := List.mem_filter.mp introMem
  have kind : g.kind = "interface" := eq_of_beq (Bool.and_eq_true_iff.mp good).1
  exact binder_lookup lookups hw token
    (binder_candidate locals (List.of_mem_zip index).2 kind hn lower pt)

/-- Recover the local inputs for the very list whose expansion is given.
The resolution evidence is independent of completeness of the list. -/
theorem ConstApplication.inputs (app : ConstApplication sc root head pt s dom q items)
    (records : CompleteRecords sc.p) (locals : sc.locals = localsOf sc.d)
    (shape : SourceRecord.shape sc.d = true) (lookups : ConstLookups sc [])
    {xs : List Argument} (e : Expands sc pt s items xs) :
    ConstSourceInputs sc pt (constDeclarations sc.p) items :=
  ConstPaths.inputs records (forwarding locals shape lookups app) e

end L3

open L3

/-- The position argument works for every slot, even when all constants
in the application are closed. -/
theorem constApplicationPosition {pr l3 sel p u} (pass : ModulesPass pr l3 sel p u)
    {m} (hm : m ∈ p.unitModules) {f d} (hd : (f, d) ∈ moduleDecls p m) :
    let sc := NameScope.of pr l3 p m f d
    ∀ slot : ConstSlot, (slot ∈ sc.d.constSlots sc ∨ ∃ ty, WrittenConst sc slot ty) →
      ∀ pt s dom q items, ConstApplication sc slot.root slot.head pt s dom q items →
      ∀ xs, Expands sc pt s items xs →
        ConstSourceInputs sc pt (constDeclarations sc.p) items ∧ ConstPosition slot xs := by
  dsimp only
  intro slot origin pt s dom q items app xs e
  have lookups := (constArgumentSources pr l3 p m hm f d hd).1
  rw [(moduleReportSources pr l3 sel p u pass m hm).2.staged] at lookups
  have shape : SourceRecord.shape d = true := by
    obtain ⟨_, _, row⟩ := List.mem_flatMap.mp hd
    obtain ⟨_, mem, eq⟩ := List.mem_map.mp row
    cases eq
    exact pass.source.shape _ _ mem
  have inputs := app.inputs pass.source.shape rfl shape lookups e
  exact ⟨inputs, app.position origin inputs e⟩

theorem constApplicationPositions : ConstApplicationPositions := by
  intro pr l3 sel p u pass m hm f d hd _sc slot _ _ origin
  exact constApplicationPosition pass hm hd slot origin

end Kernel
