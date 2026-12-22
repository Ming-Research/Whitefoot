import Whitefoot.TypeProof.Names
import Whitefoot.TypeProof.Sources
import Whitefoot.TypeProof.PartTypes

/-! # Sources and reports of CONST-1

Name resolution reads both operands of every const token. The semantic
check reads a slot, which keeps the scope of the writer and the site of
the application that receives the argument.
-/

namespace Kernel
namespace L3

open Modules (Program Params ModId FileId DeclView Site TyW WTok indexed)

/-! ## Module reports -/

-- Both lists survive the filtering of coarser diagnostics in argumentReports.
private theorem module_report {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) {bad : Staged}
    (h : let sc := NameScope.of pr l3 p m f d
         bad ∈ constResolution sc ∨ bad ∈ (d.constSlots sc).flatMap ConstSlot.faults) :
    bad ∈ moduleStaged pr l3 p m := by
  let sc := NameScope.of pr l3 p m f d
  let inv := Inventory.ofProgram pr l3 p
  unfold moduleStaged ModuleChecks.staged moduleChecks
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(sc, d, typeDeclState sc inv), ?_, ?_⟩))))
  · exact List.mem_map.mpr ⟨(sc, d), List.mem_map.mpr ⟨(f, d), hd, rfl⟩, rfl⟩
  · refine List.mem_append_left _ (List.mem_append.mpr ?_)
    rcases h with name | slot
    · exact .inl (List.mem_append_right _ name)
    · exact .inr slot

private theorem name_failure {sc : NameScope} {n : String} {pt : Point} {site : Site} {miss : Miss}
    (failed : lookup sc (constNameUse n pt site) = .error miss) :
    ∃ r, missRejection (constNameUse n pt site) miss = some r := by
  cases miss with
  | qualified =>
    -- A const term is one unqualified identifier.
    have single : (constNameUse n pt site).path.single? = some n := rfl
    have lexical : ((constNameUse n pt site).domain == .label) = false := rfl
    have other (b : Bool) (os : List String) (cs : List DeclClass) :
        (if b then Except.error (Miss.invisible os) else Except.error (Miss.absent cs)) ≠
          (Except.error Miss.qualified : Except Miss Found) := by
      cases b <;> simp
    simp only [lookup, single, lexical, Bool.false_eq_true, ↓reduceIte] at failed
    cases hc : sc.candidates (constNameUse n pt site) with
    | nil =>
      rw [hc] at failed
      exact (other _ _ _ failed).elim
    | cons x xs =>
      cases xs <;> rw [hc] at failed
      · cases failed
      · exact (other _ _ _ failed).elim
  | _ => exact ⟨_, rfl⟩

theorem const_lookups (sc : NameScope) : ConstLookups sc (constResolution sc) := by
  simp only [ConstLookups]
  intro root tok pt w s c hw hc
  intro n site operand miss failed
  obtain ⟨r, hr⟩ := name_failure failed
  refine ⟨r, hr, ?_⟩
  refine List.mem_flatMap.mpr ⟨(root, pt, w, s), indexed_iff.mpr hw, ?_⟩
  refine List.mem_flatMap.mpr ⟨(tok, .const c), indexed_iff.mpr hc, ?_⟩
  refine List.mem_flatMap.mpr ⟨constNameUse n pt site, ?_, ?_⟩
  · change constNameUse n pt site ∈ constUses c pt (sc.d.sitesAt root tok s)
    unfold constUses
    rcases operand with ⟨left, rfl⟩ | ⟨op, mode, right, rfl⟩
    · apply List.mem_append_left
      simp [left]
    · apply List.mem_append_right
      simp [right]
  · simp [lookupFault, failed, hr]

private theorem lookup_reports {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) :
    ConstLookups (NameScope.of pr l3 p m f d) (moduleStaged pr l3 p m) := by
  simp only [ConstLookups]
  intro root tok pt w s c hw hc n site operand miss failed
  obtain ⟨r, hr, report⟩ := const_lookups (NameScope.of pr l3 p m f d)
    root tok pt w s c hw hc n site operand miss failed
  exact ⟨r, hr, module_report hd (.inl report)⟩

private theorem slot_reports {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) :
    ∀ slot ∈ d.constSlots (NameScope.of pr l3 p m f d), ∀ bad ∈ slot.faults,
      bad ∈ moduleStaged pr l3 p m := by
  intro slot hs bad hb
  exact module_report hd (.inr (List.mem_flatMap.mpr ⟨slot, hs, hb⟩))

/-! ## Where written items are inspected

A signature type is already a root. An argument written separately
from its head is part of the flattened list in the reconstructed root.
-/

private def Rooted (d : DeclView) (x : ConstRoot) : Prop :=
  ∀ c, WTok.const c ∈ x.2.1 →
    ∃ w s, (x.1, w, s) ∈ d.constRoots ∧ WTok.const c ∈ w

private theorem whole {d : DeclView} {x : ConstRoot} (h : x ∈ d.constRoots) : Rooted d x :=
  fun _ hc => ⟨x.2.1, x.2.2, h, hc⟩

/-- The exact slice of an expansion item. A slice beginning at the
root must be a type, beyond any binding's own interface head. -/
def ItemSlice (d : DeclView) (x : ConstRoot) : Prop :=
  ∃ root, ∃ pre tail : TyW,
    d.constRoots[root]? = some (x.1, pre ++ x.2.1 ++ tail, x.2.2) ∧
    (pre.length ≠ 0 ∨ (d.isTypeRoot root = true ∧ (root ≠ 0 ∨ d.bindsTo = none)))

private theorem ItemSlice.const {d : DeclView} {x : ConstRoot} (h : ItemSlice d x) : Rooted d x := by
  obtain ⟨_, pre, tail, get, _⟩ := h
  intro c hc
  exact ⟨_, _, List.mem_of_getElem? get, List.mem_append_left _ (List.mem_append_right _ hc)⟩

theorem header_at {d : DeclView} {i : Nat} {x : ConstRoot}
    (h : d.constHeader[i]? = some x) : d.constRoots[i]? = some x := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  simp only [Modules.DeclView.constRoots, List.append_assoc, List.getElem?_append_left lt, h]

private theorem beyond_binding {d : DeclView} {i : Nat} (h : d.bindsTo.toList.length ≤ i) :
    i ≠ 0 ∨ d.bindsTo = none := by
  cases e : d.bindsTo with
  | none => exact .inr rfl
  | some => left; simp [e] at h; omega

private theorem header_root {d : DeclView} {x : ConstRoot}
    (h : x ∈ ({ d with bindsTo := none } : DeclView).constHeader) : ItemSlice d x := by
  have tail : x ∈ d.constHeader.drop d.bindsTo.toList.length := by
    simp only [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix, List.append_assoc] at h ⊢
    cases d.bindsTo <;> exact h
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp tail
  rw [List.getElem?_drop] at get
  refine ⟨_, [], [], ?_, .inr ⟨Modules.DeclView.isTypeRoot_of_header
    (List.getElem?_eq_some_iff.mp get).1, beyond_binding (by omega)⟩⟩
  simpa using header_at get

private theorem after_root {d : DeclView} {x : ConstRoot}
    (h : x ∈ d.constRoots.drop (d.constHeader ++ d.applicationRoots).length) : ItemSlice d x := by
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_drop] at get
  have le : d.bindsTo.toList.length ≤ d.constHeader.length := by
    simp only [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix,
      List.length_append, List.length_map]
    omega
  refine ⟨(d.constHeader ++ d.applicationRoots).length + i, [], [], ?_, .inr ⟨?_, beyond_binding ?_⟩⟩
  · simpa using get
  · simp only [Modules.DeclView.isTypeRoot, List.length_append, Bool.or_eq_true, decide_eq_true_eq]
    right; omega
  · rw [List.length_append]; omega

private theorem argument_root {d : DeclView} {pt : Point} {s : Site} {xs : List TyW}
    (head : Nat → WTok) {w : TyW} (hw : w ∈ xs) (h : appRoot pt s head xs ∈ d.constRoots) :
    ItemSlice d (pt, w, s) := by
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨before, after, eq⟩ := List.append_of_mem hw
  refine ⟨i, head xs.length :: before.flatten, after.flatten, ?_, .inl (by simp)⟩
  rw [get]
  simp [appRoot, eq, List.flatten_append, List.append_assoc]

theorem application_root {d : DeclView} {x : ConstRoot} (h : x ∈ d.applicationRoots) :
    x ∈ d.constRoots := by
  simp only [Modules.DeclView.constRoots, List.mem_append, h, or_true, true_or]

/-- Read the raw stream at the entry's own ordinal, also when another
entry has exactly the same stream or the conversion fails. -/
theorem entry_at {d : DeclView} {i : Nat} {e : Modules.BindEntry} (h : d.entries[i]? = some e) :
    d.constRoots[entryRoot d i]? = some (none, entryStream e, e.site) := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have le : d.entries.length ≤ d.applicationRoots.length := by
    unfold Modules.DeclView.applicationRoots
    rw [List.length_append, List.length_map]
    omega
  rw [Modules.DeclView.constRoots, entryRoot, List.getElem?_append_left
      (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left]
  unfold Modules.DeclView.applicationRoots
  rw [List.length_append, List.length_map, Nat.add_sub_cancel,
    List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, List.getElem?_map, h, Option.map_some]
  <;> rfl

private theorem entry_root {d : DeclView} {e : Modules.BindEntry} (he : e ∈ d.entries) :
    appRoot none e.site (fun _ => WTok.fnArg e.fn e.targs.length e.qualifier.length)
      (e.qualifier ++ e.targs) ∈ d.constRoots := by
  apply application_root
  simp only [Modules.DeclView.applicationRoots, List.mem_append]
  exact .inr (List.mem_map.mpr ⟨e, he, rfl⟩)

private theorem call_item {d : DeclView} {i : Nat} {c : Modules.CallW} (h : (i, c) ∈ d.writtenCalls)
    {w : TyW} (hw : w ∈ c.bare ++ c.targs) : ItemSlice d (some i, w, c.site) := by
  have nonempty {xs : List TyW} (mem : w ∈ xs) : xs.isEmpty = false := by
    cases xs with
    | nil => contradiction
    | cons => rfl
  rcases List.mem_append.mp hw with bare | targs
  · apply argument_root (WTok.name c.callee) bare
    apply application_root
    simp only [Modules.DeclView.applicationRoots, List.mem_append]
    refine .inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), h, ?_⟩)))
    apply List.mem_append_right
    simp [nonempty bare]
  · apply argument_root (fun n => WTok.fnArg c.callee n) targs
    apply application_root
    simp only [Modules.DeclView.applicationRoots, List.mem_append]
    refine .inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), h, ?_⟩)))
    apply List.mem_append_left
    simp [nonempty targs]

private theorem written_type {d : DeclView} {x : ConstRoot} (h : x ∈ d.writtenTypes) : ItemSlice d x := by
  simp only [Modules.DeclView.writtenTypes, List.mem_append] at h
  rcases h with ((((param | gen) | field) | constTy) | stmt) | call
  · apply header_root
    simp only [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix,
      List.mem_append, param, true_or, or_true]
  · apply after_root
    rw [Modules.DeclView.constRoots, List.append_assoc (d.constHeader ++ d.applicationRoots), List.drop_left]
    exact List.mem_append_left _ gen
  · apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append, field, true_or, or_true]
  · apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append, constTy, or_true]
  · obtain ⟨⟨i, t⟩, ht, mem⟩ := List.mem_flatMap.mp stmt
    rcases List.mem_append.mp mem with lit | destr
    · apply after_root
      rw [Modules.DeclView.constRoots, List.append_assoc (d.constHeader ++ d.applicationRoots), List.drop_left]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i, t), ht, lit⟩)
    · dsimp only at destr
      split at destr
      · rename_i q args _ _ _ _ kind
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp destr
        apply argument_root (WTok.name q) hw
        apply application_root
        simp only [Modules.DeclView.applicationRoots, List.mem_append]
        refine .inl (.inr (List.mem_flatMap.mpr ⟨(i, t), ht, ?_⟩))
        simp [kind]
      · contradiction
  · obtain ⟨⟨i, c⟩, hc, mem⟩ := List.mem_flatMap.mp call
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    exact call_item hc hw

-- Both a function formal and an interface member contribute a signature.
-- The result flag distinguishes their parameters from their results in
-- signatureTypeRoots. Both keep the signature's site in constHeader.
private theorem signature_root {d : DeclView} {s : Site} {sig : Modules.FnSigW} {w : TyW}
    (hw : w ∈ signatureTypes sig)
    (includeSig : ∀ x ∈ (sig.params.map fun p => (s, p, false)) ++
      (sig.results.map fun p => (s, p, true)), x ∈ d.signatureTypeRoots) :
    ItemSlice d (none, w, s) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  apply header_root
  simp only [Modules.DeclView.constHeader, List.mem_append]
  refine .inl (.inl (.inr ?_))
  change (none, p.ty, s) ∈ d.signatureTypeRoots.map (fun (site, param, _) => ((none : Point), param.ty, site))
  rcases List.mem_append.mp hp with param | result
  · exact List.mem_map.mpr ⟨(s, p, false), includeSig _ (List.mem_append_left _
      (List.mem_map.mpr ⟨p, param, rfl⟩)), rfl⟩
  · exact List.mem_map.mpr ⟨(s, p, true), includeSig _ (List.mem_append_right _
      (List.mem_map.mpr ⟨p, result, rfl⟩)), rfl⟩

theorem expansion_item {d : DeclView} {x : ConstRoot} (h : x ∈ expansionItems d) : ItemSlice d x := by
  simp only [expansionItems, nonInitializerItems, List.mem_append] at h
  rcases h with ((((types | formal) | member) | entry) | binding) | init
  · exact written_type types
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp formal
    obtain ⟨sig, hs, mem⟩ := List.mem_flatMap.mp hw
    apply signature_root mem
    intro x hx
    unfold Modules.DeclView.signatureTypeRoots
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨sig, hs, hx⟩)
  · obtain ⟨mem, hm, item⟩ := List.mem_flatMap.mp member
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp item
    apply signature_root hw
    intro x hx
    unfold Modules.DeclView.signatureTypeRoots
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨mem, hm, hx⟩)
  · obtain ⟨e, he, item⟩ := List.mem_flatMap.mp entry
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp item
    exact argument_root _ hw (entry_root he)
  · cases hb : d.bindsTo with
    | none => simp [hb] at binding
    | some pair =>
      obtain ⟨q, args⟩ := pair
      simp only [hb, Option.map_some, Option.getD_some] at binding
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp binding
      apply argument_root (WTok.name q) hw
      have hdr : appRoot none d.site (WTok.name q) args ∈ d.constHeader := by
        simp [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix, hb]
      simp only [Modules.DeclView.constRoots, List.mem_append, hdr, true_or]
  · obtain ⟨c, hc, mem⟩ := List.mem_flatMap.mp init
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    apply argument_root (WTok.name c.callee) hw
    apply application_root
    simp only [Modules.DeclView.applicationRoots, List.mem_append]
    exact .inl (.inl (.inl (List.mem_map.mpr ⟨c, hc, rfl⟩)))

/-- Splitting initializer actuals leaves every original const token
covered, even in a stream with no successful expansion. -/
theorem raw_const_root {d : DeclView} {pt : Point} {w : TyW} {s : Site}
    (h : (pt, w, s) ∈ rawItems d) : Rooted d (pt, w, s) := by
  rcases List.mem_append.mp h with other | init
  · exact (expansion_item (List.mem_append.mpr (.inl other))).const
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp init
  cases eq
  intro k hk
  obtain ⟨a, ha, hka⟩ := List.mem_flatten.mp ((List.mem_cons.mp hk).resolve_left (by intro e; cases e))
  have item : (none, a, c.site) ∈ expansionItems d :=
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨a, ha, rfl⟩⟩))
  exact (expansion_item item).const k hka

theorem written_root (sc : NameScope) (pt : Point) (s : Site) (w : TyW)
    (hw : WrittenItem sc pt s w) : Rooted sc.d (pt, w, s) := by
  rcases hw with raw | ⟨rfl, e, he, rfl, rfl⟩
  · exact (expansion_item raw).const
  · unfold entryItem
    split
    · exact whole (entry_root he)
    · intro c hc
      exact False.elim (List.not_mem_nil hc)

/-! ## Semantic diagnostics at an existing slot -/

-- Changing the diagnostic span leaves candidate selection unchanged.
private theorem lookup_site (sc : NameScope) (u : NameUse) (s : Site) :
    lookup sc { u with site := s } = lookup sc u := by
  rfl

theorem group_site (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path) :
    groupTarget sc pt s q = groupTarget sc pt default q := by
  unfold groupTarget
  rw [show lookup sc (groupUse q pt s) = lookup sc (groupUse q pt default) from
    lookup_site sc (groupUse q pt default) s]

private theorem term_facts {sc : NameScope} {pt : Point} {s : Site} {t : Modules.CTerm} {a : CArg}
    (h : elabCTerm sc pt s t = .ok a) :
    (∀ s', elabCTerm sc pt s' t = .ok a) ∧
    (a.closed = true → ctermSymbolic sc pt s t = false) := by
  cases t with
  | num n => exact ⟨fun _ => h, fun _ => rfl⟩
  | name n =>
    simp only [elabCTerm] at h
    cases e : lookup sc (constNameUse n pt s) with
    | error miss => rw [e] at h; contradiction
    | ok f =>
      constructor
      · intro s'
        simp only [elabCTerm, show lookup sc (constNameUse n pt s') = .ok f from
          (lookup_site sc (constNameUse n pt s) s').trans e]
        rw [e] at h
        cases f with
        | «local» _ => exact h
        | target target _ => cases target <;> exact h
      · cases f with
        | target _ _ => simp [ctermSymbolic, e]
        | «local» l =>
          rw [e] at h
          cases h
          intro closed
          contradiction

private theorem const_facts {sc : NameScope} {pt : Point} {s : Site} {c : Modules.ConstW} {a : CArg}
    (h : elabConst sc pt s c = .ok a) :
    (∀ s', elabConst sc pt s' c = .ok a) ∧
    (a.closed = true →
      (c.left :: (c.op.map (·.2.2)).toList).any (ctermSymbolic sc pt s) = false) := by
  obtain ⟨l, _ | ⟨op, mode, r⟩⟩ := c
  · cases hl : elabCTerm sc pt s l with
    | error err => simp only [elabConst, hl] at h; cases h
    | ok x =>
      simp only [elabConst, hl] at h
      cases h
      obtain ⟨left, fixed⟩ := term_facts hl
      exact ⟨fun s' => by simp only [elabConst, left s']; rfl,
        fun closed => by simp [fixed closed]⟩
  · cases hl : elabCTerm sc pt s l with
    | error err => simp only [elabConst, hl] at h; cases h
    | ok x =>
      cases hr : elabCTerm sc pt s r with
      | error err => simp only [elabConst, hl, hr] at h; cases h
      | ok y =>
        simp only [elabConst, hl, hr] at h
        cases h
        obtain ⟨left, fixedL⟩ := term_facts hl
        obtain ⟨right, fixedR⟩ := term_facts hr
        refine ⟨fun s' => by simp only [elabConst, left s', right s']; rfl, ?_⟩
        intro closed
        simp only [CArg.closed, Bool.and_eq_true] at closed
        simp [fixedL closed.1, fixedR closed.2]

theorem elabConst_at_site {sc : NameScope} {pt : Point} {s : Site} {c : Modules.ConstW} {a : CArg}
    (h : elabConst sc pt s c = .ok a) (t : Site) : elabConst sc pt t c = .ok a :=
  (const_facts h).1 t

-- Condition 3 reports just the first mismatch, in operand order.
private theorem first_mapped {α β γ : Type} {xs : List α} {f : α → Option β}
    (report : β → γ) {answer : Option β} (hm : xs.findSome? f = answer)
    {g : α → Option γ} {fallback : List γ} (eq : ∀ x, g x = (f x).map report) :
    (if !(xs.filterMap g).isEmpty then (xs.filterMap g).take 1 else fallback) =
      (answer.map fun x => [report x]).getD fallback := by
  subst answer
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x <;> simp only [List.filterMap_cons, List.findSome?_cons, eq, hx,
      Option.map_none, Option.map_some]
    · exact ih
    · rfl

private theorem typed_reports {a : ConstSlot} {ty : Ty} {errors : List Staged}
    (incl : ∀ bad ∈ a.faults, bad ∈ errors) (recv : a.receiver = some ty) :
    WrittenReports a ty errors := by
  let report := fun p : String × Ty =>
    (Modules.Stage.semantic, condRej "CONST-1" 3 a.sites.argument [p.1, p.2.text, ty.text])
  simp only [ConstSlot.faults, recv, constSemantics] at incl
  dsimp only [WrittenReports]
  split
  next mode =>
    rw [ite_eq_left mode] at incl
    exact incl _ List.mem_cons_self
  next mode =>
    rw [ite_eq_right mode] at incl
    split
    all_goals
      rename_i hm
      rw [first_mapped report hm] at incl
      · first
        | exact incl _ List.mem_cons_self
        | intro arg fault elaborated closed failed
          have fixed := (const_facts elaborated).2 closed
          apply incl
          simp only [fixed, Bool.false_eq_true, ↓reduceIte, elaborated]
          simp [const4Fault, failed]
      intro t
      cases t with
      | num _ => rfl
      | name n =>
        cases ctermTy a.source a.point a.sites.argument (.name n) with
        | none => rfl
        | some tt =>
          by_cases ht : (tt == ty) = true <;> simp only [ht, ↓reduceIte] <;> rfl

/-! ## Slot keys and application boundaries -/

private def key (a : ConstSlot) := (a.root, a.head, a.position)

private theorem indices_unique {α : Type} (xs : List α) :
    ((indexed xs).map Prod.fst).Nodup := by
  have proj : ∀ (ns : List Nat) (ys : List α), ns.length = ys.length →
      (ns.zip ys).map Prod.fst = ns := by
    intro ns
    induction ns with
    | nil => intro ys _; rfl
    | cons n ns ih =>
      intro ys eq
      cases ys with
      | nil => simp at eq
      | cons y ys => rw [List.zip_cons_cons, List.map_cons, ih ys (by simpa using eq)]
  rw [indexed, proj _ _ (by simp)]
  exact List.nodup_range

private theorem step_fields {sc : NameScope} {pt : Point} {s : Site} {root head j : Nat}
    {ps : List XParam} {step : ConstStep} {a : ConstSlot}
    (h : stepSlot sc pt s root head ps j step = some a) :
    a.root = root ∧ a.head = head ∧ a.position = j ∧
      a.sites = sc.d.sitesAt root a.token s ∧ a.receiver = slotReceiver ps j := by
  cases step with
  | other => cases h
  | direct tok c => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | binding tok src k =>
    simp only [stepSlot] at h
    obtain ⟨⟨owner, atTok, value⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem app_mem {sc : NameScope} {pt : Point} {s : Site} {root head : Nat}
    {ps : List XParam} {items : List TyW} {a : ConstSlot} :
    a ∈ applicationSlots sc pt s root head ps items ↔
      ∃ step, (constSteps sc pt (head + 1) items)[a.position]? = some step ∧
        stepSlot sc pt s root head ps a.position step = some a := by
  unfold applicationSlots
  constructor
  · intro h
    obtain ⟨⟨j, step⟩, hj, hs⟩ := List.mem_filterMap.mp h
    have pos := (step_fields hs).2.2.1
    rw [pos]
    exact ⟨step, indexed_iff.mp hj, hs⟩
  · rintro ⟨step, hj, hs⟩
    exact List.mem_filterMap.mpr ⟨(a.position, step), indexed_iff.mpr hj, hs⟩

private theorem keys_filter {α : Type} (f : Nat × α → Option ConstSlot)
    (atIndex : ∀ i x a, f (i, x) = some a → a.position = i)
    (xs : List (Nat × α)) (nd : (xs.map Prod.fst).Nodup) :
    ((xs.filterMap f).map key).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨i, x⟩ := x
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.filterMap_cons]
    cases h : f (i, x) with
    | none => exact ih tail
    | some a =>
      refine List.nodup_cons.mpr ⟨?_, ih tail⟩
      intro bad
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp bad
      obtain ⟨⟨j, y⟩, mem, got⟩ := List.mem_filterMap.mp hb
      have same : b.position = a.position := congrArg (fun k => k.2.2) eq
      rw [atIndex j y b got, atIndex i x a h] at same
      exact fresh (List.mem_map.mpr ⟨(j, y), mem, same⟩)

private def Block (root head : Nat) (xs : List ConstSlot) : Prop :=
  (xs.map key).Nodup ∧ ∀ a ∈ xs, a.root = root ∧ a.head = head

private theorem app_block (sc : NameScope) (pt : Point) (s : Site) (root head : Nat)
    (ps : List XParam) (items : List TyW) :
    Block root head (applicationSlots sc pt s root head ps items) := by
  constructor
  · apply keys_filter _ _ _ (indices_unique _)
    intro j step a h
    exact (step_fields h).2.2.1
  · intro a ha
    obtain ⟨_, _, hs⟩ := app_mem.mp ha
    exact ⟨(step_fields hs).1, (step_fields hs).2.1⟩

private theorem head_block (sc : NameScope) (pt : Point) (s : Site) (root head : Nat)
    (tok : WTok) (ts : TyW) : Block root head (slotsAt sc pt s root head tok ts) := by
  have empty : Block root head [] := ⟨.nil, by simp⟩
  cases tok <;> simp only [slotsAt]
  all_goals repeat' first | exact empty | apply app_block | split

private theorem suffix_block (sc : NameScope) (pt : Point) (s : Site) (root head : Nat) (ts : TyW) :
    let xs := slotsIn sc pt s root head ts
    (xs.map key).Nodup ∧ ∀ a ∈ xs, a.root = root ∧ head ≤ a.head := by
  induction ts generalizing head with
  | nil => exact ⟨.nil, by simp [slotsIn]⟩
  | cons t ts ih =>
    obtain ⟨nd, here⟩ := head_block sc pt s root head t ts
    obtain ⟨more, later⟩ := ih (head + 1)
    simp only [slotsIn, List.map_append]
    constructor
    · refine List.nodup_append.mpr ⟨nd, more, ?_⟩
      intro x hx y hy eq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      have same : a.head = b.head := congrArg (fun k => k.2.1) eq
      have := (here a ha).2
      have := (later b hb).2
      omega
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact ⟨(here a h).1, by rw [(here a h).2]; exact Nat.le_refl _⟩
      · exact ⟨(later a h).1, Nat.le_trans (Nat.le_succ _) (later a h).2⟩

private theorem keys_unique (sc : NameScope) : ((sc.d.constSlots sc).map key).Nodup := by
  unfold Modules.DeclView.constSlots
  have nd := indices_unique sc.d.constRoots
  generalize indexed sc.d.constRoots = xs at nd ⊢
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨root, pt, w, s⟩ := x
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.map_append]
    obtain ⟨unique, first⟩ := suffix_block sc pt s root 0 w
    refine List.nodup_append.mpr ⟨unique, ih tail, ?_⟩
    intro x hx y hy eq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    obtain ⟨⟨j, pt', w', s'⟩, mem, got⟩ := List.mem_flatMap.mp hb
    have same : a.root = b.root := congrArg Prod.fst eq
    rw [(first a ha).1, ((suffix_block sc pt' s' j 0 w').2 b got).1] at same
    exact fresh (List.mem_map.mpr ⟨(j, pt', w', s'), mem, same.symm⟩)

section Applications

variable {sc : NameScope} {pt : Point} {s : Site} {root head : Nat}
  {dom : Modules.Domain} {q : Modules.Path} {items : List TyW}

theorem taken_count {fuel n : Nat} {ts tail : TyW}
    (h : takeItems fuel n ts = some (items, tail)) : items.length = n := by
  induction n generalizing fuel ts items tail with
  | zero =>
    simp only [takeItems, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ n ih =>
    cases fuel with
    | zero => cases h
    | succ fuel =>
      cases ts with
      | nil => cases h
      | cons t ts =>
        cases t <;> simp only [takeItems] at h
        all_goals
          repeat' first | contradiction | split at h
          rename_i more rest take
          cases h
          exact congrArg Nat.succ (ih take)

private theorem slot_prefix {a : ConstSlot} {ts : TyW}
    (mem : a ∈ slotsIn sc pt s root head ts) :
    ∃ (pre : TyW) (t : WTok) (rest : TyW), ts = pre ++ t :: rest ∧
      a ∈ slotsAt sc pt s root (head + pre.length) t rest := by
  induction ts generalizing head with
  | nil => simp [slotsIn] at mem
  | cons t ts ih =>
    rw [slotsIn, List.mem_append] at mem
    rcases mem with here | later
    · exact ⟨[], t, ts, rfl, here⟩
    obtain ⟨pre, u, rest, rfl, found⟩ := ih later
    refine ⟨t :: pre, u, rest, rfl, ?_⟩
    rw [List.length_cons, show head + (pre.length + 1) = head + 1 + pre.length by omega]
    exact found

/-- Collection records a parsed application even when its items cannot
expand or the header supplies no const at this position. -/
theorem constApplication_of_mem {a : ConstSlot} (mem : a ∈ sc.d.constSlots sc) :
    ∃ pt s dom q items, ConstApplication sc a.root a.head pt s dom q items := by
  obtain ⟨⟨root, pt, w, s⟩, listed, inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨pre, t, rest, rfl, here⟩ := slot_prefix inside
  rw [Nat.zero_add] at here
  obtain ⟨hr, hh⟩ := (head_block sc pt s root pre.length t rest).2 a here
  rw [hr, hh]
  cases t with
  | fnArg q k a =>
    cases a with
    | succ => simp [slotsAt] at here
    | zero =>
      cases take : takeItems (rest.length + 1) k rest with
      | none => simp [slotsAt, take] at here
      | some pair =>
        obtain ⟨items, tail⟩ := pair
        obtain rfl := taken_count take
        exact ⟨pt, s, .callable, q, items, _, pre, rest, tail, indexed_iff.mp listed,
          rfl, take, .inl ⟨rfl, rfl⟩⟩
  | name q k =>
    cases take : takeItems (rest.length + 1) k rest with
    | none => simp [slotsAt, take] at here
    | some pair =>
      obtain ⟨items, tail⟩ := pair
      obtain rfl := taken_count take
      refine ⟨pt, s, .typeName, q, items, _, pre, rest, tail, indexed_iff.mp listed,
        rfl, take, .inr ⟨rfl, rfl, ?_⟩⟩
      by_cases first : pre.length = 0
      · exact .inl first
      cases group : groupTarget sc pt s q with
      | none => exact .inr rfl
      | some _ => simp [slotsAt, take, first, group] at here
  | _ => simp [slotsAt] at here

private theorem root_mem {w : TyW} (atRoot : sc.d.constRoots[root]? = some (pt, w, s))
    {a : ConstSlot} (hr : a.root = root) :
    a ∈ sc.d.constSlots sc ↔ a ∈ slotsIn sc pt s root 0 w := by
  unfold Modules.DeclView.constSlots
  constructor
  · intro ha
    obtain ⟨⟨i, pt', w', s'⟩, mem, got⟩ := List.mem_flatMap.mp ha
    have eq := (suffix_block sc pt' s' i 0 w').2 a got
    have same := eq.1.symm.trans hr
    subst i
    have e := Option.some.inj ((indexed_iff.mp mem).symm.trans atRoot)
    cases e
    exact got
  · intro ha
    exact List.mem_flatMap.mpr ⟨(root, pt, w, s), indexed_iff.mpr atRoot, ha⟩

private theorem focus_head {a : ConstSlot} (hh : a.head = head)
    (pre : TyW) (t : WTok) (ts : TyW) (start : Nat) (len : start + pre.length = head) :
    a ∈ slotsIn sc pt s root start (pre ++ t :: ts) ↔
      a ∈ slotsAt sc pt s root head t ts := by
  induction pre generalizing start with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    subst start
    rw [List.nil_append, slotsIn, List.mem_append]
    refine ⟨fun h => h.elim id ?_, Or.inl⟩
    intro bad
    have := ((suffix_block sc pt s root (head + 1) ts).2 a bad).2
    omega
  | cons u pre ih =>
    simp only [List.length_cons] at len
    rw [List.cons_append, slotsIn, List.mem_append, ih (start + 1) (by omega)]
    refine ⟨fun h => h.elim ?_ id, Or.inr⟩
    intro bad
    have := ((head_block sc pt s root start u (pre ++ t :: ts)).2 a bad).2
    omega

private def paramsAt (sc : NameScope) (pt : Point) (s : Site) (dom : Modules.Domain)
    (q : Modules.Path) : List XParam :=
  if dom == .typeName then nominalParams sc q pt else functionParams sc (fnArgUse q pt s)

private theorem application_mem (app : ConstApplication sc root head pt s dom q items)
    {a : ConstSlot} (hr : a.root = root) (hh : a.head = head) :
    a ∈ sc.d.constSlots sc ↔ a ∈ applicationSlots sc pt s root head (paramsAt sc pt s dom q) items := by
  obtain ⟨w, pre, rest, tail, hw, len, take, shape⟩ := app
  rw [root_mem hw hr]
  have offset : 0 + pre.length = head := (Nat.zero_add _).trans len
  rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl, allowed⟩
  · rw [focus_head hh pre _ _ 0 offset]
    cases items with
    | nil => rfl
    | cons it more =>
      simp only [List.length_cons] at take
      simp [slotsAt, take, paramsAt, show (Modules.Domain.callable == .typeName) = false from rfl]
  · rw [focus_head hh pre _ _ 0 offset]
    cases items with
    | nil => rfl
    | cons it more =>
      simp only [List.length_cons] at take
      rcases allowed with rfl | noGroup
      · simp [slotsAt, take, paramsAt, show (Modules.Domain.typeName == .typeName) = true from rfl]
      · simp [slotsAt, take, paramsAt, noGroup, show (Modules.Domain.typeName == .typeName) = true from rfl]

-- A slot's root and head fix the entire application, including its domain.
private theorem application_unique {pt' : Point} {s' : Site} {dom' : Modules.Domain}
    {q' : Modules.Path} {items' : List TyW}
    (app : ConstApplication sc root head pt s dom q items)
    (other : ConstApplication sc root head pt' s' dom' q' items') :
    pt = pt' ∧ s = s' ∧ dom = dom' ∧ q = q' ∧ items = items' := by
  obtain ⟨w, pre, rest, tail, hw, len, take, shape⟩ := app
  obtain ⟨w', pre', rest', tail', hw', len', take', shape'⟩ := other
  have fields := Option.some.inj (hw.symm.trans hw')
  obtain ⟨rfl, rfl, rfl⟩ := (show pt = pt' ∧ w = w' ∧ s = s' by simpa using fields)
  refine ⟨rfl, rfl, ?_⟩
  rcases shape with ⟨rfl, ht⟩ | ⟨rfl, ht, _⟩ <;>
    rcases shape' with ⟨rfl, ht'⟩ | ⟨rfl, ht', _⟩
  all_goals
    have same := congrArg (List.drop head) (ht.symm.trans ht')
    rw [← len, List.drop_left, len, ← len', List.drop_left] at same
    obtain ⟨heads, rfl⟩ := List.cons.inj same
    try contradiction
  all_goals
    obtain ⟨rfl, width⟩ := (show q = q' ∧ items.length = items'.length by simpa using heads)
    rw [width] at take
    exact ⟨rfl, rfl, congrArg Prod.fst (Option.some.inj (take.symm.trans take'))⟩

/-! ## The written token of a direct or forwarded argument -/

private theorem steps_cons (sc : NameScope) (pt : Point) (start : Nat) (it : TyW)
    (rest : List TyW) :
    constSteps sc pt start (it :: rest) =
      constItemSteps sc pt start it ++ constSteps sc pt (start + it.length) rest := by
  let f := fun (acc : Nat × List (List ConstStep)) (item : TyW) =>
    (acc.1 + item.length, constItemSteps sc pt acc.1 item :: acc.2)
  have acc : ∀ (xs : List TyW) (n : Nat) (out : List (List ConstStep)),
      (xs.foldl f (n, out)).2 = (xs.foldl f (n, [])).2 ++ out := by
    intro xs
    induction xs with
    | nil => intro n out; rfl
    | cons x xs ih =>
      intro n out
      rw [List.foldl_cons, List.foldl_cons]
      change (xs.foldl f (n + x.length, constItemSteps sc pt n x :: out)).2 =
        (xs.foldl f (n + x.length, [constItemSteps sc pt n x])).2 ++ out
      rw [ih _ (_ :: out), ih _ [_], List.append_assoc, List.singleton_append]
  change (rest.foldl f (start + it.length, [constItemSteps sc pt start it])).2.reverse.flatten =
    constItemSteps sc pt start it ++ (rest.foldl f (start + it.length, [])).2.reverse.flatten
  rw [acc _ _ [_]]
  simp

private theorem step_of_item {it : TyW} {i : Nat} (hi : items[i]? = some it)
    (start : Nat) {step : ConstStep}
    (mem : step ∈ constItemSteps sc pt (start + (items.take i).flatten.length) it) :
    step ∈ constSteps sc pt start items := by
  induction items generalizing i start with
  | nil => simp at hi
  | cons x xs ih =>
    rw [steps_cons]
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hi
      exact List.mem_append_left _ mem
    | succ i =>
      apply List.mem_append_right
      apply ih (i := i) hi
      simpa only [List.take_succ_cons, List.flatten_cons, List.length_append, Nat.add_assoc] using mem

private theorem placed_direct (app : ConstApplication sc root head pt s dom q items)
    {tok : Nat} {c : Modules.ConstW}
    (step : ConstStep.direct tok c ∈ constSteps sc pt (head + 1) items) :
    ∃ a ∈ sc.d.constSlots sc, a.root = root ∧ a.head = head ∧ a.token = tok ∧ a.value = c := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp step
  let a : ConstSlot := ⟨root, head, j, tok, sc.d.sitesAt root tok s, sc, (root, tok), pt, c,
    slotReceiver (paramsAt sc pt s dom q) j⟩
  exact ⟨a, (application_mem app rfl rfl).mpr (app_mem.mpr ⟨_, hj, rfl⟩), rfl, rfl, rfl, rfl⟩

private theorem written_tokens (app : ConstApplication sc root head pt s dom q items) :
    ConstTokens sc pt s root head items := by
  intro i it hi
  constructor
  · rintro c rfl
    exact placed_direct app (step_of_item hi (head + 1) List.mem_cons_self)
  · rintro q' k ts r iface args gi g j c rfl group take introOf arg
    apply placed_direct app
    apply step_of_item hi (head + 1)
    rw [group_site] at group
    simp only [constItemSteps, group, take, introOf]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(j, [.const c]), indexed_iff.mpr arg, rfl⟩)

private theorem placed_writer (app : ConstApplication sc root head pt s dom q items)
    {tok : Nat} {c : Modules.ConstW}
    (step : ConstStep.direct tok c ∈ constSteps sc pt (head + 1) items) :
    ∃ a ∈ sc.d.constSlots sc, a.root = root ∧ a.head = head ∧ a.value = c ∧ a.source = sc ∧
      a.point = pt := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp step
  let a : ConstSlot := ⟨root, head, j, tok, sc.d.sitesAt root tok s, sc, (root, tok), pt, c,
    slotReceiver (paramsAt sc pt s dom q) j⟩
  exact ⟨a, (application_mem app rfl rfl).mpr (app_mem.mpr ⟨_, hj, rfl⟩), rfl, rfl, rfl, rfl, rfl⟩

/-- A direct const item of an application has a slot that the
application's own scope writes at the application's point (#1553). -/
theorem ConstApplication.direct_slot (app : ConstApplication sc root head pt s dom q items)
    {i : Nat} {c : Modules.ConstW} (hi : items[i]? = some [.const c]) :
    ∃ a ∈ sc.d.constSlots sc, a.root = root ∧ a.head = head ∧ a.value = c ∧ a.source = sc ∧
      a.point = pt :=
  placed_writer app (step_of_item hi (head + 1) List.mem_cons_self)

/-! ## Independent checks of the receiving header -/

private theorem receiver_iff (ps : List XParam) (j : Nat) (ty : Ty) :
    slotReceiver ps j = some ty ↔ ∃ name, ps[j]? = some (XParam.c name ty) := by
  unfold slotReceiver
  cases ps[j]? with
  | none => simp
  | some p => cases p <;> simp [eq_comm]

private theorem prelude_find {id : DeclId} {d : Decl} (mem : (id, d) ∈ Prelude.decls) :
    Prelude.decls.find? (·.1 == id) = some (id, d) := by
  have distinct : (Prelude.decls.map Prod.fst).Nodup := by decide
  generalize Prelude.decls = ds at mem distinct ⊢
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have ne : x.1 ≠ id := fun eq =>
        distinct.1 (List.mem_map.mpr ⟨(id, d), later, eq.symm⟩)
      simp [ne, ih later distinct.2]

private theorem capacity (d : Decl) (j : Nat) (ty : Ty) :
    slotReceiver (d.tparams.map (XParam.ty "") ++
      (List.range d.cparams).map fun _ => XParam.c "" Ty.u64) j = some ty ↔
      d.tparams.length ≤ j ∧ j < d.tparams.length + d.cparams ∧ ty = Ty.u64 := by
  unfold slotReceiver
  by_cases lt : j < d.tparams.length
  · rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map,
      List.getElem?_eq_getElem lt]
    simp [Nat.not_le.mpr lt]
  · have le := Nat.le_of_not_lt lt
    rw [List.getElem?_append_right (by simpa using le), List.length_map, List.getElem?_map]
    by_cases within : j < d.tparams.length + d.cparams
    · rw [List.getElem?_eq_getElem (by simp; omega)]
      simp [le, within, eq_comm]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [within]

private theorem prelude_receiver (n : String) (j : Nat) (ty : Ty) :
    slotReceiver (match Prelude.decls.find? (·.1 == .prelude n) with
      | some (_, d) => d.tparams.map (XParam.ty "") ++ (List.range d.cparams).map fun _ => XParam.c "" Ty.u64
      | none => []) j = some ty ↔
      ∃ d, (DeclId.prelude n, d) ∈ Prelude.decls ∧ d.tparams.length ≤ j ∧
        j < d.tparams.length + d.cparams ∧ ty = Ty.u64 := by
  constructor
  · intro h
    cases found : Prelude.decls.find? (·.1 == DeclId.prelude n) with
    | none => rw [found] at h; simp [slotReceiver] at h
    | some pair =>
      obtain ⟨id, d⟩ := pair
      have name : id = DeclId.prelude n := by simpa using List.find?_some found
      subst id
      rw [found] at h
      exact ⟨d, List.mem_of_find?_eq_some found, (capacity d j ty).mp h⟩
  · rintro ⟨d, mem, bounds⟩
    rw [prelude_find mem]
    exact (capacity d j ty).mpr bounds

private theorem header_receiver (agree : ConstHeadAgrees sc pt s dom q) (j : Nat) (ty : Ty) :
    slotReceiver (paramsAt sc pt s dom q) j = some ty ↔ ReceivesConst sc dom q j ty := by
  obtain ⟨target, cls, resolved, selected⟩ := agree
  unfold ReceivesConst
  rw [resolved]
  by_cases nominal : (dom == .typeName) = true
  · simp only [nominal, ↓reduceIte, constNominalUse] at selected
    simp only [paramsAt, nominal, ↓reduceIte, nominalParams, selected]
    cases target with
    | decl r d =>
      cases dst : scopeOf sc r d <;> simp [dst, receiver_iff]
    | prelude n _ => exact prelude_receiver n j ty
    | module _ | variant _ _ _ => simp [slotReceiver]
  · simp only [ite_eq_right nominal] at selected
    simp only [paramsAt, ite_eq_right nominal, functionParams, selected]
    cases target with
    | decl r d =>
      cases dst : scopeOf sc r d <;> simp [dst, receiver_iff]
    | prelude n _ =>
      cases sig : sc.l3.prelSig n <;> simp [sig, receiver_iff]
    | module _ | variant _ _ _ => simp [slotReceiver]

/-- Read the collector's actual receiving header, even if the
independent description of the receiving declaration is not needed. -/
theorem ConstApplication.callReceiver
    (app : ConstApplication sc root head pt s .callable q items)
    {a : ConstSlot} (mem : a ∈ sc.d.constSlots sc) (hr : a.root = root) (hh : a.head = head) :
    a.receiver = slotReceiver (functionParams sc (fnArgUse q pt s)) a.position := by
  obtain ⟨_, _, hs⟩ := app_mem.mp ((application_mem app hr hh).mp mem)
  exact (step_fields hs).2.2.2.2

private theorem slot_receiver (app : ConstApplication sc root head pt s dom q items)
    (agree : ConstHeadAgrees sc pt s dom q) {a : ConstSlot} (mem : a ∈ sc.d.constSlots sc)
    (hr : a.root = root) (hh : a.head = head) (ty : Ty) :
    a.receiver = some ty ↔ ReceivesConst sc dom q a.position ty := by
  obtain ⟨_, _, hs⟩ := app_mem.mp ((application_mem app hr hh).mp mem)
  rw [(step_fields hs).2.2.2.2]
  exact header_receiver agree _ _

end Applications

/-! ## Inverting a complete expansion -/

section Expansion

variable {sc : NameScope} {pt : Point} {s : Site} {items : List TyW}
  {it : TyW} {xs : List Argument}

-- A binding's expansion uses its argument span. SuppliesConst.binding
-- follows the same list at the declaration span, including earlier
-- siblings read by SuppliesConst.later.
theorem elabTy_at_site {ty : Ty} (ok : elabTy sc pt s it = .ok ty) (t : Site) :
    elabTy sc pt t it = .ok ty := by
  have same := PartTypes.type_site lookupByRoleOnly sc pt s t it
  rw [ok] at same
  cases h : elabTy sc pt t it <;> rw [h] at same <;> cases same
  rfl

theorem expansion_at (e : Expands sc pt s items xs) (t : Site) :
    Expands sc pt t items xs := by
  induction e with
  | nil => exact .nil _ _ _
  | append _ _ _ _ _ _ _ _ _ ih more => exact .append _ _ _ _ _ _ _ ih more
  | const _ _ _ _ _ ok => exact .const _ _ _ _ _ (elabConst_at_site ok t)
  | atom sc pt s w ty a plain read ne part =>
    refine .atom _ _ _ _ _ _ ?_ (elabTy_at_site read t) ne part
    intro q k ts head
    rw [group_site, ← group_site sc pt s]
    exact plain q k ts head
  | nominal sc pt s q n rest _ _ _ _ _ plain take read _ ih =>
    rw [group_site] at plain
    exact .nominal _ _ _ _ _ _ _ _ _ _ _ ((group_site _ _ _ _).trans plain) take (elabTy_at_site read t) ih
  | formal _ _ _ _ _ _ _ _ take found => exact .formal _ _ _ _ _ _ _ _ take found
  | function _ _ _ _ _ _ _ _ _ _ found ref valid take _ ih =>
    exact .function _ _ _ _ _ _ _ _ _ _ found ref valid take ih
  | boundMember _ _ _ _ _ _ _ _ _ _ found src _ selected kind ih =>
    exact .boundMember _ _ _ _ _ _ _ _ _ _ found src ih selected kind
  | binding _ _ _ _ _ _ _ _ _ _ _ _ group scope target dst nested kinds members entries _ _ =>
    rw [group_site] at group
    exact .binding _ _ _ _ _ _ _ _ _ _ _ _ ((group_site _ _ _ _).trans group)
      scope target dst nested kinds members entries
  | group _ _ _ _ _ _ _ _ _ _ _ group take found =>
    rw [group_site] at group
    exact .group _ _ _ _ _ _ _ _ _ _ _ ((group_site _ _ _ _).trans group) take found

private theorem split_expansion (e : Expands sc pt s (it :: items) xs) :
    ∃ ys zs, Expands sc pt s [it] ys ∧ Expands sc pt s items zs ∧ xs = ys ++ zs := by
  cases items with
  | nil => exact ⟨xs, [], e, .nil _ _ _, (List.append_nil _).symm⟩
  | cons x rest =>
    cases e with
    | append =>
      rename_i first more
      exact ⟨_, _, first, more, rfl⟩

private def Ordinary (sc : NameScope) (pt : Point) (it : TyW) : Prop :=
  ∀ q k ts, it = WTok.name q k :: ts → groupTarget sc pt default q = none

-- The atom rule reads a type. Even a successful const elaboration
-- produces a const argument in the list, never a type.
private theorem atom_not_const {ty : Ty} (read : elabTy sc pt s it = .ok ty) :
    ∀ c, it ≠ [WTok.const c] := by
  rintro c rfl
  have arg : shapeArgs sc pt s false 1 [.const c] = .ok ([.ty ty], []) := by
    unfold elabTy at read
    split at read <;> cases read
    assumption
  simp only [shapeArgs, List.length_cons, shapeItems] at arg
  split at arg <;> cases arg

-- Strip any trailing uses of append with an empty list. Retain just
-- the evidence needed to identify positions, including the binding's
-- two sublists in their original scopes.
private inductive Single (sc : NameScope) (pt : Point) (s : Site) : TyW → List Argument → Prop where
  | direct {c a} : elabConst sc pt s c = .ok a → Single sc pt s [.const c] [.constant a]
  | other {w a} : Ordinary sc pt w → (∀ c, w ≠ [.const c]) →
      (∀ c, a ≠ .constant c) → Single sc pt s w [a]
  | group {q n} {rest : TyW} {args r d gi g} :
      groupTarget sc pt default q = some (.iface r d) →
      takeItems (rest.length + 1) n rest = some (args, []) →
      introductionOf sc r args = some (gi, g) →
      Single sc pt s (.name q n :: rest) (forwards sc gi g)
  | binding {q r b src target args dst ys zs} :
      groupTarget sc pt default q = some (.binding r b) →
      scopeOf sc r b = some src → b.bindsTo = some (target, args) →
      BindingTarget src target dst →
      Expands src none (b.sitesAt 0 0 b.site).argument args ys →
      ys.map (some ·.kind) = interfacePositions dst.d →
      Expands src none b.site (b.entries.map entryItem) zs →
      Single sc pt s [.name q 0] (ys ++ zs)

private theorem single_of (e : Expands sc pt s items xs) :
    ∀ it, items = [it] → Single sc pt s it xs := by
  induction e with
  | nil => intro _ h; contradiction
  | append _ _ _ _ _ _ _ _ tail ih _ =>
    intro it eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    cases tail
    rw [List.append_nil]
    exact ih _ rfl
  | const _ _ _ _ _ ok => rintro _ ⟨⟩; exact .direct ok
  | atom sc pt s w ty a plain read _ part =>
    rintro _ ⟨⟩
    refine .other ?_ (atom_not_const read) ?_
    · intro q k ts head
      rw [← group_site sc pt s]
      exact plain q k ts head
    · rintro c rfl
      cases part
  | nominal sc pt s q n rest _ _ _ _ _ plain _ _ _ _ =>
    rintro _ ⟨⟩
    rw [group_site] at plain
    refine .other ?_ (by intro _ h; cases h) (by intro _ h; cases h)
    rintro _ _ _ ⟨⟩
    exact plain
  | formal | function =>
    rintro _ ⟨⟩
    exact .other (by intro _ _ _ h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h)
  | boundMember _ _ _ _ _ _ _ _ _ _ _ _ _ _ kind _ =>
    rintro _ ⟨⟩
    refine .other (by intro _ _ _ h; cases h) (by intro _ h; cases h) ?_
    rintro c rfl
    cases kind
  | binding _ _ _ _ _ _ _ _ _ _ _ _ group scope target dst nested kinds _ entries _ _ =>
    rintro _ ⟨⟩
    rw [group_site] at group
    exact .binding group scope target dst nested kinds entries
  | group _ _ _ _ _ _ _ _ _ _ _ group take found =>
    rintro _ ⟨⟩
    rw [group_site] at group
    exact .group group take found

/-- The suffix contributed by a binding is in entry order. Recover the
selected entry at its own site, even if two entries expand identically. -/
theorem entryCorrespondence {es : List Modules.BindEntry}
    (e : Expands sc pt s (es.map entryItem) xs) :
    xs.length = es.length ∧ (∀ c, Argument.constant c ∉ xs) ∧
    ∀ (i : Nat) a, xs[i]? = some a →
      ∃ entry, es[i]? = some entry ∧ EntryIntact entry ∧
        Expands sc pt entry.site [entryItem entry] [a] := by
  induction es generalizing xs with
  | nil => cases e; simp
  | cons entry es ih =>
    obtain ⟨ys, zs, first, more, rfl⟩ := split_expansion e
    obtain ⟨width, tail, indexed⟩ := ih more
    have ok := first.entryIntact
    have raw := first
    rw [entryItem, ite_eq_left ok, entryStream] at raw
    cases single_of raw _ rfl with
    | other _ _ ne =>
      refine ⟨congrArg Nat.succ width, fun c h => ?_, ?_⟩
      · exact (List.mem_cons.mp h).elim (fun eq => ne c eq.symm) (tail c)
      · rintro (_ | i) a ha
        · cases ha
          exact ⟨entry, rfl, ok, expansion_at first entry.site⟩
        · exact indexed i a ha

private theorem entry_positions {es : List Modules.BindEntry}
    (e : Expands sc pt s (es.map entryItem) xs) :
    xs.length = es.length ∧ ∀ c, Argument.constant c ∉ xs :=
  ⟨(entryCorrespondence e).1, (entryCorrespondence e).2.1⟩

/-! ## Widths of interface applications and binding entries -/

private theorem scope_decl {r : Modules.DeclRef} {d : DeclView} {src : NameScope}
    (read : scopeOf sc r d = some src) : src.d = d := by
  obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp read
  rfl

private theorem flat_width {α β : Type} {f : α → List β} {ys : List α}
    (one : ∀ y ∈ ys, (f y).length = 1) : (ys.flatMap f).length = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append, one y List.mem_cons_self,
      ih (fun a h => one a (List.mem_cons_of_mem _ h)), List.length_cons, Nat.add_comm]

private theorem interface_width (dst : NameScope) (d : DeclView)
    (kinds : xs.map (some ·.kind) = interfacePositions d) :
    (expandParams dst d.header.generics).length = xs.length := by
  have len := congrArg List.length kinds
  simp only [interfacePositions, List.length_map] at len
  have filled : none ∉ interfacePositions d := by rw [← kinds]; simp
  unfold expandParams
  rw [flat_width]
  · simp [indexed, len]
  · rintro ⟨j, g⟩ mem
    have hg : g ∈ d.header.generics := List.mem_iff_getElem?.mpr ⟨j, indexed_iff.mp mem⟩
    have ne : g.kind ≠ "interface" := by
      intro eq
      apply filled
      exact List.mem_map.mpr ⟨g, hg, by simp [eq]⟩
    simp only [beq_iff_eq, ne, ↓reduceIte]
    split <;> (try split) <;> rfl

private def InterfaceAgrees (src : NameScope) (target : Modules.Path) : Prop :=
  ∃ ir iface cls, groupTarget src none default target = some (.iface ir iface) ∧
    lookup src (constNominalUse target none) = .ok (.target (.decl ir iface) cls)

private theorem binding_width {src dst : NameScope} {target : Modules.Path}
    (agree : InterfaceAgrees src target) (selected : BindingTarget src target dst)
    (kinds : xs.map (some ·.kind) = interfacePositions dst.d) :
    (nominalParams src target none).length = xs.length := by
  obtain ⟨ir, iface, cls, group, found⟩ := agree
  obtain ⟨r, d, chosen, scope⟩ := selected
  rw [group_site, group] at chosen
  cases chosen
  rw [scope_decl scope] at kinds
  unfold constNominalUse at found
  simp only [nominalParams, found, scope]
  exact interface_width _ _ kinds

-- A valid introduction recognizes only single-token binders. Thus
-- flattening the arguments in SuppliesConst.forward loses no boundaries.
private theorem intro_tokens {r : Modules.DeclRef} {gi : Nat} {g : Modules.Generic}
    (found : introductionOf sc r items = some (gi, g)) :
    takeItems (items.flatten.length + 1) items.length items.flatten = some (items, []) := by
  have eq : g.binders.map some = items.map itemName := by
    unfold introductionOf at found
    simpa using List.find?_some found
  have names : ∀ it ∈ items, ∃ n, itemName it = some n := by
    intro w mem
    have seen : itemName w ∈ g.binders.map some := eq.symm ▸ List.mem_map_of_mem mem
    obtain ⟨n, _, h⟩ := List.mem_map.mp seen
    exact ⟨n, h.symm⟩
  clear eq found
  induction items with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun w hw => names w (List.mem_cons_of_mem _ hw))
    obtain ⟨n, hx⟩ := names x List.mem_cons_self
    unfold itemName at hx
    split at hx <;> try contradiction
    all_goals
      simp only [List.flatten_cons, List.singleton_append, List.length_cons, takeItems, tail,
        List.flatten_nil]

private theorem forwarded_width (sc : NameScope) (gi : Nat) (g : Modules.Generic) :
    (forwardedArgs sc gi g).length = (forwards sc gi g).length ∧
      g.binders.length ≤ (forwards sc gi g).length := by
  simp only [forwardedArgs, forwards, List.length_append, List.length_map]
  refine ⟨congrArg (g.binders.length + ·) ?_, Nat.le_add_right _ _⟩
  generalize indexed (fnBinders sc) = fs
  induction fs with
  | nil => rfl
  | cons x fs ih =>
    obtain ⟨j, n⟩ := x
    by_cases h : n.startsWith s!"#{gi}." = true
    · simp only [List.filterMap_cons, ite_eq_left h, List.length_cons, ih]
    · simp only [List.filterMap_cons, ite_eq_right h, ih]

-- Width is needed for *any* derivation used by SuppliesConst.later.
-- Only a binding needs an additional hypothesis about its header.
private def BindingHeaders (sc : NameScope) (pt : Point) (it : TyW) : Prop :=
  ∀ q r b src target args, it = [WTok.name q 0] →
    groupTarget sc pt default q = some (.binding r b) →
    scopeOf sc r b = some src → b.bindsTo = some (target, args) → InterfaceAgrees src target

private theorem head_headers {ds : List FullArguments.Key}
    (inputs : ConstSourceInputs sc pt ds (it :: items)) : BindingHeaders sc pt it := by
  cases inputs with
  | ordinary plain _ =>
    rintro q r b src target args rfl group _ _
    rw [plain q 0 [] rfl] at group
    contradiction
  | forward group _ _ _ _ =>
    intro q r b src target args eq chosen _ _
    have heads := (List.cons.inj eq).1
    injection heads with same _
    subst q
    rw [group] at chosen
    cases chosen
  | binding group scope target agree _ _ _ =>
    intro q r b src t args eq chosen read written
    have heads := (List.cons.inj eq).1
    injection heads with same
    subst q
    rw [group] at chosen
    cases chosen
    rw [scope] at read
    cases read
    rw [target] at written
    cases written
    exact agree

private theorem ordinary_steps (plain : Ordinary sc pt it)
    (notConst : ∀ c, it ≠ [WTok.const c]) (tok : Nat) :
    constItemSteps sc pt tok it = [.other] := by
  cases it with
  | nil => rfl
  | cons t ts =>
    cases t with
    | name q k => simp only [constItemSteps, plain q k ts rfl]
    | const c =>
      cases ts with
      | nil => exact (notConst c rfl).elim
      | cons => rfl
    | _ => rfl

private theorem item_width (headers : BindingHeaders sc pt it)
    (e : Expands sc pt s [it] xs) (tok : Nat) :
    (constItemSteps sc pt tok it).length = xs.length := by
  cases single_of e _ rfl with
  | direct => rfl
  | other plain ne _ => simp [ordinary_steps plain ne]
  | @group q n rest args r d gi g group take found =>
    have names : g.binders.map some = args.map itemName := by
      unfold introductionOf at found
      simpa using List.find?_some found
    have len := congrArg List.length names
    simp only [List.length_map] at len
    obtain ⟨width, le⟩ := forwarded_width sc gi g
    simp only [constItemSteps, group, take, found, List.length_append, List.length_map,
      List.length_replicate, width]
    rw [show (indexed args).length = args.length by simp [indexed]]
    omega
  | binding group scope target selected _ kinds entries =>
    have agree := headers _ _ _ _ _ _ rfl group scope target
    have width := binding_width agree selected kinds
    have len := (entry_positions entries).1
    simp only [constItemSteps, group, scope, target, List.length_append, List.length_map,
      List.length_range, List.length_replicate, width, len]

/-! ## Following one position

A trace only records what the step reads. The receiving header and
the diagnostic sites enter later, at the application. -/

private structure Writer where
  source : NameScope
  point : Point
  origin : Nat × Nat
  value : Modules.ConstW

private def writer (a : ConstSlot) : Writer := ⟨a.source, a.point, a.origin, a.value⟩

/-- A reading state: the remaining fuel and the keys of the binding
scopes the chain has already read. -/
private abbrev Reading := Nat × List FullArguments.Key

private inductive Trace (sc : NameScope) (pt : Point) (root : Nat) (fuel : Reading) (w : Writer) :
    Option ConstStep → Nat → Prop where
  | direct {tok c} : w.source = sc → w.point = pt → w.origin = (root, tok) → w.value = c →
      Trace sc pt root fuel w (some (.direct tok c)) tok
  | binding {tok src k inner} :
      bindingConstFrom fuel.1 fuel.2 src k = some (w.source, inner, w.value) →
      w.point = none → w.origin = (0, inner) →
      Trace sc pt root fuel w (some (.binding tok src k)) tok

variable {root tok j useTok : Nat} {fuel : Reading} {steps : List ConstStep} {w : Writer}

private theorem trace_bound (h : Trace sc pt root fuel w steps[j]? useTok) : j < steps.length := by
  by_cases bad : j < steps.length
  · exact bad
  rw [List.getElem?_eq_none (Nat.le_of_not_lt bad)] at h
  cases h

private def Covered (sc : NameScope) (pt : Point) (root : Nat) (fuel : Reading)
    (xs : List Argument) (steps : List ConstStep) : Prop :=
  ∀ (j : Nat) (c : CArg), xs[j]? = some (.constant c) →
    ∃ w useTok, Trace sc pt root fuel w steps[j]? useTok ∧
      ∀ site, elabConst w.source w.point site w.value = .ok c

private structure Positions (sc : NameScope) (pt : Point) (s : Site) (root tok : Nat) (fuel : Reading)
    (items : List TyW) (xs : List Argument) (steps : List ConstStep) : Prop where
  width : steps.length = xs.length
  source : ∀ a j u, SuppliesConst a sc pt s root tok items j u ↔
    Trace sc pt root fuel (writer a) steps[j]? u
  cover : Covered sc pt root fuel xs steps
  inverse : ∀ (w : Writer) (j u : Nat), Trace sc pt root fuel w steps[j]? u →
    ∃ c, xs[j]? = some (.constant c)

-- A source in the first item is independent of the remaining items.
-- Only later positions need a derivation of the earlier expansion.
private theorem supply_parts {a : ConstSlot}
    (supply : SuppliesConst a sc pt s root tok items j useTok) :
    ∀ it rest, items = it :: rest →
      (∀ tail, SuppliesConst a sc pt s root tok (it :: tail) j useTok) ∨
      ∃ ys k, Expands sc pt s [it] ys ∧ j = ys.length + k ∧
        SuppliesConst a sc pt s root (tok + it.length) rest k useTok := by
  induction supply with
  | direct _ _ _ _ _ _ src point origin =>
    rintro _ _ ⟨⟩
    exact .inl fun tail => .direct _ _ _ _ _ tail src point origin
  | later _ _ _ _ _ _ _ ys k _ earlier later _ =>
    rintro _ _ ⟨⟩
    exact .inr ⟨ys, k, earlier, rfl, later⟩
  | forward _ _ _ _ _ _ _ _ _ _ _ _ _ group found arg src point origin =>
    rintro _ _ ⟨⟩
    exact .inl fun tail => .forward _ _ _ _ _ _ _ _ _ _ _ _ tail group found arg src point origin
  | binding _ _ _ _ _ _ _ _ _ _ _ _ _ _ group scope args inner _ =>
    rintro _ _ ⟨⟩
    exact .inl fun tail => .binding _ _ _ _ _ _ _ _ _ _ _ tail _ _ group scope args inner

-- The first item's width is independent of which derivation later uses.
private theorem supplies_cons {a : ConstSlot} (headers : BindingHeaders sc pt it)
    (first : Expands sc pt s [it] xs) :
    SuppliesConst a sc pt s root tok (it :: items) j useTok ↔
      SuppliesConst a sc pt s root tok [it] j useTok ∨
      ∃ k, j = xs.length + k ∧ SuppliesConst a sc pt s root (tok + it.length) items k useTok := by
  constructor
  · intro supply
    rcases supply_parts supply it items rfl with head | ⟨ys, k, earlier, eq, later⟩
    · exact .inl (head [])
    · have width := (item_width headers earlier tok).symm.trans (item_width headers first tok)
      rw [width] at eq
      exact .inr ⟨k, eq, later⟩
  · rintro (single | ⟨k, rfl, rest⟩)
    · rcases supply_parts single it [] rfl with head | ⟨_, _, _, _, empty⟩
      · exact head items
      · cases empty
    · exact .later _ _ _ _ _ _ _ _ _ _ first rest

private theorem positions_cons {ys : List Argument}
    (headers : BindingHeaders sc pt it) (first : Expands sc pt s [it] xs)
    (one : Positions sc pt s root tok fuel [it] xs (constItemSteps sc pt tok it))
    (rest : Positions sc pt s root (tok + it.length) fuel items ys
      (constSteps sc pt (tok + it.length) items)) :
    Positions sc pt s root tok fuel (it :: items) (xs ++ ys) (constSteps sc pt tok (it :: items)) := by
  rw [steps_cons]
  refine ⟨by rw [List.length_append, List.length_append, one.width, rest.width], ?_, ?_, ?_⟩
  · intro a j u
    rw [supplies_cons headers first, one.source]
    by_cases lt : j < xs.length
    · rw [List.getElem?_append_left (by rwa [one.width])]
      exact ⟨fun h => h.elim id (fun ⟨_, eq, _⟩ => by omega), Or.inl⟩
    · rw [List.getElem?_append_right (by rw [one.width]; omega), one.width]
      constructor
      · rintro (early | ⟨k, eq, later⟩)
        · have bound := trace_bound early
          rw [one.width] at bound
          exact (lt bound).elim
        · rw [show j - xs.length = k by omega]
          exact (rest.source _ _ _).mp later
      · intro trace
        exact .inr ⟨j - xs.length, by omega, (rest.source _ _ _).mpr trace⟩
  · intro j c got
    by_cases lt : j < xs.length
    · rw [List.getElem?_append_left lt] at got
      rw [List.getElem?_append_left (by rwa [one.width])]
      exact one.cover j c got
    · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at got
      rw [List.getElem?_append_right (by rw [one.width]; omega), one.width]
      exact rest.cover _ _ got
  · intro w j u trace
    by_cases lt : j < xs.length
    · rw [List.getElem?_append_left (by rwa [one.width])] at trace
      rw [List.getElem?_append_left lt]
      exact one.inverse _ _ _ trace
    · rw [List.getElem?_append_right (by rw [one.width]; omega), one.width] at trace
      rw [List.getElem?_append_right (Nat.le_of_not_lt lt)]
      exact rest.inverse _ _ _ trace

private theorem before_members {n : Nat}
    (h : Trace sc pt root fuel w (steps ++ List.replicate n .other)[j]? useTok) :
    j < steps.length := by
  by_cases lt : j < steps.length
  · exact lt
  have bound := trace_bound h
  rw [List.length_append, List.length_replicate] at bound
  rw [List.getElem?_append_right (Nat.le_of_not_lt lt),
    List.getElem?_eq_getElem (by rw [List.length_replicate]; omega), List.getElem_replicate] at h
  cases h

private theorem forward_at {q : Modules.Path} {r : Modules.DeclRef} {d : DeclView}
    {gi : Nat} {g : Modules.Generic} {args : List TyW}
    (group : groupTarget sc pt default q = some (.iface r d))
    (found : introductionOf sc r args = some (gi, g)) (arg : args[j]? = some it) (tok : Nat) :
    (constItemSteps sc pt tok (.name q args.length :: args.flatten))[j]? =
      some (match (generalizing := false) it with
        | [.const c] => ConstStep.direct (tok + 1 + j) c
        | _ => .other) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp arg
  simp only [constItemSteps, group, intro_tokens found, found]
  rw [List.getElem?_append_left (by simpa [indexed] using lt),
    List.getElem?_eq_getElem (by simpa [indexed] using lt), List.getElem_map]
  unfold indexed
  rw [List.getElem_zip, List.getElem_range]
  rfl

-- Only the binding case of a singleton source can need a recursive
-- hypothesis. A successful introduction suffices to reconstruct its
-- argument boundaries, even before checking the kinds of the binders.
private def FollowBinding (sc : NameScope) (pt : Point) (root tok : Nat) (fuel : Reading) (it : TyW) : Prop :=
  ∀ q r b src target args a j inner, it = [WTok.name q 0] →
    groupTarget sc pt default q = some (.binding r b) →
    scopeOf sc r b = some src → b.bindsTo = some (target, args) →
    SuppliesConst a src none b.site 0 1 args j inner →
    Trace sc pt root fuel (writer a) (constItemSteps sc pt tok it)[j]? tok

private theorem trace_single {a : ConstSlot}
    (supply : SuppliesConst a sc pt s root tok items j useTok) :
    ∀ {it}, items = [it] → FollowBinding sc pt root tok fuel it →
    Trace sc pt root fuel (writer a) (constItemSteps sc pt tok it)[j]? useTok := by
  induction supply with
  | direct _ _ _ _ _ _ src point origin =>
    rintro _ ⟨⟩ _
    exact .direct src point origin rfl
  | later _ _ _ _ _ _ rest _ _ _ _ later _ =>
    intro it eq _
    have nil := (List.cons.inj eq).2
    subst rest
    cases later
  | forward _ _ _ _ _ _ _ _ _ _ _ _ _ group found arg src point origin =>
    rintro _ ⟨⟩ _
    rw [group_site] at group
    rw [forward_at group found arg]
    exact .direct src point origin rfl
  | binding _ _ _ _ _ _ _ _ _ _ _ _ _ _ group scope args inner _ =>
    rintro _ ⟨⟩ follow
    rw [group_site] at group
    exact follow _ _ _ _ _ _ _ _ _ rfl group scope args inner

private theorem ordinary_positions (plain : Ordinary sc pt it)
    (e : Expands sc pt s [it] xs) :
    Positions sc pt s root tok fuel [it] xs (constItemSteps sc pt tok it) := by
  have follow : FollowBinding sc pt root tok fuel it := by
    rintro q _ _ _ _ _ _ _ _ rfl group
    rw [plain q 0 [] rfl] at group
    cases group
  cases single_of e _ rfl with
  | @direct c arg read =>
    refine ⟨rfl, fun a j u => ⟨fun h => trace_single h rfl follow, ?_⟩, ?_, ?_⟩
    · intro h
      cases j with
      | zero =>
        change Trace _ _ _ _ _ (some (.direct tok c)) _ at h
        cases h with
        | direct src point origin value =>
          change a.value = c at value
          subst c
          exact .direct _ _ _ _ _ _ src point origin
      | succ j =>
        change Trace _ _ _ _ _ ([] : List ConstStep)[j]? _ at h
        simp only [List.getElem?_nil] at h
        cases h
    · intro j c' got
      cases j with
      | succ j => simp at got
      | zero =>
        cases got
        exact ⟨⟨sc, pt, (root, tok), c⟩, tok, .direct rfl rfl rfl rfl, (const_facts read).1⟩
    · intro w j u trace
      have lt : j < 1 := trace_bound trace
      obtain rfl : j = 0 := by omega
      exact ⟨arg, rfl⟩
  | @other item arg _ ne other =>
    refine ⟨by rw [ordinary_steps plain ne]; rfl, fun a j u => ⟨fun h => trace_single h rfl follow, ?_⟩, ?_, ?_⟩
    · intro h
      rw [ordinary_steps plain ne] at h
      cases j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil] at h <;> cases h
    · intro j c got
      have mem : Argument.constant c ∈ [arg] := List.mem_iff_getElem?.mpr ⟨j, got⟩
      exact (other c (List.mem_singleton.mp mem).symm).elim
    · intro w j u trace
      rw [ordinary_steps plain ne] at trace
      cases j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil] at trace <;> cases trace
  | group group _ _ | binding group _ _ _ _ _ _ =>
    rw [plain _ _ _ rfl] at group
    cases group

/-! ## Forwarded binders -/

private theorem forwarded_list {q : Modules.Path} {r : Modules.DeclRef} {d : DeclView}
    {gi : Nat} {g : Modules.Generic} {args : List TyW}
    (group : groupTarget sc pt default q = some (.iface r d))
    (found : introductionOf sc r args = some (gi, g))
    (e : Expands sc pt s [.name q args.length :: args.flatten] xs) :
    xs = forwards sc gi g := by
  generalize eq : WTok.name q args.length :: args.flatten = item at e
  cases single_of e _ rfl with
  | direct => cases eq
  | other plain _ _ =>
    rw [plain _ _ _ eq.symm] at group
    cases group
  | group chosen take selected =>
    cases eq
    rw [group] at chosen
    cases chosen
    rw [intro_tokens found] at take
    cases take
    rw [found] at selected
    cases selected
    rfl
  | binding chosen _ _ _ _ _ _ =>
    have heads := (List.cons.inj eq).1
    injection heads with same _
    cases same
    rw [group] at chosen
    cases chosen

private theorem forwarded_const {gi : Nat} {g : Modules.Generic} {c : CArg}
    (got : (forwards sc gi g)[j]? = some (.constant c)) :
    ∃ n, g.binders[j]? = some n ∧ Modules.isTypeId n = false ∧
      c = .param (constParamIndex sc.d n) := by
  unfold forwards at got
  by_cases lt : j < g.binders.length
  · rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map,
      List.getElem?_eq_getElem lt, Option.map_some] at got
    refine ⟨_, List.getElem?_eq_getElem lt, ?_⟩
    cases h : Modules.isTypeId g.binders[j] <;> rw [h] at got <;> cases got
    exact ⟨rfl, rfl⟩
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt lt)] at got
    have mem := List.mem_iff_getElem?.mpr ⟨_, got⟩
    obtain ⟨⟨k, n⟩, _, bad⟩ := List.mem_filterMap.mp mem
    dsimp only at bad
    split at bad <;> cases bad

private theorem forward_positions {q : Modules.Path} {r : Modules.DeclRef} {d : DeclView}
    {gi : Nat} {g : Modules.Generic} {args : List TyW}
    (group : groupTarget sc pt default q = some (.iface r d))
    (found : introductionOf sc r args = some (gi, g))
    (written : args = g.binders.map binderItem) (names : ForwardedNames sc pt g)
    (e : Expands sc pt s [.name q args.length :: args.flatten] xs) :
    Positions sc pt s root tok fuel [.name q args.length :: args.flatten] xs
      (constItemSteps sc pt tok (.name q args.length :: args.flatten)) := by
  have noBinding : ∀ q' r' b', WTok.name q args.length :: args.flatten = [WTok.name q' 0] →
      groupTarget sc pt default q' ≠ some (.binding r' b') := by
    intro q' r' b' eq chosen
    have heads := (List.cons.inj eq).1
    injection heads with same _
    subst q'
    rw [group] at chosen
    cases chosen
  have follow : FollowBinding sc pt root tok fuel (.name q args.length :: args.flatten) := by
    intro q' r' b' _ _ _ _ _ _ eq chosen
    exact (noBinding q' r' b' eq chosen).elim
  have headers : BindingHeaders sc pt (.name q args.length :: args.flatten) := by
    intro q' r' b' _ _ _ eq chosen
    exact (noBinding q' r' b' eq chosen).elim
  refine ⟨item_width headers e tok, fun a j u => ⟨fun h => trace_single h rfl follow, ?_⟩, ?_, ?_⟩
  · intro h
    have lt : j < args.length := by
      simp only [constItemSteps, group, intro_tokens found, found] at h
      simpa [indexed] using before_members h
    obtain ⟨item, harg⟩ : ∃ item, args[j]? = some item := ⟨_, List.getElem?_eq_getElem lt⟩
    rw [forward_at group found harg] at h
    split at h
    · cases h with
      | direct src point origin value =>
        simp only [writer] at value
        rw [← value] at harg
        exact .forward _ _ _ _ _ _ _ _ _ _ _ _ _ ((group_site _ _ _ _).trans group)
          found harg src point origin
    · cases h
  · intro j c got
    rw [forwarded_list group found e] at got
    obtain ⟨n, index, kind, rfl⟩ := forwarded_const got
    obtain ⟨l, localName⟩ := names n (List.mem_iff_getElem?.mpr ⟨j, index⟩) kind
    have arg : args[j]? = some [.const { left := .name n }] := by
      simp only [written, List.getElem?_map, index, Option.map_some, binderItem, kind, Bool.false_eq_true,
        ↓reduceIte]
    rw [forward_at group found arg]
    refine ⟨⟨sc, pt, (root, tok + 1 + j), {left := .name n}⟩, tok + 1 + j,
      .direct rfl rfl rfl rfl, ?_⟩
    refine (const_facts (s := default) ?_).1
    simp only [elabConst, elabCTerm, localName]
    rfl

  · intro w j u trace
    have lt : j < args.length := by
      simp only [constItemSteps, group, intro_tokens found, found] at trace
      simpa [indexed] using before_members trace
    have bound : j < g.binders.length := by simpa [written] using lt
    rw [forwarded_list group found e, forwards, List.getElem?_append_left (by simpa using bound),
      List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some]
    have arg : args[j]? = some (binderItem g.binders[j]) := by
      rw [written, List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some]
    rw [forward_at group found arg] at trace
    cases kind : Modules.isTypeId g.binders[j] with
    | false => exact ⟨.param (constParamIndex sc.d g.binders[j]), rfl⟩
    | true =>
      simp only [binderItem, kind, ↓reduceIte] at trace
      cases trace

/-! ## Binding paths -/

-- The outer use has its own token. The origin and point are those
-- of the innermost writer, even when that writer forwards a binder.
private theorem binding_trace {src : NameScope} {target : Modules.Path} {args : List TyW}
    {n : Nat} {seen : List FullArguments.Key} (fresh : FullArguments.key src ∉ seen)
    (written : src.d.bindsTo = some (target, args)) :
    Trace sc pt root (n + 1, seen) w (some (.binding tok src j)) useTok ↔
      useTok = tok ∧ ∃ inner,
        Trace src none 0 (n, FullArguments.key src :: seen) w (constSteps src none 1 args)[j]? inner := by
  have step : bindingConstFrom (n + 1) seen src j =
      match (constSteps src none 1 args)[j]? with
      | some (.direct k c) => some (src, k, c)
      | some (.binding _ next k) => bindingConstFrom n (FullArguments.key src :: seen) next k
      | _ => none := by
    rw [bindingConstFrom, if_neg fresh, written]
    rfl
  generalize (constSteps src none 1 args)[j]? = next at step ⊢
  constructor
  · intro h
    cases h with
    | binding read point origin =>
      refine ⟨rfl, ?_⟩
      try dsimp only at read
      rw [step] at read
      cases next with
      | none => cases read
      | some part =>
        cases part with
        | other => cases read
        | binding => exact ⟨_, .binding read point origin⟩
        | direct =>
          simp only [Option.some.injEq, Prod.mk.injEq] at read
          obtain ⟨owner, atTok, value⟩ := read
          rw [← atTok] at origin
          exact ⟨_, .direct owner.symm point origin value.symm⟩
  · rintro ⟨eq, inner, h⟩
    rw [eq]
    cases h with
    | direct owner point origin value =>
      refine .binding ?_ point origin
      show bindingConstFrom (n + 1) seen src j = _
      rw [step, owner, value]
    | binding read point origin =>
      exact .binding (step.trans read) point origin

private theorem binding_list {q target : Modules.Path} {r : Modules.DeclRef} {b : DeclView}
    {src : NameScope} {args : List TyW}
    (group : groupTarget sc pt default q = some (.binding r b))
    (scope : scopeOf sc r b = some src) (written : b.bindsTo = some (target, args))
    (agree : InterfaceAgrees src target) (e : Expands sc pt s [[.name q 0]] xs) :
    ∃ ys zs, xs = ys ++ zs ∧ Expands src none b.site args ys ∧
      (nominalParams src target none).length = ys.length ∧
      zs.length = b.entries.length ∧ ∀ c, Argument.constant c ∉ zs := by
  cases single_of e _ rfl with
  | other plain _ _ =>
    rw [plain _ _ _ rfl] at group
    cases group
  | group chosen _ _ =>
    rw [group] at chosen
    cases chosen
  | binding chosen read supplied dst nested kinds entries =>
    rw [group] at chosen
    cases chosen
    rw [scope] at read
    cases read
    rw [written] at supplied
    cases supplied
    exact ⟨_, _, rfl, expansion_at nested _, binding_width agree dst kinds, entry_positions entries⟩

private theorem binding_at {q target : Modules.Path} {r : Modules.DeclRef} {b : DeclView}
    {src : NameScope} {args : List TyW}
    (group : groupTarget sc pt default q = some (.binding r b))
    (scope : scopeOf sc r b = some src) (written : b.bindsTo = some (target, args))
    (lt : j < (nominalParams src target none).length) (tok : Nat) :
    (constItemSteps sc pt tok [.name q 0])[j]? = some (.binding tok src j) := by
  simp only [constItemSteps, group, scope, written]
  rw [List.getElem?_append_left (by simpa using lt), List.getElem?_eq_getElem (by simpa using lt),
    List.getElem_map, List.getElem_range]

private theorem binding_positions {q target : Modules.Path} {r : Modules.DeclRef} {b : DeclView}
    {src : NameScope} {args : List TyW}
    (group : groupTarget sc pt default q = some (.binding r b))
    (scope : scopeOf sc r b = some src) (written : b.bindsTo = some (target, args))
    (agree : InterfaceAgrees src target) (e : Expands sc pt s [[.name q 0]] xs)
    {n : Nat} {seen : List FullArguments.Key} (fresh : FullArguments.key src ∉ seen)
    (inside : ∀ ys, Expands src none b.site args ys →
      Positions src none b.site 0 1 (n, FullArguments.key src :: seen) args ys (constSteps src none 1 args)) :
    Positions sc pt s root tok (n + 1, seen) [[.name q 0]] xs (constItemSteps sc pt tok [.name q 0]) := by
  obtain ⟨ys, zs, rfl, nested, width, len, members⟩ := binding_list group scope written agree e
  have body := inside ys nested
  have written' : src.d.bindsTo = some (target, args) := by rw [scope_decl scope, written]
  have follow : FollowBinding sc pt root tok (n + 1, seen) [.name q 0] := by
    intro q' r' b' src' target' args' a j inner eq chosen read supplied supply
    cases eq
    rw [group] at chosen
    cases chosen
    rw [scope] at read
    cases read
    rw [written] at supplied
    cases supplied
    have h := (body.source _ _ _).mp supply
    have lt := trace_bound h
    rw [body.width, ← width] at lt
    rw [binding_at group scope written lt]
    exact (binding_trace fresh written').mpr ⟨rfl, inner, h⟩
  refine ⟨?_, fun a j u => ⟨fun h => trace_single h rfl follow, ?_⟩, ?_, ?_⟩
  · simp only [constItemSteps, group, scope, written, List.length_append, List.length_map,
      List.length_range, List.length_replicate, width, len]
  · intro h
    have lt : j < (nominalParams src target none).length := by
      simp only [constItemSteps, group, scope, written] at h
      simpa using before_members h
    rw [binding_at group scope written lt] at h
    obtain ⟨eq, inner, trace⟩ := (binding_trace fresh written').mp h
    rw [eq]
    exact .binding _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((group_site _ _ _ _).trans group)
      scope written ((body.source _ _ _).mpr trace)
  · intro j c got
    by_cases lt : j < ys.length
    · rw [List.getElem?_append_left lt] at got
      obtain ⟨w, u, trace, ok⟩ := body.cover j c got
      rw [← width] at lt
      rw [binding_at group scope written lt]
      exact ⟨w, tok, (binding_trace fresh written').mpr ⟨rfl, u, trace⟩, ok⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at got
      exact (members c (List.mem_iff_getElem?.mpr ⟨_, got⟩)).elim
  · intro w j u trace
    have lt : j < (nominalParams src target none).length := by
      simp only [constItemSteps, group, scope, written] at trace
      simpa using before_members trace
    rw [binding_at group scope written lt] at trace
    obtain ⟨_, inner, nestedTrace⟩ := (binding_trace fresh written').mp trace
    rw [List.getElem?_append_left (by rwa [← width])]
    exact body.inverse w j inner nestedTrace

private theorem filter_shorter {ds : List FullArguments.Key} {k : FullArguments.Key} (mem : k ∈ ds) :
    (ds.filter (· ≠ k)).length < ds.length := by
  induction ds with
  | nil => cases mem
  | cons x xs ih =>
    by_cases h : x = k
    · subst h
      have drop : (x :: xs).filter (· ≠ x) = xs.filter (· ≠ x) := by simp [List.filter_cons]
      rw [drop, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have keep : (x :: xs).filter (· ≠ k) = x :: xs.filter (· ≠ k) := by simp [List.filter_cons, h]
      rcases List.mem_cons.mp mem with e | t
      · exact (h e.symm).elim
      · rw [keep, List.length_cons, List.length_cons]
        exact Nat.succ_lt_succ (ih t)

-- Induction on the written paths permits reuse in a sibling list.
-- Only the path through a binding consumes a declaration and a unit
-- of bindingConst's fuel. The keys the chain has read are no longer
-- among the declarations, so the chain never meets one again.
private theorem position_sources {ds : List FullArguments.Key} (inputs : ConstSourceInputs sc pt ds items) :
    ∀ {s xs root tok n} {seen : List FullArguments.Key}, ds.length ≤ n → (∀ k ∈ seen, k ∉ ds) →
      Expands sc pt s items xs →
      Positions sc pt s root tok (n, seen) items xs (constSteps sc pt tok items) := by
  induction inputs with
  | nil =>
    intro s xs root tok n seen _ _ e
    cases e
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro a j u
      change SuppliesConst _ _ _ _ _ _ [] _ _ ↔ Trace _ _ _ _ _ ([] : List ConstStep)[j]? _
      rw [List.getElem?_nil]
      constructor <;> intro h <;> cases h
    · intro j c got
      simp at got
    · intro w j u trace
      change Trace _ _ _ _ _ ([] : List ConstStep)[j]? _ at trace
      rw [List.getElem?_nil] at trace
      cases trace
  | ordinary plain tail ih =>
    intro s xs root tok n seen le apart e
    obtain ⟨ys, zs, first, more, rfl⟩ := split_expansion e
    exact positions_cons (head_headers (.ordinary plain tail)) first
      (ordinary_positions plain first) (ih le apart more)
  | forward group found written names tail ih =>
    intro s xs root tok n seen le apart e
    obtain ⟨ys, zs, first, more, rfl⟩ := split_expansion e
    exact positions_cons (head_headers (.forward group found written names tail)) first
      (forward_positions group found written names first) (ih le apart more)
  | @binding _ _ ds _ _ _ src _ _ _ group scope written agree present nested tail deep ih =>
    intro s xs root tok n seen le apart e
    obtain ⟨ys, zs, first, more, rfl⟩ := split_expansion e
    refine positions_cons (head_headers (.binding group scope written agree present nested tail))
      first ?_ (ih le apart more)
    have shorter := filter_shorter present
    have fresh : FullArguments.key src ∉ seen := fun mem => apart _ mem present
    cases n with
    | zero => omega
    | succ n =>
      apply binding_positions group scope written agree first fresh
      intro args expansion
      refine deep (by omega) ?_ expansion
      intro k mem inside
      have kept := List.mem_filter.mp inside
      rcases List.mem_cons.mp mem with eq | old
      · subst eq
        simp at kept
      · exact apart k old kept.1

/-- The ordinal counts every expanded argument. No receiving type or
successful evaluation of the supplied expression is needed. -/
theorem SuppliesConst.position {a : ConstSlot} {ds : List FullArguments.Key}
    (h : SuppliesConst a sc pt s root tok items j useTok)
    (inputs : ConstSourceInputs sc pt ds items) (e : Expands sc pt s items xs) :
    ∃ c, xs[j]? = some (.constant c) := by
  have pos := position_sources inputs (root := root) (tok := tok) (seen := [])
    (Nat.le_refl ds.length) (fun _ mem => by cases mem) e
  exact pos.inverse _ _ _ ((pos.source _ _ _).mp h)

/-! ## From positions to application slots -/

variable {head : Nat} {ps : List XParam} {dom : Modules.Domain} {q : Modules.Path}

private theorem step_of_trace {step : Option ConstStep}
    (h : Trace sc pt root (FullArguments.bound sc.p, []) w step useTok)
    (s : Site) (head j : Nat) (ps : List XParam) :
    ∃ st, step = some st ∧ stepSlot sc pt s root head ps j st =
      some ⟨root, head, j, useTok, sc.d.sitesAt root useTok s,
        w.source, w.origin, w.point, w.value, slotReceiver ps j⟩ := by
  cases h with
  | direct src point origin value =>
    refine ⟨_, rfl, ?_⟩
    simp only [stepSlot, src, origin, point, value]
  | binding read point origin =>
    refine ⟨_, rfl, ?_⟩
    try dsimp only at read
    simp only [stepSlot, bindingConst, read, Option.map_some, origin, point]

private theorem trace_of_step {step : ConstStep} {a : ConstSlot}
    (h : stepSlot sc pt s root head ps j step = some a) :
    Trace sc pt root (FullArguments.bound sc.p, []) (writer a) (some step) a.token := by
  cases step with
  | direct => cases h; exact .direct rfl rfl rfl rfl
  | binding =>
    simp only [stepSlot] at h
    obtain ⟨⟨owner, atTok, value⟩, read, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .binding read rfl rfl
  | other => cases h

private theorem sources_at (app : ConstApplication sc root head pt s dom q items)
    (pos : Positions sc pt s root (head + 1) (FullArguments.bound sc.p, []) items xs
      (constSteps sc pt (head + 1) items))
    (a : ConstSlot) (hr : a.root = root) (hh : a.head = head) :
    (SuppliesConst a sc pt s root (head + 1) items a.position a.token ∧
      a.sites = sc.d.sitesAt root a.token s ↔
      ∃ receiver, {a with receiver} ∈ sc.d.constSlots sc) := by
  rw [pos.source]
  constructor
  · rintro ⟨h, sites⟩
    obtain ⟨st, atPos, slot⟩ := step_of_trace h s head a.position (paramsAt sc pt s dom q)
    let receiver := slotReceiver (paramsAt sc pt s dom q) a.position
    refine ⟨receiver, (application_mem (a := {a with receiver}) app hr hh).mpr ?_⟩
    refine app_mem.mpr ⟨st, atPos, ?_⟩
    rw [slot, ← sites]
    simp only [writer, ← hr, ← hh, receiver]
  · rintro ⟨receiver, mem⟩
    obtain ⟨st, atPos, slot⟩ :=
      app_mem.mp ((application_mem (a := {a with receiver}) app hr hh).mp mem)
    change (constSteps sc pt (head + 1) items)[a.position]? = some st at atPos
    rw [atPos]
    exact ⟨trace_of_step (a := {a with receiver}) slot,
      (step_fields (a := {a with receiver}) slot).2.2.2.1⟩

/-- Both descriptions of a slot locate a constant, including a closed
one. Only the collected description needs the executable trace. -/
theorem ConstApplication.position {a : ConstSlot}
    (app : ConstApplication sc a.root a.head pt s dom q items)
    (origin : a ∈ sc.d.constSlots sc ∨ ∃ ty, WrittenConst sc a ty)
    (inputs : ConstSourceInputs sc pt (constDeclarations sc.p) items)
    (e : Expands sc pt s items xs) :
    ∃ c, xs[a.position]? = some (.constant c) := by
  rcases origin with mem | ⟨_, _, pt', s', dom', q', items', other, supply, _⟩
  · have pos := position_sources inputs (root := a.root) (tok := a.head + 1) (seen := [])
      (Nat.le_of_eq (FullArguments.key_count sc.p)) (fun _ mem => by cases mem) e
    have supply := ((sources_at app pos a rfl rfl).mpr ⟨a.receiver, mem⟩).1
    exact pos.inverse _ _ _ ((pos.source _ _ _).mp supply)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := application_unique app other
    exact supply.position inputs e

private theorem complete_application {errors : List Staged}
    (reports : ∀ a ∈ sc.d.constSlots sc, ∀ ty, a.receiver = some ty → WrittenReports a ty errors)
    (app : ConstApplication sc root head pt s dom q items)
    (inputs : ConstSourceInputs sc pt (constDeclarations sc.p) items)
    (e : Expands sc pt s items xs) :
    ConstExpansion sc errors root head pt s dom q items xs := by
  have pos := position_sources inputs (root := root) (tok := head + 1) (n := FullArguments.bound sc.p)
    (seen := []) (Nat.le_of_eq (FullArguments.key_count sc.p)) (fun _ mem => by cases mem) e
  have sources := sources_at app pos
  refine ⟨sources, ?_, ?_⟩
  · intro j c got
    obtain ⟨w, u, h, ok⟩ := pos.cover j c got
    obtain ⟨st, atPos, slot⟩ := step_of_trace h s head j (paramsAt sc pt s dom q)
    let a : ConstSlot := ⟨root, head, j, u, sc.d.sitesAt root u s,
      w.source, w.origin, w.point, w.value, slotReceiver (paramsAt sc pt s dom q) j⟩
    refine ⟨a, ?_, rfl, rfl, rfl, ok _⟩
    exact (application_mem (a := a) app rfl rfl).mpr (app_mem.mpr ⟨st, atPos, slot⟩)
  · intro agree a ty hr hh
    have typed : a ∈ sc.d.constSlots sc ∧ a.receiver = some ty ↔ WrittenConst sc a ty := by
      constructor
      · rintro ⟨mem, recv⟩
        have someSlot : ∃ receiver, {a with receiver} ∈ sc.d.constSlots sc := ⟨a.receiver, mem⟩
        obtain ⟨supply, sites⟩ := (sources a hr hh).mpr someSlot
        refine ⟨recv, pt, s, dom, q, items, ?_⟩
        rw [hr, hh]
        exact ⟨app, supply, sites, (slot_receiver app agree mem hr hh ty).mp recv⟩
      · rintro ⟨recv, pt', s', dom', q', items', other, supply, sites, receives⟩
        rw [hr, hh] at other supply
        rw [hr] at sites
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := application_unique app other
        obtain ⟨receiver, mem⟩ := (sources a hr hh).mp ⟨supply, sites⟩
        have chosen : receiver = some ty :=
          (slot_receiver app agree mem hr hh ty).mpr receives
        rw [chosen, ← recv] at mem
        exact ⟨mem, recv⟩
    refine ⟨typed, fun h => ?_⟩
    obtain ⟨mem, recv⟩ := typed.mpr h
    exact reports a mem ty recv

private theorem const_coverage {errors : List Staged}
    (incl : ∀ a ∈ sc.d.constSlots sc, ∀ bad ∈ a.faults, bad ∈ errors) :
    ConstCoverage sc errors := by
  have reports : ∀ a ∈ sc.d.constSlots sc, ∀ ty, a.receiver = some ty → WrittenReports a ty errors :=
    fun a mem _ recv => typed_reports (incl a mem) recv
  refine ⟨keys_unique sc, reports, ?_⟩
  intro root head pt s dom q items app
  exact ⟨written_tokens app, fun agree _ mem => slot_receiver app agree mem,
    fun inputs _ e => complete_application reports app inputs e⟩

end Expansion

end L3

/-- CONST-1 checks the argument in its writer's scope at the receiving
application. Its lookup and diagnostic guarantees also hold on partial
applications. -/
theorem constArgumentSources : ConstArgumentSources := by
  intro pr l3 p m _ f d hd
  let sc := NameScope.of pr l3 p m f d
  exact ⟨L3.lookup_reports hd, L3.written_root sc, L3.slot_reports hd,
    L3.const_coverage (sc := sc) (L3.slot_reports hd)⟩

end Kernel
