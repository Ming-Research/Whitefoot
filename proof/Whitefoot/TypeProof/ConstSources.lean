import Whitefoot.TypeProof.Sources

/-! # Sources and reports of CONST-1

Name resolution reads both operands of every const token. The semantic
check reads a slot, which keeps the scope of the writer and the site of
the application that receives the argument.
-/

namespace Kernel
namespace L3

open Modules (Program Params ModId FileId DeclView Site TyW WTok indexed)

private theorem indexed_iff {α : Type} {xs : List α} {i : Nat} {x : α} :
    (i, x) ∈ indexed xs ↔ xs[i]? = some x := by
  unfold indexed
  constructor
  · intro h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hj
    have bound : j < xs.length := by simpa using lt
    rw [List.getElem_zip, List.getElem_range] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact List.getElem?_eq_getElem bound
  · intro h
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
    have bound : i < ((List.range xs.length).zip xs).length := by simpa using lt
    simpa [List.getElem_zip] using List.getElem_mem bound

/-! ## Module reports -/

-- Both lists survive the filtering of coarser diagnostics in argumentReports.
private theorem module_report {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) {bad : Staged}
    (h : let sc := NameScope.of pr l3 p m f d
         bad ∈ constResolution sc ∨ bad ∈ (d.constSlots sc).flatMap ConstSlot.faults) :
    bad ∈ moduleStaged pr l3 p m := by
  let sc := NameScope.of pr l3 p m f d
  let inv := Inventory.ofProgram pr l3 p
  unfold moduleStaged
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

private theorem lookup_reports {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) :
    ConstLookups (NameScope.of pr l3 p m f d) (moduleStaged pr l3 p m) := by
  simp only [ConstLookups]
  intro root tok pt w s c hw hc
  intro n site operand miss failed
  obtain ⟨r, hr⟩ := name_failure failed
  refine ⟨r, hr, module_report hd (.inl ?_)⟩
  refine List.mem_flatMap.mpr ⟨(root, pt, w, s), indexed_iff.mpr hw, ?_⟩
  refine List.mem_flatMap.mpr ⟨(tok, .const c), indexed_iff.mpr hc, ?_⟩
  refine List.mem_flatMap.mpr ⟨constNameUse n pt site, ?_, ?_⟩
  · change constNameUse n pt site ∈ constUses c pt (d.sitesAt root tok s)
    unfold constUses
    rcases operand with ⟨left, rfl⟩ | ⟨op, mode, right, rfl⟩
    · apply List.mem_append_left
      simp [left, NameScope.of]
    · apply List.mem_append_right
      simp [right, NameScope.of]
  · simp [lookupFault, failed, hr]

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

private theorem header_root {d : DeclView} {x : ConstRoot} (h : x ∈ d.constHeader) : Rooted d x :=
  whole (by simp only [Modules.DeclView.constRoots, List.mem_append, h, true_or])

private theorem argument_root {d : DeclView} {pt : Point} {s : Site} {xs : List TyW}
    (head : Nat → WTok) {w : TyW} (hw : w ∈ xs) (h : appRoot pt s head xs ∈ d.constRoots) :
    Rooted d (pt, w, s) := by
  intro c hc
  refine ⟨head xs.length :: xs.flatten, s, h, List.mem_cons_of_mem _ ?_⟩
  exact List.mem_flatten.mpr ⟨w, hw, hc⟩

private theorem entry_root {d : DeclView} {e : Modules.BindEntry} (he : e ∈ d.entries) :
    appRoot none e.site (WTok.fnArg e.fn) e.targs ∈ d.constRoots := by
  simp only [Modules.DeclView.constRoots, List.mem_append]
  exact .inl (.inl (.inr (List.mem_map.mpr ⟨e, he, rfl⟩)))

private theorem call_item {d : DeclView} {i : Nat} {c : Modules.CallW} (h : (i, c) ∈ d.writtenCalls)
    {w : TyW} (hw : w ∈ c.bare ++ c.targs) : Rooted d (some i, w, c.site) := by
  have nonempty {xs : List TyW} (mem : w ∈ xs) : xs.isEmpty = false := by
    cases xs with
    | nil => contradiction
    | cons => rfl
  rcases List.mem_append.mp hw with bare | targs
  · apply argument_root (WTok.name c.callee) bare
    simp only [Modules.DeclView.constRoots, List.mem_append]
    refine .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), h, ?_⟩)))))
    apply List.mem_append_right
    simp [nonempty bare]
  · apply argument_root (WTok.fnArg c.callee) targs
    simp only [Modules.DeclView.constRoots, List.mem_append]
    refine .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), h, ?_⟩)))))
    apply List.mem_append_left
    simp [nonempty targs]

private theorem written_type {d : DeclView} {x : ConstRoot} (h : x ∈ d.writtenTypes) : Rooted d x := by
  simp only [Modules.DeclView.writtenTypes, List.mem_append] at h
  rcases h with ((((param | gen) | field) | constTy) | stmt) | call
  · apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append, param, true_or, or_true]
  · apply whole
    simp only [Modules.DeclView.constRoots, List.mem_append, gen, true_or, or_true]
  · apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append, field, true_or, or_true]
  · apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append, constTy, or_true]
  · obtain ⟨⟨i, t⟩, ht, mem⟩ := List.mem_flatMap.mp stmt
    rcases List.mem_append.mp mem with lit | destr
    · apply whole
      simp only [Modules.DeclView.constRoots, List.mem_append]
      exact .inr (List.mem_flatMap.mpr ⟨(i, t), ht, lit⟩)
    · dsimp only at destr
      split at destr
      · rename_i q args _ _ _ _ kind
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp destr
        apply argument_root (WTok.name q) hw
        simp only [Modules.DeclView.constRoots, List.mem_append]
        refine .inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, t), ht, ?_⟩))))
        simp [kind]
      · contradiction
  · obtain ⟨⟨i, c⟩, hc, mem⟩ := List.mem_flatMap.mp call
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    exact call_item hc hw

private theorem raw_item {d : DeclView} {x : ConstRoot} (h : x ∈ rawItems d) : Rooted d x := by
  simp only [rawItems, List.mem_append] at h
  rcases h with ((((types | formal) | member) | entry) | binding) | init
  · exact written_type types
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp formal
    obtain ⟨sig, hs, mem⟩ := List.mem_flatMap.mp hw
    obtain ⟨arg, ha, rfl⟩ := List.mem_map.mp mem
    apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append]
    exact .inl (.inl (.inl (.inr
      (List.mem_flatMap.mpr ⟨sig, hs, List.mem_map.mpr ⟨arg, ha, rfl⟩⟩))))
  · obtain ⟨mem, hm, item⟩ := List.mem_flatMap.mp member
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp item
    obtain ⟨arg, ha, rfl⟩ := List.mem_map.mp hw
    apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append]
    exact .inl (.inl (.inr
      (List.mem_flatMap.mpr ⟨mem, hm, List.mem_map.mpr ⟨arg, ha, rfl⟩⟩)))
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
        simp [Modules.DeclView.constHeader, hb]
      simp only [Modules.DeclView.constRoots, List.mem_append, hdr, true_or]
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp init
    apply whole
    simp only [Modules.DeclView.constRoots, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨c, hc, rfl⟩))))))

private theorem written_root (sc : NameScope) (pt : Point) (s : Site) (w : TyW)
    (hw : WrittenItem sc pt s w) : Rooted sc.d (pt, w, s) := by
  rcases hw with raw | ⟨rfl, e, he, rfl, rfl⟩
  · exact raw_item raw
  · exact whole (entry_root he)

end L3
end Kernel
