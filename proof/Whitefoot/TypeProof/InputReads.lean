import Whitefoot.TypeProof.InputTyping
import Whitefoot.TypeProof.InputRecords

/-! # What typing reads of a retained declaration's two scopes (#1560)

The fields of `InputTyping.Reads` that follow from the premises one by
one: signatures from the written types of `Expansions`, operation results
from `Operations`, and the identities in `key` from TYPE-6. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)
open InputInventory (Known)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## Written types -/

theorem formalMem {d : DeclView} {g : Modules.Generic} {s : Modules.FnSigW} {x : Modules.Param}
    (hg : g ∈ d.header.generics) (hs : g.fnSig = some s) (hx : x ∈ s.params ++ s.results) :
    (none, x.ty, d.site) ∈ rawItems d := by
  simp only [rawItems, nonInitializerItems]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_map.mpr ⟨x.ty, ?_, rfl⟩
  refine List.mem_flatMap.mpr ⟨s, List.mem_filterMap.mpr ⟨g, hg, hs⟩, ?_⟩
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem memberMem {d : DeclView} {mem : Modules.MemberView} {x : Modules.Param}
    (hm : mem ∈ d.members) (hx : x ∈ mem.sig.params ++ mem.sig.results) :
    (none, x.ty, mem.site) ∈ rawItems d := by
  simp only [rawItems, nonInitializerItems]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨mem, hm, ?_⟩
  exact List.mem_map.mpr ⟨x.ty, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩

/-- A parameter written at a raw item has one mode in the two scopes. -/
theorem paramAt (E : Expansions pr l3 p m) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) {x : Modules.Param} {s : Modules.Site}
    (mem : (none, x.ty, s) ∈ rawItems d) :
    paramMT (NameScope.of pr l3 (read p m).program n f d) x = paramMT (NameScope.of pr l3 p n f d) x := by
  simp only [paramMT, bang_eq ((E.scopes n f d h).2.2.1 none x.ty s mem)]

/-! ## Operation results -/

/-- An operation's result names only nominals its arguments name. -/
theorem opsKnown (O : Operations l3) {op : String} {ts us : List Ty} {t : Ty}
    (get : l3.readResult op ts us = some t) (args : ∀ u ∈ ts ++ us, Known (key p m) u) :
    Known (key p m) t := by
  intro id hid
  cases id with
  | program n k =>
    obtain ⟨x, hx, e⟩ := List.mem_map.mp ((O.origin op ts us t get).2 n k hid)
    obtain ⟨u, hu, hxu⟩ := InputInventory.namedInList_mem.mp hx
    have k' := args u hu x.1 (List.mem_map.mpr ⟨x, hxu, rfl⟩)
    rwa [e] at k'
  | _ => trivial

/-! ## Identities in `key` -/

theorem inventory_of_nominal {n : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ moduleDecls p n) (kind : d.kind = .struct ∨ d.kind = .enum) :
    (f, d) ∈ Modules.inventory p n := by
  have notFn : (d.kind != .func) = true := by rcases kind with k | k <;> rw [k] <;> decide
  simp only [Modules.inventory]
  refine List.mem_filter.mpr ⟨h, ?_⟩
  simp [notFn]

theorem interface_inventory {n : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ interfaceDecls p n) : (f, d) ∈ Modules.inventory p n :=
  (List.mem_filter.mp h).1

/-- A nominal another module declares has its identity in `key` when that
module's interface declares a type name of its spelling: TYPE-6 leaves no
other declaration of that spelling and domain in the module. -/
theorem foundKey {u : Modules.BoundUnit} (C : Checked pr l3 p u) (L : Lookups pr l3 p m)
    {n : ModId} {name : String} {g : FileId} {d : DeclView}
    (hn : n ∈ (read p m).interfaces) (hd : (g, d) ∈ interfaceDecls p n)
    (named : d.name = name) (dom : d.kind.domain = .typeName) :
    key p m (.program n name) := by
  refine Or.inr ⟨hn, fun f' d' hf' same kind => ?_⟩
  have unit := (L.selected n hn).2
  have mine := inventory_of_nominal hf' kind
  have theirs := interface_inventory hd
  have e : (f', d') = (g, d) := inventoryUnique C unit mine theirs (by
    have k' : d'.kind.domain = .typeName := by rcases kind with k | k <;> simp [k, Modules.DeclKind.domain]
    simp [Names.key, k', dom, same, named])
  rw [e]
  exact hd

end Kernel.L3.ModuleInput
