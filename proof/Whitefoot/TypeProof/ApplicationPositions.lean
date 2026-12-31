module

public import Whitefoot.TypeProof.ConstSources
public import Whitefoot.TypeProof.SelectedItems
public import Whitefoot.TypeProof.SelectedNames

/-! # Written positions along an application

Keep the declaring record when crossing a binding. Its application
and its entries each have their own root, while an argument inside
either one keeps that root and advances through the prefix stream.
-/

@[expose] public section


namespace Kernel.L3.ApplicationReports

open Modules (Site TyW WTok DeclView DeclRef BindEntry)
open Selection (InUnit)

variable {sc src : NameScope} {o : ArgumentPosition} {s : Site} {r : DeclRef}
  {b : DeclView} {q : Modules.Path} {w : TyW} {ws : List TyW}

structure InRecord (sc : NameScope) : Prop where
  selected : ∃ u, InUnit u sc
  original : sc = NameScope.of sc.pr sc.l3 sc.p sc.m sc.f sc.d

theorem inRecord {pr l3 p m f d} (hm : m ∈ Modules.Program.unitModules p)
    (hd : (f, d) ∈ moduleDecls p m) : InRecord (NameScope.of pr l3 p m f d) := by
  cases hu : Modules.boundUnit p with
  | reject | input => simp [Modules.Program.unitModules, hu] at hm
  | ok u =>
    simp only [Modules.Program.unitModules, hu] at hm
    obtain ⟨g, hg, hmap⟩ := List.mem_flatMap.mp hd
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp hmap
    cases eq
    exact ⟨⟨u, hu, hm, hg, ha⟩, rfl⟩

theorem InRecord.moduleDecl (v : InRecord sc) :
    sc.m ∈ sc.p.unitModules ∧ (sc.f, sc.d) ∈ moduleDecls sc.p sc.m := by
  obtain ⟨_, unit⟩ := v.selected
  exact ⟨by simpa only [Modules.Program.unitModules, unit.formed] using unit.home,
    List.mem_flatMap.mpr ⟨_, unit.file, List.mem_map.mpr ⟨_, unit.decl, rfl⟩⟩⟩

theorem InRecord.binding (v : InRecord sc) {pt : Point} (hq : q ∈ sc.d.paths)
    (target : groupTarget sc pt s q = some (.binding r b)) (scope : scopeOf sc r b = some src) :
    InRecord src ∧ src.d = b ∧ nominalHeader src = nominalHeader sc := by
  obtain ⟨u, unit⟩ := v.selected
  have selected := unit.scope (unit.binding hq target) scope
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
  exact ⟨⟨⟨u, selected⟩, rfl⟩, rfl, rfl⟩

theorem InRecord.member (v : InRecord sc) {g : Modules.Generic} (gen : g ∈ sc.d.header.generics)
    (group : groupScope sc g = some (r, src)) :
    InRecord src ∧ nominalHeader src = nominalHeader sc := by
  obtain ⟨u, unit⟩ := v.selected
  have selected := unit.member gen group
  unfold groupScope at group
  split at group
  · split at group
    · split at group
      · obtain ⟨dst, scope, eq⟩ := Option.map_eq_some_iff.mp group
        cases eq
        obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
        exact ⟨⟨⟨u, selected⟩, rfl⟩, rfl⟩
      · contradiction
    · contradiction
  · contradiction

def EntryRoot (o : ArgumentPosition) : Prop :=
  ∃ i e, o.sc.d.entries[i]? = some e ∧ o.root = entryRoot o.sc.d i

def TypePosition (o : ArgumentPosition) : Prop :=
  o.tok ≠ 0 ∨ (o.sc.d.isTypeRoot o.root = true ∧ (o.root ≠ 0 ∨ o.sc.d.bindsTo = none))

structure Located (o : ArgumentPosition) (w : TyW) : Prop where
  record : InRecord o.sc
  written : Selection.Written o.sc.d w
  slice : SliceAt o w
  role : TypePosition o ∨ EntryRoot o

theorem Located.focus {pre it tail : TyW} (h : Located o w)
    (eq : w = pre ++ it ++ tail) :
    Located (o.atToken (o.tok + pre.length)) it := by
  subst w
  refine ⟨h.record, fun t ht => h.written t
    (List.mem_append_left _ (List.mem_append_right _ ht)), ?_, ?_⟩
  · obtain ⟨left, right, len, root⟩ := h.slice
    refine ⟨left ++ pre, tail ++ right, by simp [ArgumentPosition.atToken, len], ?_⟩
    simpa only [List.append_assoc, ArgumentPosition.atToken] using root
  · rcases h.role with (nz | header) | entry
    · exact .inl (.inl (by change o.tok + pre.length ≠ 0; omega))
    · exact .inl (.inr header)
    · exact .inr entry

private theorem pick_slice {pt : Point} {start j tok k : Nat}
    (p : Picks sc pt s start ws j tok w k) :
    ∃ pre tail : TyW, ws.flatten = pre ++ w ++ tail ∧ tok = start + pre.length := by
  induction p with
  | first _ _ tail => exact ⟨[], tail.flatten, rfl, rfl⟩
  | later _ head _ _ _ _ _ _ _ _ ih =>
    obtain ⟨pre, tail, eq, offset⟩ := ih
    exact ⟨head ++ pre, tail, by simp only [List.flatten_cons, eq, List.append_assoc],
      by simp only [offset, List.length_append, Nat.add_assoc]⟩

theorem Located.pick {j tok k : Nat} (h : Located o ws.flatten)
    (p : Picks o.sc o.pt s o.tok ws j tok w k) : Located (o.atToken tok) w := by
  obtain ⟨pre, tail, eq, rfl⟩ := pick_slice p
  exact h.focus eq

theorem Located.children {t : WTok} {n fuel : Nat} (h : Located o (t :: w))
    (read : takeItems fuel n w = some (ws, [])) :
    Located (o.atToken (o.tok + 1)) ws.flatten := by
  have eq := Selection.partition_items read
  rw [List.append_nil] at eq
  exact h.focus (pre := [t]) (tail := []) (by simp [eq])

theorem bindingRoot (head : b.bindsTo = some (q, ws)) :
    b.constRoots[0]? = some (appRoot none b.site (WTok.name q) ws) := by
  apply header_at
  simp [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix, head]

theorem bindingItemsLocated (v : InRecord src) (hd : src.d = b)
    (head : b.bindsTo = some (q, ws)) :
    Located ⟨src, none, b.site, 0, 1⟩ ws.flatten := by
  subst b
  exact ⟨v, Selection.written_binding head,
    ⟨[.name q ws.length], [], rfl, by rw [List.append_nil]; exact bindingRoot head⟩,
    .inl (.inl (by change 1 ≠ 0; decide))⟩

theorem entryLocated {i : Nat} {e : BindEntry} (v : InRecord src) (hd : src.d = b)
    (hit : b.entries[i]? = some e) (ok : EntryIntact e) :
    Located ⟨src, none, e.site, entryRoot b i, 0⟩ (entryItem e) := by
  subst b
  refine ⟨v, Selection.written_entry (List.mem_of_getElem? hit),
    ⟨[], [], rfl, ?_⟩, .inr ⟨i, e, hit, rfl⟩⟩
  rw [entryItem, ite_eq_left ok, List.nil_append, List.append_nil]
  exact entry_at hit

def memberTypes (m : Modules.MemberView) :=
  (signatureTypes m.sig).map fun t => ((none : Point), t, m.site)

private theorem signatures (d : DeclView) :
    d.signatureTypeRoots.map (fun (site, p, _) => ((none : Point), p.ty, site)) =
      (formalTypes d).map (fun t => (none, t, d.site)) ++ d.members.flatMap memberTypes := by
  unfold memberTypes
  simp only [Modules.DeclView.signatureTypeRoots, formalTypes, signatureTypes,
    List.map_append, List.map_flatMap, List.map_map, Function.comp_def]

private theorem memberWidth (ms : List Modules.MemberView) :
    (ms.flatMap memberTypes).length = (ms.flatMap fun m => signatureTypes m.sig).length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih]
    simp only [memberTypes, List.length_map]

private theorem memberAt {mi pi : Nat} {m : Modules.MemberView}
    (hm : b.members[mi]? = some m) (hw : (signatureTypes m.sig)[pi]? = some w) :
    b.constHeader[memberRoot b mi pi]? = some (none, w, m.site) := by
  have get : (b.members.flatMap memberTypes)[((b.members.take mi).flatMap memberTypes).length + pi]? =
      some (none, w, m.site) := by
    have eq : b.members = b.members.take mi ++ m :: b.members.drop (mi + 1) := by
      obtain ⟨lt, val⟩ := List.getElem?_eq_some_iff.mp hm
      rw [← val, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
    rw [congrArg (List.flatMap memberTypes) eq, List.flatMap_append, List.flatMap_cons]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [memberTypes] using (List.getElem?_eq_some_iff.mp hw).1)]
    simp [memberTypes, hw]
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [Modules.DeclView.constHeader, signatures, memberRoot, ← memberWidth,
    List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
    List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
    List.getElem?_append_right (by omega), Nat.add_assoc, Nat.add_assoc, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [List.length_map]; omega),
    List.length_map, Nat.add_sub_cancel_left, get]

theorem memberLocated {mi pi : Nat} {m : Modules.MemberView} (v : InRecord src)
    (hm : src.d.members[mi]? = some m) (hw : (signatureTypes m.sig)[pi]? = some w) :
    Located ⟨src, none, m.site, memberRoot src.d mi pi, 0⟩ w := by
  have atMember := memberAt hm hw
  refine ⟨v, Selection.written_member (List.mem_of_getElem? hm) (List.mem_of_getElem? hw),
    ⟨[], [], rfl, ?_⟩, .inl (.inr ⟨Modules.DeclView.isTypeRoot_of_header
      (List.getElem?_eq_some_iff.mp atMember).1, ?_⟩)⟩
  · simpa using header_at atMember
  · by_cases h : src.d.bindsTo = none
    · exact .inr h
    left
    change memberRoot src.d mi pi ≠ 0
    cases e : src.d.bindsTo with
    | none => contradiction
    | some =>
      simp only [memberRoot, Modules.DeclView.constHeaderPrefix, e, Option.toList_some,
        List.length_append, List.length_map, List.length_cons]
      omega

-- The token at offset zero in an entry is its callable, never a type.
theorem Located.nominalRole {n : Nat} (h : Located o (.name q n :: w)) :
    TypePosition o := by
  rcases h.role with role | ⟨i, e, hit, root⟩
  · exact role
  left
  intro zero
  obtain ⟨pre, tail, len, get⟩ := h.slice
  have empty := List.length_eq_zero_iff.mp (len.trans zero)
  rw [empty, root, entry_at hit] at get
  simp [entryStream] at get

/-! ## Binding dependencies at their written tokens -/

def InBinding (d : DeclView) (site : Site) (w : TyW) : Prop :=
  (site = d.site ∧ ∃ iface items, d.bindsTo = some (iface, items) ∧ w ∈ items) ∨
    ∃ e ∈ d.entries, site = e.site ∧ w ∈ e.qualifier ++ e.targs

private theorem belowHead {t head : WTok} (slice : SliceAt o [t]) (pos : 0 < o.tok)
    (root : o.sc.d.constRoots[o.root]? = some (none, head :: ws.flatten, s)) :
    o.pt = none ∧ o.parent = s ∧ ∃ w ∈ ws, t ∈ w := by
  obtain ⟨pre, tail, len, written⟩ := slice
  cases pre with
  | nil => simp only [List.length_nil] at len; omega
  | cons a pre =>
    obtain ⟨pt, eq⟩ := Prod.mk.inj (Option.some.inj (written.symm.trans root))
    obtain ⟨stream, site⟩ := Prod.mk.inj eq
    refine ⟨pt, site, List.mem_flatten.mp ?_⟩
    simp only [List.cons_append, List.cons.injEq] at stream
    rw [← stream.2]
    simp

private theorem bindingChild {t : WTok} (slice : SliceAt o [t]) (role : o.inBindingList) :
    o.pt = none ∧ ∃ w, InBinding o.sc.d o.parent w ∧ t ∈ w := by
  rcases role with ⟨pos, ⟨root, someHead⟩ | ⟨i, e, hit, root⟩⟩
  · obtain ⟨⟨iface, items⟩, head⟩ := Option.isSome_iff_exists.mp someHead
    have get := bindingRoot head
    rw [← root] at get
    obtain ⟨pt, site, w, mem, tok⟩ := belowHead (ws := items) slice pos get
    exact ⟨pt, w, .inl ⟨site, iface, items, head, mem⟩, tok⟩
  · have get := entry_at hit
    rw [← root] at get
    obtain ⟨pt, site, w, mem, tok⟩ := belowHead (ws := e.qualifier ++ e.targs) slice pos get
    exact ⟨pt, w, .inr ⟨e, List.mem_of_getElem? hit, site, mem⟩, tok⟩

theorem Located.bindingHop (h : Located o [.name q 0])
    (group : groupTarget o.sc o.pt s q = some (.binding r b))
    (scope : scopeOf o.sc r b = some src) : BindingHop o q r b src := by
  refine ⟨(group_site _ _ _ _).trans ((group_site _ _ _ _).symm.trans group), scope, ?_⟩
  intro _ role
  obtain ⟨pt, inside⟩ := bindingChild h.slice role
  exact ⟨pt, h.record.moduleDecl.1, h.record.moduleDecl.2, h.record.original, inside⟩

private theorem raw_occurrence {d : DeclView} (hw : InBinding d s w)
    (mem : WTok.fnArg q 0 ∈ w) :
    ∃ site rest, (none, site, q, 0, 0, rest) ∈ rawTokens d := by
  have item : (none, w, s) ∈ rawItems d := by
    simp only [rawItems, nonInitializerItems, List.mem_append]
    rcases hw with ⟨rfl, iface, args, head, arg⟩ | ⟨e, he, rfl, arg⟩
    · simp only [head, Option.map_some, Option.getD_some]
      exact .inl (.inr (List.mem_map.mpr ⟨w, arg, rfl⟩))
    · exact .inl (.inl (.inr (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨w, arg, rfl⟩⟩)))
  have inside : ∃ rest, (none, s, q, 0, 0, rest) ∈ rawIn none s w := by
    clear item hw
    induction w with
    | nil => contradiction
    | cons t ts ih =>
      rcases List.mem_cons.mp mem with eq | later
      · subst t
        exact ⟨ts, List.mem_cons_self ..⟩
      obtain ⟨rest, tail⟩ := ih later
      exact ⟨rest, by cases t <;> simp only [rawIn] <;> first | exact tail | exact List.mem_cons_of_mem _ tail⟩
  obtain ⟨rest, token⟩ := inside
  have found : (none, s, q, 0, 0, rest) ∈
      (rawItems d).flatMap (fun (pt, w, site) => rawIn pt site w) :=
    List.mem_flatMap.mpr ⟨(none, w, s), item, token⟩
  obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp found
  exact ⟨(d.rawArgSites.lookup i).getD s, rest, List.mem_map.mpr
    ⟨(i, none, s, q, 0, 0, rest), indexed_iff.mpr index, rfl⟩⟩

theorem Located.memberStep {i : Nat} (h : Located o [.fnArg q 0])
    (target : fnArgTarget o.sc q o.pt o.parent = .ok (.member r b i))
    (kind : o.sc.d.kind = .binding) (role : o.inBindingList ∨ (o.tok = 0 ∧ EntryRoot o)) :
    BindingStep o.sc.pr o.sc.l3 o.sc.p (.decl o.sc.m o.sc.d.name) r := by
  obtain ⟨hm, hd⟩ := h.record.moduleDecl
  refine ⟨_, hm, _, _, hd, kind, rfl, .inr ?_⟩
  rcases role with below | ⟨zero, j, e, hit, root⟩
  · obtain ⟨pt, w, hw, mem⟩ := bindingChild h.slice below
    obtain ⟨site, rest, raw⟩ := raw_occurrence hw mem
    rw [pt, h.record.original] at target
    exact .inr ⟨none, site, q, 0, rest, raw, b, i, DeclaredMember.of_target target⟩
  · obtain ⟨pre, tail, len, found⟩ := h.slice
    rw [List.length_eq_zero_iff.mp (len.trans zero), root, entry_at hit] at found
    obtain ⟨pt, eq⟩ := Prod.mk.inj (Option.some.inj found)
    have head : WTok.fnArg e.fn e.targs.length e.qualifier.length :: (e.qualifier ++ e.targs).flatten =
        WTok.fnArg q 0 :: tail := (Prod.mk.inj eq).1
    obtain ⟨path, _, empty⟩ := WTok.fnArg.inj (List.cons.inj head).1
    rw [← path, ← pt, h.record.original] at target
    exact .inl ⟨e, List.mem_of_getElem? hit, List.length_eq_zero_iff.mp empty, b, i,
      DeclaredMember.of_target target⟩

end Kernel.L3.ApplicationReports
