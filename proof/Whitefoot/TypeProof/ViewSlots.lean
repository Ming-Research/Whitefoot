import Whitefoot.SyntaxProof.Lowering
import Whitefoot.TypeProof.ConstSources
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.TypingState

/-! # Function positions in a call template

A written parameter keeps its spelling. FN-3 inserts one parameter per
member of a group, using the introduction and member ordinals. These
two sources occupy disjoint sets of names. -/

namespace Kernel.L3.ViewProof
open Modules (Generic MemberView indexed)

def SlotAt (sc : NameScope) (name : String) : Prop :=
  ∀ j : Nat, (fnBinders sc)[j]? = some name ↔
    (fnBinders sc).findIdx? (· == name) = some j

private theorem first_slot {xs : List String} (nd : xs.Nodup) (name : String) (j : Nat) :
    xs[j]? = some name ↔ xs.findIdx? (· == name) = some j := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.findIdx?_cons]
    by_cases same : x = name
    · subst x
      cases j with
      | zero => simp
      | succ k =>
        have ne : xs[k]? ≠ some name := fun get => fresh (List.mem_of_getElem? get)
        simp [ne]
    · cases j with
      | zero => cases xs.findIdx? (· == name) <;> simp [same]
      | succ k =>
        rw [List.getElem?_cons_succ, ih tail k]
        cases xs.findIdx? (· == name) <;> simp [same]

private theorem filter_blocks {α β γ : Type} (xs : List α) (f : α → List β)
    (key : β → Option γ) (g : α → List γ)
    (one : ∀ x, (f x).filterMap key = g x) :
    ((xs.flatMap f).filterMap key) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.flatMap_cons, List.filterMap_append, one, ih]

private def headerKey (l : LocalDecl) : Option String :=
  if l.cls = .fnParam ∧ l.scope = .header then some l.name else none

private def written (g : Generic) : List String :=
  if g.kind == "fn" then [g.name] else []

private theorem written_unique {sc : NameScope} {inv : Inventory} (checked : CheckedScope sc inv) :
    (sc.d.header.generics.flatMap written).Nodup := by
  have clean := TypingState.uniqueLocalKeys checked headerKey (by
    intro a b k ha hb
    unfold headerKey at ha hb
    split at ha <;> try contradiction
    split at hb <;> try contradiction
    rename_i ca cb
    have names := Option.some.inj (ha.trans hb.symm)
    simp [names, ca.1, ca.2, cb.1, cb.2, show competes .fnParam .fnParam false = true by rfl])
  simp only [Modules.DeclView.localDecls, List.filterMap_append, List.nodup_append] at clean
  have gens := clean.1.1.1.1.1
  have take {xs : List Generic} {f : Generic → List Modules.LocalName}
      (h : ((xs.flatMap f).filterMap fun l => headerKey l.decl).Nodup)
      (eq : ∀ g, ((f g).filterMap fun l => headerKey l.decl) = written g) :
      (xs.flatMap written).Nodup := by
    rw [filter_blocks _ _ _ written eq] at h
    exact h
  refine take gens ?_
  intro g
  cases group : g.kind == "interface" with
  | true =>
    simp only [written, eq_of_beq group, show ("interface" == "fn") = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases ty : Modules.isTypeId b <;> simp only [Modules.groupBinder, ty, Bool.false_eq_true,
      ↓reduceIte] <;> rfl
  | false =>
    cases const : g.kind == "const" with
    | true => simp only [written, eq_of_beq const] <;> rfl
    | false =>
      cases fn : g.kind == "fn" <;> simp only [written, fn, Bool.false_eq_true,
        ↓reduceIte] <;> rfl

/-! ## Names reserved to expanded introductions -/

private theorem hash_invalid (s : String) : SourceRecord.token [.ident] ("#" ++ s) = false := by
  have bytes : bytesOf ("#" ++ s) = 35 :: bytesOf s := by
    simp only [bytesOf, String.toList_append, List.map_append]
    rfl
  have no (bs : Bytes) : compoundPunct.contains (asciiText ((35 :: bs).take 2)) = false := by
    have all : compoundPunct.all (fun t => t.toList.head? != some '#') = true := by decide
    have first : (asciiText ((35 :: bs).take 2)).toList.head? = some '#' := by
      cases bs <;> simp only [List.take_succ_cons, List.take_zero, List.take_nil,
        asciiText, List.foldl_cons, List.foldl_nil, String.toList_push] <;> rfl
    cases h : compoundPunct.contains (asciiText ((35 :: bs).take 2)) with
    | false => rfl
    | true =>
      have bad := List.all_eq_true.mp all _ (List.contains_iff_mem.mp h)
      rw [first] at bad
      contradiction
  have fail (bs : Bytes) : formAt 0 (35 :: bs) =
      .defect "FORM-1" 0 1 s!"the byte {35} begins no form" := by
    simp only [formAt, no]
    rfl
  rw [SourceRecord.token, bytes, formSegment, formTokens, fail] <;> first | rfl | simp

private def memberName (i j : Nat) (name : String) := s!"#{i}.{j} {name}"

private theorem separated {g : Generic} (valid : SourceRecord.genericParam g = true)
    {x : String} (mem : x ∈ written g) (i j : Nat) (name : String) :
    x ≠ memberName i j name := by
  unfold written at mem
  split at mem <;> try contradiction
  rename_i fn
  obtain rfl := List.mem_singleton.mp mem
  have token : SourceRecord.token [.ident] g.name = true := by
    unfold SourceRecord.genericParam at valid
    rw [eq_of_beq fn] at valid
    split at valid <;> try contradiction
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  intro eq
  rw [eq] at token
  change SourceRecord.token [.ident] ("#" ++ i.repr ++ "." ++ j.repr ++ " " ++ name) = true at token
  simp only [String.append_assoc] at token
  rw [hash_invalid] at token
  contradiction

private theorem indices {i j k l : Nat} {a b : String}
    (eq : memberName i j a = memberName k l b) : i = k ∧ j = l := by
  have digits (n : Nat) : ' ' ∉ n.repr.toList := by
    rw [Nat.toList_repr]
    intro h
    have hd : ' '.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
    exact absurd hd (by decide)
  have text := congrArg String.toList eq
  change (("#" ++ i.repr ++ "." ++ j.repr ++ " ") ++ a).toList =
    (("#" ++ k.repr ++ "." ++ l.repr ++ " ") ++ b).toList at text
  simp only [String.toList_append, List.append_assoc, show "#".toList = ['#'] by decide,
    show ".".toList = ['.'] by decide, show " ".toList = [' '] by decide,
    List.cons_append, List.nil_append, List.cons.injEq, true_and] at text
  obtain ⟨first, tail⟩ := LoweringProof.split_field (LoweringProof.no_dot i)
    (LoweringProof.no_dot k) text
  have second := (LoweringProof.split_field (digits j) (digits l) tail).1
  exact ⟨Nat.repr_inj.mp (String.toList_injective first),
    Nat.repr_inj.mp (String.toList_injective second)⟩

private def groupNames (i : Nat) (ms : List MemberView) : List String :=
  (indexed ms).map fun (j, m) => memberName i j m.name

private theorem group_unique (i : Nat) (ms : List MemberView) :
    (groupNames i ms).Nodup := by
  unfold groupNames
  have nd := indices_unique ms
  generalize indexed ms = xs at nd ⊢
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨j, mem⟩ := x
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_, ih tail⟩
    intro h
    obtain ⟨⟨k, other⟩, el, eq⟩ := List.mem_map.mp h
    exact fresh (List.mem_map.mpr ⟨(k, other), el, (indices eq).2⟩)

/-- The ordered contribution of one generic parameter. -/
private def block (sc : NameScope) (x : Nat × Generic) : List String :=
  if x.2.kind == "interface" then
    match groupScope sc x.2 with
    | some (_, dst) => groupNames x.1 dst.d.members
    | none => []
  else written x.2

private theorem block_unique (sc : NameScope) (x : Nat × Generic) :
    (block sc x).Nodup := by
  unfold block written
  repeat' split
  all_goals first | exact group_unique _ _ | simp

private theorem block_mem {sc : NameScope} {x : Nat × Generic} {s : String}
    (h : s ∈ block sc x) : s ∈ written x.2 ∨ ∃ j n, s = memberName x.1 j n := by
  unfold block at h
  split at h
  · split at h <;> try contradiction
    obtain ⟨⟨j, m⟩, _, rfl⟩ := List.mem_map.mp h
    exact .inr ⟨j, m.name, rfl⟩
  · exact .inl h

private theorem blocks_unique (sc : NameScope) (xs : List (Nat × Generic))
    (valid : ∀ x ∈ xs, SourceRecord.genericParam x.2 = true)
    (ordinals : (xs.map Prod.fst).Nodup)
    (names : (xs.flatMap fun x => written x.2).Nodup) :
    (xs.flatMap (block sc)).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp ordinals
    rw [List.flatMap_cons] at names ⊢
    obtain ⟨_, rest, disjoint⟩ := List.nodup_append.mp names
    have earlier := valid x List.mem_cons_self
    have later := (List.forall_mem_cons.mp valid).2
    refine List.nodup_append.mpr ⟨block_unique _ _, ih later tail rest, ?_⟩
    intro a ha b hb eq
    obtain ⟨y, hy, mem⟩ := List.mem_flatMap.mp hb
    rcases block_mem ha with direct | ⟨j, n, rfl⟩ <;>
      rcases block_mem mem with other | ⟨k, m, rfl⟩
    · exact disjoint a direct b (List.mem_flatMap.mpr ⟨y, hy, other⟩) eq
    · exact separated earlier direct _ _ _ eq
    · exact separated (later y hy) other _ _ _ eq.symm
    · exact fresh (List.mem_map.mpr ⟨y, hy, (indices eq).1.symm⟩)

private theorem project_blocks (sc : NameScope) :
    fnBinders sc = (indexed sc.d.header.generics).flatMap (block sc) := by
  unfold fnBinders expandParams
  apply filter_blocks
  rintro ⟨i, g⟩
  dsimp only [block]
  cases group : g.kind == "interface" with
  | true =>
    simp only [↓reduceIte]
    cases here : groupScope sc g with
    | none =>
      apply List.filterMap_eq_nil_iff.mpr
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      cases ty : Modules.isTypeId b <;> rfl
    | some pair =>
      obtain ⟨ref, dst⟩ := pair
      rw [List.filterMap_append]
      refine (congr (congrArg List.append ?_) ?_).trans (List.nil_append (groupNames i dst.d.members))
      · apply List.filterMap_eq_nil_iff.mpr
        intro x hx
        obtain ⟨⟨j, b⟩, _, rfl⟩ := List.mem_map.mp hx
        dsimp only
        cases dst.d.header.generics[j]? <;> cases Modules.isTypeId b <;> rfl
      · unfold groupNames
        generalize indexed dst.d.members = ms
        induction ms with
        | nil => rfl
        | cons h ms ih =>
          obtain ⟨j, m⟩ := h
          simp only [List.map_cons, List.filterMap_cons, ih] <;> rfl
  | false =>
    cases const : g.kind == "const" with
    | true => simp only [written, eq_of_beq const] <;> rfl
    | false =>
      cases fn : g.kind == "fn" <;> simp only [written, fn, Bool.false_eq_true,
        ↓reduceIte] <;> rfl

/-- The first lookup and the declarative choice of an ordinal agree
even when several introductions expand the same interface. -/
theorem slot_at {sc : NameScope} {inv : Inventory} (checked : CheckedScope sc inv)
    (source : SourceFormat sc.p) (name : String) : SlotAt sc name := by
  have mem : sc.d ∈ (sc.p.view sc.f).decls := by
    obtain ⟨f, _, rows⟩ := List.mem_flatMap.mp checked.2.1
    obtain ⟨d, hd, eq⟩ := List.mem_map.mp rows
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact hd
  have shape := source.shape _ _ mem
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  have nd : (fnBinders sc).Nodup := by
    rw [project_blocks]
    refine blocks_unique sc _ ?_ (indices_unique _) ?_
    · rintro ⟨i, g⟩ hg
      exact Resolution.generic_ok shape.1 (List.mem_of_getElem? (indexed_iff.mp hg))
    · have clean := written_unique checked
      rw [← PartTypes.indexed_snd sc.d.header.generics, List.flatMap_map] at clean
      exact clean
  exact first_slot nd name

end Kernel.L3.ViewProof
