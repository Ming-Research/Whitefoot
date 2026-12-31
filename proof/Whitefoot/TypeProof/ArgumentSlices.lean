module

public import Whitefoot.TypeProof.ArgumentCallables

/-! # Locating a complete item in both chapter 6 traversals

The application checker sees the reconstructed call or binding head.
The raw function checker sees the stored argument rows. Their prefixes
and suffixes can be different even for the very same child. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (Site TyW WTok DeclView)

variable {sc : NameScope} {d : DeclView} {pt : Point} {s : Site} {w : TyW}
    {ws qualifier : List TyW} {q : Modules.Path} {t : WTok}

/-- A nested item is always checked. A whole root must occur in a
type position other than the interface named by a binding header. -/
structure Slice (d : DeclView) (pt : Point) (s : Site) (w : TyW) : Prop where
  raw : ∃ pre tail : TyW, (pt, pre ++ (w ++ tail), s) ∈ rawItems d
  checked : ∃ root : Nat, ∃ pre tail : TyW,
    d.constRoots[root]? = some (pt, pre ++ (w ++ tail), s) ∧
      (pre.length ≠ 0 ∨ (d.isTypeRoot root = true ∧ (root ≠ 0 ∨ d.bindsTo = none)))

theorem Slice.sub {before after : TyW} (src : Slice d pt s (before ++ (w ++ after))) :
    Slice d pt s w := by
  obtain ⟨⟨p, r, row⟩, root, pre, tail, pos, role⟩ := src
  constructor
  · exact ⟨p ++ before, after ++ r, by simpa only [List.append_assoc] using row⟩
  · refine ⟨root, pre ++ before, after ++ tail, ?_, ?_⟩
    · simpa only [List.append_assoc] using pos
    · exact role.imp_left (by rw [List.length_append]; omega)

theorem Slice.child (src : Slice d pt s (t :: ws.flatten)) (mem : w ∈ ws) :
    Slice d pt s w := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  apply Slice.sub (before := t :: before.flatten) (after := after.flatten)
  simpa only [List.flatten_append, List.flatten_cons, List.cons_append] using src

theorem child_length (t : WTok) (mem : w ∈ ws) :
    w.length < (t :: ws.flatten).length := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  simp only [List.flatten_append, List.flatten_cons, List.length_cons, List.length_append]
  omega

theorem Slice.name (src : Slice sc.d pt s (.name q ws.length :: ws.flatten))
    (ok : ∀ w ∈ ws, SourceRecord.arguments 1 w = true) :
    ∃ root pre rest tail, Head sc pt s root pre q ws.length rest ∧
      takeItems (rest.length + 1) ws.length rest = some (ws, tail) := by
  obtain ⟨root, pre, tail, hit, role⟩ := src.checked
  exact ⟨root, pre, ws.flatten ++ tail, tail, ⟨hit, role⟩,
    Prefix.replay ok (by rw [List.length_append]; omega) tail⟩

private theorem rawIn_mem (pt : Point) (s : Site) (pre rest : TyW)
    (q : Modules.Path) (k a : Nat) :
    (pt, s, q, k, a, rest) ∈ rawIn pt s (pre ++ WTok.fnArg q k a :: rest) := by
  induction pre with
  | nil => exact List.mem_cons_self
  | cons tok pre ih =>
    cases tok <;> first | exact ih | exact List.mem_cons_of_mem _ ih

/-- Recover the exact argument split with the tail still attached, then
look up the two sites by the raw token ordinal. -/
theorem Slice.function (src : Slice sc.d pt s
    (.fnArg q ws.length qualifier.length :: (qualifier ++ ws).flatten))
    (ok : ∀ w ∈ qualifier ++ ws, SourceRecord.arguments 1 w = true) :
    ∃ site qs, RawFunction sc pt site qs q qualifier ws := by
  obtain ⟨pre, tail, row⟩ := src.raw
  let rest := (qualifier ++ ws).flatten ++ tail
  let stream := (rawItems sc.d).flatMap fun (x, w, y) => rawIn x y w
  have mem : (pt, s, q, ws.length, qualifier.length, rest) ∈ stream :=
    List.mem_flatMap.mpr ⟨_, row, rawIn_mem pt s pre rest q _ _⟩
  obtain ⟨j, token⟩ := List.mem_iff_getElem?.mp mem
  let site := (sc.d.rawArgSites.lookup j).getD s
  refine ⟨site, (sc.d.rawQualifierSites.lookup j).getD site,
    j, ws.length, qualifier.length, rest, tail, ?_, rfl, Prefix.callable ok tail⟩
  obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp token
  have indexed : (Modules.indexed stream)[j]? = some (j, pt, s, q, ws.length, qualifier.length, rest) := by
    rw [List.getElem?_eq_getElem (by simpa [Modules.indexed] using bound)]
    simp only [Modules.indexed, List.getElem_zip, List.getElem_range, value]
  unfold stream at indexed
  rw [rawTokens, List.getElem?_map, indexed]
  rfl

/-- Recover child boundaries without running either argument reader. -/
theorem Prefix.children_of {n : Nat} (ok : SourceRecord.arguments n w = true) :
    ∃ items : List TyW, w = items.flatten ∧ items.length = n ∧
      ∀ v ∈ items, SourceRecord.arguments 1 v = true := by
  obtain ⟨items, tail, take, size, _, empty, each⟩ := Prefix.split
    (ts := w) (m := 0) (n := n) (by simpa only [Nat.zero_add] using ok) (Nat.lt_succ_self w.length)
  have part := Selection.partition_items take
  have done : tail = [] := by simpa [SourceRecord.arguments] using empty
  rw [done, List.append_nil] at part
  exact ⟨items, part.symm, size, each⟩

theorem Prefix.function_of {a k : Nat} (ok : SourceRecord.arguments (a + k) w = true) :
    ∃ qual args : List TyW, w = (qual ++ args).flatten ∧ qual.length = a ∧ args.length = k ∧
      ∀ v ∈ qual ++ args, SourceRecord.arguments 1 v = true := by
  obtain ⟨items, rfl, len, each⟩ := children_of ok
  refine ⟨items.take a, items.drop a, ?_, ?_, ?_, ?_⟩
  · rw [List.take_append_drop]
  · rw [List.length_take, len]; omega
  · rw [List.length_drop, len]; omega
  · rw [List.take_append_drop]; exact each

end Kernel.L3.ArgumentExpansion
