module

public import Whitefoot.ReadProgram.CallOrigins
public import Whitefoot.ReadProgram.SourceProof

/-! # Callee locations in the linked source and the written records -/

@[expose] public section

namespace Kernel.ReadProgram

open ReadRecords (child? nodeSpan)

private theorem quotient {i n : Nat} (small : i < n) (q : Nat) :
    (q * n + i) / n = q := by
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A node can begin and end at different token ordinals. Only its first
byte determines the declaration, even when its stop is the end of a file. -/
theorem Spread.back_span {s : Spread} {k i j : Nat} {a z : Tok}
    (first : i < s.grain) (last : j < s.grain) (within : a.start < s.stride) :
    s.back (s.tok k i a).start (s.tok k j z).stop = (k, a.start, z.stop) := by
  have rem := Nat.div_add_mod' (k * s.stride + a.start) s.stride
  rw [quotient within] at rem
  simp only [back, tok, quotient first, quotient last, quotient within,
    Nat.add_left_cancel rem, Nat.add_sub_cancel_left]

private theorem fold_bound {α : Type} (size : α → Nat) (xs : List α) (n : Nat) :
    n ≤ xs.foldl (fun m x => max m (size x)) n ∧
    ∀ x ∈ xs, size x ≤ xs.foldl (fun m x => max m (size x)) n := by
  induction xs generalizing n with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨ge, bound⟩ := ih (max n (size y))
    refine ⟨Nat.le_trans (Nat.le_max_left ..) ge, ?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_trans (Nat.le_max_right ..) ge
    · exact bound x tail

theorem piece_token {src : SourceProgram} {us : List Piece} {k : Nat}
    {u : Piece} {d : Tree} {t : Tok} (unit : us[k]? = some u)
    (built : u.tree (spreadOf src us) k = some d) (mem : t ∈ d.tokens) :
    ∃ i a, u.out.toks[i]? = some a ∧ i < (spreadOf src us).grain ∧
      t = (spreadOf src us).tok k i a := by
  unfold Piece.tree at built
  split at built
  · rename_i known got
    split at built
    · cases built
      rw [((recognitionExact _ _).1 known d got).2] at mem
      obtain ⟨⟨i,a⟩, atI, eq⟩ := List.mem_map.mp mem
      have hit := L3.indexed_iff.mp atI
      have bound := (fold_bound (fun p : Piece => p.out.toks.length) us 0).2 u
        (List.mem_of_getElem? unit)
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hit
      exact ⟨i, a, hit, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt lt) bound), eq.symm⟩
    · cases built
  · cases built

/-- The forward direction keeps the ordinal, including for several
words emitted at one source position. -/
theorem built_token_at {g : Given} {src : SourceProgram} {u : Piece} {d : Tree}
    {i : Nat} {a : Tok} (unit : (u, some d) ∈ (builtOf g src).units)
    (hit : u.out.toks[i]? = some a) :
    ∃ t, d.tokens[i]? = some t ∧ ∀ r ∈ src.records, a.start < r.2.2.length →
      ((builtOf g src).spread.back t.start t.start).2.1 = a.start := by
  let us := unitsOf (partsOf g src)
  let s := spreadOf src us
  change (u, some d) ∈ builtUnits s us at unit
  obtain ⟨⟨k, p⟩, atK, pair⟩ := List.mem_map.mp unit
  change (p, p.tree s k) = (u, some d) at pair
  obtain ⟨same, tree⟩ := Prod.mk.inj pair
  subst p
  have bound := (fold_bound (fun x : Piece => x.out.toks.length) us 0).2 u
    (List.mem_of_getElem? (L3.indexed_iff.mp atK))
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
  have index : (Modules.indexed u.out.toks)[i]? = some (i, a) := by
    unfold Modules.indexed
    exact List.getElem?_eq_some_iff.mpr ⟨by simpa using lt, by
      rw [List.getElem_zip, List.getElem_range, eq]⟩
  refine ⟨s.tok k i a, ?_, ?_⟩
  · unfold Piece.tree at tree
    split at tree
    · rename_i known got
      split at tree
      · cases tree
        rw [((recognitionExact _ _).1 known d got).2, List.getElem?_map, index]
        rfl
      · cases tree
    · cases tree
  intro r mem le
  have width := (fold_bound (fun x : Modules.FileId × RecordKind × Bytes => x.2.2.length)
    src.records 0).2 r mem
  have small : i < s.grain := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt lt) bound)
  have inside : a.start < s.stride := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt le) width)
  exact congrArg (fun p : Nat × Nat × Nat => p.2.1)
    (Spread.back_span (k := k) (a := a) (z := a) small small inside)

/-- Decode a span using the record size and the actual token ordinals of
the derived declaration. No bound on the rewritten byte offsets is needed. -/
theorem piece_span {src : SourceProgram} {us : List Piece} {k : Nat}
    {u : Piece} {d : Tree} {first last : Tok} (unit : us[k]? = some u)
    (built : u.tree (spreadOf src us) k = some d) (left : first ∈ d.tokens)
    (right : last ∈ d.tokens) :
    ∃ i j : Nat, ∃ a z : Tok, u.out.toks[i]? = some a ∧ u.out.toks[j]? = some z ∧
      ∀ r ∈ src.records, a.start ≤ r.2.2.length →
        (spreadOf src us).back first.start last.stop = (k, a.start, z.stop) := by
  obtain ⟨i, a, hi, small, rfl⟩ := piece_token unit built left
  obtain ⟨j, z, hj, lastSmall, rfl⟩ := piece_token unit built right
  refine ⟨i, j, a, z, hi, hj, ?_⟩
  intro r mem le
  have bound := (fold_bound (fun x : Modules.FileId × RecordKind × Bytes => x.2.2.length)
    src.records 0).2 r mem
  exact Spread.back_span small lastSmall (Nat.lt_succ_of_le (Nat.le_trans le bound))

/-- The file is selected by the decoded declaration index, including
when several instances of the same function share the original bytes. -/
theorem built_span {g : Given} {src : SourceProgram} {u : Piece} {d : Tree}
    {first last : Tok} (unit : (u, some d) ∈ (builtOf g src).units)
    (left : first ∈ d.tokens) (right : last ∈ d.tokens) :
    ∃ i j : Nat, ∃ a z : Tok, u.out.toks[i]? = some a ∧ u.out.toks[j]? = some z ∧
      ∀ r ∈ src.records, a.start ≤ r.2.2.length →
        (builtOf g src).origin first.start last.stop = some ⟨u.site.file, a.start, z.stop⟩ := by
  let us := unitsOf (partsOf g src)
  let s := spreadOf src us
  change (u, some d) ∈ builtUnits s us at unit
  obtain ⟨⟨k, p⟩, atK, pair⟩ := List.mem_map.mp unit
  change (p, p.tree s k) = (u, some d) at pair
  obtain ⟨same, tree⟩ := Prod.mk.inj pair
  subst p
  have pos := L3.indexed_iff.mp atK
  obtain ⟨i, j, a, z, hi, hj, span⟩ := piece_span (src := src) pos tree left right
  have index : (Modules.indexed us)[k]? = some (k, u) := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp pos
    unfold Modules.indexed
    exact List.getElem?_eq_some_iff.mpr ⟨by simpa using lt, by
      rw [List.getElem_zip, List.getElem_range, eq]⟩
  refine ⟨i, j, a, z, hi, hj, ?_⟩
  intro r mem le
  have decoded : (builtOf g src).spread.back first.start last.stop = (k, a.start, z.stop) :=
    span r mem le
  have picked : (builtOf g src).units[k]? = some (u, some d) := by
    change (builtUnits s us)[k]? = _
    simp only [builtUnits, List.getElem?_map, index, Option.map_some, tree]
  simp only [Built.origin, decoded, picked, Option.map_some]

theorem subtree_token {n d : Tree} {t : Tok} {fuel : Nat}
    (sub : n ∈ d.all fuel) (mem : t ∈ n.tokens) : t ∈ d.tokens := by
  induction fuel generalizing d with
  | zero => simp [Tree.all] at sub
  | succ fuel ih =>
    cases d with
    | leaf a =>
      simp only [Tree.all, List.mem_singleton] at sub
      exact sub ▸ mem
    | node p kids =>
      rw [Tree.all] at sub
      rcases List.mem_cons.mp sub with rfl | rest
      · exact mem
      obtain ⟨kid, child, inside⟩ := List.mem_flatMap.mp rest
      exact DeliveryProof.mem_tokensList.mpr ⟨kid, child, ih inside⟩

/-- A written operand may occupy a strict subtree of a declaration.
Recover both ends from that subtree, using the same site reader as the
statement and held-operand readers. -/
theorem built_site {g : Given} {src : SourceProgram} {u : Piece} {d n : Tree}
    {first last : Tok} (unit : (u, some d) ∈ (builtOf g src).units)
    (sub : n ∈ d.subtrees) (left : n.tokens.head? = some first)
    (right : n.tokens.getLast? = some last) :
    ∃ i j : Nat, ∃ a z : Tok, u.out.toks[i]? = some a ∧ u.out.toks[j]? = some z ∧
      ∀ r ∈ src.records, a.start ≤ r.2.2.length →
        (builtOf g src).siteOf n = some ⟨u.site.file, a.start, z.stop⟩ := by
  unfold Tree.subtrees at sub
  obtain ⟨i, j, a, z, hi, hj, span⟩ := built_span unit
    (subtree_token sub (List.mem_of_head? left)) (subtree_token sub (List.mem_of_getLast? right))
  refine ⟨i, j, a, z, hi, hj, ?_⟩
  intro r mem le
  unfold Built.siteOf startOf
  rw [left, right]
  exact span r mem le

/-- The actual lookup used for each outer call. Keep the selected call
tree as well as the head tokens, so repeated uses of a name stay distinct. -/
def CalleeOrigin (b : Built) (u : Piece) (tree : Option Tree) (c : OuterCall) : Prop :=
  ∃ i m f, ∃ d : Modules.DeclView, ∃ pt, ∃ w : Modules.CallW, ∃ n callee a, ∃ t : Tok, ∃ expanded : Tree,
    u.inst = some i ∧ Modules.definitionOf b.parts.raw i.fn = some (m, f, d) ∧
    (pt, w) ∈ d.writtenCalls ∧ c.site = w.site ∧ c.caller = u.name ∧
    (((declarationNode b.parts.trees f d).map Tree.subtrees).getD []).find?
      (fun x => x.prod == "call" && nodeSpan f x == w.site) = some n ∧
    child? n "callee" = some callee ∧ callee.tokens.head? = some a ∧
    expanded ∈ (tree.map Tree.subtrees).getD [] ∧ expanded.prod = "callee" ∧
    expanded.tokens.head? = some t ∧ c.offset = t.start ∧
    (b.spread.back t.start t.stop).2.1 = a.start ∧
    linkedOffset b tree f d c.site = some c.offset

private theorem from_offset {b : Built} {u : Piece} {tree : Option Tree} {c : OuterCall}
    {i m f d pt} {w : Modules.CallW}
    (inst : u.inst = some i) (defn : Modules.definitionOf b.parts.raw i.fn = some (m, f, d))
    (written : (pt,w) ∈ d.writtenCalls) (site : c.site = w.site) (caller : c.caller = u.name)
    (found : linkedOffset b tree f d w.site = some c.offset) : CalleeOrigin b u tree c := by
  have lookup : linkedOffset b tree f d c.site = some c.offset := by rw [site]; exact found
  unfold linkedOffset at found
  dsimp only at found
  obtain ⟨callee, call, token⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨n, picked, child⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨a, head, hit⟩ := Option.bind_eq_some_iff.mp token
  obtain ⟨expanded, selected, pair⟩ := List.mem_filterMap.mp (ReadRecords.mem_of_lookup hit)
  obtain ⟨mem, prod⟩ := List.mem_filter.mp selected
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.mp pair
  exact ⟨i, m, f, d, pt, w, n, callee, a, t, expanded, inst, defn, written, site, caller,
    picked, child, head, mem, eq_of_beq prod, ht, (Prod.mk.inj eq).2.symm, (Prod.mk.inj eq).1, lookup⟩

private theorem unit_origin {b : Built} {u : Piece} {tree : Option Tree} {c : OuterCall}
    (mem : .inl c ∈ unitCalls b u tree) : CalleeOrigin b u tree c := by
  unfold unitCalls at mem
  split at mem <;> try contradiction
  rename_i i inst
  split at mem <;> try contradiction
  rename_i m f d defn
  obtain ⟨⟨pt,w⟩, written, got⟩ := List.mem_filterMap.mp mem
  dsimp only at got
  split at got <;> try contradiction
  · split at got <;> cases got
    exact from_offset inst defn written rfl rfl (by assumption)
  · split at got <;> try contradiction
    split at got <;> cases got
    exact from_offset inst defn written rfl rfl (by assumption)
  all_goals cases got

theorem outer_origin {b : Built} {c : OuterCall} (mem : c ∈ (outerOf b).calls) :
    ∃ u tree, (u, tree) ∈ b.units ∧ CalleeOrigin b u tree c := by
  unfold outerOf at mem
  dsimp only at mem
  obtain ⟨r, hr, key⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨u,tree⟩, unit, inUnit⟩ := List.mem_flatMap.mp hr
  cases r <;> cases key
  exact ⟨u, tree, unit, unit_origin inUnit⟩

/-- Trace the first linked row target to the written occurrence used to
build its key. A skipped entry in the prefix need not have a linked name. -/
theorem row_callee_origin {b : Built} {sel : Selected} {caller : String}
    {offset : Nat} {target : CallTarget}
    (hit : (rowInputs b (outerOf b) sel).target caller offset = some target) :
    ∃ pre : List OuterCall, ∃ c post u tree,
      (outerOf b).calls = pre ++ c :: post ∧
      (pre.filterMap ((outerOf b).link b)).lookup (caller, offset) = none ∧
      (u,tree) ∈ b.units ∧ CalleeOrigin b u tree c ∧
      c.caller = caller ∧ c.offset = offset ∧
      target.name = (match c.called with | .inl a => a.1.id | .inr h => h.name) := by
  obtain ⟨pre, c, post, eq, absent, same⟩ := linked_call_origin hit
  have mem : c ∈ (outerOf b).calls := by rw [eq]; simp
  obtain ⟨u, tree, unit, original⟩ := outer_origin mem
  exact ⟨pre, c, post, u, tree, eq, absent, unit, original, same⟩

end Kernel.ReadProgram
