import Whitefoot.TypeProof.ArgumentHeads

/-! # Function occurrences in a written list

The raw token index counts functions, the written offset counts tokens,
and the output index counts expanded arguments. Each traversal keeps its
own index when a group is empty or two children have the same value. -/

namespace Kernel.L3.ArgumentExpansion

open Modules (DeclView DeclRef Site TyW WTok)

variable {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path}
  {k a j : Nat} {rest : TyW}

/-- The unfiltered stream, before rawArgSites is applied. -/
def tokens (rows : List (Point × TyW × Site)) :=
  rows.flatMap fun (x, w, y) => rawIn x y w

theorem rawIn_source {x : Point} {y : Site} {w : TyW} {n : Nat}
    (hit : (rawIn x y w)[n]? = some (pt, s, q, k, a, rest)) :
    x = pt ∧ y = s := by
  have mem := List.mem_of_getElem? hit
  clear hit
  induction w with
  | nil => contradiction
  | cons t w ih =>
    cases t <;> simp only [rawIn, List.mem_cons] at mem
    all_goals try exact ih mem
    rcases mem with eq | more
    · cases eq
      exact ⟨rfl, rfl⟩
    · exact ih more

private theorem row_at {rows : List (Point × TyW × Site)}
    (atRow : (tokens rows)[j]? = some (pt, s, q, k, a, rest)) :
    ∃ before after w, ∃ i : Nat, rows = before ++ (pt, w, s) :: after ∧
      j = (tokens before).length + i ∧
      (rawIn pt s w)[i]? = some (pt, s, q, k, a, rest) := by
  induction rows generalizing j with
  | nil => simp [tokens] at atRow
  | cons row rows ih =>
    obtain ⟨x, w, y⟩ := row
    change (rawIn x y w ++ tokens rows)[j]? = _ at atRow
    by_cases lt : j < (rawIn x y w).length
    · rw [List.getElem?_append_left lt] at atRow
      obtain ⟨rfl, rfl⟩ := rawIn_source atRow
      exact ⟨[], rows, w, j, rfl, (Nat.zero_add _).symm, atRow⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at atRow
      obtain ⟨before, after, root, i, rfl, eq, get⟩ := ih atRow
      refine ⟨(x, w, y) :: before, after, root, i, rfl, ?_, get⟩
      change j = (rawIn x y w ++ tokens before).length + i
      rw [List.length_append]
      omega

theorem in_row {w : TyW}
    (atFn : (rawIn pt s w)[j]? = some (pt, s, q, k, a, rest)) :
    ∃ pre : TyW, w = pre ++ .fnArg q k a :: rest ∧ j = (rawIn pt s pre).length := by
  induction w generalizing j with
  | nil => simp [rawIn] at atFn
  | cons t w ih =>
    cases t with
    | fnArg path arity prefixLen =>
      cases j with
      | zero =>
        simp only [rawIn, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at atFn
        obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := atFn
        exact ⟨[], rfl, rfl⟩
      | succ j =>
        obtain ⟨pre, eq, len⟩ := ih (j := j) atFn
        exact ⟨.fnArg path arity prefixLen :: pre, congrArg (List.cons _) eq, congrArg Nat.succ len⟩
    | _ =>
      all_goals
        obtain ⟨pre, eq, len⟩ := ih (j := j) atFn
        exact ⟨_ :: pre, congrArg (List.cons _) eq, len⟩

theorem raw_original {d : DeclView} (get : (rawTokens d)[j]? = some (pt, s, q, k, a, rest)) :
    ∃ parent, (tokens (rawItems d))[j]? = some (pt, parent, q, k, a, rest) ∧
      s = (d.rawArgSites.lookup j).getD parent := by
  have lt := (List.getElem?_eq_some_iff.mp get).1
  have bound : j < (tokens (rawItems d)).length := by
    simpa [rawTokens, Modules.indexed, tokens] using lt
  have original := List.getElem?_eq_getElem bound
  generalize h : (tokens (rawItems d))[j] = tok at original
  obtain ⟨x, parent, path, n, m, ts⟩ := tok
  have getIndex : (Modules.indexed (tokens (rawItems d)))[j]? = some (j, x, parent, path, n, m, ts) := by
    rw [List.getElem?_eq_getElem (by simpa [Modules.indexed] using bound)]
    simp only [Modules.indexed, List.getElem_zip, List.getElem_range, h]
  unfold tokens at getIndex
  rw [rawTokens, List.getElem?_map, getIndex, Option.map_some] at get
  try dsimp only at get
  cases get
  exact ⟨parent, original, rfl⟩

/-- Inverting by index keeps the source record, point, parent and exact
unconsumed suffix even when several rows contain the same function. -/
theorem raw_at {d : DeclView} (get : (rawTokens d)[j]? = some (pt, s, q, k, a, rest)) :
    ∃ before after parent, ∃ pre : TyW,
      rawItems d = before ++ (pt, pre ++ .fnArg q k a :: rest, parent) :: after ∧
      j = (tokens before).length + (rawIn pt parent pre).length ∧
      s = (d.rawArgSites.lookup j).getD parent := by
  obtain ⟨parent, original, site⟩ := raw_original get
  obtain ⟨before, after, w, i, rows, offset, row⟩ := row_at original
  obtain ⟨pre, rfl, rfl⟩ := in_row row
  exact ⟨before, after, parent, pre, rows, offset, site⟩

/-- The recursive proof for one argument list keeps a path from an
output of that list to a callback with the given trailing arguments. -/
def Callback (sc : NameScope) (pt : Point) (site : Site) (ws : List TyW)
    (xs : List Argument) (start : Nat) (r : DeclRef) (args : List Argument) : Prop :=
  ∃ i tok w k x path, Picks sc pt site start ws i tok w k ∧ xs[i]? = some x ∧
    ChildPath x path (.function r args)

section
variable {w : TyW} {ws : List TyW} {xs ys args : List Argument} {start : Nat} {r : DeclRef}

theorem Callback.first (read : Expands sc pt s [w] xs)
    (one : Callback sc pt s [w] xs start r args) :
    Callback sc pt s (w :: ws) (xs ++ ys) start r args := by
  obtain ⟨i, _, _, _, x, path, _, get, sub⟩ := one
  have lt := (List.getElem?_eq_some_iff.mp get).1
  exact ⟨i, start, w, i, x, path, .first _ _ _ _ _ read lt,
    (List.getElem?_append_left lt).trans get, sub⟩

theorem Callback.later (read : Expands sc pt s [w] xs)
    (later : Callback sc pt s ws ys (start + w.length) r args) :
    Callback sc pt s (w :: ws) (xs ++ ys) start r args := by
  obtain ⟨i, tok, it, n, x, path, pick, get, sub⟩ := later
  refine ⟨xs.length + i, tok, it, n, x, path, .later _ _ _ _ _ _ _ _ read pick, ?_, sub⟩
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, get]

theorem Callback.under {parent : Argument} {childStart : Nat}
    (read : Expands sc pt s [w] [parent])
    (node : (∃ d, parent = .nominal d xs) ∨ (∃ f, parent = .function f xs))
    (child : Callback sc pt s ws xs childStart r args) :
    Callback sc pt s [w] [parent] start r args := by
  obtain ⟨i, _, _, _, x, path, _, get, sub⟩ := child
  refine ⟨0, start, w, 0, parent, i :: path, .first _ _ _ _ _ read (by simp), rfl, ?_⟩
  rcases node with ⟨d, rfl⟩ | ⟨f, rfl⟩
  · exact .nominal _ _ _ _ _ _ get sub
  · exact .function _ _ _ _ _ _ get sub

end

/-- The path starts at a written argument in this declaration. A function
supplied through a binding carries no new raw tokens at the use site. -/
def Correspondence (sc : NameScope) : Prop :=
  ∀ (j : Nat) pt site q k a rest, (rawTokens sc.d)[j]? = some (pt, site, q, k, a, rest) →
    ∀ qualifier items tail, fnArgumentItems k a rest = some (qualifier, items, tail) →
      items ≠ [] → ∃ xs parent w ys start r, Expands sc pt site items xs ∧
        WrittenItem sc pt parent w ∧ Expands sc pt parent (referentItems sc pt parent w) ys ∧
        Callback sc pt parent (referentItems sc pt parent w) ys start r xs

private theorem descend {x y z : Argument} {path : List Nat}
    (h : ChildPath x path y) (last : Subterm y z) : Subterm x z := by
  induction h with
  | self => exact last
  | nominal _ _ _ _ _ _ get _ ih => exact .nominal _ _ _ _ (List.mem_of_getElem? get) (ih last)
  | function _ _ _ _ _ _ get _ ih => exact .function _ _ _ _ (List.mem_of_getElem? get) (ih last)

/-- Projection is applied only to the trailing list of this particular
function. A zero-length list cannot produce a swap operand. -/
theorem Correspondence.operand (corr : Correspondence sc) (encoding : ArgumentEncoding)
    (checks : UseChecks sc) (closed : ∀ site x, UseBindings sc site x)
    (token : (rawTokens sc.d)[j]? = some (pt, s, q, k, a, rest))
    {qualifier items : List TyW} {tail : TyW}
    (splitItems : fnArgumentItems k a rest = some (qualifier, items, tail))
    {t : Ty} (one : (expandArgs sc pt s items).1 = some [.ty t]) :
    ArgumentType (Inventory.ofProgram sc.pr sc.l3 sc.p) (boundsOf sc sc.d)
      (constBinders sc.d.header.generics).length t := by
  obtain ⟨_, enc⟩ := encoding
  have nonempty : items ≠ [] := by
    rintro rfl
    obtain ⟨as, ok, kinds⟩ := enc.expandedKinds (.nil sc pt s)
    rw [ok] at one
    have eq : as = [.ty t] := Option.some.inj one
    subst as
    cases kinds
  obtain ⟨xs, parent, w, ys, start, r, read, written, outer, i, _, _, _, x, path, _, get, sub⟩ :=
    corr _ _ _ _ _ _ _ token _ _ _ splitItems nonempty
  obtain ⟨as, ok, types, _, _⟩ := enc.2.2.2.2.1 _ _ _ _ _ read
  rw [ok] at one
  have eq : as = [.ty t] := Option.some.inj one
  subst as
  have mem : t ∈ typeParts xs := by rw [← types]; exact List.mem_cons_self
  obtain ⟨b, hb, part⟩ := PartTypes.mem_typeParts mem
  have use : Use sc parent x :=
    .inr (.inr (.inl ⟨pt, w, written, ys, outer, List.mem_of_getElem? get⟩))
  have result := checks.projectedType parent x use (closed parent x) b
    (descend sub (.function r xs b b hb (.self b))) t part
  rw [PartTypes.header_consts] at result
  exact result

private theorem exchange_at {input : Except Miss Found} {exchange : String → Bool}
    {cut : Option (List TyW × List TyW × TyW)}
    {project : List TyW → Option (List XArg)} {owner : Option Nat}
    {row : Point × Option Nat × LocatedQuestion}
    (h : (do
      let .ok (.target (.prelude n _) _) := input | none
      guard (exchange n)
      let (_, items, _) ← cut
      let some [.ty t] := project items | none
      return (pt, owner, ⟨.value t, .exchangeOperand, .targ⟩, s) :
        Option (Point × Option Nat × LocatedQuestion)) = some row) :
    ∃ qualifier items tail t, cut = some (qualifier, items, tail) ∧ project items = some [.ty t] ∧
      row = (pt, owner, ⟨.value t, .exchangeOperand, .targ⟩, s) := by
  rcases input with miss | found
  · cases h
  rcases found with l | ⟨target, cls⟩
  · cases h
  rcases target with m | ⟨r, d⟩ | ⟨r, d, v⟩ | ⟨n, dom⟩
  · cases h
  · cases h
  · cases h
  dsimp only at h
  cases en : exchange n with
  | false => rw [en] at h; cases h
  | true =>
    rw [en] at h
    cases cut with
    | none => cases h
    | some args =>
      obtain ⟨qualifier, items, tail⟩ := args
      change (match project items with
        | some [.ty t] => some (pt, owner, PlaceQuestion.mk (.value t) .exchangeOperand .targ, s)
        | _ => none) = some row at h
      split at h <;> try contradiction
      refine ⟨qualifier, items, tail, _, rfl, ?_, (Option.some.inj h).symm⟩
      assumption

theorem Correspondence.exchanges (corr : Correspondence sc) (encoding : ArgumentEncoding)
    (checks : UseChecks sc) (closed : ∀ site x, UseBindings sc site x) :
    RawExchangeTypes sc (Inventory.ofProgram sc.pr sc.l3 sc.p) := by
  intro pt owner question site mem t placed
  unfold rawExchanges at mem
  obtain ⟨⟨j, x, s, q, k, a, rest⟩, pos, read⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, _, _, _, splitItems, one, eq⟩ := exchange_at
    (input := lookup sc (fnArgUse q x s)) (exchange := sc.l3.exchange)
    (cut := fnArgumentItems k a rest) (project := fun ws => (expandArgs sc x s ws).1)
    (pt := x) (s := s) read
  cases eq
  cases placed
  exact corr.operand encoding checks closed (indexed_iff.mp pos) splitItems one

end Kernel.L3.ArgumentExpansion
