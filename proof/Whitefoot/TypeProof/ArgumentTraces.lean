module

public import Whitefoot.TypeProof.ArgumentOccurrences
public import Whitefoot.TypeProof.ArgumentCallables

/-! # Tracing raw function arguments through expansion

A raw function token comes with the entire suffix of its source row.
The suffix after the current item is arbitrary here, so descending into
a nested item does not change the list selected at the original token. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (TyW WTok Site DeclView)

variable {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path}
    {w rest pre : TyW} {ws qualifier : List TyW} {xs ys : List Argument}
    {k a : Nat}

theorem token_in_append {left right : TyW} {t : WTok}
    (eq : left ++ right = pre ++ t :: rest) :
    (∃ suffix, left = pre ++ t :: suffix ∧ rest = suffix ++ right) ∨
    (∃ before, pre = left ++ before ∧ right = before ++ t :: rest) := by
  induction left generalizing pre with
  | nil => exact .inr ⟨pre, rfl, eq⟩
  | cons x left ih =>
    cases pre with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inl ⟨left, rfl, rfl⟩
    | cons y pre =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      rcases ih tail with ⟨suffix, rfl, rfl⟩ | ⟨before, rfl, rfl⟩
      · exact .inl ⟨suffix, rfl, rfl⟩
      · exact .inr ⟨before, rfl, rfl⟩

/-- A binder spelling can never contain a function argument. -/
private theorem names_only (names : ∀ w ∈ ws, ∃ n, itemName w = some n) :
    WTok.fnArg q k a ∉ ws.flatten := by
  intro mem
  obtain ⟨w, hw, h⟩ := List.mem_flatten.mp mem
  obtain ⟨n, hit⟩ := names w hw
  unfold itemName at hit
  split at hit <;> first | contradiction | simp at h

structure Tracked (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) (xs : List Argument) : Prop where
  read : Expands sc pt s ws xs
  tracks : Tracks sc pt s ws xs

theorem Tracked.noCallbacks (read : Expands sc pt s ws xs)
    (absent : ∀ q k a, WTok.fnArg q k a ∉ ws.flatten) : Tracked sc pt s ws xs := by
  refine ⟨read, ?_⟩
  intro pre q k a rest eq
  exact (absent q k a (by rw [eq]; simp)).elim

theorem Tracked.nil (sc : NameScope) (pt : Point) (s : Site) : Tracked sc pt s [] [] :=
  .noCallbacks (.nil ..) (by simp)

theorem Tracked.cons (first : Tracked sc pt s [w] xs) (more : Tracked sc pt s ws ys) :
    Tracked sc pt s (w :: ws) (xs ++ ys) := by
  refine ⟨.append _ _ _ _ _ _ _ first.read more.read, ?_⟩
  intro pre q k a rest eq suffix qual items tail cut nonempty start
  rw [List.flatten_cons] at eq
  rcases token_in_append eq with ⟨after, left, rfl⟩ | ⟨before, _, right⟩
  · rw [List.append_assoc] at cut
    obtain ⟨r, args, ex, child⟩ := first.tracks pre q k a after (by simpa using left)
      _ _ _ _ cut nonempty start
    exact ⟨r, args, ex, Callback.first first.read child⟩
  · obtain ⟨r, args, ex, child⟩ := more.tracks before q k a rest right
      _ _ _ _ cut nonempty (start + w.length)
    exact ⟨r, args, ex, Callback.later first.read child⟩

/-- An introduction forwards names. Its generated functions have no
raw occurrences in the token stream of the application. -/
theorem Tracked.forward (read : Expands sc pt s [.name q k :: ws.flatten] xs)
    (names : ∀ w ∈ ws, ∃ n, itemName w = some n) :
    Tracked sc pt s [.name q k :: ws.flatten] xs := by
  apply Tracked.noCallbacks read
  intro path n m
  simpa using (names_only (q := path) (k := n) (a := m) names)

/-- A parameter head may forget its actuals, but only after FN-2
has established that the children contribute zero positions. -/
theorem Tracked.typeName {parent : Argument}
    (read : Expands sc pt s [.name q k :: ws.flatten] [parent])
    (children : Tracked sc pt s ws xs)
    (outer : (∃ d, parent = .nominal d xs) ∨ xs = []) :
    Tracked sc pt s [.name q k :: ws.flatten] [parent] := by
  refine ⟨read, ?_⟩
  intro pre path n m rest eq suffix qual items tail cut nonempty start
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at eq
  cases pre with
  | nil => cases eq
  | cons t pre =>
    obtain ⟨r, args, ex, child⟩ := children.tracks pre path n m rest (List.cons.inj eq).2
      _ _ _ _ cut nonempty (start + 1)
    rcases outer with node | rfl
    · exact ⟨r, args, ex, Callback.under read (.inl node) child⟩
    · obtain ⟨i, _, _, _, _, _, _, bad, _⟩ := child
      simp at bad

theorem Tracked.callable {f : Argument}
    (node : FunctionNode sc pt s q qualifier ws xs f)
    (complete : ∀ w ∈ qualifier ++ ws, SourceRecord.arguments 1 w = true)
    (names : ∀ w ∈ qualifier, ∃ n, itemName w = some n)
    (children : Tracked sc pt s ws xs) :
    Tracked sc pt s [.fnArg q ws.length qualifier.length :: (qualifier ++ ws).flatten] [f] := by
  refine ⟨node.1, ?_⟩
  intro pre path n m rest eq suffix qual items tail cut nonempty start
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at eq
  cases pre with
  | nil =>
    cases eq
    rw [Prefix.callable complete] at cut
    cases cut
    obtain ⟨r, rfl⟩ := node.2.2 nonempty
    exact ⟨r, xs, children.read, 0, start, _, 0, _, [],
      .first _ _ _ _ _ node.1 (by simp), rfl, .self _⟩
  | cons t pre =>
    have inner := (List.cons.inj eq).2
    rw [List.flatten_append] at inner
    rcases token_in_append inner with ⟨_, left, _⟩ | ⟨before, _, right⟩
    · exact (names_only (q := path) (k := n) (a := m) names (by rw [left]; simp)).elim
    have actual : ws ≠ [] := by
      rintro rfl
      simp at right
    obtain ⟨r, root⟩ := node.2.2 actual
    obtain ⟨target, args, ex, child⟩ := children.tracks before path n m rest right
      _ _ _ _ cut nonempty (start + 1 + qualifier.flatten.length)
    exact ⟨target, args, ex, Callback.under node.1 (.inr ⟨r, root⟩) child⟩

private theorem in_flatten (eq : ws.flatten = pre ++ WTok.fnArg q k a :: rest) :
    ∃ item ∈ ws, ∃ before after suffix : TyW,
      item = before ++ WTok.fnArg q k a :: after ∧ rest = after ++ suffix := by
  induction ws generalizing pre with
  | nil => simp at eq
  | cons w ws ih =>
    rw [List.flatten_cons] at eq
    rcases token_in_append eq with ⟨after, left, rfl⟩ | ⟨_, _, right⟩
    · exact ⟨w, List.mem_cons_self, pre, after, _, left, rfl⟩
    · obtain ⟨item, mem, found⟩ := ih right
      exact ⟨item, List.mem_cons_of_mem _ mem, found⟩

/-- Initializers are one raw row, but only the individual arguments
are written items. The constructor is never the function token. -/
private theorem raw_item {d : DeclView}
    (row : (pt, pre ++ WTok.fnArg q k a :: rest, s) ∈ rawItems d) :
    ∃ item before after suffix : TyW, (pt, item, s) ∈ expansionItems d ∧
      item = before ++ WTok.fnArg q k a :: after ∧ rest = after ++ suffix := by
  rcases List.mem_append.mp row with hit | init
  · exact ⟨_, pre, rest, [], List.mem_append_left _ hit, rfl, (List.append_nil _).symm⟩
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp init
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, body, rfl⟩ := eq
  cases pre with
  | nil => cases body
  | cons t pre =>
    obtain ⟨item, mem, before, after, suffix, found⟩ := in_flatten (List.cons.inj body).2
    exact ⟨item, before, after, suffix, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨c, hc, List.mem_map.mpr ⟨item, mem, rfl⟩⟩), found⟩

/-- A removed reference wrapper is one token and cannot be a function.
The original suffix, including any later arguments, stays untouched. -/
private theorem referent_token (sc : NameScope) (pt : Point) (s : Site)
    (eq : w = pre ++ WTok.fnArg q k a :: rest) :
    ∃ before : TyW, (referentItems sc pt s w).flatten = before ++ WTok.fnArg q k a :: rest := by
  have whole : ∃ before : TyW, [w].flatten = before ++ WTok.fnArg q k a :: rest :=
    ⟨pre, by simpa using eq⟩
  unfold referentItems
  split
  · cases pre with
    | nil => cases eq
    | cons t pre => exact ⟨pre, by simpa using (List.cons.inj eq).2⟩
  · split
    · split
      · rename_i items take
        have cut := Selection.partition_items take
        rw [List.append_nil] at cut
        cases pre with
        | nil => cases eq
        | cons t pre => exact ⟨pre, cut.trans (List.cons.inj eq).2⟩
      · exact whole
    · exact whole
  · exact whole

theorem correspondence (lists : WrittenExpansions sc) : Correspondence sc := by
  intro j pt site q k a rest token qual items tail cut nonempty
  obtain ⟨rows, later, s, pre, stream, _, _⟩ := raw_at token
  have row : (pt, pre ++ WTok.fnArg q k a :: rest, s) ∈ rawItems sc.d := by
    rw [stream]
    simp
  obtain ⟨w, before, after, suffix, written, eq, rfl⟩ := raw_item row
  obtain ⟨xs, read, _, track⟩ := lists pt s w (.inl written)
  obtain ⟨start, origin⟩ := referent_token sc pt s eq
  let tok := w.length - (referentItems sc pt s w).flatten.length
  obtain ⟨r, args, inner, cb⟩ :=
    track written start q k a after origin suffix qual items tail cut nonempty tok
  exact ⟨args, s, w, xs, tok, r, expansion_at inner site, .inl written, read, cb⟩

end Kernel.L3.ArgumentExpansion

namespace Kernel

/-- The argument proof retains the raw callback path alongside the list.
Use the ordinal at the original site, then apply the scope judgment to
the enclosing argument at the parent site. -/
theorem rawExchangeSources_of (ea : ExpandedArguments) (verdicts : ModuleVerdictSources) :
    RawExchangeSources := by
  intro pr l3 sel p u passed m hm f d hd
  let sc := NameScope.of pr l3 p m f d
  have pass := (verdicts pr l3 sel p u passed).1.arguments
  have app := (ea.1 pr l3 p m hm (pass m hm).1).2 f d hd
  have lists := (app.complete pass passed.source.shape).1
  have valid := passed.source.genericParams (sc := sc) hd
  exact (L3.ArgumentExpansion.correspondence lists).exchanges ea.2.2.2.2.2
    (app.kinds pass).uses (passed.source.useBindings (sc := sc) valid)

end Kernel
