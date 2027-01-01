module

public import Whitefoot.ReadProgram.CallRecords
public import Whitefoot.DescribeProof.Forms.Params

/-! # The first callee token through rewriting -/

@[expose] public section

namespace Kernel.ReadRecords

open DeliveryProof Ebnf

/-- A package name may precede the member. In all other alternatives
the first token is a direct child of the callee. -/
theorem callee_first {ks : List Tree} (h : Good (.node "callee" ks)) :
    ∃ t rest, ks = .leaf t :: rest ∨ ∃ more, ks = .node "pack_use" (.leaf t :: more) :: rest := by
  have s := h.rhs (q := "callee") rfl (e := .alt [.term .opname,
    .seq [.term .ident, .opt (.seq [k "::", r "callee_path"])],
    .seq [.alt [k "pkg", k "std"], k "::", r "callee_path"],
    .seq [r "pack_use", .opt (.seq [k "::", .alt [.term .ident, .term .typeid]])]]) (by decide +kernel)
  change Shapes _ ks at s
  obtain ⟨x, hx, hs⟩ := inv_alt s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · obtain ⟨t, rfl, _⟩ := inv_term hs
    exact ⟨t, [], .inl rfl⟩
  · obtain ⟨t, rest, rfl, _, _⟩ := seq_term hs
    exact ⟨t, rest, .inl rfl⟩
  · obtain ⟨a, b, rfl, ha, _⟩ := inv_seqCons hs
    obtain ⟨y, hy, term⟩ := inv_alt ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> obtain ⟨t, rfl, _⟩ := inv_term term <;> exact ⟨t, b, .inl rfl⟩
  · obtain ⟨ls, rest, rfl, _⟩ := seq_ref hs
    have mem : Tree.node "pack_use" ls ∈ (Tree.node "callee" (.node "pack_use" ls :: rest)).kids :=
      List.mem_cons_self
    have good := h.kid mem (by change "pack_use" ≠ ""; decide)
    have pack := good.rhs (q := "pack_use") rfl (e := .seq [.term .typeid, .opt (r "targs")])
      (by decide +kernel)
    change Shapes _ ls at pack
    obtain ⟨t, more, rfl, _, _⟩ := seq_term pack
    exact ⟨t, rest, .inr ⟨more, rfl⟩⟩

theorem call_prefix {ks : List Tree} (h : Good (.node "call" ks)) :
    ∃ cs rest, ks = .node "callee" cs :: rest ∨
      ∃ t : Tok, (t.text = "musttail" ∨ t.text = "spawn") ∧ ks = .leaf t :: .node "callee" cs :: rest := by
  have shape := h.rhs (q := "call") rfl (e := .seq [.opt (.alt [k "musttail", k "spawn"]),
    r "callee", .opt (.seq [k "::", r "targs"]), k "(",
    .opt (.alt [r "atom_list", r "fieldinit_list"]), k ")"]) (by decide +kernel)
  change Shapes _ ks at shape
  rcases seq_opt shape with plain | ⟨a, b, rfl, marker, body⟩
  · obtain ⟨cs, rest, rfl, _⟩ := seq_ref plain
    exact ⟨cs, rest, .inl rfl⟩
  obtain ⟨cs, rest, rfl, _⟩ := seq_ref body
  obtain ⟨x, hx, term⟩ := inv_alt marker
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · obtain ⟨t, rfl, word⟩ := inv_term term
    exact ⟨cs, rest, .inr ⟨t, .inl (text_of_fixed word), rfl⟩⟩
  · obtain ⟨t, rfl, word⟩ := inv_term term
    exact ⟨cs, rest, .inr ⟨t, .inr (text_of_fixed word), rfl⟩⟩

end Kernel.ReadRecords

namespace Kernel.ReadProgram

private theorem leaf_span (e : Setting) (t : Tok) :
    ∃ u, (leafOut e t).toks = [u] ∧ u.start = t.start ∧ u.stop = t.stop := by
  unfold leafOut
  split
  · split <;> exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl⟩

private theorem pack_start (e : Setting) (a : Around) (fuel : Nat) (t : Tok) (more : List Tree) :
    ∃ u tail, (rewrite e fuel a (.node "pack_use" (.leaf t :: more))).toks = u :: tail ∧
      u.start = t.start := by
  cases fuel with
  | zero => exact ⟨t, _, rfl, rfl⟩
  | succ fuel =>
    obtain ⟨u, eq, start, _⟩ := leaf_span e t
    refine ⟨u, ?_⟩
    simp [rewrite, Out.join, eq, start]

/-- The ordinary rewrite of a prelude callee preserves its start even
if type arguments in the rest of the name change length. -/
theorem callee_start {ks : List Tree} (good : ReadRecords.Good (.node "callee" ks))
    (e : Setting) (a : Around) (fuel : Nat) :
    ∃ t u tail, (Tree.node "callee" ks).tokens.head? = some t ∧
      (rewrite e fuel a (.node "callee" ks)).toks = u :: tail ∧ u.start = t.start := by
  obtain ⟨t, rest, rfl | ⟨more, rfl⟩⟩ := ReadRecords.callee_first good
  · cases fuel with
    | zero => exact ⟨t, t, _, rfl, rfl, rfl⟩
    | succ fuel =>
      obtain ⟨u, eq, start, _⟩ := leaf_span e t
      refine ⟨t, u, ?_⟩
      simp [rewrite, Out.join, eq, start, Tree.tokens, Tree.tokensList]
  · cases fuel with
    | zero => exact ⟨t, t, _, rfl, rfl, rfl⟩
    | succ fuel =>
      obtain ⟨u, tail, eq, start⟩ := pack_start e a fuel t more
      refine ⟨t, u, ?_⟩
      rw [rewrite]
      simp [clauseProductions, Out.join, eq, start, Tree.tokens, Tree.tokensList]

/-- A single installed name in place of a qualified callee has the
same first byte, even though its stop covers the complete path. -/
theorem instance_start {ks : List Tree} (good : ReadRecords.Good (.node "callee" ks))
    (name : String) :
    ∃ t u, (Tree.node "callee" ks).tokens.head? = some t ∧
      (inPlace (Tree.node "callee" ks).tokens [(.lower, name)]).toks = [u] ∧ u.start = t.start := by
  obtain ⟨t, rest, rfl | ⟨more, rfl⟩⟩ := ReadRecords.callee_first good <;>
    exact ⟨t, _, rfl, rfl, rfl⟩

private theorem marker_kept (e : Setting) (t : Tok)
    (word : t.text = "musttail" ∨ t.text = "spawn") : (leafOut e t).toks = [t] := by
  have noSuffix : splitSuffix t.text.toList = none := by
    rcases word with h | h <;> rw [h] <;> decide +kernel
  have parts : ReadRecords.literalParts t = (t.text, []) := by
    unfold ReadRecords.literalParts
    cases t.shape <;> simp only [noSuffix]
  unfold leafOut
  rw [parts]
  cases e.inst <;> rfl

private def StartsAt (ks : List Tree) (t : Tok) (out : Out) : Prop :=
  ∃ u : Tok, ∃ tail, out.toks =
    (ks.takeWhile (·.prod != "callee")).flatMap Tree.tokens ++ u :: tail ∧ u.start = t.start

private theorem joined_start {ks cs : List Tree} (good : ReadRecords.Good (.node "call" ks))
    (child : ReadRecords.child? (.node "call" ks) "callee" = some (.node "callee" cs))
    {t : Tok} (head : (Tree.node "callee" cs).tokens.head? = some t)
    (e : Setting) (a : Around) (fuel : Nat) :
    StartsAt ks t (Out.join (ks.map (rewrite e fuel a))) := by
  obtain ⟨v, u, tail, first, eq, start⟩ := callee_start (good.child child).good e a fuel
  cases Option.some.inj (first.symm.trans head)
  obtain ⟨ls, rest, rfl | ⟨marker, word, rfl⟩⟩ := ReadRecords.call_prefix good
  · change some (Tree.node "callee" ls) = some (.node "callee" cs) at child
    cases child
    refine ⟨u, tail ++ (Out.join (rest.map (rewrite e fuel a))).toks, ?_, start⟩
    simp [Out.join, eq, Tree.prod]
  · change some (Tree.node "callee" ls) = some (.node "callee" cs) at child
    cases child
    refine ⟨u, tail ++ (Out.join (rest.map (rewrite e fuel a))).toks, ?_, start⟩
    rw [List.map_cons, rewrite]
    simp [Out.join, eq, Tree.prod, Tree.tokens, marker_kept e marker word]

private theorem app_toks (x y : Out) : (x ++ y).toks = x.toks ++ y.toks := rfl
private theorem app_unread (x y : Out) : (x ++ y).unread = x.unread ++ y.unread := rfl

private theorem replaced_start {ks cs : List Tree} {t : Tok} (word : Word) (ws : List Word) (rest : Out)
    (head : (Tree.node "callee" cs).tokens.head? = some t) :
    StartsAt ks t (({ toks := (ks.takeWhile (·.prod != "callee")).flatMap Tree.tokens } : Out) ++
      inPlace (Tree.node "callee" cs).tokens (word :: ws) ++ rest) := by
  simp [StartsAt, app_toks, inPlace, head]

/-- The callee follows the original marker in the output of the entire
call. Replacing a qualified name can also remove explicit type arguments. -/
theorem rewrite_call_start {ks : List Tree} {e : Setting} {a : Around} {fuel : Nat}
    (good : ReadRecords.Good (.node "call" ks))
    (quiet : (rewrite e (fuel + 1) a (.node "call" ks)).unread = []) :
    ∃ t u : Tok, ∃ tail, CalleeAt (.node "call" ks) t ∧
      (rewrite e (fuel + 1) a (.node "call" ks)).toks =
        (ks.takeWhile (·.prod != "callee")).flatMap Tree.tokens ++ u :: tail ∧ u.start = t.start := by
  obtain ⟨c, hit, _⟩ := ReadRecords.readCall_ok (w := e.at) good rfl
  obtain ⟨callee, found⟩ := good.has (q := "call") rfl "callee" (by decide +kernel)
  have part := good.child found
  obtain ⟨cs, rfl⟩ := FormsProof.node_of_prod (by decide) part.prod
  obtain ⟨t, _, head, _, _⟩ := instance_start part.good ""
  have token : CalleeAt (.node "call" ks) t :=
    ⟨rfl, _, part.mem, part.good, part.prod, List.mem_of_head? head⟩
  suffices start : StartsAt ks t (rewrite e (fuel + 1) a (.node "call" ks)) by
    obtain ⟨u, tail, eq, same⟩ := start
    exact ⟨t, u, tail, token, eq, same⟩
  rw [rewrite] at quiet ⊢
  simp [hit, found, clauseProductions] at quiet ⊢
  generalize calleeOf e.scope none c = result at quiet ⊢
  cases result with
  | none => simp [Setting.report] at quiet
  | some target =>
    cases target with
    | prelude | op => exact joined_start good found head _ _ _
    | construct id v =>
      simp only [app_unread, List.append_eq_nil_iff] at quiet
      have emitted : ∃ w ws, constructionOut e (.node "callee" cs) id v =
          inPlace (Tree.node "callee" cs).tokens (w :: ws) := by
        have clean := quiet.1.2
        dsimp only [constructionOut] at clean ⊢
        generalize (ReadRecords.partsOf (.node "callee" cs)).pack.bind
          (ReadRecords.child? · "targs") = list at clean ⊢
        generalize list.bind (closedArguments e) = args at clean ⊢
        cases list <;> cases args
        · cases id <;> cases v <;> exact ⟨_, _, rfl⟩
        · cases id <;> cases v <;> exact ⟨_, _, rfl⟩
        · simp [Setting.report] at clean
        · cases id <;> cases v <;> exact ⟨_, _, rfl⟩
      obtain ⟨w, ws, eq⟩ := emitted
      simp only [eq]
      exact replaced_start w ws _ head
    | source | formal | member =>
      cases called : e.called c with
      | some j => exact replaced_start _ _ _ head
      | none => simp [called, Setting.report] at quiet

/-- Keep the exact prefix and suffix around a rewrite. An occurrence is
retained even if another child emits the same tokens. -/
private theorem join_child {ks : List Tree} {k : Tree} {f : Tree → Out}
    (mem : k ∈ ks) (quiet : (Out.join (ks.map f)).unread = []) :
    (f k).unread = [] ∧ ∃ pre post, (Out.join (ks.map f)).toks = pre ++ (f k).toks ++ post := by
  refine ⟨List.flatMap_eq_nil_iff.mp quiet _ (List.mem_map.mpr ⟨k, mem, rfl⟩), ?_⟩
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
  exact ⟨(Out.join (xs.map f)).toks, (Out.join (ys.map f)).toks, by simp [Out.join]⟩

private theorem child_rewrite {p q : String} {ks ls : List Tree} {e : Setting}
    {a : Around} {fuel : Nat} {n : Tree}
    (good : ReadRecords.Good (.node p ks)) (mem : Tree.node q ls ∈ ks)
    (valid : ReadRecords.Good (.node q ls)) (ne : (Tree.node q ls).prod ≠ "")
    (sub : DeliveryProof.Desc n (.node q ls)) (kind : n.prod = "call")
    (quiet : (rewrite e (fuel + 1) a (.node p ks)).unread = []) :
    ∃ b pre post, (rewrite e fuel b (.node q ls)).unread = [] ∧
      (rewrite e (fuel + 1) a (.node p ks)).toks =
        pre ++ (rewrite e fuel b (.node q ls)).toks ++ post := by
  have inside := valid.subtree sub
  unfold Tree.subtrees at inside
  obtain ⟨ty, args, path, atom, suffix_, call, const_, base, range_⟩ :=
    enclosing_call good mem valid ne inside kind
  have mapped : ∃ f : Tree → Out, ∃ b, rewrite e (fuel + 1) a (.node p ks) =
      Out.join (ks.map f) ∧ f (.node q ls) = rewrite e fuel b (.node q ls) := by
    rw [rewrite]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ty, args, path, atom, suffix_,
      call, const_, base, range_, false_and, false_or, or_false, ↓reduceIte]
    split
    · exact ⟨_, _, rfl, rfl⟩
    split
    · exact ⟨_, _, rfl, rfl⟩
    split <;> exact ⟨_, _, rfl, rfl⟩
  obtain ⟨f, b, eq, child⟩ := mapped
  rw [eq] at quiet ⊢
  obtain ⟨clean, pre, post, toks⟩ := join_child mem quiet
  rw [child] at clean toks
  exact ⟨b, pre, post, clean, toks⟩

/-- Descend through the actual production rewrite, including the special
handling of let statements, match arms and contract binders. -/
theorem rewrite_contains_call {d : Tree} {ck : List Tree} {e : Setting} {a : Around} {fuel : Nat}
    (good : ReadRecords.Good d) (sub : DeliveryProof.Desc (.node "call" ck) d)
    (quiet : (rewrite e fuel a d).unread = []) :
    ∃ b depth pre post, ReadRecords.Good (.node "call" ck) ∧
      (rewrite e (depth + 1) b (.node "call" ck)).unread = [] ∧
      (rewrite e fuel a d).toks =
        pre ++ (rewrite e (depth + 1) b (.node "call" ck)).toks ++ post := by
  induction fuel generalizing d a with
  | zero =>
    cases d with
    | leaf => cases sub
    | node => simp [rewrite, Setting.report] at quiet
  | succ fuel ih =>
    cases sub with
    | refl => exact ⟨a, fuel, [], [], good, quiet, by simp⟩
    | @kid k p ks mem inside =>
      rcases good.below mem with ⟨t, rfl⟩ | valid
      · cases inside
      have ne : k.prod ≠ "" := by
        obtain ⟨r, prod, _⟩ := valid.derived
        intro eq
        have missing : production? "" = none := by decide +kernel
        rw [eq, missing] at prod
        contradiction
      cases k with
      | leaf => cases inside
      | node q ls =>
        obtain ⟨b, pre, post, clean, eq⟩ := child_rewrite good mem valid ne inside rfl quiet
        obtain ⟨c, depth, xs, ys, gc, ok, out⟩ := ih valid inside clean
        exact ⟨c, depth, pre ++ xs, ys ++ post, gc, ok, by rw [eq, out]; simp⟩

private theorem kid_token {n k : Tree} {a : Tok} (kid : k ∈ n.kids)
    (mem : a ∈ k.tokens) : a ∈ n.tokens := by
  cases n with
  | leaf => cases kid
  | node => exact DeliveryProof.mem_tokensList.mpr ⟨k, kid, mem⟩

private theorem declaration_bound {src : SourceProgram} {f : Modules.FileId}
    {d : Modules.DeclView} {root : Tree} {a : Tok}
    (decl : declarationNode (ReadRecords.treesOf src .source) f d = some root)
    (mem : a ∈ root.tokens) : ∃ r ∈ src.records, a.start < r.2.2.length := by
  unfold declarationNode at decl
  obtain ⟨tree, hit, picked⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨item, hi, hn⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some picked)
  have token := kid_token hi (kid_token hn mem)
  obtain ⟨⟨file, kind, bs⟩, record, eq⟩ :=
    List.mem_filterMap.mp (ReadRecords.mem_of_lookup hit)
  refine ⟨_, record, ?_⟩
  dsimp only at eq
  split at eq
  · obtain ⟨t, built, same⟩ := Option.map_eq_some_iff.mp eq
    cases same
    unfold ReadRecords.treeOf at built
    split at built
    · rename_i _ _ run
      cases built
      exact Declarations.token_bound run token
    · cases built
  · cases eq

/-- The numbered token in the parsed declaration decodes to the original
call site. Neither a byte bound nor a decoding equation is an input. -/
theorem RecordBody.ReturnTree.numbered_site {g : Given} {src : SourceProgram}
    {r : RecordBody} {stmt : Modules.StmtW} {w : ReadRecords.Where} {n e : Tree}
    {ck : List Tree} {c : Modules.CallW} {entry : OuterCall} {a b t : Tok}
    {u : Piece} {d : Tree} {i : Nat}
    (tree : r.ReturnTree src stmt w n e)
    (child : ReadRecords.child? e "call" = some (.node "call" ck))
    (span : c.site = ReadRecords.nodeSpan w.file (.node "call" ck))
    (mem : entry ∈ (outerOf (builtOf g src)).calls)
    (caller : entry.caller = (builtOf g src).parts.name r.caller.inst)
    (token : CalleeAt (.node "call" ck) a)
    (unit : (u, some d) ∈ (builtOf g src).units)
    (out : u.out.toks[i]? = some b) (start : b.start = a.start)
    (parsed : d.tokens[i]? = some t) (key : entry.offset = t.start) :
    c.site = entry.site := by
  apply tree.linked_site child span mem caller token
  obtain ⟨_, _, _, root, decl, good, _, below⟩ := tree
  have sub := good.subtree (ReadRecords.child_desc below (List.mem_of_find?_eq_some child))
  unfold Tree.subtrees at sub
  obtain ⟨file, record, bound⟩ := declaration_bound decl (subtree_token sub token.token)
  obtain ⟨v, index, decode⟩ := built_token_at unit out
  cases Option.some.inj (index.symm.trans parsed)
  rw [key, ← start]
  exact decode file record (by rw [start]; exact bound)

end Kernel.ReadProgram
