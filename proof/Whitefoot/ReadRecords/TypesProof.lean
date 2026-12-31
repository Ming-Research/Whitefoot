module

public import Whitefoot.ReadRecords.Facts

/-!
# Types, arguments and callees meet the source format

`Typed` is what holds of a type or an argument a reader gives: its tokens
fill exactly one argument position, whatever follows them, and each path
among them is one name or a use.
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open Modules (FileId RecordView Site WTok TyW)
open L3.SourceRecord (token covered roleCovered tokensCovered typePath pathShape callablePath arguments typeTokens items)

/-! ## Prefix streams -/

/-- A stream that fills one argument position. -/
def Fills (ts : TyW) : Prop := ∀ m rest, arguments (m + 1) (ts ++ rest) = arguments m rest

theorem fills_flatten : ∀ {xs : List TyW}, (∀ x ∈ xs, Fills x) → ∀ m rest,
    arguments (m + xs.length) (xs.flatten ++ rest) = arguments m rest
  | [], _, m, rest => by simp
  | x :: xs, h, m, rest => by
    have e : m + (x :: xs).length = (m + xs.length) + 1 := by simp; omega
    rw [e, List.flatten_cons, List.append_assoc, h x (by simp)]
    exact fills_flatten (fun y hy => h y (by simp [hy])) m rest

theorem Fills.one {ts : TyW} (h : Fills ts) : arguments 1 ts = true := by
  have := h 0 []
  rw [List.append_nil] at this
  rw [this]
  simp [arguments]

theorem fills_items {xs : List TyW} (h : ∀ x ∈ xs, Fills x) : items xs = true :=
  List.all_eq_true.mpr fun x hx => (h x hx).one

theorem flatten_done {xs : List TyW} (h : ∀ x ∈ xs, Fills x) : arguments xs.length xs.flatten = true := by
  have := fills_flatten h 0 []
  rw [List.append_nil, Nat.zero_add] at this
  rw [this]
  simp [arguments]

theorem fills_name {q : Modules.Path} {xs : List TyW} (hq : typePath q = true) (h : ∀ x ∈ xs, Fills x) :
    Fills (.name q xs.length :: xs.flatten) := by
  intro m rest
  rw [List.cons_append, arguments]
  simp only [hq, Bool.true_and]
  exact fills_flatten h m rest

theorem fills_fn {q : Modules.Path} {own xs : List TyW} (hq : callablePath q own.length = true)
    (ho : ∀ x ∈ own, Fills x) (h : ∀ x ∈ xs, Fills x) :
    Fills (.fnArg q xs.length own.length :: (own.flatten ++ xs.flatten)) := by
  intro m rest
  rw [List.cons_append, arguments]
  simp only [hq, Bool.true_and]
  have := fills_flatten (xs := own ++ xs) (fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact ho x hx
    · exact h x hx) m rest
  rw [List.length_append, List.flatten_append] at this
  exact this

theorem fills_prim {kw : String} (h : (primTy kw).isSome = true) : Fills [.prim kw] := by
  intro m rest
  rw [List.cons_append, arguments]
  simp only [h, Bool.true_and, List.nil_append]

theorem fills_const {c : Modules.ConstW} (h : L3.SourceRecord.constArgument c = true) : Fills [.const c] := by
  intro m rest
  rw [List.cons_append, arguments]
  simp only [h, Bool.true_and, List.nil_append]

theorem covers_flatten {f : FileId} {r : RecordView} : ∀ {xs : List TyW},
    (∀ x ∈ xs, tokensCovered f r x = true) → tokensCovered f r xs.flatten = true
  | [], _ => rfl
  | x :: xs, h => by
    have a := h x (by simp)
    have b := covers_flatten fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold tokensCovered at a b ⊢
    rw [List.flatten_cons, List.all_append, a, b]
    rfl

theorem covers_append {f : FileId} {r : RecordView} {a b : TyW} (ha : tokensCovered f r a = true)
    (hb : tokensCovered f r b = true) : tokensCovered f r (a ++ b) = true := by
  unfold tokensCovered at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

theorem covers_name {f : FileId} {r : RecordView} {q : Modules.Path} {k : Nat} {ts : TyW}
    (h : covered f r .typeName q = true) (ht : tokensCovered f r ts = true) :
    tokensCovered f r (.name q k :: ts) = true := by
  unfold tokensCovered at ht ⊢
  rw [List.all_cons, ht, Bool.and_true]
  exact (role_type f r q).trans h

theorem covers_fn {f : FileId} {r : RecordView} {q : Modules.Path} {k a : Nat} {ts : TyW}
    (h : roleCovered f r (fnArgNameUse q none default) = true) (ht : tokensCovered f r ts = true) :
    tokensCovered f r (.fnArg q k a :: ts) = true := by
  unfold tokensCovered at ht ⊢
  rw [List.all_cons, ht, Bool.and_true]
  exact h

theorem toks_flatten (xs : List (List Spelled)) : spelledToks xs.flatten = (xs.map spelledToks).flatten := by
  unfold spelledToks
  exact List.map_flatten

/-- A type or an argument a reader gives. -/
structure Typed (f : FileId) (res : Got (List Spelled)) : Prop where
  fine : Fine f res.2
  fills : Fills (spelledToks res.1)
  covers : ∀ r, Within r res.2 → tokensCovered f r (spelledToks res.1) = true

/-- The arguments of a list, each apart. -/
structure TypedAll (f : FileId) (res : Got (List (List Spelled))) : Prop where
  fine : Fine f res.2
  fills : ∀ x ∈ res.1.map spelledToks, Fills x
  covers : ∀ r, Within r res.2 → ∀ x ∈ res.1.map spelledToks, tokensCovered f r x = true

theorem typed_none (f : FileId) : TypedAll f ([], {}) :=
  ⟨fine_empty f, fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

/-! ## Names -/

/-- Among names and their separators, the names are the words. -/
theorem names_ident {ks : List Tree} (h : ∀ k ∈ ks, Kid [.ident, .fixed "::"] [] k)
    (shaped : ∀ t, Tree.leaf t ∈ ks → t.shaped = true) : ∀ y ∈ pathNames (toksOf ks), Word y .ident := by
  intro y hy
  obtain ⟨m, ne⟩ := List.mem_filter.mp hy
  have m := mem_toksOf.mp m
  rcases h _ m with ⟨t, x, e, mx, s⟩ | ⟨_, _, _, no, _⟩
  · cases e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mx
    rcases mx with rfl | rfl
    · exact ⟨shaped _ m, s⟩
    · rw [text_of_fixed s] at ne
      simp at ne
  · cases no

theorem names_append (a b : List Tok) : pathNames (a ++ b) = pathNames a ++ pathNames b := by
  simp [pathNames]

theorem names_word {t : Tok} {x : Terminal} (h : Word t x) (no : token [x] "::" = false := by decide +kernel) :
    pathNames [t] = [t] := by
  have := h.ne no
  simp [pathNames, this]

theorem names_sep {t : Tok} (h : satisfies t (.fixed "::") = true) : pathNames [t] = [] := by
  simp [pathNames, text_of_fixed h]

theorem names_root {t : Tok} (h : Root t) : pathNames [t] = [t] := by
  rcases h with e | e | w
  · simp [pathNames, e]
  · simp [pathNames, e]
  · exact names_word w

/-- The first word of a path with a root. -/
theorem root_of {ks : List Tree} (h : Shapes (.alt [k "pkg", k "std", .term .ident]) ks)
    (shaped : ∀ t, Tree.leaf t ∈ ks → t.shaped = true) : ∃ t, ks = [.leaf t] ∧ Root t := by
  obtain ⟨x, hx, hs⟩ := inv_alt h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · obtain ⟨t, rfl, s⟩ := inv_term hs
    exact ⟨t, rfl, .inl (text_of_fixed s)⟩
  · obtain ⟨t, rfl, s⟩ := inv_term hs
    exact ⟨t, rfl, .inr (.inl (text_of_fixed s))⟩
  · obtain ⟨t, rfl, s⟩ := inv_term hs
    exact ⟨t, rfl, .inr (.inr ⟨shaped t (by simp), s⟩)⟩

theorem type_path_names {n : Tree} (h : Good n) (hq : n.prod = "type_path") :
    ∃ pre x, pathNames (leaves n) = pre ++ [x] ∧ Front pre ∧ Word x .typeid := by
  obtain ⟨ks, rfl, s⟩ := h.open hq (e := .seq [.alt [k "pkg", k "std", .term .ident], k "::",
    .star (.seq [.term .ident, k "::"]), .term .typeid]) (by decide +kernel)
  obtain ⟨a, b, rfl, ha, hb⟩ := inv_seqCons s
  obtain ⟨t, rfl, root⟩ := root_of ha (fun t m => h.leaf (List.mem_append_left _ m))
  obtain ⟨c, b, rfl, hc, hb⟩ := seq_term hb
  obtain ⟨m, b, rfl, hm, hb⟩ := inv_seqCons hb
  obtain ⟨x, b, rfl, hx, hb⟩ := seq_term hb
  cases inv_seqNil hb
  refine ⟨t :: pathNames (toksOf m), x, ?_, ⟨root, ?_⟩, ⟨h.leaf (by simp [Tree.kids]), hx⟩⟩
  · rw [leaves_node]
    have hx' : Word x .typeid := ⟨h.leaf (by simp [Tree.kids]), hx⟩
    have e : toksOf ([Tree.leaf t] ++ Tree.leaf c :: (m ++ [Tree.leaf x])) = [t] ++ ([c] ++ (toksOf m ++ [x])) := by simp
    rw [e, names_append, names_append, names_append, names_root root, names_sep hc, names_word hx']
    simp
  · exact names_ident (fun k' hk => kid_of hm k' hk) (fun t m' => h.leaf (by simp [Tree.kids, m']))

theorem pack_name {k' : Tree} (h : Good k') (hq : k'.prod = "pack_use") :
    ∃ x, packName k' = [x] ∧ Word x .typeid := by
  obtain ⟨x, hx⟩ := h.hasLeaf hq .typeid (by decide +kernel)
  exact ⟨x, by simp [packName, hx], h.word hx⟩

/-! ## Callees -/

theorem optional_member {ks : List Tree} (h : Shapes (.seq [r "pack_use", .opt (.seq [k "::", .alt [.term .ident, .term .typeid]])]) ks)
    (shaped : ∀ t, Tree.leaf t ∈ ks → t.shaped = true) :
    ∃ ls, ks = [.node "pack_use" ls] ∨ ∃ c m, ks = [.node "pack_use" ls, .leaf c, .leaf m] ∧
      satisfies c (.fixed "::") = true ∧ (Word m .ident ∨ Word m .typeid) := by
  obtain ⟨ls, b, rfl, hb⟩ := seq_ref h
  refine ⟨ls, ?_⟩
  rcases seq_opt hb with hb | ⟨a, b, rfl, ha, hb⟩
  · cases inv_seqNil hb
    exact .inl rfl
  · cases inv_seqNil hb
    obtain ⟨c, a1, rfl, hc, ha1⟩ := seq_term ha
    obtain ⟨a2, b2, rfl, ha2, hb2⟩ := inv_seqCons ha1
    cases inv_seqNil hb2
    obtain ⟨x, hx, hs⟩ := inv_alt ha2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨m, rfl, s⟩ := inv_term hs
      exact .inr ⟨c, m, by simp, hc, .inl ⟨shaped m (by simp), s⟩⟩
    · obtain ⟨m, rfl, s⟩ := inv_term hs
      exact .inr ⟨c, m, by simp, hc, .inr ⟨shaped m (by simp), s⟩⟩

theorem names_member {m : Tok} (h : Word m .ident ∨ Word m .typeid) : pathNames [m] = [m] := by
  rcases h with h | h <;> exact names_word h

/-- What the tail of a callee's path gives. -/
inductive Tail (n : Tree) (c : CalleeParts) : Prop where
  | group {k : Tree} : c.pack = some k → Good k → k.prod = "pack_use" → k.size + 1 ≤ n.size →
      (∀ y ∈ c.names, Word y .ident) → (∀ m ∈ c.member, Word m .ident ∨ Word m .typeid) → Tail n c
  | function : c.pack = none → c.member = none → c.names ≠ [] → (∀ y ∈ c.names, Word y .ident) → Tail n c

theorem pack_parts {p : String} {ks : List Tree} (h : Good (.node p ks)) (fuel : Nat)
    (s : Shapes (.seq [r "pack_use", .opt (.seq [k "::", .alt [.term .ident, .term .typeid]])]) ks) :
    ∃ k', (calleeParts (fuel + 1) (.node p ks)).pack = some k' ∧ Good k' ∧ k'.prod = "pack_use" ∧
      k'.size + 1 ≤ (Tree.node p ks).size ∧ (calleeParts (fuel + 1) (.node p ks)).names = [] ∧
      ∀ m ∈ (calleeParts (fuel + 1) (.node p ks)).member, Word m .ident ∨ Word m .typeid := by
  obtain ⟨ls, e | ⟨c, m, e, hc, hm⟩⟩ := optional_member s (fun t m => h.leaf m)
  · subst e
    have mem : Tree.node "pack_use" ls ∈ (Tree.node p [.node "pack_use" ls]).kids := by simp [Tree.kids]
    refine ⟨_, by simp [calleeParts, child?, Tree.kids, Tree.prod], h.kid mem (by simp [Tree.prod]), rfl,
      kid_size mem, ?_, ?_⟩
    · simp [calleeParts, child?, Tree.kids, Tree.prod]
    · simp [calleeParts, child?, Tree.kids, Tree.prod, leaves_node, pathNames]
  · subst e
    have mem : Tree.node "pack_use" ls ∈ (Tree.node p [.node "pack_use" ls, .leaf c, .leaf m]).kids := by simp [Tree.kids]
    have nm : pathNames (leaves (Tree.node p [.node "pack_use" ls, .leaf c, .leaf m])) = [m] := by
      rw [leaves_node]
      show pathNames ([c] ++ [m]) = [m]
      rw [names_append, names_sep hc, names_member hm]
      rfl
    refine ⟨_, by simp [calleeParts, child?, Tree.kids, Tree.prod], h.kid mem (by simp [Tree.prod]), rfl,
      kid_size mem, ?_, ?_⟩
    · simp [calleeParts, child?, Tree.kids, Tree.prod]
    · intro m' hm'
      simp only [calleeParts, child?, Tree.kids, Tree.prod, List.find?_cons, beq_self_eq_true, nm,
        List.head?_cons, Option.mem_def, Option.some.injEq] at hm'
      rw [← hm']
      exact hm

theorem tail_parts : ∀ (fuel : Nat) (n : Tree), Good n → n.prod = "callee_path" → n.tokens.length < fuel →
    Tail n (calleeParts fuel n)
  | 0, _, _, _, lt => by omega
  | fuel + 1, n, h, hq, lt => by
    obtain ⟨ks, rfl, s⟩ := h.open hq (e := .alt [.seq [.term .ident, .opt (.seq [k "::", r "callee_path"])],
      .seq [r "pack_use", .opt (.seq [k "::", .alt [.term .ident, .term .typeid]])]]) (by decide +kernel)
    obtain ⟨x, hx, hs⟩ := inv_alt s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨t, b, rfl, ht, hb⟩ := seq_term hs
      have wt : Word t .ident := ⟨h.leaf (by simp [Tree.kids]), ht⟩
      rcases seq_opt hb with hb | ⟨a, b, rfl, ha, hb⟩
      · cases inv_seqNil hb
        have nm : (calleeParts (fuel + 1) (.node "callee_path" [.leaf t])).names = [t] := by
          simp [calleeParts, child?, Tree.kids, Tree.prod, leaves_node, names_word wt]
        refine .function ?_ ?_ (by rw [nm]; simp) (by rw [nm]; simpa using wt)
        · simp [calleeParts, child?, Tree.kids, Tree.prod]
        · simp [calleeParts, child?, Tree.kids, Tree.prod]
      · cases inv_seqNil hb
        obtain ⟨c, a1, rfl, hc, ha1⟩ := seq_term ha
        obtain ⟨ls, a2, rfl, ha2⟩ := seq_ref ha1
        cases inv_seqNil ha2
        have mem : Tree.node "callee_path" ls ∈
            (Tree.node "callee_path" (.leaf t :: ([.leaf c, .node "callee_path" ls] ++ []))).kids := by simp [Tree.kids]
        have good := h.kid mem (by simp [Tree.prod])
        have len : (Tree.node "callee_path" ls).tokens.length < fuel := by
          simp [Tree.tokens, Tree.tokensList] at lt ⊢
          omega
        have ih := tail_parts fuel _ good rfl len
        have nm : pathNames [t, c] = [t] := by
          show pathNames ([t] ++ [c]) = [t]
          rw [names_append, names_word wt, names_sep hc]
          rfl
        have e : calleeParts (fuel + 1) (.node "callee_path" (.leaf t :: ([.leaf c, .node "callee_path" ls] ++ []))) =
            { calleeParts fuel (.node "callee_path" ls) with
              names := [t] ++ (calleeParts fuel (.node "callee_path" ls)).names } := by
          simp [calleeParts, child?, Tree.kids, Tree.prod, leaves_node, nm]
        rw [e]
        have sub := kid_size mem
        have all : ∀ {l : List Tok}, (∀ y ∈ l, Word y .ident) → ∀ y ∈ [t] ++ l, Word y .ident := by
          intro l hl y hy
          rcases List.mem_append.mp hy with hy | hy
          · rw [List.mem_singleton.mp hy]; exact wt
          · exact hl y hy
        cases ih with
        | group pk g pr sz nms mem => exact .group pk g pr (by omega) (all nms) mem
        | function pk mm _ nms => exact .function pk mm (by simp) (all nms)
    · obtain ⟨k', pk, g, pr, sz, nms, mem⟩ := pack_parts h fuel hs
      exact .group pk g pr sz (by rw [nms]; intro y hy; cases hy) mem

/-- The parts of a callee, and that its type arguments stand below it. -/
theorem callee_parts {n : Tree} (h : Good n) (hq : n.prod = "callee") :
    Parts (partsOf n) ∧ ∀ k, (partsOf n).pack = some k → Good k ∧ k.prod = "pack_use" ∧ k.size + 1 ≤ n.size := by
  obtain ⟨ks, rfl, s⟩ := h.open hq (e := .alt [.term .opname, .seq [.term .ident, .opt (.seq [k "::", r "callee_path"])],
    .seq [.alt [k "pkg", k "std"], k "::", r "callee_path"],
    .seq [r "pack_use", .opt (.seq [k "::", .alt [.term .ident, .term .typeid]])]]) (by decide +kernel)
  -- a root before the rest of the path
  have rooted : ∀ {t c : Tok} {ls : List Tree}, ks = [.leaf t, .leaf c, .node "callee_path" ls] →
      Root t → satisfies c (.fixed "::") = true →
      Parts (partsOf (.node "callee" ks)) ∧ ∀ k, (partsOf (.node "callee" ks)).pack = some k →
        Good k ∧ k.prod = "pack_use" ∧ k.size + 1 ≤ (Tree.node "callee" ks).size := by
    intro t c ls e root hc
    subst e
    have mem : Tree.node "callee_path" ls ∈ (Tree.node "callee" [.leaf t, .leaf c, .node "callee_path" ls]).kids := by
      simp [Tree.kids]
    have good := h.kid mem (by simp [Tree.prod])
    have nm : pathNames [t, c] = [t] := by
      show pathNames ([t] ++ [c]) = [t]
      rw [names_append, names_root root, names_sep hc]
      rfl
    have tl := tail_parts ((Tree.node "callee" [.leaf t, .leaf c, .node "callee_path" ls]).tokens.length)
      (.node "callee_path" ls) good rfl (by simp [Tree.tokens, Tree.tokensList]; try omega)
    have e : partsOf (.node "callee" [.leaf t, .leaf c, .node "callee_path" ls]) =
        { calleeParts ((Tree.node "callee" [.leaf t, .leaf c, .node "callee_path" ls]).tokens.length) (.node "callee_path" ls) with
          names := [t] ++ (calleeParts ((Tree.node "callee" [.leaf t, .leaf c, .node "callee_path" ls]).tokens.length)
            (.node "callee_path" ls)).names } := by
      unfold partsOf
      simp [calleeParts, child?, Tree.kids, Tree.prod, leaves_node, nm]
    rw [e]
    have sub := kid_size mem
    generalize calleeParts _ (Tree.node "callee_path" ls) = c' at tl ⊢
    cases tl with
    | @group k' pk g pr sz nms mm =>
      obtain ⟨x, hx, wx⟩ := pack_name g pr
      refine ⟨.group pk g pr hx wx ⟨root, nms⟩ mm, fun k hk => ?_⟩
      have : k' = k := Option.some.inj (pk.symm.trans hk)
      subst this
      exact ⟨g, pr, by omega⟩
    | function pk mm ne nms =>
      obtain ⟨pre, x, hp⟩ : ∃ pre x, c'.names = pre ++ [x] :=
        ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
      refine ⟨.function (pre := t :: pre) (x := x) pk mm (by simp [hp]) ⟨root, fun y hy => nms y (by simp [hp, hy])⟩
        (nms x (by simp [hp])), fun k hk => ?_⟩
      have hk : c'.pack = some k := hk
      rw [pk] at hk
      cases hk
  obtain ⟨x, hx, hs⟩ := inv_alt s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · obtain ⟨t, rfl, ht⟩ := inv_term hs
    have wt : Word t .opname := ⟨h.leaf (by simp [Tree.kids]), ht⟩
    have e : partsOf (.node "callee" [.leaf t]) = { names := [t] } := by
      unfold partsOf
      simp [calleeParts, child?, Tree.kids, Tree.prod, leaves_node, names_word wt]
    rw [e]
    exact ⟨.operation rfl rfl rfl wt, fun k hk => by cases hk⟩
  · obtain ⟨t, b, rfl, ht, hb⟩ := seq_term hs
    have wt : Word t .ident := ⟨h.leaf (by simp [Tree.kids]), ht⟩
    rcases seq_opt hb with hb | ⟨a, b, rfl, ha, hb⟩
    · cases inv_seqNil hb
      have e : partsOf (.node "callee" [.leaf t]) = { names := [t] } := by
        unfold partsOf
        simp [calleeParts, child?, Tree.kids, Tree.prod, leaves_node, names_word wt]
      rw [e]
      exact ⟨.function (pre := []) rfl rfl rfl trivial wt, fun k hk => by cases hk⟩
    · cases inv_seqNil hb
      obtain ⟨c, a1, rfl, hc, ha1⟩ := seq_term ha
      obtain ⟨ls, a2, rfl, ha2⟩ := seq_ref ha1
      cases inv_seqNil ha2
      exact rooted rfl (.inr (.inr wt)) hc
  · obtain ⟨a, b, rfl, ha, hb⟩ := inv_seqCons hs
    obtain ⟨t, rfl, root⟩ : ∃ t, a = [.leaf t] ∧ Root t := by
      obtain ⟨y, hy, ha1⟩ := inv_alt ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · obtain ⟨t, rfl, st⟩ := inv_term ha1
        exact ⟨t, rfl, .inl (text_of_fixed st)⟩
      · obtain ⟨t, rfl, st⟩ := inv_term ha1
        exact ⟨t, rfl, .inr (.inl (text_of_fixed st))⟩
    obtain ⟨c, b1, rfl, hc, hb1⟩ := seq_term hb
    obtain ⟨ls, b2, rfl, hb2⟩ := seq_ref hb1
    cases inv_seqNil hb2
    exact rooted rfl root hc
  · obtain ⟨k', pk, g, pr, sz, nms, mem⟩ := pack_parts h (Tree.node "callee" ks).tokens.length hs
    obtain ⟨x, hx, wx⟩ := pack_name g pr
    refine ⟨.group pk g pr hx wx ?_ mem, fun k hk => ?_⟩
    · show Front (calleeParts _ _).names
      rw [nms]
      trivial
    · have : k' = k := Option.some.inj (pk.symm.trans hk)
      subst this
      exact ⟨g, pr, sz⟩

/-! ## Const arguments -/

theorem constTerm_ok {t : Tok} (h : Word t .digits ∨ Word t .ident) :
    L3.SourceRecord.constTerm (constTerm t) = true := by
  unfold constTerm
  rcases h with h | h
  · rw [ite_eq_left h.sat]; rfl
  · rw [ite_eq_right (by rw [ident_digits h.sat]; exact Bool.false_ne_true)]
    exact token_of h (by simp)

theorem charsText_chars (cs : List Char) : (charsText cs).toList = cs := RenderInv.charsText_toList cs

/-- An operator's character and its mode spell it. -/
theorem operator_parts {s : String} (h : s.toList ≠ []) :
    (operatorParts s).1.length = 1 ∧ (operatorParts s).1 ++ (operatorParts s).2 = s := by
  unfold operatorParts
  cases hs : s.toList with
  | nil => exact absurd hs h
  | cons c cs =>
    dsimp only
    constructor
    · rw [← String.length_toList, charsText_chars]; rfl
    · apply String.toList_inj.mp
      rw [String.toList_append, charsText_chars, charsText_chars, hs]
      rfl

theorem infix_atoms {n : Tree} (h : Good n) (hq : n.prod = "infix_op") :
    ∃ o, leaves n = [o] ∧ (production? "infix_op").any (fun p => p.rhs.atoms.contains o.text) = true ∧ o.text.toList ≠ [] := by
  obtain ⟨p, hp, hs⟩ := h.derived
  rw [hq] at hp
  have alts : (production? "infix_op").any (fun p => match p.rhs with
      | .alt xs => xs.all fun
        | .term (.fixed s) => p.rhs.atoms.contains s && !s.toList.isEmpty
        | _ => false
      | _ => false) = true := by decide +kernel
  rw [hp] at alts ⊢
  simp only [Option.any_some] at alts ⊢
  split at alts
  · rename_i xs e
    rw [e] at hs
    obtain ⟨x, hx, hs⟩ := inv_alt hs
    have one := List.all_eq_true.mp alts x hx
    split at one
    · obtain ⟨t, eq, s⟩ := inv_term hs
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at one
      refine ⟨t, ?_, ?_⟩
      · unfold leaves; rw [eq]; rfl
      · rw [text_of_fixed s]; exact one
    · cases one
  · cases alts

theorem const_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "const") : Typed w.file (constItem w n) := by
  obtain ⟨ks, rfl, s⟩ := h.open hq (e := .seq [.alt [.term .digits, .term .ident],
    .opt (.seq [r "infix_op", .alt [.term .digits, .term .ident]])]) (by decide +kernel)
  have term : ∀ {a : List Tree}, Shapes (.alt [.term .digits, .term .ident]) a → (∀ k ∈ a, k ∈ ks) →
      ∃ t, a = [.leaf t] ∧ (Word t .digits ∨ Word t .ident) := by
    intro a ha sub
    obtain ⟨x, hx, hs⟩ := inv_alt ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨t, rfl, s⟩ := inv_term hs
      exact ⟨t, rfl, .inl ⟨h.leaf (sub _ (by simp)), s⟩⟩
    · obtain ⟨t, rfl, s⟩ := inv_term hs
      exact ⟨t, rfl, .inr ⟨h.leaf (sub _ (by simp)), s⟩⟩
  have fine : ∀ t : Tok, Fine w.file (if satisfies t .digits then {} else nameUse w .value t) := by
    intro t
    split
    · exact fine_empty _
    · exact nameUse_fine w _ t
  obtain ⟨a, b, e, ha, hb⟩ := inv_seqCons s
  obtain ⟨t, rfl, wt⟩ := term ha (fun k hk => by rw [e]; exact List.mem_append_left _ hk)
  rcases seq_opt hb with hb | ⟨c, b', e', hc, hb⟩
  · cases inv_seqNil hb
    subst e
    have ev : constItem w (.node "const" ([.leaf t] ++ [])) =
        ([{ tok := .const { left := constTerm t },
            sites := { argument := nodeSpan w.file (.node "const" ([.leaf t] ++ [])), left := some (tokSpan w.file t) } }],
          if satisfies t .digits then {} else nameUse w .value t) := by
      simp [constItem, leaves_node, child?, Tree.kids, Tree.prod]
    rw [ev]
    refine ⟨fine t, fills_const ?_, fun _ _ => rfl⟩
    simp [L3.SourceRecord.constArgument, constTerm_ok wt]
  · cases inv_seqNil hb
    obtain ⟨ls, c1, rfl, hc1⟩ := seq_ref hc
    obtain ⟨c2, d, rfl, hc2, hd⟩ := inv_seqCons hc1
    cases inv_seqNil hd
    obtain ⟨u, rfl, wu⟩ := term hc2 (fun k hk => by rw [e, e']; simp at hk ⊢; simp [hk])
    subst e'
    subst e
    have good : Good (.node "infix_op" ls) := h.kid (by simp [Tree.kids]) (by simp [Tree.prod])
    obtain ⟨o, ho, atom, ne⟩ := infix_atoms good rfl
    obtain ⟨len, whole⟩ := operator_parts ne
    have ev : constItem w (.node "const" ([.leaf t] ++ (.node "infix_op" ls :: ([.leaf u] ++ []) ++ []))) =
        ([{ tok := .const { left := constTerm t, op := some ((operatorParts o.text).1, (operatorParts o.text).2, constTerm u) },
            sites := { argument := nodeSpan w.file (.node "const" ([.leaf t] ++ (.node "infix_op" ls :: ([.leaf u] ++ []) ++ []))),
                       left := some (tokSpan w.file t), right := some (tokSpan w.file u), operator := some (tokSpan w.file o) } }],
          (if satisfies t .digits then {} else nameUse w .value t) ++ (if satisfies u .digits then {} else nameUse w .value u)) := by
      simp [constItem, leaves_node, child?, Tree.kids, Tree.prod, ho]
    rw [ev]
    refine ⟨(fine t).append (fine u), fills_const ?_, fun _ _ => rfl⟩
    simp only [L3.SourceRecord.constArgument, constTerm_ok wt, constTerm_ok wu, Option.all_some, len, whole, atom,
      beq_self_eq_true, Bool.and_true]

/-! ## Types and arguments -/

theorem applied_toks (head : Nat → WTok) (site : Site) (args : List (List Spelled)) :
    spelledToks (applied head site args) = head (args.map spelledToks).length :: (args.map spelledToks).flatten := by
  unfold applied
  show head args.length :: spelledToks args.flatten = _
  rw [toks_flatten, List.length_map]

/-- An application of a type's name to arguments. -/
theorem applied_typed {w : Where} {q : Modules.Path} {site : Site} {args : Got (List (List Spelled))} {m : Met}
    (hq : typePath q = true) (fine : Fine w.file m) (cov : ∀ r, Within r m → covered w.file r .typeName q = true)
    (ha : TypedAll w.file args) :
    Typed w.file (applied (WTok.name q) site args.1, m ++ args.2) ∧
      typeTokens (spelledToks (applied (WTok.name q) site args.1)) = true := by
  refine ⟨⟨fine.append ha.fine, ?_, fun r hr => ?_⟩, ?_⟩
  · show Fills (spelledToks (applied _ _ _))
    rw [applied_toks]
    exact fills_name hq ha.fills
  · show tokensCovered _ _ (spelledToks (applied _ _ _)) = true
    rw [applied_toks]
    obtain ⟨a, b⟩ := within_append.mp hr
    exact covers_name (cov r a) (covers_flatten (ha.covers r b))
  · rw [applied_toks]
    simp only [typeTokens, hq, Bool.true_and]
    exact flatten_done ha.fills

/-- An optional list of arguments among a node's children. -/
theorem targs_child {n t : Tree} (h : Good n) (ht : child? n "targs" = some t) :
    Good t ∧ t.prod = "targs" ∧ t.size + 1 ≤ n.size :=
  let f := h.child ht
  ⟨f.good, f.prod, f.size⟩

theorem types_ok : ∀ fuel : Nat,
    (∀ (w : Where) (n : Tree), Good n → n.prod ∈ ["type", "const", "function_arg", "rtype", "targ"] → 2 * n.size ≤ fuel →
      Typed w.file (typeAt fuel w n) ∧
        (n.prod = "type" ∨ n.prod = "rtype" → typeTokens (spelledToks (typeAt fuel w n).1) = true)) ∧
    (∀ (w : Where) (o : Option Tree), (∀ n, o = some n → Good n ∧ n.prod = "targs" ∧ 2 * n.size ≤ fuel) →
      TypedAll w.file (targsAt fuel w o))
  | 0 => by
    refine ⟨fun w n _ _ sz => ?_, fun w o h => ?_⟩
    · have := size_pos' n
      omega
    · cases o with
      | none => simp only [targsAt]; exact typed_none _
      | some n =>
        have := size_pos' n
        have := (h n rfl).2.2
        omega
  | fuel + 1 => by
    obtain ⟨types, lists⟩ := types_ok fuel
    constructor
    · intro w n h hq sz
      have args : ∀ {t : Tree}, child? n "targs" = some t → Good t ∧ t.prod = "targs" ∧ 2 * t.size ≤ fuel := by
        intro t ht
        obtain ⟨a, b, c⟩ := targs_child h ht
        exact ⟨a, b, by omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with hq | hq | hq | hq | hq
      · -- type
        obtain ⟨ks, rfl, s⟩ := h.open hq (e := .alt [k "i8", k "i16", k "i32", k "i64", k "u8", k "u16", k "u32", k "u64",
          k "f32", k "f64", k "unit", .seq [.term .typeid, .opt (r "targs")], .seq [r "type_path", .opt (r "targs")]])
          (by decide +kernel)
        have prim : ∀ {s : String}, Shapes (k s) ks → (primTy s).isSome = true → token [.typeid] s = false →
            Typed w.file (typeAt (fuel + 1) w (.node "type" ks)) ∧
              typeTokens (spelledToks (typeAt (fuel + 1) w (.node "type" ks)).1) = true := by
          intro s hs hp no
          obtain ⟨t, rfl, st⟩ := inv_term hs
          have tx := text_of_fixed st
          have low : satisfies t .typeid = false := unsat (h.leaf (by simp [Tree.kids])) tx no
          have ev : typeAt (fuel + 1) w (.node "type" [.leaf t]) =
              ([{ tok := .prim t.text, sites := { argument := nodeSpan w.file (.node "type" [.leaf t]) } }], {}) := by
            simp [typeAt, Tree.prod, child?, Tree.kids, leaves_node, low, primToken, tx, hp]
          rw [ev]
          refine ⟨⟨fine_empty _, fills_prim (by rw [tx]; exact hp), fun _ _ => rfl⟩, ?_⟩
          simp [spelledToks, typeTokens, tx, hp]
        obtain ⟨x, hx, hs⟩ := inv_alt s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
          obtain ⟨t, b, rfl, ht, hb⟩ := seq_term hs
          have wt : Word t .typeid := ⟨h.leaf (by simp [Tree.kids]), ht⟩
          have noPath : child? (.node "type" (.leaf t :: b)) "type_path" = none := by
            rcases seq_opt hb with hb | ⟨a, b, rfl, ha, hb⟩
            · cases inv_seqNil hb
              simp [child?, Tree.kids, Tree.prod]
            · cases inv_seqNil hb
              obtain ⟨_, _, rfl, _, _⟩ := inv_ref ha
              simp [child?, Tree.kids, Tree.prod]
          have lv : leaves (.node "type" (.leaf t :: b)) = [t] := by
            rw [leaves_node, toksOf_leaf]
            rcases seq_opt hb with hb | ⟨a, b, rfl, ha, hb⟩
            · cases inv_seqNil hb
              rfl
            · cases inv_seqNil hb
              obtain ⟨_, _, rfl, _, _⟩ := inv_ref ha
              rfl
          have ev : typeAt (fuel + 1) w (.node "type" (.leaf t :: b)) =
              (applied (WTok.name (pathOf [t])) (nodeSpan w.file (.node "type" (.leaf t :: b)))
                (targsAt fuel w (child? (.node "type" (.leaf t :: b)) "targs")).1,
                nameUse w .typeName t ++ (targsAt fuel w (child? (.node "type" (.leaf t :: b)) "targs")).2) := by
            rw [typeAt]
            simp only [Tree.prod, beq_self_eq_true, ↓reduceIte, noPath, lv, ht]
          rw [ev]
          have := applied_typed (w := w) (site := nodeSpan w.file (.node "type" (.leaf t :: b)))
            (front_type (pre := []) (x := t) trivial wt) (nameUse_fine w .typeName t)
            (fun r _ => covered_single rfl) (lists w _ fun _ e => args e)
          exact ⟨this.1, fun _ => this.2⟩
        case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
          obtain ⟨ls, b, rfl, hb⟩ := seq_ref hs
          have cp : child? (.node "type" (.node "type_path" ls :: b)) "type_path" = some (.node "type_path" ls) := by
            simp [child?, Tree.kids, Tree.prod]
          obtain ⟨pre, x, nm, front, wx⟩ := type_path_names (h.child cp).good rfl
          have ev : typeAt (fuel + 1) w (.node "type" (.node "type_path" ls :: b)) =
              (applied (WTok.name (pathOf (pre ++ [x]))) (nodeSpan w.file (.node "type" (.node "type_path" ls :: b)))
                (targsAt fuel w (child? (.node "type" (.node "type_path" ls :: b)) "targs")).1,
                pathUse w .typeName (pathOf (pre ++ [x])) (nodeSpan w.file (.node "type_path" ls)) ++
                  (targsAt fuel w (child? (.node "type" (.node "type_path" ls :: b)) "targs")).2) := by
            rw [typeAt]
            simp only [Tree.prod, beq_self_eq_true, ↓reduceIte, cp, nm]
          rw [ev]
          have := applied_typed (w := w) (site := nodeSpan w.file (.node "type" (.node "type_path" ls :: b)))
            (front_type front wx) (pathUse_fine w .typeName _ (site := nodeSpan w.file (.node "type_path" ls)) rfl)
            (fun r hr => pathUse_covered rfl hr) (lists w _ fun _ e => args e)
          exact ⟨this.1, fun _ => this.2⟩
        all_goals
          have := prim hs (by decide +kernel) (by decide +kernel)
          exact ⟨this.1, fun _ => this.2⟩
      · -- const
        have ev : typeAt (fuel + 1) w n = constItem w n := by
          rw [typeAt]
          simp [hq]
        rw [ev]
        exact ⟨const_ok h hq, fun no => by rw [hq] at no; simp at no⟩
      · -- function_arg
        obtain ⟨c, hc⟩ := h.has hq "callee" (by decide +kernel)
        have fc := h.child hc
        obtain ⟨parts, below⟩ := callee_parts fc.good fc.prod
        have own : TypedAll w.file (targsAt fuel w ((partsOf c).pack.bind (child? · "targs"))) := by
          refine lists w _ fun t ht => ?_
          obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp ht
          obtain ⟨g, _, sp⟩ := below p hp
          obtain ⟨a, b, st⟩ := targs_child g ht
          have := fc.size
          exact ⟨a, b, by omega⟩
        have rest := lists w (child? n "targs") fun _ e => args e
        have ev : typeAt (fuel + 1) w n =
            ({ tok := .fnArg (pathOf (partsOf c).whole) (targsAt fuel w (child? n "targs")).1.length
                 (targsAt fuel w ((partsOf c).pack.bind (child? · "targs"))).1.length,
               sites := { argument := nodeSpan w.file n },
               qualifier := if (partsOf c).member.isSome then some ((partsOf c).applied w) else none } ::
              ((targsAt fuel w ((partsOf c).pack.bind (child? · "targs"))).1.flatten ++
                (targsAt fuel w (child? n "targs")).1.flatten),
             (partsOf c).lookup w true ++ (targsAt fuel w ((partsOf c).pack.bind (child? · "targs"))).2 ++
               (targsAt fuel w (child? n "targs")).2) := by
          rw [typeAt]
          simp [hq, hc]
        rw [ev]
        have none' : (partsOf c).pack = none →
            (targsAt fuel w ((partsOf c).pack.bind (child? · "targs"))).1.length = 0 := by
          intro e
          rw [e]
          cases fuel <;> simp [targsAt]
        generalize targsAt fuel w ((partsOf c).pack.bind (child? · "targs")) = o at own none' ⊢
        generalize targsAt fuel w (child? n "targs") = a at rest ⊢
        have toks : spelledToks ({ tok := WTok.fnArg (pathOf (partsOf c).whole) a.1.length o.1.length,
                                   sites := { argument := nodeSpan w.file n },
                                   qualifier := if (partsOf c).member.isSome then some ((partsOf c).applied w) else none } ::
              (o.1.flatten ++ a.1.flatten)) =
            .fnArg (pathOf (partsOf c).whole) (a.1.map spelledToks).length (o.1.map spelledToks).length ::
              ((o.1.map spelledToks).flatten ++ (a.1.map spelledToks).flatten) := by
          show WTok.fnArg _ _ _ :: spelledToks _ = _
          rw [← toks_flatten, ← toks_flatten, List.length_map, List.length_map]
          simp [spelledToks]
        refine ⟨⟨((lookup_fine w _ true).append own.fine).append rest.fine, ?_, fun r hr => ?_⟩,
          fun no => by rw [hq] at no; simp at no⟩
        · show Fills (spelledToks _)
          rw [toks]
          exact fills_fn (parts.callable fun e => by rw [List.length_map]; exact none' e) own.fills rest.fills
        · show tokensCovered _ _ (spelledToks _) = true
          rw [toks]
          obtain ⟨hr, hb⟩ := within_append.mp hr
          obtain ⟨hl, ho⟩ := within_append.mp hr
          exact covers_fn (parts.covers hl)
            (covers_append (covers_flatten (own.covers r ho)) (covers_flatten (rest.covers r hb)))
      · -- rtype
        obtain ⟨ks, rfl, s⟩ := h.open hq (e := r "type") (by decide +kernel)
        obtain ⟨_, ls, rfl, _, _⟩ := inv_ref s
        have mem : Tree.node "type" ls ∈ (Tree.node "rtype" [.node "type" ls]).kids := by simp [Tree.kids]
        have good := h.kid mem (by simp [Tree.prod])
        have sub := kid_size mem
        have ev : typeAt (fuel + 1) w (.node "rtype" [.node "type" ls]) = typeAt fuel w (.node "type" ls) := by
          rw [typeAt]
          simp [Tree.prod, Tree.kids]
        rw [ev]
        obtain ⟨a, b⟩ := types w _ good (by simp [Tree.prod]) (by omega)
        exact ⟨a, fun _ => b (.inl rfl)⟩
      · -- targ
        obtain ⟨ks, rfl, s⟩ := h.open hq (e := .alt [r "type", r "const", r "function_arg"]) (by decide +kernel)
        obtain ⟨x, hx, hs⟩ := inv_alt s
        have : ∃ q ls, ks = [.node q ls] ∧ q ∈ ["type", "const", "function_arg", "rtype", "targ"] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> obtain ⟨_, ls, rfl, _, _⟩ := inv_ref hs <;> exact ⟨_, ls, rfl, by simp⟩
        obtain ⟨q, ls, rfl, hq'⟩ := this
        have mem : Tree.node q ls ∈ (Tree.node "targ" [.node q ls]).kids := by simp [Tree.kids]
        have good := h.kid mem (by
          show q ≠ ""
          intro e
          rw [e] at hq'
          simp at hq')
        have sub := kid_size mem
        have ev : typeAt (fuel + 1) w (.node "targ" [.node q ls]) = typeAt fuel w (.node q ls) := by
          rw [typeAt]
          simp [Tree.prod, Tree.kids]
        rw [ev]
        exact ⟨(types w _ good hq' (by omega)).1, fun no => by simp [Tree.prod] at no⟩
    · intro w o h
      cases o with
      | none => simp only [targsAt]; exact typed_none _
      | some n =>
        obtain ⟨good, _, sz⟩ := h n rfl
        have each : ∀ k ∈ children n "targ", Typed w.file (typeAt fuel w k) := by
          intro k' hk
          have f := good.childIn hk
          have := f.size
          exact (types w k' f.good (by rw [f.prod]; simp) (by omega)).1
        simp only [targsAt]
        refine ⟨fine_join fun m hm => ?_, fun x hx => ?_, fun r hr x hx => ?_⟩
        · simp only [List.map_map] at hm
          obtain ⟨k', hk, rfl⟩ := List.mem_map.mp hm
          exact (each k' hk).fine
        · simp only [List.map_map] at hx
          obtain ⟨k', hk, rfl⟩ := List.mem_map.mp hx
          exact (each k' hk).fills
        · simp only [List.map_map] at hx
          obtain ⟨k', hk, rfl⟩ := List.mem_map.mp hx
          exact (each k' hk).covers r (within_join.mp hr _ (by simp only [List.map_map]; exact List.mem_map.mpr ⟨k', hk, rfl⟩))

/-! ## The readers of types, arguments and callees -/

/-- A type a declaration writes. -/
structure TypeRead (f : FileId) (res : Got (List Spelled)) : Prop extends Typed f res where
  complete : typeTokens (spelledToks res.1) = true

theorem readType_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "type" ∨ n.prod = "rtype") :
    TypeRead w.file (readType w n) := by
  obtain ⟨a, b⟩ := (types_ok (steps n)).1 w n h (by rcases hq with e | e <;> rw [e] <;> simp) (by unfold steps; omega)
  exact ⟨a, b hq⟩

theorem readTargs_ok {w : Where} {o : Option Tree} (h : ∀ n, o = some n → Good n ∧ n.prod = "targs") :
    TypedAll w.file (readTargs w o) := by
  cases o with
  | none => exact typed_none _
  | some n =>
    obtain ⟨a, b⟩ := h n rfl
    exact (types_ok (steps n)).2 w (some n) fun m e => by cases e; exact ⟨a, b, by unfold steps; omega⟩

theorem targsOf_ok {w : Where} {n : Tree} (h : Good n) : TypedAll w.file (readTargs w (child? n "targs")) :=
  readTargs_ok fun _ e => ⟨(targs_child h e).1, (targs_child h e).2.1⟩

theorem typeOf_ok {w : Where} {n t : Tree} {p : String} (h : Good n) (hp : p = "type" ∨ p = "rtype")
    (ht : child? n p = some t) : TypeRead w.file (typeOf w n p) := by
  have f := h.child ht (by rcases hp with e | e <;> rw [e] <;> decide)
  unfold typeOf
  rw [ht]
  exact readType_ok f.good (by rw [f.prod]; exact hp)

/-- A callee as a call and a binding's entry read it. -/
structure CalleeOk (w : Where) (argument : Bool) (c : CalleeRead) (m : Met) : Prop where
  parts : Parts c.parts
  fine : Fine w.file m
  bare : ∀ x ∈ c.bare.map spelledToks, Fills x
  plain : c.parts.pack = none → c.bare = []
  covers : ∀ r, Within r m → Within r (c.parts.lookup w argument) ∧
    ∀ x ∈ c.bare.map spelledToks, tokensCovered w.file r x = true

theorem readCallee_ok {w : Where} {n t : Tree} (h : Good n) (b : Bool) (ht : child? n "callee" = some t) :
    ∃ c, (readCallee w n b).1 = some c ∧ CalleeOk w b c (readCallee w n b).2 := by
  have f := h.child ht
  obtain ⟨parts, below⟩ := callee_parts f.good f.prod
  have own : TypedAll w.file (readTargs w ((partsOf t).pack.bind (child? · "targs"))) := by
    refine readTargs_ok fun x hx => ?_
    obtain ⟨p, hp, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨a, b, _⟩ := targs_child (below p hp).1 hx
    exact ⟨a, b⟩
  unfold readCallee
  rw [ht]
  refine ⟨_, rfl, parts, (lookup_fine w _ b).append own.fine, own.fills, fun e => ?_, fun r hr => ?_⟩
  · show (readTargs w ((partsOf t).pack.bind _)).1 = []
    have e : (partsOf t).pack = none := e
    rw [e]
    rfl
  · obtain ⟨hl, ho⟩ := within_append.mp hr
    exact ⟨hl, own.covers r ho⟩

end Kernel.ReadRecords
