module

public import Whitefoot.ReadProgram.SourceProof
public import Whitefoot.ReadRecords.ProgramProof
public import Whitefoot.ReadRecords.ReturnOrigins

@[expose] public section


namespace Kernel.ReadProgram.Declarations

open ReadRecords
open Modules (FileId DeclView)
open DeliveryProof

def segment (kind : RecordKind) (bs : Bytes) (p : Nat × Nat) :=
  judgeSegment kind p.1 ((bs.drop p.1).take (p.2 - p.1))

/-- The tokens of a record's segments are each there once and have distinct starts. -/
private theorem ordered (kind : RecordKind) (bs : Bytes) (ss : List (Nat × Nat))
    (pass : ∀ r ∈ ss.map (segment kind bs), r.1 = [])
    (link : ∀ i, i + 1 < ss.length → (ss.getD i (0, 0)).2 = (ss.getD (i + 1) (0, 0)).1)
    (width : ∀ p ∈ ss, p.1 ≤ p.2) (lo : Nat) (first : ∀ p, ss.head? = some p → lo ≤ p.1) :
    let ts := (ss.map (segment kind bs)).flatMap (·.2)
    (∀ t ∈ ts, lo ≤ t.start ∧ t.start < t.stop) ∧ ts.Pairwise (fun t u => t.start < u.start) := by
  induction ss generalizing lo with
  | nil => simp
  | cons p ps ih =>
    have ok := pass _ (List.mem_map_of_mem List.mem_cons_self)
    have formed := (RenderInv.judgeSegment_pass (kind := kind) (pos := p.1)
      (bs := (bs.drop p.1).take (p.2 - p.1)) ok).1
    obtain ⟨placed, sorted, _⟩ := lexLossless _ _ _ formed
    have after : ∀ q, ps.head? = some q → p.2 ≤ q.1 := by
      intro q eq
      cases ps with
      | nil => cases eq
      | cons r rs =>
        cases eq
        exact Nat.le_of_eq (link 0 (by simp))
    obtain ⟨later, distinct⟩ := ih (fun r hr => pass r (List.mem_cons_of_mem _ hr))
      (fun i hi => link (i+1) (by simpa using hi)) (fun r hr => width r (List.mem_cons_of_mem _ hr)) p.2 after
    have bounds : ∀ t ∈ (segment kind bs p).2, lo ≤ t.start ∧ t.start < t.stop ∧ t.stop ≤ p.2 := by
      intro t ht
      obtain ⟨start, pos, stop, _⟩ := placed t ht
      have lower := first p rfl
      have w := width p List.mem_cons_self
      rw [List.length_take] at stop
      omega
    simp only [List.map_cons, List.flatMap_cons]
    constructor
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact ⟨(bounds t h).1, (bounds t h).2.1⟩
      · exact ⟨Nat.le_trans (first p rfl) (Nat.le_trans (width p List.mem_cons_self) (later t h).1), (later t h).2⟩
    · rw [List.pairwise_append]
      refine ⟨?_, distinct, fun a ha b hb =>
        Nat.lt_of_lt_of_le (bounds a ha).2.1 (Nat.le_trans (bounds a ha).2.2 (later b hb).1)⟩
      exact sorted.imp_of_mem fun {a b} ha _ e => Nat.lt_of_lt_of_le (bounds a ha).2.1 e

theorem starts {kind : RecordKind} {bs : Bytes} {tree : Tree} {toks : List Tok}
    (derived : judgeRecord kind bs = .derived tree toks) :
    tree.tokens.Pairwise (fun t u => t.start < u.start) := by
  obtain ⟨all, flat, der⟩ := RenderInv.judgeRecord_derived derived
  have same := ((recognitionExact kind.start toks).1 (RenderInv.start_isSome kind) tree der).2
  obtain ⟨_, _, _, link, strict⟩ := segmentsPartition kind bs
  have width : ∀ p ∈ segments kind bs, p.1 ≤ p.2 := by
    by_cases empty : bs = []
    · subst bs
      simp [segments]
    · exact fun p hp => Nat.le_of_lt (strict empty p hp)
  have ord := ordered kind bs (segments kind bs) all link width 0 (fun _ _ => Nat.zero_le _)
  rw [same, ← flat]
  exact ord.2

/-- Even a segmented source record uses absolute byte positions.
A token occupies at least one byte of the segment it came from. -/
theorem token_bound {kind : RecordKind} {bs : Bytes} {tree : Tree} {toks : List Tok}
    (derived : judgeRecord kind bs = .derived tree toks) {t : Tok} (mem : t ∈ tree.tokens) :
    t.start < bs.length := by
  obtain ⟨all, flat, der⟩ := RenderInv.judgeRecord_derived derived
  rw [((recognitionExact kind.start toks).1 (RenderInv.start_isSome kind) tree der).2, ← flat] at mem
  obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp mem
  have ok := all r hr
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
  have formed := (RenderInv.judgeSegment_pass (kind := kind) (pos := p.1)
    (bs := (bs.drop p.1).take (p.2 - p.1)) ok).1
  obtain ⟨lower, pos, upper, _⟩ := (lexLossless _ _ _ formed).1 t ht
  rw [List.length_take, List.length_drop] at upper
  omega

theorem flat (xs : List Tree) : Tree.tokensList xs = xs.flatMap Tree.tokens := by
  induction xs <;> simp_all [Tree.tokensList]

private theorem flatten (xs : List Tree) (items : ∀ i ∈ xs, i.prod = "item") :
    (xs.flatMap Tree.kids).flatMap Tree.tokens = Tree.tokensList xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h := items i List.mem_cons_self
    have e : i.kids.flatMap Tree.tokens = i.tokens := by
      cases i with
      | leaf => exact absurd (show "" = "item" from h) (by decide)
      | node => exact (flat _).symm
    rw [List.flatMap_cons, List.flatMap_append, e, ih (fun j hj => items j (List.mem_cons_of_mem _ hj)), Tree.tokensList]

theorem same_child (xs : List Tree)
    (order : (xs.flatMap Tree.tokens).Pairwise (fun t u => t.start < u.start))
    (n m : Tree) (hn : n ∈ xs) (hm : m ∈ xs) (a b : Tok)
    (an : a ∈ n.tokens) (bm : b ∈ m.tokens) (same : a.start = b.start) : n = m := by
  induction xs with
  | nil => cases hn
  | cons x xs ih =>
    rw [List.flatMap_cons, List.pairwise_append] at order
    rcases List.mem_cons.mp hn with rfl | hn' <;> rcases List.mem_cons.mp hm with eq | hm'
    · exact eq.symm
    · exact absurd same (Nat.ne_of_lt (order.2.2 a an b (List.mem_flatMap.mpr ⟨m, hm', bm⟩)))
    · subst x
      exact absurd same.symm (Nat.ne_of_lt (order.2.2 b bm a (List.mem_flatMap.mpr ⟨n, hn', an⟩)))
    · exact ih order.2.1 hn' hm'

private theorem itemData {f : FileId} {item : Tree} {d : DeclView} (syn : L3.SourceRecord.ItemSyntax item)
    (hd : (readItem f item).1 = .decl d) :
    ∃ n ∈ item.kids, ReadRecords.Good n ∧ n.prod ≠ "" ∧ d.site = nodeSpan f n ∧
      (d.kind = .struct → n.prod = "struct_decl") ∧
      (d.kind = .enum → n.prod = "enum_decl") ∧
      (d.kind = .func → n.prod = "fn_decl" ∧
        ∃ w outer, d.header.params = (readSignature .header w outer n).1.params ∧
          d.header.results = (readSignature .header w outer n).1.results) := by
  obtain ⟨good, prod⟩ := good_item syn
  obtain ⟨n, one, gn, hq⟩ := item_node good prod
  have inside := List.mem_filter.mp (show n ∈ item.kids.filter (·.prod != "") by rw [one]; exact List.mem_cons_self)
  refine ⟨n, inside.1, gn, by simpa using inside.2, ?_⟩
  change (itemOf f item).1 = _ at hd
  unfold itemOf at hd
  simp only [one] at hd
  simp only [declProductions, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with q|q|q|q|q|q|q|q
  all_goals
    simp only [q, beq_self_eq_true, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, readDecl] at hd
  · generalize (readAlias {file := f, role := .signature} n).1 = a at hd
    cases a <;> cases hd
  · cases hd
  all_goals
    split at hd <;> try contradiction
  all_goals
    cases hd
    refine ⟨rfl, ?_, ?_, ?_⟩
    all_goals first | exact fun _ => q | exact fun _ => ⟨q, {file := f, role := .signature}, headerBinders (readGenerics {file := f, role := .signature} (child? n "generics")).1, rfl, rfl⟩ | intro h; cases h

private theorem itemFunction {f : FileId} {item n : Tree} {d : DeclView}
    (syn : L3.SourceRecord.ItemSyntax item) (hd : (readItem f item).1 = .decl d)
    (inside : n ∈ item.kids) (prod : n.prod = "fn_decl") :
    ∃ x, (ReadRecords.readFn {file := f, role := .signature} n x).1.stmts = d.stmts ∧
      (unreadIn f item = [] → (ReadRecords.readFn {file := f, role := .signature} n x).2.unread = []) := by
  have named : n.prod ≠ "" := by rw [prod]; decide
  obtain ⟨valid, kind⟩ := good_item syn
  obtain ⟨m, one, _⟩ := item_node valid kind
  have same : n ∈ item.kids.filter (·.prod != "") := List.mem_filter.mpr ⟨inside, by simp [named]⟩
  rw [one, List.mem_singleton] at same
  subst m
  change (itemOf f item).1 = _ at hd
  unfold unreadIn
  simp only [itemOf, one, prod, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, readDecl] at hd ⊢
  cases label : leaf? n .ident with
  | none => rw [label] at hd; cases hd
  | some x =>
    rw [label] at hd
    cases hd
    exact ⟨x, rfl, id⟩

/-- Only the selected files contribute to the unread list. -/
def FileClean (p : SourceProgram) (f : FileId) : Prop :=
  unreadFile p .source f (fun t => t.kids.flatMap (unreadIn f)) = []

theorem selected_clean {p : SourceProgram} {u : Modules.BoundUnit} {f : FileId}
    (bound : Modules.boundUnit (readProgram p) = .ok u) (selected : f ∈ u.recordOrder)
    (clean : unreadProgram p = []) : FileClean p f := by
  unfold unreadProgram at clean
  dsimp only at clean
  rw [bound] at clean
  have reports := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).2 f selected
  split at reports
  · exact reports
  · cases reports

private theorem tree_clean {p : SourceProgram} {f : FileId} {t : Tree}
    (mem : (f, t) ∈ treesOf p .source) (clean : FileClean p f) :
    t.kids.flatMap (unreadIn f) = [] := by
  obtain ⟨⟨g, k, bs⟩, hr, eq⟩ := List.mem_filterMap.mp mem
  cases k with
  | graph => change none = some (f, t) at eq; cases eq
  | source =>
    change (treeOf .source bs).map (g, ·) = some (f, t) at eq
    obtain ⟨tree, read, same⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨file, parsed⟩ := Prod.mk.inj same
    subst g tree
    have inside : (f, RecordKind.source, bs) ∈
        p.records.filter (fun r => r.1 == f && r.2.1 == .source) :=
      List.mem_filter.mpr ⟨hr, by simp⟩
    unfold FileClean unreadFile at clean
    split at clean
    · cases clean
    · rename_i r one
      rw [one, List.mem_singleton] at inside
      subst r
      simpa only [read, Option.map_some, Option.getD_some] using clean
    · cases clean

private theorem viewTree (p : SourceProgram) (file : FileId) :
    (readProgram p).view file = {} ∨
    ∃ t, (treesOf p .source).lookup file = some t ∧
      (readProgram p).view file = L3.SourceRecord.assemble (t.kids.map (readItem file)) := by
  change (((L3.SourceRecord.projectRecords readItem
    ((treesOf p .source).filter fun a => belongs p (ReadRecords.frameOf p) a.1)).lookup file).getD {}) = _ ∨
    ∃ t, _ ∧ (((L3.SourceRecord.projectRecords readItem
      ((treesOf p .source).filter fun a => belongs p (ReadRecords.frameOf p) a.1)).lookup file).getD {}) = _
  generalize treesOf p .source = xs
  induction xs with
  | nil => exact .inl rfl
  | cons a xs ih =>
    obtain ⟨f,t⟩ := a
    by_cases eq : file = f
    · subst f
      by_cases inside : belongs p (ReadRecords.frameOf p) file = true
      · exact Or.inr ⟨t, by simp, by simp [L3.SourceRecord.projectRecords, inside]⟩
      · left
        have no : ∀ l : List (FileId × Tree),
            (L3.SourceRecord.projectRecords readItem (l.filter fun a => belongs p (ReadRecords.frameOf p) a.1)).lookup file = none := by
          intro l
          apply List.lookup_eq_none_iff.mpr
          intro x hx
          obtain ⟨⟨u, v⟩, h, rfl⟩ := List.mem_map.mp hx
          have ne : u ≠ file := by rintro rfl; exact inside (List.mem_filter.mp h).2
          simp [Ne.symm ne]
        rw [no]; rfl
    · have ne' : (file == f) = false := beq_eq_false_iff_ne.mpr eq
      cases e : belongs p (ReadRecords.frameOf p) f <;>
        simp only [L3.SourceRecord.projectRecords, List.filter_cons, e, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.lookup_cons, ne'] <;> exact ih

private theorem firstToken {n : Tree} (h : ReadRecords.Good n)
    (kind : n.prod ∈ "alias_decl" :: "heap_decl" :: declProductions) :
    ∃ a, n.tokens.head? = some a := by
  cases e : n.tokens with
  | cons => exact ⟨_,rfl⟩
  | nil =>
    have k := null_of h.shapes (by simp [Tree.tokensList, e])
    have no : ∀ s ∈ "alias_decl" :: "heap_decl" :: declProductions, nullT (.ref s) = false := by decide +kernel
    exact absurd k (by rw [no _ kind]; decide)

private theorem childInfo {item n : Tree} (syn : L3.SourceRecord.ItemSyntax item) (h : n ∈ item.kids)
    (named : n.prod ≠ "") : ∃ a, n.tokens.head? = some a := by
  obtain ⟨good, prod⟩ := good_item syn
  obtain ⟨k, one, gn, hq⟩ := item_node good prod
  have mem : n ∈ item.kids.filter (·.prod != "") := List.mem_filter.mpr ⟨h, show (n.prod != "") = true by simp [named]⟩
  rw [one, List.mem_singleton] at mem
  subst n
  exact firstToken gn hq

/-- The untyped record and the source rewriter select the same declaration by span. -/
private theorem recordData {p : SourceProgram} {f : FileId} {d : DeclView}
    (hd : d ∈ ((readProgram p).view f).decls) :
    DeclShape d ∧
      ∃ n, declarationNode (treesOf p .source) f d = some n ∧ ReadRecords.Good n ∧
      (d.kind = .func → ∃ x, (ReadRecords.readFn {file := f, role := .signature} n x).1.stmts = d.stmts ∧
        (FileClean p f → (ReadRecords.readFn {file := f, role := .signature} n x).2.unread = [])) ∧
      (d.kind = .struct → n.prod = "struct_decl") ∧
      (d.kind = .enum → n.prod = "enum_decl") ∧
      (d.kind = .func → n.prod = "fn_decl" ∧
        ∃ w outer, d.header.params = (readSignature .header w outer n).1.params ∧
          d.header.results = (readSignature .header w outer n).1.results) := by
  rcases viewTree p f with empty | ⟨t, ht, view⟩
  · rw [empty] at hd; cases hd
  rw [view] at hd
  obtain ⟨bs, hb⟩ := mem_treesOf (ReadRecords.mem_of_lookup ht)
  unfold treeOf at hb
  split at hb
  · rename_i _ toks run
    cases hb
    obtain ⟨items, rfl, every⟩ := L3.SourceRecord.derived_items run
    obtain ⟨iv, hiv, ed⟩ := List.mem_filterMap.mp hd
    obtain ⟨part, hp, rfl⟩ := List.mem_map.mp hiv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have eq : (readItem f i).1 = .decl d := by
      cases e : (readItem f i).1 <;> rw [e] at ed <;> cases ed
      rfl
    constructor
    · change (itemOf f i).1 = .decl d at eq
      rcases (itemOf_ok (f := f) (every i hi)).2 with ⟨_, bad⟩ | ⟨_, bad, _⟩ | ⟨_, same, ok⟩
      · rw [eq] at bad; cases bad
      · rw [eq] at bad; cases bad
      · rw [eq] at same
        cases same
        exact ok.shape
    obtain ⟨n, hn, gn, named, span, data⟩ := itemData (every i hi) eq
    have cleanItem : FileClean p f → unreadIn f i = [] := fun clean =>
      List.flatMap_eq_nil_iff.mp (tree_clean (ReadRecords.mem_of_lookup ht) clean) i hi
    refine ⟨n, ?_, gn, fun fn =>
      (itemFunction (every i hi) eq hn (data.2.2 fn).1).elim fun x h =>
        ⟨x, h.1, fun clean => h.2 (cleanItem clean)⟩, data⟩
    unfold declarationNode
    rw [ht, Option.bind_some]
    have mem : n ∈ items.flatMap Tree.kids := List.mem_flatMap.mpr ⟨i,hi,hn⟩
    change (items.flatMap Tree.kids).find? _ = some n
    cases h : (items.flatMap Tree.kids).find? (fun k => k.prod != "" && nodeSpan f k == d.site) with
    | none =>
      have no := List.find?_eq_none.mp h n mem
      simp [named, span] at no
    | some m =>
      have sat := List.find?_some h
      obtain ⟨hm, hs⟩ := Bool.and_eq_true_iff.mp sat
      have found := List.mem_of_find?_eq_some h
      obtain ⟨j, hj, hk⟩ := List.mem_flatMap.mp found
      obtain ⟨a, ha⟩ := childInfo (every i hi) hn named
      obtain ⟨b, hb⟩ := childInfo (every j hj) hk (by simpa using hm)
      have order := starts run
      rw [Tree.tokens, ← flatten items (fun l hl => (good_item (every l hl)).2)] at order
      have same := congrArg Modules.Site.start ((eq_of_beq hs).trans span)
      simp only [nodeSpan, spanOf, hb, ha, Option.map_some, Option.getD_some] at same
      exact congrArg some (same_child _ order m n found mem b a
        (List.mem_of_head? hb) (List.mem_of_head? ha) same)
  · cases hb

theorem recordStatement {p : SourceProgram} {f : FileId} {d : DeclView}
    (hd : d ∈ ((readProgram p).view f).decls) (fn : d.kind = .func)
    {s : Modules.StmtW} (hs : s ∈ d.stmts) : StmtReading s (FileClean p f) := by
    obtain ⟨n, _, good, origin, _⟩ := (recordData hd).2
    obtain ⟨x, decl, quiet⟩ := origin fn
    rw [← decl] at hs
    exact (readFn_statement (w := {file := f, role := .signature}) (x := x) good hs).enclosing quiet

theorem recordReturn {p : SourceProgram} {f : FileId} {d : DeclView}
    (hd : d ∈ ((readProgram p).view f).decls) (fn : d.kind = .func)
    {s : Modules.StmtW} {es : List Modules.ExprW} (hs : s ∈ d.stmts) (ret : s.kind = .ret es) :
    ∃ n t, declarationNode (treesOf p .source) f d = some n ∧ ReadRecords.Good n ∧
      Desc t n ∧ t.prod = "return_stmt" ∧ s.site = nodeSpan f t ∧
      (gather (readExpr {file := f}) (children t "expr")).1 = es ∧
      (FileClean p f → (readSimple {file := f} t).2.unread = []) := by
  obtain ⟨n, picked, good, origin, _⟩ := (recordData hd).2
  obtain ⟨x, decl, quiet⟩ := origin fn
  rw [← decl] at hs
  obtain ⟨t, sub, prod, site, exprs, reports⟩ :=
    readFn_return (w := {file := f, role := .signature}) (n := n) (x := x) hs ret
  exact ⟨n, t, picked, good, sub, prod, site, exprs, fun clean => reports (quiet clean)⟩

theorem recordShape {p : SourceProgram} {f : FileId} {d : DeclView}
    (hd : d ∈ ((readProgram p).view f).decls) : DeclShape d :=
  (recordData hd).1

/-- The untyped record and the source rewriter select the same declaration by span. -/
theorem recordOrigin {p : SourceProgram} {f : FileId} {d : DeclView}
    (hd : d ∈ ((readProgram p).view f).decls) :
    ∃ n, declarationNode (treesOf p .source) f d = some n ∧ ReadRecords.Good n ∧
      (d.kind = .struct → n.prod = "struct_decl") ∧
      (d.kind = .enum → n.prod = "enum_decl") ∧
      (d.kind = .func → n.prod = "fn_decl" ∧
        ∃ w outer, d.header.params = (readSignature .header w outer n).1.params ∧
          d.header.results = (readSignature .header w outer n).1.results) := by
  obtain ⟨n, picked, good, _, data⟩ := (recordData hd).2
  exact ⟨n, picked, good, data⟩

end Kernel.ReadProgram.Declarations
