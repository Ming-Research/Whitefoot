module

public import Whitefoot.TypingStatements
public import Whitefoot.ReadRecords.Derived
public import Whitefoot.BodyPositions

/-!
# The grammar at a source position

Follow the same block indices as `stmtAt`. A block holds wrapped statements,
except for a chained conditional, which occupies a block by itself.
-/

@[expose] public section


namespace Kernel.FormedRows

open RenderInv DeliveryProof ReadRecords

private theorem good_record {kind : RecordKind} {bs : Bytes} {t : Tree} {toks : List Tok}
    (record : judgeRecord kind bs = .derived t toks) : ReadRecords.Good t := by
  obtain ⟨all, flat, der⟩ := judgeRecord_derived record
  obtain ⟨shape, tokens⟩ := (recognitionExact _ toks).1 (start_isSome kind) t der
  have name : t.prod = kind.start := by
    obtain ⟨_, _, eq, _, _⟩ := inv_ref shape
    cases eq
    rfl
  refine ⟨by rw [name]; exact shape, ?_⟩
  intro x hx
  have mem : x ∈ (segJudged kind bs).flatMap (·.2) := by rw [flat, ← tokens]; exact hx
  exact (judged_tokens lexShaped all x mem).1

private theorem good_fn {prm : RowParams} {src : Source} (formed : SourceFormed prm src)
    {f : SourceFn} (mem : f ∈ src.fns) : ∃ d, ReadRecords.Good d ∧ d.prod = "fn_decl" ∧ readFn d = f := by
  obtain ⟨d, hd, prod, read⟩ := formed.functions f mem
  obtain ⟨_, _, _, _, record, item, hi, child⟩ := formed.derived d hd
  have nonempty : item.prod ≠ "" := by
    obtain ⟨_, _, hs⟩ := (good_record record).derived
    rcases kid_of hs item hi with ⟨_, _, rfl, _⟩ | ⟨q, _, rfl, _, shapes⟩
    · cases child
    · obtain ⟨_, _, _, someProd, _⟩ := inv_ref shapes
      intro eq
      change q = "" at eq
      rw [eq, show production? "" = none by decide +kernel] at someProd
      cases someProd
  exact ⟨d, ((good_record record).kid hi nonempty).kid child (by rw [prod]; decide), prod, read⟩

open Ebnf in
/-- A supplied target cannot enter a declaration with an arbitrary phase.
The second token of a function declaration is an identifier. -/
theorem supplied_absent {prm : RowParams} {src : Source} (formed : SourceFormed prm src) :
    src.fn? suppliedFn = none := by
  cases found : src.fn? suppliedFn with
  | none => rfl
  | some f =>
    unfold Source.fn? at found
    have hit := List.find?_some found
    have name : f.name = suppliedFn := eq_of_beq hit
    obtain ⟨d, good, prod, rfl⟩ := good_fn formed (List.mem_of_find?_eq_some found)
    have shape : Shapes (.seq [k "fn", .term .ident, .opt (r "generics"), k "(", .opt (r "param_list"),
        k ")", k "->", .alt [r "result_binding", .seq [k "(", r "result_binding",
          .plus (.seq [k ",", r "result_binding"]), k ")"]], r "effects", .opt (.alt [k "waits", k "repeatable"]),
        .opt (r "contract_block"), .alt [k ";", r "doc", .seq [k "{", .opt (r "doc"),
          .star (r "stmt"), k "}"]]]) d.kids := good.rhs prod (by decide +kernel)
    obtain ⟨kw, rest, kids, _, more⟩ := seq_term (t := .fixed "fn") shape
    obtain ⟨id, tail, rfl, ident, _⟩ := seq_term more
    have word : ReadRecords.Word id .ident := ⟨good.leaf (by rw [kids]; simp), ident⟩
    have no := ReadRecords.Word.ne (s := suppliedFn) word (by decide +kernel)
    simp only [readFn, kids] at name
    exact (no name).elim

private theorem node_ok_of {q : String} {ks : List Tree} (h : ReadRecords.Good (.node q ks)) : NodeOK q ks := by
  apply ok_node
  apply shapes_ok h.shapes _ _ List.mem_cons_self _ (.refl _)
  intro t ht
  exact h.tokens _ (by simpa [Tree.tokensList] using ht)

private theorem first_block {n x : Tree} (h : x ∈ (bracedBlocks n.kids).headD []) : x ∈ n.kids := by
  cases e : bracedBlocks n.kids with
  | nil => simp [e] at h
  | cons b bs =>
    rw [e] at h
    exact mem_bracedBlocks (show b ∈ bracedBlocks n.kids by rw [e]; exact List.mem_cons_self) h

/-- A position holds either a statement or a chained value conditional. -/
structure Statement (s : Tree) : Prop where
  good : ReadRecords.Good s
  name : s.prod ∈ stmtNames ∨ s.prod = "value_if"

private theorem wrapped_statement {n : Tree} (h : ReadRecords.Good n) (p : n.prod = "stmt") : Statement n.stmt := by
  cases n with
  | leaf => simp [Tree.prod] at p
  | node q ks =>
    change q = "stmt" at p
    subst q
    obtain ⟨s, rfl, w⟩ := (node_ok_of h).2.1 rfl
    have ne : s.prod ≠ "" := by
      cases w
      case simple mem _ =>
        simp only [simpleNames, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp [Tree.prod]
      all_goals simp [Tree.prod]
    have mem : s ∈ (Tree.node "stmt" [s]).kids := List.mem_cons_self
    exact ⟨h.kid mem ne, .inl (h.among (q := "stmt") rfl mem ne stmtNames (by decide +kernel))⟩

private theorem block_statement {n x : Tree} {b : List Tree} (h : ReadRecords.Good n)
    (hb : b ∈ bracedBlocks n.kids) (hx : x ∈ b) (hw : Wrapped b) : Statement x.stmt := by
  obtain ⟨_, eq⟩ := hw x hx
  have prod : x.prod = "stmt" := by rw [eq]; rfl
  exact wrapped_statement (h.kid (mem_bracedBlocks hb hx) (by rw [prod]; decide)) prod

private theorem arm_statement {a x : Tree} (ha : ReadRecords.Good a) (prod : a.prod = "arm")
    (hx : x ∈ (bracedBlocks a.kids).headD []) : Statement x.stmt := by
  cases a with
  | leaf => simp [Tree.prod] at prod
  | node q ks =>
    cases (node_ok_of ha).2.2.2.1 prod with
    | arm plain op cl wrapped _ =>
      have eq := bb_form1 plain.2 op cl (wrapped_nodes wrapped)
      simp only [Tree.kids, eq, List.headD_cons] at hx
      exact block_statement ha (by rw [Tree.kids, eq]; exact List.mem_cons_self) hx wrapped

private theorem braces {n : Tree} {b : List Tree} (h : ReadRecords.Good n)
    (kind : n.prod ∈ ["if_stmt", "value_if", "loop_stmt", "for_stmt", "atomic_stmt"])
    (hb : b ∈ bracedBlocks n.kids) : Wrapped b := by
  cases n with
  | leaf => simp [Tree.prod] at kind
  | node q ks =>
    have ok := node_ok_of h
    simp only [Tree.prod, List.mem_cons, List.not_mem_nil, or_false] at kind
    have w : ∃ k, W k (.node q ks) := by
      rcases kind with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, ok.1 (by decide)⟩
      · exact ⟨_, ok.2.2.1 (.inl rfl)⟩
      all_goals exact ⟨_, ok.1 (by decide)⟩
    obtain ⟨k, w⟩ := w
    cases w <;> simp only [Tree.kids] at hb
    case simple mem _ => simp [simpleNames] at mem; rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp at kind
    all_goals try solve | simp at kind
    all_goals first
      | (rename_i plain op cl wrapped _
         rw [bb_form1 plain.2 op cl (wrapped_nodes wrapped)] at hb
         obtain rfl := List.mem_singleton.mp hb
         exact wrapped)
      | (rename_i plain op cl wrapped _ skip _ _
         rw [bb_formElif plain.2 op cl (wrapped_nodes wrapped) skip] at hb
         obtain rfl := List.mem_singleton.mp hb
         exact wrapped)
      | (rename_i plain op cl wrapped _ skip op' cl' wrapped' _
         rw [bb_formElse plain.2 op cl (wrapped_nodes wrapped) skip op' cl' (wrapped_nodes wrapped')] at hb
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
         rcases hb with rfl | rfl <;> assumption)

private theorem in_form {n x : Tree} {b : List Tree} (h : ReadRecords.Good n) (hb : b ∈ formBlocks n)
    (hx : x ∈ b) : Statement x.stmt := by
  have brace : n.prod ∈ ["if_stmt", "value_if", "loop_stmt", "for_stmt", "atomic_stmt"] →
      b ∈ bracedBlocks n.kids → Statement x.stmt :=
    fun kind mem => block_statement h mem hx (braces h kind mem)
  have first : n.prod ∈ ["if_stmt", "value_if", "loop_stmt", "for_stmt", "atomic_stmt"] →
      b ∈ [(bracedBlocks n.kids).headD []] → Statement x.stmt := by
    intro kind mem
    cases eq : bracedBlocks n.kids with
    | nil => simp [eq] at mem; simp [mem] at hx
    | cons a rest =>
      apply brace kind
      rw [eq] at mem ⊢
      rw [List.mem_singleton.mp mem]
      exact List.mem_cons_self
  have arm : b ∈ (n.kids.filter (·.prod == "arm")).map (fun a => (bracedBlocks a.kids).headD []) →
      Statement x.stmt := by
    intro mem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    obtain ⟨ha, name⟩ := List.mem_filter.mp ha
    have prod := eq_of_beq name
    exact arm_statement (h.kid ha (by rw [prod]; decide)) prod hx
  have chain : ∀ c, n.kids.find? (fun k => k.prod == "if_stmt" || k.prod == "value_if") = some c →
      b ∈ [[c]] → Statement x.stmt := by
    intro c found mem
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp hx
    have which := List.find?_some found
    simp only [Bool.or_eq_true, beq_iff_eq] at which
    have good := h.kid (List.mem_of_find?_eq_some found) (by rcases which with e | e <;> rw [e] <;> decide)
    have same : x.stmt = x := by
      cases x with
      | leaf => rfl
      | node q ks =>
        change q = "if_stmt" ∨ q = "value_if" at which
        rcases which with rfl | rfl <;> rfl
    rw [same]
    exact ⟨good, which.imp_left (fun e => by rw [e]; decide)⟩
  unfold formBlocks at hb
  dsimp only at hb
  repeat' split at hb
  all_goals first
    | exact absurd hb List.not_mem_nil
    | exact arm hb
    | exact first (by simp only [List.mem_cons]; repeat' first | left; assumption | right) hb
    | exact brace (by simp only [List.mem_cons]; repeat' first | left; assumption | right) hb
    | (rcases List.mem_append.mp hb with mem | mem
       · exact brace (by simp only [List.mem_cons]; repeat' first | left; assumption | right) mem
       · exact chain _ (by assumption) mem)

private theorem in_blocks {t x : Tree} {b : List Tree} (h : Statement t.stmt) (hb : b ∈ blocksOf t)
    (hx : x ∈ b) : Statement x.stmt := by
  unfold blocksOf at hb
  dsimp only at hb
  split at hb
  · rename_i v found
    unfold valueForm? at found
    split at found
    · have which := List.find?_some found
      simp only [Bool.or_eq_true, beq_iff_eq] at which
      exact in_form (h.good.kid (List.mem_of_find?_eq_some found)
        (by rcases which with e | e <;> rw [e] <;> decide)) hb hx
    · cases found
  · exact in_form h.good hb hx

private theorem at_position : ∀ (ss : List Tree) (p : SPos) {t : Tree},
    (∀ x ∈ ss, Statement x.stmt) → stmtAt ss p = some t → Statement t.stmt
  | _, [], _, _, found => by cases found
  | _, [_], _, all, found => all _ (List.mem_of_getElem? found)
  | ss, i :: k :: rest, t, all, found => by
    cases hs : ss[i]? with
    | none => simp [stmtAt, hs] at found
    | some outer =>
      cases hb : (blocksOf outer)[k]? with
      | none => simp [stmtAt, hs, hb] at found
      | some block =>
        simp only [stmtAt, hs, hb] at found
        exact at_position block rest (fun _ hx =>
          in_blocks (all _ (List.mem_of_getElem? hs)) (List.mem_of_getElem? hb) hx) found

theorem syntax_at {prm : RowParams} {src : Source} (formed : SourceFormed prm src)
    {f : SourceFn} (mem : f ∈ src.fns) {p : SPos} {t : Tree} (found : stmtAt f.body p = some t) :
    Statement t.stmt ∧ statementPlaced f p t.stmt = true := by
  have placed := formed.placed f mem p (mem_bodyPositions found)
  rw [found] at placed
  refine ⟨at_position f.body p ?_ found, placed⟩
  obtain ⟨d, good, _, rfl⟩ := good_fn formed mem
  intro x hx
  obtain ⟨inside, name⟩ := List.mem_filter.mp
    (show x ∈ ((bracedBlocks d.kids).headD []).filter (·.prod == "stmt") from hx)
  have prod := eq_of_beq name
  exact wrapped_statement (good.kid (first_block inside) (by rw [prod]; decide)) prod

/-- The two local checks of `statementPlaced` on executable nodes. -/
def localCheck : Tree → Bool
  | .node "pbase" [.leaf _] => true
  | .node "pbase" _ => false
  | .node "atom" [.leaf t] =>
    match literalValue t with
    | .ok _ => true
    | .error why => stuckOwner why != some .form
  | _ => true

structure Checked (n : Tree) : Prop where
  good : ReadRecords.Good n
  checked : ∃ fuel, n.size ≤ fuel ∧ (ownNodes true fuel n).all localCheck = true

theorem Statement.checked {s : Tree} (h : Statement s) {f : SourceFn} {p : SPos}
    (placed : statementPlaced f p s = true) : Checked s := by
  refine ⟨h.good, (s.tokens.length + 1) * 128, ?_, (Bool.and_eq_true_iff.mp placed).2⟩
  have bound : s.size ≤ 15 * s.tokens.length + 1 := size_bound h.good.shapes
  omega

def active (q : String) : Bool :=
  !["invariant_stmt", "header_invariant", "apart_clause", "proof_use"].contains q

theorem Checked.here {n : Tree} (h : Checked n) (live : active n.prod = true) : localCheck n = true := by
  obtain ⟨fuel, le, all⟩ := h.checked
  have pos : 0 < n.size := size_pos n
  cases fuel with
  | zero => omega
  | succ fuel =>
    apply List.all_eq_true.mp all
    cases n with
    | leaf => exact List.mem_cons_self
    | node q kids =>
      simp only [active, Tree.prod, Bool.not_eq_true'] at live
      simp only [ownNodes, Bool.true_and, live, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_self

theorem Checked.kid {n k : Tree} (h : Checked n) (live : active n.prod = true)
    (mem : k ∈ n.kids) (name : k.prod ≠ "")
    (plain : k.prod ∉ ["stmt", "if_stmt", "value_if"] ∨ n.prod = "let_stmt" ∧ k.prod ≠ "stmt") : Checked k := by
  obtain ⟨fuel, le, all⟩ := h.checked
  have lt := ReadRecords.kid_size mem
  cases fuel with
  | zero => omega
  | succ fuel =>
    refine ⟨h.good.kid mem name, fuel, by omega, List.all_eq_true.mpr ?_⟩
    intro x hx
    apply List.all_eq_true.mp all
    cases n with
    | leaf => cases mem
    | node q kids =>
      simp only [active, Tree.prod, Bool.not_eq_true'] at live
      simp only [ownNodes, Bool.true_and, live, Bool.false_eq_true, ↓reduceIte]
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨k, mem, ?_⟩
      rcases plain with plain | ⟨binding, other⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at plain
        simpa [plain.1, plain.2.1, plain.2.2] using hx
      · change q = "let_stmt" at binding
        subst q
        simpa [other] using hx

theorem Checked.literal {t : Tok} (h : Checked (.node "atom" [.leaf t])) {why : String}
    (err : literalValue t = .error why) : stuckOwner why ≠ some .form := by
  have ok := h.here (by rfl)
  simp [localCheck, err] at ok
  exact ok

theorem Checked.base {ks : List Tree} (h : Checked (.node "pbase" ks)) :
    ∃ x, ks = [.leaf x] := by
  have ok := h.here (by rfl)
  cases ks with
  | nil => cases ok
  | cons k rest =>
    cases k with
    | node => cases ok
    | leaf t =>
      cases rest with
      | nil => exact ⟨t, rfl⟩
      | cons => cases ok

end Kernel.FormedRows
