module

public import Whitefoot.ReadRecords.HeadersProof
public import Whitefoot.ReadRecords.Bodies

/-!
# Statements meet the source format (GRAM-4)
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open Modules (FileId RecordView StmtW StmtKind ArmW ArmHead ExprW AtomW PlaceW CallW)
open L3.SourceRecord (covered typePath)

/-! ## What the source format asks of a statement -/

/-- The place a statement writes beside its expressions. -/
def TargetOk (s : StmtW) : Prop :=
  match s.kind with
  | .assign target _ _ => PlaceOk target
  | .letDestr _ _ _ _ src _ => PlaceOk src
  | _ => True

def HeadOk : ArmHead → Prop
  | .lit text suffix => L3.SourceRecord.literal text suffix = true
  | _ => True

/-- The type a statement destructures, the literals of its arms and
the ordered expressions that gave a return list. -/
def FormOk (s : StmtW) (clean : Prop) : Prop :=
  match s.kind with
  | .letDestr q xs _ _ _ _ => typePath q = true ∧ xs = []
  | .matchS _ arms => ∀ a ∈ arms, HeadOk a.head
  | .ret es => ∃ w n, Good n ∧ n.prod = "return_stmt" ∧
      (gather (readExpr w) (children n "expr")).1 = es ∧
      (clean → (readSimple w n).2.unread = [])
  | _ => True

structure StmtReading (s : StmtW) (clean : Prop) : Prop where
  exprs : ∀ e ∈ s.exprs, ExprOk e
  target : TargetOk s
  form : FormOk s clean

abbrev StmtOk (s : StmtW) := StmtReading s False

/-- A report from a return statement also appears in the enclosing block. -/
theorem StmtReading.enclosing {s : StmtW} {small large : Prop} (ok : StmtReading s small)
    (part : large → small) : StmtReading s large := by
  refine ⟨ok.exprs, ok.target, ?_⟩
  have form := ok.form
  unfold FormOk at form ⊢
  cases kind : s.kind <;> rw [kind] at form <;> try exact form
  obtain ⟨w, n, good, prod, es, reports⟩ := form
  exact ⟨w, n, good, prod, es, fun h => reports (part h)⟩

structure StmtCovers (f : FileId) (r : RecordView) (s : StmtW) : Prop where
  exprs : ∀ e ∈ s.exprs, ExprCovers f r e
  form : ∀ q xs bs rest src moved, s.kind = .letDestr q xs bs rest src moved → covered f r .typeName q = true

theorem call_of {e : ExprW} {c : CallW} (h : c ∈ (match e with
    | .call c => [c]
    | _ => [] : List CallW)) : e = .call c := by
  cases e with
  | call x => rw [List.mem_singleton.mp h]
  | atom => cases h
  | «infix» => cases h

/-- Each call of a statement is one of its expressions. -/
theorem calls_exprs {s : StmtW} {c : CallW} (h : c ∈ s.calls) : .call c ∈ s.exprs := by
  obtain ⟨scope, kind, site⟩ := s
  cases kind with
  | letE x e => exact List.mem_singleton.mpr (call_of h).symm
  | letProp x e => exact List.mem_singleton.mpr (call_of h).symm
  | give e => exact List.mem_singleton.mpr (call_of h).symm
  | assign t e l => exact List.mem_singleton.mpr (call_of h).symm
  | atomicS => cases h
  | guardS e => exact List.mem_singleton.mpr (call_of h).symm
  | ifS e i o => exact List.mem_singleton.mpr (call_of h).symm
  | matchS e arms => exact List.mem_singleton.mpr (call_of h).symm
  | letList xs x => rw [List.mem_singleton.mp h]; exact List.mem_singleton.mpr rfl
  | call x => rw [List.mem_singleton.mp h]; exact List.mem_singleton.mpr rfl
  | ret es =>
    obtain ⟨e, he, m⟩ := List.mem_flatMap.mp h
    rw [← call_of m]
    exact he
  | letValue => cases h
  | letDestr => cases h
  | loop => cases h
  | forLoop => cases h
  | brk => cases h
  | cont => cases h

theorem offsets_ok {a l : AtomW} (m : l ∈ (match a with
    | .lit .. => []
    | .read p | .move p | .borrow p => p.offsetLiterals : List AtomW)) (h : AtomOk a) : LitOk l := by
  cases a with
  | lit => cases m
  | read p => exact h l (by rw [AtomW.literals]; exact m)
  | move p => exact h l (by rw [AtomW.literals]; exact m)
  | borrow p => exact h l (by rw [AtomW.literals]; exact m)

theorem StmtOk.literals {s : StmtW} (h : StmtOk s) : ∀ a ∈ s.literalAtoms, LitOk a := by
  intro a ha
  have own : ∀ b ∈ s.exprs.flatMap ExprW.atoms, AtomOk b := by
    intro b hb
    obtain ⟨e, he, m⟩ := List.mem_flatMap.mp hb
    exact (h.exprs e he).atoms b m
  unfold StmtW.literalAtoms at ha
  rcases List.mem_append.mp ha with ha | ha
  · exact (own a ha).own
  · unfold StmtW.offsetLiterals at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp ha
      exact offsets_ok m (own b hb)
    · have t := h.target
      unfold TargetOk at t
      split at ha
      · rename_i e
        rw [e] at t
        exact t a ha
      · rename_i e
        rw [e] at t
        exact t a ha
      · cases ha

/-! ## Readings of statements -/

/-- A statement a reader gives, wherever it stands. -/
def GivesStmt (f : FileId) (res : Got (Option StmtKind)) : Prop :=
  ∃ k, res.1 = some k ∧ Fine f res.2 ∧ (∀ scope site, StmtReading { scope, kind := k, site } (res.2.unread = [])) ∧
    ∀ r, Within r res.2 → ∀ scope site, StmtCovers f r { scope, kind := k, site }

structure BlockOk (f : FileId) (b : Block) : Prop where
  fine : Fine f b.met
  stmts : ∀ s ∈ b.stmts, StmtReading s (b.met.unread = [])
  covers : ∀ r, Within r b.met → ∀ s ∈ b.stmts, StmtCovers f r s

theorem block_empty (f : FileId) (k : Nat) : BlockOk f { next := k } :=
  ⟨fine_empty f, fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem block_met {f : FileId} {m : Met} (k : Nat) (h : Fine f m) : BlockOk f { next := k, met := m } :=
  ⟨h, fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem block_join {f : FileId} {a b : Block} (k : Nat) (ha : BlockOk f a) (hb : BlockOk f b) :
    BlockOk f { stmts := a.stmts ++ b.stmts, next := k, met := a.met ++ b.met } := by
  refine ⟨ha.fine.append hb.fine, fun s hs => ?_, fun r hr s hs => ?_⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact (ha.stmts s hs).enclosing fun h => (List.append_eq_nil_iff.mp h).1
    · exact (hb.stmts s hs).enclosing fun h => (List.append_eq_nil_iff.mp h).2
  · obtain ⟨x, y⟩ := within_append.mp hr
    rcases List.mem_append.mp hs with hs | hs
    · exact ha.covers r x s hs
    · exact hb.covers r y s hs

theorem block_fold {α : Type} {f : FileId} {step : Block → α → Block} : ∀ {ns : List α} {b : Block}, BlockOk f b →
    (∀ b, ∀ n ∈ ns, BlockOk f b → BlockOk f (step b n)) → BlockOk f (ns.foldl step b)
  | [], _, h, _ => h
  | n :: ns, _, h, each =>
    block_fold (ns := ns) (each _ n (by simp) h) fun b m hm => each b m (List.mem_cons_of_mem _ hm)

theorem block_after {f : FileId} {res : Got (Option StmtKind)} {b : Block} (h : GivesStmt f res) (hb : BlockOk f b)
    {more : Met} (hm : Fine f more) (scope : List Nat) (n : Tree) (w : Where) :
    BlockOk f (b.after res.1 scope n w (res.2 ++ more)) := by
  obtain ⟨k, e, fine, ok, cov⟩ := h
  unfold Block.after
  rw [e]
  refine ⟨(fine.append hm).append hb.fine, fun s hs => ?_, fun r hr s hs => ?_⟩
  · rcases List.mem_cons.mp hs with rfl | hs
    · exact (ok _ _).enclosing fun h => (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
    · exact (hb.stmts s hs).enclosing fun h => (List.append_eq_nil_iff.mp h).2
  · obtain ⟨x, y⟩ := within_append.mp hr
    rcases List.mem_cons.mp hs with rfl | hs
    · exact cov r (within_append.mp x).1 _ _
    · exact hb.covers r y s hs

/-- A statement with no more to be met. -/
theorem block_only {f : FileId} {res : Got (Option StmtKind)} {b : Block} (h : GivesStmt f res) (hb : BlockOk f b)
    (scope : List Nat) (n : Tree) (w : Where) : BlockOk f (b.after res.1 scope n w res.2) := by
  obtain ⟨k, e, fine, ok, cov⟩ := h
  unfold Block.after
  rw [e]
  refine ⟨fine.append hb.fine, fun s hs => ?_, fun r hr s hs => ?_⟩
  · rcases List.mem_cons.mp hs with rfl | hs
    · exact (ok _ _).enclosing fun h => (List.append_eq_nil_iff.mp h).1
    · exact (hb.stmts s hs).enclosing fun h => (List.append_eq_nil_iff.mp h).2
  · obtain ⟨x, y⟩ := within_append.mp hr
    rcases List.mem_cons.mp hs with rfl | hs
    · exact cov r x _ _
    · exact hb.covers r y s hs

/-- A statement of one expression and nothing else to check. -/
theorem gives_one {f : FileId} {res : Got (Option ExprW)} (h : GivesExpr f res) (g : ExprW → StmtKind)
    (own : ∀ e scope site, StmtW.exprs { scope, kind := g e, site } = [e])
    (plain : ∀ e scope site, TargetOk { scope, kind := g e, site } ∧ FormOk { scope, kind := g e, site } (res.2.unread = []))
    (no : ∀ e q xs bs rest src moved, g e ≠ .letDestr q xs bs rest src moved) :
    GivesStmt f (res.1.map g, res.2) := by
  obtain ⟨e, eq, fine, ok, cov⟩ := h
  rw [eq]
  refine ⟨g e, rfl, fine, fun scope site => ⟨fun x hx => ?_, (plain e scope site).1, (plain e scope site).2⟩,
    fun r hr scope site => ⟨fun x hx => ?_, fun q xs bs rest src moved c => absurd c (no e q xs bs rest src moved)⟩⟩
  · rw [own] at hx
    rw [List.mem_singleton.mp hx]
    exact ok
  · rw [own] at hx
    rw [List.mem_singleton.mp hx]
    exact cov r hr

/-- A statement with no expression. -/
theorem gives_bare {f : FileId} {k : StmtKind} {m : Met} (fine : Fine f m)
    (own : ∀ scope site, StmtW.exprs { scope, kind := k, site } = [])
    (plain : ∀ scope site, TargetOk { scope, kind := k, site } ∧ FormOk { scope, kind := k, site } (m.unread = []))
    (no : ∀ q xs bs rest src moved, k ≠ .letDestr q xs bs rest src moved) : GivesStmt f (some k, m) :=
  ⟨k, rfl, fine, fun scope site => ⟨fun x hx => (by rw [own] at hx; cases hx), (plain scope site).1, (plain scope site).2⟩,
    fun _ _ scope site => ⟨fun x hx => (by rw [own] at hx; cases hx), fun q xs bs rest src moved c =>
      absurd c (no q xs bs rest src moved)⟩⟩

theorem atomicHeader_ok {w : Where} {n : Tree} (h : Good n) (k : Nat) :
    GivesStmt w.file (atomicHeader w n k) := by
  unfold atomicHeader
  refine ⟨_, rfl, fine_join ?_, fun scope site => ⟨?_, trivial, trivial⟩,
    fun _ _ _ _ => ⟨?_, fun _ _ _ _ _ _ e => by cases e⟩⟩
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have found := h.childIn hp
    exact (readPlace_ok found.good found.prod).2
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨x, p⟩, hp, rfl⟩ := List.mem_map.mp ha
    have found := h.childIn (List.of_mem_zip hp).2
    refine ⟨fun b hb => ?_, fun _ e => by cases e⟩
    obtain rfl := List.mem_singleton.mp hb
    intro l hl
    rw [Modules.AtomW.literals] at hl
    exact (readPlace_ok (w := w) found.good found.prod).1 l hl
  · intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    intro c hc
    cases hc

theorem withGuard_ok {w : Where} {n : Tree} {inside : Block} (h : Good n)
    (ok : BlockOk w.file inside) (scope : List Nat) : BlockOk w.file (withGuard w n scope inside) := by
  unfold withGuard
  split
  · exact ok
  · rename_i g hg
    have f := h.child hg
    exact block_only (gives_one (readExpr_ok (w := w) f.good f.prod) .guardS (fun _ _ _ => rfl)
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ _ _ => by simp)) ok scope g w

theorem call_only {f : FileId} {res : Got (Option CallW)} (h : GivesCall f res) (g : CallW → StmtKind)
    (own : ∀ c scope site, StmtW.exprs { scope, kind := g c, site } = [.call c])
    (plain : ∀ c scope site, TargetOk { scope, kind := g c, site } ∧ FormOk { scope, kind := g c, site } (res.2.unread = []))
    (no : ∀ c q xs bs rest src moved, g c ≠ .letDestr q xs bs rest src moved) : GivesStmt f (res.1.map g, res.2) := by
  obtain ⟨c, eq, fine, ok, cov⟩ := h
  obtain ⟨e, ee, _, eok, ecov⟩ := GivesCall.expr ⟨c, eq, fine, ok, cov⟩
  rw [eq] at ee ⊢
  cases ee
  refine ⟨g c, rfl, fine, fun scope site => ⟨fun x hx => ?_, (plain c scope site).1, (plain c scope site).2⟩,
    fun r hr scope site => ⟨fun x hx => ?_, fun q xs bs rest src moved e => absurd e (no c q xs bs rest src moved)⟩⟩
  · rw [own] at hx
    rw [List.mem_singleton.mp hx]
    exact eok
  · rw [own] at hx
    rw [List.mem_singleton.mp hx]
    exact ecov r hr

/-! ## Statements without blocks -/

theorem childOf_found {n v : Tree} {ps : List String} (h : Good n) (hv : childOf n ps = some v)
    (ne : "" ∉ ps := by decide) : Good v ∧ v.prod ∈ ps ∧ v.size + 1 ≤ n.size := by
  have mem := List.mem_of_find?_eq_some hv
  have prod : v.prod ∈ ps := by simpa using List.find?_some hv
  exact ⟨h.kid mem fun e => ne (by rw [← e]; exact prod), prod, kid_size mem⟩

theorem childOf_some {n k : Tree} {p : String} {ps : List String} (h : child? n p = some k) (hp : p ∈ ps) :
    ∃ v, childOf n ps = some v := by
  have mem := List.mem_of_find?_eq_some h
  have prod : k.prod = p := by simpa using List.find?_some h
  have : (childOf n ps).isSome = true := List.find?_isSome.mpr ⟨k, mem, by rw [prod]; simpa using hp⟩
  exact Option.isSome_iff_exists.mp this

/-- The type a destructuring names. -/
theorem destructured {n p : Tree} (h : Good n) (hq : n.prod = "let_stmt") (hp : child? n "place" = some p) :
    ∃ pre x, structNames n = pre ++ [x] ∧ Front pre ∧ Word x .typeid := by
  unfold structNames
  cases hc : child? n "type_path" with
  | some q => exact type_path_names (h.child hc).good (h.child hc).prod
  | none =>
    obtain ⟨ks, rfl, s⟩ := h.open hq (e := .seq [k "let", .alt [
      .seq [.term .ident, k "=", .alt [r "ordinary_let_rhs", r "propagate_let_rhs", r "value_match", r "value_if"]],
      .seq [k "(", .term .ident, .plus (.seq [k ",", .term .ident]), k ")", k "=", r "call", k ";"],
      .seq [.alt [.term .typeid, r "type_path"], k "(",
        .opt (.alt [.seq [r "fieldbind_list", .opt (.seq [k ",", k ".."])], k ".."]), k ")", k "=", .opt (k "move"),
        r "place", k ";"]]]) (by decide +kernel)
    obtain ⟨l, b1, e1, sl, h1⟩ := seq_term s
    obtain ⟨a, b2, e2, ha, h2⟩ := inv_seqCons h1
    cases inv_seqNil h2
    have skip : ∀ q, child? (.node "let_stmt" ks) q = if ("" == q) = true then some (.leaf l) else
        child? (.node "let_stmt" a) q := by
      intro q
      rw [e1, e2, List.append_nil]
      unfold child?
      simp only [Tree.kids, List.find?_cons, Tree.prod]
      cases ("" == q) <;> rfl
    obtain ⟨y, hy, hs⟩ := inv_alt ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · rw [skip, ite_eq_right (by decide), absent_of hs "place" (by decide +kernel)] at hp
      cases hp
    · rw [skip, ite_eq_right (by decide), absent_of hs "place" (by decide +kernel)] at hp
      cases hp
    · obtain ⟨d, b3, e3, hd, _⟩ := inv_seqCons hs
      obtain ⟨z, hz, hh⟩ := inv_alt hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · obtain ⟨x, ex, sx⟩ := inv_term hh
        have wx : Word x .typeid := ⟨h.leaf (by simp [Tree.kids, e1, e2, e3, ex]), sx⟩
        have no : satisfies l .typeid = false :=
          unsat (h.leaf (by simp [Tree.kids, e1])) (text_of_fixed sl) (by decide +kernel)
        have lx : leaf? (.node "let_stmt" ks) .typeid = some x := by
          unfold leaf?
          rw [leaves_node, e1, e2, e3, ex]
          simp [no, sx]
        exact ⟨[], x, by rw [lx]; rfl, trivial, wx⟩
      · obtain ⟨_, ls, ex, _, _⟩ := inv_ref hh
        rw [e1, e2, e3, ex] at hc
        simp [child?, Tree.kids, Tree.prod] at hc

theorem fieldBinds_ok {w : Where} {n : Tree} (h : Good n) : Fine w.file (fieldBinds w n).2 := by
  unfold fieldBinds gather
  refine fine_join fun m hm => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  cases hl : child? n "fieldbind_list" with
  | none =>
    rw [hl] at hb
    cases hb
  | some l =>
    rw [hl] at hb
    have f := (h.child hl).good.childIn (p := "fieldbind") hb
    have s := f.good.rhs f.prod (e := .seq [.term .ident, k ":", .term .ident]) (by decide +kernel)
    obtain ⟨x, b1, e1, _, h1⟩ := seq_term s
    obtain ⟨c, b2, e2, _, h2⟩ := seq_term h1
    obtain ⟨y, b3, e3, _, h3⟩ := seq_term h2
    cases inv_seqNil h3
    have lv : leaves b = [x, c, y] := by
      show toksOf b.kids = _
      rw [e1, e2, e3]
      rfl
    unfold readFieldBind
    rw [lv]
    exact fine_empty _

theorem readLet_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "let_stmt")
    (value : childOf n ["value_if", "value_match"] = none ∨ leaf? n .ident = none) :
    GivesStmt w.file (readLet w n) := by
  unfold readLet
  cases h1 : child? n "call" with
  | some c =>
    have f := h.child h1
    exact call_only (readCall_ok f.good f.prod) (.letList _) (fun _ _ _ => rfl) (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ _ _ _ => by simp)
  | none =>
    cases h2 : child? n "place" with
    | some p =>
      have f := h.child h2
      obtain ⟨ok, fine⟩ := readPlace_ok (w := w) f.good f.prod
      obtain ⟨pre, x, nm, front, wx⟩ := destructured h hq h2
      dsimp only
      rw [nm]
      have fu := pathUse_fine w .typeName (pathOf (pre ++ [x])) (site := spanOf w.file (pre ++ [x])) rfl
      refine ⟨_, rfl, ((fu.append (fine_roots _ _)).append (fieldBinds_ok h)).append fine, fun scope site => ⟨fun e he => (by cases he), ok,
        front_type front wx, rfl⟩, fun r hr scope site => ⟨fun e he => (by cases he), ?_⟩⟩
      intro q xs bs rest src moved e
      cases e
      exact pathUse_covered (w := w) rfl (within_append.mp (within_append.mp (within_append.mp hr).1).1).1
    | none =>
      obtain ⟨x, hx⟩ : ∃ x, leaf? n .ident = some x := by
        rcases h.oneOf hq [.ident] ["place"] (by decide +kernel) with ⟨y, hy, t, e⟩ | ⟨p, hp, k', e⟩
        · rw [List.mem_singleton.mp hy] at e
          exact ⟨t, e⟩
        · rw [List.mem_singleton.mp hp, h2] at e
          cases e
      have value : childOf n ["value_if", "value_match"] = none := by
        rcases value with v | no
        · exact v
        · rw [hx] at no; cases no
      obtain ⟨v, hv⟩ : ∃ v, childOf n ["ordinary_let_rhs", "propagate_let_rhs"] = some v := by
        rcases h.oneOf hq [] ["call", "place", "ordinary_let_rhs", "propagate_let_rhs", "value_match", "value_if"]
          (by decide +kernel) with ⟨_, no, _⟩ | ⟨p, hp, k', e⟩
        · cases no
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [h1] at e; cases e
          · rw [h2] at e; cases e
          · exact childOf_some e (by simp)
          · exact childOf_some e (by simp)
          · obtain ⟨_, no⟩ := childOf_some (ps := ["value_if", "value_match"]) e (by simp)
            rw [value] at no; cases no
          · obtain ⟨_, no⟩ := childOf_some (ps := ["value_if", "value_match"]) e (by simp)
            rw [value] at no; cases no
      obtain ⟨good, prod, _⟩ := childOf_found h hv
      dsimp only
      rw [hv]
      dsimp only
      rw [hx]
      dsimp only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at prod
      have e : GivesExpr w.file (exprOf w v) := by
        rcases prod with prod | prod <;> exact exprOf_ok good prod (by decide +kernel)
      split
      · exact gives_one e (.letE _) (fun _ _ _ => rfl) (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ _ _ => by simp)
      · exact gives_one e (.letProp _) (fun _ _ _ => rfl) (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ _ _ => by simp)

/-- The statements `readSimple` reads. -/
def simpleStmts : List String :=
  ["let_stmt", "set_stmt", "expr_stmt", "return_stmt", "give_stmt", "break_stmt", "continue_stmt"]

theorem readSimple_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod ∈ simpleStmts)
    (value : childOf n ["value_if", "value_match"] = none ∨ leaf? n .ident = none) :
    GivesStmt w.file (readSimple w n) := by
  unfold readSimple
  simp only [simpleStmts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq
  · rw [ite_eq_left (by simp [hq])]
    exact readLet_ok h hq value
  · obtain ⟨p, hp⟩ := h.has hq "place" (by decide +kernel)
    have f := h.child hp
    obtain ⟨ok, fine⟩ := readPlace_ok (w := w) f.good f.prod
    obtain ⟨e, eq, fe, eok, ecov⟩ := exprOf_ok (w := w) h hq (by decide +kernel)
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp, eq]
    refine ⟨_, rfl, fine.append fe, fun scope site => ⟨fun x hx => ?_, ok, trivial⟩, fun r hr scope site =>
      ⟨fun x hx => ?_, fun _ _ _ _ _ _ no => by cases no⟩⟩
    · rw [List.mem_singleton.mp hx]
      exact eok
    · rw [List.mem_singleton.mp hx]
      exact ecov r (within_append.mp hr).2
  · obtain ⟨c, hc⟩ := h.has hq "call" (by decide +kernel)
    have f := h.child hc
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hc]
    exact call_only (readCall_ok f.good f.prod) .call (fun _ _ _ => rfl) (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ _ _ _ => by simp)
  · have es := gather_all (f := w.file) (read := readExpr w) (ns := children n "expr") (P := ExprOk)
      (C := ExprCovers w.file) fun k hk => readExpr_ok (h.childIn hk).good (h.childIn hk).prod
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, es.1, fun scope site => ⟨es.2.1, trivial, w, n, h, hq, rfl, by
      intro clear
      simp only [readSimple, hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      exact clear⟩, fun r hr scope site =>
      ⟨es.2.2 r hr, fun _ _ _ _ _ _ no => by cases no⟩⟩
  · simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact gives_one (exprOf_ok h hq (by decide +kernel)) .give (fun _ _ _ => rfl) (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ _ _ _ => by simp)
  · simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact gives_bare (fine_empty _) (fun _ _ => rfl) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ _ => by simp)
  · simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact gives_bare (fine_empty _) (fun _ _ => rfl) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ _ => by simp)

/-! ## Proofs -/

private theorem entryReports_ok (w : Where) (n : Tree) : Fine w.file (entryReports w n) := by
  refine ⟨by simp [entryReports], by simp [entryReports], ?_⟩
  intro u h
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  trivial

theorem readProof_ok {w : Where} {n : Tree} (h : Good n) : Fine w.file (readProof w n) := by
  unfold readProof
  refine Fine.append ?_ (entryReports_ok w n)
  split
  · exact readUses_ok (w := { w with role := .certificateStep }) (.inr h)
  · split
    · exact readUses_ok (w := { w with role := .certificateStep }) (.inr h)
    · split
      · refine fine_join fun m hm => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        exact readUses_ok (w := { w with role := if k.prod == "proof_use" then .certificateStep else .invariant }) (h.below hk)
      · exact readUses_ok (w := { w with role := .invariant }) (.inr h)

theorem headerProofs_ok {w : Where} {n : Tree} (h : Good n) : Fine w.file (headerProofs w n) := by
  unfold headerProofs
  refine fine_join fun m hm => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  obtain ⟨mem, e⟩ := List.mem_filter.mp hk
  exact readProof_ok (h.kid mem fun no => by rw [no] at e; exact absurd e (by decide))

/-! ## Statements with blocks -/

theorem armHead_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "arm") : Gives w.file HeadOk (armHead w n) := by
  unfold armHead
  cases h1 : leaf? n .typeid with
  | some v => exact ⟨_, rfl, fieldBinds_ok h, trivial⟩
  | none =>
    cases h2 : leaf? n .literal with
    | some t => exact ⟨_, rfl, fine_empty _, literal_ok (h.word h2).sat⟩
    | none =>
      cases h3 : leaf? n .ident with
      | some x => exact ⟨_, rfl, fine_empty _, trivial⟩
      | none =>
        have other : writes n "else" = true := by
          rcases h.oneOf hq [.typeid, .literal, .ident, .fixed "else"] [] (by decide +kernel) with ⟨y, hy, t, e⟩ | ⟨p, no, _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl
            · rw [h1] at e; cases e
            · rw [h2] at e; cases e
            · rw [h3] at e; cases e
            · exact leaf_writes e
          · cases no
        dsimp only
        rw [ite_eq_left other]
        exact ⟨_, rfl, fine_empty _, trivial⟩

theorem readHead_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "arm") :
    Gives w.file (fun x : ArmHead × Modules.Site => HeadOk x.1) (readHead w n) := by
  obtain ⟨v, e, fine, ok⟩ := armHead_ok (w := w) h hq
  unfold readHead
  dsimp only
  rw [e]
  exact ⟨_, rfl, fine, ok⟩

theorem readCounted_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "for_stmt") (inner : Nat) :
    GivesStmt w.file (readCounted w n inner) := by
  obtain ⟨b, hb⟩ := h.has hq "for_binding" (by decide +kernel)
  have f := h.child hb
  obtain ⟨x, hx⟩ := f.good.hasLeaf f.prod .ident (by decide +kernel)
  obtain ⟨lo, hi, two⟩ : ∃ lo hi, children b "atom" = [lo, hi] := by
    obtain ⟨ks, rfl, s⟩ := f.good.open f.prod (e := .seq [.term .ident, k "in", r "atom", k "..", r "atom"]) (by decide +kernel)
    obtain ⟨_, b1, rfl, _, h1⟩ := seq_term s
    obtain ⟨_, b2, rfl, _, h2⟩ := seq_term h1
    obtain ⟨lo, b3, rfl, h3⟩ := seq_ref h2
    obtain ⟨_, b4, rfl, _, h4⟩ := seq_term h3
    obtain ⟨hi, b5, rfl, h5⟩ := seq_ref h4
    cases inv_seqNil h5
    exact ⟨_, _, by simp [children, Tree.kids, Tree.prod]; exact ⟨rfl, rfl⟩⟩
  have fl := f.good.childIn (p := "atom") (k := lo) (by rw [two]; simp)
  have fh := f.good.childIn (p := "atom") (k := hi) (by rw [two]; simp)
  obtain ⟨a, ea, fa, pa⟩ := readAtom_ok (w := w) fl.good fl.prod
  obtain ⟨c, ec, fc, pc⟩ := readAtom_ok (w := w) fh.good fh.prod
  unfold readCounted
  rw [hb]
  dsimp only
  rw [hx, two]
  dsimp only
  rw [ea, ec]
  refine ⟨_, rfl, fa.append fc, fun scope site => ⟨fun e he => ?_, trivial, trivial⟩, fun r _ scope site =>
    ⟨fun e he c no => ?_, fun _ _ _ _ _ _ no => by cases no⟩⟩
  · have he : e ∈ [ExprW.atom a, ExprW.atom c] := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun x hx => (by rw [List.mem_singleton.mp hx]; exact pa), by simp⟩
    · exact ⟨fun x hx => (by rw [List.mem_singleton.mp hx]; exact pc), by simp⟩
  · subst no
    have he : ExprW.call c ∈ [ExprW.atom a, ExprW.atom _] := he
    simp at he

theorem branches_ok {n k : Tree} (h : Good n) (hk : k ∈ (branches n).1 ∨ k ∈ (branches n).2) :
    Good k ∧ k.prod = "stmt" ∧ k.size + 1 ≤ n.size := by
  have : k ∈ n.kids ∧ k.prod = "stmt" := by
    unfold branches at hk
    rcases hk with hk | hk
    · obtain ⟨m, e⟩ := List.mem_filter.mp hk
      exact ⟨(List.takeWhile_sublist _).subset m, by simpa using e⟩
    · obtain ⟨m, e⟩ := List.mem_filter.mp hk
      exact ⟨List.mem_of_mem_drop m, by simpa using e⟩
  exact ⟨h.kid this.1 (by rw [this.2]; decide), this.2, kid_size this.1⟩

theorem blocks_ok : ∀ fuel : Nat,
    (∀ (w : Where) (scope : List Nat) (k : Nat) (ns : List Tree),
      (∀ n ∈ ns, Good n ∧ n.prod = "stmt" ∧ 2 * n.size + 1 ≤ fuel) → BlockOk w.file (blockAt fuel w scope k ns)) ∧
    (∀ (w : Where) (scope : List Nat) (k : Nat) (n : Tree), Good n → n.prod = "stmt" → 2 * n.size ≤ fuel →
      BlockOk w.file (stmtAt fuel w scope k n)) ∧
    (∀ (w : Where) (scope : List Nat) (k : Nat) (n : Tree), Good n → n.prod = "if_stmt" ∨ n.prod = "value_if" →
      2 * n.size ≤ fuel → BlockOk w.file (condAt fuel w scope k n)) ∧
    (∀ (w : Where) (scope : List Nat) (k : Nat) (n : Tree), Good n → n.prod = "match_stmt" ∨ n.prod = "value_match" →
      2 * n.size ≤ fuel → BlockOk w.file (matchAt fuel w scope k n))
  | 0 => by
    refine ⟨fun w scope k ns h => ?_, fun w scope k n _ _ sz => ?_, fun w scope k n _ _ sz => ?_,
      fun w scope k n _ _ sz => ?_⟩
    · cases ns with
      | nil => rw [blockAt]; exact block_empty _ _
      | cons n ns =>
        have := (h n (by simp)).2.2
        omega
    all_goals
      have := size_pos' n
      omega
  | fuel + 1 => by
    obtain ⟨block, stmt, cond, mat⟩ := blocks_ok fuel
    refine ⟨fun w scope k ns h => ?_, fun w scope k n h hq sz => ?_, fun w scope k n h hq sz => ?_,
      fun w scope k n h hq sz => ?_⟩
    · rw [blockAt]
      refine block_fold (block_empty _ _) fun b n hn hb => ?_
      obtain ⟨g, p, s⟩ := h n hn
      exact block_join _ hb (stmt w scope b.next n g p (by omega))
    · -- a statement is one node
      obtain ⟨ks, rfl, s⟩ := h.open hq (e := .alt [r "let_stmt", r "set_stmt", r "expr_stmt", r "return_stmt",
        r "loop_stmt", r "for_stmt", r "invariant_stmt", r "break_stmt", r "continue_stmt", r "if_stmt", r "match_stmt",
        r "give_stmt", r "atomic_stmt"]) (by decide +kernel)
      obtain ⟨y, hy, hs⟩ := inv_alt s
      have one : ∃ q ls, ks = [.node q ls] ∧ y = r q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          obtain ⟨_, ls, e, _, _⟩ := inv_ref hs <;> exact ⟨_, ls, e, rfl⟩
      obtain ⟨q, ls, rfl, rfl⟩ := one
      have qs : q ∈ simpleStmts ++ ["loop_stmt", "for_stmt", "invariant_stmt", "if_stmt", "match_stmt", "atomic_stmt"] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, r, Ebnf.ref.injEq] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have mem : Tree.node q ls ∈ (Tree.node "stmt" [.node q ls]).kids := by simp [Tree.kids]
      have good : Good (.node q ls) := h.kid mem (by
        show q ≠ ""
        intro e
        rw [e] at qs
        exact absurd qs (by decide))
      have sub := kid_size mem
      have inside : ∀ (sc : List Nat) (j : Nat), BlockOk w.file (blockAt fuel w sc j (children (.node q ls) "stmt")) :=
        fun sc j => block w sc j _ fun x hx => by
          have f := good.childIn hx
          have := f.size
          exact ⟨f.good, f.prod, by omega⟩
      have hp : (Tree.node q ls).prod = q := rfl
      generalize Tree.node q ls = n at good sub inside hp sz ⊢
      rw [stmtAt]
      simp only [Tree.kids]
      rcases List.mem_append.mp qs with qs | qs
      · -- one that opens no block, or a value's
        have rest : (q == "if_stmt") = false ∧ (q == "match_stmt") = false ∧ (q == "loop_stmt") = false ∧
            (q == "for_stmt") = false ∧ (q == "invariant_stmt") = false ∧ (q == "atomic_stmt") = false := by
          simp only [simpleStmts, List.mem_cons, List.not_mem_nil, or_false] at qs
          rcases qs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rest
        simp only [hp, r1, r2, r3, r4, r5, r6, Bool.false_eq_true, ↓reduceIte]
        have simple : (childOf n ["value_if", "value_match"] = none ∨ leaf? n .ident = none) →
            BlockOk w.file (({ next := k } : Block).after (readSimple w n).1 scope n w (readSimple w n).2) := fun v =>
          block_only (readSimple_ok good (by rw [hp]; exact qs) v) (block_empty _ _) scope n w
        cases h1 : childOf n ["value_if", "value_match"] with
        | none => exact simple (.inl h1)
        | some v =>
          cases h2 : leaf? n .ident with
          | none => exact simple (.inr h2)
          | some x =>
            obtain ⟨gv, pv, sv⟩ := childOf_found good h1
            dsimp only
            have inner : BlockOk w.file (if (v.prod == "value_if") = true then condAt fuel w (scope ++ [k]) (k + 1) v
                else matchAt fuel w (scope ++ [k]) (k + 1) v) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at pv
              split
              · rename_i e
                exact cond w _ _ v gv (.inr (by simpa using e)) (by omega)
              · rename_i e
                rcases pv with pv | pv
                · rw [pv] at e
                  exact absurd (by decide) e
                · exact mat w _ _ v gv (.inr pv) (by omega)
            exact block_only (res := (some (.letValue x.text k), {})) (gives_bare (fine_empty _) (fun _ _ => rfl)
              (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ _ => by simp)) inner scope n w
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at qs
        rcases qs with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [hp, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          exact block_only (res := (some (.loop (labelOf n) k), headerProofs w n)) (gives_bare (headerProofs_ok good)
            (fun _ _ => rfl) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ _ => by simp)) (inside _ _) scope n w
        · simp only [hp, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          exact block_after (readCounted_ok good hp k) (inside _ _) (headerProofs_ok good) scope n w
        · simp only [hp, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          exact block_met k (readProof_ok good)
        · simp only [hp, String.reduceBEq, ↓reduceIte]
          exact cond w scope k n good (.inl hp) (by omega)
        · simp only [hp, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          exact mat w scope k n good (.inl hp) (by omega)
        · simp only [hp, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          exact block_only (atomicHeader_ok (w := w) good k)
            (withGuard_ok (w := w) good (inside _ _) (scope ++ [k])) scope n w
    · -- a conditional
      have e : GivesExpr w.file (exprOf w n) := by
        rcases hq with hq | hq <;> exact exprOf_ok h hq (by decide +kernel)
      have ne : n.prod ≠ "" := by rcases hq with hq | hq <;> rw [hq] <;> decide
      have part : ∀ {ns : List Tree}, (∀ x ∈ ns, x ∈ (branches n).1 ∨ x ∈ (branches n).2) → ∀ (sc : List Nat) (j : Nat),
          BlockOk w.file (blockAt fuel w sc j ns) := fun sub sc j => block w sc j _ fun x hx => by
        obtain ⟨a, b, c⟩ := branches_ok h (sub x hx)
        exact ⟨a, b, by omega⟩
      rw [condAt]
      dsimp only
      refine block_only (gives_one e (.ifS · k (k + 1)) (fun _ _ _ => rfl) (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun _ _ _ _ _ _ _ => by simp)) (block_join _ (part (fun x hx => .inl hx) _ _) ?_) scope n w
      cases hc : child? n n.prod with
      | some c =>
        have f := h.child hc ne
        have := f.size
        exact cond w _ _ c f.good (by rw [f.prod]; exact hq) (by omega)
      | none => exact part (fun x hx => .inr hx) _ _
    · -- a match
      have e : GivesExpr w.file (exprOf w n) := by
        rcases hq with hq | hq <;> exact exprOf_ok h hq (by decide +kernel)
      have heads := gather_gives (f := w.file) (read := readHead w)
        (ns := (Modules.indexed (children n "arm")).map (·.2)) (P := fun x : ArmHead × Modules.Site => HeadOk x.1)
        fun a ha => by
          obtain ⟨⟨i, x⟩, hx, rfl⟩ := List.mem_map.mp ha
          have f := h.childIn (indexed_mem hx)
          exact readHead_ok f.good f.prod
      rw [matchAt]
      dsimp only
      refine block_after (res := ((exprOf w n).1.map _, (exprOf w n).2)) ?_ (block_fold (block_empty _ _) ?_) heads.1 scope n w
      · obtain ⟨x, ex, fx, ok, cov⟩ := e
        rw [ex]
        refine ⟨_, rfl, fx, fun scope site => ⟨fun y hy => ?_, trivial, fun a ha => ?_⟩, fun r hr scope site =>
          ⟨fun y hy => ?_, fun _ _ _ _ _ _ no => by cases no⟩⟩
        · rw [List.mem_singleton.mp hy]
          exact ok
        · obtain ⟨⟨i, v, st⟩, hv, rfl⟩ := List.mem_map.mp ha
          exact heads.2 (v, st) (indexed_mem hv)
        · rw [List.mem_singleton.mp hy]
          exact cov r hr
      · rintro b ⟨i, a⟩ ha hb
        have fa := h.childIn (indexed_mem ha)
        have := fa.size
        exact block_join _ hb (block w _ _ _ fun x hx => by
          have f := fa.good.childIn hx
          have := f.size
          exact ⟨f.good, f.prod, by omega⟩)

/-- The statements of a body. -/
structure BodyOk (f : FileId) (res : List StmtW × Met) : Prop where
  fine : Fine f res.2
  statements : ∀ s ∈ res.1, StmtReading s (res.2.unread = [])
  covers : ∀ r, Within r res.2 → ∀ s ∈ res.1, StmtCovers f r s

theorem BodyOk.stmts {f : FileId} {res : List StmtW × Met} (ok : BodyOk f res)
    (s : StmtW) (hs : s ∈ res.1) : StmtOk s :=
  (ok.statements s hs).enclosing False.elim

theorem readBody_ok {w : Where} {n : Tree} (h : Good n) : BodyOk w.file (readBody w n) := by
  have b := (blocks_ok (steps n)).1 w [] 0 (children n "stmt") fun x hx => by
    have f := h.childIn hx
    have := f.size
    exact ⟨f.good, f.prod, by unfold steps; omega⟩
  exact ⟨b.fine, b.stmts, b.covers⟩

end Kernel.ReadRecords
