module

public import Whitefoot.ReadRecords.LiteralsProof

/-!
# Atoms, places, calls and expressions meet the source format (GRAM-5)
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open Modules (FileId RecordView WTok TyW PStep PlaceW AtomW CallW ExprW)
open L3.SourceRecord (token covered roleCovered tokensCovered typePath pathShape truthRow items)

/-! ## One of several children -/

/-- Every derivation of a production has one of some tokens or children. -/
theorem Good.oneOf {n : Tree} (h : Good n) {q : String} (hq : n.prod = q) (ys : List Terminal) (ps : List String)
    (t : onRhs q (needs (fun y => decide (y ∈ ys)) (fun p => decide (p ∈ ps))) = true) :
    (∃ y ∈ ys, ∃ t, leaf? n y = some t) ∨ ∃ p ∈ ps, ∃ k, child? n p = some k := by
  obtain ⟨r, hr, hs⟩ := h.derived
  rw [hq] at hr
  rcases needs_kid hs (onRhs_of t hr) with ⟨tok, y, m, e, s⟩ | ⟨p, ks, m, e⟩
  · refine .inl ⟨y, of_decide_eq_true e, ?_⟩
    have : (leaf? n y).isSome = true := List.find?_isSome.mpr ⟨_, mem_leaves.mpr m, s⟩
    exact Option.isSome_iff_exists.mp this
  · refine .inr ⟨p, of_decide_eq_true e, ?_⟩
    have : (child? n p).isSome = true := List.find?_isSome.mpr ⟨_, m, by simp [Tree.prod]⟩
    exact Option.isSome_iff_exists.mp this

theorem leaf_writes {n : Tree} {s : String} {t : Tok} (h : leaf? n (.fixed s) = some t) : writes n s = true :=
  List.any_eq_true.mpr ⟨t, List.mem_of_find?_eq_some h,
    by have := List.find?_some h; simpa [satisfies] using this⟩

/-- A production of fixed words alone. -/
def wordsOnly (e : Ebnf) : Bool :=
  match e with
  | .alt xs => xs.all fun
    | .term (.fixed s) => e.atoms.contains s
    | _ => false
  | _ => false

theorem fixed_word {n : Tree} (h : Good n) {q : String} (hq : n.prod = q) (t : onRhs q wordsOnly = true) :
    ∃ o, leaves n = [o] ∧ (production? q).any (fun p => p.rhs.atoms.contains o.text) = true := by
  obtain ⟨p, hp, hs⟩ := h.derived
  rw [hq] at hp
  have t := onRhs_of t hp
  rw [hp]
  simp only [Option.any_some]
  generalize p.rhs = e at t hs ⊢
  unfold wordsOnly at t
  split at t
  · obtain ⟨x, hx, hs⟩ := inv_alt hs
    have one := List.all_eq_true.mp t x hx
    split at one
    · obtain ⟨o, eq, s⟩ := inv_term hs
      refine ⟨o, ?_, ?_⟩
      · unfold leaves
        rw [eq]
        rfl
      · rw [text_of_fixed s]
        exact one
    · cases one
  · cases t

/-! ## Literals inside atoms and places -/

def LitOk : AtomW → Prop
  | .lit text suffix _ => L3.SourceRecord.literal text suffix = true
  | _ => True

def AtomOk (a : AtomW) : Prop := ∀ l ∈ a.literals, LitOk l
def PlaceOk (p : PlaceW) : Prop := ∀ l ∈ p.offsetLiterals, LitOk l
def StepOk (s : PStep) : Prop := ∀ l ∈ s.literals, LitOk l

theorem AtomOk.own {a : AtomW} (h : AtomOk a) : LitOk a := by
  cases a with
  | lit text suffix site => exact h _ (by simp [AtomW.literals])
  | _ => trivial

theorem steps_literals {l : AtomW} : ∀ {ss : List PStep}, l ∈ Modules.stepsLiterals ss → ∃ s ∈ ss, l ∈ s.literals
  | [], h => by simp [Modules.stepsLiterals] at h
  | s :: ss, h => by
    rw [Modules.stepsLiterals, List.mem_append] at h
    rcases h with h | h
    · exact ⟨s, by simp, h⟩
    · obtain ⟨x, hx, hl⟩ := steps_literals h
      exact ⟨x, List.mem_cons_of_mem _ hx, hl⟩

theorem place_ok {base : String} {ss : List PStep} {site : Modules.Site} (h : ∀ s ∈ ss, StepOk s) :
    PlaceOk { base, steps := ss, site } := by
  intro l hl
  rw [PlaceW.offsetLiterals] at hl
  obtain ⟨s, hs, hl⟩ := steps_literals hl
  exact h s hs l hl

/-- A reading that gives a value, which has `P`. -/
def Gives {α : Type} (f : FileId) (P : α → Prop) (res : Got (Option α)) : Prop :=
  ∃ v, res.1 = some v ∧ Fine f res.2 ∧ P v

theorem gather_gives {α : Type} {read : Tree → Got (Option α)} {ns : List Tree} {f : FileId} {P : α → Prop}
    (h : ∀ n ∈ ns, Gives f P (read n)) : Fine f (gather read ns).2 ∧ ∀ v ∈ (gather read ns).1, P v := by
  have := gather_all (C := fun _ _ => True) (read := read) (ns := ns) (f := f) (P := P) fun n hn => by
    obtain ⟨v, e, fine, p⟩ := h n hn
    exact ⟨v, e, fine, p, fun _ _ => trivial⟩
  exact ⟨this.1, this.2.1⟩

theorem atoms_ok : ∀ fuel : Nat,
    (∀ (w : Where) (n : Tree), Good n → n.prod = "atom" → n.size ≤ fuel → Gives w.file AtomOk (atomAt fuel w n)) ∧
    (∀ (w : Where) (n : Tree), Good n → n.prod = "place" → n.size ≤ fuel →
      PlaceOk (placeAt fuel w n).1 ∧ Fine w.file (placeAt fuel w n).2) ∧
    (∀ (w : Where) (n : Tree), Good n → n.prod = "psuffix" → n.size ≤ fuel → Gives w.file StepOk (stepAt fuel w n))
  | 0 => by
    refine ⟨fun w n _ _ sz => ?_, fun w n _ _ sz => ?_, fun w n _ _ sz => ?_⟩ <;>
    · have := size_pos' n
      omega
  | fuel + 1 => by
    obtain ⟨atom, place, step⟩ := atoms_ok fuel
    refine ⟨fun w n h hq sz => ?_, fun w n h hq sz => ?_, fun w n h hq sz => ?_⟩
    · rw [atomAt]
      cases h1 : leaf? n .literal with
      | some t =>
        refine ⟨_, rfl, fine_empty _, fun l hl => ?_⟩
        have hl : l ∈ (literalAtom w t).literals := hl
        unfold literalAtom at hl
        rw [AtomW.literals] at hl
        rw [List.mem_singleton.mp hl]
        exact literal_ok (h.word h1).sat
      | none =>
        cases h2 : child? n "borrow_expr" with
        | some b =>
          have fb := h.child h2
          obtain ⟨p, hp⟩ := fb.good.has fb.prod "place" (by decide +kernel)
          have fp := fb.good.child hp
          have := fb.size
          have := fp.size
          obtain ⟨a, b'⟩ := place w p fp.good fp.prod (by omega)
          dsimp only
          rw [hp]
          exact ⟨_, rfl, b', fun l hl => a l (by rwa [AtomW.literals] at hl)⟩
        | none =>
          cases h3 : child? n "place" with
          | some p =>
            have fp := h.child h3
            have := fp.size
            obtain ⟨a, b'⟩ := place w p fp.good fp.prod (by omega)
            refine ⟨_, rfl, b', fun l hl => ?_⟩
            split at hl <;> exact a l (by rwa [AtomW.literals] at hl)
          | none =>
            exfalso
            rcases h.oneOf hq [.literal] ["borrow_expr", "place"] (by decide +kernel) with ⟨y, hy, t, e⟩ | ⟨p, hp, k, e⟩
            · rw [List.mem_singleton.mp hy, h1] at e
              cases e
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · rw [h2] at e; cases e
              · rw [h3] at e; cases e
    · obtain ⟨b, hb⟩ := h.has hq "pbase" (by decide +kernel)
      have fb := h.child hb
      obtain ⟨x, hx⟩ := fb.good.hasLeaf fb.prod .ident (by decide +kernel)
      have outer := gather_gives (f := w.file) (P := StepOk) (read := stepAt fuel w) (ns := children n "psuffix")
        fun k hk => by
          have fk := h.childIn hk
          have := fk.size
          exact step w k fk.good fk.prod (by omega)
      have inner := gather_gives (f := w.file) (P := StepOk) (read := stepAt fuel w) (ns := children b "psuffix")
        fun k hk => by
          have fk := fb.good.childIn hk
          have := fk.size
          have := fb.size
          exact step w k fk.good fk.prod (by omega)
      rw [placeAt]
      dsimp only
      rw [hb]
      dsimp only
      rw [hx]
      dsimp only
      split
      · refine ⟨place_ok fun s hs => ?_, ((fine_report (by exact trivial)).append inner.1).append outer.1⟩
        rcases List.mem_append.mp hs with hs | hs
        · exact inner.2 s hs
        · exact outer.2 s hs
      · exact ⟨place_ok outer.2, outer.1⟩
    · rw [stepAt]
      cases h1 : child? n "atom" with
      | some a =>
        have fa := h.child h1
        have := fa.size
        obtain ⟨lo, elo, flo, plo⟩ := atom w a fa.good fa.prod (by omega)
        dsimp only
        rw [elo]
        cases h2 : child? n "range_tail" with
        | none => exact ⟨_, rfl, flo, fun l hl => plo l (by rwa [PStep.literals] at hl)⟩
        | some t =>
          have ft := h.child h2
          obtain ⟨b, hb⟩ := ft.good.has ft.prod "atom" (by decide +kernel)
          have f := ft.good.child hb
          have := ft.size
          have := f.size
          obtain ⟨hi, ehi, fhi, phi⟩ := atom w b f.good f.prod (by omega)
          dsimp only
          rw [hb]
          dsimp only
          rw [ehi]
          refine ⟨_, rfl, flo.append fhi, fun l hl => ?_⟩
          rw [PStep.literals] at hl
          rcases List.mem_append.mp hl with hl | hl
          · exact plo l hl
          · exact phi l hl
      | none =>
        dsimp only
        have none' : ∀ {s : PStep}, s.literals = [] → StepOk s := fun e l hl => by rw [e] at hl; cases hl
        cases h2 : leaf? n .ident with
        | some x =>
          cases h3 : leaf? n .typeid with
          | some v => exact ⟨_, rfl, fine_empty _, none' (by rw [PStep.literals])⟩
          | none => exact ⟨_, rfl, fine_empty _, none' (by rw [PStep.literals])⟩
        | none =>
          have caret : writes n "^" = true := by
            rcases h.oneOf hq [.ident, .fixed "^"] ["atom"] (by decide +kernel) with ⟨y, hy, t, e⟩ | ⟨p, hp, k, e⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · rw [h2] at e; cases e
              · exact leaf_writes e
            · rw [List.mem_singleton.mp hp, h1] at e
              cases e
          dsimp only
          rw [ite_eq_left caret]
          exact ⟨_, rfl, fine_empty _, none' (by rw [PStep.literals])⟩

theorem readAtom_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "atom") : Gives w.file AtomOk (readAtom w n) :=
  (atoms_ok _).1 w n h hq (by unfold steps; omega)

theorem readPlace_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "place") :
    PlaceOk (readPlace w n).1 ∧ Fine w.file (readPlace w n).2 :=
  (atoms_ok _).2.1 w n h hq (by unfold steps; omega)

/-! ## Calls -/

/-- What the source format asks of a call wherever it stands. -/
structure CallOk (c : CallW) : Prop where
  callee : (if c.bare.isEmpty && c.member.isNone then pathShape c.callee || truthRow c.callee
    else typePath c.callee) = true
  member : c.member.all (token [.ident, .typeid]) = true
  bare : items c.bare = true
  targs : items c.targs = true
  args : ∀ a ∈ c.args, AtomOk a.2

structure CallCovers (f : FileId) (r : RecordView) (c : CallW) : Prop where
  callee : (if c.member.isSome || isTypeSpelling (c.callee.comps.getLast?.getD "")
    then roleCovered f r (groupUse c.callee none default) else roleCovered f r (fnArgUse c.callee none default)) = true
  types : ∀ x ∈ c.bare ++ c.targs, tokensCovered f r x = true

/-- What a call's callee gives, by the parts of its path. -/
theorem Parts.call {c : CalleeParts} (p : Parts c) :
    (c.pack = none → c.member = none ∧ pathShape (pathOf c.path) = true) ∧
      (c.pack ≠ none → typePath (pathOf c.path) = true) ∧ c.member.all (fun m => token [.ident, .typeid] m.text) = true ∧
      ((pathOf c.path).single?.isSome = true ∨
        isTypeSpelling ((pathOf c.path).comps.getLast?.getD "") = c.pack.isSome) := by
  cases p with
  | @group k x pk _ _ name word front member =>
    have hp : c.path = c.names ++ [x] := by simp [CalleeParts.path, pk, name]
    rw [hp]
    refine ⟨fun no => (by rw [pk] at no; cases no), fun _ => front_type front word, ?_, .inr ?_⟩
    · cases hm : c.member with
      | none => rfl
      | some m => rcases member m (by simp [hm]) with w | w <;> exact token_of w (by simp)
    · rw [front_last front, pk]
      exact word.typeId
  | @function pre x pk hm names front word =>
    have hp : c.path = pre ++ [x] := by simp [CalleeParts.path, pk, names]
    rw [hp]
    refine ⟨fun _ => ⟨hm, front_shape front (.inl word)⟩, fun no => absurd pk no, by rw [hm]; rfl, .inr ?_⟩
    rw [front_last front, pk]
    exact word.notTypeId
  | @operation x pk hm names word =>
    have hp : c.path = [x] := by simp [CalleeParts.path, pk, names]
    rw [hp]
    refine ⟨fun _ => ⟨hm, ?_⟩, fun no => absurd pk no, by rw [hm]; rfl, .inl rfl⟩
    have : token [.ident, .typeid, .opname] x.text = true := token_of word (by simp)
    simpa [pathOf, pathShape, Modules.Path.single?] using this

theorem readInit_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "fieldinit") :
    Gives w.file (fun a : String × AtomW => AtomOk a.2) (readInit w n) := by
  obtain ⟨x, hx⟩ := h.hasLeaf hq .ident (by decide +kernel)
  obtain ⟨a, ha⟩ := h.has hq "atom" (by decide +kernel)
  have fa := h.child ha
  obtain ⟨v, e, fine, ok⟩ := readAtom_ok (w := w) fa.good fa.prod
  unfold readInit
  rw [hx, ha]
  dsimp only
  rw [e]
  exact ⟨_, rfl, fine, ok⟩

/-- An atom of a list, with an empty name. -/
theorem unnamed_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "atom") :
    Gives w.file (fun a : String × AtomW => AtomOk a.2) (let r := readAtom w n; (r.1.map ("", ·), r.2)) := by
  obtain ⟨v, e, fine, ok⟩ := readAtom_ok (w := w) h hq
  dsimp only
  rw [e]
  exact ⟨_, rfl, fine, ok⟩

theorem readArguments_ok {w : Where} {n : Tree} (h : Good n) :
    Fine w.file (readArguments w n).2 ∧ ∀ a ∈ (readArguments w n).1, AtomOk a.2 := by
  unfold readArguments
  cases h1 : child? n "atom_list" with
  | some l =>
    have fl := h.child h1
    exact gather_gives fun k hk => by
      have f := fl.good.childIn hk
      exact unnamed_ok f.good f.prod
  | none =>
    cases h2 : child? n "fieldinit_list" with
    | some l =>
      have fl := h.child h2
      exact gather_gives fun k hk => by
        have f := fl.good.childIn hk
        exact readInit_ok f.good f.prod
    | none => exact ⟨fine_empty _, fun _ hx => by cases hx⟩

/-- A call a reader gives. -/
def GivesCall (f : FileId) (res : Got (Option CallW)) : Prop :=
  ∃ c, res.1 = some c ∧ Fine f res.2 ∧ CallOk c ∧ ∀ r, Within r res.2 → CallCovers f r c

theorem readCall_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "call") : GivesCall w.file (readCall w n) := by
  obtain ⟨k, hk⟩ := h.has hq "callee" (by decide +kernel)
  obtain ⟨c, hc, ok⟩ := readCallee_ok (w := w) h false hk
  have targs := targsOf_ok (w := w) h
  have args := readArguments_ok (w := w) h
  have start : Fine w.file (if writes n "spawn" then
      { unread := [{ site := nodeSpan w.file n, form := .spawnCall }] } else {} : Met) := by
    split
    · exact fine_report (by exact trivial)
    · exact fine_empty _
  obtain ⟨plain, grouped, member, dom⟩ := ok.parts.call
  unfold readCall
  dsimp only
  rw [hc, hk]
  dsimp only
  refine ⟨_, rfl, (((start.append ok.fine).append targs.fine).append (fine_roots _ _)).append args.1, ?_, fun r hr => ?_⟩
  · constructor
    · dsimp only
      cases hp : c.parts.pack with
      | none =>
        have bare := ok.plain hp
        rw [bare, (plain hp).1, (plain hp).2]
        rfl
      | some _ =>
        have t := grouped (by rw [hp]; simp)
        have s := t
        unfold typePath at s
        rw [(Bool.and_eq_true_iff.mp s).1, t, Bool.true_or]
        split <;> rfl
    · dsimp only
      rw [Option.all_map]
      exact member
    · exact fills_items ok.bare
    · exact fills_items targs.fills
    · exact args.2
  · obtain ⟨hr, _⟩ := within_append.mp hr
    obtain ⟨hr, _⟩ := within_append.mp hr
    obtain ⟨hr, ht⟩ := within_append.mp hr
    obtain ⟨_, hc'⟩ := within_append.mp hr
    obtain ⟨look, bare⟩ := ok.covers r hc'
    constructor
    · dsimp only
      rw [role_group, role_function]
      rcases dom with one | dom
      · split <;> exact covered_single one
      · rw [dom]
        have cov := ok.parts.coversCall look
        cases hp : c.parts.pack with
        | none =>
          rw [(plain hp).1]
          rw [hp] at cov
          exact cov
        | some _ =>
          rw [hp] at cov
          rw [ite_eq_left (by simp)]
          exact cov
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact bare x hx
      · exact targs.covers r ht x hx

theorem readTruth_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "truth_apply") :
    GivesCall w.file (readTruth w n) := by
  obtain ⟨t, ht⟩ := h.has hq "truth_row" (by decide +kernel)
  have ft := h.child ht
  obtain ⟨o, ho, word⟩ := fixed_word ft.good ft.prod (by decide +kernel)
  have args := gather_gives (f := w.file) (P := fun a : String × AtomW => AtomOk a.2)
    (read := fun a => let r := readAtom w a; (r.1.map ("", ·), r.2)) (ns := children n "atom") fun k hk => by
      have f := h.childIn hk
      exact unnamed_ok f.good f.prod
  unfold readTruth
  rw [ht]
  simp only [Option.bind_some, ho, List.head?_cons]
  refine ⟨_, rfl, (fine_roots _ _).append args.1, ⟨?_, rfl, rfl, rfl, args.2⟩, fun r _ => ⟨?_, fun x hx => by cases hx⟩⟩
  · have : truthRow ⟨.here, [o.text]⟩ = true := word
    dsimp only
    rw [this, Bool.or_true]
    rfl
  · dsimp only
    rw [role_group, role_function]
    split <;> exact covered_single rfl

/-! ## Expressions -/

structure ExprOk (e : ExprW) : Prop where
  atoms : ∀ a ∈ e.atoms, AtomOk a
  call : ∀ c, e = .call c → CallOk c

def ExprCovers (f : FileId) (r : RecordView) (e : ExprW) : Prop := ∀ c, e = .call c → CallCovers f r c

/-- An expression a reader gives. -/
def GivesExpr (f : FileId) (res : Got (Option ExprW)) : Prop :=
  ∃ e, res.1 = some e ∧ Fine f res.2 ∧ ExprOk e ∧ ∀ r, Within r res.2 → ExprCovers f r e

theorem GivesCall.expr {f : FileId} {res : Got (Option CallW)} (h : GivesCall f res) :
    GivesExpr f (res.1.map .call, res.2) := by
  obtain ⟨c, e, fine, ok, cov⟩ := h
  rw [e]
  refine ⟨_, rfl, fine, ⟨fun a ha => ?_, fun c' e => by cases e; exact ok⟩, fun r hr c' e => by cases e; exact cov r hr⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact ok.args x hx

theorem operator_some {n : Tree} (h : Good n) (hq : n.prod = "infix_tail") : ∃ o, infixOperator n = some o := by
  unfold infixOperator
  cases h1 : child? n "infix_op" with
  | some k =>
    have f := h.child h1
    obtain ⟨o, ho, _⟩ := fixed_word f.good f.prod (by decide +kernel)
    exact ⟨o, by simp [ho]⟩
  | none =>
    rcases h.oneOf hq [] ["infix_op", "compare_op"] (by decide +kernel) with ⟨_, no, _⟩ | ⟨p, hp, k, e⟩
    · cases no
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [h1] at e; cases e
      · have f := h.child e
        obtain ⟨o, ho, _⟩ := fixed_word f.good f.prod (by decide +kernel)
        exact ⟨o, by simp [e, ho]⟩

theorem readExpr_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "expr") : GivesExpr w.file (readExpr w n) := by
  unfold readExpr
  cases h1 : child? n "call" with
  | some c =>
    have f := h.child h1
    exact (readCall_ok (w := w) f.good f.prod).expr
  | none =>
    cases h2 : child? n "truth_apply" with
    | some c =>
      have f := h.child h2
      exact (readTruth_ok (w := w) f.good f.prod).expr
    | none =>
      cases h3 : child? n "atom" with
      | some a =>
        have fa := h.child h3
        obtain ⟨x, ex, fx, px⟩ := readAtom_ok (w := w) fa.good fa.prod
        dsimp only
        cases h4 : child? n "infix_tail" with
        | none =>
          dsimp only
          rw [ex]
          refine ⟨_, rfl, fx, ⟨fun a ha => ?_, by simp⟩, fun _ _ => by simp [ExprCovers]⟩
          rw [List.mem_singleton.mp ha]
          exact px
        | some t =>
          have ft := h.child h4
          obtain ⟨o, ho⟩ := operator_some ft.good ft.prod
          obtain ⟨b, hb⟩ := ft.good.has ft.prod "atom" (by decide +kernel)
          have fb := ft.good.child hb
          obtain ⟨y, ey, fy, py⟩ := readAtom_ok (w := w) fb.good fb.prod
          dsimp only
          rw [ho, hb]
          dsimp only
          rw [ex, ey]
          refine ⟨_, rfl, fx.append fy, ⟨fun a ha => ?_, by simp⟩, fun _ _ => by simp [ExprCovers]⟩
          have ha : a ∈ [x, y] := ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact px
          · exact py
      | none =>
        exfalso
        rcases h.oneOf hq [] ["call", "truth_apply", "atom"] (by decide +kernel) with ⟨_, no, _⟩ | ⟨p, hp, k, e⟩
        · cases no
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · rw [h1] at e; cases e
          · rw [h2] at e; cases e
          · rw [h3] at e; cases e

theorem exprOf_ok {w : Where} {n : Tree} (h : Good n) {q : String} (hq : n.prod = q)
    (t : onRhs q (needs (fun _ => false) (· == "expr")) = true) : GivesExpr w.file (exprOf w n) := by
  obtain ⟨e, he⟩ := h.has hq "expr" t
  have f := h.child he
  unfold exprOf
  rw [he]
  exact readExpr_ok f.good f.prod

end Kernel.ReadRecords
