module

public import Whitefoot.ReadProgram.CallBoundaries
public import Whitefoot.ReadProgram.SignatureNames
public import Whitefoot.DescribeProof.RootTypes.Roots
public import Whitefoot.TypeProof.BoundaryNames

/-!
# The effect row of a boundary is the one its source writes (EFF-1)

A callable's row comes from the declaration's record, and a caller's state
reads the row of the declaration built at the instance. Both trees write the
same words there: a row names no type and no constant, so building the
instance changes none of them. The words give the entries back, their steps
included, since no name holds a `.` or a bracket.
-/

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Rows

open DeliveryProof ReadRecords Ebnf Header
open Modules (STok)

/-! ## The words of a row -/

/-- An entry of a row as it is written. -/
structure Line where
  cat : Cat
  root : String
  steps : List EffStep

def Line.path (l : Line) : List String := l.root :: l.steps.flatMap EffStep.rowTokens

def Line.flat (l : Line) : Cat × List String := (l.cat, l.path)

def category : Cat → String
  | .reads => "reads"
  | .writes => "writes"

def further : List Line → List String
  | [] => []
  | l :: ls => "," :: category l.cat :: "(" :: (l.path ++ ")" :: further ls)

def rowWords : List Line → List String
  | [] => ["pure"]
  | l :: ls => category l.cat :: "(" :: (l.path ++ ")" :: further ls)

theorem category_inj {c d : Cat} (h : category c = category d) : c = d := by
  cases c <;> cases d <;> first | rfl | exact absurd h (by decide)

theorem cut {s : String} : ∀ (a b : List String) {xs ys : List String}, s ∉ a → s ∉ b →
    a ++ s :: xs = b ++ s :: ys → a = b ∧ xs = ys
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], y :: b, _, _, _, hb, h => by
    have e : s = y := (List.cons.inj h).1
    exact absurd (by rw [e]; exact List.mem_cons_self) hb
  | x :: a, [], _, _, ha, _, h => by
    have e : x = s := (List.cons.inj h).1
    exact absurd (by rw [e]; exact List.mem_cons_self) ha
  | x :: a, y :: b, _, _, ha, hb, h => by
    obtain ⟨e, rest⟩ := List.cons.inj h
    obtain ⟨p, q⟩ := cut a b (fun m => ha (List.mem_cons_of_mem _ m)) (fun m => hb (List.mem_cons_of_mem _ m)) rest
    exact ⟨by rw [e, p], q⟩

theorem line_cut {x y : Line} {s t : List String} (hx : ")" ∉ x.path) (hy : ")" ∉ y.path)
    (h : category x.cat :: "(" :: (x.path ++ ")" :: s) = category y.cat :: "(" :: (y.path ++ ")" :: t)) :
    x.flat = y.flat ∧ s = t := by
  obtain ⟨c, h⟩ := List.cons.inj h
  obtain ⟨_, h⟩ := List.cons.inj h
  obtain ⟨p, rest⟩ := cut _ _ hx hy h
  exact ⟨by rw [Line.flat, Line.flat, category_inj c, p], rest⟩

theorem further_inj : ∀ (xs ys : List Line) {s t : List String}, (∀ l ∈ xs, ")" ∉ l.path) → (∀ l ∈ ys, ")" ∉ l.path) →
    s.head? ≠ some "," → t.head? ≠ some "," → further xs ++ s = further ys ++ t → xs.map Line.flat = ys.map Line.flat
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], y :: ys, s, t, _, _, hs, _, h => by
    have e : s = further (y :: ys) ++ t := h
    exact absurd (by rw [e]; rfl) hs
  | x :: xs, [], s, t, _, _, _, ht, h => by
    have e : t = further (x :: xs) ++ s := h.symm
    exact absurd (by rw [e]; rfl) ht
  | x :: xs, y :: ys, s, t, hx, hy, hs, ht, h => by
    simp only [further, List.cons_append, List.append_assoc] at h
    obtain ⟨same, rest⟩ := line_cut (hx x List.mem_cons_self) (hy y List.mem_cons_self) (List.cons.inj h).2
    rw [List.map_cons, List.map_cons, same, further_inj xs ys (fun l m => hx l (List.mem_cons_of_mem _ m))
      (fun l m => hy l (List.mem_cons_of_mem _ m)) hs ht rest]

/-- What follows a row does not start with a comma, so equal words write the
same entries. -/
theorem rowWords_inj : ∀ (xs ys : List Line) {s t : List String}, (∀ l ∈ xs, ")" ∉ l.path) → (∀ l ∈ ys, ")" ∉ l.path) →
    s.head? ≠ some "," → t.head? ≠ some "," → rowWords xs ++ s = rowWords ys ++ t → xs.map Line.flat = ys.map Line.flat
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], y :: ys, _, _, _, _, _, _, h => by
    have e : "pure" = category y.cat := (List.cons.inj h).1
    cases c : y.cat <;> rw [c] at e <;> exact absurd e (by decide)
  | x :: xs, [], _, _, _, _, _, _, h => by
    have e : category x.cat = "pure" := (List.cons.inj h).1
    cases c : x.cat <;> rw [c] at e <;> exact absurd e (by decide)
  | x :: xs, y :: ys, s, t, hx, hy, hs, ht, h => by
    simp only [rowWords, List.cons_append, List.append_assoc] at h
    obtain ⟨same, rest⟩ := line_cut (hx x List.mem_cons_self) (hy y List.mem_cons_self) h
    rw [List.map_cons, List.map_cons, same, further_inj xs ys (fun l m => hx l (List.mem_cons_of_mem _ m))
      (fun l m => hy l (List.mem_cons_of_mem _ m)) hs ht rest]

/-! ## The characters of a name -/

/-- A name with none of the characters that divide a suffix. -/
structure Plain (x : String) : Prop where
  nonempty : x.toList ≠ []
  dot : '.' ∉ x.toList
  left : '[' ∉ x.toList
  right : ']' ∉ x.toList

private theorem shaped_some {t : Tok} (h : t.shaped = true) : t.text.toList ≠ [] := by
  intro e
  have none_ : bytesOf t.text = [] := by unfold bytesOf; rw [e]; rfl
  unfold Tok.shaped at h
  rw [none_] at h
  simp [formSegment, formTokens] at h

/-- An upper word is letters and digits. -/
theorem upper_bytes {t : Tok} (h : t.shaped = true) (up : t.shape = .upper) :
    ∀ b ∈ bytesOf t.text, isUpperCont b = true := by
  unfold Tok.shaped at h
  split at h
  · next u formed =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨shape, text⟩ := h
    rw [up] at shape
    unfold formSegment at formed
    generalize bs : bytesOf t.text = l at formed ⊢
    have len : u.text.length = l.length := by rw [text, ← RenderInv.bytesOf_length, bs]
    cases l with
    | nil => exact fun _ h => by cases h
    | cons b rest =>
      rw [show (b :: rest).length + 1 = rest.length + 1 + 1 from rfl, RenderInv.formTokens_cons] at formed
      have view := RenderInv.formAt_view 0 b rest
      cases hf : formAt 0 (b :: rest) with
      | defect r s e w =>
        rw [hf] at formed
        cases formed
      | trivia n =>
        rw [hf] at formed
        dsimp only at formed
        by_cases hn : n = 0
        · subst hn
          cases formed
        · rw [ite_eq_right (by simpa using hn)] at formed
          have le := RenderInv.formTokens_text_le _ _ _ _ formed u List.mem_cons_self
          rw [List.length_drop, len] at le
          simp only [List.length_cons] at le
          omega
      | token sh n =>
        rw [hf] at formed view
        dsimp only at formed
        split at formed
        · cases formed
          dsimp only at shape len
          subst shape
          have first := ((L3.form_word hf).1 rfl).1
          rw [RenderInv.asciiText_length, List.length_take] at len
          cases view with
          | upper =>
            have le := RenderInv.spanWhile_le isUpperCont rest
            simp only [List.length_cons] at len
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · simp [isUpperCont, isLetterByte, first]
            · exact DescribeProof.RootTypes.span_all (by omega) x hx
        · cases formed
  · cases h

theorem lowerPlain {t : Tok} (h : t.shaped = true) (low : t.shape = .lower) : Plain t.text where
  nonempty := shaped_some h
  dot m := absurd (DescribeProof.RootTypes.lower_bytes h low _ (List.mem_map.mpr ⟨_, m, rfl⟩)) (by decide)
  left m := absurd (DescribeProof.RootTypes.lower_bytes h low _ (List.mem_map.mpr ⟨_, m, rfl⟩)) (by decide)
  right m := absurd (DescribeProof.RootTypes.lower_bytes h low _ (List.mem_map.mpr ⟨_, m, rfl⟩)) (by decide)

theorem upperPlain {t : Tok} (h : t.shaped = true) (up : t.shape = .upper) : Plain t.text where
  nonempty := shaped_some h
  dot m := absurd (upper_bytes h up _ (List.mem_map.mpr ⟨_, m, rfl⟩)) (by decide)
  left m := absurd (upper_bytes h up _ (List.mem_map.mpr ⟨_, m, rfl⟩)) (by decide)
  right m := absurd (upper_bytes h up _ (List.mem_map.mpr ⟨_, m, rfl⟩)) (by decide)

/-! ## The names of a suffix -/

private theorem split_cons : ∀ cs : List Char, ∃ w ws, splitAtDots cs = w :: ws
  | [] => ⟨_, _, rfl⟩
  | c :: cs => by
    obtain ⟨w, ws, eq⟩ := split_cons cs
    unfold splitAtDots
    rw [eq]
    dsimp only
    split <;> exact ⟨_, _, rfl⟩

private theorem split_at (ds : List Char) : ∀ cs : List Char, '.' ∉ cs →
    splitAtDots (cs ++ '.' :: ds) = cs :: splitAtDots ds
  | [], _ => by
    obtain ⟨w, ws, eq⟩ := split_cons ds
    rw [List.nil_append, splitAtDots, eq]
    rfl
  | c :: cs, no => by
    have ne : (c == '.') = false := beq_eq_false_iff_ne.mpr fun e => no (by rw [e]; exact List.mem_cons_self)
    rw [List.cons_append, splitAtDots, split_at ds cs (fun m => no (List.mem_cons_of_mem _ m))]
    simp [ne]

private theorem split_whole : ∀ cs : List Char, '.' ∉ cs → splitAtDots cs = [cs]
  | [], _ => rfl
  | c :: cs, no => by
    have ne : (c == '.') = false := beq_eq_false_iff_ne.mpr fun e => no (by rw [e]; exact List.mem_cons_self)
    rw [splitAtDots, split_whole cs (fun m => no (List.mem_cons_of_mem _ m))]
    simp [ne]

private theorem unbracketed {x : String} (h : Plain x) :
    (x.toList.filter fun c => c != '[' && c != ']') = x.toList := by
  apply List.filter_eq_self.mpr
  intro c hc
  have a : c ≠ '[' := fun e => h.left (by rw [← e]; exact hc)
  have b : c ≠ ']' := fun e => h.right (by rw [← e]; exact hc)
  simp [a, b]

private theorem filled {x : String} (h : Plain x) : (!x.toList.isEmpty) = true := by
  cases e : x.toList with
  | nil => exact absurd e h.nonempty
  | cons => rfl

/-- What `suffixNames` gives of a written step. -/
def names : EffStep → Bool × List String
  | .dot x => (false, [x])
  | .payload v f => (false, [v, f])
  | .index i => (true, [i])
  | .range lo hi => (true, [lo, hi])

def Named (e : EffStep) : Prop := suffixNames e.text = names e

private theorem named_of {s : String} {b : Bool} {ws : List String} {cs : List (List Char)}
    (start : s.startsWith "[" = b) (words : splitAtDots (s.toList.filter fun c => c != '[' && c != ']') = cs)
    (kept : (cs.filter (!·.isEmpty)).map String.ofList = ws) : suffixNames s = (b, ws) := by
  unfold suffixNames
  rw [start, words, kept]

private theorem opens (x : String) : ("[" ++ x).startsWith "[" = true := by
  rw [String.startsWith_string_iff, String.toList_append]
  exact List.prefix_append _ _

private theorem dotted (x : String) : ("." ++ x).startsWith "[" = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [String.startsWith_string_iff, String.toList_append] at h
  obtain ⟨tail, eq⟩ := h
  exact absurd (List.cons.inj (show '[' :: tail = '.' :: x.toList from eq)).1 (by decide)

private theorem keep_dot (cs : List Char) :
    (('.' :: cs).filter fun c => c != '[' && c != ']') = '.' :: cs.filter fun c => c != '[' && c != ']' := rfl

private theorem drop_left (cs : List Char) :
    (('[' :: cs).filter fun c => c != '[' && c != ']') = cs.filter fun c => c != '[' && c != ']' := rfl

private theorem drop_right :
    ([']'].filter fun c => c != '[' && c != ']') = [] := rfl

theorem named_dot {x : String} (h : Plain x) : Named (.dot x) := by
  show suffixNames ("." ++ x) = (false, [x])
  refine named_of (cs := [[], x.toList]) (dotted x) ?_ ?_
  · have chars : ("." ++ x).toList = '.' :: x.toList := by
      rw [String.toList_append]
      rfl
    rw [chars, keep_dot, unbracketed h]
    rw [show '.' :: x.toList = [] ++ '.' :: x.toList from rfl, split_at _ _ List.not_mem_nil, split_whole _ h.dot]
  · simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, filled h,
      List.filter_nil, List.map_cons, List.map_nil, String.ofList_toList]

theorem named_payload {v f : String} (hv : Plain v) (hf : Plain f) : Named (.payload v f) := by
  have text : (EffStep.payload v f).text = "." ++ (v ++ ("." ++ f)) := by
    simp only [EffStep.text, String.append_assoc]
  unfold Named
  rw [text]
  show _ = (false, [v, f])
  refine named_of (cs := [[], v.toList, f.toList]) (dotted _) ?_ ?_
  · have chars : ("." ++ (v ++ ("." ++ f))).toList = '.' :: (v.toList ++ '.' :: f.toList) := by
      rw [String.toList_append, String.toList_append, String.toList_append]
      rfl
    rw [chars, keep_dot, List.filter_append, keep_dot, unbracketed hv, unbracketed hf]
    rw [show '.' :: (v.toList ++ '.' :: f.toList) = [] ++ '.' :: (v.toList ++ '.' :: f.toList) from rfl,
      split_at _ _ List.not_mem_nil, split_at _ _ hv.dot, split_whole _ hf.dot]
  · simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, filled hv, filled hf,
      List.filter_nil, List.map_cons, List.map_nil, String.ofList_toList]

theorem named_index {i : String} (h : Plain i) : Named (.index i) := by
  have text : (EffStep.index i).text = "[" ++ (i ++ "]") := by simp only [EffStep.text, String.append_assoc]
  unfold Named
  rw [text]
  show _ = (true, [i])
  refine named_of (cs := [i.toList]) (opens _) ?_ ?_
  · have chars : ("[" ++ (i ++ "]")).toList = '[' :: (i.toList ++ [']']) := by
      rw [String.toList_append, String.toList_append]
      rfl
    rw [chars, drop_left, List.filter_append, drop_right, List.append_nil, unbracketed h, split_whole _ h.dot]
  · simp only [List.filter_cons, ↓reduceIte, filled h, List.filter_nil, List.map_cons, List.map_nil, String.ofList_toList]

theorem named_range {lo hi : String} (hl : Plain lo) (hh : Plain hi) : Named (.range lo hi) := by
  have text : (EffStep.range lo hi).text = "[" ++ (lo ++ (".." ++ (hi ++ "]"))) := by
    simp only [EffStep.text, String.append_assoc]
  unfold Named
  rw [text]
  show _ = (true, [lo, hi])
  refine named_of (cs := [lo.toList, [], hi.toList]) (opens _) ?_ ?_
  · have chars : ("[" ++ (lo ++ (".." ++ (hi ++ "]")))).toList =
        '[' :: (lo.toList ++ '.' :: '.' :: (hi.toList ++ [']'])) := by
      rw [String.toList_append, String.toList_append, String.toList_append, String.toList_append]
      rfl
    rw [chars, drop_left, List.filter_append, keep_dot, keep_dot, List.filter_append, drop_right, List.append_nil,
      unbracketed hl, unbracketed hh, split_at _ _ hl.dot]
    rw [show '.' :: hi.toList = [] ++ '.' :: hi.toList from rfl, split_at _ _ List.not_mem_nil, split_whole _ hh.dot]
  · simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, filled hl, filled hh,
      List.filter_nil, List.map_cons, List.map_nil, String.ofList_toList]

/-! ## The steps an entry is read with -/

/-- The steps are spelled as they were written (`Entry.spell`). -/
def Spelt (xs : List RStep) (count : Bool) (es : List EffStep) : Prop :=
  (count = true → xs ≠ []) ∧
    (if count then xs.dropLast.flatMap RStep.spell ++ [.dot "pages", .dot "len"] else xs.flatMap RStep.spell) = es

private theorem more {inv : Inventory} {t : Ty} {x : RStep} {rest : List EffStep} {xs : List RStep} {n : Bool}
    {es : List EffStep}
    (ih : ∀ u ys p, entrySteps inv u (rest.map EffStep.text) = some (ys, p) → Spelt ys p rest)
    (h : ((l3Step inv t x).bind fun u => (entrySteps inv u (rest.map EffStep.text)).map fun (ys, p) => (x :: ys, p)) =
      some (xs, n)) (eq : es = x.spell ++ rest) : Spelt xs n es := by
  obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ys, p⟩, got, made⟩ := Option.map_eq_some_iff.mp h
  cases made
  obtain ⟨some_, spelt⟩ := ih u ys _ got
  refine ⟨fun _ => List.cons_ne_nil _ _, ?_⟩
  rw [eq, ← spelt]
  cases n with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl, List.dropLast_cons_of_ne_nil (some_ rfl), List.flatMap_cons, List.append_assoc]

theorem spelled {inv : Inventory} : ∀ (es : List EffStep), (∀ e ∈ es, Named e) → ∀ (t : Ty) (xs : List RStep) (n : Bool),
    entrySteps inv t (es.map EffStep.text) = some (xs, n) → Spelt xs n es
  | [], _, t, xs, n, h => by
    simp only [List.map_nil, entrySteps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun no => (by cases no), rfl⟩
  | e :: rest, good, t, xs, n, h => by
    have all (rs : List EffStep) (lt : rs.length ≤ rest.length) (sub : ∀ k ∈ rs, k ∈ rest) (u : Ty) (ys : List RStep)
        (p : Bool) (got : entrySteps inv u (rs.map EffStep.text) = some (ys, p)) : Spelt ys p rs :=
      spelled rs (fun k m => good k (List.mem_cons_of_mem _ (sub k m))) u ys p got
    have whole := all rest (Nat.le_refl _) (fun _ m => m)
    have first : suffixNames e.text = names e := good e List.mem_cons_self
    rw [List.map_cons] at h
    unfold entrySteps at h
    dsimp only at h
    split at h
    · rename_i i eq
      rw [first] at eq
      cases e <;> simp [names] at eq
      subst eq
      exact more whole h rfl
    · rename_i lo hi eq
      rw [first] at eq
      cases e <;> simp [names] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact more whole h rfl
    · rename_i v f eq
      rw [first] at eq
      cases e <;> simp [names] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact more whole h rfl
    · rename_i m eq
      rw [first] at eq
      cases e <;> simp [names] at eq
      subst eq
      split at h
      · exact more whole h rfl
      split at h
      · exact more whole h rfl
      split at h
      · rename_i pages
        cases eq_of_beq pages
        cases rest with
        | nil =>
          rw [List.map_nil] at h
          cases h
        | cons e' rest' =>
          rw [List.map_cons] at h
          dsimp only at h
          have second : suffixNames e'.text = names e' := good e' (List.mem_cons_of_mem _ List.mem_cons_self)
          split at h
          · rename_i i eq
            rw [second] at eq
            cases e' <;> simp [names] at eq
            subst eq
            exact more (x := .page _) (all rest' (Nat.le_succ _) (fun _ m => List.mem_cons_of_mem _ m)) h rfl
          · rename_i eq
            rw [second] at eq
            cases e' <;> simp [names] at eq
            subst eq
            split at h
            · rename_i last
              cases h
              have none_ := (Bool.and_eq_true_iff.mp last).1
              cases rest' with
              | nil => exact ⟨fun _ => List.cons_ne_nil _ _, rfl⟩
              | cons => cases none_
            · cases h
          · cases h
      · obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
        refine more (x := .part w) whole h ?_
        unfold windowPart? at hw
        split at hw <;> cases hw <;> rfl
    · cases h
termination_by es => es.length
decreasing_by all_goals (simp only [List.length_cons] <;> omega)

/-! ## The tree of a row -/

theorem joined_words (e : EffStep) : String.join e.rowTokens = e.text := by
  cases e <;> simp only [EffStep.rowTokens, EffStep.text, String.join_cons, String.join_nil, String.append_empty,
    String.append_assoc]

private theorem closing {t : Tok} (v : t.readable = true) (h : t.shape = .lower ∨ t.shape = .upper) : ")" ≠ t.text := by
  intro e
  have p := DescribeProof.RootTypes.readable_text (shape := .punct) (t := t) (by decide +kernel) (by decide) v e.symm
  rcases h with h | h <;> rw [h] at p <;> cases p

private theorem lowerOf {t : Tok} (ok : satisfies t .ident = true) : t.shape = .lower :=
  eq_of_beq (Bool.and_eq_true_iff.mp ok).1

theorem suffix {n : Tree} (sh : Shapes (.ref "epsuffix") [n]) (v : Valid n) :
    ∃ e : EffStep, n.prod = "epsuffix" ∧ n.tokens.map Tok.text = e.rowTokens ∧ ")" ∉ e.rowTokens ∧
      ((∀ t ∈ n.tokens, t.shaped = true) → Named e) := by
  obtain ⟨_, ks, one, _, _⟩ := inv_ref sh
  obtain rfl := List.singleton_inj.mp one
  have h := rhs sh (e := .alt [.seq [k ".", .term .ident], .seq [k ".", .term .typeid, k ".", .term .ident],
    .seq [k "[", .term .ident, .opt (r "erange"), k "]"]]) (by decide +kernel)
  obtain ⟨e, he, h⟩ := inv_alt h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨d, _, rfl, hd, h⟩ := seq_term h
    obtain ⟨x, _, rfl, hx, h⟩ := seq_term h
    obtain rfl := inv_seqNil h
    have dot : d.text = "." := eq_of_beq hd
    have toks : (Tree.node "epsuffix" [.leaf d, .leaf x]).tokens = [d, x] := rfl
    refine ⟨.dot x.text, rfl, by rw [toks, List.map_cons, List.map_cons, dot]; rfl, ?_, ?_⟩
    · have a := closing (v x (by rw [toks]; simp)) (.inl (lowerOf hx))
      simp [EffStep.rowTokens, a]
    · exact fun formed => named_dot (lowerPlain (formed x (by rw [toks]; simp)) (lowerOf hx))
  · obtain ⟨d, _, rfl, hd, h⟩ := seq_term h
    obtain ⟨x, _, rfl, hx, h⟩ := seq_term h
    obtain ⟨d', _, rfl, hd', h⟩ := seq_term h
    obtain ⟨y, _, rfl, hy, h⟩ := seq_term h
    obtain rfl := inv_seqNil h
    have dot : d.text = "." := eq_of_beq hd
    have dot' : d'.text = "." := eq_of_beq hd'
    have up : x.shape = .upper := eq_of_beq hx
    have toks : (Tree.node "epsuffix" [.leaf d, .leaf x, .leaf d', .leaf y]).tokens = [d, x, d', y] := rfl
    refine ⟨.payload x.text y.text, rfl,
      by rw [toks, List.map_cons, List.map_cons, List.map_cons, List.map_cons, dot, dot']; rfl, ?_, ?_⟩
    · have a := closing (v x (by rw [toks]; simp)) (.inr up)
      have b := closing (v y (by rw [toks]; simp)) (.inl (lowerOf hy))
      simp [EffStep.rowTokens, a, b]
    · exact fun formed => named_payload (upperPlain (formed x (by rw [toks]; simp)) up)
        (lowerPlain (formed y (by rw [toks]; simp)) (lowerOf hy))
  · obtain ⟨o, _, rfl, ho, h⟩ := seq_term h
    obtain ⟨x, _, rfl, hx, h⟩ := seq_term h
    obtain ⟨m, _, rfl, hm, h⟩ := inv_seqCons h
    obtain ⟨c, _, rfl, hc, h⟩ := seq_term h
    obtain rfl := inv_seqNil h
    have open_ : o.text = "[" := eq_of_beq ho
    have close : c.text = "]" := eq_of_beq hc
    rcases inv_opt hm with rfl | hm
    · have toks : (Tree.node "epsuffix" (.leaf o :: .leaf x :: ([] ++ [.leaf c]))).tokens = [o, x, c] := rfl
      refine ⟨.index x.text, rfl, by rw [toks, List.map_cons, List.map_cons, List.map_cons, open_, close]; rfl, ?_, ?_⟩
      · have a := closing (v x (by rw [toks]; simp)) (.inl (lowerOf hx))
        simp [EffStep.rowTokens, a]
      · exact fun formed => named_index (lowerPlain (formed x (by rw [toks]; simp)) (lowerOf hx))
    · obtain ⟨_, es, rfl, _, _⟩ := inv_ref hm
      have inner := rhs hm (e := .seq [k "..", .term .ident]) (by decide +kernel)
      obtain ⟨d, _, rfl, hd, inner⟩ := seq_term inner
      obtain ⟨y, _, rfl, hy, inner⟩ := seq_term inner
      obtain rfl := inv_seqNil inner
      have dots : d.text = ".." := eq_of_beq hd
      have toks : (Tree.node "epsuffix" (.leaf o :: .leaf x :: ([.node "erange" [.leaf d, .leaf y]] ++ [.leaf c]))).tokens =
          [o, x, d, y, c] := rfl
      refine ⟨.range x.text y.text, rfl, by
        rw [toks, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, open_, dots, close]; rfl, ?_, ?_⟩
      · have a := closing (v x (by rw [toks]; simp)) (.inl (lowerOf hx))
        have b := closing (v y (by rw [toks]; simp)) (.inl (lowerOf hy))
        simp [EffStep.rowTokens, a, b]
      · exact fun formed => named_range (lowerPlain (formed x (by rw [toks]; simp)) (lowerOf hx))
          (lowerPlain (formed y (by rw [toks]; simp)) (lowerOf hy))

theorem suffixes : ∀ (ss : List Tree), (∀ n ∈ ss, Shapes (.ref "epsuffix") [n]) → (∀ n ∈ ss, Valid n) →
    ∃ es : List EffStep, ss.filter (·.prod == "epsuffix") = ss ∧
      (Tree.tokensList ss).map Tok.text = es.flatMap EffStep.rowTokens ∧ ")" ∉ es.flatMap EffStep.rowTokens ∧
      ss.map (fun s => String.join (s.tokens.map Tok.text)) = es.map EffStep.text ∧
      ((∀ t ∈ Tree.tokensList ss, t.shaped = true) → ∀ e ∈ es, Named e)
  | [], _, _ => ⟨[], rfl, rfl, List.not_mem_nil, rfl, fun _ _ h => by cases h⟩
  | s :: ss, sh, v => by
    obtain ⟨e, prod, words, free, named⟩ := suffix (sh s List.mem_cons_self) (v s List.mem_cons_self)
    obtain ⟨es, all, text, clear, joins, every⟩ := suffixes ss (fun n h => sh n (List.mem_cons_of_mem _ h))
      (fun n h => v n (List.mem_cons_of_mem _ h))
    refine ⟨e :: es, ?_, ?_, ?_, ?_, ?_⟩
    · simp [prod, all]
    · rw [Tree.tokensList, List.map_append, words, text, List.flatMap_cons]
    · rw [List.flatMap_cons]
      exact fun h => (List.mem_append.mp h).elim free clear
    · rw [List.map_cons, List.map_cons, joins, words, joined_words]
    · intro formed k hk
      rw [Tree.tokensList] at formed
      rcases List.mem_cons.mp hk with rfl | hk
      · exact named fun t h => formed t (List.mem_append_left _ h)
      · exact every (fun t h => formed t (List.mem_append_right _ h)) k hk

/-- An entry as `writtenEffects` reads it of an `effect` node. -/
def pathOf (e : Tree) : Option (String × List String) :=
  (e.kids.find? (·.prod == "effect_path")).bind fun p =>
    match p.tokens.map (·.text) with
    | x :: rest => some (x, rest)
    | [] => none

private theorem path_effect (t o z : Tok) (ps : List Tree) :
    pathOf (.node "effect" (.leaf t :: .leaf o :: ([.node "effect_path" ps] ++ [.leaf z]))) =
      match (Tree.node "effect_path" ps).tokens.map Tok.text with
      | x :: rest => some (x, rest)
      | [] => none := rfl

def Line.written (l : Line) : String × List String := (l.root, l.steps.flatMap EffStep.rowTokens)

/-- The record's tokens of an entry. -/
def Line.recorded (l : Line) : List STok :=
  .lit (category l.cat) :: .binder l.root :: l.steps.map fun e => .lit e.text

structure OneLine (n : Tree) (l : Line) : Prop where
  prod : n.prod = "effect"
  words : n.tokens.map Tok.text = category l.cat :: "(" :: (l.path ++ [")"])
  free : ")" ∉ l.path
  kind : ∀ c : Cat, hasLeaf n.kids (category c) = (l.cat == c)
  path : pathOf n = some l.written
  record : ∀ w, (readEffect w n).1 = l.recorded
  named : (∀ t ∈ n.tokens, t.shaped = true) → ∀ e ∈ l.steps, Named e
  head : ∃ t rest, n.tokens = t :: rest ∧ token t = (.lower, category l.cat)

theorem line {n : Tree} (sh : Shapes (.ref "effect") [n]) (v : Valid n) : ∃ l, OneLine n l := by
  obtain ⟨_, ks, one, _, _⟩ := inv_ref sh
  obtain rfl := List.singleton_inj.mp one
  have h := rhs sh (e := .alt [.seq [k "reads", k "(", r "effect_path", k ")"],
    .seq [k "writes", k "(", r "effect_path", k ")"]]) (by decide +kernel)
  have start : ∃ (c : Cat) (t : Tok) (rest : List Tree), ks = .leaf t :: rest ∧ token t = (.lower, category c) ∧
      Shapes (.seq [k "(", r "effect_path", k ")"]) rest := by
    obtain ⟨e, he, h⟩ := inv_alt h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> obtain ⟨t, l, rfl, ok, h⟩ := seq_term h
    · exact ⟨.reads, t, l, rfl, fixed (under v List.mem_cons_self) ok (by decide +kernel) (by decide), h⟩
    · exact ⟨.writes, t, l, rfl, fixed (under v List.mem_cons_self) ok (by decide +kernel) (by decide), h⟩
  obtain ⟨c, t, _, rfl, word_, h⟩ := start
  obtain ⟨o, _, rfl, ho, h⟩ := seq_term h
  obtain ⟨_, _, rfl, hp, last⟩ := inv_seqCons h
  obtain ⟨_, ps, rfl, _, _⟩ := inv_ref hp
  obtain ⟨z, _, rfl, hz, last⟩ := seq_term last
  obtain rfl := inv_seqNil last
  have inner := rhs hp (e := .seq [r "epbase", .star (r "epsuffix")]) (by decide +kernel)
  obtain ⟨_, ss, rfl, hb, hs⟩ := inv_seqCons inner
  obtain ⟨_, bs, rfl, _, _⟩ := inv_ref hb
  obtain ⟨x, rfl, hx⟩ := inv_term (rhs hb (e := .term .ident) (by decide +kernel))
  obtain ⟨a, b, rfl, ha, hb'⟩ := inv_seqCons hs
  obtain rfl := inv_seqNil hb'
  have text : t.text = category c := congrArg Prod.snd word_
  have open_ : o.text = "(" := eq_of_beq ho
  have close : z.text = ")" := eq_of_beq hz
  have toks : (Tree.node "effect" (.leaf t :: .leaf o :: ([.node "effect_path"
      ([.node "epbase" [.leaf x]] ++ (a ++ []))] ++ [.leaf z]))).tokens = t :: o :: (x :: Tree.tokensList a ++ [z]) := by
    simp [Tree.tokens, Tree.tokensList]
  have below : ∀ u ∈ x :: Tree.tokensList a, u ∈ t :: o :: (x :: Tree.tokensList a ++ [z]) := by
    intro u hu
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hu))
  have valid : ∀ u ∈ x :: Tree.tokensList a, u.readable = true := by
    intro u hu
    exact v u (by rw [toks]; exact below u hu)
  obtain ⟨es, all, words, free, joins, named⟩ := suffixes a
    (RenderInv.star_ref_each a.length a (Nat.le_refl _) ha)
    (fun n hn u hu => valid u (List.mem_cons_of_mem _ (RenderInv.mem_tokensList hn hu)))
  have pathWords : (Tree.node "effect_path" ([.node "epbase" [.leaf x]] ++ (a ++ []))).tokens.map Tok.text =
      x.text :: es.flatMap EffStep.rowTokens := by
    rw [← words]
    simp [Tree.tokens, Tree.tokensList]
  refine ⟨{ cat := c, root := x.text, steps := es }, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toks]
    simp only [List.map_cons, List.map_append, List.map_nil, text, open_, close, words, Line.path]
  · intro bad
    rcases List.mem_cons.mp bad with e | bad
    · exact closing (valid x List.mem_cons_self) (.inl (lowerOf hx)) e
    · exact free bad
  · intro d
    have no : ∀ s : Cat, ("(" == category s) = false ∧ (")" == category s) = false := by
      intro s
      cases s <;> decide
    simp only [hasLeaf, Tree.kids, List.any_cons, List.any_nil, List.singleton_append,
      open_, close, text, (no d).1, (no d).2, Bool.or_false]
    cases c <;> cases d <;> first | rfl | decide
  · rw [path_effect]
    simp only [pathWords, Line.written]
  · intro w
    have found : child? (.node "effect_path" ([.node "epbase" [.leaf x]] ++ (a ++ []))) "epbase" =
        some (.node "epbase" [.leaf x]) := rfl
    have outer : child? (.node "effect" (.leaf t :: .leaf o :: ([.node "effect_path"
        ([.node "epbase" [.leaf x]] ++ (a ++ []))] ++ [.leaf z]))) "effect_path" =
          some (.node "effect_path" ([.node "epbase" [.leaf x]] ++ (a ++ []))) := rfl
    have lead : (leaves (.node "effect" (.leaf t :: .leaf o :: ([.node "effect_path"
        ([.node "epbase" [.leaf x]] ++ (a ++ []))] ++ [.leaf z])))).head? = some t := rfl
    have rest : children (.node "effect_path" ([.node "epbase" [.leaf x]] ++ (a ++ []))) "epsuffix" = a := by
      have drop : children (.node "effect_path" ([.node "epbase" [.leaf x]] ++ (a ++ []))) "epsuffix" =
          (a ++ []).filter (·.prod == "epsuffix") := rfl
      rw [drop, List.append_nil, all]
    unfold readEffect
    rw [lead, outer]
    dsimp only
    rw [found]
    dsimp only
    rw [rest, show (Tree.node "epbase" [.leaf x]).tokens = [x] from rfl, List.map_cons, List.map_nil,
      String.join_cons, String.join_nil, String.append_empty, text]
    have same := congrArg (List.map STok.lit) joins
    rw [List.map_map, List.map_map] at same
    exact congrArg (fun l => STok.lit (category c) :: .binder x.text :: l) same
  · intro formed
    refine named fun u hu => formed u ?_
    rw [toks]
    exact below u (List.mem_cons_of_mem _ hu)
  · exact ⟨t, _, toks, word_⟩

/-- What the children of a row write, read by both readings. -/
structure Lines (ks : List Tree) (ls : List Line) : Prop where
  free : ∀ l ∈ ls, ")" ∉ l.path
  written : ∀ c : Cat, (ks.filter fun e => e.prod == "effect" && hasLeaf e.kids (category c)).filterMap pathOf =
    (ls.filter (·.cat == c)).map Line.written
  recorded : ∀ w, (ks.filter (·.prod == "effect")).flatMap (fun n => (readEffect w n).1) = ls.flatMap Line.recorded
  named : (∀ t ∈ Tree.tokensList ks, t.shaped = true) → ∀ l ∈ ls, ∀ e ∈ l.steps, Named e

theorem Lines.nil : Lines [] [] :=
  ⟨fun _ h => (by cases h), fun _ => rfl, fun _ => rfl, fun _ _ h => (by cases h)⟩

theorem Lines.leaf {t : Tok} {ks : List Tree} {ls : List Line} (h : Lines ks ls) : Lines (.leaf t :: ks) ls := by
  refine ⟨h.free, fun c => ?_, fun w => ?_, fun formed => h.named fun u hu => formed u ?_⟩
  · rw [← h.written c]
    rfl
  · rw [← h.recorded w]
    rfl
  · rw [Tree.tokensList]
    exact List.mem_append_right _ hu

theorem Lines.cons {n : Tree} {l : Line} {ks : List Tree} {ls : List Line} (one : OneLine n l) (h : Lines ks ls) :
    Lines (n :: ks) (l :: ls) := by
  refine ⟨?_, fun c => ?_, fun w => ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact one.free
    · exact h.free x hx
  · rw [List.filter_cons, List.filter_cons, one.prod, one.kind c]
    cases same : l.cat == c with
    | false => exact h.written c
    | true =>
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.map_cons]
      rw [List.filterMap_cons_some one.path, h.written c]
  · rw [List.filter_cons, one.prod]
    simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons]
    rw [one.record w, h.recorded w]
  · intro formed x hx
    rw [Tree.tokensList] at formed
    rcases List.mem_cons.mp hx with rfl | hx
    · exact one.named fun t ht => formed t (List.mem_append_left _ ht)
    · exact h.named (fun t ht => formed t (List.mem_append_right _ ht)) x hx

private theorem commas : ∀ (n : Nat) (ks : List Tree), ks.length ≤ n → (∀ k ∈ ks, Valid k) →
    Shapes (.star (.seq [k ",", r "effect"])) ks →
    ∃ ls, Lines ks ls ∧ (Tree.tokensList ks).map Tok.text = further ls
  | 0, ks, le, _, _ => by
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp le)
    exact ⟨[], .nil, rfl⟩
  | n + 1, ks, le, v, sh => by
    rcases RenderInv.shapes_star_inv sh with rfl | ⟨a, b, rfl, ha, hb⟩
    · exact ⟨[], .nil, rfl⟩
    obtain ⟨c, _, rfl, hc, ha⟩ := seq_term ha
    obtain ⟨_, _, rfl, he, ha⟩ := inv_seqCons ha
    obtain rfl := inv_seqNil ha
    obtain ⟨_, es, rfl, _, _⟩ := inv_ref he
    obtain ⟨l, one⟩ := line he (v _ (by simp))
    have short : b.length ≤ n := by
      simp only [List.append_nil, List.cons_append, List.nil_append, List.length_cons] at le
      omega
    obtain ⟨ls, lines, words⟩ := commas n b short (fun x hx => v x (by simp [hx])) hb
    refine ⟨l :: ls, .leaf (.cons one lines), ?_⟩
    change (c :: ((Tree.node "effect" es).tokens ++ Tree.tokensList b)).map Tok.text = _
    rw [List.map_cons, List.map_append, one.words, words, show c.text = "," from eq_of_beq hc, further]
    simp only [List.cons_append, List.append_assoc, List.nil_append]

/-- The entries of an `effects` node, with its words and the word it starts
with. -/
theorem row {ks : List Tree} (sh : Shapes (.ref "effects") [.node "effects" ks]) (v : Valid (.node "effects" ks)) :
    ∃ ls, Lines ks ls ∧ (Tree.node "effects" ks).tokens.map Tok.text = rowWords ls ∧
      ∃ t rest, (Tree.node "effects" ks).tokens = t :: rest ∧
        visible (token t) ∈ ["pure", "reads", "writes"] := by
  have h := rhs sh (e := .alt [k "pure", .seq [r "effect", .star (.seq [k ",", r "effect"])]]) (by decide +kernel)
  obtain ⟨e, he, h⟩ := inv_alt h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨t, rfl, ok⟩ := inv_term h
    have eq := fixed (sh := .lower) (under v List.mem_cons_self) ok (by decide +kernel) (by decide)
    refine ⟨[], .leaf .nil, ?_, t, [], rfl, by rw [eq]; decide⟩
    change [t.text] = ["pure"]
    rw [show t.text = "pure" from eq_of_beq ok]
  · obtain ⟨_, b, rfl, ha, hb⟩ := inv_seqCons h
    obtain ⟨_, es, rfl, _, _⟩ := inv_ref ha
    obtain ⟨c, _, rfl, hc, hb⟩ := inv_seqCons hb
    obtain rfl := inv_seqNil hb
    obtain ⟨l, one⟩ := line ha (under v (by simp))
    obtain ⟨ls, lines, words⟩ := commas c.length c (Nat.le_refl _) (fun x hx => under v (by simp [hx])) hc
    obtain ⟨t, rest, toks, word_⟩ := one.head
    have shape : (Tree.node "effects" ([.node "effect" es] ++ (c ++ []))).tokens =
        (Tree.node "effect" es).tokens ++ Tree.tokensList c := by
      rw [List.append_nil]
      rfl
    refine ⟨l :: ls, ?_, ?_, t, rest ++ Tree.tokensList c, ?_, ?_⟩
    · rw [List.append_nil, List.singleton_append]
      exact .cons one lines
    · rw [shape, List.map_append, one.words, words, rowWords]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
    · rw [shape, toks, List.cons_append]
    · rw [word_]
      cases l.cat <;> decide

theorem written_effects {d : Tree} {ks : List Tree} {ls : List Line}
    (found : d.kids.find? (·.prod == "effects") = some (.node "effects" ks)) (lines : Lines ks ls) (c : Cat) :
    writtenEffects d (category c) = (ls.filter (·.cat == c)).map Line.written := by
  rw [← lines.written c]
  unfold writtenEffects
  rw [found]
  rfl

/-! ## The row of a record -/

/-- What `writtenEntries` keeps while it reads a row from its end: the suffixes
since the last root, that root, and the entries done. -/
abbrev Scan := (List String × Option String) × List WrittenEntry

private theorem scans : ∃ f : STok → Scan → Scan, (∀ row, writtenEntries row = (row.foldr f (([], none), [])).2) ∧
    (∀ s after done, f (.lit s) ((after, none), done) = ((s :: after, none), done)) ∧
    (∀ r after u done, f (.binder r) ((after, u), done) = ((after, some r), done)) ∧
    ∀ c r after done, f (.lit (category c)) ((after, some r), done) = (([], none), (c, r, after) :: done) := by
  refine ⟨_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro s after done
    dsimp only
    split <;> simp_all
  · intro r after u done
    cases u <;> rfl
  · intro c r after done
    cases c <;> first | rfl | simp [category]

private theorem literals (f : STok → Scan → Scan) (tail : List STok) (done : List WrittenEntry)
    (law : ∀ s after, f (.lit s) ((after, none), done) = ((s :: after, none), done))
    (init : Scan) (base : tail.foldr f init = (([], none), done)) :
    ∀ ss : List String, (ss.map STok.lit ++ tail).foldr f init = ((ss, none), done)
  | [] => base
  | s :: ss => by
    rw [List.map_cons, List.cons_append, List.foldr_cons, literals f tail done law init base ss, law]

theorem recorded_entries (ls : List Line) (lead : List STok) (one : lead = [] ∨ lead = [.lit "pure"]) :
    writtenEntries (lead ++ ls.flatMap Line.recorded) =
      ls.map fun l => (l.cat, l.root, l.steps.map EffStep.text) := by
  obtain ⟨f, reads, plain, root, entry⟩ := scans
  rw [reads]
  have body : (ls.flatMap Line.recorded).foldr f (([], none), []) =
      (([], none), ls.map fun l => (l.cat, l.root, l.steps.map EffStep.text)) := by
    clear one
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have texts : (l.steps.map fun e => STok.lit e.text) = (l.steps.map EffStep.text).map STok.lit := by
        rw [List.map_map]
        rfl
      rw [List.flatMap_cons, Line.recorded, texts, List.cons_append, List.cons_append, List.foldr_cons, List.foldr_cons,
        literals f _ _ (fun s after => plain s after _) _ ih, root, entry, List.map_cons]
  rcases one with rfl | rfl
  · rw [List.nil_append, body]
  · rw [List.singleton_append, List.foldr_cons, body, plain]

theorem recorded_row {ks : List Tree} {ls : List Line} (lines : Lines ks ls) (w : Where) :
    writtenEntries (readRow w (.node "effects" ks)).1 = ls.map fun l => (l.cat, l.root, l.steps.map EffStep.text) := by
  have rows : (readRow w (.node "effects" ks)).1 =
      (if ReadRecords.writes (.node "effects" ks) "pure" then [.lit "pure"] else []) ++ ls.flatMap Line.recorded := by
    rw [← lines.recorded w]
    unfold readRow
    dsimp only
    rw [List.flatMap_map]
    rfl
  rw [rows]
  apply recorded_entries
  split
  · exact .inr rfl
  · exact .inl rfl

/-- The entries a boundary spells are the ones written. -/
theorem spelled_rows {inv : Inventory} {ps : List (String × MT)} (c : Cat) : ∀ (ls : List Line),
    (∀ l ∈ ls, ∀ e ∈ l.steps, Named e) →
    (∀ l ∈ ls, (readEntry inv ps (l.cat, l.root, l.steps.map EffStep.text)).isSome = true) →
    ((((((ls.map fun l => (l.cat, l.root, l.steps.map EffStep.text)).map (readEntry inv ps)).filterMap id).map
      RowEntry.entry).filter (·.cat == c)).map fun e => (e.root, e.spell.suffixes.flatMap EffStep.rowTokens)) =
        (ls.filter (·.cat == c)).map Line.written
  | [], _, _ => rfl
  | l :: ls, named, read => by
    have rest := spelled_rows c ls (fun x h => named x (List.mem_cons_of_mem _ h)) (fun x h => read x (List.mem_cons_of_mem _ h))
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (read l List.mem_cons_self)
    have same : e.entry.cat = l.cat ∧ e.entry.root = l.root ∧ e.entry.spell.suffixes = l.steps := by
      unfold readEntry at he
      obtain ⟨t, _, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨steps, count⟩, got, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp he
      cases he
      exact ⟨rfl, rfl, (spelled l.steps (named l List.mem_cons_self) t steps count got).2⟩
    rw [List.map_cons, List.map_cons, he, List.filterMap_cons_some (f := id) (a := some e) (b := e) rfl]
    rw [List.map_cons, List.filter_cons, List.filter_cons, same.1]
    cases l.cat == c with
    | false => exact rest
    | true =>
      simp only [↓reduceIte, List.map_cons]
      rw [rest, same.2.1, same.2.2]
      rfl

/-! ## Building an instance keeps the row -/

def rowProductions := ["effects", "effect", "effect_path", "epbase"]

def rowTerminals : List Terminal :=
  [.fixed "pure", .fixed "reads", .fixed "writes", .fixed "(", .fixed ")", .fixed ",", .ident]

private theorem rowGrammar : ∀ q ∈ rowProductions,
    onRhs q (fun e => (termsE e).all (fun y => rowTerminals.any fun z => decide (y = z)) &&
      (refsE e).all fun q' => q' == "epsuffix" || rowProductions.contains q') = true := by
  decide +kernel

private theorem inert (m : Header.Mode) (i : Nat) (a : Around) {t : Tok} (h : t.shape = .lower ∨ t.shape = .punct) :
    (rewrite m.setting i a (.leaf t)).toks.map token = [token t] := by
  have eq := leaf (some m) 0 h
  simp only [Header.emit, rewrite] at eq ⊢
  exact eq

private theorem through (m : Header.Mode) (i : Nat) (a : Around) {q : String} (hq : q ∈ rowProductions) (ks : List Tree) :
    ∃ b, rewrite m.setting (i + 1) a (.node q ks) = Out.join (ks.map (rewrite m.setting i b)) := by
  refine ⟨if clauseProductions.contains q then { a with clause := true } else a, ?_⟩
  simp only [rowProductions, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [rewrite]

theorem kept (m : Header.Mode) : ∀ (i : Nat) (a : Around) (n : Tree), n.prod = "epsuffix" ∨ n.prod ∈ rowProductions →
    Shapes (.ref n.prod) [n] → Valid n → (rewrite m.setting i a n).toks.map token = n.tokens.map token := by
  intro i
  induction i with
  | zero =>
    intro a n _ sh _
    obtain ⟨_, ks, one, _, _⟩ := inv_ref sh
    rw [List.singleton_inj.mp one]
    simp [rewrite, Setting.report]
  | succ i ih =>
    intro a n hq sh v
    obtain ⟨p, ks, one, hp, hs⟩ := inv_ref sh
    have e := List.singleton_inj.mp one
    rcases hq with hq | hq
    · rw [e, hq]
      simp [rewrite]
    · obtain ⟨b, out⟩ := through m i a hq ks
      rw [e, out, Tree.tokens, flatten]
      simp only [Out.join, List.flatMap_map, List.map_flatMap]
      rw [List.flatMap_def, List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro x hx
      obtain ⟨terms, refs⟩ := Bool.and_eq_true_iff.mp (onRhs_of (rowGrammar _ hq) hp)
      rw [e] at v
      have vx := under v hx
      rcases kid_of hs x hx with ⟨t, y, rfl, hy, ok⟩ | ⟨q', l, rfl, hq', der⟩
      · have shape : t.shape = .lower ∨ t.shape = .punct := by
          obtain ⟨z, hz, same⟩ := List.any_eq_true.mp (List.all_eq_true.mp terms y hy)
          obtain rfl := of_decide_eq_true same
          simp only [rowTerminals, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inl (congrArg Prod.fst (fixed (sh := .lower) vx ok (by decide +kernel) (by decide)))
          · exact .inl (congrArg Prod.fst (fixed (sh := .lower) vx ok (by decide +kernel) (by decide)))
          · exact .inl (congrArg Prod.fst (fixed (sh := .lower) vx ok (by decide +kernel) (by decide)))
          · exact .inr (congrArg Prod.fst (fixed (sh := .punct) vx ok (by decide +kernel) (by decide)))
          · exact .inr (congrArg Prod.fst (fixed (sh := .punct) vx ok (by decide +kernel) (by decide)))
          · exact .inr (congrArg Prod.fst (fixed (sh := .punct) vx ok (by decide +kernel) (by decide)))
          · exact .inl (lowerOf ok)
        exact inert m i b shape
      · refine ih b _ ?_ der vx
        have mem := List.all_eq_true.mp refs q' hq'
        rcases Bool.or_eq_true_iff.mp mem with same | listed
        · exact .inl (eq_of_beq same)
        · exact .inr (List.contains_iff_mem.mp listed)

theorem emit_row (m : Option Header.Mode) (i : Nat) {ks : List Tree} (sh : Shapes (.ref "effects") [.node "effects" ks])
    (v : Valid (.node "effects" ks)) : Header.emit m i (.node "effects" ks) = (Tree.node "effects" ks).tokens.map token := by
  cases m with
  | none => rfl
  | some m => exact kept m i {} (.node "effects" ks) (.inr (by simp [rowProductions, Tree.prod])) sh v

/-! ## Where the row stands in a declaration -/

def Keyword (w : Word) : Prop := visible w ∈ ["pure", "reads", "writes"]

private theorem stopped : ∀ (ws tail : List Word), (∃ w ∈ ws, Keyword w) → ∀ prev, marks (ws ++ tail) prev = marks ws prev
  | [], _, h, _ => by
    obtain ⟨_, no, _⟩ := h
    cases no
  | w :: ws, tail, h, prev => by
    by_cases key : ["pure", "reads", "writes"].contains (visible w) = true
    · simp only [List.cons_append, marks, key, ↓reduceIte]
    · have rest : ∃ x ∈ ws, Keyword x := by
        obtain ⟨x, hx, hk⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd (List.contains_iff_mem.mpr hk) key
        · exact ⟨x, hx, hk⟩
      simp only [List.cons_append, marks, key, stopped ws tail rest]

/-- A scan that goes on past some words met no keyword of a row there. -/
theorem before {ws : List Word} {ns : List (Option String)} (g : Gives ws ns) : ∀ w ∈ ws, ¬ Keyword w := by
  intro w hw key
  have a := g [] [] (fun _ => rfl) ""
  have b := g ([(.punct, "->")] ++ []) ([none] ++ []) (arrow [] [] fun _ => rfl) ""
  rw [stopped ws _ ⟨w, hw, key⟩] at a b
  have len := congrArg List.length (a.symm.trans b)
  simp at len

private theorem front_cut : ∀ (a b x y : List Word), (∀ w ∈ a, ¬ Keyword w) → (∀ w ∈ b, ¬ Keyword w) →
    (∃ w, x.head? = some w ∧ Keyword w) → (∃ w, y.head? = some w ∧ Keyword w) → a ++ x = b ++ y → x = y
  | [], [], _, _, _, _, _, _, h => h
  | [], w :: b, x, y, _, hb, ⟨u, hu, key⟩, _, h => by
    rw [show x = w :: (b ++ y) from h] at hu
    cases hu
    exact absurd key (hb _ List.mem_cons_self)
  | w :: a, [], x, y, ha, _, _, ⟨u, hu, key⟩, h => by
    rw [show y = w :: (a ++ x) from h.symm] at hu
    cases hu
    exact absurd key (ha _ List.mem_cons_self)
  | w :: a, u :: b, x, y, ha, hb, hx, hy, h =>
    front_cut a b x y (fun z m => ha z (List.mem_cons_of_mem _ m)) (fun z m => hb z (List.mem_cons_of_mem _ m)) hx hy
      (List.cons.inj h).2

private theorem headed (m : Option Header.Mode) (i : Nat) {q : String} (hq : q = "contract_block" ∨ q = "doc") {t : Tok}
    (lo : t.shape = .lower) (l : List Tree) :
    ∃ rest, Header.emit m (i + 1) (.node q (.leaf t :: l)) = token t :: rest := by
  cases m with
  | none => exact ⟨_, rfl⟩
  | some m =>
    have out : leafOut m.setting t = { toks := [t] } := by
      simp [leafOut, literalParts, lo] <;> split <;> rfl
    rcases hq with rfl | rfl <;> simp [Header.emit, rewrite, Out.join, out]

/-- No word after a row is the comma that would continue it. -/
theorem after (m : Option Header.Mode) (i : Nat) {ks : List Tree} (sh : Shapes afterShape ks) (v : ∀ n ∈ ks, Valid n) :
    ((ks.flatMap (Header.emit m (i + 1))).map Prod.snd).head? ≠ some "," := by
  have leafHead : ∀ {t : Tok} {l : List Tree} {s : String} {shape : Shape}, token t = (shape, s) →
      (shape = .lower ∨ shape = .punct) → s ≠ "," →
      (((Tree.leaf t :: l).flatMap (Header.emit m (i + 1))).map Prod.snd).head? ≠ some "," := by
    intro t l s shape eq kind ne
    have lo : t.shape = .lower ∨ t.shape = .punct := by
      have same : t.shape = shape := congrArg Prod.fst eq
      rw [same]
      exact kind
    rw [List.flatMap_cons, leaf m _ lo, eq]
    exact fun h => ne (Option.some.inj h)
  have nodeHead : ∀ {q : String} {s : String} {ns l : List Tree}, (q = "contract_block" ∨ q = "doc") → s ≠ "," →
      (∃ t rest, ns = .leaf t :: rest ∧ token t = (.lower, s)) →
      (((Tree.node q ns :: l).flatMap (Header.emit m (i + 1))).map Prod.snd).head? ≠ some "," := by
    rintro q s ns l hq ne ⟨t, rest, rfl, eq⟩
    obtain ⟨more, head⟩ := headed m i hq (congrArg Prod.fst eq) rest
    rw [List.flatMap_cons, head, eq]
    exact fun h => ne (Option.some.inj h)
  obtain ⟨a, _, rfl, ha, sb⟩ := inv_seqCons sh
  rcases inv_opt ha with rfl | ha
  rotate_left
  · obtain ⟨e, he, ha⟩ := inv_alt ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · obtain ⟨t, rfl, ok⟩ := inv_term ha
      exact leafHead (fixed (sh := .lower) (v _ (by simp)) ok (by decide +kernel) (by decide)) (.inl rfl) (by decide)
    · obtain ⟨t, rfl, ok⟩ := inv_term ha
      exact leafHead (fixed (sh := .lower) (v _ (by simp)) ok (by decide +kernel) (by decide)) (.inl rfl) (by decide)
  obtain ⟨b, _, rfl, hb, sc⟩ := inv_seqCons sb
  rcases inv_opt hb with rfl | hb
  rotate_left
  · obtain ⟨_, cs, rfl, _, _⟩ := inv_ref hb
    have inner := rhs hb (e := .seq [k "contract", k "{", .star (r "contract_define"), .star (r "requires_clause"),
      .star (r "ensures_clause"), k "}"]) (by decide +kernel)
    obtain ⟨t, rest, rfl, ok, _⟩ := seq_term inner
    refine nodeHead (.inl rfl) (s := "contract") (by decide) ⟨t, rest, rfl, ?_⟩
    exact fixed (under (v (.node "contract_block" (.leaf t :: rest)) (by simp)) List.mem_cons_self) ok
      (by decide +kernel) (by decide)
  obtain ⟨c, _, rfl, hc, none_⟩ := inv_seqCons sc
  obtain rfl := inv_seqNil none_
  obtain ⟨e, he, hc⟩ := inv_alt hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨t, rfl, ok⟩ := inv_term hc
    exact leafHead (fixed (sh := .punct) (v _ (by simp)) ok (by decide +kernel) (by decide)) (.inr rfl) (by decide)
  · obtain ⟨_, ds, rfl, _, _⟩ := inv_ref hc
    have inner := rhs hc (e := .seq [k "doc", .term .string, k ";"]) (by decide +kernel)
    obtain ⟨t, rest, rfl, ok, _⟩ := seq_term inner
    refine nodeHead (.inr rfl) (s := "doc") (by decide) ⟨t, rest, rfl, ?_⟩
    exact fixed (under (v (.node "doc" (.leaf t :: rest)) (by simp)) List.mem_cons_self) ok
      (by decide +kernel) (by decide)
  · obtain ⟨t, rest, rfl, ok, _⟩ := seq_term hc
    exact leafHead (fixed (sh := .punct) (v _ (by simp)) ok (by decide +kernel) (by decide)) (.inr rfl) (by decide)

/-- The stream of a declaration, divided at its row. -/
theorem divided (m : Option Header.Mode) (w : Where) {ks : List Tree} (v : Valid (.node "fn_decl" ks))
    (h : Shapes (.ref "fn_decl") [.node "fn_decl" ks]) :
    let n := Tree.node "fn_decl" ks
    (m = none → (stream m n).head? = some (.punct, "(")) →
    ∃ es front rest, n.kids.find? (·.prod == "effects") = some (.node "effects" es) ∧
      Shapes (.ref "effects") [.node "effects" es] ∧ Tree.node "effects" es ∈ ks ∧
      stream m n = front ++ ((Tree.node "effects" es).tokens.map token ++ rest) ∧ (∀ x ∈ front, ¬ Keyword x) ∧
      (rest.map Prod.snd).head? ≠ some "," := by
  obtain ⟨a, b, gs, l, ps, rt, arr, rs, es, tail, rfl, ha, hb, hg, hl, hp, hr, har, hs, he, ht⟩ := openFn h
  intro n start
  have pg := nos hp (q := "generics") (by decide) (by decide)
  have rg := nos hs (q := "generics") (by decide) (by decide)
  have tg := nos ht (q := "generics") (by decide) (by decide)
  have keep : (ps ++ .leaf rt :: .leaf arr :: (rs ++ .node "effects" es :: tail)).filter
      (·.prod != "generics") = ps ++ .leaf rt :: .leaf arr :: (rs ++ .node "effects" es :: tail) := by
    simp only [List.filter_append, List.filter_cons]
    rw [pg.2.2, rg.2.2, tg.2.2]
    simp [Tree.prod]
  have input := words ha hb hg hl (under v (by simp)) keep m start
  have enough : ∃ fuel, steps n = fuel + 3 := by
    have pos : n.size ≥ 1 := by unfold n; rw [Tree.size]; omega
    exact ⟨steps n - 3, by unfold steps; omega⟩
  obtain ⟨fuel, hf⟩ := enough
  change stream m n = _ :: List.flatMap (Header.emit m (steps n)) _ at input
  rw [hf] at input
  obtain ⟨_, pScan⟩ := paramList m w fuel (fun k hk => under v (by simp [hk])) hp
  obtain ⟨_, rScan⟩ := resultList m w fuel (fun k hk => under v (by simp [hk])) hs
  have rtWord := fixed (sh := .punct) (under v (by simp)) hr (by decide +kernel) (by decide)
  have arWord := fixed (sh := .punct) (under v (by simp)) har (by decide +kernel) (by decide)
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
    leaf m _ (.inr (congrArg Prod.fst rtWord)), leaf m _ (.inr (congrArg Prod.fst arWord)), rtWord, arWord,
    emit_row m _ he (under v (by simp))] at input
  have gn := nos hg (q := "effects") (by decide) (by decide)
  have pn := nos hp (q := "effects") (by decide) (by decide)
  have rn := nos hs (q := "effects") (by decide) (by decide)
  refine ⟨es, (.punct, "(") :: (ps.flatMap (Header.emit m (fuel + 3)) ++ (.punct, ")") :: (.punct, "->") ::
      rs.flatMap (Header.emit m (fuel + 3))), tail.flatMap (Header.emit m (fuel + 3)), ?_, he, by simp, ?_, ?_,
    after m (fuel + 2) ht fun k hk => under v (by simp [hk])⟩
  · simp only [n, Tree.kids, List.find?_append, List.find?_cons]
    rw [gn.1, pn.1, rn.1]
    simp [Tree.prod]
  · rw [input]
    simp only [List.cons_append, List.append_assoc, List.nil_append]
  · have punct : ∀ s ∈ ["(", ")", "->"], ¬ Keyword (.punct, s) := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> (unfold Keyword; decide)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact punct _ (by simp)
    rcases List.mem_append.mp hx with hx | hx
    · exact before pScan x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact punct _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact punct _ (by simp)
    · exact before rScan x hx

private theorem row_made {b : Parts} {i : Modules.Inst} {m : Modules.ModId} {f : Modules.FileId} {d : Modules.DeclView}
    {bodied : Bool} {tree : Option Tree} {c : Callable} (made : callableAt b i m f d bodied tree = some c)
    (clean : c.unread = []) :
    ∃ ps, c.row = ((writtenEntries d.header.row).map (readEntry b.inv ps)).filterMap id ∧
      ∀ w ∈ writtenEntries d.header.row, (readEntry b.inv ps w).isSome = true := by
  unfold callableAt at made
  split at made
  · cases made
    refine ⟨_, rfl, ?_⟩
    have none_ := List.map_eq_nil_iff.mp clean
    simp only [List.append_eq_nil_iff] at none_
    have rows := none_.1.2
    split at rows
    · cases rows
    · rename_i no
      intro w hw
      exact Option.isSome_iff_ne_none.mpr fun e =>
        no (List.any_eq_true.mpr ⟨none, List.mem_map.mpr ⟨w, hw, e⟩, rfl⟩)
  · cases made

/-- `BoundaryRead.reads` and `BoundaryRead.writes` of `StateCallsAgree.lean`: the
row of each category is the one the built declaration writes, in order. -/
theorem boundaryRow {g : Given} {p : SourceProgram} {t : Tree} (mem : t ∈ (builtOf g p).source.decls)
    (fn : t.prod = "fn_decl") {c : Callable} (found : (builtOf g p).callable? (readFn t).name = some c)
    (clean : c.unread = []) {bd : Boundary Ty RelClause} (boundary : (builtOf g p).boundary? c = some bd) (cat : Cat) :
    bd.rowEntries cat = writtenEffects t (category cat) := by
  obtain ⟨c', hc, _, _, _, m, file, d, k, defn, tree, _, _⟩ := callable mem fn
  cases Option.some.inj (hc.symm.trans found)
  have info : d ∈ ((ReadRecords.readProgram p).view file).decls ∧ d.kind = .func := by
    cases e : c.inst.fn with
    | prel => rw [e] at defn; contradiction
    | decl =>
      rw [e] at defn
      obtain ⟨_, _, hd, _, kind, _⟩ := L3.definitionRecord defn
      exact ⟨hd, kind⟩
  obtain ⟨n, origin, good, _, _, data⟩ := recordOrigin info.1
  obtain ⟨prod, w, outer, _, _, rowEq⟩ := data info.2
  obtain ⟨ks, rfl⟩ := FormsProof.node_of_prod (by decide) prod
  obtain ⟨ls, rfl⟩ := FormsProof.node_of_prod (by decide) fn
  obtain ⟨mode, eq⟩ := fromPiece (b := (builtOf g p).parts) origin good.shapes tree
  have valid : Valid (.node "fn_decl" ks) := fun t ht => Bool.or_eq_true_iff.mpr (.inl (good.tokens t ht))
  obtain ⟨start, _, _⟩ := analyze (some mode) w valid good.shapes (by intro h; cases h)
  have ready := derived g p _ mem
  obtain ⟨es, front, rest, child, shape, inside, words_, clear, ends⟩ :=
    divided (some mode) w valid good.shapes (by intro h; cases h)
  obtain ⟨es', front', rest', child', shape', inside', words', clear', ends'⟩ :=
    divided none w ready.tokens ready.shapes (by rw [← eq]; exact fun _ => start)
  obtain ⟨xs, lines, text, u, _, first, key⟩ := row shape (under valid inside)
  obtain ⟨ys, lines', text', u', _, first', key'⟩ := row shape' (under ready.tokens inside')
  have streams : (Tree.node "effects" es).tokens.map token ++ rest = (Tree.node "effects" es').tokens.map token ++ rest' := by
    refine front_cut front front' _ _ clear clear' ⟨token u, ?_, key⟩ ⟨token u', ?_, key'⟩
      (words_.symm.trans (eq.trans words'))
    · rw [first]; rfl
    · rw [first']; rfl
  have texts := congrArg (List.map Prod.snd) streams
  have second : ∀ ts : List Tok, (ts.map token).map Prod.snd = ts.map Tok.text := fun ts => by
    rw [List.map_map]; rfl
  rw [List.map_append, List.map_append, second, second, text, text'] at texts
  have same := rowWords_inj xs ys lines.free lines'.free ends ends' texts
  have project : ∀ zs : List Line, (zs.filter (·.cat == cat)).map Line.written =
      ((zs.map Line.flat).filter (·.1 == cat)).map fun z => (z.2.headD "", z.2.tail) := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons, show z.flat.1 = z.cat from rfl]
      cases z.cat == cat with
      | false => exact ih
      | true =>
        simp only [↓reduceIte, List.map_cons]
        rw [ih]
        rfl
  rw [written_effects child' lines' cat, project ys, ← same, ← project xs]
  obtain ⟨_, _, m', file', d', _, defn', made⟩ := callableOf (callable_mem found).1
  have declared : d' = d := by
    simp only [declarationOf, defn, Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at defn'
    exact defn'.2.2.symm
  subst d'
  obtain ⟨ps, rowIs, read⟩ := row_made made clean
  have record : writtenEntries d.header.row = xs.map fun l => (l.cat, l.root, l.steps.map EffStep.text) := by
    have got : (readSignature .header w outer (.node "fn_decl" ks)).1.row = (readRow w (.node "effects" es)).1 := by
      have there : child? (.node "fn_decl" ks) "effects" = some (.node "effects" es) := child
      unfold readSignature
      simp only [there]
    rw [rowEq, got, recorded_row lines w]
  have named := lines.named fun t ht => good.tokens t (RenderInv.mem_tokensList inside ht)
  unfold Boundary.rowEntries
  rw [(boundaryParams boundary).1, rowIs, record]
  refine spelled_rows cat xs named fun l hl => read _ ?_
  rw [record]
  exact List.mem_map.mpr ⟨l, hl, rfl⟩

/-- The two row clauses of a program that read whole. -/
theorem parallelRow {g : Given} {p : SourceProgram} {r : Parallel} (read : readParallel g p = .ok r)
    (clear : r.unread = []) {t : Tree} (mem : t ∈ r.built.source.decls) (fn : t.prod = "fn_decl")
    {bd : Boundary Ty RelClause} (selected : boundaryOf r.calls.functions (readFn t).name = some bd) :
    bd.rowEntries .reads = writtenEffects t "reads" ∧ bd.rowEntries .writes = writtenEffects t "writes" := by
  obtain ⟨same, _, _, _, ok⟩ := parallelOrigin read
  have hf : readFn t ∈ r.built.source.fns := by
    rw [same] at mem ⊢
    change readFn t ∈ (assemble ((builtOf g p).units.filterMap (·.2))).fns
    rw [assemble_fns]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr fn⟩, rfl⟩
  obtain ⟨c, bd', hc, hb, at_, _⟩ := parallelBoundary read hf
  cases Option.some.inj (at_.symm.trans selected)
  rw [same] at hc hb mem
  have all : (builtOf g p).unreadCallables = [] := by
    have none_ := ok clear
    simp only [unreadData, Built.unread, List.append_eq_nil_iff] at none_
    exact none_.2.1.1.1.1.1.1
  have clean := (List.append_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp all c (callable_mem hc).1)).1
  exact ⟨boundaryRow mem fn hc clean hb .reads, boundaryRow mem fn hc clean hb .writes⟩

end Kernel.ReadProgram.Declarations.Rows
