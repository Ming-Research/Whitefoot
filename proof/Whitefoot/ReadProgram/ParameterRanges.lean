module

public import Whitefoot.ReadProgram.EffectRows
public import Whitefoot.TypeProof.FullTypes

/-!
# The parameters over runs are the ones the source writes (REF-4, TYPE-8, PRE-1)

A callable's parameters come from the declaration's record, elaborated at the
instance, and a caller's state reads the marks of the declaration built there:
`&` before `[`, `Run` or `Entries`. The two trees are derived from one list of
words, in which a type parameter already stands as its actual. So the words
after each colon of the header give the marks of both.
-/

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Ranges

open DeliveryProof ReadRecords Ebnf Header

variable {both : Bool}

/-! ## A written type is the same at every place of a record -/

theorem applied_toks {head : Nat → Modules.WTok} {s s' : Modules.Site} {a b : List (List Spelled)}
    (h : a.map (List.map Spelled.tok) = b.map (List.map Spelled.tok)) :
    (applied head s a).map Spelled.tok = (applied head s' b).map Spelled.tok := by
  have len : a.length = b.length := by simpa using congrArg List.length h
  simp only [applied, List.map_cons, List.map_flatten, len, h]

theorem const_where (w w' : Where) (n : Tree) :
    (constItem w n).1.map Spelled.tok = (constItem w' n).1.map Spelled.tok := by
  unfold constItem
  dsimp only
  generalize (child? n "infix_op").bind (fun x => (leaves x).head?) = o
  generalize leaves n = ls
  rcases ls with _ | ⟨a, _ | ⟨b, _ | ⟨c, ls⟩⟩⟩ <;> cases o <;> rfl

theorem type_where : ∀ (fuel : Nat) (w w' : Where),
    (∀ n, (typeAt fuel w n).1.map Spelled.tok = (typeAt fuel w' n).1.map Spelled.tok) ∧
      ∀ o, (targsAt fuel w o).1.map (List.map Spelled.tok) = (targsAt fuel w' o).1.map (List.map Spelled.tok)
  | 0, w, w' => by
    refine ⟨fun n => ?_, fun o => ?_⟩
    · simp only [typeAt]
    · cases o <;> simp only [targsAt]
  | fuel + 1, w, w' => by
    obtain ⟨types, args⟩ := type_where fuel w w'
    have lens : ∀ o, (targsAt fuel w o).1.length = (targsAt fuel w' o).1.length := fun o => by
      simpa using congrArg List.length (args o)
    refine ⟨fun n => ?_, fun o => ?_⟩
    · simp only [typeAt]
      by_cases h1 : (n.prod == "type") = true
      · simp only [ite_eq_left h1]
        cases child? n "type_path" with
        | some p => exact applied_toks (args _)
        | none =>
          dsimp only
          generalize leaves n = ls
          rcases ls with _ | ⟨t, _ | ⟨u, ls⟩⟩
          · rfl
          · dsimp only
            by_cases h2 : satisfies t .typeid = true
            · simp only [ite_eq_left h2]
              exact applied_toks (args _)
            · by_cases h3 : primToken t = true <;> simp [h2, h3]
          · rfl
      · simp only [ite_eq_right h1]
        by_cases h2 : (n.prod == "const") = true
        · simp only [ite_eq_left h2]
          exact const_where w w' n
        · simp only [ite_eq_right h2]
          by_cases h3 : (n.prod == "function_arg") = true
          · simp only [ite_eq_left h3]
            cases child? n "callee" with
            | none => rfl
            | some c => simp only [List.map_cons, List.map_append, List.map_flatten, lens, args]
          · simp only [ite_eq_right h3]
            by_cases h4 : (n.prod == "rtype" || n.prod == "targ") = true
            · simp only [ite_eq_left h4]
              generalize n.kids = ks
              rcases ks with _ | ⟨k, _ | ⟨l, ks⟩⟩
              · rfl
              · exact types k
              · rfl
            · simp only [ite_eq_right h4]
    · cases o with
      | none => simp only [targsAt]
      | some n =>
        simp only [targsAt, List.map_map]
        exact List.map_congr_left fun k _ => types k

theorem written_where (w w' : Where) (n : Tree) :
    spelledToks (readType w n).1 = spelledToks (readType w' n).1 :=
  (type_where (steps n) w w').1 n

/-! ## The marks after a colon -/

def amp : Word := (.punct, "&")
def bracket : Word := (.punct, "[")

/-- Whether a word starts a type whose reference is over a run that may cross
pages, or, where `both` asks for them, over selected entries. -/
def starts (both : Bool) (w : Word) : Bool := w.2 == "Run" || both && w.2 == "Entries"

/-- Whether the words after a parameter's colon write a reference to a run. -/
def opens (both : Bool) : List Word → Bool
  | a :: b :: _ => decide (a = amp) && (decide (b = bracket) || starts both b)
  | _ => false

/-- Each name before a colon with the marks after it, up to the arrow. -/
def scan (both : Bool) : List Word → String → List (String × Bool)
  | [], _ => []
  | w :: ws, prev =>
    if visible w == "->" then []
    else if visible w == ":" then (prev, opens both ws) :: scan both ws (visible w)
    else scan both ws (visible w)

def Scans (both : Bool) (ws : List Word) (ns : List (String × Bool)) : Prop :=
  ∀ tail after, (∀ prev, scan both tail prev = after) → ∀ prev, scan both (ws ++ tail) prev = ns ++ after

theorem Scans.join {xs ys : List Word} {a b : List (String × Bool)} (h : Scans both xs a) (g : Scans both ys b) :
    Scans both (xs ++ ys) (a ++ b) := by
  intro tail after t prev
  rw [List.append_assoc, h _ _ (g _ _ t), List.append_assoc]

theorem scans_clear {xs : List Word} (h : Clear xs) : Scans both xs [] := by
  induction xs with
  | nil => exact fun _ _ t => t
  | cons w ws ih =>
    obtain ⟨q, rest⟩ := List.forall_mem_cons.mp h
    have t := ih rest
    intro tail after end_ prev
    simp [quiet] at q
    simp [scan, q, t tail after end_]

theorem scans_param {s : String} {rest : List Word} {b : Bool} (q : quiet s = true) (clear : Clear rest)
    (marks_ : ∀ tail, opens both (rest ++ tail) = b) :
    Scans both ((.lower, s) :: (.punct, ":") :: rest) [(s, b)] := by
  intro tail after end_ prev
  have more := scans_clear clear tail after end_
  simp [quiet] at q
  simp [scan, q, marks_ tail, more, show visible (.lower, s) = s from rfl, show visible (.punct, ":") = ":" from rfl]

theorem clear_cons {w : Word} {ws : List Word} (q : quiet (visible w) = true) (h : Clear ws) : Clear (w :: ws) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact q
  · exact h x hx

/-- A word that is neither of the two marks. -/
def Plain (w : Word) : Prop := w ≠ amp ∧ w ≠ bracket

theorem opens_value {w : Word} (h : Plain w) (tl : List Word) : opens both (w :: tl) = false := by
  cases tl with
  | nil => rfl
  | cons => simp [opens, h.1]

theorem opens_one {w : Word} (h : Plain w) (tl : List Word) : opens both (amp :: w :: tl) = starts both w := by
  simp [opens, h.2]

theorem opens_run (tl : List Word) : opens both (amp :: bracket :: tl) = true := by
  simp [opens]

/-! ## The first word of a type -/

theorem plain_shape {w : Word} (h : w.1 ≠ .punct) : Plain w :=
  ⟨fun e => h (congrArg Prod.fst e), fun e => h (congrArg Prod.fst e)⟩

theorem plain_text {w : Word} (a : w.2 ≠ "&") (b : w.2 ≠ "[") : Plain w :=
  ⟨fun e => a (congrArg Prod.snd e), fun e => b (congrArg Prod.snd e)⟩

/-- The first token of a written type is none of the marks before it. -/
theorem typeHead {ts : List Tree} (sh : Shapes (.ref "type") [.node "type" ts]) :
    ∃ t tl, (Tree.node "type" ts).tokens = t :: tl ∧ Plain (token t) := by
  have fixedHead : ∀ {s : String}, s ≠ "&" → s ≠ "[" → Shapes (k s) ts →
      ∃ t tl, (Tree.node "type" ts).tokens = t :: tl ∧ Plain (token t) := by
    intro s a b h
    obtain ⟨t, rfl, ok⟩ := inv_term h
    have e : t.text = s := eq_of_beq ok
    exact ⟨t, _, rfl, plain_text (w := token t) (by change t.text ≠ _; rw [e]; exact a) (by change t.text ≠ _; rw [e]; exact b)⟩
  have h := rhs sh (e := .alt [k "i8", k "i16", k "i32", k "i64", k "u8", k "u16", k "u32", k "u64", k "f32", k "f64",
    k "unit", .seq [.term .typeid, .opt (r "targs")], .seq [r "type_path", .opt (r "targs")]]) (by decide +kernel)
  obtain ⟨e, he, h⟩ := inv_alt h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · exact fixedHead (by decide) (by decide) h
  · obtain ⟨t, l, rfl, ok, _⟩ := seq_term h
    have up : t.shape = .upper := eq_of_beq ok
    exact ⟨t, _, rfl, plain_shape (w := token t) (by change t.shape ≠ _; rw [up]; decide)⟩
  · obtain ⟨a, l, rfl, ha, _⟩ := inv_seqCons h
    obtain ⟨_, ps, rfl, _, _⟩ := inv_ref ha
    have path := rhs ha (e := .seq [.alt [k "pkg", k "std", .term .ident], k "::",
      .star (.seq [.term .ident, k "::"]), .term .typeid]) (by decide +kernel)
    obtain ⟨b, l', rfl, hb, _⟩ := inv_seqCons path
    obtain ⟨e, he, hb⟩ := inv_alt hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · obtain ⟨t, rfl, ok⟩ := inv_term hb
      have e : t.text = "pkg" := eq_of_beq ok
      exact ⟨t, _, rfl, plain_text (w := token t) (by change t.text ≠ _; rw [e]; decide) (by change t.text ≠ _; rw [e]; decide)⟩
    · obtain ⟨t, rfl, ok⟩ := inv_term hb
      have e : t.text = "std" := eq_of_beq ok
      exact ⟨t, _, rfl, plain_text (w := token t) (by change t.text ≠ _; rw [e]; decide) (by change t.text ≠ _; rw [e]; decide)⟩
    · obtain ⟨t, rfl, ok⟩ := inv_term hb
      have lo : t.shape = .lower := eq_of_beq (Bool.and_eq_true_iff.mp ok).1
      exact ⟨t, _, rfl, plain_shape (w := token t) (by change t.shape ≠ _; rw [lo]; decide)⟩

/-- Whether a reference to a value of the type is over a run that may cross
pages, or over selected entries (`starts`), by the type's name. -/
def ranged (both : Bool) : Ty → Bool
  | .run true _ => true
  | .named (.prelude s) _ _ _ => s == "Run" || both && s == "Entries"
  | _ => false

theorem word_text (s : String) : (word s).2 = s := by
  unfold word
  split <;> rfl

private theorem marked {cs : List Char} : String.ofList ('@' :: cs) ≠ "Run" ∧ String.ofList ('@' :: cs) ≠ "Entries" := by
  have first : (String.ofList ('@' :: cs)).toList.head? = some '@' := by simp
  constructor <;> intro e <;> rw [e] at first <;> exact absurd first (by decide)

private theorem lettered {s : String} (h : s.toList.head? ∈ [some 'i', some 'f', some 'u']) :
    s ≠ "&" ∧ s ≠ "[" ∧ s ≠ "Run" ∧ s ≠ "Entries" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h (by decide)

/-- The first word of a closed type says the same as the type. -/
theorem closedHead {name : Modules.Inst → String} {t : Ty} {ws : List Word} (h : typeWords name t = some ws) :
    ∃ w tl, ws = w :: tl ∧ Plain w ∧ starts both w = ranged both t := by
  have simple : ∀ {s : String}, s.toList.head? ∈ [some 'i', some 'f', some 'u'] →
      Plain (word s) ∧ starts both (word s) = false := by
    intro s hs
    obtain ⟨a, b, c, d⟩ := lettered hs
    refine ⟨plain_text (by rw [word_text]; exact a) (by rw [word_text]; exact b), ?_⟩
    simp [starts, word_text, c, d]
  cases t with
  | param => rw [typeWords] at h; cases h
  | run flag e =>
    cases flag <;> simp only [typeWords] at h
    · cases h
    · obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨_, _, rfl, plain_text (by rw [word_text]; decide) (by rw [word_text]; decide), ?_⟩
      simp [starts, word_text, ranged]
  | named d ts cs fs =>
    rw [typeWords] at h
    obtain ⟨tys, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨args, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fns, _, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_, _, rfl, plain_shape (by simp), ?_⟩
    have apart : ∀ {s : String}, s ≠ "Run" ∧ s ≠ "Entries" → (s == "Run" || both && s == "Entries") = false := by
      intro s no
      rw [beq_eq_false_iff_ne.mpr no.1, beq_eq_false_iff_ne.mpr no.2, Bool.and_false]
      rfl
    cases d with
    | prelude n => rfl
    | host path => exact apart (marked (cs := 'h' :: Modules.component path []))
    | program m n => exact apart (marked (cs := 'n' :: Modules.component (Modules.declarationKey m n) []))
  | int b flag =>
    cases flag <;> simp only [typeWords] at h <;> cases h <;>
      exact ⟨_, _, rfl, simple (by
        simp [Ty.text, String.toList_append, show toString "i" = "i" by rfl, show toString "u" = "u" by rfl,
          show "u".toList = ['u'] by rfl, show "i".toList = ['i'] by rfl])⟩
  | unit | float =>
    simp only [typeWords] at h
    cases h
    exact ⟨_, _, rfl, simple (by
      simp [Ty.text, String.toList_append, show toString "f" = "f" by rfl, show "f".toList = ['f'] by rfl])⟩

/-! ## One parameter -/

/-- How a parameter is written: by value, as a reference to one value, or as a
reference to a contiguous run. -/
inductive Mark where
  | value
  | one
  | run

def Mark.flag (s : Bool) : Mark → Bool
  | .value => false
  | .one => s
  | .run => true

inductive ParamKids (x : Tok) (T : List Tree) : List Tree → Mark → Prop
  | value (c : Tok) (hc : satisfies c (.fixed ":") = true) :
      ParamKids x T [.leaf x, .leaf c, .node "type" T] .value
  | one (c a : Tok) (hc : satisfies c (.fixed ":") = true) (ha : satisfies a (.fixed "&") = true) :
      ParamKids x T [.leaf x, .leaf c, .leaf a, .node "type" T] .one
  | run (c a l e : Tok) (hc : satisfies c (.fixed ":") = true) (ha : satisfies a (.fixed "&") = true)
      (hl : satisfies l (.fixed "[") = true) (he : satisfies e (.fixed "]") = true) :
      ParamKids x T [.leaf x, .leaf c, .leaf a, .leaf l, .node "type" T, .leaf e] .run

theorem paramKids {ks : List Tree} (sh : Shapes (.ref "param") [.node "param" ks]) :
    ∃ x T f, ParamKids x T ks f ∧ satisfies x .ident = true ∧ Shapes (.ref "type") [.node "type" T] := by
  have h := rhs sh (e := .seq [.term .ident, k ":",
    .alt [r "type", .seq [k "&", .alt [r "type", .seq [k "[", r "type", k "]"]]]]]) (by decide +kernel)
  obtain ⟨x, _, rfl, hx, h₁⟩ := seq_term h
  obtain ⟨c, _, rfl, hc, h₂⟩ := seq_term h₁
  obtain ⟨n, _, rfl, h₃, last⟩ := inv_seqCons h₂
  obtain rfl := inv_seqNil last
  obtain ⟨e, he, h₄⟩ := inv_alt h₃
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨_, T, rfl, _, _⟩ := inv_ref h₄
    exact ⟨x, T, _, .value c hc, hx, h₄⟩
  obtain ⟨a, _, rfl, ha, h₅⟩ := seq_term h₄
  obtain ⟨n, _, rfl, h₆, last⟩ := inv_seqCons h₅
  obtain rfl := inv_seqNil last
  obtain ⟨e, he, h₇⟩ := inv_alt h₆
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨_, T, rfl, _, _⟩ := inv_ref h₇
    exact ⟨x, T, _, .one c a hc ha, hx, h₇⟩
  obtain ⟨l, _, rfl, hl, h₈⟩ := seq_term h₇
  obtain ⟨n, _, rfl, h₉, more⟩ := inv_seqCons h₈
  obtain ⟨_, T, rfl, _, _⟩ := inv_ref h₉
  obtain ⟨z, _, rfl, hz, last⟩ := seq_term more
  obtain rfl := inv_seqNil last
  exact ⟨x, T, _, .run c a l z hc ha hl hz, hx, h₉⟩

variable {x : Tok} {T ks : List Tree} {f : Mark}

theorem ParamKids.inside (h : ParamKids x T ks f) : Tree.leaf x ∈ ks ∧ Tree.node "type" T ∈ ks := by
  cases h <;> simp

theorem ParamKids.scans (h : ParamKids x T ks f) (m : Option Header.Mode) (fuel : Nat) (v : Valid (.node "param" ks))
    (hx : satisfies x .ident = true) (sh : Shapes (.ref "type") [.node "type" T]) {w : Word} {tl : List Word}
    (head : Header.emit m (fuel + 1) (.node "type" T) = w :: tl) (plain : Plain w) :
    Scans both (Header.emit m (fuel + 2) (.node "param" ks)) [(x.text, f.flag (starts both w))] := by
  obtain ⟨lo, q⟩ := Header.ident (under v h.inside.1 x List.mem_cons_self) hx
  have first : Header.emit m (fuel + 1) (.leaf x) = [(.lower, x.text)] := by
    rw [leaf m _ (.inl lo)]
    unfold token
    rw [lo]
  have punct : ∀ {t : Tok} {s : String}, Tree.leaf t ∈ ks → satisfies t (.fixed s) = true →
      (match formSegment 0 (bytesOf s) with
        | Except.ok [u] => u.shape == .punct
        | _ => false) = true → s.toList.head? ≠ some '@' →
      Header.emit m (fuel + 1) (.leaf t) = [(.punct, s)] := by
    intro t s mem ok formed no
    have e := fixed (sh := .punct) (under v mem) ok formed no
    rw [leaf m _ (.inr (congrArg Prod.fst e)), e]
  have clear : Clear (w :: tl) := by
    rw [← head]
    exact typeClear m (fuel + 1) (under v h.inside.2) sh
  have qa : quiet (visible amp) = true := by decide
  have qb : quiet (visible bracket) = true := by decide
  rw [Header.node m _ (by decide)]
  cases h with
  | value c hc =>
    have hc := punct (by simp) hc (by decide +kernel) (by decide)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, first, hc, head]
    exact scans_param q clear fun tail => opens_value plain _
  | one c a hc ha =>
    have hc := punct (by simp) hc (by decide +kernel) (by decide)
    have ha := punct (by simp) ha (by decide +kernel) (by decide)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, first, hc, ha, head]
    exact scans_param q (clear_cons qa clear) fun tail => opens_one plain _
  | run c a l e hc ha hl he =>
    have hc := punct (by simp) hc (by decide +kernel) (by decide)
    have ha := punct (by simp) ha (by decide +kernel) (by decide)
    have hl := punct (by simp) hl (by decide +kernel) (by decide)
    have he := punct (by simp) he (by decide +kernel) (by decide)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, first, hc, ha, hl, he, head]
    refine scans_param (rest := amp :: bracket :: ((w :: tl) ++ [(.punct, "]")])) q
      (clear_cons qa (clear_cons qb ?_)) fun tail => opens_run _
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact clear y hy
    · cases List.mem_singleton.mp hy
      decide

/-! ## What the built tree reads -/

/-- A parameter as `writtenParams` gives it, with its mark. -/
def flagged (both : Bool) : String × Tree × List Tree → String × Bool
  | (x, n, kids) =>
    (x, hasLeaf kids "&" &&
      (hasLeaf kids "[" || n.tokens.head?.any fun t => t.text == "Run" || both && t.text == "Entries"))

def rawParam (p : Tree) : Option (String × Tree × List Tree) := do
  let x ← firstLeaf? p.kids
  return (x.text, ← typeNodeAmong p.kids, p.kids)

theorem raw_params (d : Tree) : writtenParams d = (Header.params d.kids).filterMap rawParam := by
  unfold writtenParams Header.params
  cases d.kids.find? (·.prod == "param_list") <;> rfl

theorem raw_ranges (d : Tree) (y : String) :
    (writtenRanges d).any (·.1 == y) = ((writtenParams d).map (flagged true)).any fun e => e.1 == y && e.2 := by
  unfold writtenRanges
  induction writtenParams d with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x, n, kids⟩ := p
    rw [List.map_cons, List.any_cons, ← ih, List.filterMap_cons]
    simp only [flagged, Bool.true_and]
    generalize hasLeaf kids "&" = a
    generalize hasLeaf kids "[" = b
    generalize (n.tokens.head?.any fun t => t.text == "Run" || t.text == "Entries") = e
    cases a <;> cases b <;> cases e <;> simp

theorem raw_captured (d : Tree) (y : String) :
    writtenCapturedLength d y = ((writtenParams d).map (flagged false)).any fun e => e.1 == y && e.2 := by
  unfold writtenCapturedLength
  rw [List.any_map]
  refine congrArg (fun q => (writtenParams d).any q) (funext fun ⟨x, n, kids⟩ => ?_)
  change (x == y && hasLeaf kids "&" && (hasLeaf kids "[" || n.tokens.head?.any (·.text == "Run"))) =
    (x == y && (hasLeaf kids "&" &&
      (hasLeaf kids "[" || n.tokens.head?.any fun t => t.text == "Run" || false && t.text == "Entries")))
  simp only [Bool.false_and, Bool.or_false, Bool.and_assoc]

private theorem mark_free {t : Tok} (v : t.readable = true) (hx : satisfies t .ident = true) :
    (t.text == "&") = false ∧ (t.text == "[") = false := by
  have lo := (Header.ident v hx).1
  constructor <;> refine beq_eq_false_iff_ne.mpr fun e => ?_ <;>
    have bad := DescribeProof.RootTypes.readable_text (shape := .punct) (t := t)
      (by decide +kernel) (by decide) v e <;> rw [lo] at bad <;> cases bad

theorem ParamKids.raw (h : ParamKids x T ks f) (v : Valid (.node "param" ks)) (hx : satisfies x .ident = true)
    {t : Tok} {tl : List Tok} (head : (Tree.node "type" T).tokens = t :: tl) :
    (rawParam (.node "param" ks)).map (flagged both) = some (x.text, f.flag (starts both (token t))) := by
  obtain ⟨na, nb⟩ := mark_free (under v h.inside.1 x List.mem_cons_self) hx
  have kind : ∀ {u : Tok} {s : String}, satisfies u (.fixed s) = true → u.text = s := fun ok => eq_of_beq ok
  have same : ((Tree.node "type" T).tokens.head?.any fun t => t.text == "Run" || both && t.text == "Entries") =
      starts both (token t) := by rw [head]; rfl
  cases h with
  | value c hc =>
    have hc := kind hc
    simp [rawParam, flagged, firstLeaf?, typeNodeAmong, hasLeaf, Tree.kids, Tree.prod, na, hc, Mark.flag]
  | one c a hc ha =>
    have hc := kind hc
    have ha := kind ha
    have got : rawParam (.node "param" [.leaf x, .leaf c, .leaf a, .node "type" T]) =
        some (x.text, .node "type" T, [.leaf x, .leaf c, .leaf a, .node "type" T]) := by
      simp [rawParam, firstLeaf?, typeNodeAmong, Tree.kids, Tree.prod]
    rw [got, Option.map_some, flagged, same]
    simp [hasLeaf, nb, hc, ha, Mark.flag]
  | run c a l e hc ha hl he =>
    have ha := kind ha
    have hl := kind hl
    simp [rawParam, flagged, firstLeaf?, typeNodeAmong, hasLeaf, Tree.kids, Tree.prod, ha, hl, Mark.flag]

/-! ## What the record reads -/

/-- Whether a state takes a parameter for a reference to a run, by its mode and
its type's name, or with `both` false for one whose length is captured. -/
def over (both : Bool) (q : BoundaryParam Ty) : Bool := q.mode == .rangeRef || q.mode == .ref && ranged both q.type

/-- The mark `b` is that of each parameter of a boundary that the written
parameter `q` gives at an instance. -/
def Reads (both : Bool) (sc : NameScope) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (q : Modules.Param) (b : Bool) : Prop :=
  ∀ u, Passed ((paramMT sc q).subst σ ρ φ) u → over both u = b

theorem ParamKids.record (h : ParamKids x T ks f) (v : Valid (.node "param" ks)) (hx : satisfies x .ident = true)
    (w : Where) :
    (readParam .header w (.node "param" ks)).1 = some
      { name := x.text
        kind := match f with
          | .value => ""
          | _ => "&"
        ty := match f with
          | .run => .run :: spelledToks (readType w (.node "type" T)).1
          | _ => spelledToks (readType w (.node "type" T)).1 } := by
  obtain ⟨na, nb⟩ := mark_free (under v h.inside.1 x List.mem_cons_self) hx
  have kind : ∀ {u : Tok} {s : String}, satisfies u (.fixed s) = true → u.text = s := fun ok => eq_of_beq ok
  have name : leaf? (.node "param" ks) .ident = some x := by
    cases h <;> simp [leaf?, leaves, Tree.kids, hx]
  have noR : child? (.node "param" ks) "rtype" = none := by
    cases h <;> simp [child?, Tree.kids, Tree.prod]
  have type : child? (.node "param" ks) "type" = some (.node "type" T) := by
    cases h <;> simp [child?, Tree.kids, Tree.prod]
  unfold readParam
  simp only [name, noR, ReadRecords.typeOf, type, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  cases h with
  | value c hc =>
    have hc := kind hc
    simp [writes, leaves, Tree.kids, na, nb, hc]
  | one c a hc ha =>
    have hc := kind hc
    have ha := kind ha
    simp [writes, leaves, Tree.kids, nb, hc, ha]
  | run c a l e hc ha hl he =>
    have ha := kind ha
    have hl := kind hl
    simp [writes, leaves, Tree.kids, ha, hl, spelledToks]

theorem declared {sc : NameScope} {w : Modules.TyW} {t : Ty} (h : elabTy sc none default w = .ok t) :
    declaredTy sc w = some t := by
  unfold declaredTy
  rw [h]

/-- A closed type's words stand for the type its tokens elaborate to. -/
theorem closedWords (m : Header.Mode) {i : Modules.Inst} {σ : List Ty} {ρ : List CArg} {φ : List FnTy}
    (inst : m.setting.inst = some (i, σ, ρ, φ)) (fuel : Nat)
    (clean : (rewrite m.setting (fuel + 1) {} (.node "type" T)).unread = []) (w : Where) :
    ∃ t ws, elabTy m.setting.scope none default (spelledToks (readType w (.node "type" T)).1) = .ok t ∧
      typeWords m.setting.name (t.subst σ ρ φ) = some ws ∧ Header.emit (some m) (fuel + 1) (.node "type" T) = ws := by
  cases got : closedType m.setting (.node "type" T) with
  | none => exact absurd clean (by simp [rewrite, m.inst, got, Setting.report])
  | some ws =>
    have out : rewrite m.setting (fuel + 1) {} (.node "type" T) = inPlace (Tree.node "type" T).tokens ws := by
      simp [rewrite, m.inst, got]
    unfold closedType at got
    rw [inst, Option.bind_some] at got
    dsimp only at got
    split at got
    · rename_i t read
      refine ⟨t, ws, ?_, got, ?_⟩
      · rw [written_where w m.setting.at]
        exact L3.elabTy_at_site read default
      · change (rewrite m.setting (fuel + 1) {} (.node "type" T)).toks.map token = ws
        rw [out]
        simp [inPlace, token, Function.comp_def]
    · cases got

theorem rewrite_inner (e : Setting) (fuel : Nat) {q : String} (hq : q = "param_list" ∨ q = "param") (ks : List Tree) :
    rewrite e (fuel + 1) {} (.node q ks) = Out.join (ks.map (rewrite e fuel {})) := by
  rcases hq with rfl | rfl <;> simp [rewrite, clauseProductions] <;> rfl

theorem inner_clean {e : Setting} {fuel : Nat} {q : String} (hq : q = "param_list" ∨ q = "param") {ks : List Tree}
    (clean : (rewrite e (fuel + 1) {} (.node q ks)).unread = []) : ∀ k ∈ ks, (rewrite e fuel {} k).unread = [] := by
  rw [rewrite_inner e fuel hq] at clean
  have parts : (ks.map (rewrite e fuel {})).flatMap Out.unread = [] := clean
  exact fun k hk => List.flatMap_eq_nil_iff.mp parts _ (List.mem_map_of_mem hk)

/-- One parameter of a record: the words it is rebuilt from carry the mark of
the boundary's parameter. -/
theorem recorded (m : Header.Mode) {i : Modules.Inst} {σ : List Ty} {ρ : List CArg} {φ : List FnTy}
    (inst : m.setting.inst = some (i, σ, ρ, φ)) (fuel : Nat) {ks : List Tree} (v : Valid (.node "param" ks))
    (sh : Shapes (.ref "param") [.node "param" ks])
    (clean : (rewrite m.setting (fuel + 2) {} (.node "param" ks)).unread = []) (w : Where) :
    ∃ q b, (readParam .header w (.node "param" ks)).1 = some q ∧
      Scans both (Header.emit (some m) (fuel + 2) (.node "param" ks)) [(q.name, b)] ∧
      Reads both m.setting.scope σ ρ φ q b := by
  obtain ⟨x, T, f, form, hx, ty⟩ := paramKids sh
  obtain ⟨t, ws, read, words_, out⟩ :=
    closedWords m inst fuel (inner_clean (.inr rfl) clean _ form.inside.2) w
  obtain ⟨a, tl, rfl, plain, same⟩ := closedHead words_
  refine ⟨_, _, form.record v hx w, form.scans (some m) fuel v hx ty out plain, ?_⟩
  intro u hu
  cases f with
  | value =>
    have mt : paramMT m.setting.scope { name := x.text, kind := "", ty := spelledToks (readType w (.node "type" T)).1 } =
        .owned t := by
      unfold paramMT
      rw [declared read]
      rfl
    have hu : Passed ((MT.owned t).subst σ ρ φ) u := by
      rw [← mt]
      exact hu
    simp only [MT.subst] at hu
    cases hu
    rfl
  | run =>
    have mt : paramMT m.setting.scope
        { name := x.text, kind := "&", ty := .run :: spelledToks (readType w (.node "type" T)).1 } =
        .ref (.run false t) := by
      unfold paramMT
      rw [declared (L3.elab_contiguous read)]
      rfl
    have hu : Passed ((MT.ref (.run false t)).subst σ ρ φ) u := by
      rw [← mt]
      exact hu
    simp only [MT.subst] at hu
    cases hu
    rfl
  | one =>
    have mt : paramMT m.setting.scope { name := x.text, kind := "&", ty := spelledToks (readType w (.node "type" T)).1 } =
        .ref (RefKind.ofReferent t) := by
      unfold paramMT
      rw [declared read]
      rfl
    have hu : Passed ((MT.ref (RefKind.ofReferent t)).subst σ ρ φ) u := by
      rw [← mt]
      exact hu
    change over both u = starts both a
    rw [same]
    cases t with
    | run p e =>
      cases p with
      | false => exact absurd words_ (by simp [Ty.subst, typeWords])
      | true =>
        simp only [RefKind.ofReferent, MT.subst] at hu
        cases hu
        rfl
    | _ =>
      simp only [RefKind.ofReferent, MT.subst] at hu
      cases hu
      rfl

/-! ## The parameters of a declaration -/

private theorem separator (m : Option Header.Mode) (fuel : Nat) {t : Tok} {y : Terminal}
    (hy : y ∈ [Terminal.fixed "(", .fixed ",", .fixed ")"]) (v : Valid (.leaf t)) (ok : satisfies t y = true) :
    Clear (Header.emit m fuel (.leaf t)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;>
    have e := fixed (sh := .punct) v ok (by decide +kernel) (by decide) <;>
    rw [leaf m _ (.inr (congrArg Prod.fst e)), e] <;> intro a ha <;>
    cases List.mem_singleton.mp ha <;> rfl

theorem recorded_list (m : Header.Mode) {i : Modules.Inst} {σ : List Ty} {ρ : List CArg} {φ : List FnTy}
    (inst : m.setting.inst = some (i, σ, ρ, φ)) (fuel : Nat) (w : Where) : ∀ (ks : List Tree),
    (∀ n ∈ ks, Valid n) → (∀ n ∈ ks, Kid [.fixed "(", .fixed ",", .fixed ")"] ["param"] n) →
    (∀ n ∈ ks, (rewrite m.setting (fuel + 2) {} n).unread = []) →
    ∃ zs : List (Modules.Param × Bool),
      (bindings "param" ks).filterMap (fun n => (readParam .header w n).1) = zs.map Prod.fst ∧
      Scans both (ks.flatMap (Header.emit (some m) (fuel + 2))) (zs.map fun z => (z.1.name, z.2)) ∧
      ∀ z ∈ zs, Reads both m.setting.scope σ ρ φ z.1 z.2
  | [], _, _, _ => ⟨[], rfl, scans_clear (by simp [Clear]), by simp⟩
  | n :: ks, v, sh, clean => by
    obtain ⟨zs, got, scans, reads⟩ := recorded_list m inst fuel w ks (fun k hk => v k (List.mem_cons_of_mem _ hk))
      (fun k hk => sh k (List.mem_cons_of_mem _ hk)) (fun k hk => clean k (List.mem_cons_of_mem _ hk))
    have valid := v n List.mem_cons_self
    rcases sh n List.mem_cons_self with ⟨t, y, rfl, hy, ok⟩ | ⟨p, l, rfl, member, der⟩
    · have same : bindings "param" (.leaf t :: ks) = bindings "param" ks := by simp [bindings, Tree.prod]
      rw [same, List.flatMap_cons]
      exact ⟨zs, got, (scans_clear (separator _ _ hy valid ok)).join scans, reads⟩
    · obtain rfl : p = "param" := List.mem_singleton.mp member
      obtain ⟨q, b, read, first, mark⟩ := recorded m inst fuel valid der (clean _ List.mem_cons_self) w
      have same : bindings "param" (.node "param" l :: ks) = .node "param" l :: bindings "param" ks := by
        simp [bindings, Tree.prod]
      refine ⟨(q, b) :: zs, ?_, ?_, List.forall_mem_cons.mpr ⟨mark, reads⟩⟩
      · rw [same, List.filterMap_cons_some (f := fun n => (readParam .header w n).1) read, got, List.map_cons]
      · rw [List.flatMap_cons, List.map_cons]
        exact first.join scans

theorem raw_list (fuel : Nat) : ∀ (ks : List Tree), (∀ n ∈ ks, Valid n) →
    (∀ n ∈ ks, Kid [.fixed "(", .fixed ",", .fixed ")"] ["param"] n) →
    Scans both (ks.flatMap (Header.emit none (fuel + 2))) (((bindings "param" ks).filterMap rawParam).map (flagged both))
  | [], _, _ => scans_clear (by simp [Clear])
  | n :: ks, v, sh => by
    have scans := raw_list fuel ks (fun k hk => v k (List.mem_cons_of_mem _ hk))
      (fun k hk => sh k (List.mem_cons_of_mem _ hk))
    have valid := v n List.mem_cons_self
    rcases sh n List.mem_cons_self with ⟨t, y, rfl, hy, ok⟩ | ⟨p, l, rfl, member, der⟩
    · have same : bindings "param" (.leaf t :: ks) = bindings "param" ks := by simp [bindings, Tree.prod]
      rw [same, List.flatMap_cons]
      exact (scans_clear (separator _ _ hy valid ok)).join scans
    · obtain rfl : p = "param" := List.mem_singleton.mp member
      obtain ⟨x, T, f, form, hx, ty⟩ := paramKids der
      obtain ⟨t, tl, head, plain⟩ := typeHead ty
      have out : Header.emit none (fuel + 1) (.node "type" T) = token t :: tl.map token := by
        change (Tree.node "type" T).tokens.map token = _
        rw [head, List.map_cons]
      have first := form.scans (both := both) none fuel valid hx ty out plain
      obtain ⟨a, got, mark⟩ := Option.map_eq_some_iff.mp (form.raw valid hx head)
      have same : bindings "param" (.node "param" l :: ks) = .node "param" l :: bindings "param" ks := by
        simp [bindings, Tree.prod]
      rw [same, List.flatMap_cons, List.filterMap_cons_some got, List.map_cons, mark]
      exact first.join scans

/-- The words of a declaration as far as its arrow are those of its parameter
list. -/
theorem streamed (m : Option Header.Mode) {ks : List Tree} (v : Valid (.node "fn_decl" ks))
    (h : Shapes (.ref "fn_decl") [.node "fn_decl" ks]) :
    let n := Tree.node "fn_decl" ks
    (m = none → (stream m n).head? = some (.punct, "(")) →
    ∃ ps fuel, Shapes paramShape ps ∧ (∀ k ∈ ps, k ∈ ks ∧ Valid k) ∧ steps n = fuel + 3 ∧
      Header.params ks = Header.params ps ∧
      ∀ ns, Scans both (ps.flatMap (Header.emit m (fuel + 3))) ns → scan both (stream m n) "" = ns := by
  obtain ⟨a, b, gs, l, ps, rt, arr, rs, es, tail, rfl, ha, hb, hg, hl, hp, hr, har, hs, he, ht⟩ := openFn h
  intro n start
  have gp := nos hg (q := "param_list") (by decide) (by decide)
  have rp := nos hs (q := "param_list") (by decide) (by decide)
  have tp := nos ht (q := "param_list") (by decide) (by decide)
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
  have rtWord := fixed (sh := .punct) (under v (by simp)) hr (by decide +kernel) (by decide)
  have arWord := fixed (sh := .punct) (under v (by simp)) har (by decide +kernel) (by decide)
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
    leaf m _ (.inr (congrArg Prod.fst rtWord)), leaf m _ (.inr (congrArg Prod.fst arWord)), rtWord, arWord] at input
  refine ⟨ps, fuel, hp, fun k hk => ⟨by simp [hk], under v (by simp [hk])⟩, hf, ?_, ?_⟩
  · unfold Header.params
    simp only [List.find?_append, List.find?_cons]
    rw [gp.1, rp.1, tp.1]
    simp [Tree.prod]
  · intro ns scans
    rw [input]
    have ends : ∀ prev, scan both ([(.punct, ")")] ++ ([(.punct, "->")] ++
        (rs ++ .node "effects" es :: tail).flatMap (Header.emit m (fuel + 3)))) prev = [] := by
      intro prev
      simp [scan, visible]
    have all := scans _ [] ends "("
    rw [List.append_nil] at all
    rw [← all]
    simp [scan, visible]

theorem named_clean (m : Header.Mode) (a b : Tok) (ks : List Tree) (name : String)
    (ha : satisfies a (.fixed "fn") = true) (hb : satisfies b .ident = true) :
    let n := Tree.node "fn_decl" (.leaf a :: .leaf b :: ks)
    (named m.setting n .ident (.lower, name)).unread = [] →
      ∀ k ∈ ks, k.prod ≠ "generics" → (rewrite m.setting (steps n) {} k).unread = [] := by
  intro n clean k hk ne
  have no : satisfies a .ident = false := by
    have e : a.text = "fn" := eq_of_beq ha
    have kw : reservedWords.contains "fn" = true := by decide +kernel
    simp only [satisfies, e, kw, Bool.not_true, Bool.and_false]
  simp only [n, named, Tree.kids, List.takeWhile_cons, no, hb, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    m.inst] at clean
  have parts : ((ks.filter (fun k : Tree => k.prod != "generics")).map
    (rewrite m.setting (steps n) {})).flatMap Out.unread = [] := clean
  exact List.flatMap_eq_nil_iff.mp parts _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hk, bne_iff_ne.mpr ne⟩))

theorem recorded_params (w : Where) (outer : Binders) (n : Tree) :
    (readSignature .header w outer n).1.params =
      (Header.params n.kids).filterMap fun k => (readParam .header w k).1 := by
  change (((n.kids.find? (·.prod == "param_list")).map (children · "param")).getD []).filterMap
    (fun k => (readParam .header w k).1) = _
  unfold Header.params
  cases n.kids.find? (·.prod == "param_list") <;> rfl

private theorem list_kids {l : List Tree} (sh : Shapes (.ref "param_list") [.node "param_list" l]) :
    ∀ n ∈ l, Kid [.fixed "(", .fixed ",", .fixed ")"] ["param"] n := fun n hn =>
  (kid_of (rhs sh (e := .seq [r "param", .star (.seq [k ",", r "param"])]) (by decide +kernel)) n hn).mono
    (by decide) (by decide)

/-- The marks of the source's record and of the tree built from it. -/
theorem marks_agree (m : Header.Mode) {i : Modules.Inst} {σ : List Ty} {ρ : List CArg} {φ : List FnTy}
    (inst : m.setting.inst = some (i, σ, ρ, φ)) {ks : List Tree} (v : Valid (.node "fn_decl" ks))
    (h : Shapes (.ref "fn_decl") [.node "fn_decl" ks]) {name : String}
    (clean : (named m.setting (.node "fn_decl" ks) .ident (.lower, name)).unread = [])
    {t : Tree} (prod : t.prod = "fn_decl") (ready : t.Readable)
    (same : stream (some m) (.node "fn_decl" ks) = stream none t) (w : Where) (outer : Binders) :
    ∃ zs : List (Modules.Param × Bool), (readSignature .header w outer (.node "fn_decl" ks)).1.params = zs.map Prod.fst ∧
      (writtenParams t).map (flagged both) = zs.map (fun z => (z.1.name, z.2)) ∧
      ∀ z ∈ zs, Reads both m.setting.scope σ ρ φ z.1 z.2 := by
  obtain ⟨ls, rfl⟩ := FormsProof.node_of_prod (by decide) prod
  obtain ⟨start, _, _⟩ := analyze (some m) w v h (by intro h; cases h)
  obtain ⟨ps, fuel, hp, inside, hf, params_, scanned⟩ := streamed (some m) v h (by intro h; cases h)
  obtain ⟨ps', fuel', hp', inside', hf', params', scanned'⟩ :=
    streamed none ready.tokens ready.shapes (by rw [← same]; exact fun _ => start)
  have record : ∃ zs : List (Modules.Param × Bool),
      (Header.params ps).filterMap (fun n => (readParam .header w n).1) = zs.map Prod.fst ∧
      Scans both (ps.flatMap (Header.emit (some m) (fuel + 3))) (zs.map fun z => (z.1.name, z.2)) ∧
      ∀ z ∈ zs, Reads both m.setting.scope σ ρ φ z.1 z.2 := by
    rcases inv_opt hp with rfl | hp
    · exact ⟨[], rfl, scans_clear (by simp [Clear]), by simp⟩
    obtain ⟨_, l, rfl, _, _⟩ := inv_ref hp
    obtain ⟨here, valid⟩ := inside _ List.mem_cons_self
    have tidy : (rewrite m.setting (fuel + 3) {} (.node "param_list" l)).unread = [] := by
      obtain ⟨a, b, gs, l', ps', rt, arr, rs, es, tail, rfl, ha, hb, _⟩ := openFn h
      have each := named_clean m a b _ name ha hb clean (.node "param_list" l) (by
        rcases List.mem_cons.mp here with e | here
        · cases e
        rcases List.mem_cons.mp here with e | here
        · cases e
        exact here) (by simp [Tree.prod])
      rw [hf] at each
      exact each
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, Header.node _ _ (by decide)]
    exact recorded_list m inst fuel w l (fun _ hk => under valid hk) (list_kids hp) (inner_clean (.inl rfl) tidy)
  have raw : Scans both (ps'.flatMap (Header.emit none (fuel' + 3))) (((Header.params ps').filterMap rawParam).map (flagged both)) := by
    rcases inv_opt hp' with rfl | hp'
    · exact scans_clear (by simp [Clear])
    obtain ⟨_, l, rfl, _, _⟩ := inv_ref hp'
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, Header.node _ _ (by decide)]
    exact raw_list fuel' l (fun _ hk => under (inside' _ List.mem_cons_self).2 hk) (list_kids hp')
  obtain ⟨zs, got, scans, reads⟩ := record
  refine ⟨zs, ?_, ?_, reads⟩
  · rw [recorded_params]
    change (Header.params ks).filterMap _ = _
    rw [params_]
    exact got
  · rw [raw_params]
    change ((Header.params ls).filterMap rawParam).map (flagged both) = _
    rw [params', ← scanned' _ raw, ← same]
    exact scanned _ scans

/-! ## The boundary -/

theorem pieceMode {b : Parts} {i : Modules.Inst} {m : Modules.ModId} {file : Modules.FileId}
    {d : Modules.DeclView} {s : Spread} {j : Nat} {t : Tree} {ks : List Tree}
    (node : declarationNode b.trees file d = some (.node "fn_decl" ks))
    (sh : Shapes (.ref "fn_decl") [.node "fn_decl" ks]) (clean : (pieceOf b i m file d).out.unread = [])
    (tree : (pieceOf b i m file d).tree s j = some t) :
    ∃ (mode : Header.Mode) (σ : List Ty) (ρ : List CArg) (φ : List FnTy),
      instanceArgs b.inv (typeBinders d.header.generics).length i.tys = some (σ, ρ) ∧ instanceFns b.inv i.fns = some φ ∧
      mode.setting.scope = NameScope.of b.given.modules b.given.types b.raw m file d ∧
      mode.setting.inst = some (i, σ, ρ, φ) ∧ stream (some mode) (.node "fn_decl" ks) = stream none t ∧
      (named mode.setting (.node "fn_decl" ks) .ident (.lower, b.name i)).unread = [] := by
  have valid := (piece_tree tree).2.1
  rw [(piece_tree tree).1] at valid
  have eq := pieceWords tree
  unfold pieceOf at valid eq clean
  dsimp only at valid eq clean
  split at valid
  · rename_i n σ ρ φ found args fns
    have same := Option.some.inj (found.symm.trans node)
    subst n
    rw [node, args, fns] at eq clean
    obtain ⟨a, b', gs, l, ps, r, ar, rs, es, tail, rfl, ha, hb, _⟩ := openFn sh
    have witness : ∃ mode : Header.Mode, t.tokens.map token =
        (named mode.setting (.node "fn_decl" (.leaf a :: .leaf b' ::
          (gs ++ .leaf l :: (ps ++ .leaf r :: .leaf ar :: (rs ++ .node "effects" es :: tail)))))
          .ident (.lower, b.name i)).toks.map token ∧
        mode.setting.scope = NameScope.of b.given.modules b.given.types b.raw m file d ∧
        mode.setting.inst = some (i, σ, ρ, φ) ∧
        (named mode.setting (.node "fn_decl" (.leaf a :: .leaf b' ::
          (gs ++ .leaf l :: (ps ++ .leaf r :: .leaf ar :: (rs ++ .node "effects" es :: tail)))))
          .ident (.lower, b.name i)).unread = [] := by
      exact ⟨⟨_, b, rfl, rfl⟩, eq, rfl, rfl, clean⟩
    obtain ⟨mode, out, scope, inst, tidy⟩ := witness
    refine ⟨mode, σ, ρ, φ, args, fns, scope, inst, ?_, tidy⟩
    rw [stream, stream, out]
    rw [namedStream mode a b' _ _ ha hb, namedStream mode a b' _ _ ha hb]
  · exact absurd rfl valid

private theorem params_made {b : Parts} {i : Modules.Inst} {m : Modules.ModId} {f : Modules.FileId}
    {d : Modules.DeclView} {bodied : Bool} {tree : Option Tree} {c : Callable} {σ : List Ty} {ρ : List CArg}
    {φ : List FnTy} (made : callableAt b i m f d bodied tree = some c)
    (args : instanceArgs b.inv (typeBinders d.header.generics).length i.tys = some (σ, ρ))
    (fns : instanceFns b.inv i.fns = some φ) :
    c.params = d.header.params.map fun x =>
      (x.name, (paramMT (NameScope.of b.given.modules b.given.types b.raw m f d) x).subst σ ρ φ) := by
  unfold callableAt at made
  rw [args, fns] at made
  dsimp only at made
  cases made
  rfl

private theorem piece_clean {g : Given} {p : SourceProgram} (clear : unreadSource g p = []) {u : Piece}
    (mem : u ∈ unitsOf (partsOf g p)) : u.out.unread = [] := by
  unfold unreadSource at clear
  dsimp only at clear
  have all := (List.append_eq_nil_iff.mp clear).2
  have listed : u ∈ (Modules.indexed (unitsOf (partsOf g p))).map (·.2) := by rw [indexed_second]; exact mem
  obtain ⟨⟨j, _⟩, hj, rfl⟩ := List.mem_map.mp listed
  have here := List.flatMap_eq_nil_iff.mp all _ (List.mem_map.mpr ⟨_, hj, rfl⟩)
  exact (List.append_eq_nil_iff.mp here).1

private theorem once {L : List (String × Bool)} (nd : (L.map Prod.fst).Nodup) {y : String} {b : Bool}
    (mem : (y, b) ∈ L) : L.any (fun e => e.1 == y && e.2) = b := by
  induction L with
  | nil => cases mem
  | cons e L ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.any_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · have rest : L.any (fun e => e.1 == y && e.2) = false := by
        refine List.any_eq_false.mpr fun e he h => nd.1 ?_
        have same : e.1 = y := eq_of_beq (Bool.and_eq_true_iff.mp h).1
        exact List.mem_map.mpr ⟨e, he, same⟩
      rw [rest]
      simp
    · have ne : (e.1 == y) = false :=
        beq_eq_false_iff_ne.mpr fun h => nd.1 (List.mem_map.mpr ⟨(y, b), mem, h.symm⟩)
      rw [ne, ih nd.2 mem]
      rfl

/-- The marks of a boundary's parameters, by their mode and their type's name, are
those its built declaration writes. -/
theorem boundaryMarks (both : Bool) {g : Given} {p : SourceProgram} (clear : unreadSource g p = []) {t : Tree}
    (mem : t ∈ (builtOf g p).source.decls) (fn : t.prod = "fn_decl") (distinct : (readFn t).params.Nodup)
    {c : Callable} (found : (builtOf g p).callable? (readFn t).name = some c) {bd : Boundary Ty RelClause}
    (boundary : (builtOf g p).boundary? c = some bd) :
    ∀ q ∈ bd.params, over both q = ((writtenParams t).map (flagged both)).any fun e => e.1 == q.name && e.2 := by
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
  obtain ⟨prod, w, outer, params_, _, _⟩ := data info.2
  obtain ⟨ks, rfl⟩ := FormsProof.node_of_prod (by decide) prod
  have listed : pieceOf (partsOf g p) c.inst m file d ∈ unitsOf (partsOf g p) := by
    obtain ⟨i, hi, got⟩ := List.mem_filterMap.mp (callable_mem found).1
    obtain ⟨⟨_, _, _⟩, _, call⟩ := Option.bind_eq_some_iff.mp got
    have key : c.inst = i := (keyOf call).2.2.2.1
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨c.inst, by rw [key]; exact hi, ?_⟩)
    unfold functionUnit
    rw [show Modules.definitionOf (partsOf g p).raw c.inst.fn = some (m, file, d) from defn]
    rfl
  obtain ⟨mode, σ, ρ, φ, args, fns, scope, inst, same, tidy⟩ :=
    pieceMode (b := partsOf g p) origin good.shapes (piece_clean clear listed) tree
  have valid : Valid (.node "fn_decl" ks) := fun t ht => Bool.or_eq_true_iff.mpr (.inl (good.tokens t ht))
  obtain ⟨zs, record, raw, reads⟩ :=
    marks_agree mode inst valid good.shapes tidy fn (derived g p _ mem) same w outer
  obtain ⟨_, _, m', file', d', _, defn', made⟩ := callableOf (callable_mem found).1
  have at_ : m' = m ∧ file' = file ∧ d' = d := by
    simp only [declarationOf, defn, Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at defn'
    exact ⟨defn'.1.symm, defn'.2.1.symm, defn'.2.2.symm⟩
  obtain ⟨rfl, rfl, rfl⟩ := at_
  have typed := params_made made args fns
  rw [params_, record, List.map_map] at typed
  intro q hq
  obtain ⟨j, atQ⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨u, atC, passed⟩ := ((boundaryParams boundary).2 j).1 q atQ
  have there := List.mem_of_getElem? atC
  rw [typed] at there
  obtain ⟨z, hz, e⟩ := List.mem_map.mp there
  obtain ⟨name, type⟩ := Prod.mk.inj e
  have mark : over both q = z.2 := by
    subst type
    refine reads z hz q ?_
    rw [scope]
    exact passed
  have names_ : ((writtenParams t).map (flagged both)).map Prod.fst = (readFn t).params := by
    rw [raw, ← (names (g := g) (p := p) t mem fn c found).1, typed, List.map_map, List.map_map]
    rfl
  rw [mark]
  refine (once (L := (writtenParams t).map (flagged both)) (by rw [names_]; exact distinct) ?_).symm
  rw [raw]
  exact List.mem_map.mpr ⟨z, hz, Prod.ext name rfl⟩

/-- The parameters of a boundary that are references to runs by their mode and
their type's name are those its built declaration writes. -/
theorem boundaryRanges {g : Given} {p : SourceProgram} (clear : unreadSource g p = []) {t : Tree}
    (mem : t ∈ (builtOf g p).source.decls) (fn : t.prod = "fn_decl") (distinct : (readFn t).params.Nodup)
    {c : Callable} (found : (builtOf g p).callable? (readFn t).name = some c) {bd : Boundary Ty RelClause}
    (boundary : (builtOf g p).boundary? c = some bd) :
    ∀ q ∈ bd.params, over true q = (writtenRanges t).any (·.1 == q.name) := by
  intro q hq
  rw [raw_ranges]
  exact boundaryMarks true clear mem fn distinct found boundary q hq

/-! ## The mark by the type's row -/

/-- What TYPE-8 and FN-2 leave of the referent of a plain reference: no run,
and `Entries` with its argument. -/
def Referent : Ty → Prop
  | .run .. => False
  | .named (.prelude n) ts _ _ => n ≠ "Run" ∧ (n = "Entries" → ts ≠ [])
  | _ => True

private theorem other {c : PartsCell} (parts : (c == .entriesReached) = true) (no : (c == .entriesReached) = false) :
    False := by
  rw [no] at parts
  cases parts

private theorem entries_row {d : DeclId} {cs : List CArg} {row : TypeRow} (h : namedRow d cs = some row)
    (parts : (row.parts == .entriesReached) = true) : d = .prelude "Entries" := by
  unfold namedRow at h
  split at h
  all_goals first
    | rfl
    | contradiction
    | (cases h; exact (other parts rfl).elim)
    | (split at h <;> cases h; exact (other parts rfl).elim)

private theorem class_row (decl : Decl) : ((classRow decl).parts == .entriesReached) = false := by
  unfold classRow
  repeat' split
  all_goals rfl

theorem entries_named {inv : Inventory} {t : Ty} (parts : ((rowOf inv t).parts == .entriesReached) = true) :
    ∃ ts cs fs, t = .named (.prelude "Entries") ts cs fs := by
  cases t with
  | named d ts cs fs =>
    simp only [rowOf] at parts
    cases h : namedRow d cs with
    | some row =>
      rw [h] at parts
      cases entries_row h parts
      exact ⟨ts, cs, fs, rfl⟩
    | none =>
      rw [h] at parts
      dsimp only at parts
      split at parts
      · exact (other parts (class_row _)).elim
      · exact (other parts rfl).elim
  | int b s =>
    unfold rowOf at parts
    split at parts <;> first | contradiction | exact (other parts rfl).elim
  | float b =>
    unfold rowOf at parts
    split at parts <;> first | contradiction | exact (other parts rfl).elim
  | run p e => cases p <;> exact (other parts rfl).elim
  | _ => exact (other parts rfl).elim

theorem entries_parts (inv : Inventory) (ts : List Ty) (cs : List CArg) (fs : List FnTy) :
    (rowOf inv (.named (.prelude "Entries") ts cs fs)).parts = .entriesReached := by
  have named_ : namedRow (.prelude "Entries") cs = some Rows.entries := by
    first
      | (simp [namedRow]; done)
      | (cases cs <;> rfl)
  have row : rowOf inv (.named (.prelude "Entries") ts cs fs) = Rows.entries := by simp only [rowOf, named_]
  exact (congrArg TypeRow.parts row).trans rfl

/-- A state reaches a value's entries exactly where the type's name says so. -/
theorem entry_named (I : ChapterInput) {t : Ty} (formed : Referent t) :
    (I.chapterSetting.entryElement (MT.owned t)).isSome = ranged true t := by
  change ((if (rowOf I.inv t).parts == .entriesReached then L3.slotType I.inv t else none).map MT.owned).isSome = _
  rw [Option.isSome_map]
  by_cases parts : ((rowOf I.inv t).parts == .entriesReached) = true
  · rw [ite_eq_left parts]
    obtain ⟨ts, cs, fs, rfl⟩ := entries_named parts
    obtain ⟨_, args⟩ : "Entries" ≠ "Run" ∧ ("Entries" = "Entries" → ts ≠ []) := formed
    cases ts with
    | nil => exact absurd rfl (args rfl)
    | cons v ts =>
      unfold L3.slotType
      rw [entries_parts]
      simp [ranged]
  · rw [ite_eq_right parts]
    cases t with
    | run => exact False.elim formed
    | named d ts cs fs =>
      cases d with
      | prelude n =>
        obtain ⟨noRun, _⟩ : n ≠ "Run" ∧ (n = "Entries" → ts ≠ []) := formed
        have ne : n ≠ "Entries" := by
          rintro rfl
          exact parts (by rw [entries_parts]; rfl)
        simp [ranged, noRun, ne]
      | _ => rfl
    | _ => rfl

theorem overRun_named (I : ChapterInput) {q : BoundaryParam Ty} (formed : q.mode = .ref → Referent q.type) :
    q.overRun I.chapterSetting MT.owned = over true q := by
  unfold BoundaryParam.overRun over
  cases mode : q.mode with
  | ref => rw [entry_named I (formed mode)]
  | _ => rfl

/-- `BoundaryRead.captures` (`StateCallsAgree.lean`): chapter 9 takes the length of a
parameter as captured where its type is written as a run or a slice. -/
theorem boundaryCaptures {g : Given} {p : SourceProgram} (clear : unreadSource g p = []) {t : Tree}
    (mem : t ∈ (builtOf g p).source.decls) (fn : t.prod = "fn_decl") (distinct : (readFn t).params.Nodup)
    {c : Callable} (found : (builtOf g p).callable? (readFn t).name = some c) {bd : Boundary Ty RelClause}
    (boundary : (builtOf g p).boundary? c = some bd) (formed : ∀ q ∈ bd.params, q.mode = .ref → Referent q.type) :
    letI := (builtOf g p).typeSys
    ∀ q ∈ bd.params, q.capturesLength = writtenCapturedLength t q.name := by
  letI := (builtOf g p).typeSys
  intro q hq
  have mark := boundaryMarks false clear mem fn distinct found boundary q hq
  rw [raw_captured, ← mark]
  have plain := formed q hq
  obtain ⟨k, atQ⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨u, _, passed⟩ := ((boundaryParams boundary).2 k).1 q atQ
  clear mark formed hq atQ
  cases passed with
  | owned | run => rfl
  | one x u =>
    have plain : Referent u := plain rfl
    change false = ranged false u
    cases u with
    | run => exact False.elim plain
    | named d ts cs fs =>
      cases d with
      | prelude n =>
        have no : n ≠ "Run" := plain.1
        simp [ranged, no]
      | _ => rfl
    | _ => rfl

/-- The second half of `BoundaryRead.modes` (`StateCallsAgree.lean`). `distinct`
is TYPE-6's of the declaration, and `formed` is TYPE-8's and FN-2's of the
types of its parameters at the instance. -/
theorem parallelRanges {g : Given} {p : SourceProgram} {r : Parallel} (read : readParallel g p = .ok r)
    (clear : r.unread = []) {t : Tree} (mem : t ∈ r.built.source.decls) (fn : t.prod = "fn_decl")
    (distinct : (readFn t).params.Nodup) {bd : Boundary Ty RelClause}
    (selected : boundaryOf r.calls.functions (readFn t).name = some bd)
    (formed : ∀ q ∈ bd.params, q.mode = .ref → Referent q.type) :
    ∀ q ∈ bd.params, q.overRun r.input.chapterSetting MT.owned = (writtenRanges t).any (·.1 == q.name) := by
  obtain ⟨same, _, _, _, ok⟩ := parallelOrigin read
  have hf : readFn t ∈ r.built.source.fns := by
    rw [same] at mem ⊢
    change readFn t ∈ (assemble ((builtOf g p).units.filterMap (·.2))).fns
    rw [assemble_fns]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr fn⟩, rfl⟩
  obtain ⟨c, bd', hc, hb, at_, _⟩ := parallelBoundary read hf
  cases Option.some.inj (at_.symm.trans selected)
  rw [same] at hc hb mem
  have source : unreadSource g p = [] := by
    have none_ := ok clear
    simp only [unreadData, List.append_eq_nil_iff] at none_
    exact none_.1
  intro q hq
  rw [overRun_named r.input (formed q hq)]
  exact boundaryRanges source mem fn distinct hc hb q hq

end Kernel.ReadProgram.Declarations.Ranges
