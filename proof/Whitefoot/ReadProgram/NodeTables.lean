module

public import Whitefoot.ChapterSettingProof.Windows
public import Whitefoot.DescribeProof.RootTypes.Operands
public import Whitefoot.ReadBodies.NodePlaces
public import Whitefoot.ReadProgram.PrefixReading
public import Whitefoot.ReadProgram.StepIndex

/-!
# The tables of a program at the places of a statement

What the rows look up for a step and what the body reader takes of it come from
the same types, so they agree at each place of a statement (`tables`). The row
of the rest of a statement is read off another tree, where held operands stand
for what was moved. `Rewritten` says what the two trees of a place share.
-/

@[expose] public section

namespace Kernel.ReadProgram.Laws

open ReadBodies DescribeProof DescribeProof.RootTypes

/-! ## The trees of a place -/

/-- The nodes of a place, an atom and a borrow. -/
def placeNames : List String := ["", "atom", "place", "borrow_expr", "psuffix", "range_tail", "pbase"]

theorem place_kids : ∀ p ∈ grammar, p.name ∈ placeNames → ∀ q ∈ DeliveryProof.refsE p.rhs, q ∈ placeNames := by
  decide +kernel

theorem place_live : ∀ q ∈ placeNames, Listed.erased true q = false := by decide

theorem place_apart : ∀ q ∈ placeNames, (q == "stmt") = false ∧ (q == "if_stmt" || q == "value_if") = false := by
  decide

/-- A node of a statement's own places. -/
structure Placing (t x : Tree) : Prop where
  own : Own t x
  named : x.prod ∈ placeNames

variable {t : Tree}

theorem Placing.kid (R : RootTypes.Root t) {n k : Tree} (h : Placing t n) (mem : k ∈ n.kids) : Placing t k := by
  have named : k.prod ∈ placeNames := by
    cases k with
    | leaf => exact List.mem_cons_self
    | node q ks =>
      cases n with
      | leaf => cases mem
      | node p ns =>
        obtain ⟨pr, found, shape⟩ : RootTypes.Derived (.node p ns) := (h.own.derived R).self
        have listed := DeliveryProof.production_mem found
        exact place_kids pr listed.1 (by rw [listed.2]; exact h.named) q (DeliveryProof.kid_ref shape mem)
  refine ⟨own_child R.small h.own mem (place_live _ named) ?_, named⟩
  unfold Listed.nestedIn
  rw [(place_apart _ named).1, (place_apart _ named).2, Bool.and_false]
  rfl

theorem Placing.fit (R : RootTypes.Root t) {n : Tree} (h : Placing t n) : Fit n := (h.own.derived R).self.fit

/-- A tree with a base is a place. -/
theorem Placing.based (R : RootTypes.Root t) {n : Tree} (h : Placing t n) (based : Based n) : n.prod = "place" := by
  obtain ⟨x, steps, shape⟩ := based
  cases n with
  | leaf => cases shape
  | node p ks =>
    obtain rfl : ks = .node "pbase" [.leaf x] :: steps := shape
    exact (h.fit R).2.1 (has_kid List.mem_cons_self rfl)

/-- What follows the base of a place is a step of it. -/
theorem Placing.step (R : RootTypes.Root t) {n s : Tree} {j : Nat} (h : Placing t n) (based : Based n)
    (at_ : n.kids[j + 1]? = some s) : s.prod = "psuffix" := by
  have is := h.based R based
  cases n with
  | leaf => cases at_
  | node p ks =>
    refine (h.fit R).2.2 is s ?_
    have at_ : ks[j + 1]? = some s := at_
    refine List.mem_iff_getElem?.2 ⟨j, ?_⟩
    rw [List.getElem?_drop, Nat.add_comm]
    exact at_

theorem suffix_atom {ks : List Tree} (h : RootTypes.Derived (.node "psuffix" ks)) {br : Tok} {an : String}
    {ak more : List Tree} (shape : ks = .leaf br :: .node an ak :: more) : an = "atom" ∧ more ≠ [] := by
  obtain ⟨p, found, sh⟩ := h
  have rhs : p.rhs = .alt [.seq [.k ".", .term .ident], .seq [.k ".", .term .typeid, .k ".", .term .ident],
      .seq [.k "[", .r "atom", .opt (.r "range_tail"), .k "]"], .k "^"] :=
    DeliveryProof.rhs_of (n := "psuffix") (by decide +kernel) found
  rw [rhs] at sh
  have leaf : ∀ {x : Terminal} {l : List Tree}, Shapes (.term x) l → ∃ t, l = [.leaf t] :=
    fun h => by cases h with | term _ => exact ⟨_, rfl⟩
  have cons : ∀ {x : Ebnf} {xs : List Ebnf} {l : List Tree}, Shapes (.seq (x :: xs)) l →
      ∃ a b, l = a ++ b ∧ Shapes x a ∧ Shapes (.seq xs) b :=
    fun h => by cases h with | seqCons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  cases sh with
  | alt mem sh =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · obtain ⟨_, _, rfl, h1, t1⟩ := cons sh
      obtain ⟨_, _, rfl, h2, _⟩ := cons t1
      obtain ⟨_, rfl⟩ := leaf h1
      obtain ⟨_, rfl⟩ := leaf h2
      cases shape
    · obtain ⟨_, _, rfl, h1, t1⟩ := cons sh
      obtain ⟨_, _, rfl, h2, _⟩ := cons t1
      obtain ⟨_, rfl⟩ := leaf h1
      obtain ⟨_, rfl⟩ := leaf h2
      cases shape
    · obtain ⟨_, _, rfl, h1, t1⟩ := cons sh
      obtain ⟨_, _, rfl, h2, t2⟩ := cons t1
      obtain ⟨_, _, rfl, _, t3⟩ := cons t2
      obtain ⟨_, _, rfl, h4, _⟩ := cons t3
      obtain ⟨_, rfl⟩ := leaf h1
      obtain ⟨_, rfl⟩ := leaf h4
      cases h2 with
      | ref _ _ _ =>
        cases shape
        exact ⟨rfl, by simp⟩
    · obtain ⟨_, rfl⟩ := leaf sh
      cases shape

/-! ## The two trees of a place -/

/-- Two trees of one step: the same, or a bracket around another atom. -/
inductive SameStep : Tree → Tree → Prop where
  | refl (s : Tree) : SameStep s s
  | bracket {s s' : Tree} {br : Tok} {an an' : String} {ak ak' more more' : List Tree}
      (here : s.kids = .leaf br :: .node an ak :: more) (there : s'.kids = .leaf br :: .node an' ak' :: more')
      (ends : hasNode more "range_tail" = hasNode more' "range_tail") (start : startOf s = startOf s') : SameStep s s'

/-- The place `n` of the statement read is, up to its offsets, the place `n'`
of the source statement `t`. -/
structure Rewritten (t n n' : Tree) : Prop where
  own : Own t n'
  place : n'.prod = "place"
  step : ∀ j s, n.kids[j + 1]? = some s → ∃ s', n'.kids[j + 1]? = some s' ∧ SameStep s s'

theorem Placing.rewritten (R : RootTypes.Root t) {n : Tree} (h : Placing t n) (based : Based n) : Rewritten t n n :=
  ⟨h.own, h.based R based, fun _ s at_ => ⟨s, at_, .refl s⟩⟩

theorem startOf_leaf {s : Tree} {x : Tok} {ks : List Tree} (shape : s.kids = .leaf x :: ks) :
    startOf s = some x.start := by
  cases s with
  | leaf => cases shape
  | node p l =>
    obtain rfl : l = .leaf x :: ks := shape
    unfold startOf
    rw [show (Tree.node p (.leaf x :: ks)).tokens = x :: Tree.tokensList ks from rfl]
    rfl

/-! ## The agreement -/

/-- The elements of the type are cells of their own. A run's are those of the
reference that names it [REF-4]. -/
def Slotted (b : Built) (u : Ty) : Prop :=
  (∀ paged el, u ≠ .run paged el) ∧ (b.relationInput.cells.elem u).isSome = true

section Agreement

variable {r : Parallel} {g : Given} {program : SourceProgram} {f : SourceFn} {bt : BodyTypes Ty} {pos : SPos}
  {N : Naming Ty} {at_ : At Ty} {atoms : List (Sym × SPos × Nat × Tree)} {Mine : Tree → Prop}

/-- The statement a node is read at, with the tables of its program. -/
structure Setting (r : Parallel) (f : SourceFn) (pos : SPos) (t : Tree) (N : Naming Ty) (at_ : At Ty) : Prop where
  fn : f ∈ r.built.source.fns
  types : r.built.types f.name = some at_.types
  listed : pos ∈ fnPositions f
  here : stmtAt f.body pos = some t
  at_pos : at_.pos = pos
  prm : N.prm = r.code.base.params
  src : N.src = r.built.source
  scope : N.scope = at_.scope
  cells : N.c.tc = r.built.relationInput.cells
  given : at_.inp.tc = r.built.relationInput.cells

/-- The rows' answer for a step is the one of its type. -/
theorem Setting.answer (S : Setting r f pos t N at_) (clean : (selectedOf r.built).unread = []) {whole s : Tree}
    {n : Nat} {u : Ty} {mode : BindMode} {a : StepRead} (re : Rewritten t whole (at_.source whole))
    (there : whole.kids[n + 1]? = some s) (leaf : ∃ x ks, s.kids = .leaf x :: ks) (past : Past at_ whole n)
    (type : at_.types.place at_.pos (at_.source whole) n = some (u, mode))
    (gives : ∀ s', SameStep s s' → typedStep r.built.relationInput.cells at_.types pos u s' = some a) :
    indexedStep r s = some a := by
  obtain ⟨s', there', same⟩ := re.step n s there
  have first : startOf s' = startOf s := by cases same with | refl => rfl | bracket _ _ _ h => exact h.symm
  obtain ⟨x, ks, shape⟩ := leaf
  have starts : startOf s' = some x.start := first.trans (startOf_leaf shape)
  rw [S.at_pos] at type
  have mem := placeReads_typed (tc := r.built.relationInput.cells) there' type fun m v u' mode' eq at_v type' => by
    unfold selectsPages
    split
    · rename_i dot y two
      subst eq
      obtain ⟨w, hw⟩ : ∃ w, whole.kids[m + 1]? = some w := by
        have lt := (List.getElem?_eq_some_iff.1 there).1
        exact ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt lt)⟩
      obtain ⟨v', at_v', same'⟩ := re.step m w hw
      cases at_v.symm.trans at_v'
      have two' : w.kids = [.leaf dot, .leaf y] := by
        cases same' with
        | refl => exact two
        | bracket _ there _ _ => rw [there] at two; cases two
      have yes := past m w dot y u' mode' rfl hw two' (by rw [S.at_pos]; exact type')
      cases hf : at_.types.field u' y.text with
      | none => rw [hf] at yes; cases yes
      | some _ => simp
    · rfl
  rw [gives s' same] at mem
  have found := step_answer clean S.fn S.types S.listed S.here re.own re.place mem starts
  unfold indexedStep
  rw [← first]
  exact found

/-- **The rows' tables and the types agree at the places of a statement.** -/
theorem tables (read : readParallel g program = .ok r) (clean : (selectedOf r.built).unread = [])
    (S : Setting r f pos t N at_)
    (kid : ∀ {n k : Tree}, Mine n → k ∈ n.kids → Mine k)
    (single : ∀ {a p : Tree} {x : Tok} {steps : List Tree}, Mine a → a.kids = [p] →
      p.kids = .node "pbase" [.leaf x] :: steps → p.prod = "place")
    (offset : ∀ {whole s : Tree} {n : Nat} {br : Tok} {an : String} {ak more : List Tree}, Mine whole → Based whole →
      whole.kids[n + 1]? = some s → s.kids = .leaf br :: .node an ak :: more → an = "atom" ∧ more ≠ [])
    (source : ∀ {n : Tree}, Mine n → Based n → Rewritten t n (at_.source n))
    (constant : ∀ {n : Tree} {x : Tok} {steps : List Tree} {u : Ty × BindMode}, Mine n →
      n.kids = .node "pbase" [.leaf x] :: steps → at_.scope.lookup x.text = none →
      at_.types.place at_.pos (at_.source n) 0 = some u → ∃ v, N.prm.constant N.src x.text = some v)
    (solid : ∀ {s : Tree}, Mine s → N.prm.throughFrozen N.src s = false)
    (literal : ∀ {i : Sym} {pos : SPos} {phase : Nat} {a : Tree} {t : Tok}, (i, pos, phase, a) ∈ atoms →
      a.kids = [.leaf t] → ∃ v : Int, literalValue t = .ok (.int 64 false v) ∧ v.toNat = N.val i) :
    Tables N at_ atoms Mine (Slotted r.built) where
  scope := S.scope
  tc := S.cells.trans S.given.symm
  kid := kid
  single := single
  offset := offset
  constant := constant
  solid := solid
  literal := literal
  flat u h a b j := by
    rw [S.cells] at h ⊢
    rw [ChapterInput.plain_slot h, ChapterInput.plain_slot h]
  field := by
    intro whole s n i dot x u mode mine based there shape past type field
    have answer := S.answer clean (a := stepRead r.built.relationInput.cells at_.types u s) (source mine based) there
      ⟨_, _, shape⟩ past type fun s' same => by
        cases same with
        | refl => unfold typedStep; rw [shape]
        | bracket here _ _ _ => rw [shape] at here; cases here
    obtain ⟨one, _, three⟩ := stepCells r read s
    rw [S.prm, S.src, one, three, answer, Option.bind_some, Option.bind_some]
    unfold stepRead
    rw [shape]
    dsimp only
    refine ⟨field, ?_⟩
    cases how : at_.types.measure u x.text with
    | none => rfl
    | some how' => rw [measure_apart S.types _ _ _ how] at field; cases field
  measure := by
    intro whole s n dot x u mode how mine based there shape past type _ measure
    have answer := S.answer clean (a := stepRead r.built.relationInput.cells at_.types u s) (source mine based) there
      ⟨_, _, shape⟩ past type fun s' same => by
        cases same with
        | refl => unfold typedStep; rw [shape]
        | bracket here _ _ _ => rw [shape] at here; cases here
    obtain ⟨_, _, three⟩ := stepCells r read s
    rw [S.prm, S.src, three, answer, Option.bind_some]
    unfold stepRead
    rw [shape]
    exact measure
  payload := by
    intro whole s n v i dot tag dot' x u mode mine based there shape past type payload
    have answer := S.answer clean (a := stepRead r.built.relationInput.cells at_.types u s) (source mine based) there
      ⟨_, _, shape⟩ past type fun s' same => by
        cases same with
        | refl => unfold typedStep; rw [shape]
        | bracket here _ _ _ => rw [shape] at here; cases here
    obtain ⟨one, _, _⟩ := stepCells r read s
    rw [S.prm, S.src, one, answer, Option.bind_some]
    unfold stepRead
    rw [shape]
    dsimp only
    rw [payload]
    rfl
  subscript := by
    intro whole s n br an ak more u mode mine based there shape past type keyed plain slots
    rw [S.cells] at keyed plain
    have cell : ∀ {v : Tree} {br' : Tok} {an' : String} {ak' more' : List Tree},
        v.kids = .leaf br' :: .node an' ak' :: more' → typedStep r.built.relationInput.cells at_.types pos u v =
          some { subscript := some (r.built.relationInput.cells.subscript u) } := fun h => by
      unfold typedStep
      rw [h]
      dsimp only
      rw [keyed]
      unfold stepRead
      rw [h]
      cases u with
      | run paged el => exact absurd rfl (slots.1 paged el)
      | _ =>
        dsimp only
        rw [plain, slots.2]
        rfl
    have answer := S.answer clean (source mine based) there ⟨_, _, shape⟩ past type fun s' same => by
      cases same with
      | refl => exact cell shape
      | bracket _ there' _ _ => exact cell there'
    rw [S.prm, S.src, S.cells, (stepCells r read s).2.1, keyCell r read s, answer]
    exact ⟨rfl, rfl⟩

end Agreement

end Kernel.ReadProgram.Laws
