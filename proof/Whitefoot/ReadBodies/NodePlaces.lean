module

public import Whitefoot.ReadBodies.Growth
public import Whitefoot.ReadBodies.NestedPlaces

/-!
# The places a node is read with

`placeOf`, `stepsOf` and `offsetOf` read a place of an event off its tree. This
file shows that what they give names the tree as `NamesPlace` and its
companions ask, so the accesses of the row at the tree are those of the event
(`names_follow`).

Three things are asked. The row's tables and the types the reading uses answer
alike for the steps of one place (`Tables`). The places the event holds, with
the operands recorded in their steps, are ones the store is asked about
(`Asks`). And the symbols stand in the finished body as they were captured
(`Final`).
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty : Type}

/-- A step of two words before the `n`-th of a place is a field's, so it is no
page selector, whose type the next step would take another way. -/
def Past (at_ : At Ty) (whole : Tree) (n : Nat) : Prop :=
  ∀ (m : Nat) (s : Tree) (dot x : Tok) (t : Ty) (mode : BindMode), n = m + 1 → whole.kids[m + 1]? = some s →
    s.kids = [.leaf dot, .leaf x] → at_.types.place at_.pos (at_.source whole) m = some (t, mode) →
    (at_.types.field t x.text).isSome = true

/-- A tree that starts with the word of a binding or a constant. -/
def Based (n : Tree) : Prop := ∃ (x : Tok) (steps : List Tree), n.kids = .node "pbase" [.leaf x] :: steps

/-- The row's tables answer for the steps of a place as the types do with which
the place was read. `Mine` holds of the trees of the statement, `Slotted` of the
types whose elements are cells of their own, and `atoms` are those the body's
symbols capture. -/
structure Tables (N : Naming Ty) (at_ : At Ty) (atoms : List (Sym × SPos × Nat × Tree)) (Mine : Tree → Prop)
    (Slotted : Ty → Prop) : Prop where
  scope : N.scope = at_.scope
  tc : N.c.tc = at_.inp.tc
  kid : ∀ {n k : Tree}, Mine n → k ∈ n.kids → Mine k
  /-- What an atom has by its base is a place. -/
  single : ∀ {a p : Tree} {x : Tok} {steps : List Tree}, Mine a → a.kids = [p] →
    p.kids = .node "pbase" [.leaf x] :: steps → p.prod = "place"
  /-- What a bracket encloses is an atom. -/
  offset : ∀ {whole s : Tree} {n : Nat} {br : Tok} {an : String} {ak more : List Tree}, Mine whole → Based whole →
    whole.kids[n + 1]? = some s → s.kids = .leaf br :: .node an ak :: more → an = "atom" ∧ more ≠ []
  constant : ∀ {n : Tree} {x : Tok} {steps : List Tree} {t : Ty × BindMode}, Mine n →
    n.kids = .node "pbase" [.leaf x] :: steps → at_.scope.lookup x.text = none →
    at_.types.place at_.pos (at_.source n) 0 = some t → ∃ v, N.prm.constant N.src x.text = some v
  /-- No step goes through a frozen handle. -/
  solid : ∀ {s : Tree}, Mine s → N.prm.throughFrozen N.src s = false
  field : ∀ {whole s : Tree} {n i : Nat} {dot x : Tok} {t : Ty} {mode : BindMode}, Mine whole → Based whole →
    whole.kids[n + 1]? = some s → s.kids = [.leaf dot, .leaf x] →
    Past at_ whole n → at_.types.place at_.pos (at_.source whole) n = some (t, mode) →
    at_.types.field t x.text = some i →
    N.prm.step N.src s = some i ∧ N.prm.measure N.src s = none
  measure : ∀ {whole s : Tree} {n : Nat} {dot x : Tok} {t : Ty} {mode : BindMode} {r : MeasureRead}, Mine whole → Based whole →
    whole.kids[n + 1]? = some s → s.kids = [.leaf dot, .leaf x] →
    Past at_ whole n → at_.types.place at_.pos (at_.source whole) n = some (t, mode) →
    at_.types.field t x.text = none →
    at_.types.measure t x.text = some r → N.prm.measure N.src s = some r
  payload : ∀ {whole s : Tree} {n v i : Nat} {dot tag dot' x : Tok} {t : Ty} {mode : BindMode}, Mine whole → Based whole →
    whole.kids[n + 1]? = some s → s.kids = [.leaf dot, .leaf tag, .leaf dot', .leaf x] →
    Past at_ whole n → at_.types.place at_.pos (at_.source whole) n = some (t, mode) →
    at_.types.payload t tag.text x.text = some (v, i) → N.prm.step N.src s = some i
  subscript : ∀ {whole s : Tree} {n : Nat} {br : Tok} {an : String} {ak more : List Tree} {t : Ty} {mode : BindMode}, Mine whole → Based whole →
    whole.kids[n + 1]? = some s → s.kids = .leaf br :: .node an ak :: more →
    Past at_ whole n → at_.types.place at_.pos (at_.source whole) n = some (t, mode) → N.c.tc.keyed t = false →
    N.c.tc.segmented t = false → Slotted t →
    N.prm.subscript N.src s = some (N.c.tc.subscript t) ∧ N.prm.key N.src s = none
  flat : ∀ t : Ty, (N.c.tc.subscript t).reads = false →
    ∀ a b j, (N.c.tc.subscript t).slot a b j = (N.c.tc.subscript t).slot 0 0 j
  literal : ∀ {i : Sym} {pos : SPos} {phase : Nat} {a : Tree} {t : Tok}, (i, pos, phase, a) ∈ atoms →
    a.kids = [.leaf t] → ∃ v : Int, literalValue t = .ok (.int 64 false v) ∧ v.toNat = N.val i

/-- The place is a run: a range step, or the referent of a variable that refers
to one. -/
def Running (runs : String → Bool) (p : RPlace Ty) : Bool :=
  match p.steps.getLast? with
  | some (.range ..) => true
  | some .deref =>
    match p.root, p.steps with
    | .binding b, [.deref] => runs b
    | _, _ => false
  | _ => false

/-- The steps a place goes through here. -/
def Plain : StepR Ty → Bool
  | .field _ | .payload .. | .index .. | .range .. | .deref => true
  | _ => false

/-- The place ends in a measure. -/
def Measured (p : RPlace Ty) : Prop := ∃ (w : RPlace Ty) (k : Nat), p = w.extend [.measure k]

/-- What the store is asked about the places `S` of an event, which a comparison
of the row with the node takes for granted: `runs` tells the variables that
refer to a run. -/
structure Asks (N : Naming Ty) (atoms : List (Sym × SPos × Nat × Tree)) (runs : String → Bool)
    (S : RPlace Ty → Prop) (Slotted : Ty → Prop) : Prop where
  plain : ∀ {p : RPlace Ty} {e : StepR Ty} {es : List (StepR Ty)}, S (p.extend (e :: es)) → Plain e = true
  stops : ∀ {p : RPlace Ty}, S p → Running runs p = false
  /-- A field is taken of one place. -/
  part : ∀ {p : RPlace Ty} {e : StepR Ty} {es : List (StepR Ty)}, S (p.extend (e :: es)) →
    ((∃ i, e = .field i) ∨ ∃ v i, e = .payload v i) → Running runs p = false
  deref : ∀ {p : RPlace Ty} {es : List (StepR Ty)}, S (p.extend (.deref :: es)) →
    ∃ b, p = ⟨.binding b, []⟩ ∧ N.c.body.isRef b = true ∧ (runs b = false → N.Through b) ∧ (runs b = true → N.Runs b)
  index : ∀ {p : RPlace Ty} {t : Ty} {i : Sym} {es : List (StepR Ty)}, S (p.extend (.index t i :: es)) →
    N.c.tc.segmented t = false ∧
    (Running runs p = false → Slotted t ∧ N.Slot p t i ∧ (resolve N.st p).any Loc.elems = false) ∧
    (Running runs p = true → (!(resolve N.st p).any Loc.elems && (N.c.tc.subscript t).reads) = false)
  range : ∀ {p : RPlace Ty} {t : Ty} {i j : Sym} {es : List (StepR Ty)}, S (p.extend (.range t i j :: es)) →
    N.c.tc.segmented t = false ∧ N.c.tc.keyed t = false ∧
    (Running runs p = false → Slotted t ∧ N.Span p t i j ∧ (resolve N.st p).any Loc.elems = false) ∧
    (Running runs p = true → (!(resolve N.st p).any Loc.elems && (N.c.tc.subscript t).reads) = false)
  /-- The word of a symbol that reads a binding. -/
  named : ∀ {p : RPlace Ty} {e : StepR Ty} {es : List (StepR Ty)} {i : Sym} {b : String},
    S (p.extend (e :: es)) → i ∈ e.offsets → N.c.body.syms.find? (·.1 == i) = some (i, b) → N.Word ⟨.binding b, []⟩ i
  /-- The operand recorded for a symbol is a place read whole, or a word of one
  that is no run's length. -/
  operand : ∀ {p : RPlace Ty} {e : StepR Ty} {es : List (StepR Ty)} {i : Sym} {q : RPlace Ty} {sp : Spell},
    S (p.extend (e :: es)) → i ∈ e.offsets → N.c.body.offset? i = some (q, sp) →
    sp = .bare ∧ lengthOmitted N.kw N.c q = false ∧ N.Word q i ∧ (Measured q ∨ S q) ∧
    ∀ w k, q = w.extend [.measure k] → S w ∧ ∀ pos phase a n b r, (i, pos, phase, a) ∈ atoms → a.kids = [n] →
      measured? N.prm N.src n = some (b, r) → ∃ k, r = .word [k]

/-! ## Lists of steps -/

section Steps

variable {p w : RPlace Ty} {e : StepR Ty} {es : List (StepR Ty)} {k : Nat}

theorem extend_inj {xs ys : List (StepR Ty)} (h : p.extend xs = p.extend ys) : xs = ys := by
  have steps := congrArg RPlace.steps h
  exact List.append_cancel_left steps

theorem extend_last {x y : StepR Ty} (h : p.extend [x] = w.extend [y]) : p = w ∧ x = y := by
  have root := congrArg RPlace.root h
  have steps := congrArg RPlace.steps h
  simp only [RPlace.extend] at root steps
  obtain ⟨same, last⟩ := List.append_inj' steps rfl
  obtain ⟨_, _⟩ := p
  obtain ⟨_, _⟩ := w
  simp only at root same
  subst root same
  cases last
  exact ⟨rfl, rfl⟩

/-- A measure at the end of a longer place is its one further step, or stands
after it. -/
theorem split_measure (h : (p.extend [e]).extend es = w.extend [.measure k]) :
    (es = [] ∧ e = .measure k ∧ w = p) ∨ ∃ es', w = p.extend (e :: es') ∧ es = es' ++ [.measure k] := by
  rcases List.eq_nil_or_concat es with rfl | ⟨init, last, rfl⟩
  · rw [extend_nil] at h
    obtain ⟨rfl, rfl⟩ := extend_last h
    exact .inl ⟨rfl, rfl, rfl⟩
  · right
    have eq : (p.extend (e :: init)).extend [last] = w.extend [.measure k] := by
      rw [← h]
      simp [RPlace.extend]
    obtain ⟨rfl, rfl⟩ := extend_last eq
    exact ⟨init, rfl, by simp⟩

theorem unmeasured (off : ∀ k, e ≠ .measure k) : ¬ Measured (p.extend [e]) := by
  rintro ⟨w, k, eq⟩
  exact off k (extend_last eq).2

end Steps

section Reading

variable {N : Naming Ty} {at_ : At Ty} {atoms : List (Sym × SPos × Nat × Tree)} {Mine : Tree → Prop}
  {runs : String → Bool} {S : RPlace Ty → Prop} {Slotted : Ty → Prop}

/-- What a reading adds to a place is further steps, one at least where the
tree has any. -/
theorem steps_extend : ∀ {fuel : Nat} {whole : Tree} {n : Nat} {p q : RPlace Ty} {ss : List Tree} {m m' : Made Ty},
    (stepsOf at_ fuel whole n p ss).run m = .ok (q, m') → ∃ es, q = p.extend es ∧ (ss ≠ [] → es ≠ [])
  | 0, _, _, _, _, _, _, _, h => by
    rw [stepsOf] at h
    exact (throw_ok h).elim
  | _ + 1, _, _, _, _, [], _, _, h => by
    rw [stepsOf] at h
    obtain ⟨rfl, _⟩ := pure_ok h
    exact ⟨[], extend_nil.symm, fun off => absurd rfl off⟩
  | fuel + 1, whole, n, p, q, s :: rest, m, m', h => by
    have go : ∀ {e : StepR Ty} {j : Nat} {more : List Tree} {u : Made Ty},
        (stepsOf at_ fuel whole j (p.extend [e]) more).run u = .ok (q, m') →
        ∃ es, q = p.extend es ∧ (s :: rest ≠ [] → es ≠ []) := fun {e} _ _ _ h => by
      obtain ⟨es, rfl, _⟩ := steps_extend h
      exact ⟨e :: es, extend_cons.symm, fun _ => List.cons_ne_nil _ _⟩
    rw [stepsOf] at h
    dsimp only at h
    repeat' first
      | exact go h
      | exact (throw_ok h).elim
      | (obtain ⟨_, _, _, h⟩ := bind_ok h)
      | (dsimp only at h; done)
      | split at h

/-- What the steps of a tree name, up to the place `w` of the store. The last
of them names no measure. -/
structure Reads (N : Naming Ty) (runs : String → Bool) (p : RPlace Ty) (ss : List Tree) (w : RPlace Ty) : Prop where
  names : ∃ es, w = p.extend es ∧ (Running runs p = false → NamesSteps N p ss es) ∧
    (Running runs p = true → NamesRun N p ss es)
  last : ∀ s, ss.getLast? = some s → ∀ x y, s.kids = [.leaf x, .leaf y] → N.prm.measure N.src s = none

/-- The steps of a tree name the place read, or that place without the measure
the last of them names. -/
def Both (N : Naming Ty) (runs : String → Bool) (S : RPlace Ty → Prop) (p : RPlace Ty) (ss : List Tree)
    (q : RPlace Ty) : Prop :=
  (S q → Reads N runs p ss q) ∧
  ∀ w k, q = w.extend [.measure k] → S w → ∃ init s x y r, ss = init ++ [s] ∧ Reads N runs p init w ∧
    s.kids = [.leaf x, .leaf y] ∧ N.prm.measure N.src s = some r ∧ (∀ k', r = .word [k'] → k' = k)

/-- One more step in front of those a tree names. -/
theorem Both.step {p q : RPlace Ty} {e : StepR Ty} {s : Tree} {rest : List Tree}
    (longer : ∃ es, q = (p.extend [e]).extend es) (off : ∀ k, e ≠ .measure k)
    (tail : Both N runs S (p.extend [e]) rest q)
    (head : ∀ w init, S w → (∃ es, w = p.extend (e :: es)) → Reads N runs (p.extend [e]) init w →
      Reads N runs p (s :: init) w) : Both N runs S p (s :: rest) q := by
  obtain ⟨es, eq⟩ := longer
  refine ⟨fun seen => head q rest seen ⟨es, by rw [eq, ← extend_cons]⟩ (tail.1 seen), fun w k same seen => ?_⟩
  obtain ⟨init, last, x, y, r, rfl, reads, rest⟩ := tail.2 w k same seen
  rcases split_measure (eq.symm.trans same) with ⟨_, is, _⟩ | ⟨es', rfl, _⟩
  · exact absurd is (off k)
  · exact ⟨s :: init, last, x, y, r, rfl, head _ init seen ⟨es', rfl⟩ reads, rest⟩

/-- A step no place of `S` has leaves nothing to show. -/
theorem Both.none {p q : RPlace Ty} {e : StepR Ty} {ss : List Tree} (asks : Asks N atoms runs S Slotted)
    (longer : ∃ es, q = (p.extend [e]).extend es ∧ ((∀ k, e ≠ .measure k) ∨ es ≠ [])) (off : Plain e = false) :
    Both N runs S p ss q := by
  obtain ⟨es, eq, more⟩ := longer
  have no : ∀ {es'}, ¬ S (p.extend (e :: es')) := fun seen => by
    rw [asks.plain seen] at off
    cases off
  refine ⟨fun seen => (no (es' := es) (by rw [extend_cons, ← eq]; exact seen)).elim, fun w j same seen => ?_⟩
  rcases split_measure (eq.symm.trans same) with ⟨none_, is, _⟩ | ⟨es', rfl, _⟩
  · exact (more.elim (fun h => h j is) fun h => h none_).elim
  · exact (no seen).elim

/-- A measure at the end names the place before it. -/
theorem Both.measure {p : RPlace Ty} {s : Tree} {x y : Tok} {k : Nat} {r : MeasureRead} (asks : Asks N atoms runs S Slotted)
    (shape : s.kids = [.leaf x, .leaf y]) (row : N.prm.measure N.src s = some r)
    (word : ∀ k', r = .word [k'] → k' = k) : Both N runs S p [s] (p.extend [.measure k]) := by
  refine ⟨fun seen => ?_, fun w j same seen => ?_⟩
  · have off := asks.plain (es := []) seen
    cases off
  · obtain ⟨rfl, is⟩ := extend_last same
    cases is
    refine ⟨[], s, x, y, r, rfl, ⟨⟨[], extend_nil.symm, fun _ => .nil, fun run => ?_⟩, fun _ h => by cases h⟩, shape,
      row, word⟩
    rw [asks.stops seen] at run
    cases run

/-- One more step that the store is asked about. -/
theorem Reads.cons {p w : RPlace Ty} {e : StepR Ty} {s : Tree} {init : List Tree}
    (reads : Reads N runs (p.extend [e]) init w)
    (own : ∀ x y, s.kids = [.leaf x, .leaf y] → N.prm.measure N.src s = none)
    (names : ∀ es, w = p.extend (e :: es) → (Running runs (p.extend [e]) = false → NamesSteps N (p.extend [e]) init es) →
      (Running runs (p.extend [e]) = true → NamesRun N (p.extend [e]) init es) →
      (Running runs p = false → NamesSteps N p (s :: init) (e :: es)) ∧
      (Running runs p = true → NamesRun N p (s :: init) (e :: es))) : Reads N runs p (s :: init) w := by
  obtain ⟨⟨es, eq, one, run⟩, last⟩ := reads
  have eq : w = p.extend (e :: es) := eq.trans extend_cons.symm
  refine ⟨⟨e :: es, eq, names es eq one run⟩, fun t at_ => ?_⟩
  cases init with
  | nil =>
    cases at_
    exact own
  | cons s' init =>
    rw [List.getLast?_cons_cons] at at_
    exact last t at_

theorem steps_nil {fuel : Nat} {whole : Tree} {n : Nat} {p q : RPlace Ty} {m m' : Made Ty}
    (h : (stepsOf at_ fuel whole n p []).run m = .ok (q, m')) : q = p := by
  cases fuel with
  | zero =>
    rw [stepsOf] at h
    exact (throw_ok h).elim
  | succ fuel =>
    rw [stepsOf] at h
    exact (pure_ok h).1

/-! ## The last step of a tree -/

section Last

variable {prm : RowParams} {src : Source} {name : String} {x : Tok} {ss : List Tree}

theorem measured_none (last : ∀ s, ss.getLast? = some s → ∀ x y, s.kids = [.leaf x, .leaf y] → prm.measure src s = none) :
    measured? prm src (.node name (.node "pbase" [.leaf x] :: ss)) = none := by
  unfold measured? namedLast?
  dsimp only [Tree.kids]
  cases ss with
  | nil => rfl
  | cons s ss =>
    rw [List.getLast?_cons_cons]
    cases at_ : (s :: ss).getLast? with
    | none => rfl
    | some t =>
      dsimp only
      split
      · rename_i shape
        rw [Option.bind_some, last t at_ _ _ shape]
        rfl
      · rfl

theorem measured_last {init : List Tree} {s : Tree} {y z : Tok} {r : MeasureRead} (shape : s.kids = [.leaf y, .leaf z])
    (row : prm.measure src s = some r) :
    measured? prm src (.node name (.node "pbase" [.leaf x] :: (init ++ [s]))) =
      some (.node name (.node "pbase" [.leaf x] :: init), r) := by
  have last : (Tree.node "pbase" [.leaf x] :: (init ++ [s])).getLast? = some s := by
    rw [← List.cons_append, List.getLast?_concat]
  have front : (Tree.node "pbase" [.leaf x] :: (init ++ [s])).dropLast = .node "pbase" [.leaf x] :: init := by
    rw [← List.cons_append, List.dropLast_concat]
  cases s with
  | leaf => cases shape
  | node sp sk =>
    obtain rfl : sk = [.leaf y, .leaf z] := shape
    unfold measured? namedLast?
    dsimp only [Tree.kids, Tree.prod]
    rw [last, front]
    dsimp only [Option.bind_some]
    rw [row]
    rfl

end Last

/-- What a place's tree names: the place, or the place whose measure it ends in. -/
def Placed (N : Naming Ty) (S : RPlace Ty → Prop) (n : Tree) (q : RPlace Ty) : Prop :=
  (S q → NamesPlace N n q ∧ measured? N.prm N.src n = none) ∧
  ∀ w k, q = w.extend [.measure k] → S w → ∃ b r, measured? N.prm N.src n = some (b, r) ∧ NamesPlace N b w ∧
    ∀ k', r = .word [k'] → k' = k

/-- The steps after a base name what the whole tree does. -/
theorem Both.placed {name : String} {x : Tok} {ss : List Tree} {root : SRoot} {q : RPlace Ty}
    (both : Both N runs S ⟨root, []⟩ ss q)
    (place : ∀ {ss es}, NamesSteps N ⟨root, []⟩ ss es →
      NamesPlace N (.node name (.node "pbase" [.leaf x] :: ss)) ⟨root, es⟩) :
    Placed N S (.node name (.node "pbase" [.leaf x] :: ss)) q := by
  have named : ∀ {ss w}, Reads N runs ⟨root, []⟩ ss w →
      NamesPlace N (.node name (.node "pbase" [.leaf x] :: ss)) w := by
    rintro ss w ⟨⟨es, rfl, one, _⟩, _⟩
    exact place (one rfl)
  refine ⟨fun seen => ⟨named (both.1 seen), measured_none (both.1 seen).last⟩, fun w k same seen => ?_⟩
  obtain ⟨init, s, y, z, r, rfl, reads, shape, row, word⟩ := both.2 w k same seen
  exact ⟨_, r, measured_last shape row, named reads, word⟩

/-! ## The atom of an offset -/

theorem wholeMode_ok {p : Tree} {m m' : Made Ty} {b : BindMode} (h : (at_.wholeMode p).run m = .ok (b, m')) :
    m' = m := by
  unfold At.wholeMode at h
  split at h
  · exact (pure_ok h).2
  · obtain ⟨_, _, one, h⟩ := bind_ok h
    exact (pure_ok h).2.trans (placeTy_ok one).2

/-- An atom is a literal, a move, a reference, a place read or a held offset read. -/
theorem atom_ok {fuel : Nat} {a : Tree} {m m' : Made Ty} {o : Operand Ty}
    (h : (atomOf at_ (fuel + 1) a).run m = .ok (o, m')) :
    (∃ t v, a.kids = [.leaf t] ∧ o = .val (.lit v) ∧ m' = m) ∨ (∃ q, o = .val (.use q .move)) ∨ (∃ q, o = .ref q) ∨
      (∃ p q, a.kids = [p] ∧ o = .val (.use q .bare) ∧ (placeOf at_ fuel p).run m = .ok (q, m')) ∨
      ∃ w p x r, a.kids = [.leaf w, p] ∧ savedOffset? w p = some x ∧ at_.scope.lookup x = some r ∧
        o = .val (.use ⟨.binding r, []⟩ .bare) ∧ m' = m := by
  rw [atomOf] at h
  split at h
  · rename_i t shape
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok h
      exact .inl ⟨t, _, shape, rfl, rfl⟩
    · exact (throw_ok h).elim
  · rename_i w p shape
    split at h
    · rename_i x saved
      obtain ⟨r, _, needed, h⟩ := bind_ok h
      obtain ⟨found, rfl⟩ := need_ok needed
      obtain ⟨rfl, rfl⟩ := pure_ok h
      exact .inr (.inr (.inr (.inr ⟨w, p, x, r, shape, saved, found, rfl, rfl⟩)))
    · obtain ⟨q, _, _, h⟩ := bind_ok h
      exact .inr (.inl ⟨q, (pure_ok h).1⟩)
  · obtain ⟨q, _, _, h⟩ := bind_ok h
    exact .inr (.inr (.inl ⟨q, (pure_ok h).1⟩))
  · rename_i p _ _ shape
    obtain ⟨q, m₁, place, h⟩ := bind_ok h
    dsimp only at h
    have read : ∀ {u : Made Ty}, u = m₁ → (pure (Operand.val (.use q .bare)) : Rd Ty (Operand Ty)).run u = .ok (o, m') →
        ∃ p q, a.kids = [p] ∧ o = .val (.use q .bare) ∧ (placeOf at_ fuel p).run m = .ok (q, m') := fun same h => by
      obtain ⟨rfl, rfl⟩ := pure_ok h
      subst same
      exact ⟨p, q, shape, rfl, place⟩
    repeat' first
      | exact .inr (.inr (.inr (.inl (read rfl h))))
      | exact .inr (.inr (.inr (.inl (read (by assumption) h))))
      | exact .inr (.inr (.inl ⟨_, (pure_ok h).1⟩))
      | (obtain ⟨_, _, mode, h⟩ := bind_ok h
         first
           | have same := wholeMode_ok mode
           | obtain ⟨_, same⟩ := pure_ok mode)
      | split at h
      | dsimp only at h
  · exact (throw_ok h).elim

/-! ## The tree names what was read -/

/-- **A place of a node names the tree it was read off**, and so do the steps
of a place and an offset's atom, where the row's tables agree with the types and
the finished body keeps the records. -/
theorem reading_names (tb : Tables N at_ atoms Mine Slotted) (asks : Asks N atoms runs S Slotted) : ∀ fuel : Nat,
    (∀ n q m m', (placeOf at_ fuel n).run m = .ok (q, m') → Mine n → m.Fresh → Final N.c.body atoms m' →
      Placed N S n q) ∧
    (∀ whole j p ss q m m', (stepsOf at_ fuel whole j p ss).run m = .ok (q, m') → Mine whole → Based whole →
      whole.kids.drop (j + 1) = ss → Past at_ whole j → ¬ Measured p → m.Fresh → Final N.c.body atoms m' → Both N runs S p ss q) ∧
    (∀ a i m m', (offsetOf at_ fuel a).run m = .ok (i, m') → Mine a → m.Fresh → Final N.c.body atoms m' →
      (∃ (p : RPlace Ty) (e : StepR Ty) (es : List (StepR Ty)), S (p.extend (e :: es)) ∧ i ∈ e.offsets) → NamesOffset N a i) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
  cases fuel with
  | zero =>
    refine ⟨fun n q m m' h => ?_, fun whole j p ss q m m' h => ?_, fun a i m m' h => ?_⟩
    · rw [placeOf] at h
      exact (throw_ok h).elim
    · rw [stepsOf] at h
      exact (throw_ok h).elim
    · rw [offsetOf] at h
      exact (throw_ok h).elim
  | succ fuel =>
  obtain ⟨_, steps, offset⟩ := ih fuel (Nat.lt_succ_self _)
  have grows := reading_grows at_ fuel
  refine ⟨fun n q m m' h mine fresh final => ?_, fun whole j p ss q m m' h mine based drop past open_ fresh final => ?_,
    fun a i m m' h mine fresh final asked => ?_⟩
  · rw [placeOf] at h
    split at h
    · rename_i x ss shape
      cases n with
      | leaf => cases shape
      | node name ks =>
      obtain rfl : ks = .node "pbase" [.leaf x] :: ss := shape
      have root : ∀ r : SRoot, ¬ Measured (⟨r, []⟩ : RPlace Ty) := by
        rintro r ⟨w, k, eq⟩
        have no := congrArg RPlace.steps eq
        exact List.cons_ne_nil _ _ (List.append_eq_nil_iff.1 no.symm).2
      split at h
      · rename_i r found
        have both := steps _ 0 _ ss q m m' h mine ⟨x, ss, rfl⟩ rfl (fun _ _ _ _ _ _ no => by cases no) (root _) fresh final
        exact both.placed fun tail => .binding (by rw [tb.scope]; exact found) tail
      · rename_i free
        replace h := bind_ok h
        obtain ⟨⟨t, mode⟩, m₁, ty, h⟩ := h
        obtain ⟨type, rfl⟩ := placeTy_ok ty
        dsimp only at h
        replace h := bind_ok h
        obtain ⟨_, m₂, add, h⟩ := h
        obtain ⟨v, value⟩ := tb.constant mine rfl free type
        have both := steps _ 0 _ ss q m₂ m' h mine ⟨x, ss, rfl⟩ rfl (fun _ _ _ _ _ _ no => by cases no) (root _) (fresh.grown (Grows.constant x.text t _ _ _ add)) final
        exact both.placed fun tail => .constant (by rw [tb.scope]; exact free) value tail
    · exact (throw_ok h).elim
  · cases ss with
    | nil =>
      rw [stepsOf] at h
      obtain ⟨rfl, _⟩ := pure_ok h
      refine ⟨fun seen => ⟨⟨[], extend_nil.symm, fun _ => .nil, fun run => ?_⟩, fun _ no => by cases no⟩,
        fun w k same _ => absurd ⟨w, k, same⟩ open_⟩
      rw [asks.stops seen] at run
      cases run
    | cons s rest =>
    have at_s : whole.kids[j + 1]? = some s := by
      have first := congrArg (fun l => l[0]?) drop
      simpa [List.getElem?_drop] using first
    have drop' : whole.kids.drop (j + 1 + 1) = rest := by
      rw [← List.tail_drop, drop]
      rfl
    have mine_s : Mine s := tb.kid mine (List.mem_of_getElem? at_s)
    have tc := tb.tc
    have longer : ∀ {e : StepR Ty} {i : Nat} {more : List Tree} {u : Made Ty},
        (stepsOf at_ fuel whole i (p.extend [e]) more).run u = .ok (q, m') → ∃ es, q = (p.extend [e]).extend es :=
      fun h => by
        obtain ⟨es, eq, _⟩ := steps_extend h
        exact ⟨es, eq⟩
    have other : ∀ {e : StepR Ty} {i : Nat} {more : List Tree} {u : Made Ty},
        (stepsOf at_ fuel whole i (p.extend [e]) more).run u = .ok (q, m') → (∀ k, e ≠ .measure k) →
        ∃ es, q = (p.extend [e]).extend es ∧ ((∀ k, e ≠ .measure k) ∨ es ≠ []) := fun h off => by
      obtain ⟨es, eq, _⟩ := steps_extend h
      exact ⟨es, eq, .inl off⟩
    have tail : ∀ {e : StepR Ty} {u : Made Ty}, (stepsOf at_ fuel whole (j + 1) (p.extend [e]) rest).run u = .ok (q, m') →
        (∀ k, e ≠ .measure k) → u.Fresh → Past at_ whole (j + 1) → Both N runs S (p.extend [e]) rest q :=
      fun h off new past => steps _ _ _ _ _ _ _ h mine based drop' past (unmeasured off) new final
    -- A step of another shape than two words.
    have shaped : (∀ x y : Tok, s.kids ≠ [.leaf x, .leaf y]) → Past at_ whole (j + 1) := by
      intro no m s' dot x t mode eq there two _
      cases eq
      cases at_s.symm.trans there
      exact absurd two (no dot x)
    -- A measure, which ends the place or leaves nothing to show.
    have measure : ∀ {k : Nat} {u : Made Ty} {x y : Tok} {r : MeasureRead},
        (stepsOf at_ fuel whole (j + 1) (p.extend [.measure k]) rest).run u = .ok (q, m') →
        s.kids = [.leaf x, .leaf y] → N.prm.measure N.src s = some r → (∀ k', r = .word [k'] → k' = k) →
        Both N runs S p (s :: rest) q := fun {k} {_} {_} {_} {_} h shape row word => by
      cases rest with
      | nil =>
        obtain rfl := steps_nil h
        exact Both.measure asks shape row word
      | cons s' rest =>
        obtain ⟨es, eq, more⟩ := steps_extend h
        exact Both.none (e := .measure k) asks ⟨es, eq, .inr (more (List.cons_ne_nil _ _))⟩ rfl
    rw [stepsOf] at h
    dsimp only at h
    split at h
    · rename_i up shape
      have apart : ∀ x y : Tok, s.kids ≠ [.leaf x, .leaf y] := fun _ _ two => by rw [shape] at two; cases two
      refine Both.step (longer h) (fun _ => nofun) (tail h (fun _ => nofun) fresh (shaped apart))
        fun w init seen _ reads => ?_
      refine reads.cons (fun _ _ two => by rw [shape] at two; cases two) fun es eq one run => ?_
      obtain ⟨b, rfl, ref, leads, runs_⟩ := asks.deref (eq ▸ seen)
      refine ⟨fun _ => ?_, fun no => by cases no⟩
      cases kind : runs b with
      | false => exact .deref shape ref (leads kind) (one kind)
      | true => exact .run shape ref (runs_ kind) (run kind)
    · rename_i dot x shape
      replace h := bind_ok h
      obtain ⟨⟨t, mode⟩, m₁, ty, h⟩ := h
      obtain ⟨type, rfl⟩ := placeTy_ok ty
      dsimp only at h
      cases hf : at_.types.field t x.text with
      | some i =>
        simp only [hf] at h
        obtain ⟨row, plain⟩ := tb.field mine based at_s shape past type hf
        have straight := tb.solid mine_s
        have past' : Past at_ whole (j + 1) := by
          intro m s' dot' x' t' mode' eq there two at_m
          cases eq
          cases at_s.symm.trans there
          cases shape.symm.trans two
          cases type.symm.trans at_m
          rw [hf]
          rfl
        refine Both.step (longer h) (fun _ => nofun) (tail h (fun _ => nofun) fresh past') fun w init seen _ reads => ?_
        refine reads.cons (fun _ _ _ => plain) fun es eq one _ => ?_
        have off := asks.part (eq ▸ seen) (.inl ⟨i, rfl⟩)
        refine ⟨fun _ => .field shape row straight (one ?_), fun run => by rw [off] at run; cases run⟩
        simp [Running, RPlace.extend]
      | none =>
        cases hm : at_.types.measure t x.text with
        | some r =>
          have row := tb.measure mine based at_s shape past type hf hm
          cases r with
          | word ws =>
            rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp only [hf, hm] at h
            · exact (throw_ok h).elim
            · exact measure h shape row fun _ same => by cases same; rfl
            · exact (throw_ok h).elim
          | elements =>
            simp only [hf, hm] at h
            split at h
            · exact (throw_ok h).elim
            · exact measure h shape row fun _ same => by cases same
          | entries =>
            simp only [hf, hm] at h
            exact measure h shape row fun _ same => by cases same
        | none =>
          simp only [hf, hm] at h
          repeat' first
            | exact Both.none asks (other h fun _ => nofun) rfl
            | exact (throw_ok h).elim
            | (replace h := bind_ok h; obtain ⟨_, _, _, h⟩ := h)
            | split at h
            | dsimp only at h
    · rename_i dot v dot' x shape
      replace h := bind_ok h
      obtain ⟨⟨t, mode⟩, m₁, ty, h⟩ := h
      obtain ⟨type, rfl⟩ := placeTy_ok ty
      dsimp only at h
      replace h := bind_ok h
      obtain ⟨⟨k, i⟩, m₂, needed, h⟩ := h
      obtain ⟨found, rfl⟩ := need_ok needed
      dsimp only at h
      have row := tb.payload mine based at_s shape past type found
      have apart : ∀ x y : Tok, s.kids ≠ [.leaf x, .leaf y] := fun _ _ two => by rw [shape] at two; cases two
      refine Both.step (longer h) (fun _ => nofun) (tail h (fun _ => nofun) fresh (shaped apart))
        fun w init seen _ reads => ?_
      refine reads.cons (fun _ _ two => by rw [shape] at two; cases two) fun es eq one _ => ?_
      have off := asks.part (eq ▸ seen) (.inr ⟨k, i, rfl⟩)
      refine ⟨fun _ => .payload shape row (one ?_), fun run => by rw [off] at run; cases run⟩
      simp [Running, RPlace.extend]
    · rename_i br a more _ _ shape
      replace h := bind_ok h
      obtain ⟨⟨t, mode⟩, m₁, ty, h⟩ := h
      obtain ⟨type, rfl⟩ := placeTy_ok ty
      dsimp only at h
      have atom : ∀ {c : Tree} {i : Sym} {u u' : Made Ty}, (offsetOf at_ fuel c).run u = .ok (i, u') →
          ∃ an ak, c = .node an ak := fun {c} _ _ _ h => by
        cases c with
        | node an ak => exact ⟨an, ak, rfl⟩
        | leaf t =>
          cases fuel with
          | zero =>
            rw [offsetOf] at h
            exact (throw_ok h).elim
          | succ fuel =>
            rw [offsetOf] at h
            dsimp only [Tree.kids] at h
            replace h := bind_ok h
            obtain ⟨_, _, atom, _⟩ := h
            cases fuel with
            | zero =>
              rw [atomOf] at atom
              exact (throw_ok atom).elim
            | succ fuel =>
              rw [atomOf] at atom
              exact (throw_ok atom).elim
      have mine_a : Mine a := tb.kid mine_s (by rw [shape]; simp)
      split at h
      · rename_i name d b found
        replace h := bind_ok h
        obtain ⟨lo, m₁, low, h⟩ := h
        replace h := bind_ok h
        obtain ⟨hi, m₂, high, h⟩ := h
        obtain ⟨an, ak, rfl⟩ := atom low
        obtain ⟨rfl, _⟩ := tb.offset mine based at_s shape
        have fresh₁ := fresh.grown (grows.2.2.2 _ _ _ _ low)
        have fresh₂ := fresh₁.grown (grows.2.2.2 _ _ _ _ high)
        have final₂ := final.before (grows.2.2.1 _ _ _ _ _ _ _ h)
        have final₁ := final₂.before (grows.2.2.2 _ _ _ _ high)
        have there := List.mem_of_find?_eq_some found
        have mine_b : Mine b := tb.kid (tb.kid mine_s (k := .node name [d, b])
          (by rw [shape]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ there))) (by simp [Tree.kids])
        have ranged : hasNode more "range_tail" = true :=
          List.any_eq_true.2 ⟨_, there, by simpa using List.find?_some found⟩
        have ends : rangeEnds? s = some (.node "atom" ak, b) := by
          unfold rangeEnds?
          rw [shape]
          dsimp only
          rw [found]
        have apart : ∀ x y : Tok, s.kids ≠ [.leaf x, .leaf y] := fun _ _ two => by rw [shape] at two; cases two
        refine Both.step (longer h) (fun _ => nofun) (tail h (fun _ => nofun) fresh₂ (shaped apart))
          fun w init seen _ reads => ?_
        refine reads.cons (fun _ _ two => by rw [shape] at two; cases two) fun es eq _ run => ?_
        have seen := eq ▸ seen
        obtain ⟨whole_, keyed, one, two⟩ := asks.range seen
        have names_lo := offset _ _ _ _ low mine_a fresh final₁ ⟨p, _, es, seen, by simp [StepR.offsets, StepR.syms]⟩
        have names_hi := offset _ _ _ _ high mine_b fresh₁ final₂ ⟨p, _, es, seen, by simp [StepR.offsets, StepR.syms]⟩
        have running : Running runs (p.extend [.range t lo hi]) = true := by simp [Running, RPlace.extend]
        refine ⟨fun off => ?_, fun on => ?_⟩
        · obtain ⟨slots, span, flat⟩ := one off
          exact .slice shape ranged ends (tb.subscript mine based at_s shape past type keyed whole_ slots).1 whole_ (tb.flat t) flat span
            names_lo names_hi (run running)
        · refine .slice ?_ ends (two on) names_lo names_hi (run running)
          rw [shape]
          simp only [hasNode, List.any_cons]
          rw [show more.any (·.prod == "range_tail") = true from ranged, Bool.or_true, Bool.or_true]
      · exact (throw_ok h).elim
      · rename_i none_
        have single : hasNode more "range_tail" = false := by
          refine Bool.eq_false_iff.2 fun has => ?_
          obtain ⟨k, mem, is⟩ := List.any_eq_true.1 has
          exact List.find?_eq_none.1 none_ k mem is
        split at h
        · repeat' first
            | exact Both.none asks (other h fun _ => nofun) rfl
            | exact (throw_ok h).elim
            | (replace h := bind_ok h; obtain ⟨_, _, _, h⟩ := h)
            | split at h
            | dsimp only at h
        · rename_i keyed
          replace h := bind_ok h
          obtain ⟨i, m₁, low, h⟩ := h
          split at h
          · exact Both.none asks (other h fun _ => nofun) rfl
          · obtain ⟨an, ak, rfl⟩ := atom low
            obtain ⟨rfl, _⟩ := tb.offset mine based at_s shape
            have fresh₁ := fresh.grown (grows.2.2.2 _ _ _ _ low)
            have final₁ := final.before (grows.2.2.1 _ _ _ _ _ _ _ h)
            have keyed : N.c.tc.keyed t = false := by rw [tc]; exact Bool.eq_false_iff.2 keyed
            have apart : ∀ x y : Tok, s.kids ≠ [.leaf x, .leaf y] := fun _ _ two => by rw [shape] at two; cases two
            refine Both.step (longer h) (fun _ => nofun) (tail h (fun _ => nofun) fresh₁ (shaped apart))
              fun w init seen _ reads => ?_
            refine reads.cons (fun _ _ two => by rw [shape] at two; cases two) fun es eq one _ => ?_
            have seen := eq ▸ seen
            obtain ⟨whole_, first, second⟩ := asks.index seen
            have names := offset _ _ _ _ low mine_a fresh final₁ ⟨p, _, es, seen, by simp [StepR.offsets, StepR.syms]⟩
            have still : Running runs (p.extend [.index t i]) = false := by simp [Running, RPlace.extend]
            refine ⟨fun off => ?_, fun on => ?_⟩
            · obtain ⟨slots, slot, flat⟩ := first off
              obtain ⟨row, key⟩ := tb.subscript mine based at_s shape past type keyed whole_ slots
              exact .index shape single key row whole_ (tb.flat t) flat slot names (one still)
            · exact .element shape single (second on) names (one still)
    · exact (throw_ok h).elim
  · obtain ⟨p, e, es, seen, mem⟩ := asked
    have literal : ∀ {t : Tok} {u : Made Ty}, a.kids = [.leaf t] → u.Fresh →
        (capture at_ a none).run u = .ok (i, m') → NamesOffset N a i := fun {t} {u} shape new h => by
      obtain ⟨rfl, rfl⟩ := capture_ok h
      obtain ⟨v, value, num⟩ := tb.literal final.atom shape
      cases a with
      | leaf => cases shape
      | node name ks =>
        obtain rfl : ks = [.leaf t] := shape
        exact .literal value num final.operand (final.unnamed new)
    have operand : (do
        match ← atomOf at_ fuel a with
        | .val (.lit _) => capture at_ a none
        | .val (.use p sp) => capture at_ a none (some (p, sp))
        | .ref _ => throw (.form "an offset that is a reference") : Rd Ty Sym).run m = .ok (i, m') →
        NamesOffset N a i := fun h => by
      replace h := bind_ok h
      obtain ⟨o, m₁, atom, h⟩ := h
      have fresh₁ := fresh.grown (grows.1 _ _ _ _ atom)
      cases fuel with
      | zero =>
        rw [atomOf] at atom
        exact (throw_ok atom).elim
      | succ fuel =>
      rcases atom_ok atom with ⟨t, v, shape, rfl, _⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨n, q, shape, rfl, place⟩ |
        ⟨w, n, x, b, shape, saved, found, rfl, _⟩
      · exact literal shape fresh₁ h
      · obtain ⟨rfl, rfl⟩ := capture_ok h
        cases (asks.operand seen mem final.operand).1
      · exact (throw_ok h).elim
      · obtain ⟨rfl, rfl⟩ := capture_ok h
        have slot := final.operand
        obtain ⟨_, full, word, which, ends⟩ := asks.operand seen mem slot
        have placed := (ih fuel (Nat.lt_succ_of_lt (Nat.lt_succ_self _))).1 n q m m₁ place
          (tb.kid mine (by rw [shape]; exact List.mem_singleton.2 rfl)) fresh (final.before (.record ..))
        have based : ∃ x ss, n.kids = .node "pbase" [.leaf x] :: ss := by
          cases fuel with
          | zero =>
            rw [placeOf] at place
            exact (throw_ok place).elim
          | succ fuel =>
            rw [placeOf] at place
            split at place
            · exact ⟨_, _, by assumption⟩
            · exact (throw_ok place).elim
        obtain ⟨x, ss, base⟩ := based
        have prod := tb.single mine shape base
        cases n with
        | leaf => cases base
        | node name ks =>
        obtain rfl : name = "place" := prod
        cases a with
        | leaf => cases shape
        | node an ak =>
        obtain rfl : ak = [.node "place" ks] := shape
        rcases which with ⟨w, k, rfl⟩ | sq
        · obtain ⟨sw, words⟩ := ends w k rfl
          obtain ⟨b, r, measured, names, same⟩ := placed.2 w k rfl sw
          obtain ⟨k', rfl⟩ := words _ _ _ _ b r final.atom rfl measured
          obtain rfl := same k' rfl
          exact .measure measured names slot full word
        · obtain ⟨names, plain⟩ := placed.1 sq
          exact .place plain names slot full word
      · obtain ⟨rfl, rfl⟩ := capture_ok h
        have slot := final.operand
        obtain ⟨_, full, word, _, _⟩ := asks.operand seen mem slot
        cases a with
        | leaf => cases shape
        | node an ak =>
        obtain rfl : ak = [.leaf w, n] := shape
        exact .held saved (by rw [tb.scope]; exact found) slot full word
    rw [offsetOf] at h
    split at h
    · rename_i t shape
      exact literal shape fresh h
    · rename_i x shape
      split at h
      · rename_i r found
        obtain ⟨rfl, rfl⟩ := capture_ok h
        cases a with
        | leaf => cases shape
        | node name ks =>
          obtain rfl : ks = [.node "place" [.node "pbase" [.leaf x]]] := shape
          have sym := final.named fresh
          exact .named (measured_none fun _ no => by cases no) (.binding (by rw [tb.scope]; exact found) .nil)
            final.operand sym (asks.named seen mem sym)
      · exact operand h
    · exact operand h

end Reading

end Kernel.ReadBodies
