import Whitefoot.RowActsStatements
import Whitefoot.SourceRowsProof

/-!
# A row's walks end (part L8, #2000)

`ExpressionsTake` says what a walk's end is of its acts, for the end the walk
has. This file proves that a walk has one: an expression, a place, a guard or
a list of them, evaluated from a store, gives one value to whatever the row
does next, or stops for one reason. A walk that gives a value also makes its
accesses one by one (`Passes`), so the row comes to stand after it as it stood
before it (`RowPrefix`). The reads and consumptions are those of
`OperandRelation`, so the proof relates a walk with any rest of the row to the
same walk with a rest that ends at once in a control naming the value.
-/

namespace Kernel

namespace FormsProof

variable {P : Type} {r : StrandReach} {α β : Type}

/-- What a row passes from a cut, the row passes that came to the cut. -/
theorem prefix_after {start row next : Row P} {initial s t : Store} {acc events : List RowEvent}
    (first : RowPrefix r start initial row s acc) (second : RowPrefix r row s next t events) :
    RowPrefix r start initial next t (acc ++ events) := by
  induction second with
  | entry => rw [List.append_nil]; exact first
  | step _ move ih => rw [← List.append_assoc]; exact .step ih move

theorem prefix_one {row next : Row P} {s t : Store} {x : Access} {added : List RowEvent}
    (move : RowAdvance r row s x added next t) : RowPrefix r row s next t added := by
  have one := RowPrefix.step (.entry (r := r) (start := row) (initial := s)) move
  rwa [List.nil_append] at one

/-- Execution of the part `W` of a row from the store `s` comes to stand before
what the row does with the value it gives. -/
def Passes (r : StrandReach) (s : Store) (W : (α → Row P) → Row P) : WalkEnd α → Prop
  | .gives s' events x => ∀ k, RowPrefix r (W k) s (k x) s' events
  | .stops _ => True

/-- From every store the part `W` of a row gives one value or stops for one
reason, whatever the row does after it. -/
def Ends (r : StrandReach) (W : (α → Row P) → Row P) : Prop := ∀ s, ∃ fin, Walks r s W fin ∧ Passes r s W fin

theorem Ends.gives (x : α) : Ends (P := P) r fun k => k x := fun s =>
  ⟨.gives s [] x, fun k acc => by rw [List.append_nil], fun _ => .entry⟩

theorem Ends.outside (why : String) : Ends (P := P) r fun _ : α → Row P => .outside why := fun _ =>
  ⟨.stops why, fun _ _ => rfl, trivial⟩

/-- A walk after a walk: the second begins from the value and in the store the
first gives. -/
theorem Walks.andThen {W : (α → Row P) → Row P} {V : α → (β → Row P) → Row P} {s s' : Store}
    {events : List RowEvent} {x : α} {fin : WalkEnd β} (first : Walks r s W (.gives s' events x))
    (second : Walks r s' (V x) fin) :
    Walks r s (fun k => W fun x => V x k)
      (match fin with
       | .gives s'' more y => .gives s'' (events ++ more) y
       | .stops why => .stops why) := by
  have one : ∀ k acc, execRow r (W k) s acc = execRow r (k x) s' (acc ++ events) := first
  cases fin with
  | gives s'' more y =>
    have two : ∀ k acc, execRow r (V x k) s' acc = execRow r (k y) s'' (acc ++ more) := second
    intro k acc
    show execRow r (W fun x => V x k) s acc = execRow r (k y) s'' (acc ++ (events ++ more))
    rw [one, two, List.append_assoc]
  | stops why =>
    have two : ∀ k acc, execRow r (V x k) s' acc = .stuck why := second
    intro k acc
    show execRow r (W fun x => V x k) s acc = .stuck why
    rw [one, two]

theorem Ends.andThen {W : (α → Row P) → Row P} {V : α → (β → Row P) → Row P} (first : Ends r W)
    (second : ∀ x, Ends r (V x)) : Ends r fun k => W fun x => V x k := by
  intro s
  obtain ⟨fin, one, pass⟩ := first s
  cases fin with
  | gives s' events x =>
    obtain ⟨fin, two, pass'⟩ := second x s'
    refine ⟨_, Walks.andThen one two, ?_⟩
    cases fin with
    | gives s'' more y =>
      have pass : ∀ k, RowPrefix r (W k) s (k x) s' events := pass
      have pass' : ∀ k, RowPrefix r (V x k) s' (k y) s'' more := pass'
      exact fun k => prefix_after (pass _) (pass' k)
    | stops why => exact True.intro
  | stops why => exact ⟨.stops why, fun k acc => one _ acc, trivial⟩

theorem Ends.read (p : Place) : Ends (P := P) r fun k => .read p k := by
  intro s
  cases hd : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined s r.holding with
  | false =>
    exact ⟨.stops "a read of a place that does not exist, holds no value or does not admit it", fun k acc => by
      simp [execRow, hd], trivial⟩
  | true =>
    cases hg : s.get? (p.redirectBy r.redirect) with
    | none =>
      exact ⟨.stops "a read of a place that does not exist, holds no value or does not admit it", fun k acc => by
        simp [execRow, hd, hg], trivial⟩
    | some h =>
      exact ⟨.gives s [.access { kind := .read, place := p.redirectBy r.redirect } none] h, fun k acc => by
        simp [execRow, hd, hg], fun _ => prefix_one (.read rfl hd hg)⟩

theorem Ends.consume (p : Place) (mark : Bool) : Ends (P := P) r fun k => .consume p k mark := by
  intro s
  cases hd : ({ kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } : Access).defined s
      r.writeHolding with
  | false =>
    exact ⟨.stops "a consumption of a place that does not exist, holds no value or does not admit it",
      fun k acc => by simp [execRow, hd], trivial⟩
  | true =>
    cases hg : s.get? (p.redirectBy r.redirect) with
    | none =>
      exact ⟨.stops "a consumption of a place that does not exist, holds no value or does not admit it",
        fun k acc => by simp [execRow, hd, hg], trivial⟩
    | some h =>
      cases hp : s.put (p.redirectBy r.redirect) none with
      | none =>
        exact ⟨.stops "a consumption of a place that does not exist, holds no value or does not admit it",
          fun k acc => by simp [execRow, hd, hg, hp], trivial⟩
      | some s' =>
        exact ⟨.gives s' [.access { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
          (if mark then some h else none)] h, fun k acc => by simp [execRow, hd, hg, hp],
          fun _ => prefix_one (.consume rfl hd hg hp)⟩

theorem Ends.write (p : Place) (v : Held) : Ends (P := P) r fun k : Unit → Row P => .write p v (k ()) := by
  intro s
  cases hd : ({ kind := .write, place := p.redirectBy r.redirect } : Access).defined s r.writeHolding with
  | false => exact ⟨.stops whyWriteUndefined, fun k acc => by simp [execRow, hd], trivial⟩
  | true =>
    cases hp : s.put (p.redirectBy r.redirect) (some v) with
    | none => exact ⟨.stops whyWriteUndefined, fun k acc => by simp [execRow, hd, hp], trivial⟩
    | some s' =>
      exact ⟨.gives s' (RowEvent.ofWrite { kind := .write, place := p.redirectBy r.redirect }
        (p.redirectBy r.redirect) v) (), fun k acc => by simp [execRow, hd, hp],
        fun _ => prefix_one (.write rfl hd hp)⟩

/-! ## One value whatever follows -/

/-- Two rows run alike up to a value: `y` ends there in the control that names
the value, and `x` goes on as `k` does with it. -/
def UpTo (r : StrandReach) (k : α → Row P) (mark : α → Control P) (x y : Row P) : Prop :=
  ∀ s acc pre,
    (∃ why, execRow r x s acc = .stuck why ∧ execRow r y s pre = .stuck why) ∨
    ∃ s' events a, execRow r x s acc = execRow r (k a) s' (acc ++ events) ∧
      execRow r y s pre = .ok s' (pre ++ events) (mark a) ∧ RowPrefix r x s (k a) s' events

variable {k : α → Row P} {mark : α → Control P}

theorem UpTo.here (a : α) : UpTo r k mark (k a) (.finish (mark a)) := fun s acc pre =>
  .inr ⟨s, [], a, by rw [List.append_nil], by simp [execRow], .entry⟩

theorem UpTo.andThen {W : (β → Row P) → Row P} (ends : Ends r W) {f g : β → Row P}
    (rest : ∀ b, UpTo r k mark (f b) (g b)) : UpTo r k mark (W f) (W g) := by
  intro s acc pre
  obtain ⟨fin, walk, pass⟩ := ends s
  cases fin with
  | stops why => exact .inl ⟨why, walk f acc, walk g pre⟩
  | gives s1 events b =>
    have walk : ∀ k acc, execRow r (W k) s acc = execRow r (k b) s1 (acc ++ events) := walk
    have pass : ∀ k, RowPrefix r (W k) s (k b) s1 events := pass
    rcases rest b s1 (acc ++ events) (pre ++ events) with ⟨why, one, two⟩ | ⟨s2, more, a, one, two, on⟩
    · exact .inl ⟨why, (walk f acc).trans one, (walk g pre).trans two⟩
    · refine .inr ⟨s2, events ++ more, a, ?_, ?_, prefix_after (pass f) on⟩
      · rw [walk, one, List.append_assoc]
      · rw [walk, two, List.append_assoc]

theorem UpTo.operands : OperandRelation (UpTo r k mark) where
  outside := fun why _ _ _ => .inl ⟨why, rfl, rfl⟩
  read := fun p _ _ rest => UpTo.andThen (Ends.read p) rest
  consume := fun p _ _ m rest => UpTo.andThen (Ends.consume p m) rest

theorem UpTo.write (p : Place) (v : Held) {x y : Row P} (rest : UpTo r k mark x y) :
    UpTo r k mark (.write p v x) (.write p v y) :=
  UpTo.andThen (Ends.write p v) (f := fun _ => x) (g := fun _ => y) fun _ => rest

/-- A walk related to itself up to every rest ends: the value is the one the
control names, which no rest changes. -/
theorem ends_of_upTo {W : (α → Row P) → Row P} (names : ∀ a b, mark a = mark b → a = b)
    (same : ∀ k, UpTo r k mark (W k) (W fun a => .finish (mark a))) : Ends r W := by
  intro s
  rcases same (fun _ => .outside "") s [] [] with ⟨why, _, two⟩ | ⟨s1, events, a, _, two, _⟩
  · refine ⟨.stops why, fun k acc => ?_, trivial⟩
    rcases same k s acc [] with ⟨why', one, two'⟩ | ⟨_, _, _, _, two', _⟩
    · rw [two] at two'
      cases two'
      exact one
    · rw [two] at two'
      cases two'
  · have here : ∀ k acc, execRow r (W k) s acc = execRow r (k a) s1 (acc ++ events) ∧
        RowPrefix r (W k) s (k a) s1 events := by
      intro k acc
      rcases same k s acc [] with ⟨why', _, two'⟩ | ⟨s2, more, b, one, two', on⟩
      · rw [two] at two'
        cases two'
      · rw [two] at two'
        simp only [RowResult.ok.injEq, List.nil_append] at two'
        obtain ⟨rfl, rfl, m⟩ := two'
        cases names _ _ m
        exact ⟨one, on⟩
    exact ⟨.gives s1 events a, fun k acc => (here k acc).1, fun k => (here k []).2⟩

/-- The control that names a held value. -/
def heldMark (h : Held) : Control P := .endExecution "" [] h

/-- The control that names a place. -/
def placeMark (p : Place) : Control P := .endExecution "" [] (.ref p)

theorem heldMark_names (a b : Held) (h : heldMark (P := P) a = heldMark b) : a = b := by
  simp only [heldMark, Control.endExecution.injEq, true_and, and_true] at h
  exact h

theorem placeMark_names (a b : Place) (h : placeMark (P := P) a = placeMark b) : a = b := by
  simp only [placeMark, Control.endExecution.injEq, true_and, Held.ref.injEq, and_true] at h
  exact h

/-! ## The walks of a source's rows -/

/-- An expression that enters no function makes the accesses of its operands,
and the writes of an exchange. -/
theorem related_expr {R : Row P → Row P → Prop} (rel : OperandRelation R)
    (write : ∀ p v {x y : Row P}, R x y → R (.write p v x) (.write p v y)) (prm : RowParams) (src : Source)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (e : Tree) (k l : Held → Row P)
    (hk : ∀ h, R (k h) (l h)) :
    R (withExpr prm src act scope fuel e k) (withExpr prm src act scope fuel e l) := by
  have result : ∀ x, R (fromResult x k) (fromResult x l) := by
    intro x
    cases x with
    | ok v => exact hk (.owned v)
    | error why => exact rel.outside why
  simp only [withExpr]
  repeat' first
    | exact rel.outside _
    | exact hk _
    | exact (rel.operands prm src act scope fuel).1 _ _ _ hk
    | exact result _
    | exact rel.read _ fun _ => rel.read _ fun _ => write _ _ (write _ _ (hk _))
    | (apply rel.atoms; intro)
    | split

section Source

variable (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)

theorem ends_atom (a : Tree) : Ends (P := P) r (withAtom prm src act scope fuel a) :=
  ends_of_upTo heldMark_names fun k =>
    (UpTo.operands.operands prm src act scope fuel).1 a k (fun h => .finish (heldMark h)) fun h => UpTo.here h

theorem ends_place (p : Tree) : Ends (P := P) r (withPlace prm src act scope fuel p) :=
  ends_of_upTo placeMark_names fun k =>
    (UpTo.operands.operands prm src act scope fuel).2.1 p k (fun h => .finish (placeMark h)) fun h => UpTo.here h

theorem ends_expr (e : Tree) : Ends (P := P) r (withExpr prm src act scope fuel e) :=
  ends_of_upTo heldMark_names fun k =>
    related_expr UpTo.operands (fun p v _ _ rest => UpTo.write p v rest) prm src act scope fuel e k
      (fun h => .finish (heldMark h)) fun h => UpTo.here h

end Source

/-! ## The guard of an atomic statement -/

/-- How a guard's test comes to its end: the control its row ends in, or why
it is not defined. The reads are those of `evalTest`. -/
def guardEnd (holding : List ObjId) : Row Bool → Store → Except String (Control Bool)
  | .read p k, s =>
    match p.root, ({ kind := .read, place := p } : Access).defined s holding, s.get? p with
    | .word _, _, _ => .error "a guard's test reads a one-word cell at the point"
    | _, true, some h => guardEnd holding (k h) s
    | _, _, _ => .error "a guard reads a place that does not exist, holds no value or does not admit it"
  | .outside why, _ => .error why
  | .finish c, _ => .ok c
  | _, _ => .error "a guard that writes, consumes or claims"

/-- `UpTo` for a guard's test, which leaves the store as it was. -/
def TestUpTo (holding : List ObjId) (k : α → Row Bool) (mark : α → Control Bool) (x y : Row Bool) : Prop :=
  ∀ s acc,
    (∃ why, evalTest holding (rowTest x) s acc = .error why ∧ guardEnd holding y s = .error why) ∨
    ∃ acc' a, evalTest holding (rowTest x) s acc = evalTest holding (rowTest (k a)) s acc' ∧
      guardEnd holding y s = .ok (mark a)

section Guards

variable {holding : List ObjId} {k : α → Row Bool} {mark : α → Control Bool}

theorem TestUpTo.here (a : α) : TestUpTo holding k mark (k a) (.finish (mark a)) := fun _ acc =>
  .inr ⟨acc, a, rfl, rfl⟩

theorem TestUpTo.refused {x y : Row Bool}
    (one : rowTest x = .outside "a guard that writes, consumes or claims")
    (two : ∀ s, guardEnd holding y s = .error "a guard that writes, consumes or claims") :
    TestUpTo holding k mark x y := fun s acc =>
  .inl ⟨_, by rw [one]; rfl, two s⟩

theorem TestUpTo.operands : OperandRelation (TestUpTo holding k mark) where
  outside := fun why _ _ => .inl ⟨why, rfl, rfl⟩
  read := by
    intro p f g rest s acc
    have reads : (∃ why, (∀ f : Held → Row Bool, ∀ acc, evalTest holding (rowTest (.read p f)) s acc = .error why) ∧
          ∀ g : Held → Row Bool, guardEnd holding (.read p g) s = .error why) ∨
        ∃ h, (∀ f : Held → Row Bool, ∀ acc, evalTest holding (rowTest (.read p f)) s acc =
            evalTest holding (rowTest (f h)) s (acc ++ [{ kind := .read, place := p }])) ∧
          ∀ g : Held → Row Bool, guardEnd holding (.read p g) s = guardEnd holding (g h) s := by
      cases hr : p.root with
      | word w =>
        refine .inl ⟨"a guard's test reads a one-word cell at the point", ?_, ?_⟩ <;> intros <;>
          simp only [rowTest, evalTest, guardEnd, hr]
      | _ =>
        cases hd : ({ kind := .read, place := p } : Access).defined s holding with
        | false =>
          refine .inl ⟨"a guard reads a place that does not exist, holds no value or does not admit it", ?_, ?_⟩ <;>
            intros <;> simp only [rowTest, evalTest, guardEnd, hr, hd]
        | true =>
          cases hg : s.get? p with
          | none =>
            refine .inl ⟨"a guard reads a place that does not exist, holds no value or does not admit it", ?_, ?_⟩ <;>
              intros <;> simp only [rowTest, evalTest, guardEnd, hr, hd, hg]
          | some h =>
            refine .inr ⟨h, ?_, ?_⟩ <;> intros <;> simp only [rowTest, evalTest, guardEnd, hr, hd, hg]
    rcases reads with ⟨why, one, two⟩ | ⟨h, one, two⟩
    · exact .inl ⟨why, one f acc, two g⟩
    · rcases rest h s (acc ++ [{ kind := .read, place := p }]) with ⟨why, x, y⟩ | ⟨acc', a, x, y⟩
      · exact .inl ⟨why, (one f acc).trans x, (two g).trans y⟩
      · exact .inr ⟨acc', a, (one f acc).trans x, (two g).trans y⟩
  consume := fun _ _ _ _ _ => TestUpTo.refused rfl fun _ => rfl

theorem testEnds_of_upTo {W : (α → Row Bool) → Row Bool} (names : ∀ a b, mark a = mark b → a = b)
    (same : ∀ k, TestUpTo holding k mark (W k) (W fun a => .finish (mark a))) (s : Store) :
    ∃ fin, TestWalks holding s W fin := by
  rcases same (fun _ => .outside "") s [] with ⟨why, _, two⟩ | ⟨_, a, _, two⟩
  · refine ⟨.stops why, fun k acc => ?_⟩
    rcases same k s acc with ⟨why', one, two'⟩ | ⟨_, _, _, two'⟩
    · rw [two] at two'
      cases two'
      exact one
    · rw [two] at two'
      cases two'
  · refine ⟨.gives s [] a, rfl, fun k acc => ?_⟩
    rcases same k s acc with ⟨why', _, two'⟩ | ⟨acc', b, one, two'⟩
    · rw [two] at two'
      cases two'
    · rw [two] at two'
      cases names _ _ (Except.ok.inj two')
      exact ⟨acc', one⟩

theorem ends_guard (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)
    (g : Tree) (s : Store) : ∃ fin, TestWalks holding s (withExpr prm src act scope fuel g) fin :=
  testEnds_of_upTo heldMark_names (fun k =>
    related_expr TestUpTo.operands (fun _ _ _ _ _ => TestUpTo.refused rfl fun _ => rfl) prm src act scope fuel g k
      (fun h => .finish (heldMark h)) fun h => TestUpTo.here h) s

end Guards

end FormsProof

end Kernel
