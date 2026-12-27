import Whitefoot.ConcurrencyProof.CalleeAccumulates
import Whitefoot.ArrayRows
import Whitefoot.DescribeProof.Expressions.Atoms

/-! # The two selections of an accumulated place

The old operand reads the reference and offset bindings, then the cell.
The target selects again after the right side. The two selections have
different recursion bounds. With the same values of the bindings, both
reach the same place and record the same selecting reads in the same order.
These are row lemmas for the comparison of member runs. -/

namespace Kernel.Varied

variable {Q : Type}

/-- The initial reads of a row, up to the row that uses their values. -/
inductive ReadsTo : List (Place × Held) → Row Q → Row Q → Prop where
  | done (row : Row Q) : ReadsTo [] row row
  | read {p : Place} {h : Held} {k : Held → Row Q} {xs : List (Place × Held)} {tail : Row Q} :
    ReadsTo xs (k h) tail → ReadsTo ((p, h) :: xs) (.read p k) tail

variable {xs : List (Place × Held)} {row tail : Row Q}

/-- Moving the row into a member moves each binding it reads.
A reference read from storage already names its actual target. -/
theorem ReadsTo.member {row tail : Row SourcePt} (w : MemberAt) (a : ActId) (h : ReadsTo xs row tail) :
    ReadsTo (xs.map fun x => (w.place a x.1, x.2)) (w.row a row) (w.row a tail) := by
  induction h with
  | done => exact .done _
  | read _ ih => exact .read ih

/-- Execute just the selecting reads, keeping their events. -/
theorem ReadsTo.run (h : ReadsTo xs row tail) (r : StrandReach) (s : Store)
    (known : ∀ x ∈ xs, let q := x.1.redirectBy r.redirect
      ({ kind := .read, place := q } : Access).defined s r.holding = true ∧ s.get? q = some x.2)
    (acc : List RowEvent) :
    execRow r row s acc = execRow r tail s (acc ++ xs.map fun x =>
      .access { kind := .read, place := x.1.redirectBy r.redirect } none) := by
  induction h generalizing acc with
  | done => simp
  | @read p v k rest last _ ih =>
    obtain ⟨ok, val⟩ := known (p, v) List.mem_cons_self
    dsimp only at ok val
    rw [execRow]
    simp only [ok, val, List.map_cons]
    rw [ih (fun x hx => known x (List.mem_cons_of_mem _ hx)), List.append_assoc, List.singleton_append]

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
  {p q : Place} {steps : List Tree}

/-- Each suffix takes one unit of fuel. Three more suffice for a final
offset that is a bare binding. -/
def Selects (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (p : Place) (steps : List Tree) (xs : List (Place × Held)) (q : Place) : Prop :=
  ∀ (n : Nat), steps.length + 3 ≤ n → ∀ {P : Type} (k : Place → Row P),
    ReadsTo xs (withSteps prm src act scope n p steps k) (k q)

theorem Selects.here : Selects prm src act scope p [] [] p := by
  intro n large P k
  cases n with
  | zero => simp at large
  | succ => rw [withSteps]; exact .done _

theorem Selects.field {step : Tree} {dot name : Tok} {i : Nat}
    (form : step.kids = [.leaf dot, .leaf name]) (index : prm.step src step = some i)
    (rest : Selects prm src act scope { p with path := p.path ++ [i] } steps xs q) :
    Selects prm src act scope p (step :: steps) xs q := by
  intro n large P k
  simp only [List.length_cons] at large
  cases n with
  | zero => omega
  | succ n =>
    rw [withSteps]
    simp only [form, index]
    exact rest n (by omega) k

theorem Selects.deref {step : Tree} {star : Tok} {target : Place} {ks : List Place}
    (form : step.kids = [.leaf star]) (rest : Selects prm src act scope target steps xs q) :
    Selects prm src act scope p (step :: steps) ((p, .ref target ks) :: xs) q := by
  intro n large P k
  simp only [List.length_cons] at large
  cases n with
  | zero => omega
  | succ n =>
    rw [withSteps]
    simp only [form]
    exact .read (rest n (by omega) k)

/-- A literal or a binding, at the instant of selection. -/
def OffsetReads (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (atom : Tree) (ys : List (Place × Held)) (i : Int) : Prop :=
  ∀ n : Nat, 3 ≤ n → ∀ {P : Type} (k : Held → Row P),
    ReadsTo ys (withAtom prm src act scope n atom k) (k (.owned (.int 64 false i)))

theorem OffsetReads.binding {t : Tok} {r : String} {i : Int} (found : scope.lookup t.text = some r) :
    OffsetReads prm src act scope (named t) [(.binding act r, .owned (.int 64 false i))] i := by
  intro n large P k
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [withAtom_named m found]
  exact .read (.done _)

theorem OffsetReads.literal {t : Tok} {i : Int} (val : literalValue t = .ok (.int 64 false i)) :
    OffsetReads prm src act scope (.node "atom" [.leaf t]) [] i := by
  intro n large P k
  cases n with
  | zero => omega
  | succ =>
    rw [withAtom]
    simp only [Tree.kids, val]
    exact .done _

theorem ReadsTo.thenRows {ys : List (Place × Held)} {last : Row Q}
    (first : ReadsTo xs row tail) (next : ReadsTo ys tail last) : ReadsTo (xs ++ ys) row last := by
  induction first with
  | done => exact next
  | read _ ih => exact .read (ih next)

theorem Selects.element {step atom : Tree} {l r : Tok} {ys : List (Place × Held)} {i : Int}
    (form : step.kids = [.leaf l, atom, .leaf r]) (index : prm.subscript src step = some directSubscript)
    (offset : OffsetReads prm src act scope atom ys i)
    (rest : Selects prm src act scope { p with path := p.path ++ Layout.slotPath i.toNat } steps xs q) :
    Selects prm src act scope p (step :: steps) (ys ++ xs) q := by
  intro n large P k
  simp only [List.length_cons] at large
  cases n with
  | zero => omega
  | succ n =>
    rw [withSteps]
    simp only [form]
    have single : hasNode [.leaf r] "range_tail" = false := by rfl
    simp only [single, Bool.false_eq_true, ↓reduceIte]
    refine (offset n (by omega) _).thenRows ?_
    simp only [index]
    exact rest n (by omega) k

/-- Both selections use the same steps and the same sequence of values.
The write continuation may be the displacement of the old value or a mark. -/
theorem Selects.both {t : Tok} {r : String} {n : Nat}
    (found : scope.lookup t.text = some r)
    (plain : measured? prm src (.node "place" (.node "pbase" [.leaf t] :: steps)) = none)
    (path : Selects prm src act scope (.binding act r) steps xs q)
    (large : steps.length + 5 ≤ n) :
    let dest := Tree.node "place" (.node "pbase" [.leaf t] :: steps)
    (∀ read : Held → Row Q, ReadsTo xs (withAtom prm src act scope n (.node "atom" [dest]) read) (.read q read)) ∧
    ∀ write : Place → Row Q, ReadsTo xs (withPlace prm src act scope n dest write) (write q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  dsimp only
  constructor
  · intro read
    rw [DescribeProof.withAtom_place rfl plain, withPlace]
    simp only [Tree.kids, found]
    exact path m (by omega) _
  · intro write
    rw [withPlace]
    simp only [Tree.kids, found]
    exact path (m + 1) (by omega) _

variable {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {info : PosLookup}
  {mk : SourcePt → List Passed → Q} {t : Tok} {r : String} {e : Tree}

/-- The old value may be on either side. The continuation after the
operation selects the very same destination, with no write in either
selection. The operand's own accesses are judged separately. -/
theorem Selects.assignment {op : String} {operand : Tree} {left : Bool}
    (prod : pi.stmt.prod = "set_stmt")
    (place : pi.stmt.kids.find? (·.prod == "place") =
      some (.node "place" (.node "pbase" [.leaf t] :: steps)))
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some e) (first : pt.phase = 0)
    (found : pi.scope.lookup t.text = some r)
    (plain : measured? prm src (.node "place" (.node "pbase" [.leaf t] :: steps)) = none)
    (path : Selects prm src act pi.scope (.binding act r) steps xs q)
    (large : steps.length + 5 ≤ pi.fuel)
    (binary : let old := Tree.node "atom" [.node "place" (.node "pbase" [.leaf t] :: steps)]
      binaryRow? prm src e = some (op, if left then old else operand, if left then operand else old)) :
    let source := stmtRow mk prm src info pt act f pi
    let arg := withAtom (Q := Q) prm src act pi.scope pi.fuel operand
    ∃ finish : Held → Row Q,
      (∀ v, ReadsTo xs (finish v) (assignedAt prm src info mk pt act f pi v q)) ∧
      if left then
        ReadsTo xs source (.read q fun o => arg (operated true (prm.operation op []) finish o))
      else
        ∃ take : Held → Row Q, source = arg take ∧ ∀ v,
          ReadsTo xs (take v) (.read q fun o => operated false (prm.operation op []) finish o v) := by
  dsimp only at binary ⊢
  obtain ⟨call, object, inst, runs⟩ :=
    binaryRow_some (Q := Q) (act := act) (scope := pi.scope) (caller := pt.fn) binary
  let dest := Tree.node "place" (.node "pbase" [.leaf t] :: steps)
  let finish := fun v => withPlace prm src act pi.scope pi.fuel dest (assignedAt prm src info mk pt act f pi v)
  obtain ⟨reads, writes⟩ := Selects.both (Q := Q) found plain path large
  refine ⟨finish, fun v => writes (assignedAt prm src info mk pt act f pi v), ?_⟩
  rw [set_selected prod place expr first call object inst, runs]
  cases left with
  | true =>
    exact reads (fun o => withAtom prm src act pi.scope pi.fuel operand
      (operated true (prm.operation op []) finish o))
  | false =>
    exact ⟨_, rfl, fun v => reads (fun o => operated false (prm.operation op []) finish o v)⟩

/-- A constant mark selects only the destination. In the member's
marking code there is no read or release of a displaced value. -/
theorem Selects.mark {v : Owned}
    (prod : pi.stmt.prod = "set_stmt")
    (place : pi.stmt.kids.find? (·.prod == "place") =
      some (.node "place" (.node "pbase" [.leaf t] :: steps)))
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some e) (first : pt.phase = 0)
    (found : pi.scope.lookup t.text = some r)
    (path : Selects prm src act pi.scope (.binding act r) steps xs q)
    (large : steps.length + 4 ≤ pi.fuel) (value : constant? prm src e = some v)
    (vacant : prm.displaced src pt act = some .vacant) :
    ReadsTo xs (stmtRow mk prm src info pt act f pi)
      (.write q (.owned v) (edge mk prm info f act pt.pos pt.phase [] pi.next [])) := by
  obtain ⟨call, object, inst, runs⟩ :=
    constant_some (Q := Q) (act := act) (scope := pi.scope) (caller := pt.fn) value
  rw [set_selected prod place expr first call object inst]
  obtain ⟨n, fuel⟩ : ∃ n, pi.fuel = n + 1 := ⟨pi.fuel - 1, by omega⟩
  rw [fuel, runs, withPlace]
  simp only [Tree.kids, found]
  have selected := path n (by omega) (assignedAt prm src info mk pt act f pi (.owned v))
  simpa only [assignedAt, vacant] using selected

end Kernel.Varied
