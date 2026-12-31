module

public import Whitefoot.Objects

/-!
# How far execution of a row has come (parts L4 and L8)

`execRow` gives what a row comes to. Where a row stops it gives the reason
alone, so equal results say nothing of what a stopped row did before.
`RowPrefix` says what execution did on the way: from a row and a store it came
to stand before a remainder of the row, with a store and records. Both what
chapter 7 says of a row's accesses (`OwnProofs/`) and what the symbolic acts
are said of (`RowActsStatements.lean`) read it. `Machine.afterRow` is the
machine with a whole row's events made.
-/

@[expose] public section


namespace Kernel

/-- The machine just after a row of strand `s` made its events, before its
control, without any window boundary or waiting holders. -/
def Machine.afterRow {P : Type} (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    Machine P :=
  (({ m with store } : Machine P).emit s (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)

/-- One successful instruction of `execRow`, including its continuation
and all the records it appends. The two outcomes of a claim both read the
old value and record the access. -/
inductive RowAdvance {P : Type} (r : StrandReach) :
    Row P → Store → Access → List RowEvent → Row P → Store → Prop where
  | read {p : Place} {k : Held → Row P} {s : Store} {a : Access} {v : Held}
      (ha : a = ({ kind := .read, place := p.redirectBy r.redirect } : Access))
      (hd : a.defined s r.holding = true) (hg : s.get? a.place = some v) :
      RowAdvance r (.read p k) s a [.access a none] (k v) s
  | consume {p : Place} {k : Held → Row P} {mark : Bool} {s : Store} {a : Access} {v : Held} {t : Store}
      (ha : a = ({ kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } : Access))
      (hd : a.defined s r.writeHolding = true) (hg : s.get? a.place = some v)
      (hp : s.put a.place none = some t) :
      RowAdvance r (.consume p k mark) s a [.access a (if mark then some v else none)] (k v) t
  | write {p : Place} {v : Held} {next : Row P} {s : Store} {a : Access} {t : Store}
      (ha : a = ({ kind := .write, place := p.redirectBy r.redirect } : Access))
      (hd : a.defined s r.writeHolding = true) (hp : s.put a.place (some v) = some t) :
      RowAdvance r (.write p v next) s a (RowEvent.ofWrite a a.place v) next t
  | claim {p : Place} {u : Held → Option Held} {k : Held → Row P} {s : Store} {a : Access}
      {old : Held} {value : Option Held} {t : Store}
      (ha : a = ({ kind := .write, place := p.redirectBy r.redirect, claim := true } : Access))
      (hd : a.defined s r.writeHolding = true) (hg : s.get? a.place = some old)
      (hu : u old = value)
      (hp : (match value with | none => some s | some v => s.put a.place (some v)) = some t) :
      RowAdvance r (.claim p u k) s a [.access a value] (k old) t

theorem RowAdvance.read_store {P : Type} {reach : StrandReach} {row next : Row P}
    {s u : Store} {a : Access} {added : List RowEvent} (step : RowAdvance reach row s a added next u)
    (kind : a.kind = .read) : u = s := by
  cases step <;> try rfl
  all_goals simp_all

/-- Execution from the original instruction and store, ending immediately
before `row`, with precisely the records so far. -/
inductive RowPrefix {P : Type} (r : StrandReach) (start : Row P) (initial : Store) :
    Row P → Store → List RowEvent → Prop where
  | entry : RowPrefix r start initial start initial []
  | step {row s acc a added next t} :
      RowPrefix r start initial row s acc → RowAdvance r row s a added next t →
      RowPrefix r start initial next t (acc ++ added)

/-- Execution of the row `start` from the store `initial`, with the records
`acc` made so far, makes a write or a consumption at the place `p` next. A
claim is a write [EXEC-3]. -/
def RowWrites {P : Type} (r : StrandReach) (start : Row P) (initial : Store) (acc : List RowEvent) (p : Place) : Prop :=
  ∃ row s a added next t, RowPrefix r start initial row s acc ∧ RowAdvance r row s a added next t ∧
    a.kind ≠ .read ∧ a.place = p

end Kernel
