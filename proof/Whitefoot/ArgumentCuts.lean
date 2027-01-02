module

public import Whitefoot.RowPrefix
public import Whitefoot.RowExpressions
public import Whitefoot.StateRows
public import Whitefoot.Safety

/-!
# Where a row stands among a call's arguments

A row evaluates its arguments one after another. `ArgumentPhase` says which
source arguments the row of a point evaluates and where they begin.
`ArgumentCut` is a cut between two of them, with exactly the store and the
records the completed ones gave. A borrow makes no access, so the records
alone do not tell such cuts apart.
-/

@[expose] public section


namespace Kernel

/-- How a walk ends: it gives a value, with the store and the events by then,
or the row stops in it. -/
inductive WalkEnd (α : Type) where
  | gives (store : Store) (events : List RowEvent) (x : α)
  | stops (why : String)

/-- A part `W` of a row, which goes on with the value it finds, ends as `e`
says from the store `s`, whatever the row does after it. -/
def Walks {α Q : Type} (r : StrandReach) (s : Store) (W : (α → Row Q) → Row Q) : WalkEnd α → Prop
  | .gives s' events x => ∀ k acc, execRow r (W k) s acc = execRow r (k x) s' (acc ++ events)
  | .stops why => ∀ k acc, execRow r (W k) s acc = .stuck why

namespace FormsProof

variable {P : Type}

abbrev ArgumentTail (k : List Held → Row P) (h : Held) :=
  fun rest => k (h :: rest)

/-- A cut after some initial arguments, retaining their values in the
continuation. The initial list and continuation stay fixed: they are the
walk the cut is of, which `ArgumentCut.prefix` places in the actual row. -/
inductive ArgumentCut (r : StrandReach) (prm : RowParams) (src : Source) (act : ActId)
    (names : List (String × String)) (fuel : Nat) (args : List Tree)
    (k : List Held → Row P) (u : Store) (acc : List RowEvent) :
    List Tree → (List Held → Row P) → Store → List RowEvent → Prop where
  | first : ArgumentCut r prm src act names fuel args k u acc args k u acc
  | next {a rest fin t evs t' more h} :
      ArgumentCut r prm src act names fuel args k u acc (a :: rest) fin t evs →
      Walks (Q := P) r t (withAtom prm src act names fuel a) (.gives t' more h) →
      ArgumentCut r prm src act names fuel args k u acc rest (ArgumentTail fin h) t' (evs ++ more)

end FormsProof

open DescribeProof

/-- Both named and positional calls evaluate a list of atoms. A named
call pairs the values with parameter names only in its continuation. -/
inductive ArgumentCall {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ)
    (src : Source) (caller : String) (e : Tree) : List Tree → Prop
  | body {g args} (called : callOf prm src e = some (g, args)) :
      ArgumentCall prm sp src caller e (args.map (·.2))
  | target {t args} (ordinary : callOf prm src e = none)
      (called : instanceOf? prm src caller none e = some (t, args)) :
      ArgumentCall prm sp src caller e args
  | operation {ck row dc} (kids : e.kids = [.node "call" ck])
      (resolved : resolveCall prm src (.node "call" ck) = .operation row)
      (declared : declaredCall? prm sp src caller e = some dc)
      (applies : dc.applies = some (rowKeyOf row (callTargs ck))) :
      ArgumentCall prm sp src caller e ((callArgs ck).map (·.2))

/-- Arguments of the source statement at a non-list point. Updates
begin after the target. The other walks start with no records. -/
inductive ArgumentSource (R : Reader) (src : SourceProgram) (fn : SourceFn) (caller : String)
    (tree : Tree) (entry : Store) : List Tree → Store → List RowEvent → Prop
  | call {e args} (site : RowCall tree e)
      (called : ArgumentCall (R.params src) (R.stateParams src) (R.source src) caller e args) :
      ArgumentSource R src fn caller tree entry args entry []
  | start {e g args} (site : RowStart tree e)
      (started : spawnOf (R.params src) (R.source src) e = some (g, args)) :
      ArgumentSource R src fn caller tree entry (args.map (·.2)) entry []
  | startTarget {e t args} (site : RowStart tree e)
      (started : instanceOf? (R.params src) (R.source src) caller (some "spawn") e = some (t, args)) :
      ArgumentSource R src fn caller tree entry args entry []
  | tail {e args} (site : RowCall tree e) (kind : tree.prod = "return_stmt")
      (called : tailArgs (R.params src) (R.source src) fn e = some args) :
      ArgumentSource R src fn caller tree entry args entry []
  | update {u t acc} (kind : tree.prod = "set_stmt")
      (updated : updateOf (R.params src) (R.source src) tree = some u) :
      ArgumentSource R src fn caller tree entry (u.rest.map (·.2)) t acc
  | targetUpdate {u t acc} (kind : tree.prod = "set_stmt")
      (updated : targetUpdateOf? (R.params src) (R.source src) caller tree = some u) :
      ArgumentSource R src fn caller tree entry u.rest t acc

/-- A list stage evaluates only its selected expression. On a part move's
first row `listedExpr` is absent, and on the second it reads the held names. A
self-tail call in a function that starts a call as a whole statement evaluates
its arguments at phase 16, after the join of its first row, and no other
statement comes to that phase (`stmtRow`) [FN-10, WAIT-3]. -/
def ArgumentPhase (R : Reader) (src : SourceProgram) (fn : SourceFn) (pt : SourcePt)
    (tree : Tree) (entry : Store) (args : List Tree) (u : Store) (acc : List RowEvent) : Prop :=
  ∃ pi, posInfo fn pt.pos = some pi ∧
    match listStage? (R.params src) (R.source src) pt.fn pi.stmt pt.phase with
    | none => (pt.phase = 0 ∨ pt.phase = afterPartMove ∨ pt.phase = 16) ∧
        ArgumentSource R src fn pt.fn tree entry args u acc
    | some (es, i, second) => u = entry ∧ acc = [] ∧ ∃ e,
        listedExpr pi.scope es i second = some e ∧
        ArgumentCall (R.params src) (R.stateParams src) (R.source src) pt.fn e args

/-- The statement whose operands the first of two rows holds: the source
statement at phase 0, or the return of one item of a result list. -/
def HeldStatement (prm : RowParams) (src : Source) (pt : SourcePt) (pi : PosInfo) (stmt : Tree) : Prop :=
  match listStage? prm src pt.fn pi.stmt pt.phase with
  | none => pt.phase = 0 ∧ stmt = pi.stmt
  | some (es, i, second) => second = false ∧ ∃ e, es[i]? = some e ∧ stmt = .node "return_stmt" [e]

/-- A saving row keeps the original statement for operand typing and
uses its active result ordinal for the physical bindings. -/
def heldIndex (prm : RowParams) (src : Source) (pt : SourcePt) (pi : PosInfo) : Option Nat :=
  (listStage? prm src pt.fn pi.stmt pt.phase).map fun data => data.2.1

end Kernel
