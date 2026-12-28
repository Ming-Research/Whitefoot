import Whitefoot.DescribeProof.Forms.ArgumentPrefix
import Whitefoot.DescribeProof.RowCalls

/-!
# The arguments a source statement evaluates (#2122)

The operands a row evaluates before a call, a start or an update enters its
callee, read from the source at the row's point. They identify the argument
walk even where a borrow adds no access to the prefix.
-/

namespace Kernel

open DescribeProof FormsProof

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
first row `listedExpr` is absent, and on the second it reads the held names. -/
def ArgumentPhase (R : Reader) (src : SourceProgram) (fn : SourceFn) (pt : SourcePt)
    (tree : Tree) (entry : Store) (args : List Tree) (u : Store) (acc : List RowEvent) : Prop :=
  ∃ pi, posInfo fn pt.pos = some pi ∧
    match listStage? (R.params src) (R.source src) pt.fn pi.stmt pt.phase with
    | none => (pt.phase = 0 ∨ pt.phase = afterPartMove) ∧
        ArgumentSource R src fn pt.fn tree entry args u acc
    | some (es, i, second) => u = entry ∧ acc = [] ∧ ∃ e,
        listedExpr pi.scope es i second = some e ∧
        ArgumentCall (R.params src) (R.stateParams src) (R.source src) pt.fn e args

end Kernel
