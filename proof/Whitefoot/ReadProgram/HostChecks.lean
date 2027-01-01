module

public import Whitefoot.ReadProgram.DeclarationChecks
public import Whitefoot.ReadProgram.HostEntries
public import Whitefoot.BodyPositions

/-!
# The operands of a host call, as its row takes them

The trusted base reads the operands of a host call in the store its row left
(`Reader.hostArguments`). An operand that is read gives the same value there.
One that is moved does not, nor does one whose place was chosen by a value a
later operand took. A move takes a value of no copy type [OWN-16], and the host
functions that take one close it and promise nothing of it. A program whose
host call is of neither form gets no verdict.
-/

@[expose] public section

namespace Kernel.ReadProgram

/-- The place an atom moves out of. -/
def movedPlace? (a : Tree) : Option Tree :=
  match a.kids with
  | [.leaf _, p] => some p
  | _ => none

mutual
/-- Whether every node of a tree, itself among them, passes a test. -/
def everyNode (test : Tree → Bool) : Tree → Bool
  | .leaf t => test (.leaf t)
  | .node p ks => test (.node p ks) && everyNodes test ks

def everyNodes (test : Tree → Bool) : List Tree → Bool
  | [] => true
  | k :: ks => everyNode test k && everyNodes test ks
end

def isWord : Tree → Bool
  | .leaf _ => true
  | _ => false

/-- The atom a place step or a range tail writes, its second part, is no move. -/
def offsetRead : Tree → Bool
  | .node p (o :: a :: _) => !(isWord o || p == "range_tail") || (movedPlace? a).isNone
  | _ => true

/-- The evaluation of the atom takes no value. -/
def readAtom (a : Tree) : Bool := (movedPlace? a).isNone && everyNode offsetRead a

/-- A step to a field. -/
def fieldStep (s : Tree) : Bool :=
  match s.kids with
  | [.leaf _, .leaf _] | [.leaf _, .leaf _, .leaf _, .leaf _] => true
  | _ => false

/-- The binding, as the scope names it, a place starts from, with its steps. -/
def startOf? (scope : List (String × String)) (p : Tree) : Option (String × List Tree) :=
  match p.kids with
  | .node "pbase" [.leaf x] :: steps => (scope.lookup x.text).map (·, steps)
  | _ => none

/-- The steps read no more than one reference, before any field. -/
def chosenSteps : List Tree → Bool
  | [] => true
  | s :: more => (isReferentStep s || fieldStep s) && more.all fieldStep

/-- The binding an operand is chosen by alone: a reference variable, or a
borrow of fields of a binding or of what a reference variable names. -/
def chosenBy? (prm : RowParams) (src : Source) (scope : List (String × String)) (a : Tree) : Option String :=
  match a.kids with
  | [.node "borrow_expr" [_, p]] =>
    if (runBorrow? p).isNone && (entriesBorrow? (prm.key src) p).isNone && (measured? prm src p).isNone &&
        (descriptorBorrow? (prm.storage src) p).isNone then
      match startOf? scope p with
      | some (r, steps) => if chosenSteps steps then some r else none
      | none => none
    else none
  | [p] =>
    if (measured? prm src p).isNone then
      match startOf? scope p with
      | some (r, []) => some r
      | _ => none
    else none
  | _ => none

/-- The binding an operand moves, or moves a field of. -/
def takenFrom? (scope : List (String × String)) (a : Tree) : Option String :=
  match a.kids with
  | [.leaf _, p] =>
    match startOf? scope p with
    | some (r, steps) => if steps.all fieldStep then some r else none
    | none => none
  | _ => none

/-- Either the operands of a host call are all read, or the host promises
nothing of them and each reference is chosen by a binding no operand takes. -/
def hostOperandsFit {σ : StateSetting} (prm : RowParams) (src : Source) (scope : List (String × String))
    (sig : EntrySig σ) (as : List Tree) : Bool :=
  as.all readAtom ||
    (sig.contract.ensures.isEmpty && as.all (fun a => readAtom a || (takenFrom? scope a).isSome) &&
      (sig.params.zip as).all fun (q, a) => !q.2.2 ||
        (chosenBy? prm src scope a).any fun r => as.all fun b => readAtom b || takenFrom? scope b != some r)

def isHost (t : CallTarget) : Bool :=
  match t.kind with
  | .host .. => true
  | _ => false

/-- The phases at which the rows of a statement differ in the expression they
evaluate first (`MemberEntry.expressionAt`). -/
def rowPhases (pi : PosInfo) : List Nat :=
  0 :: 1 :: (List.range (2 * (pi.stmt.kids.filter (·.prod == "expr")).length)).map (20 + ·)

/-- The statements the rows at a position are of: the one written there, and
the one after it took a part. -/
def rowStatements (pi : PosInfo) : List Tree :=
  pi.stmt :: ((partMove? pi.scope pi.stmt).map (·.stmt)).toList

/-- Each host call of a statement has operands the reader finds again. One that
updates a place reads it before its other operands, so the host promises
nothing and writes nothing else. -/
def Parallel.hostCallsAt (r : Parallel) (f : SourceFn) (pos : SPos) : Bool :=
  let prm := r.code.base.params
  let src := r.code.base.source
  (posInfo f pos).all fun pi =>
    ((rowPhases pi).all fun phase =>
      (MemberEntry.expressionAt prm src f { fn := f.name, pos, phase }).all fun (e, scope, _) =>
        (instanceOf? prm src f.name none e).all fun (t, as) => !isHost t ||
          (declarationOf? r.built r.outer r.input.chapterSetting some t.name).all fun d =>
            hostOperandsFit prm src scope d.1 as) &&
      (rowStatements pi).all fun s => (targetUpdateOf? prm src f.name s).all fun u => !isHost u.target ||
        (declarationOf? r.built r.outer r.input.chapterSetting some u.target.name).all fun d =>
          d.1.contract.ensures.isEmpty && (r.input.chapterSetting.rowWrites d.1.fn).isEmpty

def Parallel.hostCallsFit (r : Parallel) : Bool :=
  r.code.base.source.fns.all fun f => (bodyPositions f.body).all (r.hostCallsAt f)

end Kernel.ReadProgram
