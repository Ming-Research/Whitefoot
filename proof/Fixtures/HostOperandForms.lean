import Fixtures.ProgramFilesDefs
import Fixtures.ProgramBodiesDefs
import Whitefoot.SafetyProof.HostAgree

/-! # The operands the reader's check of a host call admits [OWN-16, GRAM-13] -/

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

/-- A close of what a function was passed, and a reading of the clock that replaces
itself. -/
def hostForms := files "fn close(desk: &std::io::HandleFactory, held: std::fs::ReadFile) -> result: Result<unit, std::io::IoError> writes(desk) waits {
  return std::fs::close_read(factory: desk, file: move held);
}

fn main(clock: &std::time::Clock) -> result: std::time::Instant writes(clock) {
  let t = std::time::now(clock: clock);
  set t = std::time::instant_after(instant: t, nanoseconds: 5_u64);
  return t;
}
"

#guard [readBytes, closeFile, libraryOnly, hostForms].all fun p =>
  functionChecks (R p) p && (project (inputs p none 64) p).hostCallsFit

/-- What the check says of the first operands of each host call, as `change`
makes them, with the declaration it finds. -/
def operandsFit (p : SourceProgram)
    (change : ∀ {σ : StateSetting}, EntrySig σ → List Tree → EntrySig σ × List Tree) : List Bool :=
  let r := project (inputs p none 64) p
  let prm := r.code.base.params
  let src := r.code.base.source
  src.fns.flatMap fun f => (bodyPositions f.body).filterMap fun pos => do
    let (e, scope, _) ← MemberEntry.expressionAt prm src f { fn := f.name, pos }
    let (t, as) ← instanceOf? prm src f.name none e
    guard (isHost t)
    let (sig, _, _) ← declarationOf? r.built r.outer r.input.chapterSetting some t.name
    let (sig, as) := change sig as
    return hostOperandsFit prm src scope sig as

def atomOf (ks : List Tree) : Tree := .node "atom" ks
def placeOf (x : String) (steps : List Tree) : Tree := .node "place" (.node "pbase" [wordLeaf x] :: steps)
def borrowOf (p : Tree) : Tree := atomOf [.node "borrow_expr" [wordLeaf "&", p]]
def referent : Tree := .node "psuffix" [wordLeaf "^"]
def offset (a : Tree) : Tree := .node "psuffix" [wordLeaf "[", a, wordLeaf "]"]

#guard operandsFit closeFile (fun s as => (s, as)) == [true]
#guard operandsFit readBytes (fun s as => (s, as)) == [true]
-- A borrow of what the reference names is chosen by the reference alone.
#guard operandsFit closeFile (fun s as => (s, as.set 0 (borrowOf (placeOf "factory" [referent])))) == [true]
-- One chosen by the binding the other operand takes.
#guard operandsFit closeFile (fun s as => (s, as.set 0 (borrowOf (placeOf "file" [])))) == [false]
-- One whose offset is read beside an operand that takes a value.
#guard operandsFit closeFile (fun s as =>
  (s, as.set 0 (borrowOf (placeOf "factory" [offset (atomOf [placeOf "file" []])])))) == [false]
-- An operand that takes a value beside a postcondition.
#guard operandsFit closeFile (fun s as =>
  ({ s with contract := { s.contract with ensures := [⟨none, .rel (.cmp .eq (.lit 64 false 0) (.lit 64 false 0))⟩] } },
    as)) == [false]
-- A bound of a read that is taken, whole or as an offset.
#guard operandsFit readBytes (fun s as => (s, as.set 3 (atomOf [wordLeaf "move", placeOf "file" []]))) == [false]
#guard operandsFit readBytes (fun s as => (s, as.set 3 (atomOf [placeOf "file" [offset
  (atomOf [wordLeaf "move", placeOf "file" []])]]))) == [false]

/-- The factory is an element, named by an offset, beside a file that is moved.
The call is legal and the reader has no answer for it, while every part of the
program is read. -/
def elementBeside := files "fn main(pool: &Array<std::io::HandleFactory, 2>, i: u64, held: std::fs::ReadFile) -> result: Result<unit, std::io::IoError> writes(pool[i]) waits contract {
  requires i < 2_u64;
} {
  return std::fs::close_read(factory: &pool^[i], file: move held);
}
"

#guard !(R elementBeside).readable elementBeside
#guard (let r := readParallel (inputs elementBeside none 64) elementBeside
  r.toOption.any fun r => r.unread.isEmpty && !r.hostCallsFit)

/-- A bound that adds to its result is no bound the check reads. -/
def sumBound {σ : StateSetting} (s : EntrySig σ) : Ensures :=
  ⟨none, .rel (.cmp .le (.add (.name s.contract.result) (.lit 64 false 1)) (.lit 64 false 9))⟩

#guard (let r := project (inputs readBytes none 64) readBytes
  r.outer.calls.head?.bind fun c => do
    let t ← r.code.base.params.target c.caller c.offset
    let d ← declarationOf? r.built r.outer r.input.chapterSetting some t.name
    return (d.1.contract.ensures.all (boundClause d.1), boundClause d.1 (sumBound d.1))) == some (true, false)

end ProgramReader

#print axioms Kernel.ReadProgram.hostArguments_agree
