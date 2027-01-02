import Fixtures.ProgramReaderDefs

/-! # Terms of call arguments and the questions they enter

An offset has type u64 [TYPE-12], so a call argument of another type is
compared with no position. The two readers of a question share one translation
and differ only in the term they choose for a symbol. -/

namespace OffsetTerms
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
local instance : DecidableEq Ty := Ty.decEq

def pick (first before argument : String) := bundle ("fn pick(x: " ++ first ++ ", y: u64, a: &Array<u64, 4>) -> result: u64 reads(a[y]) contract {
  requires y < 4_u64;
} {
  return a^[y];
}

fn main(a: &Array<u64, 4>) -> result: u64 reads(a) {
" ++ before ++ "  let n = pick(x: " ++ argument ++ ", y: 0_u64, a: a);
  return n;
}
")

def constantPick := bundle "const low: i64 = -1_i64;

fn pick(x: i64, y: u64, a: &Array<u64, 4>) -> result: u64 reads(a[y]) contract {
  requires y < 4_u64;
} {
  return a^[y];
}

fn main(a: &Array<u64, 4>) -> result: u64 reads(a) {
  let n = pick(x: low, y: 0_u64, a: a);
  return n;
}
"

def echoSigned := bundle "fn echo(x: i64) -> result: i64 pure {
  return x;
}

fn main() -> result: i64 pure {
  let y = echo(x: -1_i64);
  return y;
}
"

/-- The comparisons of two arguments of one call that the reader answers yes
at a mapped node, by the places of the arguments: strict ones first. -/
def answered (p : SourceProgram) : List (Nat × Nat) × List (Nat × Nat) := Id.run do
  let r := project (inputs p none 64) p
  let ps := r.calls.points
  let mut strict := []
  let mut weak := []
  for ((name, part), i) in ps.bodies.parts.zipIdx do
    let some part := part | continue
    let some f := r.built.source.fn? name | continue
    let some written := recordBody r.built f | continue
    let some self := r.built.boundary? written.caller | continue
    let facts := (ps.inputs r.built r.outer r.input written part self i).facts
    for j in [:part.body.nodes.length] do
      unless mapped p i j do continue
      let arguments := (facts j).captures.filterMap fun (_, k) => match k with
        | .at n => if part.captures.length + self.valueParams.length ≤ n then some k else none
        | _ => none
      for (x, m) in arguments.zipIdx do
        for (y, n) in arguments.zipIdx do
          if r.proves i j (.lt x y) then strict := strict ++ [(m, n)]
          if r.proves i j (.le x y) then weak := weak ++ [(m, n)]
  return (strict.eraseDups, weak.eraseDups)

def signed := [pick "i64" "" "-1_i64", pick "i64" "  let low = -1_i64;\n" "low", constantPick]

-- The call reads the element at its second argument. No signed argument is
-- compared with it, whether written, named or a constant.
#guard signed.map (fun p => (checksPass (R p) p, answered p)) ==
  signed.map fun _ => (true, [], [(1, 1)])
#guard (checksPass (R echoSigned) echoSigned, answered echoSigned) == (true, [], [])
-- Two arguments that can both be offsets are still compared.
#guard let p := pick "u64" "" "1_u64"
  (checksPass (R p) p, answered p) == (true, [(1, 0)], [(0, 0), (1, 0), (1, 1)])

/-! ## One translation -/

variable {σ : StateSetting} {T : Type} (term : Sym → Option Term) (b : Body T) (j : Nat) (st : State σ)

theorem translated (q : Query T) : q.translate term b j st = match q with
    | .ne x y => cmpObligation .ne (term x) (term y)
    | .lt x y => cmpObligation .lt (term x) (term y)
    | .le x y => cmpObligation .le (term x) (term y)
    | .ltLen i p => lenObligation σ .lt (term i) (placeTerm b j st p)
    | .leLen i p => lenObligation σ .le (term i) (placeTerm b j st p)
    | .ltPageCount _ i p => pageCountObligation σ (term i) (placeTerm b j st p)
    | _ => none := by
  cases q <;> rfl

theorem ordinary (q : Query T) : q.toObligation b j st = q.translate (symTerm b j st) b j st := rfl

variable (I : ChapterInput) (part : ReadBodies.ReadBody Ty) (s : State I.chapterSetting) (facts : PositionFacts)

/-- Only a length that the state cannot name is taken from the type of the
place, and every other question is the one translation. -/
theorem captured (q : Query Ty) (lengths : (∀ i p, q ≠ .ltLen i p) ∧ ∀ i p, q ≠ .leLen i p) :
    captureObligation I part j s facts q =
      q.translate (fun k => facts.terms.lookup k <|> literalCapture part k <|> symTerm part.body j s k)
        part.body j s := by
  have none_last : ∀ o : Option Obligation, (o <|> none) = o := fun o => by cases o <;> rfl
  cases q with
  | ltLen i p => exact absurd rfl (lengths.1 i p)
  | leLen i p => exact absurd rfl (lengths.2 i p)
  | _ => exact none_last _

/-- A saved argument comes before a literal and before the state's name. -/
theorem saved {k : Sym} {t : Term} (h : facts.terms.lookup k = some t) :
    captureTerm I part j s facts k = some t := by simp [captureTerm, h]

theorem literal {k : Sym} {t : Term} (no : facts.terms.lookup k = none) (h : literalCapture part k = some t) :
    captureTerm I part j s facts k = some t := by simp [captureTerm, no, h]

theorem named {k : Sym} (no : facts.terms.lookup k = none) (none : literalCapture part k = none) :
    captureTerm I part j s facts k = symTerm part.body j s k := by simp [captureTerm, no, none]

theorem missing {x y : Sym} (h : captureTerm I part j s facts x = none) :
    captureObligation I part j s facts (.lt x y) = none := by
  change (cmpObligation .lt (captureTerm I part j s facts x) _ <|> none) = none
  rw [h]
  rfl

end OffsetTerms
