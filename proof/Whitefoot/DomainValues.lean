module

public import Whitefoot.Completion

/-!
# Domain atoms whose operands the state fixes (OP-17, OP-18)

A domain query is a row of the operation table, so at operands of known value
its atom has the truth value the row gives there. The operands may be constants
only through facts, and only once an instance has taken its tuple, so the values
are found in the completed problem: for each domain atom steps 1 and 2 leave in
it, whether the facts of the state fix each operand, as [OP-18]'s interval of
one integer does.

The facts asked are the problem's own that hold with no condition, its join
bounds and its type ranges. The obligation, its negation, a case being tried
and an instance's premise are none of them, so none of these can give an
operand its value. The value joins the bounds and the ranges as a literal of
the problem, whatever polarity and place the atom has there.
-/

@[expose] public section


namespace Kernel.Der

/-- The members of a conjunction, and any other literal itself. -/
def Lit.members : Lit → List Lit
  | .band a b => a.members ++ b.members
  | l => [l]

/-- What the facts of the state say with no condition, its join bounds and its
type ranges. -/
def Problem.stateLits (p : Problem) : List Lit :=
  (p.facts.filterMap (fun f => if f.1.isEmpty then some f.2 else none)).flatMap Lit.members ++
    (p.bounds ++ rangeBounds p.ranges)

/-- Whether the theory step finds a literal contradictory with the others, no
case tried. -/
def excludes (reads : List Read) (ls : List Lit) (l : Lit) : Bool := theoryCanon reads (l :: ls)

/-- The least integer the solutions and the inequalities of the literals leave
an expression, but for ends that a disequality excludes: its value where every
solution gives it one, and otherwise what is left of a value at least the
expression once every other atom is eliminated. -/
def leastLeft (reads : List Read) (ls : List Lit) (e : Affine) : Option Int :=
  match solve TheoryChoice.first reads ls with
  | none => none
  | some sol =>
    let e := sol.apply e
    if e.isConst then some e.const
    else
      let rows := ls.filterMap (fun l => match l with
        | .le r => some (strictRow sol ls r)
        | _ => none)
      let as := dedup (atomsOfAll (e :: rows))
      let y := freshAbove as
      let left := as.foldl (fun rs x => elimRows x rs) ((e - Affine.var y) :: rows)
      left.foldl (fun best r =>
        let c := r.coeff y
        if c < 0 then
          let least := -((-r.const) / (-c))
          some (match best with
            | none => least
            | some b => max b least)
        else best) none

/-- The first integer from `c` on that the literals do not exclude as an upper
end, looked for as often as they have ends to exclude. -/
def climb (reads : List Read) (ls : List Lit) (e : Affine) : Nat → Int → Int
  | 0, c => c
  | n + 1, c => if excludes reads ls (.le (e - Affine.ofConst c)) then climb reads ls e n (c + 1) else c

/-- How many ends the disequalities and exclusions among the literals can
exclude. -/
def endsExcluded (ls : List Lit) : Nat :=
  ls.foldl (fun n l => match l with
    | .ne _ => n + 1
    | .excl _ s => n + s.length
    | _ => n) 0

-- spec OP-18 dffc836a03b17c5e
/-- The one integer the literals leave an expression, where they leave it one:
with no case tried, they are contradictory with each lesser value and with each
greater. -/
def fixedValue (reads : List Read) (ls : List Lit) (e : Affine) : Option Int :=
  if e.isConst then some e.const
  else
    match leastLeft reads ls e with
    | none => none
    | some c0 =>
      let c := climb reads ls e (endsExcluded ls) c0
      if excludes reads ls (.le (Affine.ofConst (c + 1) - e)) &&
          excludes reads ls (.le (e - Affine.ofConst (c - 1))) then some c
      else none

/-- The domain atoms among some literals, each once and with no polarity. -/
def domainAtoms (ls : List Lit) : List (Nat × List Affine) :=
  dedup (ls.filterMap (fun l => match l with
    | .dom k c _ => some (k, c)
    | _ => none))

-- spec OP-17 554e243d000fb80d
/-- The literals that give each domain atom of `ls` its truth value, where the
state's facts fix its operands. `reads` are those that make two of them one
value where their subscripts agree. -/
def Problem.domainValues (p : Problem) (reads : List Read) (ls : List Lit) : List Lit :=
  if p.domains.isEmpty then [] else
  let state := p.stateLits
  (domainAtoms ls).filterMap fun d =>
    p.domains[d.1]?.bind fun f =>
      (d.2.mapM (fixedValue reads state)).bind fun zs => (f zs).map fun b => .dom d.1 d.2 b

end Kernel.Der
