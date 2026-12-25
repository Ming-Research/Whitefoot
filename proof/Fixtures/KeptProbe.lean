import Fixtures.DerivedObligationsTesting
namespace KeptProbe
open Kernel RelProbe StateProbe ObligationProblem
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq all)
open DerivedObligationsTesting.References (st upto)
def at' (x : String) : Term := .index (.deref (n x)) (n "k")
def held (x : String) (top : Term) : Stated := all "k" top (.paired (at' x) (at' x))
def low (x : String) (top : Term) : Stated := all "k" top (.cmp .le (.lit 64 true 0) (at' x))
def lenOk (x : String) : Stated := .rel (.paired (len (deref x)) (len (deref x)))
def on (reqs : List Stated) : St := stateAtEntry stSetting (sig [("v", .ref (.arr u64), true), ("i", u64, false)] reqs)
def upv (z : Int) : Stated := all "k" (lit 4) (le (at' "v") (lit z))
def four : Stated := .rel (ge (len (deref "v")) (lit 4))
/-- `derivesStated`, where a premise that a read equals itself says that the read is defined. -/
def said (p : Der.Problem) : Der.Problem := { p with schemas := p.schemas.map fun s =>
  { s with concls := s.concls.flatMap fun c => if c.1 = Der.Lit.top then c.2.map (·, []) else [c] } }
def ask (st : St) (ps : List Stated) (g : Stated) (trick := true) : String :=
  let us := (ps ++ [g]).flatMap Stated.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  match ps.mapM (Stated.checkedValues stSetting m · []), g.checkedValues stSetting m [] with
  | some ps', some g' =>
    match problemOf t (mappedTyped st t m us) ps' true g' with
    | some p => s!"{proves (if trick then said p else p)}(formed {decide (said p).WellFormed} {st.WellFormed})"
    | none => "no problem"
  | _, _ => "unmapped"
def bounds (x : String) (top : Term) : Stated :=
  .range { name := "b", binders := [{ var := "k", lo := lit 0, hi := top }], guards := [],
           concl := [.cmp .lt (n "k") (len (deref x))] }
def q := len (deref "q")
#eval show IO Unit from throw (IO.userError ("PROBE\n" ++ "\n".intercalate [
  s!"written upto5: {ask st [lenOk "q", held "q" q] (upto 5)} untricked {ask st [lenOk "q", held "q" q] (upto 5) false}",
  s!"written NOT upto4: {ask st [lenOk "q", held "q" q] (upto 4)}",
  s!"written bounds: {ask st [lenOk "q"] (bounds "q" q)}",
  s!"entry upto3: {ask (on [four, upv 3]) [lenOk "v", held "v" (lit 4)] (upv 3)} upto4: {ask (on [four, upv 3]) [lenOk "v", held "v" (lit 4)] (upv 4)} NOT upto2: {ask (on [four, upv 3]) [lenOk "v", held "v" (lit 4)] (upv 2)}",
  s!"entry bounds: {ask (on [four]) [lenOk "v"] (bounds "v" (lit 4))} without lenOk {ask (on [four]) [] (bounds "v" (lit 4))} NOT without length: {ask (on []) [lenOk "v"] (bounds "v" (lit 4))}",
  s!"type range: {ask (on [four]) [lenOk "v", held "v" (lit 4), low "v" (lit 4)] (all "k" (lit 4) (ge (at' "v") (lit 0)))}",
  s!"four itself: {ask (on [four]) [] four} {ask (on [four]) [lenOk "v"] four}"]))
end KeptProbe
