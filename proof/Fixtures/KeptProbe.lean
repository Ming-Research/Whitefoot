import Fixtures.DerivedObligationsTesting
namespace KeptProbe
open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq all)
open DerivedObligationsTesting.References (st upto)
def ent {σ : StateSetting} (st : State σ) (ps : List Stated) (g : Stated) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.entails ps g)
def at' (x : String) (e : Bool := false) : Term := .index (.deref (if e then .entry (n x) else n x)) (n "k")
def held (x : String) (top : Term) (e : Bool := false) : Stated := all "k" top (.paired (at' x e) (at' x e))
def low (x : String) (top : Term) : Stated := all "k" top (.cmp .le (.lit 64 true 0) (at' x))
def lenOk (x : String) : Stated := .rel (.paired (len (deref x)) (len (deref x)))
def on (reqs : List Stated) : St := stateAtEntry stSetting (sig [("v", .ref (.arr u64), true), ("i", u64, false)] reqs)
def upv (z : Int) : Stated := all "k" (lit 4) (le (at' "v") (lit z))
def four : Stated := .rel (ge (len (deref "v")) (lit 4))
def bounds (x : String) (top : Term) : Stated :=
  .range { name := "b", binders := [{ var := "k", lo := lit 0, hi := top }], guards := [],
           concl := [.cmp .le (.lit 64 false 0) (n "k"), .cmp .lt (n "k") (len (deref x))] }
#eval show IO Unit from throw (IO.userError ("PROBE\n" ++ "\n".intercalate [
  s!"written upto5 with held now: {ent st [held "q" (len (deref "q"))] (upto 5)}",
  s!"written upto5 with held now, len: {ent st [lenOk "q", held "q" (len (deref "q"))] (upto 5)}",
  s!"written upto5 with held now and entry: {ent st [lenOk "q", held "q" (len (deref "q")), held "q" (len (deref "q")) true] (upto 5)}",
  s!"NOT written upto4 with held: {ent st [lenOk "q", held "q" (len (deref "q"))] (upto 4)}",
  s!"written bounds: {ent st [] (bounds "q" (len (deref "q")))} with len {ent st [lenOk "q"] (bounds "q" (len (deref "q")))}",
  s!"entry upto3: {ent (on [four, upv 3]) [held "v" (lit 4)] (upv 3)} upto4: {ent (on [four, upv 3]) [held "v" (lit 4)] (upv 4)} NOT upto2: {ent (on [four, upv 3]) [held "v" (lit 4)] (upv 2)}",
  s!"entry bounds: {ent (on [four]) [] (bounds "v" (lit 4))} NOT without length: {ent (on []) [] (bounds "v" (lit 4))} {ent (on []) [lenOk "v"] (bounds "v" (lit 4))}",
  s!"type range: {ent (on [four]) [held "v" (lit 4), low "v" (lit 4)] (all "k" (lit 4) (ge (at' "v") (lit 0)))}"]))
end KeptProbe
