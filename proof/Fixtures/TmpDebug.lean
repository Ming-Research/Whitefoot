import Fixtures.States
import Whitefoot.ObligationProblem.Derives
open Kernel Kernel.ObligationProblem StateProbe RelProbe
deriving instance Repr for Der.Affine
deriving instance Repr for Der.Step
deriving instance Repr for Der.Read
deriving instance Repr for Der.Lit
deriving instance Repr for Der.WVal
deriving instance Repr for Der.VerDef
deriving instance Repr for Der.BVar
deriving instance Repr for Der.Schema
deriving instance Repr for Der.Goal
deriving instance Repr for Der.Join
deriving instance Repr for Der.TruthDef
deriving instance Repr for Der.Impl
deriving instance Repr for Der.Def
deriving instance Repr for Der.Choice
deriving instance Repr for Der.Ceiling
deriving instance Repr for Der.Outcome

def show_ (st : St) (g : Stated) : IO Unit := do
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  match g.checkedValues stSetting m [] with
  | none => IO.println "no values"
  | some g' =>
    let ty := mappedTyped m us
    IO.println s!"typed {ty}"
    for n in t.nodes do
      IO.println s!"node {n.name} {match n.kind with | .val (.read v p) => s!"read {v} {p.length}" | .val _ => "val" | .ver (.value x) => s!"value {x}" | .ver (.write o _ _) => s!"write {o}" | .ver _ => "ver"}"
    let facts := t.facts
    let E := envOf t ty facts g'
    for (k, i) in E.vers.zipIdx do IO.println s!"ver {i} {repr k}"
    for (k, i) in E.keys.zipIdx do
      IO.println s!"key {i} {match k with | .read v p => s!"read {v} {repr p}" | .ex x => s!"ex {x}" | .truth x => s!"truth {x}" | .join x => s!"join {x}" | .select x => s!"select {x}" | .term _ => "term"}"
    match problemOf t ty [] g' with
    | none => IO.println "no problem"
    | some p =>
      IO.println s!"wf {decide p.WellFormed} {repr (Der.deriveCanon p)}"
      for f in p.facts do IO.println s!"fact {repr f}"
      for s in p.schemas do IO.println s!"schema {repr s}"
      for v in p.vers do IO.println s!"def {repr v}"
      IO.println s!"goal {repr p.goal}"
      let e := Der.elaborate p .negated
      for l in e.st.lits do IO.println s!"lit {repr l}"
      for l in e.st.insts do IO.println s!"inst {repr l}"
      for l in e.st.defs do IO.println s!"opened {repr l}"
      for l in e.st.reads do IO.println s!"read {repr l}"

def le (a b : Term) : Rel := .cmp .le a b
def lt (a b : Term) : Rel := .cmp .lt a b
def at_ (x i : String) : Term := .index (n x) (n i)
def upto (hi : Term) (concl : Rel) : RangeClause :=
  { name := "r", binders := [{ var := "k", lo := lit 0, hi }], guards := [], concl := [concl] }
def entry : St := stateAtEntry stSetting (sig [("xs", .arr u64, false), ("i", u64, false)]
  [.range (upto (len (n "xs")) (le (at_ "xs" "k") (lit 5))), .rel (lt (n "i") (len (n "xs")))])
def written : St := entry.applyAll
  [.read "vi" "i" [], .lit "one" (u 1) u64, .write "xs" [.index "vi"] (.value "one") "xs1"]


#eval show_ written (.range (upto (len (n "xs")) (le (at_ "xs" "k") (lit 5))))
