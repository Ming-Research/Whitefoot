import Fixtures.KeptFactsCornersTesting
import Whitefoot.SecondCaseStatements

/-! Prints the problems of the cases that are not yet derived. Removed before the change
is handed in. -/

namespace Probe2093

open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite)
open ObligationProblem (VerKey Key Env)

def aff (e : Der.Affine) : String :=
  let ts := e.coeffs.map fun (a, c) => (if c == 1 then "" else s!"{c}*") ++ s!"a{a}"
  "+".intercalate (if e.const == 0 && !ts.isEmpty then ts else ts ++ [toString e.const])
def step : Der.Step → String
  | .sel l => s!".{l}"
  | .sub e => s!"[{aff e}]"
def path (p : List Der.Step) : String := String.join (p.map step)
def lit' : Der.Lit → String
  | .le e => s!"{aff e}<=0"
  | .eq e => s!"{aff e}==0"
  | .ne e => s!"{aff e}!=0"
  | .excl e s => s!"{aff e} notin {s}"
  | .inSet e s => s!"{aff e} in {s}"
  | .dom k es b => s!"dom{k}({es.map aff}) {b}"
  | .same v p v' p' b => s!"same v{v}{path p} v{v'}{path p'} {b}"
  | .band a b => s!"({lit' a} & {lit' b})"
  | .bor a b => s!"({lit' a} | {lit' b})"
  | .bxor a b => s!"({lit' a} ^ {lit' b})"
  | .bnot a => s!"!{lit' a}"
def lits (ls : List Der.Lit) : String := ", ".intercalate (ls.map lit')
def key : Key → String
  | .read v p => s!"v{v}{path p}"
  | .term _ => "term"
  | .made _ => "made"
  | .join j => s!"join {j}"
  | .select x => s!"select {x}"
  | .ex x => s!"ex {x}"
  | .holds l => s!"holds {lit' l}"
  | .cond _ => "cond"
def wval : Der.WVal → String
  | .read v p => s!"v{v}{path p}"
  | _ => "value"
def def' : Der.VerDef → String
  | .write old p w => s!"write v{old}{path p} := {wval w}"
  | .joined j vs => s!"joined a{j} {vs}"
  | .kept old ch _ => s!"kept v{old} but {ch.length}"
def schema (s : Der.Schema) : String :=
  s!"for {s.vars.map fun w => s!"a{w.atom} in {aff w.lo}..{(w.hi.map aff).getD "-"}"} if [{lits s.guards}] under [{lits s.cond}] reads {s.reads.map fun r => s!"a{r.atom}=v{r.ver}{path r.path}"}: {s.concls.map fun c => s!"{lit' c.1} needs [{lits c.2}]"}"

def lines {σ : StateSetting} (E : Env σ) (p : Der.Problem) : List String :=
  [s!"typed {E.typed} made {E.made}", s!"labels {E.labels.length}: {repr E.labels}"] ++
  (E.vers.zipIdx.map fun (k, i) => s!"v{i} = {repr k}") ++
  (E.keys.zipIdx.map fun (k, i) => s!"a{i} = {key k}") ++
  (p.vers.map fun (i, d) => s!"def v{i} {def' d}") ++
  (p.facts.map fun (c, l) => s!"fact [{lits c}] {lit' l}") ++
  (p.bounds.map fun l => s!"bound {lit' l}") ++
  (p.ranges.map fun (a, l, h) => s!"range a{a} {l}..{h}") ++
  (p.schemas.map fun s => s!"schema {schema s}") ++
  (p.joins.map fun j => s!"join a{j.sel} {j.cases.map lits}") ++
  [match p.goal with
    | .rel l => s!"goal {lit' l}"
    | .clause s => s!"goal {schema s}"]

/-- The problem `derivesStated` asks of a clause, as `derivesValues` makes it. -/
def show' {σ : StateSetting} (name : String) (st : State σ) (g : Stated) (hs : List Stated := []) : String :=
  let us := (hs ++ [g]).flatMap Stated.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (ObligationProblem.entryVersion st) (some us)
  let body := match hs.mapM (Stated.checkedValues σ m · []), g.checkedValues σ m [] with
    | some hs', some g' =>
      let typed := ObligationProblem.mappedTyped st t m us
      let made := ObligationProblem.mappedMade m us
      let facts := t.facts ++ (hs'.filter Stated.isRel).map ObligationProblem.premise
      let E := ObligationProblem.envOf t typed made facts hs' false g'
      match ObligationProblem.problemOf t typed [] false g' hs' made with
      | some p => lines E p
      | none => [s!"no problem, typed {typed} made {made}", s!"sound {E.sound}"] ++
          (E.vers.zipIdx.map fun (k, i) => s!"v{i} = {repr k}")
    | _, _ => ["no values"]
  "\n".intercalate (s!"=== {name}" :: body)

open KeptFactsTesting KeptFactsCornersTesting

#eval IO.println <| show' "los" (TwoTargets.params .pair TwoTargets.los) (.rel (eq (lo (deref "r")) (lit 6)))
#eval IO.println <| show' "wholeWrite" (Chains.wholeOnly.applyAll [.write "t" [.field "secret"] (.value "one") "t5"]) (Chosen.atMost (hi (n "t")) 8)
#eval IO.println <| show' "whole0" (Chains.whole 0) (Chosen.atMost (hi (n "t")) 8)
#eval IO.println <| show' "distinct" (Ranges.beside 1 (Ranges.base [Ranges.inside, Ranges.inverse])) Ranges.distinct
#eval IO.println <| show' "distinct0" (Ranges.base [Ranges.inside, Ranges.inverse]) Ranges.distinct
#eval IO.println <| show' "ifLo" (Ranges.secret 1 (Ranges.base [Ranges.ifLo 3])) (Ranges.ifLo 3)
#eval IO.println <| show' "ifLoWritten" ((Ranges.base [Ranges.ifLo 3]).applyAll [.write "ws" [.index "vi", .field "lo"] (.value "one") "wsx"]) (Ranges.ifLo 3)
#eval IO.println <| show' "rowOf0" (Ranges.rowOf 0) (Ranges.hU "t" 5)
#eval IO.println <| show' "rowOf1" (Ranges.rowOf 1) (Ranges.hU "t" 5)
#eval IO.println <| show' "owedInside" (Ranges.beside 1 (Ranges.base [Ranges.inside]))
  (.range { name := "", binders := [{ var := "k", lo := lit 0, hi := len (n "ws") }], guards := [], concl := [.paired (Ranges.h (Ranges.h (n "k"))) (Ranges.h (Ranges.h (n "k")))] })
#eval IO.println <| show' "rowSet" (Rows.set Rows.rowSet) (is (Rows.cell "a" "c") 6)
#eval IO.println <| show' "written" Run.written (.rel (le (.index (n "xs") (.add (lit 2) (n "k"))) (lit 1)))
#eval IO.println <| show' "ringRows" (Run.nestedRows Run.ringRows) (.rel (eq (Run.row "j" 3) (lit 5)))
#eval IO.println <| show' "calls" Chains.calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))

#eval IO.println <| show' "201" (Ranges.thru 2 (Ranges.eitherI 5)) (Ranges.viaR 5)
#eval IO.println <| show' "callsEvery" Chains.calls (Elements.every lo 5)
#eval IO.println <| show' "whole1" (Chains.whole 1) (Chosen.atMost (hi (n "t")) 8)

/-- The clause `derivesWhereRead` asks of each conclusion, and what its parts answer. -/
def whereShown (name : String) (st : St) (g : Stated) : IO Unit := do
  match g with
  | .rel _ => pure ()
  | .range c =>
    let us := ([Stated.range c]).flatMap Stated.readUses
    for r in c.concl do
      let ask := ObligationProblem.asks st us []
      let w := ObligationProblem.whereRead st us ask c r
      let ts := ObligationProblem.distinctTerms (c.guards.flatMap Rel.reads ++ r.reads)
      let gs := c.guards ++ ts.flatMap ObligationProblem.definedGuards
      IO.println s!"### {name}: guards {w.guards.length} of which {gs.length}, terms {ts.length}, sourced {(Stated.range w).readUses.all (ObligationProblem.sourced st us)}"
      for t in ts do
        match t with
        | .index b i =>
          IO.println s!"  index: base {(ObligationProblem.heldType st us ask c.binders gs b).isSome} low {ask [] (ObligationProblem.inScope c.binders gs (.cmp .le (.lit 64 false 0) i))} high {ask (ObligationProblem.knownAt c.binders gs [.paired (.measure b "len") (.measure b "len")]) (ObligationProblem.inScope c.binders gs (.cmp .lt i (.measure b "len")))} plain {ask [] (ObligationProblem.inScope c.binders gs (.cmp .lt i (.measure b "len")))}"
          IO.println (show' s!"{name} high" st (ObligationProblem.inScope c.binders gs (.cmp .lt i (.measure b "len"))))
        | _ => pure ()
      IO.println (show' s!"{name} asked" st (.range w))
open Parameter in
#eval whereShown "below2" (on (.arr u64) [four, upto 3]) (below2 3)
open Parameter in
#eval whereShown "guardRead" (on (.arr u64) [four]) (nonneg (n "k") [le (.index (deref "v") (n "k")) (lit 9)] 5)

#eval IO.println <| show' "one" Elements.one (Elements.every lo 5)
#eval IO.println s!"one: {ObligationProblem.derivesStated Elements.one [] [] (Elements.every lo 5)} held {ObligationProblem.derivesHeld Elements.one [] (Elements.every lo 5)}"
#eval whereShown "one" Elements.one (Elements.every lo 5)
#eval whereShown "apart" (Forms.over true [Clauses.four (Forms.vs true), all "k" (len (Forms.vs true)) (le (Forms.at' true (n "k")) (lit 5))]) (Forms.apart 5)

#eval IO.println s!"second case: accepts {secondCaseDecision.accepts} unread {secondCaseDecision.unreadableContracts.length} without {secondCaseUnboundDecision.accepts}"

end Probe2093
