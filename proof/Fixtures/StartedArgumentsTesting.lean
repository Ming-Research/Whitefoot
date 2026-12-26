import Fixtures.RowActsInstances

/-!
# What a start of each form gives its function (`CallsTake.starts`)

`StartedArguments.lean` reads the property at two starts, each of a function
of one integer passed from a binding. Here the starts take literals, parts,
elements, moved values, payloads, another start's result and nothing, and
stand in loops, arms and a started function's own body.

What each start gives is written out for each program. It is read off the
program by WAIT-3 of the draft: `spawn` evaluates the arguments in the starting
strand, at the start, in the order written. At each start of a run the check
asks three things.

- The row gives those values.
- The acts before the start can be taken from the row's arrival
  (`StatementInstances.takeActs`), and the names of the arguments then stand
  for the values the row gives, each parameter named once.
- What the acts leave in the store is what the row leaves there, at the place
  of each binding of the state, but where the row writes; and the point opens
  no atomic statement's state.

The statement is of every valuation a run admits. The check takes that of the
arrival, under which the state covers it.
-/

namespace StartedArgumentsTesting

open Kernel Fixture DeclaredPlaces

/-- The integers of a value in the order of its parts. -/
def integers : Nat → Owned → List Int
  | _, .int _ _ z => [z]
  | 0, _ => []
  | n + 1, w => (partsOf w).flatMap fun p => (p.map (integers n)).getD []

/-- What is seen of a start: whether a binding takes its result, each
argument's name with the integers the row gives it, and whether the acts before
it lead to those values and to the row's store. -/
structure Start where
  bound : Bool
  given : List (String × List Int)
  values : Bool := true
  store : Bool := true
  deriving BEq, Repr

/-- The starts of a run in the order they are made, of whatever strand.
`change` changes what the row is said to give. -/
def starts (text : String) (change : List (String × Held) → List (String × Held) := id) : List Start :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := sourceStateSettingOf (typeDeclsOf tree)
    letI : DecidableEq σ.Ty := inferInstanceAs (DecidableEq Whitefoot.Ty)
    let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
    let F : FactsSpec σ :=
      { src := readSource tree, sym := symOf tree, derives := srcDerives, hist := fun _ => ()
        referent := referentBinding }
    let ks := RowActsInstances.Destructuring.carried code F
    let steps := fun (k : FactsCarry) (s : StrandId) => (k.prev.strand? s).map (·.steps)
    let read := fun (k : FactsCarry) (s : StrandId) (g : Frame SourcePt) =>
      let a := arrivalRead σ F.hist F.referent (some k.records) s g k.prev
      (a, witnessValuation F.src a g.act g.point ((k.wits.lookup g.act).getD { last := g.point }))
    (ks.zip ks.tail).zipIdx.flatMap fun ((k, k'), i) => (readyOf k.prev).flatMap fun (s, g) =>
      if steps k s == steps k' s then [] else
      match k.prev.strand? s with
      | none => []
      | some strand =>
        match execRow strand.reach (Code.rowAt code g.point g.act) k.prev.store [] with
        | .ok store events (.start _ args dest _ _) =>
          let args := change args
          let (a, v) := read k s g
          -- The valuation at the activation's next arrival names what the acts make.
          let later := ((ks.drop (i + 1)).findSome? fun n =>
            (readyOf n.prev).findSome? fun (s', g') => if g'.act == g.act then some (read n s' g').2 else none).getD v
          let written := (RowEvent.accesses events).filter (·.kind == .write) |>.map (·.place)
          let seen : List (Bool × Bool) :=
            (F.sym.starts.filter (·.1 == SPt.of g.point)).filterMap fun (_, before, info) => do
              let st ← stateAt F.sym F.derives (SPt.of g.point)
              let (a1, v1) ← StatementInstances.takeActs later st before a v
              let here := st.applyAll before
              return (
                info.values.map (·.1) == args.map (·.1) && info.refs.isEmpty &&
                  (info.values.zip args).all fun (x, y) =>
                    sameHeld (contentIn (evalAll σ v1 here) (here.canon x.2)) (some y.2),
                (F.sym.opens (PointReading.statement g.point)).isEmpty &&
                  (st.roots.all fun r => a1.place r.1 == a.place r.1 && (a1.place r.1).all fun p =>
                    written.any (·.overlaps p) || sameHeld (a1.store.get? p) (store.get? p)))
          [{ bound := dest.isSome
             given := args.map fun (y, h) => (y, match h with | .owned w => integers 8 w | _ => [])
             -- One start of the code is this one.
             values := seen.length == 1 && seen.all (·.1), store := seen.length == 1 && seen.all (·.2) }]
        | _ => []

structure Case where
  what : String
  decls : String := ""
  body : List String
  gives : List Start

def Case.failures (t : Case) : List String :=
  let text := program t.decls t.body
  let found := starts text
  problems t.what text ++ if found == t.gives then [] else [s!"{t.what}: found {repr found}"]

def oneDecl := "fn one(v: u64) -> r: u64 pure waits {\n  return v;\n}\n\n"
def bothDecl := "fn both(v: u64, w: u64) -> r: u64 pure waits {\n  return v;\n}\n\n"
def idleDecl := "fn idle() -> r: u64 pure waits {\n  return 3_u64;\n}\n\n"
def eatDecl := "fn eat(token: Token) -> done: unit pure waits {\n  let n = token.number;\n  return unit;\n}\n\n"
def feedDecl := "fn feed(count: u64, token: Token, more: u64) -> done: unit pure waits {\n  let n = token.number;\n  return unit;\n}\n\n"
/-- It starts a call of its own, with what it was given. -/
def relayDecl := "fn relay(x: u64) -> r: u64 pure waits {\n  let q = spawn both(v: x, w: 1_u64);\n  let t = q;\n  return t;\n}\n\n"

def bothOf (bound : Bool) (v w : Int) : Start := { bound, given := [("v", [v]), ("w", [w])] }
def oneOf (bound : Bool) (v : Int) : Start := { bound, given := [("v", [v])] }

def cases : List Case := [
  { what := "literals", decls := bothDecl
    body := ["  spawn both(v: 7_u64, w: 2_u64);", "  let q = spawn both(v: 3_u64, w: 3_u64);"]
    gives := [bothOf false 7 2, bothOf true 3 3] },
  { what := "no argument", decls := idleDecl, body := ["  spawn idle();", "  let q = spawn idle();"]
    gives := [{ bound := false, given := [] }, { bound := true, given := [] }] },
  { what := "two fields, the later one first", decls := pairDecl ++ bothDecl
    body := ["  let p = make_pair(first: 5_u64);", "  spawn both(v: p.right, w: p.left);", "  set p.left = 8_u64;"]
    gives := [bothOf false 3 5] },
  { what := "elements at a literal and at a binding", decls := bothDecl
    body := ["  let a = array_filled::<u64, 3>(value: 4_u64);", "  let i = 2_u64;", "  set a[1_u64] = 9_u64;",
      "  spawn both(v: a[1_u64], w: a[i]);", "  set i = 1_u64;"]
    gives := [bothOf false 9 4] },
  { what := "a whole value moved, and one beside it", decls := purseDecl ++ eatDecl
    body := ["  let t = Token(number: 1_u64, mark: 4_u64);", "  let u = Token(number: 2_u64, mark: 5_u64);",
      "  spawn eat(token: move t);", "  let q = spawn eat(token: move u);"]
    gives := [{ bound := false, given := [("token", [1, 4])] }, { bound := true, given := [("token", [2, 5])] }] },
  { what := "a part moved, whole statement", decls := purseDecl ++ eatDecl
    body := ["  let s = make_purse(first: 6_u64);", "  spawn eat(token: move s.token);"]
    gives := [{ bound := false, given := [("token", [6, 4])] }] },
  { what := "a part moved, bound", decls := purseDecl ++ eatDecl
    body := ["  let s = make_purse(first: 6_u64);", "  let q = spawn eat(token: move s.token);"]
    gives := [{ bound := true, given := [("token", [6, 4])] }] },
  { what := "a part moved between two copies of the part beside it", decls := purseDecl ++ feedDecl
    body := ["  let s = make_purse(first: 6_u64);", "  spawn feed(count: s.count, token: move s.token, more: s.count);"]
    gives := [{ bound := false, given := [("count", [8]), ("token", [6, 4]), ("more", [8])] }] },
  { what := "an arm's payloads", decls := choiceDecl ++ bothDecl
    body := ["  let m = choose(count: 6_u64);", "  match m {", "    Missing() => {", "    }",
      "    Taken(amount: a, spare: b) => {", "      spawn both(v: a, w: b);", "    }", "  }"]
    gives := [bothOf false 6 2] },
  { what := "a binding assigned after each start of a loop", decls := oneDecl
    body := ["  let b = 6_u64;", "  for (i in 0_u64..2_u64) {", "    spawn one(v: b);", "    set b = 1_u64;", "  }"]
    gives := [oneOf false 6, oneOf false 1] },
  { what := "a loop's binder", decls := bothDecl
    body := ["  for (i in 0_u64..2_u64) {", "    let q = spawn both(v: i, w: 5_u64);", "  }"]
    gives := [bothOf true 0 5, bothOf true 1 5] },
  { what := "a binding assigned between two starts", decls := oneDecl
    body := ["  let b = 6_u64;", "  spawn one(v: b);", "  set b = 1_u64;", "  spawn one(v: b);"]
    gives := [oneOf false 6, oneOf false 1] },
  { what := "another start's result, which the start joins", decls := oneDecl
    body := ["  let p = spawn one(v: 7_u64);", "  spawn one(v: p);"]
    gives := [oneOf true 7, oneOf false 7] },
  { what := "a start of a started function", decls := bothDecl ++ relayDecl
    body := ["  let q = spawn relay(x: 5_u64);", "  let t = q;"]
    gives := [{ bound := true, given := [("x", [5])] }, bothOf true 5 1] }]

#eval show IO Unit from do
  let bad := cases.flatMap Case.failures
  unless bad.isEmpty do throw (IO.userError ("what starts give:\n" ++ "\n".intercalate bad))

/-! ## What the check refuses -/

def swapped : List (String × Held) → List (String × Held)
  | [(x, a), (y, b)] => [(x, b), (y, a)]
  | args => args

def twoFields := program (pairDecl ++ bothDecl)
  ["  let p = make_pair(first: 5_u64);", "  spawn both(v: p.right, w: p.left);"]

-- The two values in each other's place, an argument left out, and one more.
#guard (starts twoFields swapped).map (·.values) == [false]
#guard (starts twoFields (·.take 1)).map (·.values) == [false]
#guard (starts twoFields fun args => args ++ [("x", .owned (.int 64 false 1))]).map (·.values) == [false]

end StartedArgumentsTesting
