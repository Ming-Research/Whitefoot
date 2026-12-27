import Fixtures.ClauseReadCounterexamples
import Fixtures.DeclaredPlaces
import Whitefoot.FirstCaseState

/-!
# Testing which reads of invariants a body has to list (#2001)

`ClauseReadCounterexamples` states `InvariantReadsListed` of edges written by
hand. Here the symbolic code is read from source text, and what the premise
asks is compared with the specification's own rules, not with the model's output:

- where a relation is judged is REL-3's: a local invariant on entry to the next
  statement of its block, or at the block's normal end before its releases
  [STOR-3]; a loop's invariants at the entering input and at each next-header
  input;
- what it reads is each binding it names, a certificate's steps and their
  multiplicities among them [PRF-1], but no bound variable and not the binder
  of the loop whose header it is;
- a read is refused where the binding is moved [OWN-17] or the reference it goes
  through has ended [REF-2];
- a counted loop's header reads both endpoints and the binder at each of its
  inputs, whatever the invariants read [STATE-5].

Each program has its bodies beside it, with the reads those rules give. The
premise asks for exactly these reads: none is missing, and without any one of
them one is.
-/

namespace ClauseReadTesting

open Kernel OwnFixture
open ClauseReadCounterexamples.InBody (listing rules ok)

/-! ## The premise, decided -/

/-- A place of a site that a body does not list: the edge, the site's number on
it, the binding, and whether it is read through. -/
abbrev Asked := String × Nat × String × Bool

def placeIs (p : RPlace T) (x : String) (through : Bool) : Bool :=
  match p.root, p.steps with
  | .binding y, [] => y == x && !through
  | .binding y, [.deref] => y == x && through
  | _, _ => false

def nodeAt (prog : OwnProgram T) (at_ : Option (Nat × Nat)) : Option (Node T) :=
  at_.bind fun (i, j) => (prog[i]?).bind (·.nodes[j]?)

/-- `Declares`, decided. -/
def declared (prog : OwnProgram T) (at_ : Option (Nat × Nat)) (x : String) (through : Bool)
    (mode : Option BindMode) : Bool :=
  mode.isNone || (referentBinding x).isNone && (mode == some .ref) == through &&
    (at_.bind fun (i, _) => (prog[i]?).bind fun b => (b.decl? x).map (·.2)) == mode

/-- `ReadBefore`, decided. -/
def before (prog : OwnProgram T) (at_ : Option (Nat × Nat)) (x : String) (through : Bool)
    (mode : Option BindMode) : Bool :=
  declared prog at_ x through mode &&
    (nodeAt prog at_).any fun n => n.reads.any fun r => placeIs r.place x through && r.after == 0 && r.left == 0

/-- `ReadAfter`, decided. -/
def after (prog : OwnProgram T) (at_ : Option (Nat × Nat)) (here later : String → Bool) (x : String) (through : Bool)
    (mode : Option BindMode) : Bool :=
  declared prog at_ x through mode && (nodeAt prog at_).any fun n => n.reads.any fun r => placeIs r.place x through &&
    ((n.evs.all (fun | .scopeExit _ => false | .transfer _ _ => false | _ => true) && r.after == n.evs.length &&
        r.left == 0) ||
      match n.evs[r.after]? with
      | some (.scopeExit scopes) => (scopes.drop r.left).all (·.all here) && scopes.all (·.all fun y => !later y)
      | _ => false)

def pointText (p : SourcePt) : String := s!"{p.pos}.{p.phase}"

/-- What `InvariantReadsListed` asks and the bodies do not list. -/
def unlisted {σ : StateSetting} (c : SrcCode σ) (fns : List SourceFn) (nodeOf : SourcePt → Option (Nat × Nat))
    (prog : OwnProgram T) : List Asked :=
  let rootAt := fun (input : SPt × List (Act σ)) (x : String) =>
    (stateAt c (fun _ _ => false) input.1).any fun st => ((st.applyAll input.2).rootVer x).isSome
  let missing := fun (edge : String) (i : Nat) (r : ReadSite σ) (counter : Option String)
      (listed : String → Bool → Option BindMode → Bool) =>
    match stateAt c (fun _ _ => false) r.input.1 with
    | none => [(edge ++ " has no state", i, "", false)]
    | some st => r.readUses.filterMap fun u =>
      if u.scope.any (·.var == u.root) then none else
      ((st.applyAll r.input.2).names.lookup u.root).bind fun x =>
        if counter == some u.root || listed x u.selection.isSome ((st.applyAll r.input.2).modeOf x) then none
        else some (edge, i, x, u.selection.isSome)
  ((c.arrivals.flatMap fun (e, edges) => edges.flatMap fun a =>
      let edge := s!"{pointText e.1}>{pointText e.2}"
      (a.reads.zipIdx.flatMap fun (r, i) => missing edge i r (a.counterAt i) fun x t m =>
        before prog (nodeOf e.2) x t m ||
          after prog (nodeOf e.1) (fun y => rootAt r.input y &&
            (i + 1 != a.reads.length || a.passes.all fun (_, entering, _) => rootAt entering y))
            (rootAt (SPt.of e.2, [])) x t m) ++
      (match a.passes with
        | none => []
        | some (h, entering, last) => match stateAt c (fun _ _ => false) last.1 with
          | none => [(edge ++ " has no state", 0, "", false)]
          | some st =>
            let st := st.applyAll last.2
            let i := a.reads.length - 1
            let ends := h.endpoints.filterMap fun y => st.names.lookup y
            let counters := match h.counted with
              | some b => if (st.rootVer b.next).isSome then [b.next] else []
              | none => []
            (ends ++ counters).filterMap fun x =>
              if before prog (nodeOf e.2) x false (st.modeOf x) ||
                after prog (nodeOf e.1) (fun y => rootAt last y && rootAt entering y) (rootAt (SPt.of e.2, [])) x false
                  (st.modeOf x) then none
              else some (edge, i, x, false)) ++
      a.afterHeader.flatMap fun r => missing (edge ++ " after the header") 0 r a.counter (before prog (nodeOf e.2)) ++
        r.readUses.filterMap fun u =>
          if !u.scope.any (·.var == u.root) && a.counter == some u.root && u.selection.isSome then
            some (edge ++ " through the counter", 0, u.root, true) else none) ++
    fns.flatMap fun f => c.entryReads.flatMap fun (g, rs) =>
      if g == f.name then rs.zipIdx.flatMap fun (r, i) =>
        missing s!"entry of {g}" i r none (before prog (nodeOf (entryWith f).1))
      else []).eraseDups

/-- A body with the reads listed at each of its nodes. -/
def withReads (L : Lowered) (reads : List (Nat × ClauseRead T)) : Lowered :=
  (reads.map (·.1)).eraseDups.foldl
    (fun L j => listing L j ((reads.filter (·.1 == j)).map (·.2))) L

def same (xs ys : List Asked) : Bool := xs.length == ys.length && xs.all ys.contains && ys.all xs.contains

/-- What is wrong between a code, its body and the reads the rules give: a read
asked where the rules give none, one not asked, one the listed body lacks, and
one that could be left out. -/
def differences {σ : StateSetting} (c : SrcCode σ) (fns : List SourceFn) (nodeOf : SourcePt → Option (Nat × Nat))
    (L : Lowered) (reads : List (Nat × ClauseRead T)) (asked : List Asked) : List String :=
  let bare := unlisted c fns nodeOf L.prog
  let full := unlisted c fns nodeOf (withReads L reads).prog
  (if same bare asked then [] else
    [s!"asked beyond the rules: {bare.filter (!asked.contains ·)}; not asked: {asked.filter (!bare.contains ·)}"]) ++
  (if full.isEmpty then [] else [s!"not listed: {full}"]) ++
  (List.range reads.length).filterMap fun k =>
    if (unlisted c fns nodeOf (withReads L (reads.eraseIdx k)).prog).isEmpty then
      some s!"the read {k} can be left out" else none

/-- A local invariant with its certificate, as it is written. The fixtures'
own parameters leave the certificate out. -/
def written (f : SourceFn) (pos : SPos) : Option LocalInvariant :=
  (stmtAt f.body pos).bind fun s =>
    if s.stmt.prod == "invariant_stmt" then RelRead.localInvariant s.stmt else none

def codeOf (tree : Tree) : SrcCode (Fixture.sourceStateSettingOf (Fixture.typeDeclsOf tree)) :=
  Kernel.srcCode DeclaredPlaces.params { DeclaredPlaces.declaredParams tree none with localInvariant := written }
    (readSource tree)

def points (fn : String) (ps : List (SPos × Nat)) (p : SourcePt) : Option (Nat × Nat) :=
  if p.fn == fn then (ps.idxOf? (p.pos, p.phase)).map fun j => (0, j) else none

def differencesOf (text fn : String) (ps : List (SPos × Nat)) (L : Lowered) (reads : List (Nat × ClauseRead T))
    (asked : List Asked) : List String :=
  match DeclaredPlaces.treeOf text with
  | none => ["the source does not parse"]
  | some tree => differences (codeOf tree) (readSource tree).fns (points fn ps) L reads asked

def report (what : String) (bad : List String) : IO Unit :=
  unless bad.isEmpty do throw (IO.userError (what ++ ":\n" ++ "\n".intercalate bad))

/-! ## Counted loops, one in the other -/

namespace Loops

def text : String := DeclaredPlaces.program "" [
  "  let x = 1_u64;",
  "  let y = 2_u64;",
  "  let r = &x;",
  "  invariant first: r^ <= 9_u64;",
  "  for (",
  "    i in 0_u64..2_u64,",
  "    invariant outer: r^ <= y",
  "  ) {",
  "    invariant enters: i <= 9_u64;",
  "    for (",
  "      j in 0_u64..2_u64,",
  "      invariant inner: i <= j",
  "    ) {",
  "      let t = j;",
  "      invariant deep: t <= j;",
  "    }",
  "    invariant ends: i <= 9_u64;",
  "  }",
  "  invariant last: r^ <= 9_u64;",
  "  let e = y;"]

def x := binderName "x" [0]
def y := binderName "y" [1]
def r := binderName "r" [2]
def i := binderName "i" [4, 0]
def j := binderName "j" [4, 0, 1, 0]
def t := binderName "t" [4, 0, 1, 0, 0]
def e := binderName "e" [6]

/-- The endpoints of the two loops, each in a binding of its own. -/
def lower := hiddenName "lower" [4]
def upper := hiddenName "upper" [4]
def low := hiddenName "lower" [4, 0, 1]
def high := hiddenName "upper" [4, 0, 1]

def ps : List (SPos × Nat) :=
  [([0], 0), ([1], 0), ([2], 0), ([4], 0), ([4], 2), ([4, 0, 1], 0), ([4, 0, 1], 2), ([4, 0, 1, 0, 0], 0),
    ([4, 0, 1], 3), ([4, 0, 1], leavePhase 1), ([4], 3), ([4], leavePhase 1), ([6], 0), ([7], 0)]

/-- `main`, a node for each point of `ps`. `deep` follows `t` in the inner
loop's body, and `ended` what follows the inner loop. -/
def body (deep ended : List (Ev T)) : Lowered := {
  prog := [{
    locals := [(x, "u64", .own), (y, "u64", .own), (r, "u64", .ref), (i, "u64", .own), (j, "u64", .own),
      (t, "u64", .own), (e, "u64", .own), ("c", "bool", .own), (lower, "u64", .own), (upper, "u64", .own),
      (low, "u64", .own), (high, "u64", .own)],
    nodes := [
      nd [.init x (.leaf (lit (u 1)))] [1],
      nd [.init y (.leaf (lit (u 2))), .init "c" (.leaf (lit (bool false)))] [2],
      nd [.formRef r (B x)] [3],
      nd [.init lower (.leaf (lit (u 0))), .init upper (.leaf (lit (u 2))), .init i (.leaf (lit (u 0)))] [4],
      nd [.branch (B "c")] [5, 11] none (some i),
      nd [.init low (.leaf (lit (u 0))), .init high (.leaf (lit (u 2))), .init j (.leaf (lit (u 0)))] [6],
      nd [.branch (B "c")] [7, 9] none (some j),
      nd ([.init t (.leaf (bare (B j)))] ++ deep ++ [.scopeExit [[t]]]) [8],
      nd [] [] (some 6),
      nd (ended ++ [.scopeExit [[j, high, low]]]) [10],
      nd [] [] (some 4),
      nd [.scopeExit [[i, upper, lower]]] [12],
      nd [.init e (.leaf (bare (B y)))] [13],
      nd [.scopeExit [[x, y, r, e, "c"]]] [14],
      nd [retStatus 0] []] }] }

/-- The reads in the order of the invariants: `first`, `outer`, `enters`,
`inner`, `deep`, `ends` and `last`. `inner` reads the binder `i` of the loop
around it, and not its own `j`. After them what the two headers count by. -/
def reads : List (Nat × ClauseRead T) :=
  [(3, { place := via r }), (4, { place := via r }), (4, { place := B y }), (5, { place := B i }),
    (6, { place := B i }), (7, { place := B t, after := 1 }), (7, { place := B j, after := 1 }),
    (9, { place := B i, left := 1 }), (12, { place := via r }),
    (4, { place := B lower }), (4, { place := B upper }), (4, { place := B i }),
    (6, { place := B low }), (6, { place := B high }), (6, { place := B j })]

def asked : List Asked :=
  [("[2].0>[4].0", 0, r, true),
    ("[4].0>[4].2", 0, r, true), ("[4].0>[4].2", 0, y, false),
    ("[4].2>[4, 0, 1].0", 0, i, false),
    ("[4, 0, 1].0>[4, 0, 1].2", 0, i, false),
    ("[4, 0, 1, 0, 0].0>[4, 0, 1].3", 0, t, false), ("[4, 0, 1, 0, 0].0>[4, 0, 1].3", 0, j, false),
    ("[4, 0, 1].3>[4, 0, 1].2", 0, i, false),
    (s!"[4, 0, 1].{leavePhase 1}>[4].3", 0, i, false),
    ("[4].3>[4].2", 0, r, true), ("[4].3>[4].2", 0, y, false),
    (s!"[4].{leavePhase 1}>[6].0", 0, r, true)] ++
  ["[4].0>[4].2", "[4].3>[4].2"].flatMap (fun edge => [lower, upper, i].map fun b => (edge, 0, b, false)) ++
  ["[4, 0, 1].0>[4, 0, 1].2", "[4, 0, 1].3>[4, 0, 1].2"].flatMap fun edge =>
    [low, high, j].map fun b => (edge, 0, b, false)

#eval report "counted loops" (differencesOf text "main" ps (body [] []) reads asked)

-- The binders are live in the loops that count them [OWN-11], and `r` is valid.
#eval report "counted loops, accepted" ((rules (withReads (body [] []) reads)).map toString)

/-- The body with the inner loop pointing `r` at its own `t`. -/
def pointed (ended : List (Ev T)) : Lowered := body [.formRef r (B t)] ended

-- `r` has ended where the outer loop goes round and after it, though the inner
-- loop may run no iteration; it is valid before the loop [REF-2].
#guard ok (pointed [])
#guard rules (withReads (pointed []) reads) == [("REF-2", 4), ("REF-2", 12)]
-- Formed again after the inner loop, it is valid at both.
#guard ok (withReads (pointed [.formRef r (B x)])
  (reads.map fun (n, c) => if n == 9 then (n, { c with after := 1 }) else (n, c)))

end Loops

/-! ## A range invariant: its endpoints, guards and conclusions -/

namespace Ranged

/-- The endpoint, the guard and a conclusion of `kept` each go through a
reference of their own. -/
def text : String := DeclaredPlaces.program "" [
  "  let a = 1_u64;",
  "  let b = 2_u64;",
  "  let c = 3_u64;",
  "  let hi = &a;",
  "  let g = &b;",
  "  let v = &c;",
  "  for (",
  "    i in 0_u64..2_u64,",
  "    invariant forall kept(k in 0_u64..hi^, m in k..a) when g^ <= k: k <= v^, m <= b",
  "  ) {",
  "    let t = i;",
  "    let s = t;",
  "  }",
  "  let z = a;"]

def a := binderName "a" [0]
def b := binderName "b" [1]
def c := binderName "c" [2]
def hi := binderName "hi" [3]
def g := binderName "g" [4]
def v := binderName "v" [5]
def i := binderName "i" [6, 0]
def t := binderName "t" [6, 0, 0]
def s := binderName "s" [6, 0, 1]
def z := binderName "z" [7]

/-- The loop's own endpoints. -/
def lower := hiddenName "lower" [6]
def upper := hiddenName "upper" [6]

def ps : List (SPos × Nat) :=
  [([0], 0), ([1], 0), ([2], 0), ([3], 0), ([4], 0), ([5], 0), ([6], 0), ([6], 2), ([6, 0, 0], 0), ([6, 0, 1], 0),
    ([6], 3), ([6], leavePhase 1), ([7], 0), ([8], 0)]

/-- `main`, a node for each point of `ps`. Node 7 is the loop's head, and
`last` ends its body. -/
def body (last : List (Ev T)) : Lowered := {
  prog := [{
    locals := [(a, "u64", .own), (b, "u64", .own), (c, "u64", .own), (hi, "u64", .ref), (g, "u64", .ref),
      (v, "u64", .ref), (i, "u64", .own), (t, "u64", .own), (s, "u64", .own), (z, "u64", .own),
      ("more", "bool", .own), (lower, "u64", .own), (upper, "u64", .own)],
    nodes := [
      nd [.init a (.leaf (lit (u 1)))] [1],
      nd [.init b (.leaf (lit (u 2)))] [2],
      nd [.init c (.leaf (lit (u 3))), .init "more" (.leaf (lit (bool false)))] [3],
      nd [.formRef hi (B a)] [4],
      nd [.formRef g (B b)] [5],
      nd [.formRef v (B c)] [6],
      nd [.init lower (.leaf (lit (u 0))), .init upper (.leaf (lit (u 2))), .init i (.leaf (lit (u 0)))] [7],
      nd [.branch (B "more")] [8, 11] none (some i),
      nd [.init t (.leaf (bare (B i)))] [9],
      nd ([.init s (.leaf (bare (B t)))] ++ last ++ [.scopeExit [[t, s]]]) [10],
      nd [] [] (some 7),
      nd [.scopeExit [[i, upper, lower]]] [12],
      nd [.init z (.leaf (bare (B a)))] [13],
      nd [.scopeExit [[a, b, c, hi, g, v, z, "more"]]] [14],
      nd [retStatus 0] []] }] }

/-- What `kept` reads: the endpoints' `hi^` and `a`, the guard's `g^` and the
conclusions' `v^` and `b`, but neither bound variable, not even `k` where it is
an endpoint of `m`. -/
def names : List (String × Bool) := [(hi, true), (a, false), (g, true), (v, true), (b, false)]

/-- What the loop counts by, read at its header beside what `kept` reads. -/
def counts : List (String × Bool) := [(lower, false), (upper, false), (i, false)]

def reads : List (Nat × ClauseRead T) :=
  (names ++ counts).map fun (x, through) => (7, { place := if through then via x else B x })

def asked : List Asked :=
  ["[6].0>[6].2", "[6].3>[6].2"].flatMap fun edge => (names ++ counts).map fun (x, through) => (edge, 0, x, through)

#eval report "a range invariant" (differencesOf text "main" ps (body []) reads asked)
#eval report "a range invariant, accepted" ((rules (withReads (body []) reads)).map toString)

-- The body points one of the three references at its own `t`, so the reference
-- has ended where the loop goes round. A range's reads are judged as any
-- other's: the specification's `REF-2`, by the answer to `range_invalid_reference`.
#guard [hi, g, v].all fun r => ok (body [.formRef r (B t)])
#guard [hi, g, v].all fun r => rules (withReads (body [.formRef r (B t)]) reads) == [("REF-2", 7)]
-- Pointed at a binding outside the loop, it is valid at every input.
#guard [hi, g, v].all fun r => ok (withReads (body [.formRef r (B c)]) reads)

end Ranged

/-! ## Blocks, a function's entry and a certificate -/

namespace Blocks

/-- `look` sets `q` to `target` in its innermost block. -/
def text (target : String) : String := DeclaredPlaces.program ("fn look(p: &u64, q: &u64) -> made: u64 pure {\n" ++
  "  invariant enters: p^ <= 9_u64;\n" ++
  "  let c = 1_u64;\n" ++
  "  if c == 1_u64 {\n" ++
  "    let s = 2_u64;\n" ++
  "    if c == 1_u64 {\n" ++
  "      let t = 3_u64;\n" ++
  s!"      set q = &{target};\n" ++
  "      invariant both: t <= s;\n" ++
  "    }\n" ++
  "    invariant mid: s <= p^ {\n" ++
  "      use (q^ <= 9_u64);\n" ++
  "      use c times (s <= 9_u64);\n" ++
  "    }\n" ++
  "  } else {\n" ++
  "    invariant other: p^ <= 9_u64;\n" ++
  "  }\n" ++
  "  invariant joined: c <= 9_u64;\n" ++
  "  return c;\n}\n\n") []

def c := binderName "c" [1]
def s := binderName "s" [2, 0, 0]
def t := binderName "t" [2, 0, 1, 0, 0]

def ps : List (SPos × Nat) :=
  [([1], 0), ([2], 0), ([2, 0, 0], 0), ([2, 0, 1], 0), ([2, 0, 1, 0, 0], 0), ([2, 0, 1, 0, 1], 0),
    ([2], leavePhase 1), ([2, 0, 1], leavePhase 1), ([4], 0)]

def body (target : String) : Lowered := {
  prog := [{
    params := [("p", "u64", .ref), ("q", "u64", .ref)]
    locals := [(c, "u64", .own), (s, "u64", .own), (t, "u64", .own), ("b", "bool", .own)],
    nodes := [
      nd [.init c (.leaf (lit (u 1))), .init "b" (.leaf (lit (bool true)))] [1],
      nd [.branch (B "b")] [2, 6],
      nd [.init s (.leaf (lit (u 2)))] [3],
      nd [.branch (B "b")] [4, 7],
      nd [.init t (.leaf (lit (u 3)))] [5],
      nd [.formRef "q" (B target), .scopeExit [[t], [s]]] [8],
      nd [] [8],
      nd [.scopeExit [[s]]] [8],
      nd [.scopeExit [[c, "b"], ["p", "q"]]] [9],
      nd [retUnit] []] }] }

/-- The body with `x` declared in the other mode. -/
def otherMode (L : Lowered) (x : String) : Lowered :=
  { L with prog := L.prog.map fun b =>
    let flip := (List.map fun (y, t, m) => (y, t, if y == x then (if m == .own then .ref else .own) else m) :
      List (String × T × BindMode) → List (String × T × BindMode))
    { b with params := flip b.params, locals := flip b.locals } }

/-- `enters`; `both` and `mid` where the innermost block ends, before and after
`t` leaves scope; `mid` where that block is not entered; `other`, the only
thing in its block; and `joined`. -/
def reads : List (Nat × ClauseRead T) :=
  [(0, { place := via "p" }),
    (5, { place := B t, after := 1 }), (5, { place := B s, after := 1 }),
    (5, { place := B s, after := 1, left := 1 }), (5, { place := via "p", after := 1, left := 1 }),
    (5, { place := via "q", after := 1, left := 1 }), (5, { place := B c, after := 1, left := 1 }),
    (7, { place := B s }), (7, { place := via "p" }), (7, { place := via "q" }), (7, { place := B c }),
    (6, { place := via "p" }),
    (8, { place := B c })]

def asked : List Asked :=
  let mid := fun (edge : String) (i : Nat) =>
    [(edge, i, s, false), (edge, i, "p", true), (edge, i, "q", true), (edge, i, c, false)]
  [("entry of look", 0, "p", true)] ++
    [("[2, 0, 1, 0, 1].0>[4].0", 0, t, false), ("[2, 0, 1, 0, 1].0>[4].0", 0, s, false)] ++
    mid "[2, 0, 1, 0, 1].0>[4].0" 1 ++ [("[2, 0, 1, 0, 1].0>[4].0", 2, c, false)] ++
    mid s!"[2, 0, 1].{leavePhase 1}>[4].0" 0 ++ [(s!"[2, 0, 1].{leavePhase 1}>[4].0", 1, c, false)] ++
    [(s!"[2].{leavePhase 1}>[4].0", 0, "p", true), (s!"[2].{leavePhase 1}>[4].0", 1, c, false)]

/-- What is wrong, but for three reads that can be left out, since the body
lists each of them again later on the same edges and a binding live there was
live before: the read of `s` for `both`, listed again for `mid` after `t` leaves
scope, and the two of `c` for `mid`, listed again for `joined` before the
statement the edges reach. -/
def needed (target : String) : List String :=
  (differencesOf (text target) "look" ps (body (if target == "t" then t else c)) reads asked).filter fun d =>
    !["the read 2 can be left out", "the read 6 can be left out", "the read 10 can be left out"].contains d

#eval report "blocks, the reference set to c" (needed "c")
#eval report "blocks, the reference set to t" (needed "t")

-- The premise asks that each binding read is declared as its type is: as a
-- reference or not [TYPE-12].
#eval report "blocks, a mode that is not the type's" (
  match DeclaredPlaces.treeOf (text "c") with
  | none => ["the source does not parse"]
  | some tree => ["p", "q", s, t, c].filter fun x =>
      (unlisted (codeOf tree) (readSource tree).fns (points "look" ps)
        (otherMode (withReads (body c) reads) x).prog).isEmpty)

-- `q` refers to the binding `c`, which outlives `mid`, or to `t`, which does
-- not [REF-2, STOR-3]. Only a step of `mid`'s certificate reads it [PRF-1].
#eval report "blocks, accepted" ((rules (withReads (body c) reads)).map toString)
#guard ok (body t)
#guard rules (withReads (body t) reads) == [("REF-2", 5)]

end Blocks

/-! ## An atomic statement's block -/

namespace InAtomic

def text : String := "\n".intercalate [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u64>(value: 0_u64);",
  "  atomic value = &cell {",
  "    invariant start: value^ <= 9_u64;",
  "    let c = value^;",
  "    set value^ = 1_u64;",
  "    invariant stop: value^ <= c;",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"] ++ "\n"

def cell := binderName "cell" [0]
def value := binderName "value" [1, 0]
def c := binderName "c" [1, 0, 1]

def ps : List (SPos × Nat) := [([0], 0), ([1], 0), ([1, 0, 1], 0), ([1, 0, 2], 0), ([1], 7), ([1], 8), ([2], 0)]

def body : Lowered := {
  prog := [{
    locals := [(cell, "Shared", .own), (value, "u64", .ref), (c, "u64", .own)],
    nodes := [
      nd [.share cell (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin value (B cell) {}] [2],
      nd [.init c (.leaf (bare (via value)))] [3],
      nd [.assign (via value) (.leaf (lit (u 1))), .scopeExit [[c]]] [4],
      nd [.atomicEnd value] [5],
      nd [.scopeExit [[value]]] [6],
      nd [.scopeExit [[cell]]] [7],
      nd [retStatus 0] []] }] }

def reads : List (Nat × ClauseRead T) :=
  [(2, { place := via value }), (3, { place := via value, after := 1 }), (3, { place := B c, after := 1 })]

def asked : List Asked :=
  [("[1].0>[1, 0, 1].0", 0, value, true),
    ("[1, 0, 2].0>[1].7", 0, value, true), ("[1, 0, 2].0>[1].7", 0, c, false)]

#eval report "an atomic block" (match DeclaredPlaces.treeOf text with
  | none => ["the source does not parse"]
  | some tree =>
    let src := readSource tree
    let sym := srcCode firstCaseParams { stateParamsOf firstCaseParams src with localInvariant := written } src
    differences sym src.fns (points "main" ps) body reads asked)

-- The state is there up to the statement's end [SHARE-2] and not after it.
#eval report "an atomic block, accepted" ((rules (withReads body reads)).map toString)
#guard ok (listing body 4 [{ place := via value }])
#guard rules (listing body 4 [{ place := via value, after := 1 }]) == [("REF-2", 4)]
#guard rules (listing body 6 [{ place := via value }]) == [("REF-2", 6)]

end InAtomic

/-! ## What else ends a binding or a reference -/

namespace Ends

/-- `b` moved into a call and assigned anew. -/
def restored : Lowered := {
  prog := [{
      locals := [("b", "Box<u64>", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1))))] [1],
        nd [.call 1 [.own (mv (B "b"))] [] [] false] [2],
        nd [.assign (B "b") (.leaf (lit (boxed (u 2))))] [3],
        nd [.scopeExit [["b"]]] [4],
        nd [retStatus 0] []] },
    releaseFn "Box<u64>"] }

#guard ok (listing restored 1 [{ place := B "b" }])
#guard rules (listing restored 1 [{ place := B "b", after := 1 }]) == [("OWN-17", 1)]
#guard rules (listing restored 2 [{ place := B "b" }]) == [("OWN-17", 2)]
#guard ok (listing restored 3 [{ place := B "b" }])

/-- An arm that moves `b` and assigns it anew, and one that does neither, so
that `b` is live on both edges of the join [LIV-1]. -/
def oneArm : Lowered := {
  prog := [{
      locals := [("b", "Box<u64>", .own), ("c", "bool", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1)))), .init "c" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "c")] [2, 4],
        nd [.call 1 [.own (mv (B "b"))] [] [] false] [3],
        nd [.assign (B "b") (.leaf (lit (boxed (u 2))))] [5],
        nd [] [5],
        nd [.scopeExit [["b", "c"]]] [6],
        nd [retStatus 0] []] },
    releaseFn "Box<u64>"] }

/-- A loop that moves an outer binding and assigns it anew before it goes
round. Node 1 is its head. -/
def carried : Lowered := {
  prog := [{
      locals := [("b", "Box<u64>", .own), ("c", "bool", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1)))), .init "c" (.leaf (lit (bool false)))] [1],
        nd [.branch (B "c")] [2, 4],
        nd [.call 1 [.own (mv (B "b"))] [] [] false] [3],
        nd [.assign (B "b") (.leaf (lit (boxed (u 2))))] [] (some 1),
        nd [.scopeExit [["b", "c"]]] [5],
        nd [retStatus 0] []] },
    releaseFn "Box<u64>"] }

#guard [restored, oneArm, carried].all ok
-- The arm that keeps `b` may read it, the other not between the move and the
-- assignment, and the statement after both may [OWN-17].
#guard ok (listing oneArm 4 [{ place := B "b" }])
#guard rules (listing oneArm 3 [{ place := B "b" }]) == [("OWN-17", 3)]
#guard ok (listing oneArm 5 [{ place := B "b" }])
-- At the loop's header `b` is live on every input.
#guard ok (listing carried 1 [{ place := B "b" }])
#guard rules (listing carried 3 [{ place := B "b" }]) == [("OWN-17", 3)]

/-- An end take from a window that `w` refers to. -/
def taken : Lowered := {
  prog := [{
    locals := [("s", "Slots<u64>", .own), ("w", "Slots<u64>", .ref), ("y", "u64", .own)],
    nodes := [
      nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
      nd [.formRef "w" (B "s")] [2],
      nd [.pop (B "s") "y"] [3],
      nd [.scopeExit [["s", "w", "y"]]] [4],
      nd [retStatus 0] []] }] }

-- A reference to the window outlives a take from it [OP-10].
#guard ok (listing taken 3 [{ place := via "w" }, { place := B "s" }, { place := B "y" }])

/-- A second function whose parameter is moved before its invariant. -/
def second : Lowered := {
  prog := [{ nodes := [nd [retStatus 0] []] },
    { params := [("b", "Box<u64>", .own)],
      nodes := [
        nd [.call 2 [.own (mv (B "b"))] [] [] false] [1],
        { evs := [retUnit], reads := [{ place := B "b" }] }] },
    releaseFn "Box<u64>"] }

-- Every function's invariants are judged, not those of the first alone.
#guard rules second == [("OWN-17", 1)]

end Ends

/-! ## Reads inside a term -/

/-- The reads of a step, by name and whether they go through a reference. -/
def stepReads (s : ProofUse) : List (String × Bool) := s.readUses.map fun u => (u.root, u.selection.isSome)

-- A subscript, a row's operands and the terms of a sum are reads of their own
-- [REL-4].
#guard stepReads (.cmp .le (.index (.deref (.name "xs")) (.deref (.name "i")))
    (.add (.name "a") (.mul (.lit 64 false 2) (.name "b")))) ==
   [("xs", true), ("i", true), ("a", false), ("b", false)]
#guard stepReads (.named "kept" [.row "imin" [] (.cons (.name "a") (.cons (.deref (.name "r")) .nil))]) ==
  [("a", false), ("r", true)]

end ClauseReadTesting
