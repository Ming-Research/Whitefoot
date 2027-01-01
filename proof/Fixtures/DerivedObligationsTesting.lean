import Fixtures.DerivedObligations

/-!
# Combined forms the derivation has to derive from a state (#1205)

`DerivedObligations.lean` takes each form of a fact by itself. Here two or
more meet in one state: a join and a field, a write under a subscript and a
range fact, a condition and a range fact. What each obligation should be is
read from the specification alone: DER-1's steps, STATE-3's and
STATE-4's versions, and REL-1's and REL-4's meaning of a relation. Beside each
obligation that DER-1 derives is a near one that is false at some arrival, which
must not be derived. The source text above a state is a sketch of it.

`limit` marks an obligation DER-1 derives and this translation does not yet;
the text above it says what is missing (LEAN-L9/1205.md, "What has no
translation"). Its expected outcome is `derived`: once the missing part is
there its guard fails, and is to be written with `derived`.
-/

namespace DerivedObligationsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)

def derived {σ : StateSetting} (st : State σ) (g : Stated) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.holds .localInvariant 0 g none)
def formedRefusal {σ : StateSetting} (st : State σ) (g : Stated) : Bool :=
  st.WellFormed && !ObligationProblem.derives st (.holds .localInvariant 0 g none)
abbrev limit {σ : StateSetting} (st : State σ) (g : Stated) := formedRefusal st g
def eq (a b : Term) : Rel := .cmp .eq a b
def lo (t : Term) : Term := .field t "lo"
def hi (t : Term) : Term := .field t "hi"
def all (x : String) (top : Term) (concl : Rel) (guards : List Rel := []) : Stated :=
  .range { name := "all", binders := [{ var := x, lo := lit 0, hi := top }], guards, concl := [concl] }
/-- Both arms of `if m < 10`, joined. -/
def small : List (Act stSetting) := [.read "vm" "m" [], .lit "ten" (u 10) u64, .row "small" "<" ["vm", "ten"] T.bool]
def ite (fork : St) (yes no : List (Act stSetting)) : St :=
  join stSetting "J" fork
    [fork.applyAll (.branch "small" true "then" :: yes), fork.applyAll (.branch "small" false "else" :: no)]

/-! ## An equality of two parts, neither of which the goal names

`requires p.lo == p.hi, p.hi <= 3; let c = p.lo;` gives `c <= 3`, and the same
of two elements. Each part is a `u64`, so REL-1's comparison is one of
integers and DER-1 writes it as an equality. -/

namespace PartEquality

def fields : St := (stateAtEntry stSetting (sig [("p", .pair, false)]
    [.rel (eq (lo (n "p")) (hi (n "p"))), .rel (le (hi (n "p")) (lit 3))])).applyAll
  [.read "v" "p" [.field "lo"], .declare "c" "c" "v" "c0"]
#guard derived fields (.rel (le (n "c") (lit 3)))
#guard !derived fields (.rel (le (n "c") (lit 2)))

def elements : St := (stateAtEntry stSetting (sig [("xs", .arr u64, false), ("ys", .arr u64, false), ("i", u64, false)]
    [.rel (lt (n "i") (len (n "xs"))), .rel (lt (n "i") (len (n "ys"))),
     .rel (eq (at_ "xs" "i") (at_ "ys" "i")), .rel (le (at_ "ys" "i") (lit 3))])).applyAll
  [.read "vi" "i" [], .read "v" "xs" [.index "vi"], .declare "c" "c" "v" "c0"]
#guard derived elements (.rel (le (n "c") (lit 3)))
#guard !derived elements (.rel (le (n "c") (lit 2)))

end PartEquality

/-! ## A value equality [REL-1]

`==` of two structs compares their corresponding integers, and of two enums or
truth values their tags too; DER-1 step 3 has it as the combination of those
comparisons. -/

namespace ValueEquality

deriving instance BEq for Der.EqShape

def pairs : St := stateAtEntry stSetting (sig [("p", .pair, false), ("q", .pair, false)]
  [.rel (eq (n "p") (n "q")), .rel (ge (lo (n "q")) (lit 5))])
#guard derived pairs (.rel (ge (lo (n "p")) (lit 5)))
#guard !derived pairs (.rel (ge (hi (n "p")) (lit 6)))

def flags : St := stateAtEntry stSetting (sig [("a", .bool, false), ("b", .bool, false)]
  [.rel (eq (n "a") (n "b")), .rel (.isV (n "a") false "True")])
#guard derived flags (.rel (.isV (n "b") false "True"))
#guard !derived flags (.rel (.isV (n "b") false "False"))

/-- `let q = p;`, and `q == p` as the goal. A goal needs the converse of what a
fact does, that values whose compared parts agree are equal: the law
`equal_values` of `StateLaws`. -/
def copied : St := (stateAtEntry stSetting (sig [("p", .pair, false), ("r", .pair, false)])).applyAll
  [.read "v" "p" [], .declare "q" "q" "v" "q0"]
#guard derived copied (.rel (eq (n "q") (n "p")))
#guard !derived copied (.rel (eq (n "q") (n "r")))

def whole : Rel := eq (n "p") (n "r")
def differ : Rel := .cmp .ne (n "p") (n "r")
def two (ty : T) (reqs : List Rel) : St :=
  stateAtEntry stSetting (sig [("p", ty, false), ("r", ty, false)] (reqs.map .rel))
/-- `p` and `r` agree in the named fields. -/
def agree (fields : List String) : St := two .pair (fields.map fun f => eq (.field (n "p") f) (.field (n "r") f))

/-! Every field counts, `secret`, which no code outside its module reads, among them. -/

#guard derived (agree ["lo", "hi", "secret"]) (.rel whole)
#guard !derived (agree ["hi", "secret"]) (.rel whole)
#guard !derived (agree ["lo", "secret"]) (.rel whole)
#guard !derived (agree ["lo", "hi"]) (.rel whole)
#guard derived (two .pair [.cmp .ne (hi (n "p")) (hi (n "r"))]) (.rel differ)
#guard !derived (two .pair []) (.rel differ)
#guard !derived (two .pair [.cmp .ne (hi (n "p")) (hi (n "r"))]) (.rel whole)

/-- `p unchanged` between two versions whose fields all agree is not what `==` of
them is: DER-1 does not open it. -/
def kept : Stated := .rel (.paired (n "p") (n "r"))
#guard !derived (agree ["lo", "hi", "secret"]) kept

/-! Two enums are equal where both hold one variant and its payloads agree. -/

def holds_ (x v : String) : Rel := .isV (n x) false v
def sameLoad (v f : String) : Rel := eq (.payload (n "p") v f) (.payload (n "r") v f)
def insns (reqs : List Rel) : St := two .insn reqs
def branches : List Rel := [holds_ "p" "Branch", holds_ "r" "Branch"]
#guard derived (insns (branches ++ [sameLoad "Branch" "t", sameLoad "Branch" "c"])) (.rel whole)
#guard !derived (insns (branches ++ [sameLoad "Branch" "t"])) (.rel whole)
#guard !derived (insns (branches ++ [sameLoad "Branch" "c"])) (.rel whole)
#guard derived (insns [holds_ "p" "Halt", holds_ "r" "Halt"]) (.rel whole)
#guard !derived (insns [holds_ "p" "Halt"]) (.rel whole)
#guard !derived (insns [holds_ "p" "Jump", holds_ "r" "Jump"]) (.rel whole)
#guard !derived (insns [holds_ "p" "Halt", holds_ "r" "Jump"]) (.rel whole)
#guard derived (insns [holds_ "p" "Halt", holds_ "r" "Jump"]) (.rel differ)
#guard !derived (insns []) (.rel whole)
#guard !derived (insns []) (.rel differ)

/-! Beside another relation of a truth value. -/

def fewKnown : St := agree ["lo", "hi"]
def allKnown : St := agree ["lo", "hi", "secret"]
def secretDiffers : St := two .pair [.cmp .ne (.field (n "p") "secret") (.field (n "r") "secret")]
#guard derived allKnown (.rel (.truth2 .band whole (eq (lo (n "p")) (lo (n "r")))))
#guard !derived fewKnown (.rel (.truth2 .band whole (eq (lo (n "p")) (lo (n "r")))))
#guard derived allKnown (.rel (.truth2 .bor whole (eq (lo (n "p")) (lit 3))))
#guard !derived fewKnown (.rel (.truth2 .bor whole (eq (lo (n "p")) (lit 3))))
#guard derived secretDiffers (.rel (.truth1 .bnot whole))
#guard !derived fewKnown (.rel (.truth1 .bnot whole))

/-- `forall (k in 0..xs.len): xs[k] == ys[k]` from the clauses of the fields. -/
def rows (fields : List String) : St :=
  stateAtEntry stSetting (sig [("xs", .arr .pair, false), ("ys", .arr .pair, false)]
    (.rel (eq (len (n "xs")) (len (n "ys"))) ::
      fields.map fun f => all "k" (len (n "xs")) (eq (.field (at_ "xs" "k") f) (.field (at_ "ys" "k") f))))
def sameRows : Stated := all "k" (len (n "xs")) (eq (at_ "xs" "k") (at_ "ys" "k"))
#guard derived (rows ["lo", "hi", "secret"]) sameRows
#guard !derived (rows ["lo", "secret"]) sameRows

/-- The ends of a chain of equalities, each stated as its flag says. -/
def chain (flips : List Bool) (names : List String := ["a", "b", "c", "d", "e"]) : St :=
  stateAtEntry stSetting (sig (names.map fun x => (x, .insn, false))
    (((names.zip (names.drop 1)).zip flips).map fun ((x, y), f) => .rel (if f then eq (n y) (n x) else eq (n x) (n y))))
#guard derived (chain [false, false, false, false]) (.rel (eq (n "a") (n "e")))
#guard derived (chain [true, false, true, false]) (.rel (eq (n "e") (n "a")))
#guard !derived (chain [false, false, false]) (.rel (eq (n "a") (n "e")))

/-! What has no comparison: a value not known to be of its type, a type with a
part that is neither a field nor a payload, and a type with more parts than are
listed. -/

/-- `v` and `w` agree in every field; `known` are those known to hold a `Pair`. -/
def valuesOf (known : List String) : Bool :=
  let st := (two .pair []).applyAll [.read "v" "p" [], .read "w" "r" []]
  ObligationProblem.derivesValues st known (["lo", "hi", "secret"].map fun f => .rel (eq (.field (n "v") f) (.field (n "w") f)))
    (.rel (eq (n "v") (n "w")))
#guard valuesOf ["v", "w"]
#guard !valuesOf ["v"]

def shapeOf (ty : T) (left : Nat := ObligationProblem.shapeMost) : Option (Der.EqShape × Nat) :=
  let E : ObligationProblem.Env stSetting := { st := agree [], typed := [], labels :=
    [.field "lo", .field "hi", .field "secret", .tag, .payload "Jump" "t", .payload "Branch" "t", .payload "Branch" "c"] }
  (E.shapeOf left left ty).toOption

open Der.EqShape in
#guard (shapeOf .pair).map (·.1) == some (field 0 int (field 1 int (field 2 int empty)))
open Der.EqShape in
#guard (shapeOf .insn).map (·.1) ==
  some (field 3 int (payload 3 0 (field 4 int empty) (payload 3 1 (field 5 int empty) (payload 3 1 (field 6 int empty) empty))))
#guard (shapeOf .pair 4).isSome
#guard (shapeOf .pair 3).isNone
#guard (shapeOf (.arr u64)).isNone

end ValueEquality

/-! ## A fact learned in one arm, read where the join's choice is settled

`let ok = 0; if m < 10 { check(xs, i); set ok = 1; }`, then
`if ok == 1 { .. xs[i] .. }`: `ok` leaves the first arm alone (step 4), so
what that arm's facts state holds, a range fact as a plain one [STATE-1]. -/

namespace ArmFact

def entry : St := (stateAtEntry stSetting (sig [("xs", .arr u64, false), ("i", u64, false), ("m", u64, false)]
  [.rel (lt (n "i") (len (n "xs")))])).applyAll ([.read "vi" "i" [], .read "vx" "xs" []] ++ small)
def check (s : Stated) (ps : List String) : CallInfo stSetting :=
  { callee := "check", contract := { params := ps, result := "result", requires := [], ensures := [{ route := none, body := s }] },
    ctx := { params := [("a", .arr u64), ("j", u64)].filter fun p => ps.contains p.1 },
    values := [("a", "vx"), ("j", "vi")].filter fun p => ps.contains p.1,
    result := "got", resultTy := u64, site := "call check" }
def after (s : Stated) (ps : List String) : St :=
  let yes := (callContinuation stSetting (entry.applyAll [.branch "small" true "then"]) (check s ps)).applyAll
    [.lit "one" (u 1) u64, .declare "ok" "ok" "one" "ok1"]
  let no := entry.applyAll [.branch "small" false "else", .lit "zero" (u 0) u64, .declare "ok" "ok" "zero" "ok2"]
  join stSetting "J" entry [yes, no]
/-- The edge on which `0 < ok`. -/
def taken (st : St) : St := st.applyAll
  [.read "vok" "ok" [], .lit "none" (u 0) u64, .row "was" "<" ["none", "vok"] T.bool, .branch "was" true "if"]
def plain : St := after (.rel (le (at_ "a" "j") (lit 5))) ["a", "j"]
def ranged : St := after (all "k" (len (n "a")) (le (at_ "a" "k") (lit 5))) ["a"]
def goal (z : Int) : Stated := .rel (le (at_ "xs" "i") (lit z))

#guard derived (taken plain) (goal 5)
#guard !derived plain (goal 5)
-- The state holds the range fact, under the first input.
#guard ranged.facts.any fun f => f.cond == [⟨"J", 0⟩] && match f.stated with | .range _ => true | _ => false
#guard derived (taken ranged) (goal 5)
#guard !derived (taken ranged) (goal 4)
#guard !derived ranged (goal 5)

end ArmFact

/-! ## Each arm fills the array it leaves

`let t = if m < 10 { array_filled(2) } else { array_filled(3) };`: whichever
arm ran, each element is at most 3. Each arm's range fact holds under that
arm's input, so an instance of it takes part only once the literals entail which
input was taken. What a case of the join says holds under its input, the
branch's condition among it, so to try the condition's two cases leaves one
input each, and the instance of that arm takes part. The bound 2 is refused, for
the second arm fills with 3, and so is the bound 3 where the first fills with
4. -/

namespace ArmsFill

def fill (v res site : String) : CallInfo stSetting :=
  { DerivedObligations.Filled.call with values := [("value", v)], result := res, site }
def entry : St := (stateAtEntry stSetting (sig [("m", u64, false)])).applyAll
  (small ++ [.lit "two" (u 2) u64, .lit "three" (u 3) u64, .lit "four" (u 4) u64])
def filled (first : String) : St := join stSetting "J" entry
  [(callContinuation stSetting (entry.applyAll [.branch "small" true "then"]) (fill first "f1" "call 1")).applyAll
      [.declare "t" "t" "f1" "t1"],
   (callContinuation stSetting (entry.applyAll [.branch "small" false "else"]) (fill "three" "f2" "call 2")).applyAll
      [.declare "t" "t" "f2" "t2"]]
def st : St := filled "two"
def one : Term := .index (n "t") (lit 1)

#guard derived st (.rel (eq (len (n "t")) (lit 4)))
#guard derived st (.rel (le one (lit 3)))
#guard !derived st (.rel (le one (lit 2)))
#guard !derived (filled "four") (.rel (le one (lit 3)))

end ArmsFill

/-! ## Ranges over rows

`requires forall in_row(i in 0..rows.len, j in 0..rows[i].len): rows[i][j] <= 5`.
The second range's end reads `rows[i]`, which the first range makes defined
[REL-4]. -/

namespace Rows

def rows : T := .arr (.arr u64)
def cell (i j : String) : Term := .index (at_ "rows" i) (n j)
def cells (z : Int) : Stated :=
  .range { name := "cells", guards := [], concl := [le (cell "i" "j") (lit z)],
           binders := [{ var := "i", lo := lit 0, hi := len (n "rows") },
                       { var := "j", lo := lit 0, hi := len (at_ "rows" "i") }] }
def st : St := stateAtEntry stSetting (sig [("rows", rows, false), ("a", u64, false), ("b", u64, false)]
  [cells 5, .rel (lt (n "a") (len (n "rows"))), .rel (lt (n "b") (len (at_ "rows" "a")))])

#guard derived st (.rel (le (cell "a" "b") (lit 5)))
#guard !derived st (.rel (le (cell "a" "b") (lit 4)))
#guard derived st (cells 5)
#guard !derived st (cells 4)

/-- One row, its end defined by a requirement. -/
def row (z : Int) : Stated := all "j" (len (at_ "rows" "a")) (le (cell "a" "j") (lit z))
def one : St := stateAtEntry stSetting (sig [("rows", rows, false), ("a", u64, false)]
  [.rel (lt (n "a") (len (n "rows"))), row 5])
#guard derived one (row 5)
#guard !derived one (row 4)

/-- `set rows[a][b] = 9;` keeps each row's length. -/
def set_ : St := st.applyAll
  [.read "va" "a" [], .read "vb" "b" [], .lit "nine" (u 9) u64, .write "rows" [.index "va", .index "vb"] (.value "nine") "rows1"]
#guard derived set_ (.rel (lt (n "b") (len (at_ "rows" "a"))))
#guard derived set_ (.rel (eq (cell "a" "b") (lit 9)))
#guard !derived set_ (.rel (le (cell "a" "b") (lit 5)))

end Rows

/-! ## A subscript read from another array

`requires forall ok(k in 0..perm.len): perm[k] < xs.len`: the read
`xs[perm[i]]` is defined where `i < perm.len`. -/

namespace Subscripts

def through (i : String) : Term := .index (n "xs") (at_ "perm" i)
def st : St := stateAtEntry stSetting (sig [("xs", .arr u64, false), ("perm", .arr u64, false), ("i", u64, false)]
  [all "k" (len (n "perm")) (lt (at_ "perm" "k") (len (n "xs"))), .rel (lt (n "i") (len (n "perm"))),
   all "k" (len (n "xs")) (le (at_ "xs" "k") (lit 5))])
def owes (top : Term) : Obligation := .scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := top }] (through "k")

#guard ObligationProblem.derives st (.defined .localInvariant 0 (through "i"))
#guard derived st (.rel (le (through "i") (lit 5)))
#guard !derived st (.rel (le (through "i") (lit 4)))
#guard ObligationProblem.derives st (owes (len (n "perm")))
#guard !ObligationProblem.derives st (owes (.add (len (n "perm")) (lit 1)))

end Subscripts

/-! ## A computed truth value

`let both = band(x < 5, y < 9);`: DER-1 step 2 opens a truth row's result, and
a domain query's, by the relation it states, as it does a comparison's. -/

namespace TruthValues

def cfg : StateSetting :=
  { stSetting with
    rowTruth := fun r => if r == "band" then some .band else if r == "bnot" then some .bnot else none
    rowValue := fun r tys ats vs => stSetting.rowValue r (if tys.isEmpty then ats.take 1 else tys) ats vs }
def base (reqs : List Stated) : State cfg :=
  (stateAtEntry cfg
    { fn := "f", params := [("x", u64, false), ("y", u64, false)], ctx := {},
      contract := { params := ["x", "y"], result := "result", requires := reqs, ensures := [] } }).applyAll
    [.read "vx" "x" [], .read "vy" "y" [], .lit "five" (u 5) u64, .lit "nine" (u 9) u64,
     .row "x5" "<" ["vx", "five"] T.bool, .row "y9" "<" ["vy", "nine"] T.bool]
def both : State cfg :=
  (base [.rel (le (n "x") (lit 3)), .rel (le (n "y") (lit 7))]).applyAll
    [.row "v" "band" ["x5", "y9"] T.bool, .declare "b" "b" "v" "b0", .declare "a" "a" "x5" "a0"]
#guard derived both (.rel (.isV (n "a") false "True"))
#guard derived both (.rel (.isV (n "b") false "True"))
#guard !derived both (.rel (.isV (n "b") false "False"))

/-- Two exits passed the comparison x < 5, the third assigned y < 9.
Only one input is feasible, but all three supply a version of b. -/
private def conditionalTruth (reverse : Bool) (input : Nat) : Bool :=
  let fork := base [.rel (le (n "x") (lit 3))]
  let namesX := fun (f : Fact) => f.source == .type && f.stated.names.contains "x5"
  let fork := { fork with facts := fork.facts.filter (!namesX ·),
                          nodes := fork.nodes.filter (·.name != "x5") }
  let inputs := (if reverse then [1, 0, 2] else [0, 1, 2]).map fun i =>
    let st := if i == 2 then fork else fork.applyAll [.row "x5" "<" ["vx", "five"] T.bool]
    let st := st.applyAll [.declare "b" "b" (if i == 2 then "y9" else "x5") s!"b{i}"]
    if i == input then st else st.addFact s!"out{i}" [] (.rel (lt (n "five") (n "five"))) .branch
  let live := joinInputs inputs
  let st := joinVersions "pick" inputs [("b", "b0")] (joinBase "pick" fork inputs live live (inputs.headD fork))
  let st := st.applyAll [.read "vb" "b" []]
  let goal := Stated.rel (.isV (n "vb") false "True")
  let E := ObligationProblem.envOf st [] [] st.facts [] false goal
  -- Checking only b on the bypass would miss an unconditional link on x5.
  let guarded := (st.node? "x5").any fun node =>
    let defs := ObligationProblem.orNone (ObligationProblem.truthTr E node)
    (ObligationProblem.distinctTruths defs).length == 1 &&
    match ObligationProblem.tagTr E node with
    | .error _ => false
    | .ok links =>
      links.length == 2 && (st.facts.filter namesX).all fun fact =>
        match ObligationProblem.condTr E fact.cond with
        | .ok ls => !ls.isEmpty && links.any fun link => link.1 == ls
        | .error _ => false
  guarded && (st.facts.filter namesX).length == 2 && !E.valued [] "x5" && (st.node? "x5").any E.opens &&
    st.WellFormed && !derived st (.rel (.isV (n "b") false "False")) &&
    (derived st (.rel (.isV (n "b") false "True")) == (input != 2))

#guard conditionalTruth false 0
#guard conditionalTruth false 1
#guard conditionalTruth false 2
#guard conditionalTruth true 0
#guard conditionalTruth true 1
#guard conditionalTruth true 2

def not_ : State cfg :=
  (base [.rel (ge (n "x") (lit 6))]).applyAll [.row "v" "bnot" ["x5"] T.bool, .declare "b" "b" "v" "b0"]
#guard derived not_ (.rel (.isV (n "b") false "True"))
#guard !derived not_ (.rel (.isV (n "b") false "False"))

/-- `if b { .. }`, where `b` is the conjunction. -/
def taken : State cfg :=
  (base []).applyAll [.row "v" "band" ["x5", "y9"] T.bool, .declare "b" "b" "v" "b0", .branch "v" true "if"]
#guard derived taken (.rel (lt (n "x") (lit 5)))
#guard derived taken (.rel (.isV (n "b") false "True"))

/-- `let d = x /defined y; if d { .. }`. -/
def asked (on : Bool) : State cfg :=
  (base []).applyAll [.row "v" "/defined" ["vx", "vy"] T.bool, .declare "d" "d" "v" "d0", .branch "v" on "if"]
#guard derived (asked true) (.rel (.isV (n "d") false "True"))
#guard !derived (asked false) (.rel (.isV (n "d") false "True"))

/-- A query a state's row states names no type arguments (`State.statedBy`),
so its value is that at its operands' type.

`let d = 5 /defined 2;`: at constants the query has its value [OP-17]. -/
def constant (z : Int) : State cfg :=
  (base []).applyAll [.lit "z" (.int 64 false z) u64, .row "v" "/defined" ["five", "z"] T.bool, .declare "d" "d" "v" "d0"]
#guard derived (constant 2) (.rel (.isV (n "d") false "True"))
#guard !derived (constant 0) (.rel (.isV (n "d") false "True"))
#guard derived (constant 0) (.rel (.isV (n "d") false "False"))
def over (z : Int) : Stated := .rel (.bare (.row "/defined" ["u64"] (.cons (lit 5) (.cons (lit z) .nil))))
#guard derived (base []) (over 2)
#guard !derived (base []) (over 0)

/- OP-18 fixes neither operand from a trial. With a fixed divisor in
the state instead, each alternative separately implies the bound. -/
private def trialDivisor (choice : Rel) : State cfg :=
  let q := Rel.bare (.row "/defined" ["u64"] (.cons (lit 5) (.cons (n "y") .nil)))
  base [.rel choice, .rel (.truth2 .bor (.truth1 .bnot q) (le (n "x") (lit 4)))]

#guard (let st := trialDivisor (.truth2 .bor (eq (n "y") (lit 2)) (eq (n "y") (lit 3)))
        st.WellFormed && !derived st (.rel (le (n "x") (lit 4))))
#guard [2, 3].all fun z =>
  derived (trialDivisor (eq (n "y") (lit z))) (.rel (le (n "x") (lit 4)))

/-- `5 /defined y` in a requirement, `y` a value the state's facts fix: a
disjunction with it is what is left of it there, and the query asked by itself
is decided, whichever fact comes first. -/
def query : Rel := .bare (.row "/defined" ["u64"] (.cons (lit 5) (.cons (n "y") .nil)))
def implied : Stated := .rel (.truth2 .bor (.truth1 .bnot query) (.cmp .le (n "x") (lit 4)))
#guard derived (base [.rel (eq (n "y") (lit 2)), implied]) (.rel (le (n "x") (lit 4)))
#guard derived (base [implied, .rel (eq (n "y") (lit 2))]) (.rel (le (n "x") (lit 4)))
#guard !derived (base [.rel (eq (n "y") (lit 0)), implied]) (.rel (le (n "x") (lit 4)))
#guard !derived (base [implied]) (.rel (le (n "x") (lit 4)))
#guard derived (base [.rel (eq (n "y") (lit 2))]) (.rel query)
#guard derived (base [.rel (eq (n "y") (lit 0))]) (.rel (.truth1 .bnot query))
#guard !derived (base [.rel (eq (n "y") (lit 0))]) (.rel query)
#guard !derived (base []) (.rel query)

/- Inspect the two predicates emitted by the translator before and after
DER-1 selects k = 0. The guard must use truth and require production,
just as a negated query in a disjunction does. -/
open ObligationProblem in
private def selectedQuery (guarded : Bool) (z : Option Int) : Option Bool := do
  let q := Rel.bare (.row "/defined" ["u64"] (.cons (lit 5) (.cons (at_ "v" "k") .nil)))
  let bound := le (n "x") (lit 4)
  let clause := if guarded then all "k" (lit 1) bound [q]
    else all "k" (lit 1) (.truth2 .bor (.truth1 .bnot q) bound)
  let cell := Term.index (n "v") (lit 0)
  let given := match z with
    | some y => eq cell (lit y)
    | none => le cell (lit 2)
  let st := stateAtEntry stSetting (sig [("v", .arr u64, false), ("x", u64, false)]
    [.rel (eq (len (n "v")) (lit 1)), .rel given, clause])
  guard st.WellFormed
  let c ← prepareClauses st [] [] (.rel bound)
  let E := envOf c.state c.typed c.made c.state.facts [] false c.goal
  let p ← problemOf c.state c.typed [] false c.goal [] c.made
  let k ← E.doms.findIdx? fun d => d.row == "/defined" && !d.made
  let m ← E.doms.findIdx? fun d => d.row == "/defined" && d.made
  let done := (Der.complete p .negated).1
  let values := p.domainValues done.reads done.allLits
  let found := p.schemas.zipIdx.any fun (s, i) =>
    done.formed.contains (i, [Der.Affine.ofConst 0]) && s.vars.any fun b =>
    s.reads.any fun r =>
      let args := [Der.Affine.ofConst 5, Der.Affine.var r.atom]
      r.path == [.sub (.var b.atom)] && s.concls.any fun (l, needs) =>
        needs.contains (.dom m args true) &&
        (if guarded then needs.contains (.dom k args true)
         else (l.clos true).contains (.dom k args false)) &&
        done.reads.any fun atZero =>
          let xs := [Der.Affine.ofConst 5, Der.Affine.var atZero.atom]
          atZero.ver == r.ver && atZero.path == [.sub (.ofConst 0)] &&
          (done.insts.any fun inst =>
            inst.prem.contains (.dom m xs true) &&
            (if guarded then inst.prem.contains (.dom k xs true)
             else (inst.concl.clos true).contains (.dom k xs false))) &&
          (match z with
           | some y => values.contains (.dom k xs (y != 0)) && values.contains (.dom m xs true)
           | none => !(Der.domainAtoms values).any fun d => d.2 == xs)
  return found && (derived st (.rel bound) == (z == some 2))

#guard selectedQuery true (some 2) == some true
#guard selectedQuery true (some 0) == some true
#guard selectedQuery true none == some true
#guard selectedQuery false (some 2) == some true
#guard selectedQuery false (some 0) == some true
#guard selectedQuery false none == some true

/-- `let b = if m < 10 { x < 5 } else { x < 9 };` with `x <= 3`. -/
def joined : St := ite ((stateAtEntry stSetting (sig [("x", u64, false), ("m", u64, false)] [.rel (le (n "x") (lit 3))])).applyAll
    (small ++ [.read "vx" "x" [], .lit "five" (u 5) u64, .lit "nine" (u 9) u64]))
  [.row "c1" "<" ["vx", "five"] T.bool, .declare "b" "b" "c1" "b1"]
  [.row "c2" "<" ["vx", "nine"] T.bool, .declare "b" "b" "c2" "b2"]
#guard derived joined (.rel (.isV (n "b") false "True"))
#guard !derived joined (.rel (.isV (n "b") false "False"))

end TruthValues

/-! ## A conversion in a relation

`requires widen(i) <= 5` for `i: u8`: REL-2 admits a total row's result as a
value, and the same relation is owed. -/

namespace Conversion

def wide : Term := .row "widen" ["u64"] (.cons (n "i") .nil)
def st : St := stateAtEntry stSetting (sig [("i", .int 8 false, false)] [.rel (le wide (lit 5))])
#guard st.facts.any fun f => f.source == .entry
#guard derived st (.rel (le wide (lit 5)))
#guard !derived st (.rel (le wide (lit 4)))

end Conversion

/-! ## A part of a joined value -/

namespace JoinedPart

def fork : St := (stateAtEntry stSetting (sig [("m", u64, false), ("ws", .arr .pair, false), ("i", u64, false)]
    [all "k" (len (n "ws")) (ge (lo (at_ "ws" "k")) (lit 5)), .rel (lt (n "i") (len (n "ws")))])).applyAll
  (small ++ [.lit "six" (u 6) u64, .lit "seven" (u 7) u64, .lit "zero" (u 0) u64, .read "vi" "i" []])
def make (x v : String) : Act stSetting :=
  .construct x 0 [(.field "lo", v), (.field "hi", "seven"), (.field "secret", "zero")] .pair
/-- `let w = if m < 10 { Pair(lo: 6, ..) } else { Pair(lo: 7, ..) };`. -/
def st : St := ite fork [make "p1" "six", .declare "w" "w" "p1" "w1"] [make "p2" "seven", .declare "w" "w" "p2" "w2"]
#guard derived st (.rel (ge (lo (n "w")) (lit 6)))
#guard !derived st (.rel (ge (lo (n "w")) (lit 7)))

/-- `set ws[i] = w;` keeps the range fact. -/
def put : St := st.applyAll [.read "vw" "w" [], .write "ws" [.index "vi"] (.value "vw") "ws1"]
def least (z : Int) : Stated := all "k" (len (n "ws")) (ge (lo (at_ "ws" "k")) (lit z))
#guard derived put (.rel (ge (lo (at_ "ws" "i")) (lit 6)))
#guard derived put (least 5)
#guard !derived put (least 6)

/-- `let e = if m < 10 { Jump(t: 6) } else { Halt };`, then `Jump`'s arm. -/
def enum_ : St := ite fork
  [.construct "e1" 0 [(.payload "Jump" "t", "six")] .insn, .declare "e" "e" "e1" "ev1"]
  [.construct "e2" 2 [] .insn, .declare "e" "e" "e2" "ev2"]
def arm : St := enum_.applyAll [.read "ve" "e" [], .arm "ve" [.variant "Jump", .variant "Branch", .variant "Halt"] 0 "arm"]
#guard derived enum_ (.rel (.isV (n "e") true "Branch"))
#guard !derived enum_ (.rel (.isV (n "e") true "Halt"))
#guard derived arm (.rel (eq (.payload (n "e") "Jump" "t") (lit 6)))
#guard !derived arm (.rel (le (.payload (n "e") "Jump" "t") (lit 5)))
-- Only the first arm makes a `Jump`, so its branch's fact holds.
#guard derived arm (.rel (lt (n "m") (lit 10)))

end JoinedPart

/-! ## A write in one arm, a range fact and a join

The range fact is over the version before the write. An instance of it needs
that the element read there is defined [REL-4], which follows from its
subscript being below the length where that version holds a value of its type.
The state says that of no version a write replaced, but here the version that
arrives at the join is either that version or it with one element written. -/

namespace ArmWrite

def bounded (z : Int) : Stated := all "k" (len (n "xs")) (le (at_ "xs" "k") (lit z))
def fork : St := (stateAtEntry stSetting (sig [("m", u64, false), ("xs", .arr u64, false), ("i", u64, false), ("j", u64, false)]
    [bounded 5, .rel (lt (n "i") (len (n "xs"))), .rel (lt (n "j") (len (n "xs")))])).applyAll
  (small ++ [.read "vi" "i" [], .lit "one" (u 1) u64])
def st : St := ite fork [.write "xs" [.index "vi"] (.value "one") "xs1"] []
#guard derived st (.rel (le (at_ "xs" "j") (lit 5)))
#guard !derived st (.rel (le (at_ "xs" "j") (lit 4)))
#guard derived st (bounded 5)
#guard !derived st (bounded 4)

end ArmWrite

/-! ## A field of an element -/

namespace ElementField

def ordered (op : Cmp) : Stated := all "k" (len (n "ws")) (.cmp op (lo (at_ "ws" "k")) (hi (at_ "ws" "k")))
/-- `set ws[i].lo = 0;` after a range fact over both fields. -/
def st : St := (stateAtEntry stSetting (sig [("ws", .arr .pair, false), ("i", u64, false)]
    [ordered .le, .rel (lt (n "i") (len (n "ws"))), .rel (eq (hi (at_ "ws" "i")) (lit 7))])).applyAll
  [.read "vi" "i" [], .lit "zero" (u 0) u64, .write "ws" [.index "vi", .field "lo"] (.value "zero") "ws1"]
#guard derived st (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#guard derived st (.rel (eq (lo (at_ "ws" "i")) (lit 0)))
#guard derived st (ordered .le)
#guard !derived st (ordered .lt)

end ElementField

/-! ## A range fact grown by one element, as a filling loop's next input owes it -/

namespace Grown

def zero (top : Term) : Stated := all "k" top (eq (at_ "xs" "k") (lit 0))
def st : St := (stateAtEntry stSetting (sig [("xs", .arr u64, false), ("i", u64, false)]
    [zero (n "i"), .rel (lt (n "i") (len (n "xs")))])).applyAll
  [.read "vi" "i" [], .lit "z" (u 0) u64, .write "xs" [.index "vi"] (.value "z") "xs1"]
#guard derived st (zero (.add (n "i") (lit 1)))
#guard !derived st (zero (.add (n "i") (lit 2)))

end Grown

/-! ## Guards and payloads in a range fact

`requires forall small(k in 0..ops.len) when ops[k] is Branch: ops[k].Branch.c <= 9`,
then `match ops[i]`. -/

namespace Payloads

def clause (z : Int) : Stated :=
  all "k" (len (n "ops")) (le (.payload (at_ "ops" "k") "Branch" "c") (lit z)) [.isV (at_ "ops" "k") false "Branch"]
def st (arm : Nat) : St := (stateAtEntry stSetting (sig [("ops", .arr .insn, false), ("i", u64, false)]
    [clause 9, .rel (lt (n "i") (len (n "ops")))])).applyAll
  [.read "vi" "i" [], .read "op" "ops" [.index "vi"], .declare "o" "o" "op" "o0",
   .arm "op" [.variant "Jump", .variant "Branch", .variant "Halt"] arm "arm"]
#guard derived (st 1) (.rel (le (.payload (n "o") "Branch" "c") (lit 9)))
#guard !derived (st 1) (.rel (le (.payload (n "o") "Branch" "c") (lit 8)))
#guard !derived (st 0) (.rel (le (.payload (n "o") "Branch" "c") (lit 9)))
#guard derived (st 0) (clause 9)
#guard !derived (st 0) (clause 8)

end Payloads

/-! ## Reads through a reference -/

namespace References

def upto (z : Int) : Stated := all "k" (len (deref "q")) (le (.index (deref "q") (n "k")) (lit z))
/-- `q: &[u64]` of a function whose row writes `q^`, and `set q^[i] = 1;`
after a range fact over `q^`. One element: the reference leads to a value of
its type, whose parts apart from the written one are the earlier version's.
`KeptFactsTesting.lean` asks for the range fact again. -/
def st : St := (stateAtEntry stSetting { sig [("q", .ref (.arr u64), true), ("i", u64, false), ("j", u64, false)]
    [upto 5, .rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q")))] with fn := "setSecond" }).applyAll
  [.read "vi" "i" [], .lit "one" (u 1) u64, .write "q^" [.index "vi"] (.value "one") "q1"]
#guard derived st (.rel (le (.index (deref "q") (n "j")) (lit 5)))
#guard !derived st (.rel (le (.index (deref "q") (n "j")) (lit 4)))
#guard derived st (.rel (eq (.index (deref "q") (n "i")) (lit 1)))
#guard !derived st (.rel (eq (.index (deref "q") (n "j")) (lit 1)))

/-- `let r = if m < 10 { &a } else { &b };` with `a <= 3`, `b <= 4`. -/
def joined : St := ite ((stateAtEntry stSetting (sig [("m", u64, false), ("a", u64, false), ("b", u64, false)]
    [.rel (le (n "a") (lit 3)), .rel (le (n "b") (lit 4))])).applyAll small)
  [.form "ra" "a" [] (.ref u64) none, .declare "r" "r" "ra" "r1", .lit "one" (u 1) u64, .declare "x" "x" "one" "x1"]
  [.form "rb" "b" [] (.ref u64) none, .declare "r" "r" "rb" "r2", .lit "two" (u 2) u64, .declare "x" "x" "two" "x2"]
/-- `let c = r^;`. -/
def read (st : St) : St := st.applyAll [.read "vr" "r" [], .readThrough "vc" "vr" [], .declare "c" "c" "vc" "c0"]
#guard derived (read joined) (.rel (le (n "c") (lit 4)))
#guard !derived (read joined) (.rel (le (n "c") (lit 3)))
/-- On the edge where `x < 2` the first arm ran, and `r` refers to `a`
[STATE-3, DER-1 steps 2 and 4]. -/
def first : St := joined.applyAll [.read "vx" "x" [], .lit "two'" (u 2) u64, .row "f" "<" ["vx", "two'"] T.bool, .branch "f" true "if"]
#guard derived (read first) (.rel (le (n "c") (lit 3)))
#guard !derived (read first) (.rel (le (n "c") (lit 2)))

end References

/-! ## What a call leaves

A call through `&w`. `bump` writes `p^.lo` alone, and `setSecond` writes the whole
of `q^` and may promise `q^ unchanged`, which DER-1 step 2 has as one equality
of the two versions' reads [MSR-3]. -/

namespace Calls

def w : St := (stateAtEntry stSetting (sig [])).applyAll
  [.lit "six" (u 6) u64, .lit "seven" (u 7) u64, .lit "zero" (u 0) u64,
   .construct "v" 0 [(.field "lo", "six"), (.field "hi", "seven"), (.field "secret", "zero")] .pair,
   .declare "w" "w" "v" "w0", .form "rw" "w" [] (.ref .pair) none]
def call (callee p : String) (posts : List Rel) : CallInfo stSetting :=
  { callee, values := [], refs := [(p, "rw")], ctx := { params := [(p, .ref .pair)], written := [p] },
    contract := { params := [p], result := "result", requires := [], ensures := posts.map (⟨none, .rel ·⟩) },
    result := "got", resultTy := u64, site := "call" }
def bumped : St := callContinuation stSetting w (call "bump" "p" [])
#guard derived bumped (.rel (eq (hi (n "w")) (lit 7)))
#guard !derived bumped (.rel (eq (lo (n "w")) (lit 6)))

def old (t : Term) : Term := lo (.deref (.entry t))
def equal : St := callContinuation stSetting w (call "setSecond" "q" [eq (lo (deref "q")) (old (n "q"))])
def kept : St := callContinuation stSetting w (call "setSecond" "q" [.unchanged (lo (deref "q"))])
def whole : St := callContinuation stSetting w (call "setSecond" "q" [.unchanged (deref "q")])
def lost : St := callContinuation stSetting w (call "setSecond" "q" [])
#guard !derived lost (.rel (eq (lo (n "w")) (lit 6)))
#guard derived equal (.rel (eq (lo (n "w")) (lit 6)))
#guard derived kept (.rel (eq (lo (n "w")) (lit 6)))
#guard !derived kept (.rel (eq (hi (n "w")) (lit 7)))
#guard derived whole (.rel (eq (lo (n "w")) (lit 6)))
#guard derived whole (.rel (eq (hi (n "w")) (lit 7)))
#guard !derived whole (.rel (eq (lo (n "w")) (lit 5)))

end Calls

/-! ## Calls and truth values in combination

What a call keeps is kept in one arm of a join, after a second call, and by an
operation table row passed a field [STATE-3]; and a truth value computed in the
arms is an operand of a later row [DER-1 step 2]. -/

namespace CallForms

open Calls (w call)

/-- `if m < 10 { bump(p: &w); }`. -/
def inArm : St :=
  let fork := (stateAtEntry stSetting (sig [("m", u64, false)])).applyAll
    ([.lit "six" (u 6) u64, .lit "seven" (u 7) u64, .lit "zero" (u 0) u64,
      .construct "v" 0 [(.field "lo", "six"), (.field "hi", "seven"), (.field "secret", "zero")] .pair,
      .declare "w" "w" "v" "w0", .form "rw" "w" [] (.ref .pair) none] ++ small)
  join stSetting "J" fork
    [callContinuation stSetting (fork.applyAll [.branch "small" true "then"]) (call "bump" "p" []),
     fork.applyAll [.branch "small" false "else"]]
#guard derived inArm (.rel (eq (hi (n "w")) (lit 7)))
#guard !derived inArm (.rel (eq (lo (n "w")) (lit 6)))

def twice : St := callContinuation stSetting (callContinuation stSetting w (call "bump" "p" []))
  { call "bump" "p" [ge (lo (deref "p")) (lit 5)] with result := "got2", site := "call2" }
#guard derived twice (.rel (eq (hi (n "w")) (lit 7)))
#guard derived twice (.rel (ge (lo (n "w")) (lit 5)))
#guard !derived twice (.rel (ge (lo (n "w")) (lit 6)))

/-- A setting with an operation table row `tick`, which writes what its one
reference refers to. -/
def ticks : StateSetting :=
  { stSetting with
    rowOp := fun f => if f == "tick" then some "tick" else none
    rowWrites := fun f => if f == "tick" then [("p", { path := [] })] else []
    rowStored := fun _ os => some (os.map (·.2), u 0) }
/-- `tick(p: &w.lo);`, a row's call. -/
def ticked : State ticks :=
  let st : State ticks := (stateAtEntry ticks
      { fn := "f", params := [], ctx := {}, contract := { params := [], result := "result", requires := [], ensures := [] } }).applyAll
    [.lit "six" (u 6) u64, .lit "seven" (u 7) u64, .lit "zero" (u 0) u64,
     .construct "v" 0 [(.field "lo", "six"), (.field "hi", "seven"), (.field "secret", "zero")] .pair,
     .declare "w" "w" "v" "w0", .form "rl" "w" [.field "lo"] (.ref u64) none]
  callContinuation ticks st
    { callee := "tick", values := [], refs := [("p", "rl")], ctx := { params := [("p", .ref u64)], written := ["p"] },
      contract := { params := ["p"], result := "result", requires := [], ensures := [] },
      result := "got", resultTy := u64, site := "call" }
#guard ticked.nodes.any fun k => match k.kind with | .ver (.stored ..) => true | _ => false
#guard derived ticked (.rel (eq (hi (n "w")) (lit 7)))
#guard !derived ticked (.rel (eq (lo (n "w")) (lit 7)))

/-- `let d = !b;`, where each arm computed `b`, a comparison that holds. -/
def negated : State TruthValues.cfg :=
  let fork := (TruthValues.base [.rel (le (n "x") (lit 3))]).applyAll
    [.lit "ten" (u 10) u64, .row "small" "<" ["vy", "ten"] T.bool]
  let st := join TruthValues.cfg "J" fork
    [fork.applyAll [.branch "small" true "then", .row "c1" "<" ["vx", "five"] T.bool, .declare "b" "b" "c1" "b1"],
     fork.applyAll [.branch "small" false "else", .row "c2" "<" ["vx", "ten"] T.bool, .declare "b" "b" "c2" "b2"]]
  st.applyAll [.read "vb" "b" [], .row "vd" "bnot" ["vb"] T.bool, .declare "d" "d" "vd" "d0"]
#guard derived negated (.rel (.isV (n "d") false "False"))
#guard !derived negated (.rel (.isV (n "d") false "True"))

end CallForms

/-! ## A reference joined twice

`let r = if m < 10 { if k < 10 { &a } else { &b } } else { &e };` with `a <= 4`,
`b <= 3` and `e <= 4`, and `x` is 1, 2 or 3 as `r` refers to `a`, `b` or `e`. On
the edge where `x == 2`, both joins' inputs are known and `r` refers to `b`
[STATE-3, DER-1 steps 2 and 4]. `z` is what each arm copies from the same
place, a control with no reference. -/

namespace JoinedTwice

def fork : St := (stateAtEntry stSetting (sig [("m", u64, false), ("k", u64, false), ("a", u64, false),
      ("b", u64, false), ("e", u64, false)]
    [.rel (le (n "a") (lit 4)), .rel (le (n "b") (lit 3)), .rel (le (n "e") (lit 4))])).applyAll
  (small ++ [.read "vk" "k" [], .row "inner" "<" ["vk", "ten"] T.bool, .lit "one" (u 1) u64, .lit "two" (u 2) u64,
    .lit "three" (u 3) u64])
def arm (from_ num : String) : List (Act stSetting) :=
  [.form s!"r{from_}" from_ [] (.ref u64) none, .declare "r" "r" s!"r{from_}" s!"r at {from_}",
   .read s!"v{from_}" from_ [], .declare "z" "z" s!"v{from_}" s!"z at {from_}", .declare "x" "x" num s!"x at {from_}"]
def st : St :=
  let yes := fork.applyAll [.branch "small" true "then"]
  let both := join stSetting "K" yes
    [yes.applyAll (.branch "inner" true "then2" :: arm "a" "one"), yes.applyAll (.branch "inner" false "else2" :: arm "b" "two")]
  join stSetting "J" fork [both, fork.applyAll (.branch "small" false "else" :: arm "e" "three")]
def seen : St := References.read (st.applyAll
  [.read "vx" "x" [], .row "is2" "<" ["vx", "three"] T.bool, .branch "is2" true "if",
   .row "is1" "<" ["vx", "two"] T.bool, .branch "is1" false "if2", .read "vz" "z" [], .declare "y" "y" "vz" "y0"])
#guard derived (References.read st) (.rel (le (n "c") (lit 4)))
#guard !derived (References.read st) (.rel (le (n "c") (lit 3)))
#guard derived seen (.rel (eq (n "x") (lit 2)))
#guard derived seen (.rel (le (n "y") (lit 3)))
#guard derived seen (.rel (le (n "c") (lit 3)))
#guard !derived seen (.rel (le (n "c") (lit 2)))
#guard !derived seen (.rel (le (n "y") (lit 2)))

/-- The edge where `x == 3`: control did not reach the inner join, so the
values of its inputs do not bound `y` and `c`. -/
def past : St := References.read (st.applyAll
  [.read "vx" "x" [], .row "is2" "<" ["vx", "three"] T.bool, .branch "is2" false "else",
   .read "vz" "z" [], .declare "y" "y" "vz" "y0"])
#guard derived past (.rel (le (n "c") (lit 4)))
#guard !derived past (.rel (le (n "y") (lit 3)))
#guard !derived past (.rel (le (n "c") (lit 3)))

end JoinedTwice

/-! ## Three levels, and an inner join in each arm

Each `if` sets a flag of its own to 1 at the end of its first arm and to 2 at
the end of its second, after any `if` inside. Tests of the flags then settle
which input each join took: a join's cases are tried by the theory step alone,
so one case at a time has to contradict a test itself [DER-1 step 4]. Each
place has its own bound, so a value of another arm would break the
obligation [STATE-3]. -/

namespace JoinedDeep

def fork : St := (stateAtEntry stSetting (sig [("m", u64, false), ("k", u64, false), ("h", u64, false),
      ("a", u64, false), ("b", u64, false), ("e", u64, false), ("g", u64, false)]
    [.rel (le (n "a") (lit 9)), .rel (le (n "b") (lit 3)), .rel (le (n "e") (lit 2)), .rel (le (n "g") (lit 7))])).applyAll
  (small ++ [.read "vk" "k" [], .row "inner" "<" ["vk", "ten"] T.bool, .read "vh" "h" [],
    .row "inmost" "<" ["vh", "ten"] T.bool, .lit "one" (u 1) u64, .lit "two" (u 2) u64, .lit "five" (u 5) u64,
    .declare "J" "J" "five" "J0", .declare "K" "K" "five" "K0", .declare "H" "H" "five" "H0"])
/-- `if c { yes; j = 1; } else { no; j = 2; }` in the state `st`. -/
def both (j c : String) (st : St) (yes no : St → St) : St :=
  join stSetting s!"join {j}" st
    [(yes (st.applyAll [.branch c true s!"{j} then"])).applyAll [.write j [] (.value "one") s!"{j}1"],
     (no (st.applyAll [.branch c false s!"{j} else"])).applyAll [.write j [] (.value "two") s!"{j}2"]]
/-- `r = &x; z = x;`. -/
def takes (x : String) (st : St) : St := st.applyAll
  [.form s!"r{x}" x [] (.ref u64) none, .declare "r" "r" s!"r{x}" s!"r at {x}",
   .read s!"v{x}" x [], .declare "z" "z" s!"v{x}" s!"z at {x}"]
/-- `if m < 10 { if k < 10 { if h < 10 { a } else { b } } else { e } } else { g }`. -/
def deep : St :=
  both "J" "small" fork
    (both "K" "inner" · (both "H" "inmost" · (takes "a") (takes "b")) (takes "e")) (takes "g")
/-- `if m < 10 { if k < 10 { a } else { b } } else { if h < 10 { e } else { g } }`. -/
def wide : St :=
  both "J" "small" fork (both "K" "inner" · (takes "a") (takes "b")) (both "H" "inmost" · (takes "e") (takes "g"))
/-- The edge where each flag is below 2 or not. -/
def seen (st : St) (flags : List (String × Bool)) : St := References.read ((flags.foldl (fun st f => st.applyAll
    [.read s!"flag {f.1}" f.1 [], .row s!"test {f.1}" "<" [s!"flag {f.1}", "two"] T.bool,
     .branch s!"test {f.1}" f.2 s!"if {f.1}"]) st).applyAll
  [.read "vz" "z" [], .declare "y" "y" "vz" "y0"])
def copied (st : St) (z : Int) : Bool := derived st (.rel (le (n "y") (lit z)))
def viaRef (st : St) (z : Int) : Bool := derived st (.rel (le (n "c") (lit z)))

/-- The innermost second arm ran: `b`. -/
def second : St := seen deep [("J", true), ("K", true), ("H", false)]
#guard copied second 3 && viaRef second 3
#guard !viaRef second 2
/-- The innermost `if` was not reached: `e`. -/
def passed : St := seen deep [("J", true), ("K", false)]
#guard copied passed 2 && viaRef passed 2
#guard !viaRef passed 1
/-- The `if` in the outer second arm: `e`. -/
def other : St := seen wide [("J", false), ("H", true)]
#guard copied other 2 && viaRef other 2
#guard !viaRef other 1

end JoinedDeep

/-! ## Combinations, with a constant -/

namespace Combined

def st : St := (stateAtEntry stSetting (sig [("x", u64, false), ("y", u64, false), ("i", u64, false), ("xs", .arr u64, false)]
    [.rel (.truth2 .bor (le (n "x") (lit 3)) (le (n "y") (lit 3))), .rel (ge (n "x") (n "N")),
     .rel (.truth2 .bxor (le (n "i") (lit 3)) (le (n "y") (lit 3))), .rel (eq (len (n "xs")) (n "N"))]))
#guard derived st (.rel (ge (n "x") (lit 8)))
#guard derived st (.rel (le (n "y") (lit 3)))
#guard derived st (.rel (ge (n "i") (lit 4)))
#guard !derived st (.rel (ge (n "i") (lit 5)))
#guard derived st (.rel (ge (.index (n "xs") (lit 7)) (lit 0)))
#guard !derived st (.rel (ge (.index (n "xs") (lit 8)) (lit 0)))

end Combined

end DerivedObligationsTesting
