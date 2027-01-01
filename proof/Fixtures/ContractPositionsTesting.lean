import Fixtures.Calls

/-!
# Tests of a call's contract positions against EFF-5

EFF-5 keeps a position of a contract read "standing for its value at the call".
Each section has a callee whose requirement or postcondition reads an element
of `v` and whose row writes `w`, and a caller that passes `a` and `a[k]`, or its
own two parameters. The verdict expected is what the values the caller passed
give: the call is accepted exactly where the caller's state proves the position,
read at those values, distinct from `k`. The sentence of `spec/kernel-spec.md`
a section rests on is named there. The clauses are the relation language's
(`RelClause`), as a contract's reader gives them.

`Fixtures/CallConditions.lean` tests one position `i + 1` by this verdict and
the texts of positions that read a second parameter.
-/

namespace ContractPositionsTesting

open Kernel Probe Probe.Calls

/-! ## A state that tells every two names apart -/

/-- A name as a number, no two names one number. -/
def code (s : String) : Nat := s.toList.foldl (fun n c => n * 1114112 + c.toNat + 1) 0

def stepAt (canon : String → String) : RStep → StepR FTy
  | .field f => .field (code f)
  | .payload v f => .payload (code v) (code f)
  | .measure m => .measure (code m)
  | .part p => .part .u64 p
  | .page k => .page .u64 (.at (code (canon k)))
  | .index i => .index .u64 (.at (code (canon i)))
  | .range lo hi => .range .u64 (.at (code (canon lo))) (.at (code (canon hi)))
  | .below _ _ => .deref

/-- A caller's state that proves the pairs `facts` distinct, each value read by
the name `canon` gives it: two spellings of one value have one name. -/
def state (facts : List (String × String)) (canon : String → String := id) : OverlapAt FTy where
  tc := callCells
  pr q := match q with
    | .ne a b => facts.any fun (x, y) =>
        (a == .at (code x) && b == .at (code y)) || (a == .at (code y) && b == .at (code x))
    | _ => false
  resolve p := some (.path ⟨p.root, p.steps.map (stepAt canon)⟩)
  opened := []

/-! ## The callee and its call -/

def one : Term := .lit 64 false 1

/-- `v^[pos] == 0`. -/
def reads (pos : Term) : Stated := .rel (.cmp .eq (.index (.deref (.name "v")) pos) (.lit 64 false 0))

/-- `x^.len`. -/
def lenOf (x : String) : Term := .measure (.deref (.name x)) "len"

def needs (pos : Term) (block : ContractBlock := emptyBlock) : RelClause :=
  RelClause.ofRequires block ["i", "j", "N"] (reads pos)

/-- `h(v, w, t, u, i, j)` with the row `writes(w)`. -/
def callee (reqs : List RelClause) (ens : List RelClause := []) : Boundary FTy RelClause :=
  ⟨[refP "v", refP "w", refP "t", refP "u", valP "i", valP "j"], [.u64], [ent .writes "w" []], false, reqs,
    ens, false, false⟩

def value (x : String) : CallArg := .byValue false none [] x

/-- `h(&a, &a[k], t, u, x, y)`. -/
def args (x y : String) (v : List CodePath := [loc "a"]) (t : List CodePath := [loc "t"])
    (u : List CodePath := [loc "u"]) : List CallArg :=
  [.ref v, .ref [loc "a" [.index "k"]], .ref t, .ref u, value x, value y]

/-- Whether EFF-5 accepts the call where the caller proved each of `apart`
distinct from `k`. -/
def accepts (b : Boundary FTy RelClause) (as : List CallArg) (apart : List String) : Bool :=
  (eff5Check (state (apart.map (·, "k"))) b { callee := "h", args := as }).isNone

/-! ## EFF-5: "each index ... name takes the value its own argument supplies"

`v[i + j * 2]`, called with the caller's `j` for `i` and its `i` for `j`: both
parameters take their values at once. -/

def both : Term := .add (.name "i") (.mul (.name "j") (.lit 64 false 2))

#guard accepts (callee [needs both]) (args "j" "i") ["(j + (i * 2u64))"]
#guard !accepts (callee [needs both]) (args "j" "i") ["(i + (j * 2u64))"]
#guard !accepts (callee [needs both]) (args "j" "i") ["(i + (i * 2u64))", "(j + (j * 2u64))"]
-- One value passed for both.
#guard accepts (callee [needs both]) (args "x" "x") ["(x + (x * 2u64))"]

/-! ## A named constant or const generic stays itself -/

#guard accepts (callee [needs (.sub (.name "N") (.name "i"))]) (args "x" "y") ["(N - x)"]
#guard !accepts (callee [needs (.sub (.name "N") (.name "i"))]) (args "x" "y") ["(N - i)"]
-- A position that names no parameter is the same whatever is passed.
#guard accepts (callee [needs (.sub (.name "N") one)]) (args "x" "y") ["(N - 1u64)"]

/-! ## A field of a by-value parameter -/

#guard accepts (callee [needs (.field (.name "i") "count")]) (args "x" "y") ["x.count"]
#guard !accepts (callee [needs (.field (.name "i") "count")]) (args "x" "y") ["i.count"]

/-! ## A name an argument brings is not read as the callee's

`v[t.len - i]` with the caller's `tab[i]` for `t` and its `x` for `i`. The `i` of
`tab[i]` is the caller's. -/

def lastBut : Term := .sub (lenOf "t") (.name "i")

#guard accepts (callee [needs lastBut]) (args "x" "y" (t := [loc "tab" [.index "i"]])) ["(tab[i]#len - x)"]
#guard !accepts (callee [needs lastBut]) (args "x" "y" (t := [loc "tab" [.index "i"]])) ["(tab[x]#len - x)"]
#guard !accepts (callee [needs lastBut]) (args "x" "y" (t := [loc "tab" [.index "i"]])) ["(tab[i]#len - i)"]
-- A caller's storage that has the name of a callee's parameter.
#guard accepts (callee [needs lastBut]) (args "x" "y" (t := [loc "i"])) ["(i#len - x)"]
#guard !accepts (callee [needs lastBut]) (args "x" "y" (t := [loc "i"])) ["(x#len - x)"]

/-! ## A position that reads an element

`v[t[i]]` reads the element `t[i]` too [REL-1]. Where `t` is `a` as well, both
reads are compared with the write of `a[k]`. -/

def through : Term := .index (.deref (.name "t")) (.name "i")

#guard accepts (callee [needs through]) (args "x" "y") ["t[x]"]
#guard !accepts (callee [needs through]) (args "x" "y") ["t[i]"]
#guard accepts (callee [needs through]) (args "x" "y" (t := [loc "a"])) ["a[x]", "x"]
#guard !accepts (callee [needs through]) (args "x" "y" (t := [loc "a"])) ["a[x]"]
#guard !accepts (callee [needs through]) (args "x" "y" (t := [loc "a"])) ["x"]

/-! ## Every path of an argument's set

EFF-5: "every compared pair of overlapping paths" [REF-1]. A position that
reads two parameters, each passed two paths, is read at each choice of both. -/

def twoLengths : Term := .sub (lenOf "t") (lenOf "u")
def manyArgs : List CallArg :=
  args "x" "y" (v := [loc "a", loc "b"]) (t := [loc "c", loc "d"]) (u := [loc "e", loc "f"])
def choices : List String := ["(c#len - e#len)", "(c#len - f#len)", "(d#len - e#len)", "(d#len - f#len)"]

#guard accepts (callee [needs twoLengths]) manyArgs choices
#guard (List.range 4).all fun n => !accepts (callee [needs twoLengths]) manyArgs (choices.eraseIdx n)

/-! ## A definition of the contract block [REL-1] -/

def defined : ContractBlock := { emptyBlock with defines := [{ name := "n", rhs := .bare (.add (.name "i") one) }] }

#guard accepts (callee [needs (.name "n") defined]) (args "x" "y") ["(x + 1u64)"]
#guard !accepts (callee [needs (.name "n") defined]) (args "x" "y") ["(i + 1u64)"]

/-! ## A postcondition

"A position is kept when it depends on neither a clause-bound variable nor the
result and either lies in a requirement or is formed by arithmetic from
literals, named constants, const generics and whole by-value parameters; every
other position is widened". -/

def leaves (pos : Term) : RelClause :=
  RelClause.ofEnsures emptyBlock ["i", "j", "N"] ["r"] { route := none, body := reads pos }

#guard accepts (callee [] [leaves (.add (.name "i") one)]) (args "x" "y") ["(x + 1u64)"]
#guard !accepts (callee [] [leaves (.add (.name "i") one)]) (args "x" "y") ["(i + 1u64)"]
-- A position read from storage, a by-value parameter's field, and one formed
-- from the result are widened, so no fact about one position separates them.
#guard !accepts (callee [] [leaves (.sub (lenOf "t") one)]) (args "x" "y") ["(t#len - 1u64)"]
#guard !accepts (callee [] [leaves (.field (.name "i") "count")]) (args "x" "y") ["x.count"]
#guard !accepts (callee [] [leaves (.add (.name "r") (.name "i"))]) (args "x" "y") ["(r + x)"]
-- And so is one that a clause binds, in a requirement too.
def eachAfter : RelClause :=
  RelClause.ofRequires emptyBlock ["i", "j", "N"]
    (.range { name := "all", binders := [{ var := "b", lo := .lit 64 false 0, hi := .name "i" }], guards := [],
              concl := [.cmp .eq (.index (.deref (.name "v")) (.add (.name "b") (.name "i"))) (.lit 64 false 0)] })
#guard !accepts (callee [eachAfter]) (args "x" "y") ["(b + x)", "(b + i)"]

/-! ## A function that passes its parameters on

`outer(v, w, t, u, i, j)` has the contract and row of the callee, and calls it
with its own parameters. Its callers compared `w` with the element its own
requirement reads, at the values its call supplied, and with no other
[EFF-5, STATE-6]. -/

def par (x : String) (steps : List RStep := []) : CallArg := .ref [⟨.refParam x, steps⟩]
def onward (x : String) : List CallArg := [par "v", par "w", par "t", par "u", value x, value "j"]

def passesOn (b : Boundary FTy RelClause) (x : String) (canon : String → String := id) : Bool :=
  (callCheck [{ name := "h", boundary := b, body := none }] b (state [] canon) 0
    { callee := "h", args := onward x }).isNone

def after : Boundary FTy RelClause := callee [needs (.add (.name "i") one)]

#guard passesOn after "i"
-- The element compared was `v[i + 1]`, not `v[j + 1]`.
#guard !passesOn after "j"

def lastOfW : Boundary FTy RelClause := callee [needs (.sub (lenOf "w") one)]

/-- The state while `w`'s length is what it was at the call: a read of it now
and one at the entry are one value. -/
def unmoved (s : String) : String := s.replace "entry(w)^" "w^"

#guard passesOn lastOfW "i" unmoved
-- Once `w`'s length may have changed, `v[w.len - 1]` is another element than the
-- one the callers compared.
#guard !passesOn lastOfW "i"

/-! ## The length a reference to a page captured

REF-4: the `len` of a reference to a page "is that extent's length and does not
grow when the window grows", and OP-10: "an end placement keeps such a reference
valid". So a caller may hold two references to one page, `r1` formed before an
element was placed and `r2` after it, whose lengths differ:

    let r1 = &p.pages[0];
    place_back(window: p, value: 7);
    let r2 = &p.pages[0];
    f(v: &a, w: &a[k], r1: r1, r2: r2);

The positions `v[r1.len - 1]` and `v[r2.len - 1]` of `f`'s requirements stand for
two elements of `a`. A footprint that gives both one path has them compared
with `a[k]` as one. -/

def ranged (x : String) : BoundaryParam FTy := { refP x with mode := .rangeRef, type := .run }

def ofPages : Boundary FTy RelClause :=
  ⟨[refP "v", refP "w", ranged "r1", ranged "r2"], [], [ent .writes "w" []], false,
    [needs (.sub (lenOf "r1") one), needs (.sub (lenOf "r2") one)], [], false, false⟩

def page : CodePath := loc "p" [.page "z"]

def pageReads : List CodePath :=
  (footprint ofPages [.ref [loc "a"], .ref [loc "a" [.index "k"]], .ref [page], .ref [page]]).map (·.access.path)

#guard pageReads.length == 2
#guard pageReads.eraseDups.length == 2

/-- Whether EFF-5 accepts the call where the caller proved each of `apart`
distinct from `k`. -/
def acceptsPages (apart : List String) : Bool :=
  (eff5Check (state (apart.map (·, "k"))) ofPages
    { callee := "f", args := [.ref [loc "a"], .ref [loc "a" [.index "k"]], .ref [page], .ref [page]] }).isNone

-- Each reference's own length has to be proved apart, and the length the page
-- has at the call settles neither.
#guard acceptsPages ["(argument 2#len - 1u64)", "(argument 3#len - 1u64)"]
#guard !acceptsPages ["(argument 2#len - 1u64)"]
#guard !acceptsPages ["(argument 3#len - 1u64)"]
#guard !acceptsPages ["(p.pages[z]#len - 1u64)"]

end ContractPositionsTesting
