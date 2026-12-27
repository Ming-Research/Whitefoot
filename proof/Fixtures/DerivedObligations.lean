import Fixtures.States
import Whitefoot.ObligationProblem.Derives

/-!
# Obligations the derivation derives from a state (#1205)

Each section has a state part L8's rules make, an obligation the one derivation
derives there, and its near false neighbour, which it does not derive.
-/

namespace DerivedObligations

open Kernel RelProbe StateProbe

def derived (st : St) (r : Rel) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.holds .localInvariant 0 (.rel r) none)
def derivedAll (st : St) (c : RangeClause) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.holds .localInvariant 0 (.range c) none)
def le (a b : Term) : Rel := .cmp .le a b
def lt (a b : Term) : Rel := .cmp .lt a b
def ge (a b : Term) : Rel := .cmp .ge a b
def at_ (x i : String) : Term := .index (n x) (n i)

/-! ## A length a relation states and a step reads -/

namespace Length

def st : St := (stateAtEntry stSetting (sig [("xs", .arr u64, false)] [.rel (le (len (n "xs")) (lit 8))])).applyAll
  [.measureAt "k" "xs" [] "len", .declare "m" "m" "k" "m0"]

#guard derived st (le (n "m") (lit 8))
#guard !derived st (le (n "m") (lit 7))
#guard derived st (ge (n "m") (lit 0))
#guard !ObligationProblem.derives st .falsum

end Length

/-! ## A capacity no step reads

The setting's length cell states `len <= cap`. -/

namespace Capacity

def capRel : RelSetting :=
  { RelProbe.setting with
    hasMeasure := fun t m => tHasMeasure t (if m == "cap" then "len" else m)
    measure := fun t m w => tMeasure t (if m == "cap" then "len" else m) w }
def capSetting : StateSetting :=
  { stSetting with
    toRelSetting := capRel
    measureFacts := fun _ m x k => if m == "len" then [le k (.measure x "cap")] else []
    theoryContra := ObligationProblem.contra capRel
    theorySup := ObligationProblem.sup capRel }
def st : State capSetting :=
  stateAtEntry capSetting
    { fn := "f", params := [("xs", .arr u64, false), ("i", u64, false)], ctx := {},
      contract := { params := ["xs", "i"], result := "result", requires := [.rel (lt (n "i") (len (n "xs")))],
                    ensures := [] } }
def derived (st : State capSetting) (r : Rel) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.holds .localInvariant 0 (.rel r) none)

#guard derived st (lt (n "i") (len (n "xs")))
#guard derived st (lt (n "i") (.measure (n "xs") "cap"))
#guard !derived st (lt (.add (n "i") (lit 1)) (len (n "xs")))
#guard !derived st (lt (.add (n "i") (lit 1)) (.measure (n "xs") "cap"))
-- The same of a constant bound, whose length a derivation that only compares
-- intervals reaches too.
def floor : State capSetting :=
  stateAtEntry capSetting
    { fn := "f", params := [("xs", .arr u64, false)], ctx := {},
      contract := { params := ["xs"], result := "result", requires := [.rel (le (lit 9) (len (n "xs")))], ensures := [] } }
#guard derived floor (ge (len (n "xs")) (lit 9))
#guard derived floor (ge (.measure (n "xs") "cap") (lit 9))
#guard !derived floor (ge (.measure (n "xs") "cap") (lit 10))
-- The state's own reading of its relations reaches the capacity as well.
#guard st.readMeasures.WellFormed
#guard st.readMeasures.nodes.any fun k => match k.kind with | .val (.measure _ "cap") => true | _ => false
#guard derived st.readMeasures (lt (n "i") (.measure (n "xs") "cap"))
#guard !derived st.readMeasures (lt (.add (n "i") (lit 1)) (len (n "xs")))

/-! `requires 9 <= xs.len, 5 <= ys.cap`, then `if small { xs = ys }`. One input
bounds the capacity of its `xs` only through the cell of the length, so the
join records a bound of `xs.cap` only where the state reads its relations'
measures. The derivation reaches `5 <= xs.cap` either way, by the join's two
cases. -/

def entry : State capSetting :=
  (stateAtEntry capSetting
    { fn := "f", params := [("xs", .arr u64, false), ("ys", .arr u64, false), ("m", u64, false)], ctx := {},
      contract := { params := ["xs", "ys", "m"], result := "result", ensures := [],
                    requires := [.rel (le (lit 9) (len (n "xs"))), .rel (le (lit 5) (.measure (n "ys") "cap"))] } }).applyAll
    [.read "vm" "m" [], .lit "ten" (u 10) u64, .row "small" "<" ["vm", "ten"] T.bool]
def joinOf (fork : State capSetting) : State capSetting :=
  join capSetting "J" fork
    [fork.applyAll [.branch "small" true "then", .read "vys" "ys" [], .write "xs" [] (.value "vys") "xs1"],
     fork.applyAll [.branch "small" false "else"]]

/-- Whether a fact a join recorded reads the capacity of a value it joined. -/
def boundsCap (st : State capSetting) : Bool :=
  st.facts.any fun f => f.source == .join &&
    (f.stated.names.contains "J xs value.cap" ||
      match f.stated with
      | .rel r => r.valueMeasures.any fun m => m.2 == "cap"
      | _ => false)

#guard boundsCap (joinOf entry.readMeasures)
#guard !boundsCap (joinOf entry)
#guard derived (joinOf entry.readMeasures) (ge (.measure (n "xs") "cap") (lit 5))
#guard !derived (joinOf entry.readMeasures) (ge (.measure (n "xs") "cap") (lit 6))

end Capacity

/-! ## A length only a requirement reads, over a join

`requires xs.len <= 8, ys.len <= 3`, then `if small { xs = ys }`. The fork's
relation reads the length of `xs`, so the join bounds it, and names it as a
value of the state where the state reads its relations' measures. -/

namespace JoinedLength

def entry : St := (stateAtEntry stSetting (sig [("xs", .arr u64, false), ("ys", .arr u64, false), ("m", u64, false)]
  [.rel (le (len (n "xs")) (lit 8)), .rel (le (len (n "ys")) (lit 3))])).applyAll
  [.read "vm" "m" [], .lit "ten" (u 10) u64, .row "small" "<" ["vm", "ten"] T.bool]
def joinOf (fork : St) : St :=
  join stSetting "J" fork
    [fork.applyAll [.branch "small" true "then", .read "vys" "ys" [], .write "xs" [] (.value "vys") "xs1"],
     fork.applyAll [.branch "small" false "else"]]
def st : St := joinOf entry.readMeasures
def bounded (st : St) : Bool :=
  st.facts.any fun f => f.source == .join && f.stated.names.contains "J xs value.len"

#guard bounded st
#guard !bounded (joinOf entry)
#guard derived st (le (len (n "xs")) (lit 8))
#guard !derived st (le (len (n "xs")) (lit 7))

end JoinedLength

/-! ## A field of a value just made, and one an `if` tests -/

namespace Field

def built : St := (stateAtEntry stSetting (sig [])).applyAll
  [.lit "a" (u 6) u64, .lit "b" (u 7) u64, .lit "c" (u 0) u64,
   .construct "p" 0 [(.field "lo", "a"), (.field "hi", "b"), (.field "secret", "c")] .pair,
   .declare "w" "w" "p" "w0"]

/-- The arm in which the field is no less than 5, or the other. -/
def tested (arm : Bool) : St := (stateAtEntry stSetting (sig [("w", .pair, false)])).applyAll
  [.read "lo" "w" [.field "lo"], .lit "five" (u 5) u64, .row "small" "<" ["lo", "five"] T.bool,
   .branch "small" (!arm) "if"]

#guard derived built (ge (.field (n "w") "lo") (lit 5))
#guard !derived built (ge (.field (n "w") "lo") (lit 7))
#guard derived (tested true) (ge (.field (n "w") "lo") (lit 5))
#guard !derived (tested true) (ge (.field (n "w") "lo") (lit 7))
#guard !derived (tested false) (ge (.field (n "w") "lo") (lit 5))

end Field

/-! ## A join -/

namespace Joined

def fork : St := (stateAtEntry stSetting (sig [("m", u64, false), ("c", u64, false)])).applyAll
  [.read "vm" "m" [], .read "vc" "c" [], .lit "one" (u 1) u64, .lit "two" (u 2) u64, .lit "ten" (u 10) u64,
   .row "small" "<" ["vm", "ten"] T.bool]
def a : St := fork.applyAll [.branch "small" true "then", .declare "x" "x" "one" "x1", .declare "y" "y" "ten" "y1"]
def b : St := fork.applyAll [.branch "small" false "else", .declare "x" "x" "two" "x2", .declare "y" "y" "one" "y2"]
def st : St := join stSetting "J" fork [a, b]

#guard derived st (le (n "x") (lit 2))
#guard !derived st (le (n "x") (lit 1))
-- Each input holds it: 11 after the first, and 3 after the second.
#guard derived st (le (.add (n "x") (n "y")) (lit 11))
#guard !derived st (le (.add (n "x") (n "y")) (lit 10))

/-- After the join, the arm in which `x` is the first input's. -/
def after : St := st.applyAll [.read "vx" "x" [], .row "first" "<" ["vx", "two"] T.bool, .branch "first" true "if"]

-- The first input's branch fact, conditioned on the join, holds there.
#guard derived after (lt (n "m") (lit 10))
#guard !derived st (lt (n "m") (lit 10))

end Joined

/-! ## A write under another subscript -/

namespace Written

def st (apart : Bool) : St :=
  let s := (stateAtEntry stSetting (sig [("xs", .arr u64, false), ("i", u64, false), ("j", u64, false)]
    ([.rel (lt (n "j") (len (n "xs"))), .rel (lt (n "i") (len (n "xs"))), .rel (le (at_ "xs" "j") (lit 5))] ++
      if apart then [.rel (.cmp .ne (n "i") (n "j"))] else [])))
  s.applyAll [.read "vi" "i" [], .lit "nine" (u 9) u64, .write "xs" [.index "vi"] (.value "nine") "xs1"]

#guard derived (st true) (le (at_ "xs" "j") (lit 5))
#guard !derived (st false) (le (at_ "xs" "j") (lit 5))
#guard derived (st false) (le (at_ "xs" "j") (lit 9))
#guard derived (st false) (.cmp .eq (at_ "xs" "i") (lit 9))

end Written

/-! ## A variant -/

namespace Variant

def st : St := (stateAtEntry stSetting (sig [("e", .insn, false)])).applyAll
  [.read "ve" "e" [], .arm "ve" [.variant "Jump", .variant "Branch", .variant "Halt"] 1 "arm"]

#guard derived st (.isV (n "e") false "Branch")
#guard !derived st (.isV (n "e") false "Jump")
#guard derived st (.isV (n "e") true "Jump")
-- The payload of the variant held is defined, and no other's.
#guard derived st (ge (.payload (n "e") "Branch" "c") (lit 0))
#guard !derived st (ge (.payload (n "e") "Jump" "t") (lit 0))

end Variant

/-! ## A computed comparison -/

namespace Compared

def st : St := (stateAtEntry stSetting (sig [("x", u64, false)] [.rel (le (n "x") (lit 3))])).applyAll
  [.read "vx" "x" [], .lit "five" (u 5) u64, .lit "two" (u 2) u64, .row "lt5" "<" ["vx", "five"] T.bool,
   .row "lt2" "<" ["vx", "two"] T.bool, .declare "b" "b" "lt5" "b0", .declare "c" "c" "lt2" "c0"]

#guard derived st (.isV (n "b") false "True")
#guard !derived st (.isV (n "c") false "True")

end Compared

/-! ## A range fact, a range goal and the reads of its ranges -/

namespace Range

def upto (hi : Term) (concl : Rel) : RangeClause :=
  { name := "r", binders := [{ var := "k", lo := lit 0, hi }], guards := [], concl := [concl] }
def entry : St := stateAtEntry stSetting (sig [("xs", .arr u64, false), ("i", u64, false)]
  [.range (upto (len (n "xs")) (le (at_ "xs" "k") (lit 5))), .rel (lt (n "i") (len (n "xs")))])
def written : St := entry.applyAll
  [.read "vi" "i" [], .lit "one" (u 1) u64, .write "xs" [.index "vi"] (.value "one") "xs1"]

#guard derived entry (le (at_ "xs" "i") (lit 5))
#guard !derived entry (le (at_ "xs" "i") (lit 4))
#guard derivedAll entry (upto (len (n "xs")) (le (at_ "xs" "k") (lit 6)))
#guard !derivedAll entry (upto (len (n "xs")) (le (at_ "xs" "k") (lit 4)))
#guard derivedAll written (upto (len (n "xs")) (le (at_ "xs" "k") (lit 5)))
#guard !derivedAll written (upto (len (n "xs")) (le (at_ "xs" "k") (lit 4)))

def owes (hi : Term) : Obligation :=
  .scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi }] (at_ "xs" "k")

#guard ObligationProblem.derives entry (owes (len (n "xs")))
#guard !ObligationProblem.derives entry (owes (.add (len (n "xs")) (lit 1)))

end Range

/-! ## A fact routed on a result's variant

`classify(value: x)` ensures `value <= 4` where its result is a `Jump`. -/

namespace Routed

def call : CallInfo stSetting :=
  { callee := "classify",
    contract := { params := ["value"], result := "result", requires := [],
                  ensures := [{ route := some { result := none, variant := "Jump", binds := [] }, body := .rel (le (n "value") (lit 4)) }] },
    ctx := { params := [("value", u64)], results := [("result", .insn)] },
    values := [("value", "vx")], result := "got", resultTy := .insn, site := "call classify" }
def called : St :=
  callContinuation stSetting ((stateAtEntry stSetting (sig [("x", u64, false)])).applyAll [.read "vx" "x" []]) call
def arm (k : Nat) : St :=
  called.applyAll [.arm "got" [.variant "Jump", .variant "Branch", .variant "Halt"] k "arm"]

#guard derived (arm 0) (le (n "x") (lit 4))
#guard !derived (arm 0) (le (n "x") (lit 3))
#guard !derived (arm 1) (le (n "x") (lit 4))
#guard !derived called (le (n "x") (lit 4))

end Routed

/-! ## An array a library function fills, read at one subscript (O6511)

`let counts = array_filled::<u64, 4>(value: 2_u64); let c = counts[1_u64];`,
then a call that takes `c`; and the same with `set counts[1_u64] = 3_u64;`
before the read. What is asked of `c` is what the call's requirement could
state: the value of the read, by the instance of the postcondition's range
clause, or by the write. -/

namespace Filled

def filled : RangeClause :=
  { name := "filled", binders := [{ var := "k", lo := lit 0, hi := len (n "result") }], guards := [],
    concl := [.cmp .eq (at_ "result" "k") (n "value")] }
def call : CallInfo stSetting :=
  { callee := "array_filled",
    contract := { params := ["value"], result := "result", requires := [],
                  ensures := [{ route := none, body := .rel (.cmp .eq (len (n "result")) (lit 4)) },
                              { route := none, body := .range filled }] },
    ctx := { params := [("value", u64)], results := [("result", .arr u64)] },
    values := [("value", "two")], result := "filled", resultTy := .arr u64, site := "call array_filled" }

def counts : St :=
  (callContinuation stSetting ((stateAtEntry stSetting (sig [])).applyAll [.lit "two" (u 2) u64]) call).applyAll
    [.declare "counts" "counts" "filled" "counts0", .lit "one" (u 1) u64]
def readC : List (Act stSetting) := [.read "vc" "counts" [.index "one"], .declare "c" "c" "vc" "c0"]
def st : St := counts.applyAll readC
def set_ : St := counts.applyAll ([.lit "three" (u 3) u64, .write "counts" [.index "one"] (.value "three") "counts1"] ++ readC)

#guard derived st (.cmp .eq (n "c") (lit 2))
#guard !derived st (le (n "c") (lit 1))
#guard derived set_ (.cmp .eq (n "c") (lit 3))
#guard !derived set_ (.cmp .eq (n "c") (lit 2))
#guard derived set_ (.cmp .eq (.index (n "counts") (lit 2)) (lit 2))
#guard !derived set_ (.cmp .eq (.index (n "counts") (lit 1)) (lit 2))

end Filled

/-! ## An undefined read -/

namespace Undefined

def st (bounded : Bool) : St := stateAtEntry stSetting (sig [("xs", .arr u64, false), ("i", u64, false)]
  (if bounded then [.rel (lt (n "i") (len (n "xs")))] else []))

#guard derived (st true) (ge (at_ "xs" "i") (lit 0))
#guard !derived (st false) (ge (at_ "xs" "i") (lit 0))
#guard ObligationProblem.derives (st true) (.defined .localInvariant 0 (at_ "xs" "i"))
#guard !ObligationProblem.derives (st false) (.defined .localInvariant 0 (at_ "xs" "i"))

-- A map is the same value as itself, and no other: what `P unchanged` compares
-- of a map, and what the definedness of a read of one compares.
#guard (Owned.keyed (.cell 2 .nil (.nil false))).same (.keyed (.cell 2 .nil (.nil false)))
#guard !(Owned.keyed (.cell 2 .nil (.nil false))).same (.keyed (.cell 1 .nil (.nil false)))
#guard !(Owned.keyed (.nil false)).same (.keyed (.nil true))

end Undefined

/-! ## A read through a reference parameter

`p: &[u64]`. The state's version of `p^` agrees with the store at the parts the
requirements read alone [STATE-6], so that `p^[i]` has a value comes from the
reference, which leads to a value of its type, and from the bound of `i`. In
`asked` the second requirement gives the version its reads and states nothing. -/

namespace ThroughParameter

def readAt_ : Term := .index (deref "p") (n "i")
def known (first : Rel) : St :=
  stateAtEntry stSetting (sig [("p", T.ref (.arr u64), true), ("i", u64, false)] [.rel first, .rel (le readAt_ (lit 5))])
def asked (first : Rel) : St :=
  let st := known first
  { st with facts := st.facts.filter fun k => k.id != "entry requirement 1" }

#guard (asked (lt (n "i") (len (deref "p")))).facts.length + 1 == (known (lt (n "i") (len (deref "p")))).facts.length
#guard ObligationProblem.derives (asked (lt (n "i") (len (deref "p")))) (.defined .localInvariant 0 readAt_)
#guard !ObligationProblem.derives (asked (le (n "i") (len (deref "p")))) (.defined .localInvariant 0 readAt_)
#guard derived (asked (lt (n "i") (len (deref "p")))) (ge readAt_ (lit 0))
#guard !derived (asked (lt (n "i") (len (deref "p")))) (le readAt_ (lit 5))
-- Where no clause of the function makes the read, the bound alone defines it.
#guard ObligationProblem.derives (stateAtEntry stSetting (sig [("p", T.ref (.arr u64), true), ("i", u64, false)]
  [.rel (lt (n "i") (len (deref "p")))])) (.defined .localInvariant 0 readAt_)
#guard !ObligationProblem.derives (stateAtEntry stSetting (sig [("p", T.ref (.arr u64), true), ("i", u64, false)]
  [.rel (le (n "i") (len (deref "p")))])) (.defined .localInvariant 0 readAt_)
-- With the requirement of the read.
#guard derived (known (lt (n "i") (len (deref "p")))) (le readAt_ (lit 5))
#guard !derived (known (lt (n "i") (len (deref "p")))) (le readAt_ (lit 4))
-- Relations that hold and keep the read in its type's range define it with no
-- bound of `i`. An upper bound alone does not say that the version, which is not
-- known to be typed, holds a `u64` there. A program with that requirement
-- alone is refused at the requirement [REL-4].
#guard derived (known (ge readAt_ (lit 0))) (le readAt_ (lit 5))
#guard !derived (known (le (n "i") (len (deref "p")))) (le readAt_ (lit 5))

end ThroughParameter

end DerivedObligations
