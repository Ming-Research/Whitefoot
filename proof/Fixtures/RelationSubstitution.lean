import Whitefoot.State
import Fixtures.Relations

/-!
# Instances of part L7's two substitution statements

`#guard`s that put `InstanceIsSubstitution` and the call conjunct of
`OwedInstancesHold` (`Whitefoot/RelStatements.lean`) to concrete instances
at the corners where a substitution can go wrong: a read that is a bound
variable, ends in a measure or carries the entry former; an integer of another
width than the root's; a range clause's bound variable named like a
parameter, like a root an argument reads or like a const; two bound variables
of one name; an entry former over a term that is no read; a parameter written
twice; and a reference parameter. They run in the probes' setting, which gives
no integer value a measure (`tMeasure` is `none` at every `.int`), so both
statements' `IntsHaveNoMeasure` holds.

Each instance guards the statement's decidable hypotheses and that the two
sides agree. A range clause is judged with `decideStated` on both sides, so
these guards assume nothing of `RangeDecided`. Where the caller's side
holds, agreement is the statement's conclusion; where it does not, the
instance shows that the callee's side does not hold either, which is what
the proofs' simulation lemma gives (`Whitefoot/RelSubstitution.lean`).
-/

namespace RelSubstProbe

open Kernel RelProbe

/-! ## Comparisons -/

mutual
/-- Whether two values are the same tree, the widths of integers included. -/
def ownedEq : Owned → Owned → Bool
  | .int b s z, .int b' s' z' => b == b' && s == s' && z == z'
  | .float w x, .float w' x' => w == w' && x == x'
  | .unit, .unit => true
  | .handle o, .handle o' => o == o'
  | .agg h t ps, .agg h' t' ps' => h == h' && t == t' && partsEq ps ps'
  | _, _ => false

/-- Whether two parts lists are the same, in order. -/
def partsEq : Parts → Parts → Bool
  | .nil, .nil => true
  | .vacant r, .vacant r' => partsEq r r'
  | .full v r, .full v' r' => ownedEq v v' && partsEq r r'
  | _, _ => false
end

/-- Whether two values a relation reads are the same. -/
def valEq : Val → Val → Bool
  | .int a, .int b => a == b
  | .other a, .other b => ownedEq a b
  | _, _ => false

/-- Whether two types of the setting are one. -/
def sameT (a b : T) : Bool := a == b

/-- Whether a type is one, where there is one. -/
def typeIs (o : Option setting.Ty) (t : setting.Ty) : Bool :=
  match o with
  | some t' => sameT t' t
  | none => false

/-! ## InstanceIsSubstitution -/

/-- The statement's decidable hypotheses: the term is a read whose value is
the root's and whose type is the root's, no read of the relation has an entry
former, and the root's name is no bound variable. -/
def instHyps (f : RelFrame setting) (r : Rel) (arg : Term) (e : RootEntry setting) : Bool :=
  arg.isRead &&
    (match e.held, evalVal setting f arg with
     | .owned v, some w => valEq w (Val.ofOwned v)
     | _, _ => false) &&
    typeIs (typeOf setting f.tyOf arg) e.ty &&
    r.reads.all (·.hasEntry == false) && (List.lookup e.name f.bound).isNone

/-- The statement's conclusion: binding the root gives the relation the
meaning of the relation with the read in place of the root. -/
def instAgrees (f : RelFrame setting) (r : Rel) (arg : Term) (e : RootEntry setting) : Bool :=
  evalRel setting { f with roots := e :: f.roots } r == evalRel setting f (r.substMany [(e.name, arg)])

def xr : Term := n "x"

/-- Relations over the root `x`: its value, each kind of step from it, `x`
as a subscript and as a row's operand, and entry formers over terms that are
no reads, which pass the hypothesis on reads because reads are taken after
formation's form moves the former. -/
def overX : List Rel :=
  [.cmp .eq xr (lit 3), .cmp .lt xr (lit 0), .cmp .eq xr xr,
   .cmp .eq (.field xr "lo") (lit 1), .cmp .eq (len xr) (lit 3),
   .cmp .eq (.index xr (lit 0)) (lit 1), .cmp .eq (.index xr (lit 1)) (lit 2),
   .isV xr false "Branch", .isV xr true "Jump",
   .cmp .eq (.payload xr "Branch" "t") (lit 2), .cmp .eq (.payload xr "Jump" "t") (lit 1),
   .cmp .eq (.deref xr) (lit 0),
   .cmp .eq (.index (n "values") xr) (lit 10),
   .defined "+defined" xr (lit 1),
   .bare (.row "+defined" ["u64"] (args2 xr (lit 1))),
   .cmp .eq (.entry (lit 0)) (lit 0),
   .cmp .eq (.entry (.add (lit 1) (lit 2))) (lit 3),
   .cmp .eq (.index (n "values") (.entry (lit 1))) (lit 10)]

/-- The root `x` holding a value, with a type. -/
def xAs (v : Owned) (ty : T) : RootEntry setting :=
  { name := "x", root := rootOf "x", held := .owned v, ty }

/-- A frame with a bound variable `b`. -/
def boundFr : RelFrame setting := { fr with bound := [("b", 1)] }

/-- A frame whose bound variable `y` is also a root, of a type with fields. -/
def shadowFr : RelFrame setting :=
  { fr with roots := entryOf "y" .pair (.owned (pairV 1 2 3)) :: fr.roots, bound := [("y", 0)] }

/-- The instances: a frame, the read, and the root bound to its value. -/
def instances : List (RelFrame setting × Term × RootEntry setting) :=
  [ -- a bound variable, its integer held at another width
    (boundFr, n "b", xAs (.int 8 false 1) (.int 64 true)),
    -- a read that ends in a measure
    (fr, len (n "values"), xAs (.int 64 false 3) u64),
    -- a read under the entry former, an aggregate at entry
    (fr, .entry (deref "buf"), xAs (arrV [1, 2, 3]) (.arr u64)),
    -- a measure under the entry former
    (fr, .entry (len (deref "buf")), xAs (.int 64 false 3) u64),
    -- an integer of another width than the read's
    (fr, n "s", xAs (.int 8 true (-3)) (.int 64 true)),
    -- an aggregate selected by a subscript
    (fr, .index (n "code") (lit 1), xAs (branch 2 3) .insn),
    -- an integer selected through a subscript and a payload
    (fr, .payload (.index (n "code") (lit 1)) "Branch" "c", xAs (u 3) u64),
    -- a bound variable that hides a root of its name
    (shadowFr, n "y", xAs (.int 64 true 0) (.int 64 true))]

#guard instances.all fun (f, arg, e) => overX.all fun r => instHyps f r arg e
#guard instances.all fun (f, arg, e) => overX.all fun r => instAgrees f r arg e

/-! ## OwedInstancesHold at a call from `fr` -/

/-- A callee's frame at a call from `fr`: both its stores are the caller's at
the call, it has no bound variable, and its roots are its parameters. -/
def calleeOf (roots : List (RootEntry setting)) (history : setting.History := fr.history) :
    RelFrame setting :=
  { entry := fr.now, now := fr.now, history, roots }

/-- Both frames must hold the same capture, including logical slot order. -/
def refAgrees (callee : RelFrame setting) (e r : RootEntry setting) : Bool :=
  r.held.same e.held &&
    setting.refValid fr.history r.root == setting.refValid callee.history e.root

/-- What the parameter holds is what the argument gives: its value, or the
place the caller's reference root names. -/
def heldAgrees (callee : RelFrame setting) (e : RootEntry setting) (arg : Term) : Bool :=
  match e.held, arg with
  | .owned v, _ =>
    (match evalVal setting fr arg with
     | some w => valEq w (Val.ofOwned v)
     | none => false)
  | .ref _ _, .name y | .range _ _ _, .name y =>
    (match fr.lookup y with
     | some r => refAgrees callee e r
     | none => false)
  | .ref _ _, _ => false
  | .range _ _ _, _ => false

/-- `ArgsBind`'s conditions that the stores do not carry, decided: as many
arguments as parameters, no bound variable, every root of the callee a
parameter, no root named like a const, and each argument a read or a literal
of the parameter's type that gives the value the parameter holds or names the place
its reference names, with the same validity. The stores agree by
`calleeOf`. -/
def bindsB (callee : RelFrame setting) (params : List String) (args : List Term) : Bool :=
  params.length == args.length && callee.bound.isEmpty && fr.bound.isEmpty &&
    callee.roots.all (fun e => params.contains e.name) &&
    ["BIG", "N", "TABLE", "ORIGIN"].all (fun c => (callee.lookup c).isNone && (fr.lookup c).isNone) &&
    (params.zip args).all fun (x, arg) =>
      arg.isOperand &&
        (match callee.lookup x with
         | none => false
         | some e => typeIs (typeOf setting fr.tyOf arg) e.ty && heldAgrees callee e arg)

/-- Each requirement is formed at the requirement place. -/
def formedAll (ctx : PlaceCtx setting) (c : Contract) : Bool :=
  c.requires.all fun s => (statedFailure setting ctx .requirement s).isNone

/-- Each obligation the call owes holds in the caller's frame, so a
derivation that derives exactly what holds there is sound and derives it. -/
def owedHold (c : Contract) (args : List Term) : Bool :=
  (owedAtCall c args).all fun o =>
    match o with
    | .holds _ _ s _ => decideStated setting fr s
    | _ => false

/-- Each requirement's instance at the call and the requirement in the
callee's frame agree. -/
def sidesAgree (c : Contract) (args : List Term) (callee : RelFrame setting) : Bool :=
  (c.requires.zip (owedAtCall c args)).all fun (s, o) =>
    match o with
    | .holds _ _ s' _ => decideStated setting fr s' == decideStated setting callee s
    | _ => false

/-- The statement's conclusion: each requirement holds in the callee's frame. -/
def entryHolds (c : Contract) (callee : RelFrame setting) : Bool :=
  c.requires.all (decideStated setting callee)

def kParam (x : String) (v : Owned) (ty : T) : RootEntry setting :=
  { name := x, root := rootOf x, held := .owned v, ty }

def kRange (binders : List Binder) (concl : List Rel) : Stated :=
  .range { name := "r", binders, guards := [], concl }

/-- `fn f(a: [u64], n: u64) requires forall a in 0..n: a < n, forall v in
0..n: a[v] < 12`, called as `f(values, values.len)`: the first clause's bound
variable hides the parameter `a`, and the second argument ends in a measure
and is held at another width. -/
def kShadowContract : Contract :=
  { params := ["a", "n"], result := "res", ensures := [],
    requires := [kRange [{ var := "a", lo := lit 0, hi := n "n" }] [.cmp .lt (n "a") (n "n")],
                 kRange [{ var := "v", lo := lit 0, hi := n "n" }]
                   [.cmp .lt (.index (n "a") (n "v")) (lit 12)]] }
def kShadowArgs : List Term := [n "values", len (n "values")]
def kShadowCallee : RelFrame setting :=
  calleeOf [kParam "a" (arrV [3, 10, 11]) (.arr u64), kParam "n" (.int 32 false 3) u64]
def kShadowCtx : PlaceCtx setting := { params := [("a", .arr u64), ("n", u64)] }

#guard formedAll kShadowCtx kShadowContract
#guard owedHold kShadowContract kShadowArgs
#guard bindsB kShadowCallee kShadowContract.params kShadowArgs
#guard entryHolds kShadowContract kShadowCallee

/-- `fn g(a: [u64]) requires forall values in 0..a.len: a[values] < 12,
forall values in 0..a.len, values in 0..2: a[values] < 11`, called as
`g(values)`: the bound variables take the name of the root the argument
reads, so the substitution renames them, and the second clause's two bound
variables have one name. -/
def kCapture : Contract :=
  { params := ["a"], result := "res", ensures := [],
    requires := [kRange [{ var := "values", lo := lit 0, hi := len (n "a") }]
                   [.cmp .lt (.index (n "a") (n "values")) (lit 12)],
                 kRange [{ var := "values", lo := lit 0, hi := len (n "a") },
                         { var := "values", lo := lit 0, hi := lit 2 }]
                   [.cmp .lt (.index (n "a") (n "values")) (lit 11)]] }
def kCaptureArgs : List Term := [n "values"]
def kCaptureCallee : RelFrame setting := calleeOf [kParam "a" (arrV [3, 10, 11]) (.arr u64)]
def kCaptureCtx : PlaceCtx setting := { params := [("a", .arr u64)] }

#guard formedAll kCaptureCtx kCapture
#guard owedHold kCapture kCaptureArgs
#guard bindsB kCaptureCallee kCapture.params kCaptureArgs
#guard entryHolds kCapture kCaptureCallee

/-- The same with `a[values] < 10`, which holds on neither side: the caller's
instance does not hold, and neither does the callee's requirement. -/
def kCaptureFalse : Contract :=
  { kCapture with
    requires := [kRange [{ var := "values", lo := lit 0, hi := len (n "a") }]
                   [.cmp .lt (.index (n "a") (n "values")) (lit 10)]] }

#guard formedAll kCaptureCtx kCaptureFalse
#guard !owedHold kCaptureFalse kCaptureArgs
#guard sidesAgree kCaptureFalse kCaptureArgs kCaptureCallee

/-- `fn h(n: u64) requires forall N in 0..n: N < n`, called as `h(i)`: the
bound variable is named like a const. -/
def kConst : Contract :=
  { params := ["n"], result := "res", ensures := [],
    requires := [kRange [{ var := "N", lo := lit 0, hi := n "n" }] [.cmp .lt (n "N") (n "n")]] }
def kConstCallee : RelFrame setting := calleeOf [kParam "n" (u 2) u64]
def kConstCtx : PlaceCtx setting := { params := [("n", u64)], consts := ["BIG", "N", "TABLE", "ORIGIN"] }

#guard formedAll kConstCtx kConst
#guard owedHold kConst [n "i"]
#guard bindsB kConstCallee kConst.params [n "i"]
#guard entryHolds kConst kConstCallee

/-- `fn e(b: [u64]) requires b.len == 3, forall k in 0..b.len: b[k] <= 3`,
called as `e(entry(buf^))`: the argument carries the entry former, and reads
the referent's value at the function's entry. -/
def kEntry : Contract :=
  { params := ["b"], result := "res", ensures := [],
    requires := [.rel (.cmp .eq (len (n "b")) (lit 3)),
                 kRange [{ var := "k", lo := lit 0, hi := len (n "b") }]
                   [.cmp .le (.index (n "b") (n "k")) (lit 3)]] }
def kEntryArgs : List Term := [.entry (deref "buf")]
def kEntryCallee : RelFrame setting := calleeOf [kParam "b" (arrV [1, 2, 3]) (.arr u64)]
def kEntryCtx : PlaceCtx setting := { params := [("b", .arr u64)] }

#guard formedAll kEntryCtx kEntry
#guard owedHold kEntry kEntryArgs
#guard bindsB kEntryCallee kEntry.params kEntryArgs
#guard entryHolds kEntry kEntryCallee

/-- An argument whose subscript is an entry former over a literal, which is
no read: it has no value, so no frame binds a parameter to it, and the
statement says nothing of the call. -/
def kNoValueArg : Term := .index (n "values") (.entry (lit 0))

#guard (evalVal setting fr kNoValueArg).isNone
#guard !bindsB (calleeOf [kParam "a" (u 3) u64]) ["a"] [kNoValueArg]

/-- `fn d(x: u64, x: u64) requires x == 2`, called as `d(i, p.hi)`: a
parameter written twice, both arguments giving 2; the instance substitutes the
first. -/
def kTwice : Contract :=
  { params := ["x", "x"], result := "res", ensures := [],
    requires := [.rel (.cmp .eq (n "x") (lit 2))] }
def kTwiceArgs : List Term := [n "i", .field (n "p") "hi"]
def kTwiceCallee : RelFrame setting := calleeOf [kParam "x" (u 2) u64]
def kTwiceCtx : PlaceCtx setting := { params := [("x", u64), ("x", u64)] }

#guard formedAll kTwiceCtx kTwice
#guard owedHold kTwice kTwiceArgs
#guard bindsB kTwiceCallee kTwice.params kTwiceArgs
#guard entryHolds kTwice kTwiceCallee

/-- `fn m(r: &[u64]) requires r^.len == 4, forall k in 0..r^.len: r^[k] <= 4`,
called as `m(buf)`: a reference parameter, valid in both frames, naming the
place that holds four elements at the call. -/
def kRef : Contract :=
  { params := ["r"], result := "res", ensures := [],
    requires := [.rel (.cmp .eq (len (deref "r")) (lit 4)),
                 kRange [{ var := "k", lo := lit 0, hi := len (deref "r") }]
                   [.cmp .le (.index (deref "r") (n "k")) (lit 4)]] }
def kRefCallee : RelFrame setting :=
  calleeOf [{ name := "r", root := rootOf "r", held := .ref grown, ty := .ref (.arr u64) }] [rootOf "r"]
def kRefCtx : PlaceCtx setting := { params := [("r", .ref (.arr u64))] }

#guard formedAll kRefCtx kRef
#guard owedHold kRef [n "buf"]
#guard bindsB kRefCallee kRef.params [n "buf"]
#guard entryHolds kRef kRefCallee

/-- The same called as `m(stale)`, a reference that is valid in neither frame:
neither side's requirement holds. -/
def kStaleCallee : RelFrame setting :=
  calleeOf [{ name := "r", root := rootOf "r", held := .ref grown, ty := .ref (.arr u64) }] []

#guard bindsB kStaleCallee kRef.params [n "stale"]
#guard !owedHold kRef [n "stale"]
#guard sidesAgree kRef [n "stale"] kStaleCallee

/-- `fn w(s: i64) requires s < 0, s +defined 1`, called as `w(s)` with the
parameter held at 16 bits: an integer of another width than the argument's. -/
def kWidth : Contract :=
  { params := ["s"], result := "res", ensures := [],
    requires := [.rel (.cmp .lt (n "s") (lit 0)), .rel (.defined "+defined" (n "s") (n "s"))] }
def kWidthCallee : RelFrame setting := calleeOf [kParam "s" (.int 16 true (-3)) (.int 64 true)]
def kWidthCtx : PlaceCtx setting := { params := [("s", .int 64 true)] }

#guard formedAll kWidthCtx kWidth
#guard owedHold kWidth [n "s"]
#guard bindsB kWidthCallee kWidth.params [n "s"]
#guard entryHolds kWidth kWidthCallee

/-- The same called as `w(-3)`: a literal is what the call passes. One of
another value is refused, and one that does not meet the requirement is owed. -/
def kLitCallee : RelFrame setting := calleeOf [kParam "s" (.int 64 true (-3)) (.int 64 true)]

#guard owedHold kWidth [.lit 64 true (-3)]
#guard bindsB kLitCallee kWidth.params [.lit 64 true (-3)]
#guard entryHolds kWidth kLitCallee
#guard !bindsB kLitCallee kWidth.params [.lit 64 true 3]
#guard !owedHold kWidth [.lit 64 true 3]

end RelSubstProbe
