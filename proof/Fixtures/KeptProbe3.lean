import Fixtures.KeptFactsCornersTesting
namespace KeptFactsCornersTesting.Clauses2
open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived limit)
open KeptFactsTesting (defined call)
open Chains (flags iff acts)
def timed (name : String) (f : Unit → Bool) : IO Unit := do
  let a ← IO.monoMsNow
  let r ← if f () then pure "true" else pure "FALSE"
  let b ← IO.monoMsNow
  IO.println s!"T {name} {r} {b - a} ms"
/-- The parameters of this group and `reqs`, `i < ws.len`, `i < v.len` and `i < ops.len`. -/
def base (reqs : List Stated) : St := (stateAtEntry stSetting (sig ([("ws", .arr .pair, false), ("us", .arr .pair, false), ("v", .arr u64, false),
    ("g", .arr (.arr .pair), false), ("ops", .arr .insn, false), ("m", u64, false), ("i", u64, false), ("j", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    ([.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "i") (len (n "v"))), .rel (lt (n "i") (len (n "ops")))] ++ reqs))).applyAll
  (small ++ [.read "vi" "i" [], .read "vj" "j" [], .lit "one" (u 9) u64])
/-- `m` times `if .. { set x[i].f = 9; }`. -/
def times (m : Nat) (x : String) (path : List SStep) (st : St) : St :=
  (List.range m).foldl (fun st i => iff i (acts [.write x path (.value "one") s!"{x}{i}"]) id st) st
def beside (m : Nat) (st : St) : St := times m "ws" [.index "vi", .field "lo"] st
def two (concl : List Rel) (guards : List Rel) (a b : Term) : Stated :=
  .range { name := "two", guards, concl, binders := [{ var := "x", lo := lit 0, hi := a }, { var := "y", lo := lit 0, hi := b }] }
def h (x : Term) : Term := hi (.index (n "ws") x)
def l (x : Term) : Term := lo (.index (n "ws") x)
def eachW (c : Rel) (gs : List Rel := []) : Stated := all "k" (len (n "ws")) c gs

/-! Two variables. -/
def sorted (f : Term → Term) (op : Cmp := .le) : Stated :=
  two [.cmp op (f (n "x")) (f (n "y"))] [lt (n "x") (n "y")] (len (n "ws")) (len (n "ws"))
#eval timed "22" (fun _ => !derived (beside 2 (base [sorted h])) (sorted h .lt))
#eval timed "26" (fun _ => derived (beside 2 (base [sorted h, .rel (lt (n "j") (n "i"))])) (.rel (le (h (n "j")) (h (n "i")))))

/-! A read whose subscript is a read: `hi` is its own inverse. -/
def inside : Stated := eachW (lt (h (n "k")) (len (n "ws")))
def inverse : Stated := eachW (eq (h (h (n "k"))) (n "k"))
def back (op : Cmp := .eq) : Stated := .rel (.cmp op (h (h (n "i"))) (n "i"))
#eval timed "35" (fun _ => derived (beside 1 (base [inside, inverse])) (back))
/-- Two elements with one `hi` are one element. -/
def distinct : Stated := two [.cmp .ne (h (n "x")) (h (n "y"))] [.cmp .ne (n "x") (n "y")] (len (n "ws")) (len (n "ws"))
#eval timed "41" (fun _ => derived (beside 1 (base [inside, inverse])) distinct)
def owed (t : Term) : Obligation := .scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := len (n "ws") }] t
#eval timed "46" (fun _ => ObligationProblem.derives (beside 2 (base [inside])) (owed (h (h (n "k")))))

/-! Reads in guards. -/
def ifLo (z : Int) : Stated := eachW (le (h (n "k")) (lit 5)) [le (l (n "k")) (lit z)]
def secret (m : Nat) (st : St) : St := times m "ws" [.index "vi", .field "secret"] st
#eval timed "54" (fun _ => !derived (secret 3 (base [ifLo 3])) (ifLo 4))
-- A changed guard: `lo` is 9 at `i`, so the clause still holds there.
def ifHigh : Stated := eachW (le (h (n "k")) (lit 5)) [ge (l (n "k")) (lit 4)]
#eval timed "60" (fun _ => !derived (beside 2 (base [ifHigh])) ifHigh)
def except (f : Term → Term) (z : Int) : Stated := eachW (le (f (n "k")) (lit z)) [.cmp .ne (n "k") (n "i")]
#eval timed "65" (fun _ => !derived (beside 2 (base [eachW (le (l (n "k")) (lit 5))])) (except l 4))

/-! The field changed once, and steps beside it. -/
def hiOnce (st : St) : St := iff 6 (acts [.write "ws" [.index "vi", .field "hi"] (.value "one") "h6"]) id st
def bound : Stated := Elements.every hi 5
#eval timed "73" (fun _ => derived (beside 2 (hiOnce (base [bound]))) (except h 5))
#eval timed "77" (fun _ => !derived ((beside 2 (base [bound])).applyAll [.read "vj0" "us" [.index "vi"], .write "ws" [.index "vi"] (.value "vj0") "e6"]) bound)

/-! Loops. -/
def loop' (name : String) (f : String) (invs : List Stated) (st : St) : St := header stSetting (fun _ _ => false) st
  { name, writes := [("ws", { path := [.index "*", .field f] })],
    invariants := invs.map fun s => match s with | .range c => .range c | .rel r => .rel "r" r }
#eval timed "86" (fun _ => derived (beside 2 (loop' "L" "hi" [Elements.every hi 7] (beside 1 (base [bound])))) (Elements.every hi 7))

/-! Copies. -/
def hU (x : String) (z : Int) : Stated := all "k" (len (n x)) (le (hi (at_ x "k")) (lit z))
def copyOf (x y : String) (st : St) : St := st.applyAll [.read s!"v{x}'" x [], .declare y y s!"v{x}'" s!"{y}0"]
#eval timed "94" (fun _ => derived (copyOf "ws" "t" (base [bound])) (hU "t" 5))
#eval timed "98" (fun _ => derived (times 2 "t" [.index "vi", .field "hi"] (copyOf "ws" "t" (beside 1 (base [bound])))) bound)
/-- `t` is a copy of `ws`, and either subscript or read may be of the other. -/
def mixed (a b : String) : Stated := all "k" (len (n "ws")) (eq (hi (.index (n a) (hi (at_ b "k")))) (n "k"))
#eval timed "104" (fun _ => derived (copyOf "ws" "t" (beside 2 (base [inside, inverse]))) (mixed "t" "t"))
/-- `t` is `ws` with one `hi` changed: a clause with reads of both. -/
def pair_ (op : Cmp) : Stated := all "k" (len (n "ws")) (.cmp op (hi (at_ "ws" "k")) (hi (at_ "t" "k")))
def lowerCopy : St := times 2 "t" [.index "vi", .field "hi"] (copyOf "ws" "t" (base [bound]))
#eval timed "111" (fun _ => !derived lowerCopy (pair_ .eq))

/-! An element below a row, and a copied row. -/
def cellHi (z : Int) : Stated := .range { name := "cells", guards := [], concl := [le (hi (.index (at_ "g" "x") (n "y"))) (lit z)],
  binders := [{ var := "x", lo := lit 0, hi := len (n "g") }, { var := "y", lo := lit 0, hi := len (at_ "g" "x") }] }
def inG : List Stated := [.rel (lt (n "i") (len (n "g"))), .rel (lt (n "j") (len (at_ "g" "i"))), cellHi 5]
def grid (m : Nat) : St := times m "g" [.index "vi", .index "vj", .field "lo"] (base inG)
#eval timed "121" (fun _ => !derived (grid 2) (cellHi 4))
def rowOf (m : Nat) : St := (grid m).applyAll [.read "vrow" "g" [.index "vi"], .declare "t" "t" "vrow" "t0"]
#eval timed "126" (fun _ => !derived (rowOf 2) (hU "t" 4))

/-! A variant's field. -/
def pays (z : Int) : Stated := all "k" (len (n "ops")) (le (Payloads.bc (at_ "ops" "k")) (lit z)) [.isV (at_ "ops" "k") false "Branch"]
def paid (m : Nat) (f : String) : St := times m "ops" [.index "vi", .payload "Branch" f] (base [pays 5, Payloads.branch (at_ "ops" "i")])
#eval timed "134" (fun _ => !derived (paid 2 "c") (pays 5))

/-! Through a choice of two arrays, and through a parameter. -/
def to' (x : String) : List (Act stSetting) := [.form s!"r{x}" x [] (.ref (.arr .pair)) none, .declare "r" "r" s!"r{x}" s!"r at {x}"]
def either (reqs : List Stated) : St := (ite (base reqs) (to' "ws") (to' "us")).applyAll [.read "vr" "r" []]
def viaR (z : Int) : Stated := all "k" (len (deref "r")) (le (hi (.index (deref "r") (n "k"))) (lit z))
#eval timed "143" (fun _ => derived (beside 2 (either [bound, hU "us" 5])) (viaR 5))
def param (m : Nat) (step : Nat → St → St) : St := (List.range m).foldl (fun st i => iff i (step i) id st)
  ((stateAtEntry stSetting { sig ([("q", .ref (.arr .pair), true), ("m", u64, false), ("i", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [.rel (lt (n "i") (len (deref "q"))), Forwarded.every hi 5] with fn := "setSecond" }).applyAll
   (small ++ [.read "vi" "i" [], .lit "one" (u 9) u64, .form "re" "q^" [.index "vi"] (.ref .pair) none]))
def pw (i : Nat) (st : St) : St := st.applyAll [.write "q^" [.index "vi", .field "lo"] (.value "one") s!"q{i}"]
def pc (i : Nat) (st : St) : St := callContinuation stSetting st { call "bump" "p" "re" .pair with result := s!"b{i}", site := s!"call{i}" }
def same (f : Term → Term) : Stated := all "a" (len (deref "q")) (eq (f (Forwarded.item "a")) (.entry (f (Forwarded.item "a"))))
#eval timed "154" (fun _ => derived (param 2 pw) (Forwarded.every hi 5))
#eval timed "158" (fun _ => derived (param 1 pw) (same hi))
#eval timed "162" (fun _ => !derived (param 1 pw) (same lo))

/-! Reads that name no binder beside one that does. -/
def least : Stated := eachW (le (h (n "i")) (h (n "k")))
def least0 : Stated := eachW (le (h (lit 0)) (h (n "k")))
#eval timed "170" (fun _ => derived (beside 2 (base [least0])) least0)
def rel2 (op : Cmp) : Stated := eachW (.cmp op (l (n "k")) (h (n "k")))
#eval timed "175" (fun _ => derived (secret 2 (base [rel2 .lt])) (rel2 .lt))
def shifted (op : Cmp := .le) : Stated := eachW (.cmp op (h (n "k")) (h (.add (n "k") (lit 1)))) [lt (.add (n "k") (lit 1)) (len (n "ws"))]

end KeptFactsCornersTesting.Clauses2
