import Fixtures.DerivedObligationsTesting
import Fixtures.PartialWrites

/-! Probe: which obligations the derivation gives now. -/

namespace KeptFactsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite)

def ask {σ : StateSetting} (st : State σ) (g : Stated) : String :=
  s!"formed={st.WellFormed} derived={ObligationProblem.derives st (.holds .localInvariant 0 g none)}"
def askDefined {σ : StateSetting} (st : State σ) (t : Term) : String :=
  s!"formed={st.WellFormed} derived={ObligationProblem.derives st (.defined .localInvariant 0 t)}"

def pairActs : List (Act stSetting) :=
  [.lit "six" (u 6) u64, .lit "seven" (u 7) u64, .lit "eight" (u 8) u64, .lit "zero" (u 0) u64,
   .construct "v" 0 [(.field "lo", "six"), (.field "hi", "seven"), (.field "secret", "zero")] .pair,
   .construct "v'" 0 [(.field "lo", "six"), (.field "hi", "eight"), (.field "secret", "zero")] .pair]
def call (callee p ref : String) (ty : T) : CallInfo stSetting :=
  { callee, values := [], refs := [(p, ref)], ctx := { params := [(p, .ref ty)], written := [p] },
    contract := { params := [p], result := "result", requires := [], ensures := [] },
    result := "got", resultTy := u64, site := "call" }

/-- A reference to `w` or `z`. -/
def two : St := ite ((stateAtEntry stSetting (sig [("m", u64, false)])).applyAll
    (pairActs ++ [.declare "w" "w" "v" "w0", .declare "z" "z" "v'" "z0"] ++ small))
  [.form "rw" "w" [] (.ref .pair) none, .declare "r" "r" "rw" "r1"]
  [.form "rz" "z" [] (.ref .pair) none, .declare "r" "r" "rz" "r2"]
def twoCalled : St := callContinuation stSetting (two.applyAll [.read "vr" "r" []]) (call "bump" "p" "vr" .pair)

def small3 : List Stated := [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "j") (len (n "ws"))),
  .rel (.cmp .ne (n "i") (n "j")), .rel (eq (hi (at_ "ws" "i")) (lit 7)), .rel (eq (lo (at_ "ws" "j")) (lit 6)),
  .rel (eq (lo (at_ "ws" "i")) (lit 6)), .rel (eq (len (n "ws")) (lit 9))]
/-- `bump(p: &ws[i]);`. -/
def below : St :=
  let st := (stateAtEntry stSetting (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false)] small3)).applyAll
    [.read "vi" "i" [], .form "re" "ws" [.index "vi"] (.ref .pair) none]
  callContinuation stSetting st (call "bump" "p" "re" .pair)

def cut (_ : Unit) : St := (stateAtEntry stSetting (sig [("xs", .arr u64, false), ("k", u64, false)]
    [.rel (eq (len (n "xs")) (lit 9)), all "a" (len (n "xs")) (le (at_ "xs" "a") (lit 5)), .rel (lt (n "k") (lit 2))])).applyAll
  [.read "vk" "k" [], .lit "one" (u 1) u64, .lit "lo2" (u 2) u64, .lit "hi5" (u 5) u64,
   .formRange "rs" "rn" "xs" [] (.ref (.arr u64)) (.interval .contiguous "lo2" "hi5" none) (lit 3), .declare "s" "s" "rs" "s0"]
/-- `set s^[k] = 1;` with `s = &xs[2..5]`. -/
def through : St := (cut ()).applyAll [.through "rs" [.index "vk"] (.value "one") "xs1"]
/-- `setSecond(q: s)`. -/
def ranged : St := callContinuation stSetting (cut ()) (call "setSecond" "q" "rs" (.arr u64))

def onRef (ty : T) (reqs : List Stated) (range := false) : St :=
  stateAtEntry stSetting { sig [("v", .ref ty, true), ("i", u64, false)] reqs with
    ranges := if range then [("v", .contiguous)] else [] }
def payload : Term := .payload (deref "v") "Branch" "c"
def at4 : Stated := all "k" (lit 4) (le (.index (deref "v") (n "k")) (lit 3))

def heap : IO (List String) := do
  let text ← IO.FS.readFile "../tests/programs/heap_run.wf"
  let some src := PartialWrites.sourceOf text | return ["no parse"]
  let c := Kernel.srcCode PartialWrites.prm (PartialWrites.sp src) src
  let states := statesOf c PartialWrites.derives
  let m (x : String) : Term := .measure (.field (n "built") "inner") x
  return states.filterMap fun (p, st) =>
    if p.fn != "main" then none else
    some s!"heap {p.pos} {p.phase} {p.tag} cap4: {ask st (.rel (eq (m "cap") (lit 4)))} len0: {ask st (.rel (eq (m "len") (lit 0)))} len=at: {ask st (.rel (eq (m "len") (n "at")))}"

#eval show IO Unit from do
  let rows : List String := [
    s!"3 whole r^<=4 {ask DerivedObligationsTesting.References.joined (.rel (le (deref "r") (lit 4)))}",
    s!"3 part r^.lo==6 {ask two (.rel (eq (lo (deref "r")) (lit 6)))}",
    s!"3 part r^.hi<=8 {ask two (.rel (le (hi (deref "r")) (lit 8)))}",
    s!"3 NOT r^.hi<=7 {ask two (.rel (le (hi (deref "r")) (lit 7)))}",
    s!"4a two targets w.hi==7 {ask twoCalled (.rel (eq (hi (n "w")) (lit 7)))}",
    s!"4a two targets z.hi==8 {ask twoCalled (.rel (eq (hi (n "z")) (lit 8)))}",
    s!"4a NOT w.lo==6 {ask twoCalled (.rel (eq (lo (n "w")) (lit 6)))}",
    s!"4c ws[i].hi==7 {ask below (.rel (eq (hi (at_ "ws" "i")) (lit 7)))}",
    s!"4c ws[j].lo==6 {ask below (.rel (eq (lo (at_ "ws" "j")) (lit 6)))}",
    s!"4c len(ws)==9 {ask below (.rel (eq (len (n "ws")) (lit 9)))}",
    s!"4c NOT ws[i].lo==6 {ask below (.rel (eq (lo (at_ "ws" "i")) (lit 6)))}",
    s!"4b before xs[1]<=5 {ask (cut ()) (.rel (le (.index (n "xs") (lit 1)) (lit 5)))}",
    s!"4b through xs[1]<=5 {ask through (.rel (le (.index (n "xs") (lit 1)) (lit 5)))}",
    s!"4b through len(xs)==9 {ask through (.rel (eq (len (n "xs")) (lit 9)))}",
    s!"4b through xs[3]<=5 {ask through (.rel (le (.index (n "xs") (lit 3)) (lit 5)))}",
    s!"4b through NOT xs[3]<=1 {ask through (.rel (le (.index (n "xs") (lit 3)) (lit 1)))}",
    s!"4b call len(xs)==9 {ask ranged (.rel (eq (len (n "xs")) (lit 9)))}",
    s!"4b call xs[1]<=5 {ask ranged (.rel (le (.index (n "xs") (lit 1)) (lit 5)))}",
    s!"4b call NOT xs[3]<=5 {ask ranged (.rel (le (.index (n "xs") (lit 3)) (lit 5)))}",
    s!"5a defined payload {askDefined (onRef .insn [.rel (.isV (deref "v") false "Branch")]) payload}",
    s!"5a payload>=0 {ask (onRef .insn [.rel (.isV (deref "v") false "Branch")]) (.rel (ge payload (lit 0)))}",
    s!"5a NOT defined payload {askDefined (onRef .insn []) payload}",
    s!"5b defined v^[i] {askDefined (onRef (.arr u64) [.rel (lt (n "i") (len (deref "v")))] true) (.index (deref "v") (n "i"))}",
    s!"5b NOT defined v^[i] {askDefined (onRef (.arr u64) [] true) (.index (deref "v") (n "i"))}",
    s!"5b single place v^[i] {askDefined (onRef (.arr u64) [.rel (lt (n "i") (len (deref "v")))]) (.index (deref "v") (n "i"))}",
    s!"5c from same {ask (onRef (.arr u64) [.rel (ge (len (deref "v")) (lit 4)), at4]) at4}",
    s!"5c weaker {ask (onRef (.arr u64) [.rel (ge (len (deref "v")) (lit 4)), at4]) (all "k" (lit 4) (le (.index (deref "v") (n "k")) (lit 4)))}",
    s!"5c type bound {ask (onRef (.arr u64) [.rel (ge (len (deref "v")) (lit 4))]) (all "k" (lit 4) (ge (.index (deref "v") (n "k")) (lit 0)))}",
    s!"5c NOT type bound no length {ask (onRef (.arr u64) []) (all "k" (lit 4) (ge (.index (deref "v") (n "k")) (lit 0)))}"]
  throw (IO.userError ("PROBE\n" ++ "\n".intercalate (rows ++ (← heap))))

end KeptFactsTesting
