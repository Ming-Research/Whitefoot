import Fixtures.StateCounterexamples

/-!
Why FN-4 asks that the formal names every place an actual's contract reads,
and EFF-5 the same of a function that passes two of its reference parameters
on: the state of `act` after it writes `p.lo` and `q`, for a call where `q`
refers to `p.hi`. A clause that reads `p^.hi` gives `act`'s state a value of
that place kept from the entry, which the write through `q` changed, so a
call that did not compare the two places is one the state does not cover.
-/

namespace ActualPostcondition

open Kernel RelProbe StateProbe

def env : StateSetting :=
  { stSetting with
    -- `Pair` carries `lo <= hi`, whose read of `hi` the call would compare [REL-3, EFF-5].
    toRelSetting := { stSetting.toRelSetting with carries := fun _ => [] }
    rowWrites := fun _ => [("p", { path := [.field "lo"] }), ("q", { path := [] })] }

def kept : Stated :=
  .rel (.cmp .eq (.field (deref "p") "hi") (.field (.deref (.entry (n "p"))) "hi"))

def signature (states : Bool) : EntrySig env :=
  { fn := "act", params := [("p", T.ref T.pair, true), ("q", T.ref u64, true)],
    ctx := { params := [("p", T.ref T.pair), ("q", T.ref u64)], written := ["p", "q"] }
    contract := { params := ["p", "q"], result := "result", requires := [],
                  ensures := if states then [{ route := none, body := kept }] else [] } }

/-- The place `q` refers to: the second field of the pair, or a place of its own. -/
def target (same : Bool) : Place := if same then (pl "obj").below [1] else pl "other"

def start (same : Bool) : ArrivalAt env :=
  let s := storeOf [("obj", .owned (pairV 5 9 0)), ("other", o 9), ("p", .ref (pl "obj")), ("q", .ref (target same))]
  { store := s, entry := s, history := [rootOf "p", rootOf "q"],
    place := fun x => some (if x == "p^" then pl "obj" else if x == "q^" then target same else pl x),
    took := fun _ => none }

def acts : List (Act env) :=
  [.lit "zero" (u 0) u64, .through "&p" [.field "lo"] (.value "zero") "wp",
   .lit "one" (u 1) u64, .through "&q" [] (.value "one") "wq", .lit "ret" (u 5) u64]

def initial (states : Bool) := stateAtEntry env (signature states)
def after (states : Bool) := (initial states).applyAll acts

def finish (same : Bool) : ArrivalAt env :=
  { start same with store := storeOf (
      [("obj", .owned (pairV 0 (if same then 1 else 9) 0)), ("other", o (if same then 9 else 1)),
       ("p", .ref (pl "obj")), ("q", .ref (target same))] : List (String × Held)) }

def v (same : Bool) : SValuation :=
  { base := fun x => [("entry p^", pairV 5 9 0), ("entry q^", u 9)].lookup x,
    own := fun x => [("&p", .ref (pl "obj")), ("&q", .ref (target same))].lookup x,
    place := (start same).place, took := fun _ => none }

def problems (st : State env) (a : ArrivalAt env) (v : SValuation) : List String :=
  (checkCovers env st a v (fun _ => "")).problems

/-- `act` with a requirement alone, one that every value of the field meets. -/
def bounded : Stated := .rel (.cmp .le (.field (deref "p") "hi") (lit 18446744073709551615))
def requiring : EntrySig env :=
  { signature false with contract := { (signature false).contract with requires := [bounded] } }
def before := stateAtEntry env requiring
def afterRequiring := before.applyAll acts

/-- The clause over the values the state after the writes gives its reads. -/
def overValues (same : Bool) : Option Bool :=
  let st := after true
  let a := finish same
  let (t, m) := st.valuesFor ["p"] (fun r => some (entryVerName r)) (some kept.readUses)
  let w := (v same).supply (m.batch env (pointFrame env st (v same) a))
  let g := frameOf env t (evalAll env w t) a.entry a.store a.history
  (kept.checkedValues env m []).map (decideStated env.toRelSetting g)

#guard [false, true].all fun s => (signature s).formed && (initial s).actsFormed acts && (after s).WellFormed
#guard (statedFailure env.toRelSetting (signature true).ctx .postcondition kept).isNone
#guard (formalReads env (signature false) "p").requirements.isEmpty
#guard (formalReads env (signature true) "p").requirements.isEmpty
#guard [false, true].all fun same => [false, true].all fun s =>
  (problems (initial s) (start same) (v same)).isEmpty
-- With two places the state after the writes covers the arrival and the clause holds.
#guard (problems (after true) (finish false) (v false)).isEmpty
-- With one place the state still holds the clause, and it is false of the arrival, which the state does not cover.
#guard overValues false == some true && overValues true == some true
#guard problems (after true) (finish true) (v true) ==
  ["the root p^ disagrees with its observations or entry snapshot"]
-- With no such postcondition the state says nothing of the field and covers the same arrival.
#guard (problems (after false) (finish true) (v true)).isEmpty
-- A requirement on the field makes the same state fail for the same arrival; its fact stays true.
#guard requiring.formed && before.actsFormed acts && afterRequiring.WellFormed
#guard (problems before (start true) (v true)).isEmpty && (problems afterRequiring (finish false) (v false)).isEmpty
#guard problems afterRequiring (finish true) (v true) ==
  ["the root p^ disagrees with its observations or entry snapshot"]

end ActualPostcondition
