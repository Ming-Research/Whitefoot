import Fixtures.StateCounterexamples

/-! Temporary (#1841): the state of `act` after both writes, for an actual whose own
postcondition reads a place that a call through its formal does not compare. -/

namespace ActualPostcondition

open Kernel RelProbe StateProbe

def env : StateSetting :=
  { stSetting with rowWrites := fun _ => [("p", { path := [.field "lo"] }), ("q", { path := [] })] }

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

def owed : Obligation := .holds .postcondition 0 kept none

def returned (same : Bool) : RelFrame env.toRelSetting :=
  returnFrame env [entryOf "p" (T.ref T.pair) (.ref (pl "obj")), entryOf "q" (T.ref u64) (.ref (target same))]
    (entryOf "result" u64 (o 5)) (finish same).entry (finish same).store (finish same).history

/-- The clause over the values the state after the writes gives its reads. -/
def overValues (same : Bool) : Option Bool :=
  let st := after true
  let a := finish same
  let (t, m) := st.valuesFor ["p"] (fun r => some (entryVerName r)) (some kept.readUses)
  let w := (v same).supply (m.batch env (pointFrame env st (v same) a))
  let g := frameOf env t (evalAll env w t) a.entry a.store a.history
  (kept.checkedValues env m []).map (decideStated env.toRelSetting g)

#eval ("clause over the state's values, separate and same", [false, true].map overValues)
#eval ("formed", [false, true].map fun s => ((signature s).formed, (initial s).actsFormed acts, (after s).WellFormed))
#eval ("statement failure", (statedFailure env.toRelSetting (signature true).ctx .postcondition kept).isNone)
#eval ("derived at the exit",
  IntervalTheory.derives env (exitState (signature true) (after true) "ret" owed) owed)
#eval ("entry problems, same place", problems (initial true) (start true) (v true))
#eval ("exit problems, states, separate", problems (after true) (finish false) (v false))
#eval ("exit problems, states, same place", problems (after true) (finish true) (v true))
#eval ("exit problems, silent, same place", problems (after false) (finish true) (v true))
#eval ("postcondition true, separate and same",
  [false, true].map fun s => decideStated env.toRelSetting (returned s) kept)

-- Fails on purpose, so that the check prints this file's output.
#guard false

end ActualPostcondition
