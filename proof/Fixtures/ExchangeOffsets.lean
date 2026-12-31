import Fixtures.CallPremises
import Fixtures.FragmentRelations
import Whitefoot.DescribeProof.Expressions.ExchangeOffsets

/-!
# A consumed index beside a selecting key set [REF-2, OP-11]

This exercises the row model. OWN-16 excludes a move of a copy index
from accepted source. A move of the set instead must stop at the use.
-/

namespace ExchangeOffsetCases

open Kernel RelProbe StateProbe Kernel.DescribeProof

private def src : Source := { aliases := [], fns := [] }
private def names := [("i", "i"), ("keys", "keys")]
private def keys := (Prelude.KeySet.mk 1 37 [[97]]).owned
private def initial := (storeOf [("i", .owned (u 0)), ("keys", .owned keys)]).beginActivation act0
private def entry := (pl "map").entry [97]
private def run := Held.range (pl "map").keyedBase [entry] [pl "keys"]

private def attempt (x : String) (k : Held → Row Unit) :=
  execRow {} (withAtom Fixture.params src act0 names 5 (moveOf x) k) initial []

private def element (h : Held) : Row Unit :=
  afterElement Fixture.params src act0 names 1 run [] h fun q =>
    if q.place == entry && q.keys == [pl "keys"] then .finish (.ret []) else .outside "wrong slot"

private def endpoint (lower : Bool) (h : Held) : Row Unit :=
  withRun none run (if lower then h else .owned (u 0)) (if lower then .owned (u 1) else h)
    fun _ => .finish (.ret [])

private def kept (k : Held → Row Unit) : Bool :=
  match attempt "i" k with
  | .ok s [.access a none] (.ret []) =>
    a.kind == .consume && a.place == pl "i" && (s.get? (pl "i")).isNone &&
      s.get? (pl "keys") == some (.owned keys) && selectorRootsLive s run && !run.endedBy (.consume a.place)
  | _ => false

private def stopped (k : Held → Row Unit) (reason : String) : Bool :=
  match attempt "keys" k with
  | .stuck why => why == reason
  | _ => false

#guard kept element && kept (endpoint true) && kept (endpoint false)
#guard run.endedBy (.consume (pl "keys"))
#guard stopped element "a subscript offset that is no u64"
#guard stopped (endpoint true) "a run endpoint that is no u64"
#guard stopped (endpoint false) "a run endpoint that is no u64"

end ExchangeOffsetCases

namespace ExchangeOffsetCases

open Kernel RelProbe StateProbe StateCounter.CallPremises

-- Losing the last holder is different from never having had one.
private def formed := (atEntry true).perform (.form "left" "i" [] (T.ref u64) none)
private def moved := (formed.perform (.read "offset" "j" [])).perform (.write "j" [] .consumed "empty")
private def bound := formed.perform (.declare "alias" "alias" "left" "bound")
private def released := bound.perform (.leave "alias")

#guard formed.temporaryReference "left" && moved.temporaryReference "left"
#guard moved.rootVer "j" == some "empty" && (moved.holdersOf "left").isEmpty
#guard !(bound.holdersOf "left").isEmpty && !bound.temporaryReference "left"
#guard (released.holdersOf "left").isEmpty && !released.temporaryReference "left"

-- Probe the direct-name case of `validReferenceSource` alone, with a supplied memo and placement.
-- This does not assert coverage or reachability of the resulting arrival.
private def directSource (target : String) : Bool :=
  let (_, a, _) := exchanging 0 1
  let memo := [(released.canon "left", some (Held.ref (pl target)))]
  validReferenceSource released { a with place := fun _ => some (pl "p") } memo "left" false

#guard directSource "xs" && !directSource "i"

end ExchangeOffsetCases
