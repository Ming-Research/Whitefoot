import Whitefoot.Attempts
import Fixtures.KeyFixture

/-! # The names a key's operands need at the event that reads them -/

namespace KeyNames
open Kernel OwnFixture OwnCounter KeyFixture

private def target := at_ "table" [.key 5]
private def bytes := at_ "data" [.range "Array<u8>" 1 2]
private def body : Body T := {
  params := [("table", "Map<u8>", .own), ("data", "Array<u8>", .own)]
  locals := [("lo", "u64", .own)]
  syms := [(1, "lo")]
  offsets := operands [(5, bytes)] }

private def testCells (primitive : Bool) : TypeCells T :=
  { cells with
    primitive := fun t => if t == "u8" then primitive else cells.primitive t
    keyed := fun t => t == "Map<Array>" || cells.keyed t
    elem := fun t => if t == "Map<Array>" then some "Option<Array>" else cells.elem t
    variants := fun t => if t == "Option<Array>" then [[], ["Array<u8>"]] else cells.variants t }

private def trial (b : Body T) (init : Bool) (e : Ev T) : Bool :=
  let es := (if init then [Ev.init "lo" (.leaf (lit (u 0)))] else []) ++ [e]
  programPlacesNamed (testCells true) (fun _ _ _ => false) [{ b with nodes := [nd es []] }]

private def inner (i : Sym) := at_ "inner" [.key i, .payload 1 0, .range "Array<u8>" 7 8]
private def nested : Body T := { body with
  params := ("inner", "Map<Array>", .own) :: body.params
  offsets := operands [(3, bytes), (4, inner 3), (5, inner 4)] }
private def saved : Body T := { body with
  params := ("k", "Range<u8>", .ref) :: body.params, syms := [(5, "k")], offsets := #[] }

#eval expectEq "only reached endpoints need to be live"
  ([body, nested].flatMap fun b =>
    [Ev.read target, .atomicBegin "v" (B "h") { guard := [target] },
     .formRange "r" target 11 12].flatMap fun e => [trial b false e, trial b true e])
  (List.replicate 6 [false, true]).flatten

#eval expectEq "literal endpoints, saved keys, unused definitions and formed endpoints"
  [trial { body with syms := [] } false (.read target), trial saved false (.read target),
   trial body false (.read (B "data")), trial body false (.formRange "r" (B "data") 1 2),
   trial body true (.formRange "r" (B "data") 1 2)]
  [true, true, true, false, true]

#eval expectEq "a key needs a direct definition or a saved byte run"
  ([body, saved, { body with offsets := #[] }].map fun b => b.offsetsFormed && keysTyped cells b target)
  [true, true, false]

private def typed (b : Body T) : Bool :=
  callsTyped cells [{ b with nodes := [nd [.read target] []] }]

#eval expectEq "the read event accepts a direct range and refuses a missing definition"
  [typed body, typed { body with syms := [] }, typed saved,
   typed { body with offsets := #[] }, typed { body with offsets := operands [(5, B "data")] }]
  [true, true, true, false, false]

-- The reader writes a borrowed parameter as a binding with a leading
-- dereference. A row's abstract parameter root cannot stand in for it.
private def namedRoot (p : RPlace T) :=
  trial { body with offsets := operands [(5, p)] } true (.read target)

#eval expectEq "a written operand needs a source root"
  [namedRoot bytes, namedRoot { bytes with root := .refParam "data" }] [true, false]

private def nestedSaved : Body T := { saved with
  params := ("inner", "Map<Array>", .own) :: saved.params
  syms := [(3, "k")], offsets := operands [(5, inner 3)], nodes := [nd [.read target] []] }

#eval expectEq "a saved dependency needs the same primitive element as a top-level key"
  ([true, false].map fun primitive =>
    let tc := testCells primitive
    (programPlacesNamed tc (fun _ _ _ => false) [nestedSaved], keysTyped tc nestedSaved (inner 3)))
  [(true, true), (false, false)]

end KeyNames
