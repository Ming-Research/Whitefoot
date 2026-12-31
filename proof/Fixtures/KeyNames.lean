import Whitefoot.OwnProofs.KeyNames
import Fixtures.KeyFirstTesting

namespace KeyNames
open Kernel OwnFixture OwnCounter

private def target := at_ "table" [.key 5]
private def bytes := at_ "data" [.range "Array<u8>" 1 2]
private def body : Body T := {
  params := [("table", "Map<u8>", .own), ("data", "Array<u8>", .own)]
  locals := [("lo", "u64", .own)]
  syms := [(1, "lo")]
  directKeys := [(5, bytes)] }

private def trial (b : Body T) (init : Bool) (e : Ev T) : Bool :=
  let es := (if init then [Ev.init "lo" (.leaf (lit (u 0)))] else []) ++ [e]
  programPlacesNamed cells (fun _ _ _ => false) [{ b with nodes := [nd es []] }]

private def nested : Body T := { body with directKeys :=
  [(3, bytes), (4, at_ "inner" [.key 3, .range "Array<u8>" 7 8]),
   (5, at_ "outer" [.key 4, .range "Array<u8>" 9 10])] }
private def saved : Body T := { body with
  params := ("k", "Range<u8>", .ref) :: body.params, syms := [(5, "k")], directKeys := [] }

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
  ([body, saved, { body with directKeys := [] }].map fun b =>
    directKeysOrdered cells b [] b.directKeys && keysTyped cells b target)
  [true, true, false]

end KeyNames

namespace KeyNames
open Kernel OwnFixture OwnCounter

private def typed (b : Body T) : Bool :=
  callsTyped cells [{ b with nodes := [nd [.read target] []] }]

#eval expectEq "the read event accepts a direct range and refuses a missing definition"
  [typed body, typed { body with syms := [] }, typed saved,
   typed { body with directKeys := [] }, typed { body with directKeys := [(5, B "data")] }]
  [true, true, true, false, false]

-- The reader writes a borrowed parameter as a binding with a leading
-- dereference. A row's abstract parameter root cannot stand in for it.
private def namedRoot (p : RPlace T) :=
  trial { body with directKeys := [(5, p)] } true (.read target)

#eval expectEq "a written operand needs a source root"
  [namedRoot bytes, namedRoot { bytes with root := .refParam "data" }] [true, false]

end KeyNames

namespace KeyNames
open Kernel OwnFixture OwnCounter

private def testCells (primitive : Bool) : TypeCells T :=
  { cells with
    primitive := fun t => if t == "u8" then primitive else cells.primitive t
    keyed := fun t => t == "Map<Array>" || cells.keyed t
    elem := fun t => if t == "Map<Array>" then some "Option<Array>" else cells.elem t
    variants := fun t => if t == "Option<Array>" then [[], ["Array<u8>"]] else cells.variants t }

private def inner := at_ "inner" [.key 3, .payload 1 0, .range "Array<u8>" 1 2]
private def nestedSaved : Body T := { saved with
  params := ("inner", "Map<Array>", .own) :: saved.params
  syms := [(3, "k")], directKeys := [(5, inner)], nodes := [nd [.read target] []] }

#eval expectEq "a saved dependency needs the same primitive element as a top-level key"
  ([true, false].map fun primitive =>
    let tc := testCells primitive
    (callsTyped tc [nestedSaved],
     keysTyped tc nestedSaved inner))
  [(true, true), (false, false)]

end KeyNames

namespace KeyNames
open Kernel OwnFixture OwnCounter

-- The body has exactly one read and one direct origin. Its sole
-- dependency is a saved byte run, with no further direct definition.
private def ctx := ctxAt (testCells false) (fun _ _ => false) nestedSaved 0

private theorem nested_key_type :
    callsTyped ctx.tc [nestedSaved] = false ∧
    programPlacesNamed ctx.tc (fun _ _ _ => false) [nestedSaved] = true ∧
    inner ∈ (Ev.read target).keyInputs nestedSaved ∧
    .key 3 ∈ inner.steps ∧ nestedSaved.keyVar? 3 = some "k" ∧
    ¬ PlaceReads.KeyTyped ctx "k" := by
  refine ⟨rfl, rfl, List.mem_cons_self, List.mem_cons_self, rfl, ?_⟩
  rintro ⟨t, h, primitive⟩
  have eq : some ("Range<u8>", BindMode.ref) = some (t, BindMode.ref) := h
  cases eq
  cases primitive

end KeyNames
