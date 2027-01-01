import Fixtures.SavedPlaces
import Fixtures.StoreWays
import Fixtures.Calls
import Fixtures.StateJudgments

/-!
# A run of slots that a parameter's older version does not have

`f(x: &Array, r: &Array)` is entered with both at one array of two elements, and
`set x^ = z;` replaces it by one of four, as in `StoreWays.lean`. The store has the
elements 2 and 3 then, and the version of `r^` does not. A run of those slots,
formed directly or through a reference to `r^`, is not taken: the act asks that the
version has them (`runInVersion`).

This is a test of an implication about acts, not of an accepted source
program. In particular it supplies no proof of the upper bound [REF-4].
The fixture type `T.arr u64` admits both lengths.
-/

namespace OlderVersionRuns

open Kernel RelProbe StateProbe StateCounter StatementInstances StoreWays

def arrTy : T := T.ref (T.arr u64)
def slot (i : Nat) : Place := (pl "obj").below [Layout.slots, i]
def elements (lo hi : Nat) : Held := .range (pl "obj").run ((List.range (hi - lo)).map fun k => slot (lo + k))

def given (lo hi : Nat) : SValuation :=
  let more := [("size", u (Int.ofNat (hi - lo)))]
  { values [5, 6, 7, 8] with
    base := fun y => (more.lookup y).or ((values [5, 6, 7, 8]).base y)
    own := fun y => ([("run", elements lo hi), ("a", .ref (pl "obj"))] : List (String × Held)).lookup y }

/-- The write, and the run `r^[lo..hi]`, of the path or of the reference `a` to `r^`, which `s` binds. -/
def bound (ofReference : Bool) (lo hi : Nat) : List (Act σ) :=
  replaced [5, 6, 7, 8] ++ [.lit "lo" (u (Int.ofNat lo)) u64, .lit "hi" (u (Int.ofNat hi)) u64] ++
    (if ofReference then
      [.form "a" "r^" [] arrTy none, .slice "run" "size" "a" .contiguous "lo" "hi" arrTy (lit (Int.ofNat (hi - lo)))]
    else [.formRange "run" "size" "r^" [] arrTy (.interval .contiguous "lo" "hi" none) (lit (Int.ofNat (hi - lo)))]) ++
    [.declare "s" "s" "run" "s0"]

/-- The header of a loop that binds `s` again. -/
def loop : HeaderInfo :=
  { name := "H", writes := [("s", { path := [] })], summaries := [("s", [runOf "r^"])] }

def history : HistoryOf σ
  | .declare _ r .., _, _, old => rootOf r :: old
  | _, _, _, old => old

/-- Compare what the store and the version name, for the same selected
target. A missing target, rejected act or uncovered arrival fails the test. -/
def judged (ofReference : Bool) (lo hi : Nat) : Option (List Bool × List Bool) := do
  let acts := bound ofReference lo hi
  let st := start.applyAll acts
  guard (start.actsFormed acts && start.temporariesKept [] acts && loop.formedIn st [] && loop.describesInput st)
  let (b, w) ← takeActsWith history (given lo hi) start acts entered (given lo hi)
  guard (coversB st b w)
  let [t] := incomingTargets st w "s" | none
  let some h := b.store.get? (pl "s") | none
  guard (targetAt σ st w b.store t h (T.arr u64))
  let some (.owned now) := rootContent st b "r^" | none
  let l := runOf "r^"
  let stored := (heldPlaces h).map fun p => l.names σ false now (T.arr u64) u64 p.path
  return (stored, (SavedPlaces.placesAt st st loop w b).map (·.placed))

/-- The condition alone, in the state before the run is formed. -/
def versionHas (lo hi : Nat) : Option Bool := do
  let acts := (bound false lo hi).dropLast.dropLast
  let (b, w) ← takeActsWith history (given lo hi) start acts entered (given lo hi)
  return runInVersion σ (start.applyAll acts) w b "r^" (some (elements lo hi))

/-- Whether a location that is only a prefix names each of three slots of an
array of two whose second slot is vacant, the array itself as an element, and a part
of the array that is no slot. -/
def vacated : Option (List Bool × List Bool) := do
  let w ← (arrV [5, 6]).setAt [Layout.slots, 1] none
  guard (w.at? [Layout.slots, 1]).isNone
  let l : HeaderLoc := { root := "r^", steps := [], cover := true }
  let names := l.names σ false w (T.arr u64) u64
  return ((List.range 3).map fun i => names [Layout.slots, i], [names [], names [Layout.slots + 1, 0]])

-- A location names a slot by the steps of types, whether or not the array has it. A write
-- there finds no room.
#guard vacated == some ([true, true, true], [false, false])

-- The first two slots are present in both contents. The last two are
-- present only in the store, so no run of them is taken.
#guard [false, true].all fun parent => judged parent 0 2 == some ([true, true], [true, true])
#guard [false, true].all fun parent => judged parent 2 4 == none
#guard versionHas 0 2 == some true && versionHas 2 4 == some false && versionHas 1 3 == some false

/-! ## The kinds above a place formed, and below a window a row gives -/

/-- The same parts under another tag. -/
def retagged : Owned → Owned
  | .agg hp t ps => .agg hp (t + 1) ps
  | w => w

/-- The state and the arrival after the run of the first two slots is bound to `s`. -/
def atRun : Option (State σ × ArrivalAt σ × SValuation) := do
  let acts := bound false 0 2
  let (b, w) ← takeActsWith history (given 0 2) start acts entered (given 0 2)
  return (start.applyAll acts, b, w)

/-- Whether the version has the store's tags above the first two slots, where the store
holds `now`. -/
def alikeTags (now : Owned) : Option Bool := do
  let (st, b, w) ← atRun
  return tagsAlike σ st w { b with store := b.store.setRoot (rootOf "obj") (some (.owned now)) } "r^"
    (some (elements 0 2))

-- The sizes may differ, as the array was replaced by a longer one. The tags may not.
#guard alikeTags (arrV [5, 6, 7, 8]) == some true
#guard alikeTags (retagged (arrV [5, 6, 7, 8])) == some false

/-- Whether a window given at the place of the array leads to the elements the valid `s`
holds, where the version before the call and the store after it have these windows. -/
def leads (old new out : Owned) : Option Bool := do
  let (st, b, w) ← atRun
  return leadsBelow σ st w b "r^" (pl "obj") (some old) (some new) (some out)

#guard leads (arrV [5, 6]) (arrV [5, 6, 7, 8]) (arrV [1, 2]) == some true
-- The number of slots is not compared, as a name of a slot does not say that it is there.
#guard leads (arrV [5, 6]) (arrV [5, 6, 7, 8]) (arrV [1]) == some true
#guard leads (arrV [5, 6]) (arrV [5, 6, 7, 8]) (arrV [1, 2, 3]) == some true
#guard leads (arrV [5, 6]) (arrV [5, 6, 7, 8]) (retagged (arrV [1, 2])) == some false
#guard leads (retagged (arrV [5, 6])) (arrV [5, 6, 7, 8]) (retagged (arrV [1, 2])) == some true
-- Nothing is asked where one of the two windows has no such place already.
#guard leads (arrV [5]) (arrV [5, 6, 7, 8]) (arrV [1]) == some true

/-! ## The judgments the acts alone do not make -/

/-- Ask REF-4 in exactly the state before taking the run. The fixture
array type has no fixed length, and the signature has no lower bound on
it. A direct read gets its own value with no bound on its length.
Through `a`, the place is outside the region observed by the parameter,
so `refReadAt` cannot supply the base of the measure. -/
def missingUpper (via : Bool) : Bool :=
  let acts := bound via 2 4
  let before := start.applyAll (acts.dropLast.dropLast)
  let parent := if via then some "a" else none
  let faults := judgeRange (ObligationProblem.derives (σ := σ)) before "r^" [] (.interval .contiguous "lo" "hi" parent)
  faults.any fun fault => match via, fault with
    | false, .obligation (.entails [] (.rel (.cmp .le _ (.measure _ "len")))) => true
    | true, .unread "the length a run is formed in" => true
    | _, _ => false

#guard missingUpper false
#guard missingUpper true

/-- Unlike an interval, a selection of all segments has no endpoint
obligation. Use the segment cells of SavedStorage and the same two
parameters as above. The only change between cases is the new capacity. -/
def allSegments (grow : Bool) : Option (List Bool) := do
  let env := { StoreWays.σ with rangeCells := some (TerminalIndex.cells false) }
  let entry : EntrySig env :=
    { fn := "f", params := refs, ctx := { params := refs.map fun (x, t, _) => (x, t) },
      contract := { params := ["x", "r"], result := "result", requires := [], ensures := [] } }
  let a : ArrivalAt env :=
    { store := entered.store, entry := entered.entry, history := entered.history, took := entered.took,
      place := entered.place }
  let add : HistoryOf env := fun act _ _ old => match act with
    | .declare _ r .. => rootOf r :: old
    | _ => old
  let zs := if grow then [5, 6, 7, 8] else [5, 6]
  let n := zs.length
  let v := { values zs with
    base := fun x => if x == "size" then some (u (Int.ofNat n)) else (values zs).base x
    own := fun x => if x == "run" then some (elements 0 n) else none }
  let initial := stateAtEntry env entry
  let pre : List (Act env) := [.lit "z" (arrV zs) (T.arr u64), .write "x^" [] (.value "z") "x1"]
  let acts := pre ++ [.formRange "run" "size" "r^" [] arrTy .all (lit (Int.ofNat n)),
    .declare "s" "s" "run" "s0"]
  let st := initial.applyAll acts
  let h := { loop with summaries := [("s", [runOf "r^" .segAll])] }
  guard (initial.actsFormed acts && initial.temporariesKept [] acts && h.formedIn st [] && h.describesInput st)
  guard (judgeRange (ObligationProblem.derives (σ := env)) (initial.applyAll pre) "r^" [] .all).isEmpty
  let (b, w) ← takeActsWith add v initial acts a v
  guard (coversB st b w)
  let [t] := incomingTargets st w "s" | none
  let some g := b.store.get? (pl "s") | none
  guard (targetAt env st w b.store t g (T.arr u64))
  return (SavedPlaces.placesAt st st h w b).map (·.placed)

#guard allSegments false == some [true, true]
-- The old version has just the first two slots, which `judgeRange` does not see.
#guard allSegments true == none

open DeclaredPlaces Fixture

/-- The source fragment has fixed arrays. Use a run parameter to test a
length that the type does not fix, also after copying its reference. -/
def needsLength (via : Bool) (clauses : List String) : String :=
  let base := if via then "a" else "r"
  StateJudgmentsProbe.fnProgram "part(r: &[u64]) -> made: u64 reads(r)" clauses
    ((if via then ["let a = r;"] else []) ++ [s!"let s = &{base}^[2_u64..4_u64];", "return 0_u64;"])

def boundJudged (via assumes : Bool) : Bool :=
  let clauses := if assumes then ["requires 4_u64 <= r^.len"] else []
  (treeOf (needsLength via clauses)).any fun tree =>
    let c := symOf tree
    let formed := (c.transfers srcDerives).any fun (_, _, acts) => acts.any fun
      | .formRange .. | .slice .. => true
      | _ => false
    formed && match rangeRejections c srcDerives with
      | [] => assumes
      | [⟨_, .obligation _⟩] => !assumes
      | _ => false

#guard boundJudged false false && boundJudged true false
#guard boundJudged false true && boundJudged true true

open Probe.Calls in
/-- The comparison at a call whose row writes `x`. Either the row reads
`r.len`, the contract reads it, or neither does (as in `sharedArray`). -/
def admitted (other : String) (reads requiresLen : Bool) : Bool :=
  let row := (if reads then [ent .reads "r" [.measure "len"]] else []) ++ [ent .writes "x" []]
  let reqs : List Probe.Calls.Clause := if requiresLen then [⟨[⟨"r", [.plain (.measure "len")]⟩]⟩] else []
  let boundary := bnd [refP "x", refP "r"] row (reqs := reqs)
  (eff5Check (overlapAt []) boundary { callee := "part", args := [.ref [loc "v"], .ref [loc other]] }).isNone

#guard admitted "v" false false && !admitted "v" true false && !admitted "v" false true
#guard admitted "w" true false && admitted "w" false true

/-! ## A run taken of a run that a join or a loop chose

A run formed at a root's path from another run has the parent's place and no more, so
none of the parent's targets may depend on the way taken (`Act.formedIn`). The code forms
one only from a reference bound once. From one bound again it takes the run through the
reference's value, `Act.slice`, though both bindings are at the same path. -/

/-- Whether the code forms the second run at the root's path, whether it takes it of the
reference's value, and whether every edge with a state is formed there. -/
def reslicedAs (body : List String) : Option (Bool × Bool × Bool) := do
  let tree ← treeOf (StateJudgmentsProbe.fnProgram "part_of(v: &Array<u64, 4>, i: u64) -> r: u64 reads(v)" []
    (["let part = &v^[0_u64..2_u64];"] ++ body ++ ["return 0_u64;"]))
  let edges := (symOf tree).transfers srcDerives
  let has := fun which => edges.any fun (_, st, acts) => st.isSome && acts.any which
  return (has fun | .formRange _ _ _ _ _ (.interval _ _ _ (some _)) _ => true | _ => false,
    has fun | .slice .. => true | _ => false,
    edges.all fun (_, st, acts) => st.all fun st => st.actsFormed acts)

def again : List String := ["  set part = &v^[1_u64..3_u64];"]
def sub (of : String) : String := s!"let sub = &{of}^[0_u64..1_u64];"
def chosen (body : List String) : List String := ["if i == 0_u64 {"] ++ body ++ ["}"]
def twice (body : List String) : List String := ["for (j in 0_u64..2_u64) {"] ++ body ++ ["}"]

#guard reslicedAs [sub "part"] == some (true, false, true)
#guard reslicedAs (chosen ["  let k = 1_u64;"] ++ [sub "part"]) == some (true, false, true)
#guard reslicedAs (chosen again ++ [sub "part"]) == some (false, true, true)
#guard reslicedAs (chosen again ++ ["let q = part;", sub "q"]) == some (false, true, true)
#guard reslicedAs (twice (["  " ++ sub "part"] ++ again)) == some (false, true, true)

end OlderVersionRuns
