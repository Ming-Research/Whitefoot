import Fixtures.RowActsInstances
import Fixtures.MapMeasures
import Whitefoot.Realizes
import Whitefoot.StateReadingProof
import Whitefoot.DescribeProof.Forms.ReferenceMatched

/-!
# The key sets of a reference formed through another

A reference formed through `r^` depends on what `r` depends on, so it carries
the key sets of `r` [REF-2], and one formed of a place no reference leads to
carries none (`pathSelectors`). Each part takes one such formation on both
sides: the row's own evaluation of the borrow, and the act that gives the
state its reference. The last part says which references have a root the source knows,
whose keys the act takes from the root (`rootKeys`): one through a parameter that is
never assigned, and none formed below a subscript or through one that is assigned.
-/

namespace ReferenceKeys

open Kernel

/-! ## The row -/

namespace Rows

open ArrayLayoutProbe Fixture

def text : String :=
  "fn pick(p: &Array<u64, 2>, v: &[u64], i: u64) -> result: u64 reads(p), reads(v) {\n" ++
    "  let a = &p^;\n  let b = &p^[i];\n  let c = &p^[0_u64..i];\n  let d = &v^[i];\n  let e = &v^[0_u64..i];\n" ++
    "  let f = &p^[0_u64..i][0_u64];\n  let g = &v^[0_u64..i][0_u64];\n  let h = &i;\n  return i;\n}\n"

def source : Option Source :=
  match judgeRecord .source (bytesOf text) with
  | .derived tree _ => some (readSource tree)
  | _ => none

def keys : List Place := [Place.binding act "k"]
def table : Place := Place.binding act "a"

/-- `p` refers to the words of `table`, and `v` to its two elements, both
under one key. -/
def entering : Store :=
  [("p", Held.ref table keys), ("v", .range table.run [table.below [Layout.slots, 1], table.below [Layout.slots, 0]] keys),
    ("i", .owned (u64V 1))].foldl (fun s x => s.setRoot (.binding act x.1) (some x.2)) ArrayLayoutProbe.store

/-- The key sets of the reference the borrow of `pick`'s `n`-th statement
gives. -/
def formed (n : Nat) : Option (List Place) := do
  let src ← source
  let f ← src.fn? "pick"
  let s ← stmtAt f.body [n]
  let b ← s.stmt.own.find? fun t => t.prod == "atom" && t.kids.any (·.prod == "borrow_expr")
  let row (ks : List Place) : Row SourcePt := withAtom Fixture.params src act (scopeAt f [n]) 60 b fun h =>
    .outside (if h.targets.isSome && h.selectors == ks then "same" else "other")
  let gives (ks : List Place) := match execRow {} (row ks) entering [] with | .stuck why => why == "same" | _ => false
  [[], keys].find? gives

/-- The key sets the ownership walk records for a reference formed through the
binding `r`, or of the binding itself. -/
def recorded (r : String) (through : Bool) : List Place :=
  pathSelectors entering act (fun _ => none) (⟨.binding r, if through then [.deref] else []⟩ : RPlace String)

#guard recorded "p" true == keys && recorded "v" true == keys && recorded "i" false == []
#guard (List.range 8).map formed == (List.replicate 7 (some keys)) ++ [some []]

/-- The key sets the row's walk to the borrowed place gives, which a match on the
place gives the references it binds (`FormsProof.PlaceForms`). -/
def walked (n : Nat) : Option (List Place) := do
  let src ← source
  let f ← src.fn? "pick"
  let s ← stmtAt f.body [n]
  let b ← s.stmt.own.find? (·.prod == "borrow_expr")
  let p ← b.kids.find? (·.prod == "place")
  let row (ks : List Place) : Row SourcePt := withPlace Fixture.params src act (scopeAt f [n]) 60 p fun q =>
    .outside (if q.keys == ks then "same" else "other")
  let gives (ks : List Place) := match execRow {} (row ks) entering [] with | .stuck why => why == "same" | _ => false
  [[], keys].find? gives

#guard [0, 1, 3, 7].map walked == [some keys, some keys, some keys, some []]

/-- A map may take a borrowed byte run as a key. Contrast a direct
borrow in an arithmetic operand. Only the reading of operands is
tested here, independently of typing the second statement. -/
def operandScopes : Option (Bool × Bool × Bool) := do
  let program := "fn pick(state: &ConcurrentHashMap<u8>, names: Array<u8, 2>) -> result: u64 reads(state) {\n" ++
    "  let slot = &state^[&names[0_u64..1_u64]];\n  let bad = &names + 1_u64;\n  return 0_u64;\n}\n"
  let .derived tree _ := judgeRecord .source (bytesOf program) | none
  let src := readSource tree
  let f ← src.fn? "pick"
  let atPos := fun pos => ((typedExprs f).filter (·.1 == pos)).map (·.2)
  return ((atPos [0]).any fun e => (borrowedRun e).isSome,
    (atPos [0]).all (borrowsPlain Fixture.params src), (atPos [1]).all (borrowsPlain Fixture.params src))

#guard operandScopes == some (true, true, false)

/-- A cut between the right side and a target write. The right side
returns a reference in both runs. Index 2 stops before the write.
This isolates row order only. The reference is not a u64 element, and
the continuation reports reaching the destination without writing it. -/
def beforeTarget (i : Nat) : Option String := do
  let program := "fn pick(v: &[u64], i: u64) -> result: u64 reads(v) {\n" ++
    "  set v^[i] = &i;\n  return i;\n}\n"
  let .derived tree _ := judgeRecord .source (bytesOf program) | none
  let src := readSource tree
  let f ← src.fn? "pick"
  let s ← stmtAt f.body [0]
  let p ← s.stmt.kids.find? (·.prod == "place")
  let e ← s.stmt.kids.find? (·.prod == "expr")
  guard (borrowedOutright e).isSome
  let scope := scopeAt f [0]
  let row : Row SourcePt := withExpr Fixture.params src act scope 60 e fun h =>
    if h == Held.ref (Place.binding act "i") then
      withPlace Fixture.params src act scope 60 p fun _ => .outside "target found"
    else .outside "wrong right side"
  let store := entering.setRoot (.binding act "i") (some (.owned (u64V i)))
  let .stuck why := execRow {} row store [] | none
  return why

#guard beforeTarget 1 == some "target found"
#guard beforeTarget 2 == some "a subscript past the elements of a range reference"

end Rows

/-! ## Borrowing the length of selected entries [MSR-1, REF-2]

The two lets are from share2-pos-entries-length-reference-across-loop-rounds-one-object.
Begin at the second let with the selection already in the binding. This checks the
borrow itself, without assuming acceptance of a whole map program. -/

namespace EntriesLength

open Fixture StateCounter RelProbe

def text : String :=
  "fn walk(m: &ConcurrentHashMap<u8>, first: &KeySet) -> result: u64 reads(m), reads(first) {\n" ++
  "  let before = &m^[first^];\n  let length = &before^.len;\n  return length^;\n}\n"

/-- A field below a run cannot be formed by the part act, unless it is the length of
selected entries, the one field below a selection (`Fixtures/SelectedLength.lean`). -/
theorem no_length_part {σ : StateSetting} (st : State σ) (name ref : String) (ty : σ.Ty)
    (t : RefTarget) (mem : t ∈ st.targetsOf st.nodes.length ref) (run : t.capture.isRun = true)
    (ordinary : ((st.tyOf (st.canon ref)).bind σ.referent).any (fun ty => σ.entriesLength ty [.field "len"]) = false) :
    ¬ (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true := by
  intro formed
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at formed
  have offset := (formed.2 t mem).1
  rw [run, ordinary] at offset
  simp [State.offsetHeld, State.startsAtOffset] at offset

/-- Check the actual expression in the reading, the row and the generated acts.
The selector and the table location both matter, even though the value is just 2. -/
def observed : Option (Bool × Bool × Bool) := do
  let .derived tree _ := judgeRecord .source (bytesOf text) | none
  let src := readSource tree
  let f ← src.fn? "walk"
  let (_, e) ← (typedExprs f).find? fun x => x.1 == [1] && (borrowedOutright x.2).isSome
  let [atom] := e.kids | none
  let names := scopeAt f [1]
  let r ← names.lookup "before"
  let prm : RowParams := { Fixture.params with measure := fun _ _ => some .entries }
  let rd : ActReads cx :=
    { names, referent := referentAt f [1], place := referentPlaceAt f [1],
      litTy := fun _ => none, exprTy := fun _ => some (T.ref u64), measure := measured? prm src, key := prm.key src }
  let act : ActId := ([], 0)
  let table := Place.binding act "table"
  let keys := Place.binding act "keys"
  let selection := Held.range table.keyedBase [table.entry [], table.entry [0, 255]] [keys]
  let store : Store := { acts := [act], roots := [(table.root, .owned (.emptyMap 0)),
    (keys.root, .owned MapMeasures.twoKeys.owned), (.binding act r, selection)] }
  let row : Row Unit := withAtom prm src act names 60 atom fun h =>
    .write (.binding act "result") h (.finish (.goto ()))
  let .ok result _ _ := execRow {} row store [] | none
  let expected := Held.ref (table.below [Layout.lengths, 2]) [keys]
  let (acts, _) ← atomActs rd "length" 60 atom
  let [.read x b [], .refPart n y [.field "len"] ty] := acts | none
  guard (b == r && x == y)
  -- Give the binding an ordinary run, which is no selection of entries. The
  -- offset requirement proved above does not depend on how it got that run.
  let sig := { sigOf [(r, T.ref (.projection u64), true)] with ranges := [(r, .run)] }
  let st := entryRoots cx sig
  let after := st.perform (.read x b [])
  guard ((Act.read x b [] : Act cx).formedIn st && (after.targetsOf after.nodes.length y).any (·.capture.isRun))
  return (borrowsPlain prm src e, result.root? (.binding act "result") == some expected,
    (Act.refPart n y [.field "len"] ty : Act cx).formedIn after)

#eval OwnFixture.expectEq "Entries borrow reading, machine target, ordinary run formation"
  observed (some (true, true, false))

end EntriesLength

/-! ## The acts -/

namespace Acts

open StateCounter RelProbe StateProbe

def keys : List Place := [pl "k"]
def pairs : Owned := .fullArray [pairV 1 2 3, pairV 4 5 6]

/-- `f(p: &Pair)`, where `p` refers to `d` under the key `k`. -/
def entry : Cx := entryRoots cx (sigOf [("p", .ref .pair, true)])
def arrival : ArrivalAt cx :=
  { arriveCx [("p", .ref (pl "d") keys), ("d", .owned (pairV 3 7 9))] (places := [(referentName "p", "d")]) with
    history := [rootOf "p"] }
def valuation (own : List (String × Held) := []) : SValuation :=
  val arrival [(entryVerName (referentName "p"), pairV 3 7 9)] (("&p", .ref (pl "d") keys) :: own)

/-- Whether `act` is taken at the arrival with `h` the value of `x`. -/
def taken (st : Cx) (a : ArrivalAt cx) (v : SValuation) (act : Act cx) (x : String) (h : Held) : Bool :=
  (StatementInstances.takeActs { v with own := fun y => if y = x then some h else v.own y } st [act] a v).isSome

def field : Place := (pl "d").below [0]
#guard covers entry arrival (valuation)

/-- `&p^.lo`. -/
def part : Act cx := .form "r" (referentName "p") [.field "lo"] (.ref u64) none
#guard taken entry arrival (valuation) part "r" (.ref field keys)
#guard !taken entry arrival (valuation) part "r" (.ref field [])

/-- `&x.lo`, of a variable. -/
def owner : Cx := ({} : Cx).applyAll [.lit "X" (pairV 3 7 9) .pair, .declare "x" "x" "X" "x0"]
def owned : ArrivalAt cx := arriveCx [("x", .owned (pairV 3 7 9))]
def direct : Act cx := .form "r" "x" [.field "lo"] (.ref u64) none
#guard taken owner owned (val owned []) direct "r" (.ref ((pl "x").below [0]) [])
#guard !taken owner owned (val owned []) direct "r" (.ref ((pl "x").below [0]) keys)

/-- `&q^.lo`, where `q` is a reference to `x`. -/
def holding : Cx := owner.perform (.form "q" "x" [] (.ref .pair) none)
def below : Act cx := .refPart "r" "q" [.field "lo"] (.ref u64)
def refers (held : List Place) : SValuation := val owned [] [("q", .ref (pl "x") held)]
#guard taken holding owned (refers keys) below "r" (.ref ((pl "x").below [0]) keys)
#guard !taken holding owned (refers keys) below "r" (.ref ((pl "x").below [0]) [])

/-- Give the result name the right place in every case. Only the selectors
differ. The negative cases use the judgment, independently of takeAct. -/
def fieldValue (at_ : Place) (ks : List Place) : String × Held := ("r", .ref at_ ks)

def ownField := (pl "x").below [0]
def onVariable (ks : List Place) := val owned [] [fieldValue ownField ks]
def onParameter (ks : List Place) := valuation [fieldValue field ks]
def onReference (ks : List Place) := val owned [] [("q", .ref (pl "x") keys), fieldValue ownField ks]

open StatementInstances (newNodesB_sound countedB_sound)

theorem direct_taken : ActTaken cx owner (onVariable []) owned owned direct := by
  refine ⟨rfl, newNodesB_sound ?_, ?_, ?_, ?_, ?_, ?_, countedB_sound ?_⟩ <;> decide +kernel

theorem parameter_taken : ActTaken cx entry (onParameter keys) arrival arrival part := by
  refine ⟨rfl, newNodesB_sound ?_, ?_, ?_, ?_, ?_, ?_, countedB_sound ?_⟩ <;> decide +kernel

def target : RefTarget := { cond := [], root := "x", ver := "x0", path := [] }

theorem projected_taken : ActTaken cx holding (onReference keys) owned owned below := by
  refine ⟨rfl, newNodesB_sound ?_, ?_, target, ownField, ?_, ?_, ?_, ?_, countedB_sound ?_⟩ <;> decide +kernel

theorem direct_rejects_added : ¬ ActTaken cx owner (onVariable keys) owned owned direct := by
  rintro ⟨_, _, _, _, _, same, _⟩
  exact absurd same (by decide +kernel)

theorem parameter_rejects_lost : ¬ ActTaken cx entry (onParameter []) arrival arrival part := by
  rintro ⟨_, _, _, _, _, same, _⟩
  exact absurd same (by decide +kernel)

theorem projected_rejects_lost : ¬ ActTaken cx holding (onReference []) owned owned below := by
  rintro ⟨_, _, _, _, _, _, _, same, _⟩
  exact absurd same (by decide +kernel)

/-- `&p^[1..3]`, where `p` refers to one array, `d`, under `held`. -/
def arrays : Cx := (entryRoots cx (sigOf [("p", .ref (.arr u64), true)])).applyAll
  [.lit "one" (u 1) u64, .lit "three" (u 3) u64]
def cut (held run : List Place) : Bool :=
  let words := arrV [10, 11, 12, 13]
  let a : ArrivalAt cx :=
    { arriveCx [("p", .ref (pl "d") held), ("d", .owned words)] (places := [(referentName "p", "d")]) with
      history := [rootOf "p"] }
  let elements := [(pl "d").below [Layout.slots, 1], (pl "d").below [Layout.slots, 2]]
  let v := val a [(entryVerName (referentName "p"), words)]
    [("&p", .ref (pl "d") held), ("r", .range ((pl "d").run.advance 1) elements run)]
  rangeAt cx arrays v a "r" (referentName "p") [] (.ref (.arr u64)) (.interval .contiguous "one" "three" none) (lit 2)
#guard cut keys keys && cut [] []
#guard !cut keys [] && !cut [] keys

/-! ## A slice of a keyed range, its element and a field of that element -/

namespace Slice

def ty := T.ref (T.arr T.pair)
def slot (i : Nat) := (pl "d").below [Layout.slots, i]
def parent : Held := .range (pl "d").run [slot 0, slot 1] keys
def child (ks : List Place) : Held := .range ((pl "d").run.advance 1) [slot 1] ks

def start : ArrivalAt cx :=
  { arriveCx [("p", .ref (pl "d") keys), ("d", .owned pairs)] (places := [(referentName "p", "d")]) with
    history := [rootOf "p"] }
def input (ks : List Place) :=
  val start [(entryVerName (referentName "p"), pairs)]
    [("&p", .ref (pl "d") keys), ("r", parent), ("s", child ks)]
def base : Cx := (entryRoots cx (sigOf [("p", ty, true)])).applyAll
  [.lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "i2" (u 2) u64,
    .formRange "r" "size" (referentName "p") [] ty (.interval .contiguous "i0" "i2" none) (lit 2)]
def slice : Act cx := .slice "s" "length" "r" .contiguous "i1" "i2" ty (.sub (.name "i2") (.name "i1"))
def element : Act cx := .refPart "e" "s" [.index "i0"] (.ref .pair)
def lo : Act cx := .refPart "lo" "e" [.field "lo"] (.ref u64)
def sliced := base.perform slice
def selected := sliced.perform element

#guard base.actsFormed [slice, element, lo]
#guard sameHeld (runPartOf arrayCells start.store (some (.arr .pair)) .contiguous
  (contentIn (evalAll cx (input keys) base)) "r" "i1" "i2") (some (child keys))

theorem slice_taken : ActTaken cx base (input keys) start start slice := by
  refine ⟨rfl, newNodesB_sound (by decide +kernel), by decide +kernel, fun noParent => ?_⟩
  exact (noParent (pl "d").run [slot 0, slot 1] keys (by decide +kernel)).elim

theorem slice_rejects_lost : ¬ ActTaken cx base (input []) start start slice := by
  rintro ⟨_, _, same, _⟩
  exact absurd same (by decide +kernel)

def sliceTarget : RefTarget :=
  { cond := [], root := referentName "p", ver := entryVerName (referentName "p"), path := [],
    capture := .interval .contiguous "i1" "i2" (some "r") }

def elementTarget : RefTarget := { sliceTarget with capture := .element "s" [.index "i0"] }

theorem element_taken : ActTaken cx sliced (input keys) start start element := by
  refine ⟨rfl, newNodesB_sound ?_, ?_, sliceTarget, slot 1, ?_, ?_, ?_, ?_, countedB_sound ?_⟩ <;> decide +kernel

/-- No input for either result name supplies these keys. The state follows
the recorded parent of the element when the field extends its path. -/
theorem field_taken : ActTaken cx selected (input keys) start start lo := by
  refine ⟨rfl, newNodesB_sound ?_, ?_, elementTarget, (slot 1).below [0], ?_, ?_, ?_, ?_, countedB_sound ?_⟩ <;> decide +kernel

def result (ks : List Place) :=
  let st := selected.perform lo
  contentIn (evalAll cx (input ks) st) "lo"

#guard sameHeld (result keys) (some (.ref ((slot 1).below [0]) keys))
#guard !sameHeld (result keys) (some (.ref ((slot 1).below [0]) []))
#guard sameHeld (result []) (some (.ref ((slot 1).below [0]) []))

/-! The same element, as a statement that has found the place `e^` takes a part of
it. `FormsProof.PlaceForms` says that the reference it forms to the part carries
the keys of the walk to the place. Here the walk came by a key selection. -/

def reached : PlaceAt := { root := none, path := [], through := some "e" }
def walk (ks : List Place) : KeyedPlace := { place := slot 1, keys := ks }

example : (reached.partForm "lo" (.field "lo") (.ref u64) : Option (Act cx)) = some lo := rfl

#guard sameHeld (contentIn (evalAll cx (input keys) selected) "e") (some (walk keys).borrowed)
#guard sameHeld (result keys) (some ((walk keys).below [0]).borrowed)
#guard !sameHeld (result keys) (some ((walk []).below [0]).borrowed)

end Slice

end Acts

/-! ## The roots the source knows -/

namespace Roots

open Fixture

def text : String :=
  "fn known(p: &Array<u64, 2>) -> result: u64 reads(p) {\n  let a = &p^;\n  let b = &a^;\n  let c = &b^[0_u64];\n" ++
    "  let d = &c^;\n  return 0_u64;\n}\n\n" ++
  "fn assigned(p: &Array<u64, 2>, q: &Array<u64, 2>) -> result: u64 reads(p), reads(q) {\n  let a = &p^;\n" ++
    "  set p = q;\n  let b = &a^;\n  let c = &q^;\n  return 0_u64;\n}\n\n" ++
  "fn selected(i: u64) -> result: u64 pure {\n  let x = array_filled::<u64, 2>(value: 1_u64);\n  let a = &x[i];\n" ++
    "  let b = &a^;\n  let c = &x;\n  return 0_u64;\n}\n"

/-- The root the source knows for each named binding at the end of a function. -/
def roots (fn : String) (names : List String) : Option (List (Option String)) := do
  let .derived tree _ := judgeRecord .source (bytesOf text) | none
  let f ← (readSource tree).fn? fn
  let pos := [f.body.length - 1]
  names.mapM fun x => ((scopeAt f pos).lookup x).map (referentAt f pos)

#guard roots "known" ["p", "a", "b", "c", "d"] ==
  some [some (referentName "p"), some (referentName "p"), some (referentName "p"), none, none]
#guard roots "assigned" ["p", "a", "b", "q", "c"] ==
  some [none, none, none, some (referentName "q"), some (referentName "q")]
#guard (roots "selected" ["a", "b", "c"]).map (·.map Option.isSome) == some [false, false, true]

end Roots

end ReferenceKeys
