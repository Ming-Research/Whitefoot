import Fixtures.StateCounterexamples
import Fixtures.StatementInstances
import Whitefoot.DescribeStatements.References

/-!
# What types the referent of a parameter the row does not name

`ReferentsTyped` (`Whitefoot/DescribeStatements.lean`) says that the store has a
value of the referent's type where a root's valid reference refers to. A state
types a formal's whole referent in the entry store alone (`captureTyped`); at a
later point it types what the row and the contract name (`storeTyped`).

Here `f(p: &u64, r: &Pair)`, whose row writes `p` and does not name `r`, is
called with `&obj.lo` and `&obj`. The entry's comparison of the arguments accepts
that: nothing is read through `r`. In a setting whose type refuses some values
although each of their parts is typed, a write through `p` is taken, the state
after it covers the arrival, and `r` refers to a value that is not of its type.
So the setting has to say that a value with a part replaced by one of the part's
type keeps its type (`StateLaws.part_replaced`), which this one does not satisfy.

The acts are of one edge from an entry. The fixture is of no program.
-/

namespace ReferentTypes

open Kernel RelProbe StateProbe StateCounter StatementInstances

/-- Whether a pair's first field is at most its second. -/
def inOrder : Owned → Bool
  | .agg _ _ (.full (.int _ _ lo) (.full (.int _ _ hi) _)) => decide (lo ≤ hi)
  | _ => true

/-- The probes' typing, but that a `Pair` whose fields are not in order is no
value of its type. -/
def orderedTyped (w : Owned) (ty : T) : Bool := cxTyped w ty && (ty != T.pair || inOrder w)

/-- The probes' setting, `f`'s row writing `p`, and reading what `shown` lists
through `r`. -/
def ordered (shown : List RowRegion) : StateSetting :=
  { cx with
    typed := orderedTyped
    rowPaths := fun _ x => if x == "r" then shown else []
    rowWrites := fun _ => [("p", { path := [] })] }

instance (shown : List RowRegion) : DecidableEq (ordered shown).Ty := inferInstanceAs (DecidableEq T)

section
variable (shown : List RowRegion)

def sig : EntrySig (ordered shown) :=
  { fn := "f", params := ([("p", T.ref u64, true), ("r", T.ref T.pair, true)] : List (String × T × Bool)),
    ctx := { params := ([("p", T.ref u64), ("r", T.ref T.pair)] : List (String × T)) },
    contract := { params := ["p", "r"], result := "result", requires := [], ensures := [] } }

/-- The place of `obj.lo`. -/
def lo : Place := (pl "obj").below [0]

def entered : ArrivalAt (ordered shown) :=
  let s := storeOf [("p", .ref lo), ("r", .ref (pl "obj")), ("obj", .owned (pairV 1 2 0))]
  { store := s, entry := s, history := ([rootOf "p", rootOf "r"] : List Root), took := fun _ => none,
    place := fun x => some (if x == "p^" then lo else if x == "r^" then pl "obj" else pl x) }

def values : SValuation :=
  { base := fun x => ([("entry p^", u 1), ("entry r^", pairV 1 2 0)] : List (String × Owned)).lookup x,
    own := fun _ => none, took := (entered shown).took, place := (entered shown).place }

def start : State (ordered shown) := stateAtEntry (ordered shown) (sig shown)

/-- Whether the entry's comparison accepts the arguments. -/
def apart : Bool :=
  comparedApart (ordered shown) (sig shown) (entered shown).entry
    (entryFrame (ordered shown) (sig shown) (entered shown)).roots

/-- `set p^ = z;` -/
def acts (z : Int) : List (Act (ordered shown)) := [.lit "z" (u z) u64, .write "p^" [] (.value "z") "p1"]

def covered (st : State (ordered shown)) (a : ArrivalAt (ordered shown)) (v : SValuation) : Bool :=
  (checkCovers (ordered shown) st a v fun _ => "").problems.isEmpty

/-- Whether a store has a value of the type `Pair` where `r` refers to. -/
def pairThere (s : Store) : Bool :=
  (captureContents s (.ref (pl "obj"))).any fun w => typedHeld (ordered shown) (.owned w) T.pair

theorem pairThere_of {s : Store} (h : ReferentThere (ordered shown) s T.pair (.ref (pl "obj"))) :
    pairThere shown s = true := by
  obtain ⟨w, hw, typed⟩ := h
  unfold pairThere
  rw [hw]
  exact typed

/-- After the write: whether the state covers the arrival, whether `r` holds
`&obj` still, its binding valid, and whether a `Pair` is there; none where an act
is not taken. -/
def after (z : Int) : Option (Bool × Bool × Bool) :=
  (takeActs { base := fun x => if x == "z" then some (u z) else none, own := fun _ => none,
              took := (entered shown).took, place := (entered shown).place }
    (start shown) (acts shown z) (entered shown) (values shown)).map fun (b, w) =>
      (covered shown ((start shown).applyAll (acts shown z)) b w,
        sameHeld (b.store.get? (pl "r")) (some (.ref (pl "obj"))) && (ordered shown).refValid b.history (rootOf "r"),
        pairThere shown b.store)

end

-- The entry: formed, the arguments' comparison accepts them, and it is covered.
#guard (sig []).formed && (start []).WellFormed && (start []).actsFormed (acts [] 9)
#guard apart [] && covered [] (start []) (entered []) (values []) && pairThere [] (entered []).store
-- `lo` becomes 9, above `hi`: covered, and no `Pair` is where `r` refers to.
#guard after [] 9 == some (true, true, false)
-- The control: with 2 the pair is one of its type.
#guard after [] 2 == some (true, true, true)
-- Where the row reads `r`, the comparison refuses the call, and the write is not taken.
#guard !apart [{ path := [] }]
#guard after [{ path := [] }] 9 == none

/-- The setting breaks the law. -/
theorem not_lawful : ¬ StateLaws (ordered []) := fun laws =>
  absurd (laws.part_replaced (pairV 1 2 0) (u 9) (pairV 9 2 0) T.pair u64 [0]
    (by decide +kernel)
    (show TypeLeads (ordered []) (tagsIn (pairV 1 2 0)) T.pair ([0] ++ []) u64 from
      TypeLeads.cons (σ := ordered []) (ty := T.pair) [0] [] u64 u64
        (TypeStep.field (σ := ordered []) (ty := T.pair) "lo" 0 u64 rfl) (.nil _ _))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end ReferentTypes
