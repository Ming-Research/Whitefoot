import Fixtures.EntryStartTesting
import Fixtures.KeptWays
import Whitefoot.ChapterSettingProof.OwnSteps
import Whitefoot.LedPlaces
import Whitefoot.Safety

/-! # References passed at entry and kept across calls [PROG-3, REF-2]

The entry's caller can hold a structure with a map and pass one entry and
another field of that same structure. Both paths must start at the same type.
The slot step for a key does not give the map an integer subscript.
-/

namespace WaysAcrossCalls

open Kernel OwnFixture OwnFixture.EntryArguments

local instance : DecidableEq Ty := Ty.decEq

def mapTy : Ty := .prelude "ConcurrentHashMap" [.u64]
def tableTy := ChapterSettingCases.ownTy "Table"
def input : ChapterInput := { ChapterSettingCases.input with inv := Inventory.of [
  ("Table", { fields := [{ name := "entries", ty := mapTy }, { name := "total", ty := .u64 }] })] }
abbrev σ := input.chapterSetting

def aMap := EntryStartTesting.mapWith (u 0) (u 5)
def table := strct [aMap, u 1]
def part := (lent "t").below [0, Layout.slots, 3]
def total := (lent "t").below [1]
def start : EntryStart :=
  { args := passes "part" part ++ passes "total" total, caller := [("t", table)] }
def body : Body Ty := { params := [("part", .option .u64, .ref), ("total", .u64, .ref)] }

theorem formed : start.Formed := formed_of_check (by decide +kernel)
#guard startValue input.cells [] (fun _ => Ty.unit) tableTy table

def selects (x : String) (t : Ty) (q : Place) :=
  startSelects input.cells [] start (fun _ => tableTy) (fun _ => Ty.unit) body x t (.ref q)

#guard selects "part" (.option .u64) part && selects "total" .u64 total
#guard !selects "part" .u64 part && !selects "total" (.option .u64) total
#guard (σ.element (MT.owned mapTy)).isNone

theorem ledIn (s : Store) :
    let T := fun _ : Root => some (MT.owned tableTy)
    PlaceLed σ T s part (MT.owned (.option .u64)) ∧ PlaceLed σ T s total (MT.owned .u64) := by
  have entry : σ.entry (MT.owned mapTy) = some (MT.owned (.option .u64)) := rfl
  have first : σ.field (MT.owned tableTy) "entries" = some (0, MT.owned mapTy) := rfl
  have second : σ.field (MT.owned tableTy) "total" = some (1, MT.owned .u64) := rfl
  exact ⟨⟨_, rfl, .cons [0] [Layout.slots, 3] _ _ (.field _ _ _ first)
    (.cons [Layout.slots, 3] [] _ _ (.entry 3 _ entry) (.nil _ _))⟩,
    ⟨_, rfl, .cons [1] [] _ _ (.field _ _ _ second) (.nil _ _)⟩⟩

theorem led :
    let T := fun _ : Root => some (MT.owned tableTy)
    let s : Store := { roots := start.roots }
    PlaceLed σ T s part (MT.owned (.option .u64)) ∧ PlaceLed σ T s total (MT.owned .u64) :=
  ledIn { roots := start.roots }

-- The descriptor words a read can name, including the length of selected entries.
def wordAt (t : Ty) (p : Path) : Bool := σ.word (MT.owned t) p
#guard [[0], [1], [2]].all (wordAt (.prelude "Slots" [.u64]))
#guard [[0], [1]].all (wordAt (.prelude "KeySet")) && !wordAt (.prelude "KeySet") [2]
#guard wordAt mapTy [Layout.lengths, 3] && !wordAt mapTy [Layout.lengths, 2 ^ 64]
#guard !wordAt mapTy [Layout.len] && !wordAt mapTy [Layout.slots, 3]

/-! ## The type of a run is known but is not a type of stored values -/

namespace Runs

abbrev I := ChapterSettingCases.input
def runTy := Ty.run false .u64
def own : MT → Option Ty
  | .owned t => some t
  | _ => none

-- A parameter &[u64] has an element at [0], never at [Layout.slots, 0].
-- Applying the old slots clause to every type that own reads would require the latter.
theorem run_not_stored : ¬ StepsCover I.chapterSetting I.cells own := by
  intro old
  obtain ⟨u, _, step⟩ := old.slots (.owned runTy) runTy .u64 none 0 rfl rfl rfl
  have short : ∀ p, TypeStep I.chapterSetting none (.owned runTy) p u → p.length = 1 := by
    intro p h
    cases h <;> rfl
  cases short _ step

theorem run_and_values :
    I.chapterSetting.referent (.ref (.run false .u64)) = some (.owned runTy) ∧
    own (.owned runTy) = some runTy ∧ I.placeTy (.owned runTy) = none ∧
    StepsCover I.chapterSetting I.cells I.placeTy ∧
    ∀ t u s, own t = some s → I.placeTy u = some s → t = u := by
  refine ⟨rfl, rfl, ?_, ChapterInput.stepsCover ChapterSettingCases.input_lawful ?_,
    ChapterInput.placeTy_one ?_⟩
  · have no : ¬ I.Placeable runTy := fun h => by
      have bad : (none : Option MT) = some (.owned runTy) := (h _ (.here runTy)).1
      cases bad
    simp [ChapterInput.placeTy, no]
  · have all : I.inv.decls.all (fun e => decide (e.2.kind = .struct) == false || e.2.variants.isEmpty) = true :=
      by decide +kernel
    intro id d found struct_
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 found
    have plain := List.all_eq_true.1 all e (List.mem_of_find?_eq_some he)
    simpa [struct_] using plain
  · intro m t h _
    cases m <;> simp [own] at h
    rw [h]

-- Giving the reference itself the type of the word it points at violates
-- PlaceTypes.one even though the type of every stored word is unchanged.
def confused : MT → Option Ty
  | .ref (.one t) => some t
  | m => own m

theorem distinct : ¬ (∀ t u s, confused t = some s → I.placeTy u = some s → t = u) := by
  intro one
  have word : I.Placeable .u64 := by
    intro u part
    cases part with
    | here => exact ⟨rfl, rfl⟩
    | part child _ =>
      have fields : I.cells.fields .u64 = [] := rfl
      have variants : I.cells.variants .u64 = [] := rfl
      have elem : I.cells.elem .u64 = none := rfl
      simp [ChapterInput.Child, fields, variants, elem] at child
  cases one (.ref (.one .u64)) (.owned .u64) .u64 rfl (ChapterInput.placeTy_owned word)

end Runs

/-! ## A call and a reference held by the caller -/

open PreludeCallsTesting

-- The trace records both an entry and the same entry reached through a key
-- set. Only the latter depends on a write of the set, even on reinsertion.
def selected (name : String) (types : List Ty) (args : List (Prelude.Actual PC)) : Option (Bool × Bool) := do
  let keys : Prelude.KeySet := { keys := [[2]], bytes := 5 }
  let form := fun (rest : Row PC) =>
    Row.mapEntries (.ref (here "map")) (.ref (here "keys")) fun h =>
      .write (here "view") h (.write (here "one") (.ref ((here "map").below [Layout.slots, 3])) rest)
  let env : Env := { inputs := { inputValue := fun _ _ => .owned (.int 65 false (2 ^ 64)) } }
  let (_, m) ← PreludeCallsTesting.exec name types
    [("map", aMap), ("keys", keys.owned), ("key", .fullArray [KeptWays.b 2])] args env [] form
  let view := (here "view").root
  let one := (here "one").root
  let some (i, es, _) := lastBind m.trace view | none
  let some (j, ts, _) := lastBind m.trace one | none
  guard (es == ts && ts == [(here "map").below [Layout.slots, 3]])
  let before := m.trace.extract 0 (max i j + 1)
  guard (refValid before view && refValid before one)
  return (refValid m.trace view, refValid m.trace one)

#guard selected "map_clear" [.u64] [borrow "map"] == some (false, false)
#guard selected "key_set_insert" [] [borrow "keys",
  ref "key" (.range (here "key").run [(here "key").below [Layout.slots, 0]])] == some (false, true)
#guard selected "map_scan_within" [.u64] [borrow "map", PreludeCallsTesting.value (u 0),
  PreludeCallsTesting.value (u 1), PreludeCallsTesting.value (u 0), borrow "keys"] == some (false, true)

def live (h : Held) (events : List Event) : Bool :=
  let r := (here "held").root
  refValid (#[⟨[], .refBind r (h.targets.getD []) h.support, [], false⟩] ++ events.toArray) r

def write (p : Place) : Event := ⟨[], .access { kind := .write, place := p }, [], true⟩

-- Insertion and removal write the same Option slot [PRE-1, REF-2].
-- The payload reference is formed only after insertion.
private def writeEntry (s : Store) (v : Owned) : Option (Store × Event) := do
  let row : Row Unit := .write part (.owned v) (.finish (.goto ()))
  let .ok next es _ := execRow {} row s [] | none
  let [a] := RowEvent.accesses es | none
  guard (a.kind == .write && a.place == part)
  return (next, ⟨[], .access a, [], true⟩)

private def entryAt (s : Store) (v : Owned) (history : List Event) : Bool :=
  live (.ref part) history &&
    (ownedAt s (lent "t")).any (fun t =>
      decide (typeAtPath input.cells tableTy t part.path = some (.option .u64))) &&
    (ownedAt s part).any fun w => w == v && σ.typed w (MT.owned (.option .u64))

private def entryChanges : Option (Bool × Bool) := do
  let absent := Owned.agg false 0 .nil
  let present := Owned.agg false 1 (.full (u 5) .nil)
  let payload := part.below [0]
  let s : Store := { roots := [((lent "t").root, .owned (strct [Owned.emptyMap 0, u 1]))], acts := [([], 0)] }
  guard (entryAt s absent [])
  let (t, insert) ← writeEntry s present
  guard (entryAt t present [insert] && ownedAt t payload == some (u 5) && live (.ref payload) [])
  let (after, remove) ← writeEntry t absent
  guard (ownedAt after payload).isNone
  return (entryAt after absent [insert, remove], live (.ref payload) [remove])

#guard entryChanges.map Prod.fst == some true
#guard entryChanges.map Prod.snd == some false

-- The host writes a whole typed value at a place, or replaces its ancestor.
-- The latter changes the tag and must end the payload reference [HOST-3].
def root := here "shape"
def width := root.below [0]
def initial : Store := { roots := [(root.root, .owned KeptWays.rect)] }
def changed (p : Place) (w : Owned) := hostWritten initial [(p, .owned w)]
def findsWidth (s : Store) : Bool :=
  (ownedAt s root).any fun w =>
    KeptWays.lead w KeptWays.width == some [0] && KeptWays.tagsKept KeptWays.rect w [0] &&
      (ownedAt s width).any (ChapterSettingCases.typed KeptWays.u8T)

#guard findsWidth initial && findsWidth (changed width (KeptWays.b 7)) && live (.ref width) [write width]
#guard !findsWidth (changed root KeptWays.dot)
#guard !live (.ref width) [write root] && live (.ref root) [write root]
#guard live (.ref width) []

-- Lowering the length alone loses the last element without ending its reference.
-- The real shortening row also consumes the slot [OP-10].
def last := (here "w").below [Layout.slots, 1]
def lower := write ((here "w").below [Layout.len])
def shortened : Option (Option Path) := do
  let w ← (KeptWays.held 3 0 [1, 2]).setAt [Layout.len] (some (u 1))
  return KeptWays.way (KeptWays.slotsT 3) w 1
#guard KeptWays.way (KeptWays.slotsT 3) (KeptWays.held 3 0 [1, 2]) 1 == some [Layout.slots, 1]
#guard live (.ref last) [lower] && shortened == some none
#guard !live (.ref last) [⟨[], .access { kind := .consume, place := last }, [], false⟩, lower]

-- Another handle ends while the caller keeps one. An atomic completion
-- ends only the references of the strand that completed it [SHARE-2].
def obj : ObjId := ([], 0)
def event (s : StrandId) (k : EvKind) : Event := ⟨s, k, s, false⟩
#guard [[], [0]].all fun s => live (.ref ⟨.frozen obj, [0]⟩) [event s (.handleEnd obj)]
#guard live (.ref ⟨.state obj, [0]⟩) [event [0] (.atomicEnd obj)]
#guard !live (.ref ⟨.state obj, [0]⟩) [event [] (.atomicEnd obj)]

end WaysAcrossCalls
