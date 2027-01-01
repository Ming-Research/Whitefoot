import Fixtures.SelectionLoop
import Fixtures.SafetyControls
import Whitefoot.DescribeProof.WaysKept.Kept

namespace Review2268Tables
open Kernel Kernel.DescribeProof.HeldReferences Kernel.WaysKept Fixture DeclaredPlaces

-- Sufficient for every return in a program whose rows do not write.
theorem noWrites (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt))
    (noneWritten : ∀ f, (R.setting src).rowWrites f = []) : CallTables R src ms := by
  intro s act p q a a1 args a2 ended pre info post S into state inputs traced taken v hv cover
    params result view returned r ver addr keys mem place held before still value t ty known typed ref sel w eq z atMap inside
  have same := returned.2.2.1 (w.map.below [Layout.lengths]) (by simp [callWrites, noneWritten])
  unfold ownedAt
  rw [same]
  change ownedAt a1.store (w.map.below [Layout.lengths]) = _
  unfold Place.below
  rw [StateProof.ownedAt_suffix, atMap, Option.bind_some]
  exact MapPaths.inMap_iff.mp inside

-- This stronger finite check ignores validity and the choice of old arrival.
def intact (w : EntriesWord) (m : Machine SourcePt) : Bool :=
  m.store.roots.all fun x => match x.2 with
    | .ref p ks => Held.ref p ks == w.held &&
        ownedAt m.store (w.map.below [Layout.lengths]) == some (.keyed (.nil (.map true)))
    | _ => true

theorem active (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt))
    (w : EntriesWord) (all : ms.all (intact w) = true) : ActiveCallTables R src ms := by
  intro m prior suffix s act e sig first into entry begins p a inputs trace same param u xs
    passed count bound r old current valid validNow z eq _ _ _
  have mem : m ∈ ms := suffix.subset List.mem_cons_self
  have rows := List.all_eq_true.mp all m mem
  have here := List.all_eq_true.mp rows _ (ov_root?_mem (st := m.store) (r := .binding act r) (h := u.held) current)
  change (u.held == w.held && ownedAt m.store (w.map.below [Layout.lengths]) ==
    some (.keyed (.nil (.map true)))) = true at here
  obtain ⟨sameWord, table⟩ := Bool.and_eq_true_iff.mp here
  rw [MapPaths.held_inj (eq.trans (eq_of_beq sameWord))]
  exact eq_of_beq table

def text := "fn pause() -> result: u64 pure {\n  return 0_u64;\n}\n\n" ++
  "fn main(es: &Entries<u8>) -> result: u64 reads(es.len) {\n" ++
  "  let r = &es^.len;\n  let kept = r;\n  let n = pause();\n  return kept^;\n}\n"

def pr : RowParams := { Fixture.params with callee := CallForms.callee, measure := fun _ _ => some .entries }
def cx : ChapterInput := { ChapterSettingCases.input with
    rowPaths := fun _ _ => [{ path := [], selection := .measure "len" }] }
def setting := cx.chapterSetting
def view := MT.ref (.one (Ty.prelude "Entries" [Ty.u8]))
def contract (xs : List String) : Contract := { params := xs, result := "result", requires := [], ensures := [] }
def sp : SourceStateParams setting where
  entry f := some { fn := f.name, params := f.params.map (·, view, true), ranges := f.params.map (·, .run),
                    contract := contract f.params, ctx := {} }
  declared
    | "pause" => some ⟨[], contract [], .owned Ty.u64, {}, none⟩
    | "main" => some ⟨["es"], contract ["es"], .owned Ty.u64, {params := [("es", view)]}, none⟩
    | _ => none
  litTy _ := some (.owned Ty.u64)
  exprTy _ _ e := match String.join (e.tokens.map (·.text)) with
    | "es" => some view
    | "&es^.len" | "r" | "kept" => some (.ref (.one Ty.u64))
    | _ => some (.owned Ty.u64)
  refOf | .owned t => some (.ref (.one t)) | _ => none
  stateOf _ := none
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) [])

def src : SourceProgram :=
  { stdRoot := ["std"], main := .bundle [([], "main.wf")],
    records := [(([], "main.wf"), .source, bytesOf text)] }
def reader (tree : Tree) := SafetyControls.readerOver setting sp ObligationProblem.derives ValidityDigest.ofTrace
  { source := readSource tree, params := pr }
example (tree : Tree) (ms : List (Machine SourcePt)) : CallTables (reader tree) src ms :=
  noWrites _ _ _ (fun _ => rfl)

def table := Place.binding ([], 0) "table"
def keys := Place.binding ([], 0) "keys"
def start (ks : Prelude.KeySet) : EntryStart :=
  { caller := [("table", .emptyMap 0), ("keys", ks.owned)],
    args := [("es", (Sel.entries table ks).capture [keys])] }

def check (ks : Prelude.KeySet) : Option (List Bool) := do
  let .derived tree _ := judgeRecord .source (bytesOf text) | none
  let R := reader tree
  let ms := FirstCaseProbe.picked (R.code src) {} 80 (startWith (R.code src) (start ks))
  let w := EntriesWord.mk table ks.keys.length [keys]
  let during := ms.any fun m =>
    let ref := Root.binding ([], 1) (binderName "kept" [1])
    (m.strand? []).any (fun st => st.frames.head?.any (·.point.fn == "pause")) &&
      m.store.root? ref == some w.held && (ValidityDigest.ofTrace m.trace).valid ref
  let edges := (R.symbolic src).transfers (R.derives src)
  return [(← ms.getLast?).ended == some [.owned w.value], during, ms.reverse.all (intact w),
    edges.all (fun e => e.2.2.all (!·.selectsEntries)),
    edges.any (fun e => e.2.1.any (fun S => !S.formsNoLength e.2.2)),
    (unformedSteps (R.symbolic src) (R.derives src) (statesOf (R.symbolic src) (R.derives src))).isEmpty,
    (unformedCalls (R.symbolic src) (statesOf (R.symbolic src) (R.derives src))).isEmpty]

#eval OwnFixture.expectEq "saved empty and nonempty lengths across a source call"
  ([{}, MapMeasures.twoKeys].map check) (List.replicate 2 (some (List.replicate 7 true)))

end Review2268Tables

namespace Review2268Tables
open Kernel Kernel.WaysKept

def word : EntriesWord := ⟨table, 0, [keys]⟩
def original : Store := { roots := ((Root.binding ([],1) "r"), word.held) :: (start {}).roots }
def sibling := table.below [Layout.lengths, 3]
def broken := (original.put sibling none).getD original

example : ¬ TablesKept original broken word.held := by
  intro keep
  have wrong := keep word rfl (.emptyMap 0) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ownedAt broken (table.below [Layout.lengths]) ≠
    some (.keyed (.nil (.map true)))) wrong

#guard !word.held.endedBy (.write sibling)
#guard broken.get? word.place == some (.owned word.value)

example : (start {}).Formed where
  args := by decide +kernel
  caller := by decide +kernel
  refs := by
    intro a mem p h
    change a ∈ [("es", (Sel.entries table {}).capture [keys])] at mem
    obtain rfl := List.mem_singleton.mp mem
    change p ∈ ([] : List Place) ∨ p ∈ [table, keys] at h
    simp at h
    rcases h with rfl | rfl <;> exact ⟨rfl, by decide +kernel⟩
  known := by intro _ h; cases h
  counted := by intro i x h; change ([] : List StartObject)[i]? = some x at h; simp at h

end Review2268Tables

namespace Review2268Tables
open Kernel Kernel.DescribeProof.HeldReferences Kernel.WaysKept

example : (start MapMeasures.twoKeys).Formed where
  args := by decide +kernel
  caller := by decide +kernel
  refs := by
    intro a mem p h
    change a ∈ [("es", (Sel.entries table MapMeasures.twoKeys).capture [keys])] at mem
    obtain rfl := List.mem_singleton.mp mem
    change p ∈ [table.entry [], table.entry [0,255]] ∨ p ∈ [table, keys] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;> exact ⟨rfl, by decide +kernel⟩
  known := by intro _ h; cases h
  counted := by intro i x h; change ([] : List StartObject)[i]? = some x at h; simp at h

example (tree : Tree) (m : Machine SourcePt) (s : m.store = original) :
    ActiveCallTables (reader tree) src [m] := by
  apply active _ _ _ word
  change (m.store.roots.all _ && true) = true
  simp only [s]
  decide +kernel

end Review2268Tables

namespace Review2268Tables
open Kernel

def checked : List Bool := Id.run do
  let .derived tree _ := judgeRecord .source (bytesOf text) | return []
  let R := reader tree
  let c := R.symbolic src
  let source := R.source src
  let d := R.derives src
  return [src.binds, canonical tree (bytesOf text), (giveFailures tree).isEmpty,
    (incompleteFlow pr source c (statesOf c d)).isEmpty,
    (missingCalls pr sp source c).isEmpty, (callRejections c d).isEmpty,
    (stateRejections sp source c d).isEmpty, (sourceRejections pr source (R.typing src)).isEmpty]

#eval OwnFixture.expectEq "source checks" checked (List.replicate 8 true)
end Review2268Tables

namespace Review2268Tables
open Kernel
def problems : List String := Id.run do
  let .derived tree _ := judgeRecord .source (bytesOf text) | return ["parse"]
  let R := reader tree
  return (stateRejections sp (R.source src) (R.symbolic src) (R.derives src)).map fun e =>
    match e.fault with
    | .unread what => what
    | .noState => "noState"
    | .obligation _ => "obligation"
    | _ => "other"
#eval OwnFixture.expectEq "states" problems []
end Review2268Tables
