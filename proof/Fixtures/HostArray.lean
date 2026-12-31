import Fixtures.HostDestinations
import Whitefoot.SafetyProof.HostInstance

namespace Probe.HostArray
open Kernel Kernel.MemberEntry Kernel.SafetyControls

private def base := Place.binding ([], 0) "bytes"
private def result := Place.binding ([], 0) "answer"
private def slot (i : Nat) := base.below (Layout.slotPath i)
private def byte (n : Int) : Owned := .int 8 false n
private def initial : Store :=
  { acts := [([], 0)], roots := [(base.root, .owned (.fullArray [byte 1, byte 2]))] }
private def frame : Frame Nat := { point := 0, act := ([], 0), origin := [] }
private def child : Strand Nat := { id := [], frames := [frame], member := true }
private def fill : CallTarget :=
  { name := "fill", params := [("dest", .rangeRef)], copy := true, kind := .host "fill" ["dest"] false }

private def captured (es : List Place) : Held := .range base.run es []

/-- The two reference arguments name the same slot. Only the second
parameter occurs in the write row. This tests attribution alone. -/
private def twoRefs : EntrySig rangeSetting :=
  { fillSignature with params := ("src", MT.ref (.run false (.int 8 false)), true) ::
      fillSignature.params }

example :
    let hs := [captured [slot 0], captured [slot 0]]
    HostWriteAt rangeSetting twoRefs hs 1 (slot 0) ∧
    ¬ HostWriteAt rangeSetting twoRefs hs 0 (slot 0) := by
  dsimp only
  constructor
  · exact ⟨"dest", MT.ref (.run false (.int 8 false)), captured [slot 0], [slot 0],
      rfl, List.mem_cons_self, rfl, rfl, List.mem_cons_self⟩
  · rintro ⟨x, ty, _, _, pos, written, _⟩
    change some ("src", MT.ref (.run false (.int 8 false)), true) = some (x, ty, true) at pos
    cases pos
    change "src" ∈ ["dest"] at written
    exact (by decide : "src" ∉ ["dest"]) written

/-- Execute the nonwaiting row on the captured range, then inspect the
two physical slots and the independent result binding. -/
private def runs (es : List Place) (values : List Held) (x y : Int) : Bool :=
  let row := enterTarget (fun _ _ => 0) fill [captured es] result (some 1)
  match execRow child.reach row initial [] with
  | .ok t [] (.host fn args false d ps q) =>
    fn == "fill" && args.isEmpty && d == result && ps == es &&
    match applyControl (filling values) { store := t, strands := [child] } child frame []
        (.host fn args false d ps q) [] [] with
    | .next m _ =>
      decide (m.store.get? (slot 0) = some (.owned (byte x))) &&
      decide (m.store.get? (slot 1) = some (.owned (byte y))) &&
      decide (m.store.get? result = some (.owned .unit))
    | _ => false
  | _ => false

#guard [[], [slot 0], [slot 0, slot 1]].all fun es => rangeHeldOk (base.root, captured es)
#guard !rangeHeldOk (base.root, captured (filled 2))
#guard !rangeHeldOk (base.root, captured [slot 0, slot 0])
#guard runs [] [] 1 2
#guard runs [slot 0] [.owned (byte 3)] 3 2
#guard runs [slot 0, slot 1] [] 1 2
#guard runs [slot 0, slot 1] [.owned (byte 3)] 3 2
#guard runs [slot 0, slot 1] [.owned (byte 3), .owned (byte 4)] 3 4

/-- A repeated write is a control-level check, independent of the
distinctness required within a captured range. -/
private def overwrite (values : List Held) (expect : Int) : Bool :=
  match applyControl (filling values) { store := initial, strands := [child] } child frame []
      (.host "replace" [] false result [slot 0, slot 0] 1) [] [] with
  | .next m _ => decide (m.store.get? (slot 0) = some (.owned (byte expect))) &&
      decide (m.store.get? result = some (.owned .unit))
  | _ => false

#guard overwrite [.owned (byte 3)] 3
#guard overwrite [.owned (byte 3), .owned (byte 4)] 4

private def keyed : Store :=
  { initial with roots := [(base.root, .owned (.keyed (.nil (.map false))))] }

#guard keyed.placeExists (base.below [0])
#guard keyed.takesAt (base.below [0]) (.agg false 1 (.full (byte 3) .nil))
#guard !keyed.takesAt (base.below [0]) (byte 3)

/-- Taking an update target removes its value but leaves the slot available. -/
theorem updateSlot {u : Store} (take : initial.put (slot 0) none = some u) (v : Owned) :
    Writable u [] (slot 0) (.owned v) := by
  have ready : Writable initial [] (slot 0) (.owned v) := ⟨rfl, rfl, rfl⟩
  exact ready.afterPut take (fun _ => Nat.le_refl _)

private def params (n : Int) : List (RootEntry rangeSetting.toRelSetting) :=
  [{ name := "moved", root := result.root, held := .owned (byte n), ty := MT.owned (.int 8 false) },
   { name := "dest", root := base.root, held := captured [slot 0, slot 1],
     ty := MT.ref (.run false (.int 8 false)) }]

/-- A reconstructed value can change while the ordered targets and types stay fixed. -/
example : HostValuesAgree (params 3) [byte 3] ∧ ¬ HostValuesAgree (params 4) [byte 3] ∧
    hostTargets? rangeSetting (params 3) ["dest"] =
      hostTargets? rangeSetting (params 4) ["dest"] ∧
    hostTargets? rangeSetting (params 4) ["dest"] =
      some [(slot 0, MT.owned (.int 8 false)), (slot 1, MT.owned (.int 8 false))] := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  change ¬ [byte 4] = [byte 3]
  decide

/-- The second occurrence of the same write starts after two elements. -/
example : ∃ groups : List (List (Place × rangeSetting.Ty)),
    groups[1]? = some [(slot 0, MT.owned (.int 8 false)), (slot 1, MT.owned (.int 8 false))] ∧
    (groups.take 1).flatten.length = 2 ∧
    hostTargets? rangeSetting (params 3) ["dest", "dest"] = some groups.flatten := by
  let pair := [(slot 0, MT.owned (.int 8 false)), (slot 1, MT.owned (.int 8 false))]
  exact ⟨[pair, pair], rfl, rfl, rfl⟩

example : ∃ (row : Nat) (x : String) (arg : Nat) (e : RootEntry rangeSetting.toRelSetting)
      (selected : List Place) (j : Nat) (prior : List (Place × rangeSetting.Ty)),
    ["dest", "dest"][row]? = some x ∧
    (params 3)[arg]? = some e ∧ (params 3).find? (·.name == x) = some e ∧
    e.held.targets = some selected ∧ selected[j]? = some (slot 1) ∧
    hostTargets? rangeSetting (params 3) (["dest", "dest"].take row) = some prior ∧
    3 = prior.length + j := by
  let pair := [(slot 0, MT.owned (.int 8 false)), (slot 1, MT.owned (.int 8 false))]
  exact hostTargetAt (σ := rangeSetting) (params := params 3) (names := ["dest", "dest"])
    (targets := pair ++ pair) (i := 3) (p := slot 1) (ty := MT.owned (.int 8 false)) rfl rfl

end Probe.HostArray
