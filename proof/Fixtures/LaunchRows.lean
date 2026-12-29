import Fixtures.SiteStates
import Whitefoot.SafetyProof.SourceValues

/-! Inspect the actual launch rows and stores. These are execution controls,
not claims that the reader accepts an entire source. -/
namespace Probe.LaunchRows
open Kernel

private def code : SiteCode where
  base := { params := secondCaseParams, source := SiteStates.programOf [
    "alias exit_status = std::process::exit_status;",
    "fn observe(value: u64) -> result: unit pure {", "  return unit;", "}",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let a = array_filled::<u64, 3>(value: 0_u64);",
    "  let i = 1_u64;",
    "  let r = &a[i];",
    "  let spare = &a[0_u64];",
    "  set i = 2_u64;",
    "  set r^ = 7_u64;",
    "  set spare^ = 8_u64;",
    "  observe(value: i);",
    "  return exit_status(code: 0_u8);", "}"] }
  sites := [{ fn := "main", first := [5], count := 3 }]

private def toLaunch : Nat → Machine SourcePt → Option (Machine SourcePt)
  | 0, _ => none
  | fuel + 1, m =>
    if m.members.isEmpty then
      (stepBy code { overlap := fun _ _ => true } m []).bind (toLaunch fuel)
    else some m

private def parent : ActId := ([], 0)
private def indexName := binderName "i" [1]
private def slot (k : Nat) : Place := ⟨.binding parent (binderName "a" [0]), Layout.slotPath k⟩

private def callValue (st : Strand SourcePt) (fr : Frame SourcePt) (s : Store) : Option Held :=
  match execRow st.reach (code.rowAt fr.point fr.act) s [] with
  | .ok _ _ (.call _ args _ _) => args.lookup "value"
  | _ => none

private def readings : Option Bool := do
  let m ← toLaunch 32 (Machine.start code)
  let a ← (← m.strand? [0]).frames.head?
  let b ← (← m.strand? [1]).frames.head?
  let st ← m.strand? [2]
  let c ← st.frames.head?
  let r := binderName "r" [2]
  let spare := binderName "spare" [3]
  let current := m.store.root? (.binding a.act r)
  let arg := "%arg." ++ indexName
  -- Only the counterfactual caller would read this local shadow.
  let shadow := m.store.setRoot (.binding c.act indexName) (some (.owned (.int 64 false 99)))
  let wrong := { c with point := { c.point with caller := some (.call c.act) } }
  -- The first member keeps r even after i changes. Both members receive
  -- spare, but only the second uses its local copy.
  let captured :=
    m.store.root? (.binding parent indexName) == some (.owned (.int 64 false 2)) &&
    m.store.root? (.binding parent r) == some (.ref (slot 1)) &&
    current == some (.ref (slot 1)) && current != some (.ref (slot 2)) &&
    refValid m.trace (.binding a.act r) &&
    homeIn a.point.inside a.act r == a.act
  let homes :=
    m.store.root? (.binding a.act spare) == some (.ref (slot 0)) &&
    m.store.root? (.binding b.act spare) == some (.ref (slot 0)) &&
    homeIn a.point.inside a.act spare == parent &&
    homeIn a.point.inside a.act spare != a.act &&
    homeIn b.point.inside b.act spare == b.act
  let wholeCall :=
    c.point.callAct? == some parent &&
    m.store.root? (.binding c.act arg) == some (.ref (Place.binding parent indexName)) &&
    (m.store.root? (.binding parent arg)).isNone &&
    callValue st c m.store == some (.owned (.int 64 false 2)) &&
    callValue st c shadow == some (.owned (.int 64 false 2)) &&
    callValue st c shadow != some (.owned (.int 64 false 99)) &&
    callValue st wrong shadow == some (.owned (.int 64 false 99))
  return captured && homes && wholeCall

#guard readings == some true

/-- Supply the saved endpoints at the launch point. Read the third binder
from the store after the batch and check for a fourth entry in the row. -/
private def iterations (form : SiteForm) (lo hi : Int) : Option (Nat × Option Int × Bool) :=
  let site : SourceSite := { fn := "pour", first := [0], form }
  let pt : SourcePt := { fn := "pour", pos := [0], caller := some (.launch (some (lo, hi)) [] none) }
  match siteRow secondCaseParams (SiteStates.ofRun "&[u64]" "i") site pt parent with
  | .finish (.overlap es cells _) =>
    let m := (startMembers {} [] [] 0 cells {} 0 es).1
    let third := match m.store.root? (.binding ([2], 0) (binderName "i" [0, 0])) with
      | some (.owned (.int 64 false n)) => some n
      | _ => none
    some (es.length, third, es[3]?.isNone)
  | _ => none

private def boundaries (form : SiteForm) : Bool :=
  let batch := iterations form 2 5
  batch == some (3, some 4, true) && batch != some (3, some 2, true) &&
    iterations form 2 2 == some (0, none, true) &&
    iterations form 5 2 == some (0, none, true)

#guard boundaries .loop
#guard boundaries .certified

end Probe.LaunchRows
