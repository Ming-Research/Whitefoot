import Fixtures.HostReader

/-! The inputs of a map's scans and the bytes its key sets count, at the
steps that take them. -/

namespace Kernel.ReadProgram.Fixtures.HostScanTesting
open HostReplay Prelude

private def auditInputs (inv : HostReplay.Invocation) (f : Frozen) : IO Unit := do
  IO.println s!"{inv.id}: counted {f.counted.toList.map (·.value)}"
  for (x, i) in f.counted.toList.zipIdx do
    HostArguments.refuses inv { f with counted := f.counted.set! i { x with value := x.value + 1 } }
      "counted input mismatch"
  HostArguments.refuses inv { f with counted := f.counted.pop } "counted input mismatch"

#eval HostSamples.samplesWith HostReader.prepare
  ["share-pos-map-scan-within-byte-account-one-object"] auditInputs

/-- An empty budget reports the peak of the first key and keeps the set. The
same budget then suffices. -/
private def retry := HostRunSource.fromCase "
const name: Array<u8, 1> =[97_u8];

fn main() -> status: std::process::ExitStatus pure {
  let map = map_new::<u8>(capacity: 1_u64);
  let key = &name[0_u64..1_u64];
  set map[key] = Some<u8>(value: 42_u8);
  let keys = key_set_new(capacity: 0_u64);
  let need = 0_u64;
  match map_scan_within::<u8>(map: &map, cursor: 0_u64, count: 1_u64, limit: 0_u64, keys: &keys) {
    Next(next: end) => {
      return std::process::exit_status(code: 201_u8);
    }
    Needs(bytes: required) => {
      set need = required;
    }
  }
  if keys.len != 0_u64 {
    return std::process::exit_status(code: 202_u8);
  }
  match map_scan_within::<u8>(map: &map, cursor: 0_u64, count: 1_u64, limit: need, keys: &keys) {
    Next(next: end) => {
    }
    Needs(bytes: required) => {
      return std::process::exit_status(code: 203_u8);
    }
  }
  if keys.len != 1_u64 {
    return std::process::exit_status(code: 204_u8);
  }
  let kept = key_set_bytes(keys: &keys);
  if kept > need {
    return std::process::exit_status(code: 205_u8);
  }
  let code = cvt.wrap::<u64, u8>(need);
  return std::process::exit_status(code: code);
}
"

#eval HostSamples.withHost fun exe => do
  let base ← HostReader.prepare "scan-retry" retry {}
  -- One byte of key beside the chosen node. Scratch raises the peak only.
  let settings : List (StorageSetting × Nat × Nat) :=
    [({ node := 7, scratch := 0 }, 8, 8), ({ node := 11, scratch := 0 }, 12, 12),
     ({ node := 7, scratch := 5 }, 13, 8)]
  for (setting, need, kept) in settings do
    let inv := { base with storage := setting }
    let f ← HostReplay.verify inv (← Native.run exe inv 1000)
    unless f.exit.toNat == need && f.counted.back?.map (·.value) == some kept do
      throw (IO.userError s!"need {f.exit}, counted {f.counted.toList.map (·.value)}")
    HostArguments.refuses { inv with storage := { setting with node := setting.node + 1 } } f
      "invocation mismatch"

end Kernel.ReadProgram.Fixtures.HostScanTesting
