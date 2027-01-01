import Fixtures.SourceInvocation
import Fixtures.HostRunSource

namespace Kernel.ReadProgram.Fixtures.HostArguments
open HostReplay Prelude

private def program := HostRunSource.fromCase
  (include_str "../../tests/conformance/cases/run-sysarg-count-and-get.wf")

private def invocation (arrange : Conformance.Arrangement) : HostReplay.Invocation :=
  let b := builtOf given program
  let o := outerOf b
  let sel := selectedOf b
  let prepare : Inputs → Except String LinkedSites := fun inputs => do
    unless (unreadSource given program ++ o.unread ++ sel.unread).isEmpty do throw "unread source"
    let some c := LinkedSites.ofSource b.inv inputs (rowInputs b o sel) b.source
        (o.apps.map Prod.fst) (o.names b) | throw "not linked"
    return c
  ⟨"run-sysarg-count-and-get", b, prepare, arrange⟩

private def pack (xs : List Owned) (tag : Nat := 0) :=
  Owned.agg false tag (Parts.ofList (xs.map some))

private def entry (inv : HostReplay.Invocation) : Except String (List (String × HostReplay.InputValue)) := do
  let h := pack []
  let v := pack [h, .int 64 false 1, pack [h, h], h, h, h, h, h, h, h, h,
    pack [h] 1, pack [.int 64 false 100] 1, h]
  let some decl := inv.built.callable? inv.built.source.entryPt.fn | throw "missing entry"
  let [(name, .owned ty)] := decl.params | throw "expected one owned argument"
  let tc := executionCells inv.built.inv {}
  let fields ← requiredLeaves tc ty v
  let ids := fields.zipIdx.map fun (leaf, i) =>
    HostReplay.Identity.mk (.argument name) leaf i (some (.resource i))
  return [(name, ⟨v, ids⟩)]

/-- Controlled successful closes and argument data for the transport test. -/
private def provider (inv : HostReplay.Invocation) : HostReplay.Provider where
  submit := fun _ => pure ()
  receive := fun r _ => do
    let argv := inv.arrange.arguments [47] [99]
    let some decl := inv.built.callable? r.fn | throw (IO.userError "no declaration")
    let .decl m name := decl.inst.fn | throw (IO.userError "not a module declaration")
    unless m.pkg == program.stdRoot do throw (IO.userError "wrong package")
    let owned := r.args.filterMap fun a => match a.value with | .owned v => some v | _ => none
    let make := fun (v : Owned) (ids : Identities) =>
      some (HostReplay.Answer.mk r.origin r.call ⟨v, ids⟩ [])
    let identity := fun path ty content =>
      HostReplay.Identity.mk (.result r.origin r.call) ⟨path, ty⟩ (100 + r.call) (some content)
    match m.path, name, owned with
    | ["fs"], "close_directory_write", [_] | ["fs"], "close_directory", [_] =>
      return make (pack [.unit] okTag) []
    | ["text"], "args_count", [] => return make (.int 64 false argv.length) []
    | ["text"], "arg_get", [.int 64 false i] =>
      if let some bytes := argv[i.toNat]? then
        return make (pack [pack []] okTag) [identity [0] "std::text::HostString" (.bytes bytes)]
      return make (pack [pack []] errTag) []
    | ["process"], "exit_status", [.int 8 false i] =>
      return make (pack []) [identity [] "std::process::ExitStatus" (.status i.toNat.toUInt8)]
    | _, _, _ => throw (IO.userError s!"unexpected call {name}")

private def refuses (inv : HostReplay.Invocation) (record : HostReplay.Frozen) (reason : String) :
    IO Unit := do
  try
    let _ ← HostReplay.verify inv record
  catch e =>
    if !e.toString.contains reason then throw e
    return
  throw (IO.userError s!"missed {reason}")

private def check (make : Conformance.Arrangement → Except String HostReplay.Invocation)
    (args : List String) (expected : UInt8) : IO Unit := do
  let inv ← IO.ofExcept (make { argv := some (args.map fun s => .exact s.toUTF8.data.toList) })
  let values ← IO.ofExcept (entry inv)
  let record ← HostReplay.execute inv values (.generate (provider inv)) 200
  let again ← HostReplay.verify inv record
  unless record.steps == record.repeated && again.steps == again.repeated &&
      again.exit == expected do throw (IO.userError s!"expected {expected}, got {again.exit}")

  let .ok () := compareExit inv.id expected.toNat again | throw (IO.userError "exit comparison")
  let .error _ := compareExit inv.id (expected.toNat + 1) again | throw (IO.userError "wrong exit accepted")
  refuses { inv with arrange := {} } record "invocation mismatch"
  refuses inv { record with exit := expected + 1 } "reported exit mismatch"
  refuses inv { record with answers := record.answers.pop } "missing reply"
  refuses inv { record with repeated := record.repeated + 1 } "tracking counts"
  let some first := record.answers[0]? | throw (IO.userError "no close reply")
  refuses inv { record with answers := #[{ first with call := first.call + 1 }] ++ record.answers.extract 1 record.answers.size }
    "wrong reply key"

private def sample (name : String) : Conformance.Case :=
  { id := name, source := name, rules := [], multiple := false, kind := "run", rejections := [] }

private def audit (ids results : List String) : String :=
  match HostReplay.coverage (ids.map sample) results with
  | .ok _ => "complete"
  | .error e => e

#guard audit ["a","b"] ["b","a"] == "complete"
#guard audit ["a","a"] ["a"] == "duplicate run case a"
#guard audit ["a","b"] ["a","a"] == "duplicate result a"
#guard audit ["a","b"] ["b"] == "missing result a"
#guard audit ["a"] ["a","b"] == "unexpected result b"

private def exercise (make : Conformance.Arrangement → Except String HostReplay.Invocation) :
    IO Unit := do
  check make ["case", "alpha", "beta"] 0
  check make ["case", "alpha"] 10

-- Keep the controlled transport check independent of source reading failures.
#eval exercise (fun a => .ok (invocation a))

#eval show IO Unit from do
  match readParallel given program with
  | .error forms => throw (IO.userError s!"unread argument program: {reprStr forms}")
  | .ok r => exercise (HostReplay.Invocation.ofReading "run-sysarg-count-and-get" r)

end Kernel.ReadProgram.Fixtures.HostArguments
