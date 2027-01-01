import Whitefoot.ReadProgram.Parallel.Defs
import Fixtures.HostInvocation
import Fixtures.HostRunSource

namespace Kernel.ReadProgram.Fixtures.HostArguments
open HostReplay Prelude

private def program := HostRunSource.fromCase
  (include_str "../../tests/conformance/cases/run-sysarg-count-and-get.wf")

def invocationOf (id : String) (program : SourceProgram) (arrange : Conformance.Arrangement) : IO HostReplay.Invocation := do
  let start ← IO.monoMsNow
  let b := builtOf given program
  let o := outerOf b
  -- Use the same sites and ownership reading as readParallel. The
  -- bare row parameters lack assignment, scope exit and release data.
  let unread := unreadSource given program ++ o.unread ++ (selectedOf b).unread
  unless unread.isEmpty do
    throw (IO.userError s!"{id}: unread source ({unread.length}): {reprStr (unread.take 6)}")
  let read ← IO.monoMsNow
  let selected := programSites b o
  let chosen ← IO.monoMsNow
  let points ← IO.ofExcept ((readPointsChecked b o selected).mapError fun errors =>
    s!"{id}: unread bodies: {reprStr errors}")
  let sites := points.code
  let doneAt ← IO.monoMsNow
  IO.println s!"{id}: reading {read-start} ms, {selected.length} sites {chosen-read} ms, bodies {doneAt-chosen} ms"
  let apps := o.apps.map Prod.fst
  let prepare : Inputs → Except String LinkedSites := fun inputs => do
    let some c := Reader.linkSites sites b.inv apps inputs | throw "not linked"
    return c
  return { id, built := b, prepare, arrange }

def invocation := invocationOf "run-sysarg-count-and-get" program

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

/-- The source name of a host call. Its key encodes the whole instance. -/
def callName (inv : HostReplay.Invocation) (r : Request SourcePt) : Option String := do
  let .decl _ name := (← inv.built.callable? r.fn).inst.fn | none
  return name

def refuses (inv : HostReplay.Invocation) (record : HostReplay.Frozen) (reason : String) :
    IO Unit := do
  try
    let _ ← HostReplay.verify inv record
  catch e =>
    if !e.toString.contains reason then throw e
    return
  throw (IO.userError s!"missed {reason}")

private def check (base : HostReplay.Invocation) (args : List String) (expected : UInt8) : IO Unit := do
  let inv := { base with arrange := { argv := some (args.map fun s => .exact s.toUTF8.data.toList) } }
  let values ← IO.ofExcept (processEntry inv 1 100)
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

#eval show IO Unit from do
  let base ← invocation {}
  check base ["case", "alpha", "beta"] 0
  check base ["case", "alpha"] 10

end Kernel.ReadProgram.Fixtures.HostArguments
