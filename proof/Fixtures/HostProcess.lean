import Fixtures.HostInvocation

namespace Kernel.HostReplay.Native
open Prelude

private def hex (xs : List UInt8) : String :=
  let digit := fun (n : Nat) => Char.ofNat (if n < 10 then 48 + n else 87 + n)
  "x" ++ String.ofList (xs.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

private def text (s : String) := s.toUTF8.data.toList

private def command (inv : Invocation) (ids : Identities) (r : Request SourcePt) : IO String := do
  let some decl := inv.built.callable? r.fn | throw (IO.userError "no host declaration")
  let .decl m name := decl.inst.fn | throw (IO.userError "not a module declaration")
  unless m.pkg == inv.built.parts.raw.stdRoot do throw (IO.userError "wrong package")
  let fn := String.intercalate "." (m.path ++ [name])
  let owned := r.args.filterMap fun a => match a.value with | .owned v => some v | _ => none
  for a in r.args do
    for (_, value) in a.contents do
      let some (.owned v) := value | throw (IO.userError "missing reference contents")
      let some id := label? v | throw (IO.userError "missing capability")
      let some obj := ids.find? (·.id == id) | throw (IO.userError "unknown capability")
      unless obj.leaf.typeName == (match a.name with
        | "args" => "std::text::Args"
        | "factory" => "std::io::HandleFactory"
        | "clock" => "std::time::Clock"
        | _ => "") do throw (IO.userError s!"wrong {fn} capability {a.name}")
  match fn, owned with
  | "text.args_count", [] | "time.now", [] => return fn
  | "text.arg_get", [.int 64 false i] | "process.exit_status", [.int 8 false i] =>
    return s!"{fn} {i}"
  | "fs.close_directory_write", [v] | "fs.close_directory", [v] =>
    let expected := if name == "close_directory" then "std::fs::DirectoryRead" else "std::fs::DirectoryWrite"
    unless ids.any (fun i => label? v == some i.id && i.leaf.typeName == expected) do
      throw (IO.userError "wrong directory half")
    return fn
  | "time.instant_after", [.agg false 0 (.full (.int 64 false ticks) .nil), .int 64 false ns] =>
    return s!"{fn} {ticks} {ns}"
  | _, _ => throw (IO.userError s!"unsupported host call {fn} at {reprStr r.point}")

private def readNat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s!"invalid host number {s}")
  return n

private def answer (r : Request SourcePt) (serial : Nat) (words : List String) : IO Answer := do
  let make := fun (v : Owned) (ids : Identities) => Answer.mk r.origin r.call ⟨v, ids⟩ []
  let item := fun path ty content =>
    Identity.mk (.result r.origin r.call) ⟨path, ty⟩ serial (some content)
  match words with
  | ["number", n] => return make (.int 64 false (← readNat n)) []
  | ["instant", n] => return make (pack [.int 64 false (← readNat n)]) []
  | ["unit"] => return make (pack [.unit] okTag) []
  | ["invalid"] => return make (pack [pack []] errTag) []
  | ["string", encoded] =>
    let 'x' :: chars := encoded.toList | throw (IO.userError "missing string bytes")
    let data ← IO.ofExcept (Conformance.Arrangement.pairs chars)
    return make (pack [pack []] okTag) [item [0] "std::text::HostString" (.bytes data)]
  | ["status", s] =>
    let n ← readNat s
    unless n < 256 do throw (IO.userError "invalid exit code")
    return make (pack []) [item [] "std::process::ExitStatus" (.status n.toUInt8)]
  | ["io", tag, code, origin] =>
    let t ← readNat tag
    let fields ← if t == 12 || t == 13 then pure [] else
      pure [Owned.int 32 false (← readNat code), Owned.int 8 false (← readNat origin)]
    return make (pack [pack fields t] errTag) []
  | _ => throw (IO.userError s!"bad host reply {words}")

private def beginInvocation (inv : Invocation) (cwd executable : String)
    (exchange : String → IO (List String)) : IO (List (String × InputValue)) := do
  let a := inv.arrange
  for (path, content) in a.files do
    let request := match content with
      | .directory => s!"directory {hex path}"
      | .file data => s!"file {hex path} {hex (data.resolve (text cwd))}"
      | .link target => s!"link {hex path} {hex target}"
    unless (← exchange request) == ["ready"] do throw (IO.userError "fixture rejected")
  let argv := a.arguments (text cwd) (text executable)
  let out := hex (text (a.stdout.getD ""))
  let err := hex (text (a.stderr.getD ""))
  let args := String.intercalate " " (argv.map hex)
  let argsLine := s!"begin {out} {err} {hex (a.stdin.getD [])} {argv.length} {args}"
  let ["inputs", drivers, pid] ← exchange argsLine | throw (IO.userError "missing process inputs")
  IO.ofExcept (processEntry inv (← readNat drivers) (← readNat pid))

def run (executable : String) (inv : Invocation) (limit : Nat) : IO Frozen :=
  IO.FS.withTempDir fun dir => do
    let cwd ← IO.FS.realPath dir
    let child ← IO.Process.spawn { cmd := executable, cwd := some cwd, setsid := true,
      stdin := .piped, stdout := .piped }
    try
      let send : String → IO Unit := fun line => do
        child.stdin.putStrLn line
        child.stdin.flush
      let exchange : String → IO (List String) := fun line => do
        send line
        let line ← child.stdout.getLine
        if line.isEmpty || line.startsWith "error " then throw (IO.userError s!"{inv.id}: host stopped {line}")
        pure (line.trimAscii.toString.splitOn " ")
      let entry ← beginInvocation inv cwd.toString executable exchange
      let ids := entry.flatMap (·.2.identities)
      let serial ← IO.mkRef ids.length
      let responses ← IO.mkRef ([] : List Answer)
      let provider : Provider := {
        submit := fun r => do
          let reply ← exchange (← command inv ids r)
          let a ← answer r (← serial.get) reply
          serial.modify (· + 1)
          responses.modify (a :: ·)
        receive := fun r _ => do
          let matchesKey := fun (a : Answer) => a.origin == r.origin && a.call == r.call
          let found := (← responses.get).find? matchesKey
          responses.modify (fun xs => xs.filter fun a => !matchesKey a)
          return found }
      let result ← execute inv entry (.generate provider) limit
      send "end"
      let rc ← child.wait
      unless rc == 0 do throw (IO.userError s!"{inv.id}: host exited {rc}")
      return result
    catch e =>
      if (← child.tryWait).isNone then
        child.kill
        let _ ← child.wait
      throw e

end Kernel.HostReplay.Native
