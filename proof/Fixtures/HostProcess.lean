import Fixtures.HostInvocation

namespace Kernel.HostReplay.Native
open Prelude

private def hex (xs : List UInt8) : String :=
  let digit := fun (n : Nat) => Char.ofNat (if n < 10 then 48 + n else 87 + n)
  "x" ++ String.ofList (xs.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

private def text (s : String) := s.toUTF8.data.toList

private def referent (r : Request SourcePt) (name : String) : IO Owned := do
  let some a := r.args.find? (·.name == name) | throw (IO.userError s!"no parameter {name}")
  let [(_, some (.owned v))] := a.contents | throw (IO.userError s!"not a scalar reference {name}")
  return v

private def resource (ids : Identities) (v : Owned) (ty : String) : IO Identity := do
  let some id := label? v | throw (IO.userError s!"missing identity for {ty}")
  let some item := ids.find? (·.id == id) | throw (IO.userError s!"unknown identity {id}")
  unless item.leaf.typeName == "std::" ++ ty do throw (IO.userError s!"wrong type for {ty}")
  return item

private def directoryId (ids : Identities) (v : Owned) (write : Bool) : IO Nat := do
  let item ← resource ids v (if write then "fs::DirectoryWrite" else "fs::DirectoryRead")
  match item.source with
  | .argument _ => return 0
  | _ => return item.id + 1

private def byteArgument (r : Request SourcePt) (name : String) : IO String := do
  let some a := r.args.find? (·.name == name) | throw (IO.userError s!"no {name}")
  let data ← a.contents.mapM fun (_, h) => do
    let some (.owned (Owned.int 8 false byte)) := h | throw (IO.userError s!"missing {name} byte")
    pure byte.toNat.toUInt8
  return hex data

private def deadline : Owned → IO String
  | .agg false 0 .nil => pure "0 0"
  | .agg false 1 (.full (.agg false 0 (.full (.int 64 false ticks) .nil)) .nil) => pure s!"1 {ticks}"
  | _ => throw (IO.userError "bad deadline")

private def encode (ids : Identities) (serial : Nat) (r : Request SourcePt)
    (fn name : String) (owned : List Owned) : IO String := do
  let refId : String → String → IO Nat := fun arg ty => do
    let item ← resource ids (← referent r arg) ty
    pure item.id
  let wallClock : IO String := do
    let clock ← resource ids (← referent r "clock") "time::WallClock"
    match clock.source with
    | .argument _ => return "0"
    | _ => return s!"1 {clock.id}"
  match fn, owned with
  | "io.factory_share", [] => return s!"{fn} {serial}"
  | "process.stop_listen", [] =>
    let _ ← refId "stops" "process::StopSignals"
    return s!"{fn} {serial}"
  | "process.stop_next", [limit] =>
    let listener ← refId "listener" "process::StopListener"
    let some (_, fired) := r.cancellation | throw (IO.userError "missing stop watch")
    return s!"{fn} {serial} {listener} {← deadline limit} {if fired then 1 else 0}"
  | "process.close_stop_listener", [v] =>
    let listener ← resource ids v "process::StopListener"
    return s!"{fn} {listener.id}"
  | "process.open_files_limit", [] => return fn
  | "process.raise_open_files_limit", [Owned.int 64 false wanted] => return s!"{fn} {wanted}"
  | "time.wall_clock_share", [] => return s!"{fn} {← wallClock} {serial}"
  | "time.unix_nanoseconds", [] => return s!"{fn} {← wallClock}"
  | "time.local_offset_seconds", [Owned.int 64 true moment] => return s!"{fn} {← wallClock} {moment}"
  | "text.args_count", [] =>
    let _ ← refId "args" "text::Args"
    return fn
  | "text.arg_get", [Owned.int 64 false i] =>
    let _ ← refId "args" "text::Args"
    return s!"{fn} {serial} {i}"
  | "text.host_bytes_len", [] | "text.host_utf8_len", [] =>
    let value ← refId "value" "text::HostString"
    return s!"{fn} {value}"
  | "io.error_copy_description", [Owned.int 64 false lo, Owned.int 64 false hi]
  | "io.error_copy_class_description", [Owned.int 64 false lo, Owned.int 64 false hi] =>
    let .agg false tag fields ← referent r "error" | throw (IO.userError "expected IoError")
    let payload ← if tag == 12 || tag == 13 then do
      unless fields == Parts.nil do throw (IO.userError "unexpected IoError fields")
      pure "0 0"
    else do
      let .full (.int 32 false code) (.full (.int 8 false origin) .nil) := fields
        | throw (IO.userError "missing IoError fields")
      pure s!"{code} {origin}"
    return s!"{fn} {tag} {payload} {lo} {hi}"
  | "text.host_copy_bytes", [Owned.int 64 false lo, Owned.int 64 false hi]
  | "text.host_copy_name_bytes", [Owned.int 64 false lo, Owned.int 64 false hi]
  | "text.host_copy_utf8", [Owned.int 64 false lo, Owned.int 64 false hi] =>
    let value ← refId "value" "text::HostString"
    return s!"{fn} {value} {lo} {hi}"
  | "time.sleep_until", [Owned.agg false 0 (.full (Owned.int 64 false ticks) .nil)] =>
    let some (_, fired) := r.cancellation | throw (IO.userError "missing sleep watch")
    return s!"{fn} {serial} {ticks} {if fired then 1 else 0}"
  | "time.now", [] =>
    let _ ← refId "clock" "time::Clock"
    return fn
  | "time.clock_share", [] =>
    let _ ← refId "clock" "time::Clock"
    return fn
  | "process.meter_share", [] =>
    let _ ← refId "meter" "process::MemoryMeter"
    return fn
  | "process.exit_share", [] =>
    let _ ← refId "exit" "process::ProcessExit"
    return fn
  | "process.exit_status", [Owned.int 8 false i] => return s!"{fn} {i}"
  | "fs.close_directory_write", [v] | "fs.close_directory", [v] =>
    let root ← directoryId ids v (name == "close_directory_write")
    return s!"{fn} {root}"
  | "time.instant_after", [Owned.agg false 0 (.full (Owned.int 64 false ticks) .nil), Owned.int 64 false ns] =>
    return s!"{fn} {ticks} {ns}"
  | "net.socket_address_v4", [Owned.int 8 false a, Owned.int 8 false b, Owned.int 8 false c, Owned.int 8 false d, Owned.int 16 false port] =>
    return s!"{fn} {serial} {a} {b} {c} {d} {port}"
  | "net.socket_address_v6", groups =>
    unless groups.length == 9 do throw (IO.userError "IPv6 address arity")
    let parts ← groups.mapM fun v => do
      let Owned.int 16 false n := v | throw (IO.userError "IPv6 component")
      pure (toString n)
    return s!"{fn} {serial} {String.intercalate " " parts}"
  | "net.socket_address_ip", [] | "net.socket_address_port", [] =>
    let address ← refId "address" "net::SocketAddress"
    return s!"{fn} {address}"
  | "net.local_address", [] =>
    let receiver ← refId "receive" "net::TcpReceive"
    return s!"{fn} {serial} {receiver}"
  | "net.listener_address", [] =>
    let listener ← refId "listener" "net::TcpListener"
    return s!"{fn} {serial} {listener}"
  | "net.tcp_listen", [] =>
    let address ← refId "address" "net::SocketAddress"
    return s!"{fn} {serial} {address}"
  | "net.tcp_accept", [limit] | "net.tcp_connect", [limit] =>
    let some (_, fired) := r.cancellation | throw (IO.userError "missing connection watch")
    let endpoint ← if name == "tcp_accept" then refId "listener" "net::TcpListener"
      else refId "address" "net::SocketAddress"
    return s!"{fn} {serial} {endpoint} {← deadline limit} {if fired then 1 else 0}"
  | "net.receive_next", [Owned.int 64 false lo, Owned.int 64 false hi, limit] =>
    let some (_, fired) := r.cancellation | throw (IO.userError "missing receive watch")
    let receiver ← refId "receive" "net::TcpReceive"
    return s!"{fn} {serial} {receiver} {lo} {hi} {← deadline limit} {if fired then 1 else 0}"
  | "net.send_once", [Owned.int 64 false lo, Owned.int 64 false hi, limit] =>
    let some (_, fired) := r.cancellation | throw (IO.userError "missing send watch")
    let sender ← refId "send" "net::TcpSend"
    return s!"{fn} {serial} {sender} {← byteArgument r "source"} {lo} {hi} {← deadline limit} {if fired then 1 else 0}"
  | "net.close_receive", [v] | "net.close_send", [v] =>
    let item ← resource ids v (if name == "close_send" then "net::TcpSend" else "net::TcpReceive")
    return s!"{fn} {item.id}"
  | "net.close_listener", [v] | "fs.close_read", [v] =>
    let item ← resource ids v (if name == "close_read" then "fs::ReadFile" else "net::TcpListener")
    return s!"{fn} {item.id}"
  | "fs.relative_path", [v] =>
    let item ← resource ids v "text::HostString"
    return s!"{fn} {serial} {item.id}"
  | "fs.open_directory", [Owned.int 64 false lo, Owned.int 64 false hi]
  | "fs.open_directory_write", [Owned.int 64 false lo, Owned.int 64 false hi]
  | "fs.open_file", [Owned.int 64 false lo, Owned.int 64 false hi]
  | "fs.open_append", [Owned.int 64 false lo, Owned.int 64 false hi]
  | "fs.create_new_file", [Owned.int 64 false lo, Owned.int 64 false hi] =>
    let write := name != "open_file" && name != "open_directory"
    let root ← directoryId ids (← referent r "root") write
    let data ← byteArgument r "name"
    return s!"{fn} {serial} {root} {data} {lo} {hi}"
  | "fs.append_once", [Owned.int 64 false lo, Owned.int 64 false hi] =>
    let file ← refId "file" "fs::WriteFile"
    let data ← byteArgument r "source"
    return s!"{fn} {file} {data} {lo} {hi}"
  | "fs.close_write", [v] =>
    let file ← resource ids v "fs::WriteFile"
    return s!"{fn} {file.id}"
  | "fs.sync_file", [] =>
    let file ← refId "file" "fs::WriteFile"
    return s!"{fn} {file}"
  | "fs.truncate_file", [Owned.int 64 false length] =>
    let file ← refId "file" "fs::WriteFile"
    return s!"{fn} {file} {length}"
  | "fs.sync_directory", [] =>
    let root ← directoryId ids (← referent r "root") true
    return s!"{fn} {root}"
  | "fs.remove_file", [Owned.int 64 false lo, Owned.int 64 false hi] =>
    let root ← directoryId ids (← referent r "root") true
    let data ← byteArgument r "name"
    return s!"{fn} {root} {data} {lo} {hi}"
  | "fs.rename_file", [Owned.int 64 false a, Owned.int 64 false b, Owned.int 64 false c, Owned.int 64 false d]
  | "fs.move_file", [Owned.int 64 false a, Owned.int 64 false b, Owned.int 64 false c, Owned.int 64 false d] =>
    let moving := name == "move_file"
    let root ← directoryId ids (← referent r (if moving then "from_root" else "root")) true
    let target ← if moving then do
      let dest ← directoryId ids (← referent r "to_root") true
      pure s!"{dest} "
    else pure ""
    let src ← byteArgument r "from"
    let dst ← byteArgument r "to"
    return s!"{fn} {root} {src} {a} {b} {target}{dst} {c} {d}"
  | "fs.open_host_read", [] | "fs.open_host_directory_read", [] | "fs.open_host_directory", [] =>
    let _ ← refId "paths" "fs::HostPaths"
    let base ← directoryId ids (← referent r "base") false
    let path ← refId "path" "text::HostString"
    return s!"{fn} {serial} {base} {path}"
  | "fs.open_host_read_bytes", [Owned.int 64 false lo, Owned.int 64 false hi, Owned.agg false enc .nil]
  | "fs.open_host_directory_read_bytes", [Owned.int 64 false lo, Owned.int 64 false hi, Owned.agg false enc .nil]
  | "fs.open_host_directory_bytes", [Owned.int 64 false lo, Owned.int 64 false hi, Owned.agg false enc .nil] =>
    let _ ← refId "paths" "fs::HostPaths"
    let base ← directoryId ids (← referent r "base") false
    let data ← byteArgument r "path"
    return s!"{fn} {serial} {base} {data} {lo} {hi} {enc}"
  | "fs.open_directory_source", [] =>
    let root ← directoryId ids (← referent r "directory") false
    return s!"{fn} {serial} {root}"
  | "fs.directory_next", [Owned.int 64 false lo, Owned.int 64 false hi] =>
    let source ← refId "source" "fs::DirectorySource"
    return s!"{fn} {source} {lo} {hi}"
  | "fs.close_directory_source", [v] =>
    let source ← resource ids v "fs::DirectorySource"
    return s!"{fn} {source.id}"
  | "fs.open_read", [] =>
    let root ← directoryId ids (← referent r "root") false
    let path ← refId "path" "fs::RelativePath"
    return s!"{fn} {serial} {root} {path}"
  | "io.write_once", [Owned.int _ _ lo, Owned.int _ _ hi, limit] =>
    let obj ← resource ids (← referent r "output") "io::OutputStream"
    let stream : Nat ← match obj.leaf.path with
      | [3] => pure 0
      | [4] => pure 1
      | _ => throw (IO.userError "unknown output stream")
    let data ← byteArgument r "source"
    return s!"{fn} {stream} {data} {lo} {hi} {← deadline limit}"
  | "fs.read_at", [Owned.int _ _ off, Owned.int _ _ lo, Owned.int _ _ hi] =>
    let file ← refId "file" "fs::ReadFile"
    return s!"{fn} {file} {off} {lo} {hi}"
  | "io.read_next", [Owned.int _ _ lo, Owned.int _ _ hi, limit] =>
    let _ ← refId "input" "io::InputStream"
    return s!"{fn} {lo} {hi} {← deadline limit}"
  | _, _ => throw (IO.userError s!"unsupported host call {fn} at {reprStr r.point}")

private def command (inv : Invocation) (ids : Identities) (serial : Nat) (r : Request SourcePt) : IO String := do
  let some decl := inv.built.callable? r.fn | throw (IO.userError "no host declaration")
  let .decl m name := decl.inst.fn | throw (IO.userError "not a module declaration")
  unless m.pkg == inv.built.parts.raw.stdRoot do throw (IO.userError "wrong package")
  let fn := String.intercalate "." (m.path ++ [name])
  let owned : List Owned := r.args.filterMap fun a => match a.value with | .owned v => some v | _ => none
  let line ← encode ids serial r fn name owned
  if r.args.any (·.name == "factory") then
    let factory ← resource ids (← referent r "factory") "io::HandleFactory"
    if let .result .. := factory.source then return s!"using {factory.id} {line}"
  return line

private def readNat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s!"invalid host number {s}")
  return n

private def signed64 (s : String) : IO Owned := do
  let some n := s.toInt? | throw (IO.userError s!"invalid signed host number {s}")
  unless -(2^63 : Int) ≤ n && n < (2^63 : Int) do throw (IO.userError "calendar value out of range")
  return .int 64 true n

private def readFits (lo hi : Int) (size endpoint count : Nat) : Bool :=
  0 ≤ lo && lo ≤ hi && hi.toNat ≤ size && endpoint == lo.toNat + count && endpoint ≤ hi.toNat

#guard readFits 1 3 8 3 2
#guard !readFits 1 3 8 4 3
#guard !readFits 1 3 8 3 1
#guard !readFits 1 9 8 3 2

private def readAnswer (ids : Identities) (r : Request SourcePt) (endpoint : Nat)
    (data : List UInt8) : IO Answer := do
  let some dest := r.args.find? (·.name == "destination") | throw (IO.userError "no destination")
  let some start := r.args.find? (·.name == "start") | throw (IO.userError "no start")
  let .owned (.int 64 false lo) := start.value | throw (IO.userError "bad start")
  let some stop := r.args.find? (·.name == "end") | throw (IO.userError "no end")
  let .owned (.int 64 false hi) := stop.value | throw (IO.userError "bad end")
  unless readFits lo hi dest.contents.length endpoint data.length do
    throw (IO.userError "bad read endpoint")
  let mut writes : Array InputValue := #[]
  for (p, i) in r.targets.zipIdx do
    let some (_, h) := (r.args.flatMap (·.contents)).find? (·.1 == p)
      | throw (IO.userError "unknown write target")
    let some (.owned old) := h | throw (IO.userError "missing write target")
    if let some j := dest.contents.findIdx? (·.1 == p) then
      if j >= endpoint then break
      let v ← if j < lo.toNat then pure old else do
        let some byte := data[j - lo.toNat]? | throw (IO.userError "short read data")
        pure (Owned.int 8 false byte.toNat)
      writes := writes.push ⟨v, []⟩
    else
      let some id := label? old | throw (IO.userError "missing owner")
      let some prior := ids.find? (·.id == id) | throw (IO.userError "unknown owner")
      let same := Identity.mk (.write r.origin r.call i) ⟨[], prior.leaf.typeName⟩ id none
      writes := writes.push ⟨eraseValue old, [same]⟩
  return ⟨r.origin, r.call, ⟨pack [.int 64 false endpoint] okTag, []⟩, writes.toList⟩

private def ioErrorValue (tag code origin : String) : IO Owned := do
    let t ← readNat tag
    let fields ← if t == 12 || t == 13 then pure [] else
      pure [Owned.int 32 false (← readNat code), Owned.int 8 false (← readNat origin)]
    return pack fields t

private def listingAnswer (ids : Identities) (r : Request SourcePt) (n count encoded : String)
    (outcome : List String) : IO Answer := do
  let 'x' :: chars := encoded.toList | throw (IO.userError "missing directory bytes")
  let endpoint ← readNat n
  let entries ← readNat count
  let data ← IO.ofExcept (Conformance.Arrangement.pairs chars)
  let batch ← readAnswer ids r endpoint data
  let status ← match outcome with
    | ["ok"] => pure (pack [.unit] okTag)
    | ["end"] => pure (pack [pack []] errTag)
    | ["io", tag, code, origin] => do
      let problem ← ioErrorValue tag code origin
      pure (pack [pack [problem] 1] errTag)
    | _ => throw (IO.userError "bad directory status")
  let value := pack [status, .int 64 false endpoint, .int 64 false entries]
  return { batch with result := ⟨value, []⟩ }

private def answer (ids : Identities) (r : Request SourcePt) (serial : Nat) (words : List String) : IO Answer := do
  let make := fun (v : Owned) (ids : Identities) => Answer.mk r.origin r.call ⟨v, ids⟩ []
  let item := fun path ty content =>
    Identity.mk (.result r.origin r.call) ⟨path, ty⟩ serial (some content)
  match words with
  | ["factory"] =>
    let group ← IO.ofExcept (factoryGroup ids r)
    return make (pack []) [item [] "std::io::HandleFactory" (.resource group)]
  | ["listener"] =>
    return make (pack [pack []] okTag) [item [0] "std::process::StopListener" (.resource serial)]
  | ["stop", kind] =>
    let tag ← readNat kind
    unless tag < 2 do throw (IO.userError "invalid stop kind")
    return make (pack [pack [] tag] okTag) []
  | ["listing"] =>
    return make (pack [pack []] okTag) [item [0] "std::fs::DirectorySource" (.resource serial)]
  | "batch" :: n :: count :: encoded :: outcome => listingAnswer ids r n count encoded outcome
  | ["read", n, encoded] =>
    let 'x' :: chars := encoded.toList | throw (IO.userError "missing read bytes")
    readAnswer ids r (← readNat n) (← IO.ofExcept (Conformance.Arrangement.pairs chars))
  | ["port", n] => return make (.int 16 false (← readNat n)) []
  | "ipv4" :: parts | "ipv6" :: parts =>
    let v4 := words.head? == some "ipv4"
    unless parts.length == (if v4 then 4 else 8) do throw (IO.userError "bad IP address")
    let fields ← parts.mapM fun n => do
      pure (Owned.int (if v4 then 8 else 16) false (← readNat n))
    return make (pack fields (if v4 then 0 else 1)) []
  | ["endpoint"] =>
    return make (pack [pack []] okTag) [item [0] "std::net::SocketAddress" (.resource serial)]
  | ["connection"] | ["connection", "peer"] =>
    let accepted := words.length == 2
    let base : Path := if accepted then [0, 0] else [0]
    let pair := pack [pack [], pack []]
    let result := if accepted then pack [pair, pack []] else pair
    let receive := item (base ++ [0]) "std::net::TcpReceive" (.resource serial)
    let sender := Identity.mk (.result r.origin r.call) ⟨base ++ [1], "std::net::TcpSend"⟩
      (serial + 1) (some (.resource serial))
    let peer := Identity.mk (.result r.origin r.call) ⟨[0, 1], "std::net::SocketAddress"⟩
      (serial + 2) (some (.resource (serial + 2)))
    return make (pack [result] okTag) (if accepted then [receive, sender, peer] else [receive, sender])
  | ["address"] => return make (pack []) [item [] "std::net::SocketAddress" (.resource serial)]
  | ["path"] => return make (pack [pack []] okTag) [item [0] "std::fs::RelativePath" (.resource serial)]
  | ["directory-pair"] =>
    let rd := item [0, 0] "std::fs::DirectoryRead" (.resource serial)
    let wr := Identity.mk (.result r.origin r.call) ⟨[0, 1], "std::fs::DirectoryWrite"⟩
      (serial + 1) (some (.resource (serial + 1)))
    return make (pack [pack [pack [], pack []]] okTag) [rd, wr]
  | ["directory-read"] | ["directory-write"] | ["writable"] =>
    let ty := if words == ["writable"] then "std::fs::WriteFile"
      else if words == ["directory-read"] then "std::fs::DirectoryRead" else "std::fs::DirectoryWrite"
    return make (pack [pack []] okTag) [item [0] ty (.resource serial)]
  | ["opened"] =>
    let ty := if r.args.any (·.name == "address") then "std::net::TcpListener" else "std::fs::ReadFile"
    return make (pack [pack []] okTag) [item [0] ty (.resource serial)]
  | ["progress", n] => return make (pack [.int 64 false (← readNat n)] okTag) []
  | ["eof"] => return make (pack [pack []] errTag) []
  | ["number", n] => return make (.int 64 false (← readNat n)) []
  | ["instant", n] => return make (pack [.int 64 false (← readNat n)]) []
  | ["cancelled"] => return make (pack [.unit] errTag) []
  | ["unit"] => return make (pack [.unit] okTag) []
  | ["required", n] => return make (pack [pack [.int 64 false (← readNat n)]] errTag) []
  | ["invalid-copy"] => return make (pack [pack [] 1] errTag) []
  | ["invalid"] => return make (pack [pack []] errTag) []
  | ["string", encoded] =>
    let 'x' :: chars := encoded.toList | throw (IO.userError "missing string bytes")
    let data ← IO.ofExcept (Conformance.Arrangement.pairs chars)
    return make (pack [pack []] okTag) [item [0] "std::text::HostString" (.bytes data)]
  | ["limits", soft, hard] =>
    let limits := pack [.int 64 false (← readNat soft), .int 64 false (← readNat hard)]
    return make (pack [limits] okTag) []
  | ["clock"] => return make (pack []) [item [] "std::time::Clock" (.resource serial)]
  | ["meter"] => return make (pack []) [item [] "std::process::MemoryMeter" (.resource serial)]
  | ["wall-clock"] => return make (pack []) [item [] "std::time::WallClock" (.resource serial)]
  | ["calendar", n] => return make (← signed64 n) []
  | ["no-offset"] => return make (pack []) []
  | ["offset", n] => return make (pack [← signed64 n] 1) []
  | ["exit-capability"] =>
    return make (pack []) [item [] "std::process::ProcessExit" (.resource serial)]
  | ["status", s] =>
    let n ← readNat s
    unless n < 256 do throw (IO.userError "invalid exit code")
    return make (pack []) [item [] "std::process::ExitStatus" (.status n.toUInt8)]
  | ["io", tag, code, origin] =>
    let e ← ioErrorValue tag code origin
    let problem := if r.args.any (·.name == "destination") then pack [e] 1 else e
    return make (pack [problem] errTag) []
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

def run (executable : String) (inv : Invocation) (limit : Nat) : IO Frozen := do
  let code ← IO.ofExcept (inv.prepare inv.inputs)
  IO.FS.withTempDir fun dir => do
    let cwd ← IO.FS.realPath dir
    let child ← IO.Process.spawn {
      cmd := executable, cwd := some cwd, setsid := true, stdin := .piped, stdout := .piped }
    try
      let send : String → IO Unit := fun line => do
        try
          child.stdin.putStrLn line
          child.stdin.flush
        catch e =>
          let op := (line.splitOn " ").headD "?"
          let status ← child.tryWait
          throw (IO.userError s!"{inv.id}: sending {op}, host status {reprStr status}: {e}")
      let exchange : String → IO (List String) := fun line => do
        send line
        let line ← child.stdout.getLine
        if line.isEmpty || line.startsWith "error " then throw (IO.userError s!"{inv.id}: host stopped {line}")
        pure (line.trimAscii.toString.splitOn " ")
      let entry ← beginInvocation inv cwd.toString executable exchange
      let ids := entry.flatMap (·.2.identities)
      let objects ← IO.mkRef ids
      let serial ← IO.mkRef ids.length
      let responses ← IO.mkRef ([] : List Answer)
      let watched ← IO.mkRef ([] : List (Nat × Request SourcePt))
      let provider : Provider := {
        submit := fun r => do
          let id ← serial.get
          let reply ← exchange (← command inv (← objects.get) id r)
          if reply == ["waiting"] then
            watched.modify ((id, r) :: ·)
            -- An accepted connection introduces three identities when it arrives.
            serial.modify (· + 3)
          else
            let a ← answer (← objects.get) r id reply
            objects.modify (a.result.identities ++ ·)
            serial.modify (· + max 1 a.result.identities.length)
            responses.modify (a :: ·)
        update := fun store => do
          for (id, r) in (← watched.get) do
            let some (obj, fired) := r.cancellation | throw (IO.userError "wait without a watch")
            if !fired then
              let some (.owned state) := store.root? (.state obj)
                | throw (IO.userError "lost pending watch")
              if state.at? [0] == some (Owned.bool true) then
                unless (← exchange s!"wait.fire {id}") == ["fired"] do
                  throw (IO.userError "watch update failed")
                watched.modify fun ts => ts.map fun t =>
                  if t.1 == id then (id, { r with cancellation := some (obj, true) }) else t
        waitReady := do
          let ts ← watched.get
          if (← responses.get).isEmpty && !ts.isEmpty then
            let key :: result ← exchange "wait.take" | throw (IO.userError "missing wait result")
            let id ← readNat key
            let some (_, r) := ts.find? (·.1 == id) | throw (IO.userError "unknown wait result")
            let a ← answer (← objects.get) r id result
            objects.modify (a.result.identities ++ ·)
            watched.set (ts.filter (·.1 != id))
            responses.set [a]
        receive := fun r _ => do
          let matchesKey := fun (a : Answer) => a.origin == r.origin && a.call == r.call
          let found := (← responses.get).find? matchesKey
          responses.modify (fun xs => xs.filter fun a => !matchesKey a)
          return found }
      let result ← executePrepared inv code entry (.generate provider) limit inv.inputs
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
