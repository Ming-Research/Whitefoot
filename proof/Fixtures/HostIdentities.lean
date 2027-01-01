import Fixtures.HostTracking

namespace Kernel.HostReplay

/-- Delivery location and object identity are distinct. A subsequent write
can give back a resource introduced at the entry. -/
inductive DeliverySite where
  | argument (name : String)
  | caller (name : String)
  | object (index : Nat)
  | result (origin : StrandId) (call : Nat)
  | write (origin : StrandId) (call index : Nat)
  | counted (origin : StrandId) (index : Nat)
  | termination
  deriving DecidableEq, Repr

structure Leaf where
  path : Path
  typeName : String
  deriving DecidableEq

inductive Content where
  | status (code : UInt8)
  | bytes (data : List UInt8)
  | resource (group : Nat)
  deriving DecidableEq

structure Identity where
  source : DeliverySite
  leaf : Leaf
  id : Nat
  /-- A reference to an earlier definition carries no new content. -/
  definition : Option Content

abbrev Identities := List Identity

def statusCode (ids : Identities) (returned : List Held) : Except String UInt8 := do
  let [.owned v] := returned | throw "expected a single status"
  let some id := label? v | throw "missing status identity"
  let some item := ids.find? (fun i => i.id == id && i.definition.isSome)
    | throw "unknown status identity"
  let some (.status code) := item.definition | throw "wrong status type"
  return code

/-- The caller derives the required leaves from the declaration and actual
variant. The record must supply exactly those leaves, in order. -/
def restore (prior : Identities) (source : DeliverySite) (value : Owned) (required : List Leaf)
    (records : Identities) : Except String (Owned × Identities) := do
  unless required.length == records.length do throw "missing or extra identity"
  let mut ids := prior
  let mut result := value
  for leaf in required, record in records do
    unless record.source == source && record.leaf.path == leaf.path do throw "wrong identity location"
    unless record.leaf.typeName == leaf.typeName do throw "wrong identity type"
    if ids.any (fun i => i.source == source && i.leaf.path == leaf.path) then
      throw "duplicate identity location"
    let previous := ids.find? fun i => i.id == record.id && i.definition.isSome
    match record.definition, previous with
    | some _, some _ => throw "duplicate identity definition"
    | none, none => throw "identity used before definition"
    | none, some old =>
      unless old.leaf.typeName == leaf.typeName do throw "wrong reference type"
    | some content, none =>
      let compatible := match content with
        | .status _ => leaf.typeName == "std::process::ExitStatus"
        | .bytes _ => leaf.typeName == "std::text::HostString"
        | .resource _ => leaf.typeName != "std::process::ExitStatus" &&
          leaf.typeName != "std::text::HostString"
      unless compatible do throw "wrong identity content"
    unless result.at? leaf.path == some (.agg false 0 .nil) do throw "expected fieldless value"
    let v := labelled record.id
    if leaf.path.isEmpty then result := v
    else
      let some updated := result.setAt leaf.path (some v) | throw "missing identity path"
      result := updated
    ids := record :: ids
  unless eraseValue result == value do throw "identity changed formal value"
  return (result, ids)

end Kernel.HostReplay
