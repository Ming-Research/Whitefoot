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

private def occupied : Sparse → Nat → List Nat
  | .nil _, _ => []
  | .cell gap ps tail, base =>
    let index := base + gap
    let rest := occupied tail (index + 1)
    match ps with
    | .nil => rest
    | _ => index :: rest

/-- Walk only initialized slots and the selected variant. A host enum with
a nullary arm has no identity of its own. -/
private def leaves (tc : TypeCells Ty) : Nat → Ty → Owned → Path → Except String (List Leaf)
  | 0, _, _, _ => throw "unfinished identity walk"
  | n+1, t, v, path => do
    let .agg _ _ parts := v | return []
    if let .named (.host name) _ _ _ := t then
      if (tc.fields t).isEmpty && (tc.variants t).isEmpty && (tc.elem t).isNone then
        return [⟨path, name⟩]
    let mut result := #[]
    if let some elem := tc.elem t then
      let indices ← match v.at? [Layout.slots] with
        | some (.keyed s) => pure (occupied s 0)
        | some (.agg _ _ slots) => pure (slots.toList.zipIdx.filterMap fun (x, i) => x.map fun _ => i)
        | _ => throw "missing element slots"
      for i in indices do
        let some child := v.at? (Layout.slotPath i) | throw "missing element"
        result := result ++ (← leaves tc n elem child (path ++ Layout.slotPath i)).toArray
    else
      for (part, i) in parts.toList.zipIdx do
        if let some child := part then
          if let some field := partTy tc t v i then
            result := result ++ (← leaves tc n field child (path ++ [i])).toArray
    return result.toList

def requiredLeaves (tc : TypeCells Ty) (t : Ty) (v : Owned) : Except String (List Leaf) := do
  unless fitsTy tc t v do
    if let .agg _ _ ps := v then
      for (child, i) in ps.toList.zipIdx do
        if let some ft := partTy tc t v i then
          unless child.any (fitsTy tc ft) do
            throw s!"ill-typed input {reprStr t} at field {i}, expected {reprStr ft}"
    throw s!"ill-typed input {reprStr t}"
  leaves tc (v.size + 1) t v []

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

def restoreTyped (tc : TypeCells Ty) (prior : Identities) (source : DeliverySite)
    (ty : Ty) (v : Owned) (records : Identities) : Except String (Owned × Identities) := do
  restore prior source v (← requiredLeaves tc ty v) records

end Kernel.HostReplay
