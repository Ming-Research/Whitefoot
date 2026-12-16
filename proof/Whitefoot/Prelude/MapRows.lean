import Whitefoot.Places

/-! # Capturing a map entry or an ordered selection [OP-4, PRE-1] -/

namespace Kernel

/-- Map places use the bytes themselves, independently of scan position,
the number of occupied entries and every other captured key. -/
def Place.entry (p : Place) (key : Prelude.MapKey) : Place :=
  p.below [Layout.slots, Sparse.index key]

/-- The index of an entry in the view is its position in the selecting
set. No read of the map or allocation of a missing entry is required. -/
def Sel.entries (map : Place) (keys : Prelude.KeySet) : Sel :=
  .elems map (keys.keys.map map.entry)

namespace Row

variable {P : Type}

/-- Read the selected bytes once, in order, through ordinary accesses.
Only the bytes enter the identity of an entry. -/
def readKeyBytes : List Place → (Prelude.MapKey → Row P) → Row P
  | [], k => k []
  | p :: ps, k => .read p fun h =>
    match h with
    | .owned v =>
      match Prelude.KeySet.byte (some v) with
      | some b => readKeyBytes ps fun rest => k (b :: rest)
      | none => .outside "a key element must be a byte"
    | _ => .outside "a key element must be owned"

/-- A byte-key subscript captures the key's value. A later change to
the byte source leaves the reference at its original place. -/
def mapEntry (map bytes : Held) (k : Held → Row P) : Row P :=
  match map, bytes with
  | .ref p deps, .range _ ps _ =>
    readKeyBytes ps fun _ => k (.ref (p.below [Layout.slots, (ps.head?.map fun q => q.path.getLastD 0).getD 0]) deps)
  | _, _ => .outside "a map subscript needs a map and a byte range"

def readKeySet (q : Place) (k : Prelude.KeySet → Row P) : Row P :=
  .read q fun h =>
    match h with
    | .owned value =>
      match Prelude.KeySet.ofOwned value with
      | some keys => k keys
      | none => .outside "the selecting key set is malformed"
    | _ => .outside "the selector must name a key set"

/-- The second operand names the resolved selecting set. Capture that
place even for an empty selection, including dependencies of both paths. -/
def mapEntries (map selector : Held) (k : Held → Row P) : Row P :=
  match map, selector with
  | .ref p inherited, .ref q via =>
    readKeySet q fun keys => k ((Sel.entries p keys).capture (inherited ++ via ++ [q]))
  | _, _ => .outside "an entries selection needs two places"

/-- Count only present entries, after all preceding writes to the map. -/
def mapCount (map : Held) (k : Nat → Row P) : Row P :=
  match map with
  | .ref p _ => .read p fun h =>
    match h with
    | .owned v =>
      match Prelude.mapCount v with
      | some n => k n
      | none => .outside "a count requires a complete map"
    | _ => .outside "the map must be owned"
  | _ => .outside "map_count needs a map reference"

/-- Reinsertion writes the set too. REF-2 observes the access, even
when the stored key sequence and retained byte count are unchanged. -/
def keySetInsert (input : Prelude.MapInputs) (target bytes : Held) (k : Nat → Row P) : Row P :=
  match target, bytes with
  | .ref q _, .range _ ps _ =>
    readKeySet q fun keys => readKeyBytes ps fun key =>
      match input.insert keys key with
      | some (out, index) => if out == keys then k index else .write q (.owned out.owned) (k index)
      | none => .outside "invalid storage report for insertion"
  | _, _ => .outside "insertion needs a key set and a byte range"

private def writeBytes : List Place → Prelude.MapKey → Row P → Row P
  | _, [], next => next
  | p :: ps, b :: bs, next =>
    .write p (.owned (.int 8 false (Int.ofNat b.val))) (writeBytes ps bs next)
  | [], _ :: _, _ => .outside "the prefix exceeds the output range"

/-- Write through the actual argument's places. The result is the full
length even when the output holds only a prefix. -/
def keySetReadKey (keys : Held) (index : Nat) (out : Held) (k : Nat → Row P) : Row P :=
  match keys, out with
  | .ref q _, .range _ ps _ =>
    readKeySet q fun set =>
      match set.readKey index ps.length with
      | some (len, bytes) => writeBytes ps bytes (k bytes.length)
      | none => .outside "key_set_read_key requires an index below len"
  | _, _ => .outside "key_set_read_key needs a key set and an output range"

/-- Both scan forms use the same execution-wide costs and positions.
The count hint affects the choice of input extent only. -/
def mapScan (input : Prelude.MapInputs) (map keys : Held) (cursor extent : Nat)
    (limit : Option Nat) (k : Prelude.ScanStep → Row P) : Row P :=
  match map, keys with
  | .ref p _, .ref q _ =>
    .read p fun h =>
      match h with
      | .owned m => readKeySet q fun set =>
        match input.scan m cursor extent limit set with
        | some (_, .needs n) => .write q (.owned set.owned) (k (.needs n))
        | some (out, .next n) => .write q (.owned out.owned) (k (.next n))
        | none => .outside "invalid scan inputs"
      | _ => .outside "a scan reads a map value"
  | _, _ => .outside "a scan needs a map and a key set"

end Row
end Kernel
