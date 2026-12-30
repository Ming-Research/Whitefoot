import Whitefoot.Sparse

/-! # PRE-1 key sets, positions, and the storage account of a scan

The map's sparse indices identify places. The execution's position function
orders a scan. Neither depends on the other. A call obtains its extent from
the counted inputs, while a retry consults the same cost for the same set
and sequence of new keys. Invalid inputs give no execution of this operation.
-/

namespace Kernel.Prelude

abbrev MapKey := List (Fin 256)

private def modulus : Nat := 2 ^ 64

/-- Read the finite support of a map, in logical slot order. A consumed
entry or a partially moved payload cannot be scanned as if absent. -/
def mapKeys : Owned → Option (List MapKey)
  | .agg true 0 (.full .unit (.full (.int 64 false _) (.full .unit (.full (.keyed s) (.full (.keyed _) .nil))))) =>
    (s.cells 0).mapM fun (i, ps) =>
      match ps with
      | .full _ .nil => some (Sparse.bytes i)
      | _ => none
  | _ => none

-- spec PRE-1 1246f366fe93646e
def mapCount (m : Owned) : Option Nat := (mapKeys m).map List.length

-- spec PRE-1 2b0cf4d05c1dac7a
/-- The original capacity request, retained bytes including spare space,
and the distinct keys in first-insertion order. -/
structure KeySet where
  capacity : Nat := 0
  bytes : Nat := 0
  keys : List MapKey := []
  deriving DecidableEq

def KeySet.valid (ks : KeySet) : Bool :=
  decide (ks.capacity < modulus ∧ ks.bytes < modulus ∧ ks.keys.length < modulus ∧ ks.keys.Nodup) &&
    ks.keys.all fun k => decide (k.length < modulus)

namespace KeySet

/-- A valuation holds natural numbers. Encode the ordered keys of a
selection as a single captured value, with a marker before each byte and
a terminator after each key. Empty keys and zero bytes remain distinct. -/
private def frame : MapKey → MapKey
  | [] => [0]
  | b :: bs => 1 :: b :: frame bs

def capture (ks : KeySet) : Nat := Sparse.index (ks.keys.flatMap frame)

private def unframe : MapKey → Option (List MapKey)
  | [] => some []
  | x :: bs =>
    if x == 0 then ([] :: ·) <$> unframe bs else
    match bs with
    | [] => none
    | b :: rest =>
      if x == 1 then
        match unframe rest with
        | some (k :: ks) => some ((b :: k) :: ks)
        | _ => none
      else none

def capturedKeys (n : Nat) : Option (List MapKey) := unframe (Sparse.bytes n)

private theorem unframe_zero (tail : MapKey) :
    unframe (0 :: tail) = ([] :: ·) <$> unframe tail := by
  cases tail <;> rw [unframe] <;> rfl

private theorem unframe_one (tail : MapKey) (keys : List MapKey) (h : unframe tail = some keys) :
    ∀ k, unframe (frame k ++ tail) = some (k :: keys)
  | [] => by
    change unframe (0 :: tail) = _
    rw [unframe_zero, h] <;> rfl
  | b :: bs => by
    rw [frame, List.cons_append, List.cons_append, unframe]
    simp only [show ((1 : Fin 256) == 0) = false from rfl, Bool.false_eq_true,
      beq_self_eq_true, ↓reduceIte, unframe_one tail keys h bs]

theorem capturedKeys_capture (ks : KeySet) : capturedKeys ks.capture = some ks.keys := by
  rw [capturedKeys, capture, Sparse.bytes_index]
  induction ks.keys with
  | nil => rfl
  | cons k rest ih => exact unframe_one _ _ ih k

private def word (n : Nat) : Owned := .int 64 false (Int.ofNat n)

/-- Private storage of the opaque value. A length precedes each key,
including an empty key. No word is a field or a reference target. -/
def owned (ks : KeySet) : Owned :=
  let data := ks.keys.flatMap fun k =>
    word k.length :: k.map fun b => Owned.int 8 false (Int.ofNat b.val)
  .agg true 0 (Parts.ofList ((word ks.keys.length :: word ks.bytes :: word ks.capacity :: data).map some))

def byte : Option Owned → Option (Fin 256)
  | some (.int 8 false z) =>
    if h : 0 ≤ z ∧ z.toNat < 256 then some ⟨z.toNat, h.2⟩ else none
  | _ => none

private def readKeys : Nat → List (Option Owned) → Option (List MapKey)
  | 0, [] => some []
  | n + 1, some (.int 64 false len) :: rest => do
    guard (0 ≤ len)
    let key ← (rest.take len.toNat).mapM byte
    guard (key.length == len.toNat)
    return key :: (← readKeys n (rest.drop len.toNat))
  | _, _ => none

/-- The same reading is used by formation, the operations and their
measure projections. Reject holes, duplicate keys and trailing words. -/
def ofOwned : Owned → Option KeySet
  | .agg true 0 (.full (.int 64 false count) (.full (.int 64 false bytes)
      (.full (.int 64 false cap) data))) => do
    guard (0 ≤ count ∧ 0 ≤ bytes ∧ 0 ≤ cap)
    let ks : KeySet := ⟨cap.toNat, bytes.toNat, ← readKeys count.toNat data.toList⟩
    guard ks.valid
    return ks
  | _ => none

private theorem bytes_there : ∀ {xs : List (Option Owned)} {bs : List (Fin 256)}, xs.mapM byte = some bs →
    ∀ x ∈ xs, ∃ b s z, x = some (.int b s z)
  | [], _, _ => fun x mem => by cases mem
  | y :: ys, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, here, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, rest, _⟩ := Option.bind_eq_some_iff.1 h
    intro x mem
    rcases List.mem_cons.1 mem with rfl | mem
    · unfold byte at here
      split at here
      · exact ⟨_, _, _, rfl⟩
      · cases here
    · exact bytes_there rest x mem

private theorem mem_part {A : Type} (n : Nat) {l : List A} {x : A} (mem : x ∈ l) : x ∈ l.take n ∨ x ∈ l.drop n := by
  rw [← List.take_append_drop n l] at mem
  exact List.mem_append.1 mem

private theorem keys_there (m : Nat) : ∀ n ≤ m, ∀ (xs : List (Option Owned)) (ks : List MapKey),
    readKeys n xs = some ks → ∀ x ∈ xs, ∃ b s z, x = some (.int b s z) := by
  induction m with
  | zero =>
    intro n le xs ks h
    unfold readKeys at h
    split at h
    · exact fun x mem => by cases mem
    · omega
    · cases h
  | succ m ih =>
    intro n le xs ks h
    unfold readKeys at h
    split at h
    · exact fun x mem => by cases mem
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨key, bytes, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨more, after, _⟩ := Option.bind_eq_some_iff.1 h
      intro x mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨_, _, _, rfl⟩
      · exact (mem_part _ mem).elim (fun one => bytes_there bytes x one) fun one =>
          ih _ (by omega) _ _ after x one
    · cases h

/-- A value that is a key set has every part, and none of them has parts. -/
theorem ofOwned_parts {v : Owned} {ks : KeySet} (h : ofOwned v = some ks) :
    ∃ ps : Parts, v = .agg true 0 ps ∧ ∀ x ∈ ps.toList, ∃ b s z, x = some (.int b s z) := by
  unfold ofOwned at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨keys, read, _⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨_, rfl, fun x mem => ?_⟩
    simp only [Parts.toList, List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | mem
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
    · exact keys_there _ _ (Nat.le_refl _) _ _ read x mem
  · cases h

/-- What is read as a key set is valid as one. -/
theorem ofOwned_valid {v : Owned} {ks : KeySet} (h : ofOwned v = some ks) : ks.valid = true := by
  unfold ofOwned at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    rw [← Bool.not_eq_false]
    intro no
    rw [no] at ok
    simp [guard] at ok
  · cases h

def measure (v : Owned) (name : String) : Option Int := do
  let ks ← ofOwned v
  match name with
  | "len" => some (Int.ofNat ks.keys.length)
  | "bytes" => some (Int.ofNat ks.bytes)
  | _ => none

end KeySet

/-- The length returned and the bytes that must be written to the output.
The row has no writes for the remaining positions. -/
def KeySet.readKey (ks : KeySet) (i count : Nat) : Option (Nat × MapKey) := do
  let key ← ks.keys[i]?
  return (key.length, key.take count)

/-- Every acquisition contributes its full size before a later release
can lower the holding, including allocations used only temporarily. -/
inductive StorageMove where
  | acquire (bytes : Nat)
  | free (bytes : Nat)

structure StorageCost where
  required : List Nat := []
  moves : List StorageMove := []

-- spec PRE-1 02e5947024fa801f
-- spec PRE-1 b4315ffb9189f251
/-- The final holding and the peak increase over the entry holding. -/
def StorageCost.account (c : StorageCost) (entry : Nat) : Option (Nat × Nat) := do
  let acquired := c.moves.filterMap fun
    | .acquire n => some n
    | .free _ => none
  guard (acquired == c.required)
  let (retained, peak) ← c.moves.foldlM (fun (held, peak) move => do
    match move with
    | .acquire n => return (held + n, max peak (held + n))
    | .free n =>
      guard (n ≤ held)
      return (held - n, peak)) (entry, entry)
  guard (retained < modulus)
  return (retained, peak - entry)

-- spec PRE-1 efa8b3c1a78d90d0
/-- A single assignment of positions for the entire execution. Neither
the identity of a map nor a scan's limit or count is an argument. -/
structure MapInputs where
  position : MapKey → Fin (2^64) := fun _ => 0
  cost : KeySet → List MapKey → StorageCost := fun _ _ => {}
  /-- The order in which a release of a map, and a clear, take the values of
  the entries it holds. Two releases of equal entries, which name the same
  objects under the same keys, take one order here. -/
  releases : EntryOrder := {}

inductive ScanStep where
  | next (cursor : Nat)
  | needs (bytes : Nat)
  deriving DecidableEq

namespace MapInputs

/-- Insert a subsequence of the distinct keys of one map, or one key.
An already present key keeps both its index and its place in the set. -/
private def extend (input : MapInputs) (ks : KeySet) (ordered : List MapKey) :
    Option (KeySet × Nat) := do
  let fresh := ordered.filter fun k => !ks.keys.contains k
  let (bytes, increase) ← (input.cost ks fresh).account ks.bytes
  let out := { ks with keys := ks.keys ++ fresh, bytes }
  guard out.valid
  return (out, increase)

-- spec PRE-1 2b0cf4d05c1dac7a
-- spec PRE-1 7ec0d4b3ba396750
def insert (input : MapInputs) (ks : KeySet) (key : MapKey) : Option (KeySet × Nat) := do
  guard ks.valid
  let (out, _) ← input.extend ks [key]
  return (out, ks.keys.idxOf key)

private def byteOrder : MapKey → MapKey → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then byteOrder xs ys else decide (a.val < b.val)

private def orderedFrom (input : MapInputs) (cursor : Nat) (keys : List MapKey) : List MapKey :=
  let suffix := keys.filter fun k => decide (cursor ≤ (input.position k).val)
  suffix.mergeSort fun a b =>
    let i := (input.position a).val
    let j := (input.position b).val
    if i == j then byteOrder a b else decide (i < j)

-- spec PRE-1 fdbfdb160fe88bec
-- spec PRE-1 0392250b3c777228
-- spec PRE-1 30f005b129504fac
-- spec PRE-1 02e5947024fa801f
-- spec PRE-1 b4315ffb9189f251
-- spec PRE-1 1634590e4d28f23e
/-- The input extent is a mathematical endpoint. Count is a hint to its
producer and imposes no condition on it. Only the result wraps. -/
def scan (input : MapInputs) (m : Owned) (cursor extent : Nat) (limit : Option Nat)
    (ks : KeySet) : Option (KeySet × ScanStep) := do
  guard ks.valid
  guard (cursor < extent ∧ extent ≤ modulus)
  let suffix := input.orderedFrom cursor (← mapKeys m)
  let step := suffix.takeWhile fun k => decide ((input.position k).val < extent)
  let next := ScanStep.next (extent % modulus)
  match limit with
  | none =>
    let (out, _) ← input.extend ks step
    return (out, next)
  | some bound =>
    guard (bound < modulus)
    let first :: _ := suffix | return (ks, .next 0)
    let p := input.position first
    let group := suffix.takeWhile fun k => input.position k == p
    let (alone, need) ← input.extend ks group
    guard (ks.bytes ≤ alone.bytes)
    if need > bound then
      guard (need < modulus)
      return (ks, .needs need)
    guard (p.val < extent)
    let (out, peak) ← if step == group then some (alone, need) else input.extend ks step
    guard (peak ≤ bound ∧ ks.bytes ≤ out.bytes ∧ out.bytes ≤ ks.bytes + bound)
    return (out, next)

end MapInputs
end Kernel.Prelude
