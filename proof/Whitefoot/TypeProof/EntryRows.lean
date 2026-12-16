import Whitefoot.TypeProof.InstanceChecks

/-! # Full instances behind the entry's closure rows (L3, piece 14.4) -/

namespace Kernel
namespace L3
open Modules (Inst DeclRef)

/-- Only the initial row lacks a parent. All rows in the replayed tail
carry the index of the caller that discovered them. -/
theorem BreadthFirst.parentless {succs : Inst → List Inst} {r : DeclRef} {vs : ClosureRows}
    (order : BreadthFirst succs r vs) {k : Nat} {key : Inst}
    (get : vs[k]? = some (key, none)) : k = 0 ∧ key = ⟨r, [], []⟩ := by
  cases k with
  | zero =>
    have head := order.1
    cases vs with
    | nil => simp at get
    | cons v vs =>
      change some v = _ at head get
      exact ⟨rfl, congrArg Prod.fst (Option.some.inj (get.symm.trans head))⟩
  | succ k =>
    have tail : (vs.drop 1)[k]? = some (key, none) := by
      rw [List.getElem?_drop, Nat.add_comm]
      exact get
    rw [order.2.2.2] at tail
    obtain ⟨_, _, row⟩ := List.mem_flatMap.mp (List.mem_of_getElem? tail)
    obtain ⟨_, _, eq⟩ := List.mem_map.mp row
    cases eq

namespace EntryRows

private abbrev Table := Array (Option Instance)

private def lookup (table : Table) (k : Nat) : Option Instance :=
  table[k]?.join

private def next (enc : Encoding) (calls : Instance → List (Modules.Site × Instance))
    (table : Table) (row : Inst × Option Nat) : Option Instance := do
  match row.2 with
  | none =>
    if table.isEmpty then some (root row.1.fn) else none
  | some j =>
    let caller ← lookup table j
    let hit ← (calls caller).find? fun call => row.1 == enc.pack call.2
    return hit.2

private def build (enc : Encoding) (calls : Instance → List (Modules.Site × Instance))
    (vs : ClosureRows) : Table :=
  vs.foldl (fun table row => table.push (next enc calls table row)) #[]

/-- Bind the result on a closure once and use it for all its indices.
Failed lookups keep their slots so that parent indices never shift. -/
def liftRows (enc : Encoding) (ops : RequestOps) : RowReader :=
  fun pr l3 p vs => lookup (build enc (ops.calls pr l3 p) vs)

private theorem lookup_push {t : Table} {k : Nat} (lt : k < t.size) (x : Option Instance) :
    lookup (t.push x) k = lookup t k := by
  unfold lookup
  rw [← Array.getElem?_toList, Array.toList_push, List.getElem?_append_left (by simpa using lt),
    Array.getElem?_toList]

private def Origin (enc : Encoding) (e : EntryCase) (t : Table) (key : Inst)
    (parent : Option Nat) (i : Instance) : Prop :=
  e.reaches i ∧ key = enc.pack i ∧ (parent = none → i = root e.r) ∧
    ∀ j, parent = some j → ∃ caller s, lookup t j = some caller ∧ Requests e.pr e.l3 e.p caller i s

private def Correct (enc : Encoding) (e : EntryCase) (vs : ClosureRows) (t : Table) : Prop :=
  ∀ (k : Nat), k < t.size → ∀ key parent, vs[k]? = some (key, parent) →
    ∃ i, lookup t k = some i ∧ Origin enc e t key parent i

private abbrev callsOf (ops : RequestOps) (e : EntryCase) :=
  ops.calls e.pr e.l3 (Modules.withEntries e.p [])

variable {ops : RequestOps} {e : EntryCase} {vs : ClosureRows} {enc : Encoding}

/-- The successor supplies some matching call. The search may select
another one, so transport the selected pair back to the original program. -/
private theorem find_child (view : ViewOf enc e.pr e.l3 e.p) (sources : Enumerates ops e)
    {caller : Instance} (reach : e.reaches caller)
    {key : Inst} (edge : key ∈ Modules.succsOf e.pr e.typed (enc.pack caller)) :
    ∃ s i, ((callsOf ops e caller).find? fun c => key == enc.pack c.2) = some (s, i) ∧
      Requests e.pr e.l3 e.p caller i s ∧ key = enc.pack i := by
  have relates (s i) : (s, i) ∈ callsOf ops e caller ↔ Requests e.pr e.l3 e.p caller i s := by
    have h := (sources _ (.inr rfl) caller reach).1 s i
    exact h.1.trans h.2
  cases hit : (callsOf ops e caller).find? (fun c => key == enc.pack c.2) with
  | none =>
    obtain ⟨dst, ⟨s, req⟩, eq⟩ := (successors_of_view view e.entry caller reach key).mp edge
    have miss := List.find?_eq_none.mp hit (s, dst) ((relates s dst).mpr req)
    exact False.elim (miss (beq_iff_eq.mpr eq))
  | some pair =>
    obtain ⟨s, i⟩ := pair
    have test := List.find?_some hit
    exact ⟨s, i, rfl, (relates s i).mp (List.mem_of_find?_eq_some hit), beq_iff_eq.mp test⟩

private theorem next_origin (faithful : EncodingFaithful enc) (view : ViewOf enc e.pr e.l3 e.p)
    (sources : Enumerates ops e)
    (order : BreadthFirst (Modules.succsOf e.pr e.typed) e.r vs)
    {t : Table} (ok : Correct enc e vs t) {key : Inst} {parent : Option Nat}
    (get : vs[t.size]? = some (key, parent)) :
    ∃ i, next enc (callsOf ops e) t (key, parent) = some i ∧ Origin enc e t key parent i := by
  cases parent with
  | none =>
    obtain ⟨zero, rfl⟩ := order.parentless get
    have empty : t.isEmpty = true := by simp [Array.isEmpty, zero]
    exact ⟨root e.r, by simp [next, empty], .refl _, (faithful.1 e.r).symm,
      fun _ => rfl, by simp⟩
  | some j =>
    obtain ⟨lt, pk, atParent, edge, _⟩ := order.2.2.1 _ _ _ get
    cases prev : vs[j]? with
    | none => simp [prev] at atParent
    | some pair =>
      obtain ⟨pkey, par⟩ := pair
      have eq : pkey = pk := by simpa [prev] using atParent
      obtain ⟨caller, read, reach, pack, _⟩ := ok j lt pkey par prev
      rw [← eq, pack] at edge
      obtain ⟨s, i, hit, req, packed⟩ := find_child view sources reach edge
      refine ⟨i, by simp [next, read, hit], ?_, packed, by simp, ?_⟩
      · exact GeneratedProof.joinWalk reach (.next caller i i ⟨s, req⟩ (.refl i))
      · intro k h
        cases h
        exact ⟨caller, s, read, req⟩

private theorem extend (faithful : EncodingFaithful enc) (view : ViewOf enc e.pr e.l3 e.p)
    (sources : Enumerates ops e)
    (order : BreadthFirst (Modules.succsOf e.pr e.typed) e.r vs)
    {t : Table} (ok : Correct enc e vs t) {row : Inst × Option Nat} (get : vs[t.size]? = some row) :
    Correct enc e vs (t.push (next enc (callsOf ops e) t row)) := by
  intro k lt key parent atK
  let x := next enc (callsOf ops e) t row
  rw [Array.size_push] at lt
  obtain ⟨i, read, reach, pack, base, parentCall⟩ :
      ∃ i, lookup (t.push x) k = some i ∧ Origin enc e t key parent i := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with old | rfl
    · rw [lookup_push old]
      exact ok k old key parent atK
    · have eq := Option.some.inj (get.symm.trans atK)
      subst row
      simpa [lookup, x] using next_origin faithful view sources order ok atK
  refine ⟨i, read, reach, pack, base, ?_⟩
  intro j hj
  subst parent
  obtain ⟨caller, s, prev, req⟩ := parentCall j rfl
  have earlier := (order.2.2.1 k key j atK).1
  exact ⟨caller, s, (lookup_push (by omega : j < t.size) x).trans prev, req⟩

private theorem prefix_correct (faithful : EncodingFaithful enc) (view : ViewOf enc e.pr e.l3 e.p)
    (sources : Enumerates ops e)
    (order : BreadthFirst (Modules.succsOf e.pr e.typed) e.r vs)
    (n : Nat) (le : n ≤ vs.length) :
    let t := build enc (callsOf ops e) (vs.take n)
    t.size = n ∧ Correct enc e vs t := by
  induction n with
  | zero =>
    exact ⟨rfl, fun k lt => False.elim (Nat.not_lt_zero k lt)⟩
  | succ n ih =>
    have lt := Nat.lt_of_succ_le le
    obtain ⟨size, ok⟩ := ih (Nat.le_of_lt lt)
    have get := List.getElem?_eq_getElem lt
    rw [List.take_add_one, get]
    simp only [Option.toList_some, build, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨(Array.size_push ..).trans (congrArg Nat.succ size),
      extend faithful view sources order ok (by rw [size]; exact get)⟩

/-- The entire parent chain uses the supplied view, even when another
view would select different full instances for the same keys. -/
theorem recovers (faithful : EncodingFaithful enc) (view : ViewOf enc e.pr e.l3 e.p)
    (sources : Enumerates ops e) (complete : CompleteRows e vs) :
    Recovers (liftRows enc ops) e vs := by
  obtain ⟨size, ok⟩ := prefix_correct faithful view sources complete.1 vs.length (Nat.le_refl _)
  rw [List.take_length] at size ok
  refine ⟨enc, faithful, view, ?_⟩
  intro k key parent get
  exact ok k (size.symm ▸ (List.getElem?_eq_some_iff.mp get).1) key parent get

end EntryRows

/-- In every faithful view the same row has a reachable witness. The
identity of the witness may depend on the view. -/
theorem CompleteRows.reachableAt {e : EntryCase} {vs : ClosureRows} (complete : CompleteRows e vs)
    {k : Nat} {row : Inst × Option Nat} (get : vs[k]? = some row)
    (enc : Encoding) (faithful : EncodingFaithful enc) (view : ViewOf enc e.pr e.l3 e.p) :
    ∃ i, (vs[k]?).map Prod.fst = some (enc.pack i) ∧ e.reaches i := by
  obtain ⟨i, reach, eq⟩ := (complete.2 enc faithful view row.1).mp
    (List.mem_map.mpr ⟨row, List.mem_of_getElem? get, rfl⟩)
  exact ⟨i, by rw [get, Option.map_some, eq], reach⟩

/-- In the recovery view compare two reachable instances by their
packed keys. No equality of their full substitutions follows. -/
theorem Recovers.representatives {rows : RowReader} {e : EntryCase} {vs : ClosureRows}
    (paths : Recovers rows e vs) (complete : CompleteRows e vs) :
    ∃ enc, EncodingFaithful enc ∧ ViewOf enc e.pr e.l3 e.p ∧
      ∀ i, e.reaches i → ∃ (k : Nat) (parent : Option Nat) (j : Instance),
        vs[k]? = some (enc.pack i, parent) ∧ recovered rows e vs k = some j ∧
        e.reaches j ∧ enc.pack i = enc.pack j := by
  obtain ⟨enc, faithful, view, recover⟩ := paths
  refine ⟨enc, faithful, view, ?_⟩
  intro i reach
  have mem := (complete.2 enc faithful view (enc.pack i)).mpr ⟨i, reach, rfl⟩
  obtain ⟨⟨key, parent⟩, row, eq⟩ := List.mem_map.mp mem
  change key = enc.pack i at eq
  subst key
  obtain ⟨k, get⟩ := List.mem_iff_getElem?.mp row
  obtain ⟨j, read, reached, packed, _⟩ := recover k (enc.pack i) parent get
  exact ⟨k, parent, j, get, read, reached, packed⟩

end L3

/-- Choose the encoder once for all programs and all enumerators. -/
theorem entryRowsRecovered_of_viewSources (views : ViewSources) : EntryRowsRecovered := by
  obtain ⟨enc, faithful, view⟩ := views
  refine ⟨L3.EntryRows.liftRows enc, ?_⟩
  intro ops sources e inputs vs complete
  obtain ⟨sel, u, passed⟩ := e.modules
  exact L3.EntryRows.recovers faithful (view _ _ sel _ u passed inputs) (sources e) complete

end Kernel
