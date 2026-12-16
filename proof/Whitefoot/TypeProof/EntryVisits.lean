import Whitefoot.TypeProof.InstanceChecks
import Whitefoot.TypeProof.EntryChecks

/-! # Nominal inspections for one entry (L3, piece 14.4)

Seed every row before expanding fields. The queue keeps full requests in
discovery order. Only its membership test forgets nominal callbacks.
-/

namespace Kernel
namespace L3

namespace Argument

mutual
private def same : Argument → Argument → Bool
  | .typeParam i, .typeParam j | .fnParam i, .fnParam j | .float i, .float j => decide (i = j)
  | .constant a, .constant b => decide (a = b)
  | .int n s, .int m t => decide (n = m ∧ s = t)
  | .unit, .unit => true
  | .nominal d xs, .nominal e ys => decide (d = e) && sameList xs ys
  | .function d xs, .function e ys => decide (d = e) && sameList xs ys
  | _, _ => false

private def sameList : List Argument → List Argument → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x y && sameList xs ys
  | _, _ => false
end

mutual
private theorem same_iff (a b : Argument) : same a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [same]
  all_goals
    rename_i d xs e ys
    exact fun _ => sameList_iff xs ys

private theorem sameList_iff (xs ys : List Argument) : sameList xs ys = true ↔ xs = ys := by
  cases xs with
  | nil => cases ys <;> simp [sameList]
  | cons x xs =>
    cases ys with
    | nil => simp [sameList]
    | cons y ys => simp [sameList, same_iff x y, sameList_iff xs ys]
end

instance : DecidableEq Argument := fun a b => decidable_of_iff (same a b = true) (same_iff a b)

end Argument

namespace EntryVisits

abbrev Visit := Nat × NominalDemand

def key (v : Visit) := v.2.term.erase

def atRow (k : Nat) (ds : List NominalDemand) : Visits := ds.map (k, ·)

/-- Partially apply the reader to the entire closure once, sharing its
table. Each enumeration includes the subterms of repeated parents. -/
def seeds (ops : RequestOps) (rows : RowReader) (pr : Modules.Params) (l3 : L3Params)
    (p : Modules.Program) (vs : ClosureRows) : Visits :=
  let read := rows pr l3 p vs
  (List.range vs.length).flatMap fun k =>
    (read k).toList.flatMap fun i => atRow k (ops.direct pr l3 p i)

def children (ops : RequestOps) (v : Visit) : Visits := atRow v.1 (ops.fields v.2)

structure Queue where
  items : Visits
  seen : List Argument

def insert (q : Queue) (v : Visit) : Queue :=
  let k := key v
  if k ∈ q.seen then q else ⟨q.items ++ [v], k :: q.seen⟩

def batch (q : Queue) (vs : Visits) := vs.foldl insert q

/-- The cursor counts field expansions, including those producing no
further requests. Even at zero fuel an empty suffix is complete. -/
def drain (ops : RequestOps) : Nat → Nat → Queue → Queue × Bool
  | 0, c, q => (q, q.items[c]?.isNone)
  | n + 1, c, q =>
    match q.items[c]? with
    | none => (q, true)
    | some v => drain ops n (c + 1) (batch q (children ops v))

def group (n : Nat) (ds : Visits) : Array (List NominalDemand) :=
  ((List.range n).map fun k => (ds.filter (fun v => v.1 == k)).map Prod.snd).toArray

def schedule (ops : RequestOps) (rows : RowReader) : NominalVisits :=
  fun pr l3 fuel p vs =>
    let initial := batch ⟨[], []⟩ (seeds ops rows pr l3 p vs)
    let result := drain ops fuel 0 initial
    (group vs.length result.1.items, result.2)

/-! ## First discovery, with the full request as the result of lookup -/

def lookup (k : Argument) (xs : Visits) := xs.find? fun v => decide (key v = k)

variable {q : Queue} {v : Visit} {ops : RequestOps} {c : Nat} {s : Visits} {P : Visit → Prop}

theorem lookup_none {k : Argument} {xs : Visits} : lookup k xs = none ↔ k ∉ xs.map key := by
  simp [lookup, List.mem_map]

theorem lookup_of_mem {xs : Visits} (unique : (xs.map key).Nodup) (mem : v ∈ xs) :
    lookup (key v) xs = some v := by
  induction xs with
  | nil => cases mem
  | cons u xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [lookup]
    · have ne : key u ≠ key v := fun h => unique.1 (List.mem_map.mpr ⟨v, tail, h.symm⟩)
      simpa [lookup, ne] using ih unique.2 tail

private theorem lookup_append {k : Argument} {xs ys : Visits}
    (h : lookup k xs = lookup k ys) (zs : Visits) :
    lookup k (xs ++ zs) = lookup k (ys ++ zs) := by
  unfold lookup at *
  rw [List.find?_append, List.find?_append, h]

structure Valid (q : Queue) : Prop where
  unique : (q.items.map key).Nodup
  seen : q.seen = (q.items.map key).reverse

private theorem insert_valid (h : Valid q) (v : Visit) :
    Valid (insert q v) ∧ (∃ tail, (insert q v).items = q.items ++ tail) ∧
    ∀ k, lookup k (insert q v).items = lookup k (q.items ++ [v]) := by
  unfold insert
  dsimp only
  split
  · rename_i present
    rw [h.seen, List.mem_reverse] at present
    refine ⟨h, ⟨[], (List.append_nil _).symm⟩, fun k => ?_⟩
    unfold lookup
    rw [List.find?_append]
    cases eq : q.items.find? (fun x => decide (key x = k)) with
    | some x => rfl
    | none =>
      have ne : key v ≠ k := fun e => (lookup_none.mp eq) (e ▸ present)
      simp [ne]
  · rename_i fresh
    rw [h.seen, List.mem_reverse] at fresh
    refine ⟨⟨?_, ?_⟩, ⟨[v], rfl⟩, fun _ => rfl⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨h.unique, by simp, ?_⟩
      intro a ha b hb eq
      exact fresh ((eq.trans (List.mem_singleton.mp hb)) ▸ ha)
    · simp [h.seen]

theorem batch_valid (h : Valid q) (xs : Visits) :
    Valid (batch q xs) ∧ (∃ tail, (batch q xs).items = q.items ++ tail) ∧
    ∀ k, lookup k (batch q xs).items = lookup k (q.items ++ xs) := by
  induction xs generalizing q with
  | nil => exact ⟨h, ⟨[], (List.append_nil _).symm⟩, fun _ => by simp [batch]⟩
  | cons v xs ih =>
    obtain ⟨valid, ⟨ys, step⟩, first⟩ := insert_valid h v
    obtain ⟨done, ⟨zs, rest⟩, found⟩ := ih valid
    change Valid (batch (insert q v) xs) ∧ _
    refine ⟨done, ⟨ys ++ zs, ?_⟩, fun k => ?_⟩
    · exact rest.trans (by rw [step, List.append_assoc])
    · exact (found k).trans (by simpa only [List.append_assoc, List.singleton_append] using
        lookup_append (first k) xs)

private theorem batch_mem (h : Valid q) (xs : Visits) (mem : v ∈ (batch q xs).items) :
    v ∈ q.items ++ xs :=
  let valid := batch_valid h xs
  List.mem_of_find?_eq_some ((valid.2.2 (key v)).symm.trans (lookup_of_mem valid.1.unique mem))

/-- Only the proof reconstructs the ordered stream of requests. Each
position below the cursor contributes one entire field enumeration. -/
def history (ops : RequestOps) (s : Visits) (c : Nat) (q : Queue) :=
  s ++ (q.items.take c).flatMap (children ops)

structure Invariant (ops : RequestOps) (s : Visits) (P : Visit → Prop) (c : Nat) (q : Queue) : Prop where
  valid : Valid q
  bound : c ≤ q.items.length
  source : ∀ v ∈ q.items, P v
  first : ∀ k, lookup k q.items = lookup k (history ops s c q)

theorem start (ops : RequestOps) (hs : ∀ v ∈ s, P v) :
    Invariant ops s P 0 (batch ⟨[], []⟩ s) := by
  have empty : Valid ⟨[], []⟩ := ⟨by simp, rfl⟩
  have h := batch_valid empty s
  refine ⟨h.1, Nat.zero_le _, fun v hv => hs v (batch_mem empty s hv), fun k => ?_⟩
  simpa [history] using h.2.2 k

private theorem take_next {xs : Visits} (get : xs[c]? = some v) :
    xs.take (c + 1) = xs.take c ++ [v] := by
  induction xs generalizing c with
  | nil => simp at get
  | cons x xs ih =>
    cases c with
    | zero => simp [show x = v by simpa using get]
    | succ c =>
      rw [List.getElem?_cons_succ] at get
      rw [List.take_succ_cons, List.take_succ_cons, ih get, List.cons_append]

def Preserves (ops : RequestOps) (P : Visit → Prop) : Prop :=
  ∀ v, P v → ∀ w ∈ children ops v, P w

theorem advance (h : Invariant ops s P c q) (step : Preserves ops P)
    (get : q.items[c]? = some v) :
    Invariant ops s P (c + 1) (batch q (children ops v)) := by
  have lt := (List.getElem?_eq_some_iff.mp get).1
  obtain ⟨valid, ⟨tail, ext⟩, first⟩ := batch_valid h.valid (children ops v)
  have pre : (batch q (children ops v)).items.take (c + 1) = q.items.take c ++ [v] := by
    rw [ext, List.take_append_of_le_length lt, take_next get]
  refine ⟨valid, by rw [ext, List.length_append]; omega, ?_, fun k => ?_⟩
  · intro w hw
    rcases List.mem_append.mp (batch_mem h.valid _ hw) with old | new
    · exact h.source w old
    · exact step v (h.source v (List.mem_of_getElem? get)) w new
  · rw [first, lookup_append (h.first k)]
    simp [history, pre, List.flatMap_append, List.append_assoc]

/-- Each pending step consumes exactly one previously unprocessed key.
Completion makes the processed prefix the whole duplicate-free queue. -/
theorem walk (step : Preserves ops P) (fuel : Nat) (h : Invariant ops s P c q) :
    let out := drain ops fuel c q
    ∃ j, Invariant ops s P j out.1 ∧
      (out.2 = true → j = out.1.items.length) ∧
      (out.2 = false → j = c + fuel ∧ j < out.1.items.length) := by
  induction fuel generalizing c q with
  | zero =>
    refine ⟨c, h, ?_, ?_⟩
    · intro done
      have none : q.items[c]? = none := Option.isNone_iff_eq_none.mp done
      exact Nat.le_antisymm h.bound (List.getElem?_eq_none_iff.mp none)
    · intro unfinished
      refine ⟨rfl, Nat.lt_of_not_ge fun le => ?_⟩
      simp [drain, List.getElem?_eq_none le] at unfinished
  | succ n ih =>
    cases get : q.items[c]? with
    | none =>
      have fin := Nat.le_antisymm h.bound (List.getElem?_eq_none_iff.mp get)
      simp only [drain, get]
      exact ⟨c, h, fun _ => fin, by simp⟩
    | some v =>
      simp only [drain, get]
      obtain ⟨j, inv, done, more⟩ := ih (advance h step get)
      exact ⟨j, inv, done, fun e => ⟨by have := (more e).1; omega, (more e).2⟩⟩

theorem stable {fuel : Nat} (done : (drain ops fuel c q).2 = true) (more : Nat) (le : fuel ≤ more) :
    drain ops more c q = drain ops fuel c q := by
  induction fuel generalizing c q more with
  | zero =>
    have none : q.items[c]? = none := Option.isNone_iff_eq_none.mp done
    cases more <;> simp [drain, none]
  | succ n ih =>
    cases more with
    | zero => omega
    | succ m =>
      cases get : q.items[c]? with
      | none => simp [drain, get]
      | some v =>
        simp only [drain, get] at done ⊢
        exact ih done m (Nat.le_of_succ_le_succ le)

/-! ## Restoring the scopes and reading the actual inspections -/

def restore (p : Modules.Program) (v : Visit) : Visit := (v.1, v.2.inProgram p)

private def byRow (xs : Visits) (k : Nat) := xs.filter (fun v => v.1 == k)

private theorem grouped (xs : Visits) (n : Nat) :
    ((List.range n).flatMap (byRow xs)).Perm (xs.filter fun v => decide (v.1 < n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply (ih.append_right (byRow xs n)).trans
    have split := List.filter_append_perm (fun v : Visit => decide (v.1 < n))
      (xs.filter fun v => decide (v.1 < n + 1))
    rw [List.filter_filter, List.filter_filter] at split
    have left : (fun v : Visit => decide (v.1 < n) && decide (v.1 < n + 1)) =
        (fun v => decide (v.1 < n)) := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    have right : (fun v : Visit => !decide (v.1 < n) && decide (v.1 < n + 1)) =
        (fun v => v.1 == n) := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [left, right] at split
    exact split

private theorem slot (xs : Visits) (n k : Nat) (lt : k < n) :
    (group n xs)[k]? = some ((byRow xs k).map Prod.snd) := by
  have inRange : k < (List.range n).length := by simpa using lt
  rw [← Array.getElem?_toList, group, List.toList_toArray, List.getElem?_map,
    List.getElem?_eq_getElem inRange, List.getElem_range]
  rfl

/-- The two indexings use the same row number. The inspection's reports
are immaterial here, including an empty list of successful reports. -/
theorem inspected (checks : Modules.InstanceChecks NominalDemand) (typed p : Modules.Program)
    (vs : ClosureRows) (xs : Visits) (inRows : ∀ v ∈ xs, v.1 < vs.length) :
    (inspectedNominals (Modules.inspectVisits checks typed vs
      ((group vs.length xs).map (List.map (NominalDemand.inProgram p))))).Perm (xs.map (restore p)) := by
  have perm := grouped xs vs.length
  rw [List.filter_eq_self.mpr (fun v hv => decide_eq_true (inRows v hv))] at perm
  refine List.Perm.trans ?_ (perm.map (restore p))
  apply List.Perm.of_eq
  rw [inspectedNominals, List.map_flatMap, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp [Modules.indexed, Modules.inspectVisits]
  · intro k _ hk
    have lt : k < vs.length := by simpa using hk
    simp only [Modules.inspectVisits, Modules.indexed, List.getElem_map, List.getElem_zip,
      List.getElem_range, EntryChange.arrayMapGet, slot xs vs.length k lt,
      Option.map_some, Option.getD_some, List.map_map, Function.comp_apply]
    apply List.map_congr_left
    intro v mem
    have eq : v.1 = k := beq_iff_eq.mp (List.mem_filter.mp mem).2
    simp [Function.comp_def, restore, eq]

theorem erased_map (xs : Visits) : erasedKeys xs = xs.map key := by
  rw [erasedKeys, visitKeys, List.map_map]
  rfl

private theorem restored_keys (p : Modules.Program) (xs : Visits) :
    (xs.map (restore p)).map key = xs.map key := by
  rw [List.map_map]
  rfl

/-- Reordering by requesting row preserves the first full representative
of *each* key because the queue contains only one. -/
theorem inspected_first {p : Modules.Program} {xs : Visits}
    (h : Invariant ops s P c q) (perm : xs.Perm (q.items.map (restore p))) (k : Argument) :
    lookup k xs = (lookup k (history ops s c q)).map (restore p) := by
  have keys := perm.map key
  rw [restored_keys] at keys
  rw [← h.first]
  cases eq : lookup k q.items with
  | none =>
    exact lookup_none.mpr (fun mem => lookup_none.mp eq (keys.mem_iff.mp mem))
  | some v =>
    have found : key v = k := of_decide_eq_true (List.find?_some eq)
    have mem : restore p v ∈ xs :=
      perm.mem_iff.mpr (List.mem_map.mpr ⟨v, List.mem_of_find?_eq_some eq, rfl⟩)
    subst k
    exact lookup_of_mem (keys.symm.nodup h.valid.unique) mem

/-! ## One requester for each retained demand -/

variable {rows : RowReader} {e : EntryCase} {vs : ClosureRows}

private def cleared (e : EntryCase) := Modules.withEntries e.p []

private def direct (ops : RequestOps) (e : EntryCase) :=
  ops.direct e.pr e.l3 (cleared e)

private def initial (ops : RequestOps) (rows : RowReader) (e : EntryCase) (vs : ClosureRows) :=
  seeds ops rows e.pr e.l3 (cleared e) vs

private structure Inputs (ops : RequestOps) (rows : RowReader) (e : EntryCase) (vs : ClosureRows) : Prop where
  enum : Enumerates ops e
  row : ∀ k, k < vs.length → ∀ i, recovered rows e vs k = some i →
    e.reaches i ∧ ∀ enc, ViewOf enc e.pr e.l3 e.p → vs[k]?.map Prod.fst = some (enc.pack i)

private theorem inputs (enum : Enumerates ops e) (recov : Recovers rows e vs) :
    Inputs ops rows e vs := by
  obtain ⟨enc, _, view, path⟩ := recov
  refine ⟨enum, ?_⟩
  intro k lt i read
  obtain ⟨key, parent, get⟩ : ∃ key parent, vs[k]? = some (key, parent) :=
    ⟨vs[k].1, vs[k].2, List.getElem?_eq_getElem lt⟩
  obtain ⟨j, hj, reach, pack, _⟩ := path k key parent get
  have eq := Option.some.inj (read.symm.trans hj)
  subst j
  refine ⟨reach, fun enc' view' => ?_⟩
  rw [get, ← view.agree view' e.entry reach, ← pack]
  rfl

private def Origin (rows : RowReader) (e : EntryCase) (vs : ClosureRows) (v : Visit) : Prop :=
  v.1 < vs.length ∧ v.2.scope.p = cleared e ∧
    ∃ i, recovered rows e vs v.1 = some i ∧ e.reaches i ∧ e.requests i (v.2.inProgram e.p)

private theorem roundTrip {d : NominalDemand} {p : Modules.Program} (q : Modules.Program)
    (eq : d.scope.p = p) : (d.inProgram q).inProgram p = d := by
  rw [← eq]
  rfl

private theorem mem_initial {k : Nat} {d : NominalDemand} :
    (k, d) ∈ initial ops rows e vs ↔
    k < vs.length ∧ ∃ i, recovered rows e vs k = some i ∧ d ∈ direct ops e i := by
  have some_iff (o : Option Instance) (i : Instance) : i ∈ o.toList ↔ o = some i := by
    cases o <;> simp [eq_comm]
  simp only [initial, seeds, List.mem_flatMap, List.mem_range, some_iff, atRow,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, lt, i, hi, _, mem, rfl, rfl⟩
    exact ⟨lt, i, hi, mem⟩
  · rintro ⟨lt, i, hi, mem⟩
    exact ⟨k, lt, i, hi, d, mem, rfl, rfl⟩

private theorem Inputs.seeded (a : Inputs ops rows e vs) :
    ∀ v ∈ initial ops rows e vs, Origin rows e vs v := by
  rintro ⟨k, d⟩ mem
  obtain ⟨lt, i, read, listed⟩ := mem_initial.mp mem
  have reach := (a.row k lt i read).1
  have law := (a.enum (cleared e) (.inr rfl) i reach).2.1 d
  obtain ⟨home, req⟩ := law.2.mp (law.1.mp listed)
  exact ⟨lt, home, i, read, reach, requested_iff.mpr (.inl req)⟩

private theorem Inputs.step (a : Inputs ops rows e vs) :
    Preserves ops (Origin rows e vs) := by
  rintro ⟨k, parent⟩ ⟨lt, home, i, read, reach, req⟩ w mem
  obtain ⟨d, listed, rfl⟩ := List.mem_map.mp mem
  have law := (a.enum (cleared e) (.inr rfl) i reach).2.2.1 _ req d
  rw [roundTrip e.p (show parent.scope.p = cleared e from home)] at law
  obtain ⟨scope, field⟩ := law.2.mp (law.1.mp listed)
  exact ⟨lt, scope, i, read, reach, requested_iff.mpr (.inr ⟨_, req, field⟩)⟩

private theorem Inputs.home (a : Inputs ops rows e vs) {i : Instance} (reach : e.reaches i)
    {d : NominalDemand} (req : e.requests i d) : d.scope.p = e.p :=
  (((a.enum e.p (.inl rfl) i reach).2.2.2 d).mp req).1

private theorem Inputs.seed (a : Inputs ops rows e vs) {k : Nat} (lt : k < vs.length)
    {i : Instance} (read : recovered rows e vs k = some i) {d : NominalDemand}
    (req : DirectRequest e.pr e.l3 e.p i d) :
    (k, d.inProgram (cleared e)) ∈ initial ops rows e vs := by
  have reach := (a.row k lt i read).1
  have home := a.home reach (requested_iff.mpr (.inl req))
  have law := (a.enum (cleared e) (.inr rfl) i reach).2.1 (d.inProgram (cleared e))
  refine mem_initial.mpr ⟨lt, i, read, law.1.mpr (law.2.mpr ⟨rfl, ?_⟩)⟩
  rw [roundTrip _ home]
  exact req

private theorem Inputs.field (a : Inputs ops rows e vs) (origin : Origin rows e vs v)
    {d : NominalDemand} (req : FieldRequest e.pr e.l3 e.p (v.2.inProgram e.p) d) :
    (v.1, d.inProgram (cleared e)) ∈ children ops v := by
  obtain ⟨_, scope, i, _, reach, parent⟩ := origin
  have home := a.home reach (requested_iff.mpr (.inr ⟨_, parent, req⟩))
  have law := (a.enum (cleared e) (.inr rfl) i reach).2.2.1 _ parent (d.inProgram (cleared e))
  rw [roundTrip e.p scope] at law
  refine List.mem_map.mpr ⟨_, law.1.mpr (law.2.mpr ⟨rfl, ?_⟩), rfl⟩
  rw [roundTrip _ home]
  exact req

private abbrev Inv (ops : RequestOps) (rows : RowReader) (e : EntryCase) (vs : ClosureRows) :=
  Invariant ops (initial ops rows e vs) (Origin rows e vs)

private theorem complete (a : Inputs ops rows e vs) (h : Inv ops rows e vs q.items.length q)
    {xs : Visits} (perm : xs.Perm (q.items.map (restore e.p))) :
    (erasedKeys xs).Nodup ∧ VisitSources e vs xs ∧ VisitClosure rows e vs xs := by
  have keys := perm.map key
  rw [restored_keys, ← erased_map xs] at keys
  have covers : ∀ w ∈ initial ops rows e vs ++ q.items.flatMap (children ops),
      key w ∈ erasedKeys xs := by
    intro w hw
    apply keys.mem_iff.mpr
    apply Classical.byContradiction
    intro missing
    have first := h.first (key w)
    rw [history, List.take_length] at first
    exact lookup_none.mp (first.symm.trans (lookup_none.mpr missing)) (List.mem_map.mpr ⟨w, hw, rfl⟩)
  refine ⟨keys.symm.nodup h.valid.unique, ?_, ⟨?_, ?_⟩⟩
  · intro k d mem enc _ view
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
    obtain ⟨lt, _, i, read, reach, req⟩ := h.source v hv
    change (v.1, v.2.inProgram e.p) = (k, d) at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨i, (a.row _ lt i read).2 enc view, reach, req⟩
  · intro k row get i read d req
    have lt := (List.getElem?_eq_some_iff.mp get).1
    exact covers _ (List.mem_append.mpr (.inl (a.seed lt read req)))
  · intro k parent mem d req
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
    change (v.1, v.2.inProgram e.p) = (k, parent) at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact covers _ (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨v, hv, a.field (h.source v hv) req⟩)))

/-! ## Completion and stability -/

def requiredKey (e : EntryCase) (k : Argument) :=
  ∃ x, Needed e.pr e.l3 e.p e.r x ∧ x.erase = k

theorem finite_keys (finite : FiniteSet (Needed e.pr e.l3 e.p e.r)) :
    FiniteSet (requiredKey e) := by
  obtain ⟨xs, _, mem⟩ := finite
  apply GeneratedProof.finite_of_cover (xs.map Argument.erase)
  rintro k ⟨x, need, rfl⟩
  exact List.mem_map.mpr ⟨x, (mem x).mpr need, rfl⟩

private def run (ops : RequestOps) (rows : RowReader) (e : EntryCase) (vs : ClosureRows) (n : Nat) :=
  drain ops n 0 (batch ⟨[], []⟩ (initial ops rows e vs))

private theorem Inputs.run_inv (a : Inputs ops rows e vs) (n : Nat) :
    let out := run ops rows e vs n
    ∃ j, Inv ops rows e vs j out.1 ∧
      (out.2 = true → j = out.1.items.length) ∧
      (out.2 = false → j = 0 + n ∧ j < out.1.items.length) :=
  walk a.step n (start ops a.seeded)

/-- A list enumerating the image of Needed under erasure suffices.
When the list has no duplicates this charges one step per distinct key. -/
private theorem Inputs.ends (a : Inputs ops rows e vs) (ks : List Argument)
    (cover : ∀ k, k ∈ ks ↔ requiredKey e k) : (run ops rows e vs ks.length).2 = true := by
  let out := run ops rows e vs ks.length
  obtain ⟨j, h, _, pending⟩ := a.run_inv ks.length
  have sub : out.1.items.map key ⊆ ks := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
    obtain ⟨_, _, i, _, reach, req⟩ := h.source v hv
    exact (cover _).mpr ⟨_, ⟨i, _, reach, req, rfl⟩, rfl⟩
  have le := h.valid.unique.length_le_of_subset sub
  rw [List.length_map] at le
  cases done : (run ops rows e vs ks.length).2 with
  | true => rfl
  | false =>
    obtain ⟨count, lt⟩ := pending done
    rw [Nat.zero_add] at count
    exact (Nat.not_le_of_lt lt (count.symm ▸ le)).elim

private def result (p : Modules.Program) (n : Nat) (out : Queue × Bool) :=
  ((group n out.1.items).map (List.map (NominalDemand.inProgram p)), out.2)

private theorem stable_schedule {fuel : Nat} (done : (run ops rows e vs fuel).2 = true)
    (more : Nat) (le : fuel ≤ more) :
    (e.checks (schedule ops rows)).schedule more e.typed vs =
    (e.checks (schedule ops rows)).schedule fuel e.typed vs :=
  congrArg (result e.p vs.length) (stable done more le)

/-- On a completed run the lookup in the actual inspections returns the
first full request in seed and field order, restored to the entry program. -/
theorem first_at (ops : RequestOps) (rows : RowReader) (e : EntryCase) (fuel : Nat)
    (enum : Enumerates ops e)
    (recov : Recovers rows e (Modules.closure e.pr fuel e.typed e.r))
    (k : Argument) :
    let vs := Modules.closure e.pr fuel e.typed e.r
    let checks := e.checks (schedule ops rows)
    let requests := seeds ops rows e.pr e.l3 (Modules.withEntries e.p []) vs
    let out := drain ops fuel 0 (batch ⟨[], []⟩ requests)
    (checks.schedule fuel e.typed vs).2 = true →
      lookup k (inspectedNominals (Modules.runEntry e.pr fuel checks e.typed e.r)) =
        (lookup k (requests ++ out.1.items.flatMap (children ops))).map (restore e.p) := by
  let vs := Modules.closure e.pr fuel e.typed e.r
  let out := run ops rows e vs fuel
  dsimp only
  intro done
  obtain ⟨j, h, closed, _⟩ := (inputs enum recov).run_inv fuel
  have perm := inspected (e.checks (schedule ops rows)) e.typed e.p vs out.1.items
    (fun v hv => (h.source v hv).1)
  have first := inspected_first h perm k
  rw [history, closed done, List.take_length] at first
  exact first

theorem correct {fuel : Nat} (enum : Enumerates ops e)
    (recov : Recovers rows e (Modules.closure e.pr fuel e.typed e.r)) :
    ScheduleAt (schedule ops rows) rows e fuel := by
  let vs := Modules.closure e.pr fuel e.typed e.r
  let a : Inputs ops rows e vs := inputs enum recov
  constructor
  · intro finite
    obtain ⟨ks, _, cover⟩ := finite_keys finite
    have done := a.ends ks cover
    refine ⟨ks.length, fun more le => ?_⟩
    rw [stable_schedule done more le]
    exact done
  · intro done
    change (run ops rows e vs fuel).2 = true at done
    refine ⟨stable_schedule done, ?_⟩
    obtain ⟨j, h, closed, _⟩ := a.run_inv fuel
    rw [closed done] at h
    exact complete a h (inspected (e.checks (schedule ops rows)) e.typed e.p vs _
      (fun v hv => (h.source v hv).1))

end EntryVisits
end L3

theorem entryVisitsScheduled : EntryVisitsScheduled := by
  refine ⟨L3.EntryVisits.schedule, ?_⟩
  intro ops rows enum recover e fuel _ complete
  exact L3.EntryVisits.correct (enum e) (recover e _ complete)

end Kernel
