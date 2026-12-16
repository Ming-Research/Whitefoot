import Whitefoot.TypeProof.Closure
import Whitefoot.TypeProof.Instances

/-! # The breadth-first walk of concrete calls (L3, piece 14.2)

After processing the first `c` callers, the queue holds precisely the
remaining positions. The list already includes every call of the first
`c` callers, so the executable membership test and the first-discovery
test in `BreadthFirst` select the same batch, in the same order.
-/

namespace Kernel
open Modules (DeclRef Inst Params)
open L3

namespace ClosureWalk

private abbrev Row := Inst × Option Nat
private abbrev entryKey (r : DeclRef) : Inst := ⟨r, [], []⟩

private theorem dedup_nodup (xs : List Inst) : (Modules.dedup xs).Nodup := by
  suffices ∀ acc : List Inst, acc.Nodup →
      (xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc).Nodup from
    this [] (by simp)
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    split
    · exact h
    · rename_i absent
      refine List.nodup_append.mpr ⟨h, by simp, ?_⟩
      intro a ha b hb eq
      have : a = x := eq.trans (List.mem_singleton.mp hb)
      exact absent (List.contains_iff_mem.mpr (this ▸ ha))

private theorem flatMap_agree {α β : Type} {xs : List α} {f g : α → List β}
    (agree : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, agree x List.mem_cons_self,
      ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))]

private theorem snoc {α : Type} {edge : α → α → Prop} {a b c : α}
    (w : Walk edge a b) (last : edge b c) : Walk edge a c := by
  induction w with
  | refl => exact .next _ _ _ last (.refl _)
  | next x y _ e _ ih => exact .next x y c e (ih last)

private def targets (next : Inst → List Inst) (vs : List Row) :=
  vs.flatMap fun v => next v.1

private def fresh (vs : List Row) (xs : List Inst) :=
  xs.filter fun i => !(vs.any fun v => v.1 == i)

private def children (c : Nat) (xs : List Inst) : List Row :=
  xs.map fun i => (i, some c)

private theorem child_keys (vs : List Row) (c : Nat) (xs : List Inst) :
    (vs ++ children c xs).map Prod.fst = vs.map Prod.fst ++ xs := by
  simp [children, List.map_map, Function.comp_def]

private theorem unseen (vs : List Row) (i : Inst) :
    (!(vs.any fun v => v.1 == i)) = true ↔ i ∉ vs.map Prod.fst := by
  have seen : (vs.any fun v => v.1 == i) = true ↔ i ∈ vs.map Prod.fst := by
    simp only [List.any_eq_true, beq_iff_eq, List.mem_map]
  rw [← seen]
  cases vs.any (fun v => v.1 == i) <;> simp

private theorem mem_fresh (vs : List Row) (xs : List Inst) (i : Inst) :
    i ∈ fresh vs xs ↔ i ∈ xs ∧ i ∉ vs.map Prod.fst := by
  rw [fresh, List.mem_filter, unseen]

private def batch (next : Inst → List Inst) (r : DeclRef) (vs : List Row) :
    Nat × Row → List Row := fun (k, v) =>
  children k ((next v.1).filter fun i => i != entryKey r && !(targets next (vs.take k)).contains i)

private def replay (next : Inst → List Inst) (r : DeclRef) (vs : List Row) :=
  (Modules.indexed vs).flatMap (batch next r vs)

/-- A new caller cannot affect the test made at any earlier position. -/
private theorem replay_append (next : Inst → List Inst) (r : DeclRef) (xs : List Row) (v : Row) :
    replay next r (xs ++ [v]) = replay next r xs ++
      children xs.length ((next v.1).filter fun i =>
        i != entryKey r && !(targets next xs).contains i) := by
  have idx : Modules.indexed (xs ++ [v]) = Modules.indexed xs ++ [(xs.length, v)] := by
    have len : (List.range xs.length).length = xs.length := by simp
    unfold Modules.indexed
    rw [List.length_append, List.length_singleton, List.range_succ, List.zip_append len] <;> rfl
  have same : (Modules.indexed xs).flatMap (batch next r (xs ++ [v])) = replay next r xs := by
    apply flatMap_agree
    rintro ⟨k, w⟩ hk
    unfold Modules.indexed at hk
    have lt : k < xs.length := List.mem_range.mp (List.of_mem_zip hk).1
    simp only [batch, List.take_append_of_le_length (Nat.le_of_lt lt)]
  rw [replay, idx, List.flatMap_append, same]
  simp [batch, List.take_append_of_le_length (Nat.le_refl xs.length)]

private def Parents (next : Inst → List Inst) (vs : List Row) : Prop :=
  ∀ (k : Nat) i parent, vs[k]? = some (i, some parent) →
    parent < k ∧ ∃ j, (vs[parent]?).map Prod.fst = some j ∧ i ∈ next j ∧
      ∀ h x, h < parent → (vs[h]?).map Prod.fst = some x → i ∉ next x

private structure Inv (next : Inst → List Inst) (r : DeclRef) (c : Nat) (vs : List Row) : Prop where
  head : vs.head? = some (entryKey r, none)
  unique : (vs.map Prod.fst).Nodup
  parents : Parents next vs
  known : ∀ i, i ∈ vs.map Prod.fst ↔ i = entryKey r ∨ i ∈ targets next (vs.take c)
  order : vs.drop 1 = replay next r (vs.take c)
  reached : ∀ i ∈ vs.map Prod.fst, Walk (fun x y => y ∈ next x) (entryKey r) i

variable {next : Inst → List Inst} {r : DeclRef} {c : Nat} {vs : List Row} {v : Row}

private theorem initial (next : Inst → List Inst) (r : DeclRef) :
    Inv next r 0 [(entryKey r, none)] := by
  refine ⟨rfl, by simp, ?_, ?_, rfl, ?_⟩
  · intro k i parent h
    cases k <;> simp at h
  · simp [targets]
  · intro i hi
    have eq : i = entryKey r := by simpa using hi
    subst i
    exact .refl _

private theorem take_next (get : vs[c]? = some v) :
    vs.take (c + 1) = vs.take c ++ [v] := by
  induction vs generalizing c with
  | nil => simp at get
  | cons x xs ih =>
    cases c with
    | zero =>
      have eq : x = v := by simpa using get
      simp [eq]
    | succ c =>
      rw [List.getElem?_cons_succ] at get
      rw [List.take_succ_cons, List.take_succ_cons, ih get, List.cons_append]

private theorem parents_append (inv : Inv next r c vs) (get : vs[c]? = some v) :
    Parents next (vs ++ children c (fresh vs (next v.1))) := by
  have lt := (List.getElem?_eq_some_iff.mp get).1
  intro k i parent found
  by_cases old : k < vs.length
  · rw [List.getElem?_append_left old] at found
    obtain ⟨before, j, caller, call, first⟩ := inv.parents k i parent found
    have bound := Nat.lt_trans before old
    refine ⟨before, j, by rw [List.getElem?_append_left bound, caller], call, ?_⟩
    intro h x earlier hx
    rw [List.getElem?_append_left (Nat.lt_trans earlier bound)] at hx
    exact first h x earlier hx
  · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at found
    unfold children at found
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp (List.mem_of_getElem? found)
    have e : j = i ∧ c = parent := by simpa using eq
    obtain ⟨ej, ep⟩ := e
    subst j
    subst parent
    obtain ⟨call, absent⟩ := (mem_fresh _ _ _).mp hj
    refine ⟨by omega, v.1, by rw [List.getElem?_append_left lt, get] <;> rfl, call, ?_⟩
    intro h x earlier hx edge
    rw [List.getElem?_append_left (Nat.lt_trans earlier lt)] at hx
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
    have small : h < (vs.take c).length := by rw [List.length_take]; omega
    have atH : (vs.take c)[h]? = some w := calc
      _ = (vs.take c ++ vs.drop c)[h]? := (List.getElem?_append_left small).symm
      _ = some w := by rw [List.take_append_drop, hw]
    exact absent ((inv.known _).mpr (.inr
      (List.mem_flatMap.mpr ⟨w, List.mem_of_getElem? atH, edge⟩)))

private theorem advance (inv : Inv next r c vs) (get : vs[c]? = some v)
    (nd : (next v.1).Nodup) :
    Inv next r (c + 1) (vs ++ children c (fresh vs (next v.1))) := by
  have lt := (List.getElem?_eq_some_iff.mp get).1
  let new := fresh vs (next v.1)
  have step : (vs ++ children c new).take (c + 1) = vs.take c ++ [v] := by
    rw [List.take_append_of_le_length lt, take_next get]
  have mem (i : Inst) : i ∈ (vs ++ children c new).map Prod.fst ↔
      i ∈ vs.map Prod.fst ∨ i ∈ next v.1 := by
    rw [child_keys, List.mem_append, mem_fresh]
    by_cases hi : i ∈ vs.map Prod.fst <;> simp [hi]
  refine ⟨?_, ?_, parents_append inv get, ?_, ?_, ?_⟩
  · have head := inv.head
    cases vs with
    | nil => contradiction
    | cons => exact head
  · rw [child_keys]
    refine List.nodup_append.mpr ⟨inv.unique, List.Pairwise.sublist List.filter_sublist nd, ?_⟩
    intro i hi j hj eq
    exact ((mem_fresh _ _ _).mp hj).2 (eq ▸ hi)
  · intro i
    rw [mem, inv.known, step]
    simp [targets, List.flatMap_append, or_assoc]
  · have same : new = (next v.1).filter (fun i =>
        i != entryKey r && !(targets next (vs.take c)).contains i) := by
      apply List.filter_congr
      intro i _
      rw [Bool.eq_iff_iff, unseen, inv.known]
      simp
    rw [List.drop_append_of_le_length (by omega), inv.order, step, replay_append,
      List.length_take, Nat.min_eq_left (Nat.le_of_lt lt), ← same]
  · intro i hi
    rcases (mem i).mp hi with old | call
    · exact inv.reached i old
    · exact snoc (inv.reached v.1 (List.mem_map.mpr ⟨v, List.mem_of_getElem? get, rfl⟩)) call

/-! ## The queue and fuel -/

private theorem queue_head {n q : Nat} {qs : List Nat}
    (queue : List.range c ++ q :: qs = List.range n) : q = c ∧ c < n := by
  have len : c + (qs.length + 1) = n := by simpa using congrArg List.length queue
  rw [← len, List.range_add] at queue
  have eq := List.append_cancel_left queue
  rw [List.range_succ_eq_map, List.map_cons] at eq
  exact ⟨(List.cons.inj eq).1, by omega⟩

private theorem queue_step {qs : List Nat} (queue : List.range c ++ c :: qs = List.range vs.length)
    (xs : List Inst) :
    List.range (c + 1) ++ (qs ++ (List.range xs.length).map (· + vs.length)) =
      List.range (vs ++ children c xs).length := by
  have shift : (vs.length + ·) = (· + vs.length) := funext (Nat.add_comm vs.length)
  rw [List.range_succ, List.length_append, children, List.length_map, List.range_add, shift, ← queue]
  simp [List.append_assoc]

private theorem idle (pr : Params) (p : Modules.Program) (fuel : Nat) (vs : List Row) :
    Modules.closureLoop pr p fuel [] vs = (vs, true) := by
  cases fuel <;> rfl

/-- An unfinished walk has discovered strictly more rows than it has
processed. Once the queue empties, extra fuel preserves the entire result. -/
private theorem loop (pr : Params) (p : Modules.Program) (fuel : Nat) (qs : List Nat)
    (inv : Inv (Modules.succsOf pr p) r c vs)
    (queue : List.range c ++ qs = List.range vs.length) :
    let out := Modules.closureLoop pr p fuel qs vs
    ∃ d, Inv (Modules.succsOf pr p) r d out.1 ∧
      (out.2 = true → d = out.1.length ∧
        ∀ extra, Modules.closureLoop pr p (fuel + extra) qs vs = out) ∧
      (out.2 = false → c + fuel < out.1.length) := by
  induction fuel generalizing c vs qs <;> cases qs
  case zero.cons q qs =>
    exact ⟨c, inv, by simp [Modules.closureLoop], fun _ => (queue_head queue).2⟩
  case succ.cons n ih q qs =>
    obtain ⟨eq, lt⟩ := queue_head queue
    subst q
    have get : vs[c]? = some vs[c] := List.getElem?_eq_getElem lt
    have nd : (Modules.succsOf pr p vs[c].1).Nodup := dedup_nodup _
    have step := ih (c := c + 1) (vs := _) (qs := _) (advance inv get nd) (queue_step queue _)
    simpa only [Nat.succ_add, Nat.add_succ, Modules.closureLoop, get, fresh, children] using step
  all_goals
    have len : c = vs.length := by simpa using congrArg List.length queue
    simp only [idle]
    exact ⟨c, inv, fun _ => ⟨len, fun _ => rfl⟩, by simp⟩

private theorem run (pr : Params) (p : Modules.Program) (r : DeclRef) (fuel : Nat) :
    let vs := Modules.closure pr fuel p r
    ∃ c, Inv (Modules.succsOf pr p) r c vs ∧
      (Modules.closureEnds pr fuel p r = true → c = vs.length ∧
        ∀ more, fuel ≤ more → Modules.closureEnds pr more p r = true ∧
          Modules.closure pr more p r = vs) ∧
      (Modules.closureEnds pr fuel p r = false → fuel < vs.length) := by
  obtain ⟨c, inv, stop, pending⟩ := loop pr p fuel [0] (initial _ r) rfl
  refine ⟨c, inv, fun ended => ⟨(stop ended).1, ?_⟩, fun h => ?_⟩
  · intro more le
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
    have eq := (stop ended).2 extra
    exact ⟨(congrArg Prod.snd eq).trans ended, congrArg Prod.fst eq⟩
  · have lt := pending h
    rw [Nat.zero_add] at lt
    exact lt

private theorem Inv.closed (inv : Inv next r vs.length vs) :
    ∀ i ∈ vs.map Prod.fst, ∀ j ∈ next i, j ∈ vs.map Prod.fst := by
  intro i hi j hj
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
  apply (inv.known j).mpr
  rw [List.take_length]
  exact .inr (List.mem_flatMap.mpr ⟨w, hw, hj⟩)

private theorem Inv.breadthFirst (inv : Inv next r vs.length vs) : BreadthFirst next r vs := by
  have order := inv.order
  rw [List.take_length] at order
  exact ⟨inv.head, inv.unique, inv.parents, order⟩

/-! ## The two directions of reachability through the instance key -/

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {enc : Encoding}

private theorem follow {α : Type} {edge : α → α → Prop} {a b : α}
    (w : Walk edge a b) (P : α → Prop)
    (step : ∀ x y, P x → edge x y → P y) : P a → P b := by
  induction w with
  | refl => exact id
  | next x y _ e _ ih => exact fun h => ih (step x y h e)

/-- Even a partial walk contains only keys of actual calls or the entry.
This direction supplies the bound without assuming that the walk ends. -/
private theorem represented (inv : Inv (Modules.succsOf pr (p.typed pr l3)) r c vs)
    (faith : EncodingFaithful enc) (succ : Successors enc pr l3 p r)
    (key : Inst) (mem : key ∈ vs.map Prod.fst) :
    ∃ i, Reachable pr l3 p r i ∧ key = enc.pack i := by
  refine follow (inv.reached key mem) (fun k => ∃ i, Reachable pr l3 p r i ∧ k = enc.pack i)
    ?_ ⟨root r, Walk.refl _, (faith.1 r).symm⟩
  rintro _ k ⟨i, hi, rfl⟩ edge
  obtain ⟨j, call, eq⟩ := (succ i hi k).mp edge
  exact ⟨j, snoc hi call, eq⟩

private theorem keys (entry : Entry pr l3 p r)
    (inv : Inv (Modules.succsOf pr (p.typed pr l3)) r vs.length vs) :
    ClosureKeys pr l3 p r vs := by
  intro enc faith view key
  have succ := successors_of_view view entry
  refine ⟨represented inv faith succ key, ?_⟩
  rintro ⟨i, hi, rfl⟩
  have rootMem : enc.pack (root r) ∈ vs.map Prod.fst :=
    (inv.known _).mpr (.inl (faith.1 r))
  refine (follow hi (fun j => Reachable pr l3 p r j ∧ enc.pack j ∈ vs.map Prod.fst)
    ?_ ⟨Walk.refl _, rootMem⟩).2
  rintro x y ⟨hx, mem⟩ call
  exact ⟨snoc hx call, inv.closed _ mem _ ((succ x hx _).mpr ⟨y, call, rfl⟩)⟩

private theorem ends (faith : EncodingFaithful enc) (succ : Successors enc pr l3 p r)
    (finite : FiniteSet (Reachable pr l3 p r)) :
    ∃ n, Modules.closureEnds pr n (p.typed pr l3) r = true := by
  obtain ⟨xs, _, cover⟩ := finite
  refine ⟨xs.length, ?_⟩
  obtain ⟨_, inv, _, pending⟩ := run pr (p.typed pr l3) r xs.length
  cases h : Modules.closureEnds pr xs.length (p.typed pr l3) r with
  | true => rfl
  | false =>
    have sub : (Modules.closure pr xs.length (p.typed pr l3) r).map Prod.fst ⊆ xs.map enc.pack := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := represented inv faith succ k hk
      exact List.mem_map.mpr ⟨i, (cover i).mpr hi, rfl⟩
    have le := inv.unique.length_le_of_subset sub
    rw [List.length_map, List.length_map] at le
    exact (Nat.not_le_of_lt (pending h) le).elim

/-! ## The cached and direct MOD-17 reports

The cache is only defined on the walk. Each use of successors in the
report stays on that list, including both searches for mutual reachability.
-/

private def cached (next : Inst → List Inst) (xs : List Inst) (i : Inst) :=
  ((xs.map fun x => (x, (next x).filter xs.contains)).lookup i).getD []

private theorem lookup_map (f : Inst → List Inst) (xs : List Inst) (i : Inst) (hi : i ∈ xs) :
    (xs.map fun x => (x, f x)).lookup i = some (f i) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : i = x
    · subst x
      simp
    · have miss : (i == x) = false := by simp [eq]
      rw [List.map_cons, List.lookup_cons, miss]
      exact ih ((List.mem_cons.mp hi).resolve_left eq)

variable {xs : List Inst} {f g : Inst → List Inst}

private theorem cache_agrees (closed : ∀ i ∈ xs, ∀ j ∈ next i, j ∈ xs) :
    ∀ i ∈ xs, cached next xs i = next i := by
  intro i hi
  unfold cached
  rw [lookup_map (fun x => (next x).filter xs.contains) xs i hi, Option.getD_some]
  exact List.filter_eq_self.mpr fun j hj => List.contains_iff_mem.mpr (closed i hi j hj)

private theorem requires_eq (agree : ∀ i ∈ xs, f i = g i) (users : List Inst) :
    Modules.requiresSet f users xs = Modules.requiresSet g users xs := by
  unfold Modules.requiresSet
  generalize List.range xs.length = ns
  induction ns generalizing users with
  | nil => rfl
  | cons n ns ih =>
    have same : xs.filter (fun i => (f i).any users.contains) =
        xs.filter (fun i => (g i).any users.contains) := by
      apply List.filter_congr
      intro i hi
      rw [agree i hi]
    rw [List.foldl_cons, List.foldl_cons, same]
    exact ih _

private def grow (f : Inst → List Inst) (xs s : List Inst) (_ : Nat) :=
  Modules.dedup (s ++ s.flatMap fun i => (f i).filter xs.contains)

private theorem grow_eq (agree : ∀ i ∈ xs, f i = g i) (ns : List Nat) (s : List Inst)
    (sub : s ⊆ xs) :
    ns.foldl (grow f xs) s = ns.foldl (grow g xs) s ∧ ns.foldl (grow g xs) s ⊆ xs := by
  induction ns generalizing s with
  | nil => exact ⟨rfl, sub⟩
  | cons n ns ih =>
    have same : grow f xs s n = grow g xs s n := by
      have edges : (s.flatMap fun i => (f i).filter xs.contains) =
          (s.flatMap fun i => (g i).filter xs.contains) := by
        apply flatMap_agree
        intro i hi
        rw [agree i (sub hi)]
      rw [grow, grow, edges]
    simp only [List.foldl_cons, same]
    apply ih
    intro i hi
    rw [grow, mem_dedup, List.mem_append] at hi
    rcases hi with old | new
    · exact sub old
    · obtain ⟨_, _, edge⟩ := List.mem_flatMap.mp new
      exact List.contains_iff_mem.mp (List.mem_filter.mp edge).2

private theorem reaches_eq (agree : ∀ i ∈ xs, f i = g i) {i : Inst} (hi : i ∈ xs) :
    Modules.reachesWithin f xs i = Modules.reachesWithin g xs i ∧
      Modules.reachesWithin g xs i ⊆ xs :=
  grow_eq agree (List.range xs.length) [i] (by
    intro j hj
    exact (List.mem_singleton.mp hj).symm ▸ hi)

private theorem component_eq (agree : ∀ i ∈ xs, f i = g i) {i : Inst} (hi : i ∈ xs) :
    Modules.componentOf f xs i = Modules.componentOf g xs i ∧ Modules.componentOf g xs i ⊆ xs := by
  obtain ⟨same, sub⟩ := reaches_eq agree hi
  unfold Modules.componentOf
  rw [same]
  constructor
  · apply List.filter_congr
    intro j hj
    rw [(reaches_eq agree (sub hj)).1]
  · intro j hj
    exact sub (List.mem_filter.mp hj).1

private theorem introduces_eq (agree : ∀ i ∈ xs, f i = g i) (req : List Inst)
    {comp : List Inst} (sub : comp ⊆ xs) :
    Modules.introduces f req comp = Modules.introduces g req comp := by
  unfold Modules.introduces
  apply congrArg (fun b => comp.all req.contains && b)
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h i hi
    rw [← agree i (sub hi)]
    exact h i hi
  · intro h i hi
    rw [agree i (sub hi)]
    exact h i hi

private theorem find_eq {a b : Inst → Bool} (agree : ∀ i ∈ xs, a i = b i) :
    xs.find? a = xs.find? b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.find?_cons, List.find?_cons, agree i List.mem_cons_self,
      ih (fun j hj => agree j (List.mem_cons_of_mem _ hj))]

private theorem first_eq (agree : ∀ i ∈ xs, f i = g i) (users : List Inst) :
    xs.find? (fun i => Modules.introduces f (Modules.requiresSet f users xs)
      (Modules.componentOf f xs i)) =
    xs.find? (fun i => Modules.introduces g (Modules.requiresSet g users xs)
      (Modules.componentOf g xs i)) := by
  apply find_eq
  intro i hi
  obtain ⟨same, sub⟩ := component_eq agree hi
  rw [requires_eq agree users, same, introduces_eq agree _ sub]

private theorem report (pr : Params) (p : Modules.Program) (fuel : Nat)
    (closed : ∀ i ∈ vs.map Prod.fst, ∀ j ∈ Modules.succsOf pr p i, j ∈ vs.map Prod.fst) :
    Modules.chooseHeapReport pr p vs (Modules.heapAnswers pr fuel p vs) =
      heapReport pr fuel p vs := by
  let users := (vs.map Prod.fst).filter fun i => Modules.usesHeapOnOwn pr fuel p i == some true
  have own : ((Modules.heapAnswers pr fuel p vs).filter fun x => x.2 == some true).map Prod.fst =
      users := by
    simp only [users, Modules.heapAnswers, List.filter_map, List.map_map, Function.comp_def]
  have agree := cache_agrees closed
  have same := first_eq agree users
  delta cached at same
  dsimp only [Modules.chooseHeapReport, heapReport]
  rw [own, same]
  cases hit : (vs.map Prod.fst).find? (fun i => Modules.introduces (Modules.succsOf pr p)
      (Modules.requiresSet (Modules.succsOf pr p) users (vs.map Prod.fst))
      (Modules.componentOf (Modules.succsOf pr p) (vs.map Prod.fst) i)) with
  | none => rfl
  | some i =>
    have comp := (component_eq agree (List.mem_of_find?_eq_some hit)).1
    delta cached at comp
    simp only [Option.bind_eq_bind, Option.bind, comp] <;> split <;> rfl

end ClosureWalk

theorem closureWalkExact : ClosureWalkExact := by
  intro pr l3 p r entry view
  obtain ⟨enc, faith, hv⟩ := view
  refine ⟨fun _ _ h => successors_of_view h entry,
    ClosureWalk.ends faith (successors_of_view hv entry), ?_⟩
  intro fuel ended
  obtain ⟨c, inv, stop, _⟩ := ClosureWalk.run pr (p.typed pr l3) r fuel
  obtain ⟨len, stable⟩ := stop ended
  subst c
  exact ⟨inv.breadthFirst, ClosureWalk.keys entry inv, stable,
    fun _ => ClosureWalk.report pr (p.typed pr l3) fuel inv.closed⟩

end Kernel
