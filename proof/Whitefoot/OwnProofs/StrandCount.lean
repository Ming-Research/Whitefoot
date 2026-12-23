import Whitefoot.OwnProofs.HandleMoves
import Whitefoot.OwnProofs.ReturnPlaces
import Whitefoot.OwnProofs.StrandJoins

/-!
# What a run's machines keep of their handles

Every handle that has not ended is in the store, in the result of a strand
still to be joined, in the status the entry returned, or is the one an atomic
statement counts as (`Count.balance`, `hands`). With it a machine keeps what
the next steps need: a state no strand holds is walked exactly
(`Count.visits`), a strand's owed releases meet the values their walks fit
(`Queue`), an object without a handle left is owed its end of life or its
state's release while the store still has the state (`Count.due`), every
activation but the entry's caller's belongs to a frame or is about to be
dropped (`Count.cover`), and
the binding a waiting join writes owns nothing (`Count.wait`).

`Count.next` passes these to the machine a step leaves, from how the step
moves handles (`HandleMoves.Moves`) and what it does to the strand that takes
it.
-/

namespace Kernel
namespace StrandCount

open HandleCount HandleMoves StrandJoins ReturnPlaces Strands

section Sums
variable {P : Type}

/-- The handle an atomic statement of the strand counts as. -/
def mark (y : Strand P) (o : ObjId) : Nat := if y.holding.contains o || y.mode.begun o then 1 else 0

/-- What a strand holds: its result while it is to be joined, and its atomic
statement. -/
def part (c : List StrandId) (y : Strand P) (o : ObjId) : Nat :=
  (if y.id ∈ c then heldCount o y.result else 0) + mark y o

/-- The handles the strands hold outside the store. -/
def hands (xs : List (Strand P)) (o : ObjId) : Nat := (xs.map fun y => part (claimed xs) y o).sum

/-- The handles in the results of the strands `ids`. -/
def owed (xs : List (Strand P)) (ids : List StrandId) (o : ObjId) : Nat :=
  (xs.map fun y => if y.id ∈ ids then heldCount o y.result else 0).sum

private theorem filter_count (p : Strand P → Bool) (g : Strand P → List ObjId) (o : ObjId) :
    ∀ xs : List (Strand P), ((xs.filter p).flatMap g).count o =
      (xs.map fun y => if p y = true then (g y).count o else 0).sum
  | [] => rfl
  | x :: xs => by
    have ih := filter_count p g o xs
    cases h : p x <;> simp [List.filter_cons, h, List.count_append, ih]

private theorem filter_marks (p : Strand P → Bool) :
    ∀ xs : List (Strand P), (xs.filter p).length = (xs.map fun y => if p y = true then 1 else 0).sum
  | [] => rfl
  | x :: xs => by
    have ih := filter_marks p xs
    cases h : p x <;> simp [List.filter_cons, h, ih]
    omega

private theorem sum_add (f g : Strand P → Nat) :
    ∀ xs : List (Strand P), (xs.map fun y => f y + g y).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: xs => by
    have ih := sum_add f g xs
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_congr {f g : Strand P → Nat} :
    ∀ {xs : List (Strand P)}, (∀ y ∈ xs, f y = g y) → (xs.map f).sum = (xs.map g).sum
  | [], _ => rfl
  | x :: xs, h => by
    have ih := sum_congr fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, ih, h x List.mem_cons_self]

private theorem sum_zero {f : Strand P → Nat} :
    ∀ {xs : List (Strand P)}, (∀ y ∈ xs, f y = 0) → (xs.map f).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    have ih := sum_zero fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, ih, h x List.mem_cons_self]

/-- The machine's count of the handles held, by where they are. -/
theorem held_eq (m : Machine P) (program : m.endedByHost = false) (o : ObjId) :
    handlesHeld m o = (storeHandles m.store).count o + hands m.strands o + heldCount o m.ended := by
  unfold handlesHeld hands part
  rw [filter_count, filter_marks, sum_add, program]
  have results : (m.strands.map fun y => if m.joinsLater y.id = true then
      (y.result.toList.flatMap Held.handleList).count o else 0).sum =
      (m.strands.map fun y => if y.id ∈ claimed m.strands then heldCount o y.result else 0).sum := by
    refine sum_congr fun y _ => ?_
    have same : (y.result.toList.flatMap Held.handleList).count o = heldCount o y.result := by
      cases y.result <;> simp [heldCount]
    rw [same]
    by_cases h : m.joinsLater y.id = true
    · rw [ite_eq_left h, ite_eq_left ((joinsLater_iff m y.id).mp h)]
    · rw [ite_eq_right h, ite_eq_right fun mem => h ((joinsLater_iff m y.id).mpr mem)]
  have status : (if m.endedByHost = true then 0 else (m.ended.toList.flatMap Held.handleList).count o) =
      heldCount o m.ended := by
    rw [program]
    cases m.ended <;> simp [heldCount]
  rw [program] at status
  have marks : (m.strands.map fun y => if (y.holding.contains o || y.mode.begun o) = true then 1 else 0).sum =
      (m.strands.map fun y => mark y o).sum := rfl
  rw [results, status, marks]
  unfold storeHandles
  omega

private theorem sum_middle (f : Strand P → Nat) (l r : List (Strand P)) (x : Strand P) :
    ((l ++ x :: r).map f).sum = (l.map f).sum + f x + (r.map f).sum := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- A strand holds no more than all strands together. -/
theorem part_le {xs : List (Strand P)} {y : Strand P} (mem : y ∈ xs) (o : ObjId) :
    part (claimed xs) y o ≤ hands xs o := by
  obtain ⟨l, r, split⟩ := List.append_of_mem mem
  have all := sum_middle (fun y => part (claimed xs) y o) l r y
  rw [← split] at all
  unfold hands
  omega

/-- What the strands hold after a step replaces one of them, adds strands that
hold nothing and takes the strands `gone` as joined. -/
theorem hands_join {xs extra : List (Strand P)} {st st' : Strand P} {gone : List StrandId}
    (nd : ((xs ++ extra).map Strand.id).Nodup) (mem : st ∈ xs) (id : st'.id = st.id) (own : st.id ∉ gone)
    (none_ : ∀ S ∈ extra, S.result = none ∧ S.holding = [] ∧ S.mode = .run)
    (moved : ∀ y ∈ xs, y.id ≠ st.id → (y.id ∈ claimed xs ↔ y.id ∈ claimed (setL (xs ++ extra) st') ∨ y.id ∈ gone) ∧
      ¬ (y.id ∈ claimed (setL (xs ++ extra) st') ∧ y.id ∈ gone)) (o : ObjId) :
    hands (setL (xs ++ extra) st') o + part (claimed xs) st o + owed xs gone o =
      hands xs o + part (claimed (setL (xs ++ extra) st')) st' o := by
  obtain ⟨l, r, split, set⟩ := split_set nd (List.mem_append_left extra mem) id
  obtain ⟨c', eqc⟩ : ∃ c', c' = claimed (setL (xs ++ extra) st') := ⟨_, rfl⟩
  rw [← eqc] at moved ⊢
  let F : Strand P → Nat := fun y => part (claimed xs) y o
  let F' : Strand P → Nat := fun y => part c' y o
  let G : Strand P → Nat := fun y => if y.id ∈ gone then heldCount o y.result else 0
  have zero : ∀ S ∈ extra, F S = 0 ∧ F' S = 0 ∧ G S = 0 := by
    intro S hS
    obtain ⟨h1, h2, h3⟩ := none_ S hS
    have h4 : mark S o = 0 := by simp [mark, h2, h3, Mode.begun]
    refine ⟨?_, ?_, ?_⟩
    · show part (claimed xs) S o = 0
      simp [part, h1, h4, heldCount]
    · show part c' S o = 0
      simp [part, h1, h4, heldCount]
    · show (if S.id ∈ gone then heldCount o S.result else 0) = 0
      simp [h1, heldCount]
  have none_sum : ∀ H : Strand P → Nat, (∀ S ∈ extra, H S = 0) → (extra.map H).sum = 0 := by
    exact fun _ h => sum_zero h
  have away : ∀ y, y ∈ l ∨ y ∈ r → y.id ≠ st.id := by
    intro y hy eq
    rw [split, List.map_append, List.map_cons] at nd
    obtain ⟨_, right, cross⟩ := List.nodup_append.mp nd
    rcases hy with hy | hy
    · exact cross y.id (List.mem_map_of_mem hy) st.id List.mem_cons_self eq
    · exact (List.nodup_cons.mp right).1 (eq ▸ List.mem_map_of_mem hy)
  have each : ∀ y, y ∈ l ∨ y ∈ r → F y = F' y + G y := by
    intro y hy
    have here : y ∈ xs ++ extra := by
      rw [split]
      rcases hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    rcases List.mem_append.mp here with hx | hx
    · obtain ⟨iff, apart⟩ := moved y hx (away y hy)
      show part (claimed xs) y o = part c' y o + (if y.id ∈ gone then heldCount o y.result else 0)
      unfold part
      by_cases h1 : y.id ∈ c'
      · have h2 : y.id ∉ gone := fun h => apart ⟨h1, h⟩
        rw [ite_eq_left (iff.mpr (.inl h1)), ite_eq_left h1, ite_eq_right h2]
        omega
      · by_cases h2 : y.id ∈ gone
        · rw [ite_eq_left (iff.mpr (.inr h2)), ite_eq_right h1, ite_eq_left h2]
          omega
        · rw [ite_eq_right fun h => (iff.mp h).elim h1 h2, ite_eq_right h1, ite_eq_right h2]
          omega
    · obtain ⟨h1, h2, h3⟩ := zero y hx
      omega
  have before : hands xs o = (l.map F).sum + F st + (r.map F).sum := by
    rw [← sum_middle F l r st, ← split, List.map_append, List.sum_append, none_sum F fun S hS => (zero S hS).1]
    rfl
  have after : hands (setL (xs ++ extra) st') o = (l.map F').sum + F' st' + (r.map F').sum := by
    rw [← sum_middle F' l r st', ← set]
    unfold hands
    rw [← eqc]
  have lost : owed xs gone o = (l.map G).sum + G st + (r.map G).sum := by
    rw [← sum_middle G l r st, ← split, List.map_append, List.sum_append, none_sum G fun S hS => (zero S hS).2.2]
    rfl
  have mine : G st = 0 := ite_eq_right own
  have left : (l.map F).sum = (l.map F').sum + (l.map G).sum := by
    rw [← sum_add]
    exact sum_congr fun y hy => each y (.inl hy)
  have right : (r.map F).sum = (r.map F').sum + (r.map G).sum := by
    rw [← sum_add]
    exact sum_congr fun y hy => each y (.inr hy)
  have e1 : part (claimed xs) st o = F st := rfl
  have e2 : part c' st' o = F' st' := rfl
  omega

theorem owed_nil (xs : List (Strand P)) (o : ObjId) : owed xs [] o = 0 := by
  exact sum_zero fun y _ => ite_eq_right List.not_mem_nil

/-- Strands without a result owe no handle. -/
theorem owed_none {xs : List (Strand P)} {ids : List StrandId} (h : ∀ y ∈ xs, y.id ∈ ids → y.result = none)
    (o : ObjId) : owed xs ids o = 0 := by
  refine sum_zero fun y hy => ?_
  split
  · rename_i mem
    rw [h y hy mem]
    rfl
  · rfl

/-- The one strand of an identity has all its handles. -/
theorem owed_one {xs : List (Strand P)} (nd : (xs.map Strand.id).Nodup) {y : Strand P} (mem : y ∈ xs) (o : ObjId) :
    owed xs [y.id] o = heldCount o y.result := by
  obtain ⟨l, r, split⟩ := List.append_of_mem mem
  rw [split, List.map_append, List.map_cons] at nd
  obtain ⟨_, right, cross⟩ := List.nodup_append.mp nd
  have zero : ∀ x, x ∈ l ∨ x ∈ r → (if x.id ∈ [y.id] then heldCount o x.result else 0) = 0 := by
    intro x hx
    refine ite_eq_right fun h => ?_
    have eq := List.mem_singleton.mp h
    rcases hx with hx | hx
    · exact cross x.id (List.mem_map_of_mem hx) y.id List.mem_cons_self eq
    · exact (List.nodup_cons.mp right).1 (eq ▸ List.mem_map_of_mem hx)
  have none_sum : ∀ ys : List (Strand P), (∀ x ∈ ys, x ∈ l ∨ x ∈ r) →
      (ys.map fun x => if x.id ∈ [y.id] then heldCount o x.result else 0).sum = 0 := by
    exact fun ys h => sum_zero fun x hx => zero x (h x hx)
  unfold owed
  rw [split, sum_middle, none_sum l fun _ => .inl, none_sum r fun _ => .inr, ite_eq_left List.mem_cons_self]
  omega

/-- What the strands hold after a step that joins none. -/
theorem hands_set {xs extra : List (Strand P)} {st st' : Strand P}
    (nd : ((xs ++ extra).map Strand.id).Nodup) (mem : st ∈ xs) (id : st'.id = st.id)
    (none_ : ∀ S ∈ extra, S.result = none ∧ S.holding = [] ∧ S.mode = .run)
    (moved : ∀ y ∈ xs, y.id ≠ st.id → (y.id ∈ claimed xs ↔ y.id ∈ claimed (setL (xs ++ extra) st'))) (o : ObjId) :
    hands (setL (xs ++ extra) st') o + part (claimed xs) st o =
      hands xs o + part (claimed (setL (xs ++ extra) st')) st' o := by
  have all := hands_join (gone := []) nd mem id List.not_mem_nil none_
    (fun y hy ne => ⟨by simpa using moved y hy ne, by simp⟩) o
  rw [owed_nil] at all
  exact all

/-- The strands to be joined are the same where the strand has the same to join. -/
theorem claimed_keep {xs : List (Strand P)} (nd : (xs.map Strand.id).Nodup) {st st' : Strand P} (mem : st ∈ xs)
    (id : st'.id = st.id) (same : (kids st').Perm (kids st)) (i : StrandId) :
    i ∈ claimed (setL xs st') ↔ i ∈ claimed xs := by
  obtain ⟨l, r, split, set⟩ := split_set nd mem id
  rw [set]
  rw [split]
  simp only [claimed_append, claimed_cons, List.mem_append, same.mem_iff]

/-- What the strands hold after a step that keeps the strand's result and what
it has to join. -/
theorem hands_keep {xs : List (Strand P)} (nd : (xs.map Strand.id).Nodup) {st st' : Strand P} (mem : st ∈ xs)
    (id : st'.id = st.id) (same : (kids st').Perm (kids st)) (result : st'.result = st.result) (o : ObjId) :
    hands (setL xs st') o + mark st o = hands xs o + mark st' o := by
  have keep := claimed_keep nd mem id same
  have all := hands_set (extra := []) (by rw [List.append_nil]; exact nd) mem id (fun _ h => by cases h)
    (fun y _ _ => by rw [List.append_nil]; exact (keep y.id).symm) o
  rw [List.append_nil] at all
  have eq : (if st'.id ∈ claimed (setL xs st') then heldCount o st'.result else 0) =
      (if st.id ∈ claimed xs then heldCount o st.result else 0) := by
    rw [id, result]
    by_cases h : st.id ∈ claimed xs
    · rw [ite_eq_left h, ite_eq_left ((keep _).mpr h)]
    · rw [ite_eq_right h, ite_eq_right fun g => h ((keep _).mp g)]
  unfold part at all
  omega

/-- What the strands hold after a step that joins and starts none, where the
strand has the same to join and no result. -/
theorem hands_plain {xs : List (Strand P)} (nd : (xs.map Strand.id).Nodup) {st st' : Strand P} (mem : st ∈ xs)
    (id : st'.id = st.id) (same : (kids st').Perm (kids st)) (result : st'.result = st.result)
    (marks : ∀ o, mark st' o = mark st o) (o : ObjId) : hands (setL xs st') o = hands xs o := by
  have all := hands_keep nd mem id same result o
  have eq := marks o
  omega

end Sums

section Owing
variable {P : Type}

/-- The releases a strand owes at bindings are of its own, and each meets in
its turn a value its walk visits exactly. -/
def Ready (i : StrandId) : Store → List Pending → Prop
  | _, [] => True
  | s, .release p w :: rest =>
    (∀ a x, p.root = .binding a x → a.1 = i ∧ (∀ v, s.get? p = some (.owned v) → Visits (w v) v) ∧
      ∀ h t, s.get? p = some h → s.put p none = some t → Ready i t rest) ∧
    ((∀ a x, p.root ≠ .binding a x) → Ready i s rest)
  | s, .endOfLife _ _ :: rest => Ready i s rest
  | s, .drop _ :: rest => Ready i s rest

theorem ready_sub {i : StrandId} : ∀ {ps : List Pending} {s t : Store}, Ready i s ps →
    (∀ a x v, a.1 = i → t.root? (.binding a x) = some v → s.root? (.binding a x) = some v) → Ready i t ps
  | [], _, _, _, _ => trivial
  | .endOfLife _ _ :: ps, s, t, h, sub => ready_sub (ps := ps) (s := s) h sub
  | .drop _ :: ps, s, t, h, sub => ready_sub (ps := ps) (s := s) h sub
  | .release p w :: ps, s, t, h, sub => by
    refine ⟨fun a x root => ?_, fun away => ready_sub (ps := ps) (s := s) (h.2 away) sub⟩
    obtain ⟨own, walk, next⟩ := h.1 a x root
    have back : ∀ v, t.get? p = some v → t.root? p.root = s.root? p.root := by
      intro v hv
      cases hr : t.root? p.root with
      | none => rw [FrameStep.get?_of_root?_none hr] at hv; cases hv
      | some u =>
        rw [root] at hr ⊢
        exact (sub a x u own hr).symm
    have get : ∀ v, t.get? p = some v → s.get? p = some v := by
      intro v hv
      rw [FrameStep.get?_of_root (back v hv)] at hv
      exact hv
    refine ⟨own, fun v hv => walk v (get _ hv), fun v u hv hu => ?_⟩
    obtain ⟨z, rfl, set⟩ := put_root_value hu
    refine ready_sub (ps := ps) (next v _ (get _ hv) (set s (back v hv).symm)) ?_
    intro b y q mine hq
    by_cases eq : Root.binding b y = p.root
    · rw [eq] at hq ⊢
      rw [Store.root?_setRoot_self] at hq ⊢
      exact hq
    · rw [Store.root?_setRoot_other _ _ eq] at hq ⊢
      exact sub b y q mine hq

theorem ready_ends {i : StrandId} {s : Store} : ∀ {ps rest : List Pending},
    (∀ p ∈ ps, ∃ o, p = Pending.endOfLife o none) → Ready i s rest → Ready i s (ps ++ rest)
  | [], _, _, h => h
  | p :: ps, rest, only, h => by
    obtain ⟨o, rfl⟩ := only p List.mem_cons_self
    exact ready_ends (ps := ps) (fun q hq => only q (List.mem_cons_of_mem _ hq)) h

/-- What each step a strand owes finds: an object whose last handle has ended,
and at a state's release the walk its creation gave. -/
def Item (m : Machine P) : Pending → Prop
  | .endOfLife o r => r = none ∧ Spent m o
  | .release p w => (∃ a x, p.root = .binding a x) ∨
      ∃ o, p = ⟨.state o, []⟩ ∧ Spent m o ∧ m.walk? o = some w
  | .drop _ => True

theorem Item.keep {m m' : Machine P} (spent : ∀ o, Spent m o → Spent m' o)
    (walks : ∀ o w, m.walk? o = some w → m'.walk? o = some w) {p : Pending} (h : Item m p) : Item m' p := by
  cases p with
  | endOfLife o r => exact ⟨h.1, spent o h.2⟩
  | drop _ => trivial
  | release p w =>
    rcases h with h | ⟨o, eq, done, walk⟩
    · exact .inl h
    · exact .inr ⟨o, eq, spent o done, walks o w walk⟩

/-- The steps a strand owes can be taken in their order. -/
structure Queue (m : Machine P) (y : Strand P) : Prop where
  ready : Ready y.id m.store y.pending
  items : ∀ p ∈ y.pending, Item m p

theorem Queue.empty {m : Machine P} {y : Strand P} (h : y.pending = []) : Queue m y :=
  ⟨by rw [h]; trivial, fun p hp => by rw [h] at hp; cases hp⟩

/-- The strand owes the end of life of an object, or the release of its state. -/
def Owes (y : Strand P) (o : ObjId) : Prop :=
  Pending.endOfLife o none ∈ y.pending ∨ ∃ w, Pending.release ⟨.state o, []⟩ w ∈ y.pending

theorem Owes.not_empty {y : Strand P} {o : ObjId} (h : y.pending = []) : ¬ Owes y o := by
  rintro (h' | ⟨_, h'⟩) <;> · rw [h] at h'; cases h'

/-- No binding of the activation owns anything. -/
def Clean (s : Store) (a : ActId) : Prop :=
  ∀ x v, s.root? (.binding a x) = some v → v.releaseWork = false

/-- The activation is a frame's of the strand, or the strand owes its drop, or
the strand has completed and left it empty for its join. -/
def Covers (s : Store) (y : Strand P) (a : ActId) : Prop :=
  (∃ g ∈ y.frames, g.act = a) ∨ Pending.drop a ∈ y.pending ∨ (y.completed = true ∧ Clean s a)

end Owing

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m₂ : Machine P}

/-- The entry has returned: its strand owes, joins and holds nothing, and
its one frame is where a return's row left it. -/
def Returned (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, y.id = [] → y.pending = [] ∧ kids y = [] ∧ y.mode = .run ∧ y.holding = [] ∧
    ∃ f, y.frames = [f] ∧
    ∃ m₀ s st evs r, R.Reached m₀ ∧ RunningFrame R.code R.env m₀ s st f ∧
      R.result m₀ st f = .ok m.store evs (.ret r)

/-- The activation of the entry's caller, where the start has one. No frame
runs it. -/
def CallerAct (R : Realized C P Ty) (a : ActId) : Prop :=
  a = ([], 0) ∧ (Code.entryStart (P := P) R.code).caller ≠ []

/-- What a machine keeps of its handles, where a control still carries the
handles `k`. -/
structure Count (R : Realized C P Ty) (k : ObjId → Nat) (m : Machine P) : Prop where
  registry : Registry m
  active : Active m.store
  balance : ∀ o, m.outstanding o = (storeHandles m.store).count o + hands m.strands o + heldCount o m.ended + k o
  visits : ∀ o w v, (∀ y ∈ m.strands, o ∉ y.holding) → m.walk? o = some w →
    m.store.root? (.state o) = some (.owned v) → Visits (w v) v
  queue : ∀ y ∈ m.strands, Queue m y
  due : ∀ o, m.outstanding o = 0 → (m.store.root? (.state o)).isSome = true → ∃ y ∈ m.strands, Owes y o
  cover : ∀ a ∈ m.store.acts, CallerAct R a ∨ ∃ y ∈ m.strands, a.1 = y.id ∧ Covers m.store y a
  wait : ∀ y ∈ m.strands, ∀ i ∈ awaited y.mode, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
    (∃ a n, d.root = .binding a n ∧ a.1 = y.id) ∧ Quiet m.store d
  binders : ∀ o d, StatementBindings.BinderNames R m o d →
    ∃ t, d = some (t, .ref) ∧ m.walk? o = some (releaseWalk R.tc t)
  program : m.endedByHost = false
  final : m.ended.isSome = true → Returned R m

theorem Count.held {k : ObjId → Nat} (h : Count R k m) (o : ObjId) (none_ : k o = 0) :
    m.outstanding o = handlesHeld m o := by
  rw [held_eq m h.program, h.balance, none_]
  rfl

theorem Count.counted (h : Count R (fun _ => 0) m) : HandlesCountedIn m := by
  intro o ob ho _
  have eq := h.held o rfl
  simpa [Machine.outstanding, ho] using eq

theorem part_of_holding {c : List StrandId} {y : Strand P} {o : ObjId} (h : o ∈ y.holding) : 1 ≤ part c y o := by
  have one : mark y o = 1 := by
    unfold mark
    rw [List.contains_iff_mem.mpr h]
    rfl
  unfold part
  omega

/-- An object without a handle left is held by no strand. -/
theorem Count.free {k : ObjId → Nat} (h : Count R k m) {o : ObjId} (zero : m.outstanding o = 0) :
    ∀ y ∈ m.strands, o ∉ y.holding := by
  intro y hy ho
  have some_ := part_of_holding (c := claimed m.strands) ho
  have le := part_le hy o
  have all := h.balance o
  omega

/-- While a step has used no handle the strand did not take from the store, an
object the strand holds has one. -/
theorem Count.out {k b : ObjId → Nat} (h : Count R k m) {y : Strand P} (hy : y ∈ m.strands) {s : StrandId}
    {hs : List ObjId} {new : List ActId} {ps : List Pending} (mv : Moves s hs new ps (fun _ => 0) b m m₂) :
    ∀ o ∈ y.holding, m₂.outstanding o ≠ 0 := by
  intro o ho zero
  have some_ := part_of_holding (c := claimed m.strands) ho
  have le := part_le hy o
  have all := h.balance o
  have eq := mv.balance o
  have eq : m₂.outstanding o + (storeHandles m.store).count o + 0 =
    m.outstanding o + (storeHandles m₂.store).count o + b o := eq
  omega

theorem quiet_back {s t : Store} {d : Place}
    (back : ∀ v, t.root? d.root = some v → s.root? d.root = some v) (h : Quiet s d) : Quiet t d := by
  intro v hv
  cases hr : t.root? d.root with
  | none => rw [FrameStep.get?_of_root?_none hr] at hv; cases hv
  | some u =>
    rw [FrameStep.get?_of_root (hr.trans (back u hr).symm)] at hv
    exact h v hv

/-- A step passes what a machine keeps of its handles to the machine it leaves:
from how it moves handles, the strand `st'` it leaves for `st`, and the strands
it starts. -/
theorem Count.next {k k' a b : ObjId → Nat} {s : StrandId} {st st' : Strand P} {extra : List (Strand P)}
    {new : List ActId} {ps : List Pending} (old : Count R k m) (live : m.ended = none)
    (mv : Moves s st.holding new ps a b m m₂) (mem : st ∈ m.strands) (sid : st.id = s) (id : st'.id = st.id)
    (strands : m₂.strands = setL (m.strands ++ extra) st')
    (nd : ((m.strands ++ extra).map Strand.id).Nodup) (target : st'.resultTo = st.resultTo)
    (plain : ∀ S ∈ extra, S.pending = [] ∧ S.mode = .run ∧ S.id ∉ claimed m.strands ∧ S.id ∉ awaited st'.mode)
    (sum : ∀ o, hands m₂.strands o + k' o + a o = hands m.strands o + k o + b o)
    (held : ∀ o ∈ st.holding, o ∉ st'.holding → ∀ w v, m₂.walk? o = some w →
      m₂.store.root? (.state o) = some (.owned v) → Visits (w v) v)
    (queue : Queue m₂ st') (owing : ∀ p ∈ ps, p ∈ st'.pending)
    (kept : ∀ o, (m₂.store.root? (.state o)).isSome = true → StrandCount.Owes st o → StrandCount.Owes st' o)
    (fresh : ∀ x ∈ new, x.1 = s ∨ ∀ y ∈ m.strands, x.1 ≠ y.id)
    (born : ∀ x ∈ new, x.1 ≠ s → ∃ S ∈ extra, x.1 = S.id ∧ ∃ g ∈ S.frames, g.act = x)
    (cover : ∀ x ∈ m₂.store.acts, x.1 = s → Covers m.store st x ∨ x ∈ new → Covers m₂.store st' x)
    (wait : ∀ i ∈ awaited st'.mode, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
      (∃ a n, d.root = .binding a n ∧ a.1 = s) ∧ Quiet m₂.store d)
    (names : StatementBindings.Back R m m₂) : Count R k' m₂ := by
  subst sid
  have found : ∀ y ∈ m₂.strands, y = st' ∨ (y ∈ m.strands ∧ y.id ≠ st.id) ∨ (y ∈ extra ∧ y.id ≠ st.id) := by
    intro y hy
    rw [strands] at hy
    rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy, ne⟩
    · exact .inl rfl
    · rw [id] at ne
      rcases List.mem_append.mp hy with hy | hy
      · exact .inr (.inl ⟨hy, ne⟩)
      · exact .inr (.inr ⟨hy, ne⟩)
  have there : ∀ y, y ∈ m.strands ∨ y ∈ extra → y.id ≠ st.id → y ∈ m₂.strands := by
    intro y hy ne
    rw [strands]
    refine List.mem_map.mpr ⟨y, List.mem_append.mpr hy, ?_⟩
    rw [id]
    simp [ne]
  have here : st' ∈ m₂.strands := by
    rw [strands]
    refine List.mem_map.mpr ⟨st, List.mem_append_left _ mem, ?_⟩
    rw [id]
    simp
  have own : ∀ y ∈ m.strands, y.id = st.id → y = st := by
    intro y hy eq
    rw [List.map_append] at nd
    have nd := (List.nodup_append.mp nd).1
    have one := strand?_of_nodup nd hy
    have two := strand?_of_nodup nd mem
    rw [eq] at one
    exact Option.some.inj (one.symm.trans two)
  have aside : ∀ y ∈ m.strands, y.id ≠ st.id → ∀ x : ActId, x.1 = y.id → x.1 ≠ st.id ∧ x ∉ new := by
    intro y hy ne x eq
    refine ⟨fun h => ne (eq.symm.trans h), fun mem' => ?_⟩
    rcases fresh x mem' with h | h
    · exact ne (eq.symm.trans h)
    · exact h y hy eq
  refine ⟨mv.registry old.registry, mv.active old.active, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mv.source.trans old.program, ?_⟩
  · intro o
    have e1 := old.balance o
    have e2 := mv.balance o
    have e3 := sum o
    rw [mv.ended]
    omega
  · intro o w v free walk root
    by_cases hold : o ∈ st.holding
    · exact held o hold (free st' here) w v walk root
    · rcases mv.visits o w v hold walk root with done | ⟨walk, root⟩
      · exact done
      · refine old.visits o w v (fun y hy ho => ?_) walk root
        by_cases eq : y.id = st.id
        · rw [own y hy eq] at ho
          exact hold ho
        · exact free y (there y (.inl hy) eq) ho
  · intro y hy
    rcases found y hy with rfl | ⟨hy, ne⟩ | ⟨hy, _⟩
    · exact queue
    · have q := old.queue y hy
      refine ⟨ready_sub q.ready fun x n v eq root => ?_, fun p hp => (q.items p hp).keep mv.spent mv.walks⟩
      obtain ⟨h1, h2⟩ := aside y hy ne x eq
      exact mv.others x n v h1 h2 root
    · exact .empty (plain y hy).1
  · intro o zero root
    rcases mv.due o zero root with ⟨zero, root'⟩ | mem'
    · obtain ⟨y, hy, owes⟩ := old.due o zero root'
      by_cases eq : y.id = st.id
      · rw [own y hy eq] at owes
        exact ⟨st', here, kept o root owes⟩
      · exact ⟨y, there y (.inl hy) eq, owes⟩
    · exact ⟨st', here, .inl (owing _ mem')⟩
  · intro x hx
    by_cases outside : CallerAct R x
    · exact .inl outside
    refine .inr ?_
    have covered := fun hx => (old.cover x hx).resolve_left outside
    by_cases mine : x.1 = st.id
    · refine ⟨st', here, mine.trans id.symm, cover x hx mine ?_⟩
      rcases mv.acts x hx with hx | hx
      · obtain ⟨y, hy, eq, c⟩ := covered hx
        rw [own y hy (eq.symm.trans mine)] at c
        exact .inl c
      · exact .inr hx
    · rcases mv.acts x hx with hx | hx
      · obtain ⟨y, hy, eq, c⟩ := covered hx
        have ne : y.id ≠ st.id := fun h => mine (eq.trans h)
        refine ⟨y, there y (.inl hy) ne, eq, ?_⟩
        rcases c with c | c | ⟨done, clean⟩
        · exact .inl c
        · exact .inr (.inl c)
        · obtain ⟨h1, h2⟩ := aside y hy ne x eq
          exact .inr (.inr ⟨done, fun n v root => clean n v (mv.others x n v h1 h2 root)⟩)
      · obtain ⟨S, hS, eq, g, hg, act⟩ := born x hx mine
        exact ⟨S, there S (.inr hS) (fun h => mine (eq.trans h)), eq, .inl ⟨g, hg, act⟩⟩
  · -- the strand of an identity that is not an added one's, with where its result goes
    have origin : ∀ x ∈ m₂.strands, (∀ S ∈ extra, S.id ≠ x.id) →
        ∃ z ∈ m.strands, z.id = x.id ∧ z.resultTo = x.resultTo := by
      intro x hx no
      rcases found x hx with rfl | ⟨hx, _⟩ | ⟨hx, _⟩
      · exact ⟨st, mem, id.symm, target.symm⟩
      · exact ⟨x, hx, rfl, rfl⟩
      · exact (no x hx rfl).elim
    intro y hy i hi x hx eq d to
    rcases found y hy with rfl | ⟨hy, ne⟩ | ⟨hy, _⟩
    · obtain ⟨z, hz, zid, zto⟩ := origin x hx fun S hS h => (plain S hS).2.2.2 (h.trans eq ▸ hi)
      rw [id]
      exact wait i hi z hz (zid.trans eq) d (zto.trans to)
    · have claim : i ∈ claimed m.strands := List.mem_flatMap.mpr ⟨y, hy, List.mem_append_left _ hi⟩
      obtain ⟨z, hz, zid, zto⟩ := origin x hx fun S hS h => (plain S hS).2.2.1 (h.trans eq ▸ claim)
      obtain ⟨⟨a', n, root, act⟩, quiet⟩ := old.wait y hy i hi z hz (zid.trans eq) d (zto.trans to)
      obtain ⟨h1, h2⟩ := aside y hy ne a' act
      refine ⟨⟨a', n, root, act⟩, quiet_back (fun v hv => ?_) quiet⟩
      rw [root] at hv ⊢
      exact mv.others a' n v h1 h2 hv
    · rw [(plain y hy).2.1] at hi
      cases hi
  · obtain ⟨t0, back⟩ := names
    intro o d h
    rcases back o d h with h | ⟨t, _, eq, _, walk, _⟩
    · obtain ⟨t, eq, walk⟩ := old.binders o d h
      exact ⟨t, eq, mv.walks o _ walk⟩
    · exact ⟨t, eq, mv.walks o _ walk⟩
  · intro done
    rw [mv.ended, live] at done
    cases done

/-- A step after which the strand owes nothing, as before it, has the same to
join, holds what it held, and keeps its frames' activations. -/
theorem Count.same {k k' a b : ObjId → Nat} {s : StrandId} {st st' : Strand P} (old : Count R k m)
    (live : m.ended = none) (nd : (m.strands.map Strand.id).Nodup) (mv : Moves s st.holding [] [] a b m m₂)
    (mem : st ∈ m.strands) (sid : st.id = s) (id : st'.id = st.id) (strands : m₂.strands = setL m.strands st')
    (target : st'.resultTo = st.resultTo) (result : st'.result = st.result) (children : (kids st').Perm (kids st))
    (sum : ∀ o, mark st' o + k' o + a o = mark st o + k o + b o)
    (holding : ∀ o ∈ st.holding, o ∈ st'.holding) (was : st.pending = []) (now : st'.pending = [])
    (open_ : st.completed = false) (frames : ∀ g ∈ st.frames, ∃ g' ∈ st'.frames, g'.act = g.act)
    (wait : ∀ i ∈ awaited st'.mode, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
      (∃ a n, d.root = .binding a n ∧ a.1 = s) ∧ Quiet m₂.store d)
    (names : StatementBindings.Back R m m₂) : Count R k' m₂ := by
  have nil : m.strands ++ [] = m.strands := List.append_nil _
  refine old.next (extra := []) live mv mem sid id (by rw [nil]; exact strands) (by rw [nil]; exact nd) target
    (fun _ h => by cases h) (fun o => ?_) (fun o ho no => (no (holding o ho)).elim) (.empty now) (fun _ h => by cases h)
    (fun o _ owes => (owes.not_empty was).elim) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun x _ _ c => ?_) wait names
  · have all := hands_keep nd mem id children result o
    have here := sum o
    rw [strands]
    omega
  · rcases c with (⟨g, hg, act⟩ | c | ⟨done, _⟩) | c
    · obtain ⟨g', hg', eq⟩ := frames g hg
      exact .inl ⟨g', hg', eq.trans act⟩
    · rw [was] at c
      cases c
    · rw [open_] at done
      cases done
    · cases c

/-- A step of one strand that starts and joins none. -/
theorem Count.one {k k' a b : ObjId → Nat} {s : StrandId} {st st' : Strand P}
    {ps : List Pending} (old : Count R k m) (live : m.ended = none) (nd : (m.strands.map Strand.id).Nodup)
    (mv : Moves s st.holding [] ps a b m m₂) (mem : st ∈ m.strands) (sid : st.id = s) (id : st'.id = st.id)
    (strands : m₂.strands = setL m.strands st') (target : st'.resultTo = st.resultTo)
    (sum : ∀ o, hands (setL m.strands st') o + k' o + a o = hands m.strands o + k o + b o)
    (held : ∀ o ∈ st.holding, o ∉ st'.holding → ∀ w v, m₂.walk? o = some w →
      m₂.store.root? (.state o) = some (.owned v) → Visits (w v) v)
    (queue : Queue m₂ st') (owing : ∀ p ∈ ps, p ∈ st'.pending)
    (kept : ∀ o, (m₂.store.root? (.state o)).isSome = true → StrandCount.Owes st o → StrandCount.Owes st' o)
    (cover : ∀ x ∈ m₂.store.acts, x.1 = s → Covers m.store st x → Covers m₂.store st' x)
    (wait : ∀ i ∈ awaited st'.mode, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
      (∃ a n, d.root = .binding a n ∧ a.1 = s) ∧ Quiet m₂.store d)
    (names : StatementBindings.Back R m m₂) : Count R k' m₂ := by
  have nil : m.strands ++ [] = m.strands := List.append_nil _
  exact old.next (extra := []) live mv mem sid id (by rw [nil]; exact strands) (by rw [nil]; exact nd) target
    (fun _ h => by cases h) (fun o => by rw [strands]; exact sum o) held queue owing kept (fun _ h => by cases h)
    (fun _ h => by cases h) (fun x hx eq c => cover x hx eq (c.elim (fun h => h) fun h => by cases h)) wait names

end StrandCount
end Kernel
