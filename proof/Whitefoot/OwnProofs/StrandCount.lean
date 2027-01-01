module

public import Whitefoot.OwnProofs.HandleMoves
public import Whitefoot.OwnProofs.StrandJoins
public import Whitefoot.OwnProofs.TypedRoots
public import Whitefoot.RaceByEvents
public import Whitefoot.OwnProofs.PlaceConditions

/-!
# What a run's machines keep of their handles

Every handle that has not ended is in the store, in the result of a strand
still to be joined, in the results the entry returned, or is the one an atomic
statement counts as (`Count.balance`, `hands`). With it a machine keeps what
the next steps need: a state no strand holds is walked exactly
(`Count.visits`), a strand's owed releases meet the values their walks fit, and
an activation it is to drop is its own and owns nothing by then (`Queue`), an
object without a handle left is owed its end of life or its
state's release while the store still has the state (`Count.due`), every
activation but the entry's caller's belongs to a frame or is about to be
dropped, or is the first of a member that runs in order (`Count.cover`), and
the binding a waiting join writes owns nothing (`Count.wait`). A live object no
strand holds has its state in the store (`Count.live`), and a state owed its
release is there and owed it once (`Count.released`, `Count.once`). In a run
without a race whose machines agree with the analysis (`Edged`), each owed
release at a binding also finds a value there.

`Count` may be given the list of the creations on a path to its machine
(`HandleTypes.Trail`). It then also says that each handle the machine holds
names an object of the list at the type it is held at (`HandleTypes.Typed`);
without a list it says nothing of types, and its steps ask for nothing more.

`Count.next` passes these to the machine a step leaves, from how the step
moves handles (`HandleMoves.Moves`) and what it does to the strand that takes
it.
-/

@[expose] public section


namespace Kernel
namespace StrandCount

open HandleCount HandleMoves StrandJoins ReturnPlaces Strands HandleTypes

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
    cases h : p x <;> simp [h, List.count_append, ih]

private theorem filter_marks (p : Strand P → Bool) :
    ∀ xs : List (Strand P), (xs.filter p).length = (xs.map fun y => if p y = true then 1 else 0).sum
  | [] => rfl
  | x :: xs => by
    have ih := filter_marks p xs
    cases h : p x <;> simp [h, ih]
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

/-- A list whose terms are zero sums to zero. -/
theorem sum_zero {f : Strand P → Nat} :
    ∀ {xs : List (Strand P)}, (∀ y ∈ xs, f y = 0) → (xs.map f).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    have ih := sum_zero fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, ih, h x List.mem_cons_self]

/-- The machine's count of the handles held, by where they are. -/
theorem held_eq (m : Machine P) (program : m.endedByHost = false) (o : ObjId) :
    handlesHeld m o = (storeHandles m.store).count o + hands m.strands o + (returnedHandles m.ended).count o := by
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
  have status : (if m.endedByHost = true then 0 else (returnedHandles m.ended).count o) =
      (returnedHandles m.ended).count o := by
    simp [program]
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

/-- No binding of the activation owns anything. -/
def Clean (s : Store) (a : ActId) : Prop :=
  ∀ x v, s.root? (.binding a x) = some v → v.releaseWork = false

/-- The releases a strand owes at bindings are of its own, and each meets in
its turn a value its walk visits exactly, where `full` says that it meets one.
An activation it owes the drop of is its own, and owns nothing by then where
`full` says so. -/
def Ready (full : Prop) (home : StrandId → StrandId) (i : StrandId) : Store → List Pending → Prop
  | _, [] => True
  | s, .release p w :: rest =>
    (∀ a x, p.root = .binding a x → home a.1 = i ∧ (full → (s.get? p).isSome = true) ∧
      (∀ v, s.get? p = some (.owned v) → Visits (w v) v) ∧
      ∀ h t, s.get? p = some h → s.put p none = some t → Ready full home i t rest) ∧
    ((∀ a x, p.root ≠ .binding a x) → Ready full home i s rest)
  | s, .endOfLife _ _ :: rest => Ready full home i s rest
  | s, .drop a :: rest => home a.1 = i ∧ (full → Clean s a) ∧ Ready full home i (s.dropActivation a) rest

/-- The steps `ps` release a binding of the activation or drop it. -/
def Names (ps : List Pending) (a : ActId) : Prop :=
  Pending.drop a ∈ ps ∨ ∃ p w y, Pending.release p w ∈ ps ∧ p.root = .binding a y

theorem Names.cons {ps : List Pending} {a : ActId} {q : Pending} (h : Names ps a) : Names (q :: ps) a :=
  h.imp (List.mem_cons_of_mem _) fun ⟨p, w, y, mem, root⟩ => ⟨p, w, y, List.mem_cons_of_mem _ mem, root⟩

/-- Only the bindings of the activations the steps name matter to them. -/
theorem ready_among {home : StrandId → StrandId} {full full' : Prop} (imp : full' → full) {i : StrandId} :
    ∀ {ps : List Pending} {s t : Store}, Ready full home i s ps →
    (∀ a x, home a.1 = i → Names ps a → t.root? (.binding a x) = s.root? (.binding a x)) → Ready full' home i t ps
  | [], _, _, _, _ => trivial
  | .endOfLife _ _ :: ps, s, t, h, same =>
    ready_among imp (ps := ps) (s := s) h fun a x mine named => same a x mine named.cons
  | .drop a :: ps, s, t, h, same => by
    obtain ⟨own, clean, next⟩ := h
    refine ⟨own, fun edge x v root => clean (imp edge) x v ((same a x own (.inl List.mem_cons_self)).symm.trans root),
      ready_among imp (ps := ps) next ?_⟩
    intro b y mine named
    by_cases eq : b = a
    · rw [eq, FrameStep.root?_drop_self, FrameStep.root?_drop_self]
    · have ne : ∀ n, Root.binding b y ≠ .binding a n := fun n h => eq (Root.binding.inj h).1
      rw [FrameStep.root?_drop_other _ _ ne, FrameStep.root?_drop_other _ _ ne]
      exact same b y mine named.cons
  | .release p w :: ps, s, t, h, same => by
    refine ⟨fun a x root => ?_, fun away => ready_among imp (ps := ps) (s := s) (h.2 away)
      fun a x mine named => same a x mine named.cons⟩
    obtain ⟨own, there, walk, next⟩ := h.1 a x root
    have back : t.root? p.root = s.root? p.root := by
      rw [root]
      exact same a x own (.inr ⟨p, w, x, List.mem_cons_self, root⟩)
    have get : t.get? p = s.get? p := FrameStep.get?_of_root back
    refine ⟨own, fun edge => by rw [get]; exact there (imp edge), fun v hv => walk v (get.symm.trans hv), fun v u hv hu => ?_⟩
    obtain ⟨z, rfl, set⟩ := put_root_value hu
    refine ready_among imp (ps := ps) (next v _ (get.symm.trans hv) (set s back.symm)) ?_
    intro b y mine named
    by_cases eq : Root.binding b y = p.root
    · rw [eq, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ eq, Store.root?_setRoot_other _ _ eq]
      exact same b y mine named.cons

theorem ready_sub {home : StrandId → StrandId} {full full' : Prop} (imp : full' → full) {i : StrandId} {ps : List Pending} {s t : Store}
    (h : Ready full home i s ps) (same : ∀ a x, home a.1 = i → t.root? (.binding a x) = s.root? (.binding a x)) :
    Ready full' home i t ps :=
  ready_among imp h fun a x mine _ => same a x mine

theorem ready_ends {full : Prop} {home : StrandId → StrandId} {i : StrandId} {s : Store} : ∀ {ps rest : List Pending},
    (∀ p ∈ ps, ∃ o r, p = Pending.endOfLife o r) → Ready full home i s rest → Ready full home i s (ps ++ rest)
  | [], _, _, h => h
  | p :: ps, rest, only, h => by
    obtain ⟨o, r, rfl⟩ := only p List.mem_cons_self
    exact ready_ends (ps := ps) (fun q hq => only q (List.mem_cons_of_mem _ hq)) h

/-- What each step a strand owes finds: an object whose last handle has ended,
a shared one where the step delivers its state,
and at the release of its state or value the walk its creation gave, at the
root the object's kind gives. -/
def Item (m : Machine P) : Pending → Prop
  | .endOfLife o r => (r ≠ none → Shared m o) ∧ Spent m o
  | .release p w => (∃ a x, p.root = .binding a x) ∨
      ∃ (k : ObjKind) (o : ObjId), p = ⟨k.root o, []⟩ ∧ Spent m o ∧ m.walk? o = some w ∧
        ∃ ob, m.obj? o = some ob ∧ ob.kind = k
  | .drop _ => True

theorem Item.keep {m m' : Machine P} (spent : ∀ o, Spent m o → Spent m' o)
    (walks : ∀ o w, m.walk? o = some w → m'.walk? o = some w)
    (kinds : ∀ o ob, m.obj? o = some ob → ∃ ob', m'.obj? o = some ob' ∧ ob'.kind = ob.kind) {p : Pending}
    (h : Item m p) : Item m' p := by
  cases p with
  | endOfLife o r =>
    refine ⟨fun some_ => ?_, spent o h.2⟩
    obtain ⟨ob, here, kind⟩ := h.1 some_
    obtain ⟨ob', there, same⟩ := kinds o ob here
    exact ⟨ob', there, same.trans kind⟩
  | drop _ => trivial
  | release p w =>
    rcases h with h | ⟨k, o, eq, done, walk, ob, here, kind⟩
    · exact .inl h
    · obtain ⟨ob', there, same⟩ := kinds o ob here
      exact .inr ⟨k, o, eq, spent o done, walks o w walk, ob', there, same.trans kind⟩

/-- The steps a strand owes can be taken in their order. -/
structure Queue (full : Prop) (home : StrandId → StrandId) (m : Machine P) (y : Strand P) : Prop where
  ready : Ready full home y.id m.store y.pending
  items : ∀ p ∈ y.pending, Item m p

theorem Queue.empty {full : Prop} {home : StrandId → StrandId} {m : Machine P} {y : Strand P} (h : y.pending = []) :
    Queue full home m y :=
  ⟨by rw [h]; trivial, fun p hp => by rw [h] at hp; cases hp⟩

/-- The strand owes the end of life of an object, or the release of its state
or value. -/
def Owes (y : Strand P) (o : ObjId) : Prop :=
  (∃ r, Pending.endOfLife o r ∈ y.pending) ∨ ∃ (k : ObjKind) (w : _), Pending.release ⟨k.root o, []⟩ w ∈ y.pending

theorem Owes.not_empty {y : Strand P} {o : ObjId} (h : y.pending = []) : ¬ Owes y o := by
  rintro (⟨_, h'⟩ | ⟨_, _, h'⟩) <;> · rw [h] at h'; cases h'

/-- The object whose state or value a step releases. -/
def stateOf : Pending → Option ObjId
  | .release ⟨.state o, []⟩ _ => some o
  | .release ⟨.frozen o, []⟩ _ => some o
  | .release ⟨.word o, []⟩ _ => some o
  | _ => none

theorem stateOf_root (k : ObjKind) (o : ObjId) (w : Owned → List ObjId) :
    stateOf (.release ⟨k.root o, []⟩ w) = some o := by cases k <;> rfl

/-- The objects whose states or values the steps `ps` release. -/
def statesOf (ps : List Pending) : List ObjId := ps.filterMap stateOf

/-- The objects whose states or values the strands owe the release of. -/
def releasing (xs : List (Strand P)) : List ObjId := xs.flatMap fun y => statesOf y.pending

theorem statesOf_append (ps qs : List Pending) : statesOf (ps ++ qs) = statesOf ps ++ statesOf qs := by
  simp [statesOf]

theorem statesOf_none {ps : List Pending} (h : ∀ p ∈ ps, stateOf p = none) : statesOf ps = [] :=
  List.filterMap_eq_nil_iff.mpr h

theorem statesOf_ends {ps : List Pending} (h : ∀ p ∈ ps, ∃ o r, p = Pending.endOfLife o r) : statesOf ps = [] :=
  statesOf_none fun p hp => by
    obtain ⟨o, r, rfl⟩ := h p hp
    rfl

/-- What a step does to the states its strand owes the release of: it releases
the states of `gone`, or gives up that of an object whose life it ends, which
no strand owed, and owes no other than before but that of an object whose life
has ended, which no strand owed. -/
structure Passes (m m₂ : Machine P) (gone : List ObjId) (ps ps' : List Pending) : Prop where
  left : ∀ o ∈ gone, (o ∈ statesOf ps ∨ (o ∉ releasing m.strands ∧ life m₂ o = some false)) ∧ o ∉ statesOf ps'
  once : (statesOf ps').Nodup
  here : ∀ o ∈ statesOf ps', o ∈ statesOf ps ∨
    (o ∉ releasing m.strands ∧ life m₂ o = some false ∧ Home m₂.store o)

theorem Passes.none {m m₂ : Machine P} {ps ps' : List Pending} (h : statesOf ps' = []) : Passes m m₂ [] ps ps' :=
  ⟨fun _ g => (nomatch g), by rw [h]; exact List.nodup_nil, fun o ho => by rw [h] at ho; cases ho⟩

theorem Passes.empty {m m₂ : Machine P} {ps ps' : List Pending} (h : ps' = []) : Passes m m₂ [] ps ps' :=
  .none (by rw [h]; rfl)

/-- The strand takes the first step it owes, which leaves it no state's release
before those it still owes. -/
theorem Passes.tail {m m₂ : Machine P} {p : Pending} {qs rest : List Pending}
    (once : (statesOf (p :: rest)).Nodup) (idle : statesOf qs = []) :
    Passes m m₂ (statesOf [p]) (p :: rest) (qs ++ rest) := by
  have all : statesOf (p :: rest) = statesOf [p] ++ statesOf rest := statesOf_append [p] rest
  have left : statesOf (qs ++ rest) = statesOf rest := by rw [statesOf_append, idle, List.nil_append]
  rw [all] at once
  obtain ⟨_, nodup, apart⟩ := List.nodup_append.mp once
  refine ⟨fun o ho => ⟨.inl (by rw [all]; exact List.mem_append_left _ ho), fun h => ?_⟩, by rw [left]; exact nodup,
    fun o ho => .inl ?_⟩
  · rw [left] at h
    exact apart o ho o h rfl
  · rw [left] at ho
    rw [all]
    exact List.mem_append_right _ ho

/-- The activation is a frame's of the strand, or the strand owes its drop, or
the strand has completed and left it empty for its join. -/
def Covers (s : Store) (y : Strand P) (a : ActId) : Prop :=
  (∃ g ∈ y.frames, g.act = a) ∨ Pending.drop a ∈ y.pending ∨ (y.completed = true ∧ Clean s a)

/-- The activation is the first of an origin that another strand runs, as a
member's is that runs in order: a shift begins and ends it. -/
def Aside (home : StrandId → StrandId) (a : ActId) : Prop := a.2 = 0 ∧ home a.1 ≠ a.1

end Owing

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m₂ : Machine P}
  {hist hist' : Option (List (ObjId × ObjKind × Ty))}

/-- The entry has returned: its strand owes, joins and holds nothing, and
its one frame is where a return's row left it. -/
def Returned (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, y.id = [] → y.pending = [] ∧ kids y = [] ∧ y.mode = .run ∧ y.holding = [] ∧
    ∃ f, y.frames = [f] ∧
    ∃ m₀ s st evs r, R.Reached m₀ ∧ R.Running m₀ s st f ∧
      R.result m₀ st f = .ok m.store evs (.ret r)

/-- What says that each place a scope exit or a self-tail transfer releases
holds a value, and that a transfer names every owner its activation still has:
the machines of a run without a race agree with the analysis, the edges of this
run meet their inputs, it has no race so far, and its rows leave no owner
behind. -/
def Edged (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  FramesAgree ∧ R.EdgeInputs ∧ ¬ Race m.trace ∧ ∀ m', R.premises m' → R.OwnersReleasedAtRows m'

theorem Edged.back (h : Edged R m₂) (more : m.trace.toList <+: m₂.trace.toList) : Edged R m :=
  ⟨h.1, h.2.1, fun race => h.2.2.1 (race_of_prefix race more), h.2.2.2⟩

/-- What a step of strand `s` keeps of the machine as a whole: the bindings its
statements hold open, the events before it, the activations of each other
strand that owes a step, the strands that run their own origins after it, and the types of the handles it holds, where a list
is given. -/
structure Whole (R : SeqRun C P Ty) (s : StrandId) (m m₂ : Machine P) (hist : Option (List (ObjId × ObjKind × Ty))) :
    Prop where
  names : StatementBindings.Back R m m₂
  homes : ∀ x ∈ m₂.strands, R.order.home x.id = x.id
  early : Edged R m₂ → Edged R m
  stays : ∀ y ∈ m.strands, y.id ≠ s → y.pending ≠ [] → ∀ a ∈ m.store.acts, R.order.home a.1 = y.id → a ∈ m₂.store.acts
  typed : ∀ H, hist = some H → HandleTypes.Passed R H m m₂

theorem Whole.before {s : StrandId} (whole : Whole R s m m₂ hist) : (says R hist m₂.strands).holds m.store :=
  fun H eq => (whole.typed H eq).roots

/-- What a machine keeps of its handles, where a control still carries the
handles `k`; and of their types, where the list of the creations on a path to
the machine is given. -/
structure Count (R : SeqRun C P Ty) (k : ObjId → Nat) (m : Machine P)
    (hist : Option (List (ObjId × ObjKind × Ty)) := none) : Prop where
  registry : Registry m
  active : Active m.store
  /-- An object a strand's statement holds is a shared one. -/
  shared : ∀ y ∈ m.strands, ∀ o ∈ y.holding, Shared m o
  balance : ∀ o, m.outstanding o = (storeHandles m.store).count o + hands m.strands o + (returnedHandles m.ended).count o + k o
  visits : ∀ (k : ObjKind) o w v, (∀ y ∈ m.strands, o ∉ y.holding) → m.walk? o = some w →
    m.store.root? (k.root o) = some (.owned v) → Visits (w v) v
  queue : ∀ y ∈ m.strands, Queue (Edged R m) R.order.home m y
  due : ∀ o, m.outstanding o = 0 → Home m.store o → ∃ y ∈ m.strands, Owes y o
  cover : ∀ a ∈ m.store.acts, CallerAct R a ∨ Aside R.order.home a ∨
    ∃ y ∈ m.strands, R.order.home a.1 = y.id ∧ Covers m.store y a
  wait : ∀ y ∈ m.strands, ∀ i ∈ awaited y.mode, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
    (∃ a n, d.root = .binding a n ∧ R.order.home a.1 = y.id) ∧ Quiet m.store d
  binders : ∀ o d, StatementBindings.BinderNames R m o d →
    ∃ t, d = some (t, .ref) ∧ m.walk? o = some (releaseWalk R.tc t)
  program : m.endedByHost = false
  final : m.ended.isSome = true → Returned R m
  live : ∀ o, life m o = some true → (∀ y ∈ m.strands, o ∉ y.holding) → Home m.store o
  once : (releasing m.strands).Nodup
  released : ∀ o ∈ releasing m.strands, life m o = some false ∧ Home m.store o
  typed : ∀ H, hist = some H → Typed R H m

theorem Count.held {k : ObjId → Nat} (h : Count R k m hist) (o : ObjId) (none_ : k o = 0) :
    m.outstanding o = handlesHeld m o := by
  rw [held_eq m h.program, h.balance, none_]
  rfl

theorem Count.counted (h : Count R (fun _ => 0) m hist) : HandlesCountedIn m := by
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
theorem Count.free {k : ObjId → Nat} (h : Count R k m hist) {o : ObjId} (zero : m.outstanding o = 0) :
    ∀ y ∈ m.strands, o ∉ y.holding := by
  intro y hy ho
  have some_ := part_of_holding (c := claimed m.strands) ho
  have le := part_le hy o
  have all := h.balance o
  omega

/-- An object whose state or value a strand owes the release of is held by no
strand. -/
theorem Count.spare {k : ObjId → Nat} (h : Count R k m hist) {o : ObjId} (mem : o ∈ releasing m.strands) :
    ∀ y ∈ m.strands, o ∉ y.holding := by
  obtain ⟨y, hy, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp mem
  have item := (h.queue y hy).items p hp
  cases p with
  | release q w =>
    rcases item with ⟨a, x, root⟩ | ⟨k', o', rfl, spent, _⟩
    · obtain ⟨r, path⟩ := q
      have root : r = .binding a x := root
      subst root
      cases path <;> exact nomatch (show (none : Option ObjId) = some o from eq)
    · obtain rfl := Option.some.inj ((stateOf_root k' o' w).symm.trans eq)
      exact h.free spent.2
  | endOfLife _ _ => exact nomatch (show (none : Option ObjId) = some o from eq)
  | drop _ => exact nomatch (show (none : Option ObjId) = some o from eq)

/-- A strand owes the release of each state once. -/
theorem Count.owed_once {k : ObjId → Nat} (h : Count R k m hist) {y : Strand P} (mem : y ∈ m.strands) :
    (statesOf y.pending).Nodup := by
  obtain ⟨l, r, split⟩ := List.append_of_mem mem
  have once := h.once
  have eq : releasing m.strands = releasing l ++ (statesOf y.pending ++ releasing r) := by
    rw [split]
    simp [releasing]
  rw [eq] at once
  exact (List.nodup_append.mp (List.nodup_append.mp once).2.1).1

/-- While a step has used no handle the strand did not take from the store, an
object the strand holds has one, and it is a shared object. -/
theorem Count.out {home : StrandId → StrandId} {k b : ObjId → Nat} (h : Count R k m hist) {y : Strand P} (hy : y ∈ m.strands) {s : StrandId}
    {hs gone : List ObjId} {new : List ActId} {ps : List Pending} {Θ : Says}
    (mv : Moves home s hs gone new ps (fun _ => 0) b m m₂ Θ) : StatesHeld m₂ y.holding := by
  refine fun o ho => ⟨fun zero => ?_, mv.shared (h.shared y hy o ho)⟩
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
it starts. Where the machine it leaves has a list, a result the strand comes to
hold is asked to hold only handles of it, at the type of the binding that
receives it. -/
theorem Count.next {k k' a b : ObjId → Nat} {s : StrandId} {st st' : Strand P} {extra : List (Strand P)}
    {gone : List ObjId} {new : List ActId} {ps : List Pending} (old : Count R k m hist) (live : m.ended = none)
    (mv : Moves R.order.home s st.holding gone new ps a b m m₂ (says R hist' m₂.strands))
    (mem : st ∈ m.strands) (sid : st.id = s) (id : st'.id = st.id) (strands : m₂.strands = setL (m.strands ++ extra) st')
    (nd : ((m.strands ++ extra).map Strand.id).Nodup) (target : st'.resultTo = st.resultTo)
    (plain : ∀ S ∈ extra, S.pending = [] ∧ S.mode = .run ∧ S.id ∉ claimed m.strands ∧ S.id ∉ awaited st'.mode)
    (sum : ∀ o, hands m₂.strands o + k' o + a o = hands m.strands o + k o + b o)
    (held : ∀ o ∈ st.holding, o ∉ st'.holding → Home m₂.store o ∧
      ∀ (k : ObjKind) w v, m₂.walk? o = some w → m₂.store.root? (k.root o) = some (.owned v) → Visits (w v) v)
    (queue : Queue (Edged R m₂) R.order.home m₂ st') (owing : ∀ p ∈ ps, p ∈ st'.pending)
    (kept : ∀ o, Home m₂.store o → StrandCount.Owes st o → StrandCount.Owes st' o)
    (fresh : ∀ x ∈ new, R.order.home x.1 = s ∨ ∀ y ∈ m.strands, R.order.home x.1 ≠ y.id)
    (born : ∀ x ∈ new, R.order.home x.1 ≠ s → ∃ S ∈ extra, R.order.home x.1 = S.id ∧ ∃ g ∈ S.frames, g.act = x)
    (cover : ∀ x ∈ m₂.store.acts, R.order.home x.1 = s → Covers m.store st x ∨ x ∈ new →
      Aside R.order.home x ∨ Covers m₂.store st' x)
    (wait : ∀ i ∈ awaited st'.mode, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
      (∃ a n, d.root = .binding a n ∧ R.order.home a.1 = s) ∧ Quiet m₂.store d)
    (passes : Passes m m₂ gone st.pending st'.pending) (whole : Whole R s m m₂ hist')
    (linked : (∀ S ∈ extra, S.result = none ∧ S.holding = [] ∧ ∀ a i, ¬ Linked S a i) ∧
      ∀ a i, Linked st' a i → Linked st a i ∨ ∀ y ∈ m.strands, y.id ≠ i)
    (given : ∀ H, hist' = some H → ∀ v, st'.result = some v → st.result = some v ∨
      ∀ a x, st'.resultTo = some (Place.binding a x) → (∃ z ∈ m.strands, Linked z a st.id) →
        ∀ t, TypedRoot R H m₂.strands (.binding a x) t → GoodHeld R.tc H t v)
    (delivers : ∀ H, hist' = some H → Delivers R H st')
    (grew : ∀ o ∈ st'.holding, o ∈ st.holding ∨ Shared m₂ o := by exact fun _ h => .inl h) :
    Count R k' m₂ hist' := by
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
  have aside : ∀ y ∈ m.strands, y.id ≠ st.id → ∀ x : ActId, R.order.home x.1 = y.id → R.order.home x.1 ≠ st.id ∧
    x ∉ new := by
    intro y hy ne x eq
    refine ⟨fun h => ne (eq.symm.trans h), fun mem' => ?_⟩
    rcases fresh x mem' with h | h
    · exact ne (eq.symm.trans h)
    · exact h y hy eq
  have sharing : ∀ y ∈ m₂.strands, ∀ o ∈ y.holding, Shared m₂ o := by
    intro y hy o ho
    rcases found y hy with rfl | ⟨hy, _⟩ | ⟨hy, _⟩
    · exact (grew o ho).elim (fun h => mv.shared (old.shared st mem o h)) fun h => h
    · exact mv.shared (old.shared y hy o ho)
    · rw [(linked.1 y hy).2.1] at ho
      cases ho
  refine ⟨mv.registry old.registry, mv.active old.active, sharing, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mv.source.trans old.program,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro o
    have e1 := old.balance o
    have e2 := mv.balance o
    have e3 := sum o
    rw [mv.ended]
    omega
  · intro kind o w v free walk root
    by_cases hold : o ∈ st.holding
    · exact (held o hold (free st' here)).2 kind w v walk root
    · rcases mv.visits kind o w v hold walk root with done | ⟨walk, root⟩
      · exact done
      · refine old.visits kind o w v (fun y hy ho => ?_) walk root
        by_cases eq : y.id = st.id
        · rw [own y hy eq] at ho
          exact hold ho
        · exact free y (there y (.inl hy) eq) ho
  · intro y hy
    rcases found y hy with rfl | ⟨hy, ne⟩ | ⟨hy, _⟩
    · exact queue
    · by_cases idle : y.pending = []
      · exact .empty idle
      have q := old.queue y hy
      refine ⟨ready_sub whole.early q.ready fun x n eq => ?_, fun p hp => (q.items p hp).keep mv.spent mv.walks mv.kinds⟩
      obtain ⟨h1, h2⟩ := aside y hy ne x eq
      cases now : m₂.store.root? (.binding x n) with
      | some v => exact (mv.others x n v h1 h2 now).symm
      | none =>
        cases was : m.store.root? (.binding x n) with
        | none => rfl
        | some v =>
          have there := whole.stays y hy ne idle x (old.active x n v was) eq
          exact now.symm.trans (mv.kept x n v h1 h2 there was)
    · exact .empty (plain y hy).1
  · intro o zero root
    rcases mv.due o zero root with ⟨zero, root'⟩ | mem'
    · obtain ⟨y, hy, owes⟩ := old.due o zero root'
      by_cases eq : y.id = st.id
      · rw [own y hy eq] at owes
        exact ⟨st', here, kept o root owes⟩
      · exact ⟨y, there y (.inl hy) eq, owes⟩
    · exact ⟨st', here, .inl (mem'.imp fun _ => owing _)⟩
  · intro x hx
    by_cases outside : CallerAct R x
    · exact .inl outside
    refine .inr ?_
    by_cases aside_ : Aside R.order.home x
    · exact .inl aside_
    have covered := fun hx => ((old.cover x hx).resolve_left outside).resolve_left aside_
    by_cases mine : R.order.home x.1 = st.id
    · refine .inr ⟨st', here, mine.trans id.symm, (cover x hx mine ?_).resolve_left aside_⟩
      rcases mv.acts x hx with hx | hx
      · obtain ⟨y, hy, eq, c⟩ := covered hx
        rw [own y hy (eq.symm.trans mine)] at c
        exact .inl c
      · exact .inr hx
    · rcases mv.acts x hx with hx | hx
      · obtain ⟨y, hy, eq, c⟩ := covered hx
        have ne : y.id ≠ st.id := fun h => mine (eq.trans h)
        refine .inr ⟨y, there y (.inl hy) ne, eq, ?_⟩
        rcases c with c | c | ⟨done, clean⟩
        · exact .inl c
        · exact .inr (.inl c)
        · obtain ⟨h1, h2⟩ := aside y hy ne x eq
          exact .inr (.inr ⟨done, fun n v root => clean n v (mv.others x n v h1 h2 root)⟩)
      · obtain ⟨S, hS, eq, g, hg, act⟩ := born x hx mine
        exact .inr ⟨S, there S (.inr hS) (fun h => mine (eq.trans h)), eq, .inl ⟨g, hg, act⟩⟩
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
  · obtain ⟨_, back⟩ := whole.names
    intro o d h
    rcases back o d h with h | ⟨t, eq, _, walk, _⟩
    · obtain ⟨t, eq, walk⟩ := old.binders o d h
      exact ⟨t, eq, mv.walks o _ walk⟩
    · exact ⟨t, eq, mv.walks o _ walk⟩
  · intro done
    rw [mv.ended, live] at done
    cases done
  · intro o alive free
    by_cases hold : o ∈ st.holding
    · exact (held o hold (free st' here)).1
    by_cases off : o ∈ gone
    · have done : life m₂ o = some false := (passes.left o off).1.elim (fun h =>
        mv.over o (old.released o (List.mem_flatMap.mpr ⟨st, mem, h⟩)).1) And.right
      rw [done] at alive
      cases alive
    · rcases mv.born o hold off alive with alive | root
      · refine mv.states o hold off (old.live o alive fun y hy ho => ?_)
        by_cases eq : y.id = st.id
        · rw [own y hy eq] at ho
          exact hold ho
        · exact free y (there y (.inl hy) eq) ho
      · exact root
  rotate_right
  · intro H eq
    have before := whole.typed H eq
    have link : ∀ {a : ActId} {i : StrandId}, (∃ z ∈ m₂.strands, Linked z a i) → (∃ y ∈ m.strands, y.id = i) →
        ∃ z ∈ m.strands, Linked z a i := by
      rintro a i ⟨z, hz, l⟩ ⟨y, hy, eq⟩
      rcases found z hz with here' | ⟨hz, _⟩ | ⟨hz, _⟩
      · rw [here'] at l
        rcases linked.2 a i l with l | none_
        · exact ⟨st, mem, l⟩
        · exact (none_ y hy eq).elim
      · exact ⟨z, hz, l⟩
      · exact ((linked.1 z hz).2.2 a i l).elim
    refine ⟨mv.typed whole.before H eq, before.binders, fun y hy v result a x to l t root => ?_, fun y hy => ?_⟩
    rotate_right
    · rcases found y hy with here' | ⟨hy, _⟩ | ⟨hy, _⟩
      · rw [here']
        exact delivers H eq
      · exact before.delivers y hy
      · exact .empty (plain y hy).1
    rcases found y hy with here' | ⟨hy, _⟩ | ⟨hy, _⟩
    · rw [here'] at result to l
      rw [id] at l
      have l := link l ⟨st, mem, rfl⟩
      rcases given H eq v result with was | good
      · exact before.results st mem v was a x (target.symm.trans to) l t root
      · exact good a x to l t root
    · exact before.results y hy v result a x to (link l ⟨y, hy, rfl⟩) t root
    · rw [(linked.1 y hy).1] at result
      cases result
  all_goals
    obtain ⟨l, r, split, set⟩ := split_set nd (List.mem_append_left extra mem) id
    have none_ : releasing extra = [] := List.flatMap_eq_nil_iff.mpr fun S hS => by rw [(plain S hS).1]; rfl
    have was : releasing m.strands = releasing l ++ (statesOf st.pending ++ releasing r) := by
      have all : releasing (m.strands ++ extra) = releasing m.strands ++ releasing extra := by
        simp [releasing]
      rw [none_, List.append_nil, split] at all
      rw [← all]
      simp [releasing]
    have now : releasing m₂.strands = releasing l ++ (statesOf st'.pending ++ releasing r) := by
      rw [strands, set]
      simp [releasing]
    have before := old.once
    rw [was] at before
    obtain ⟨nl, nr, lr⟩ := List.nodup_append.mp before
    obtain ⟨_, nr, sr⟩ := List.nodup_append.mp nr
  · have apart : ∀ o ∈ statesOf st'.pending, o ∉ releasing l ∧ o ∉ releasing r := by
      intro o ho
      rcases passes.here o ho with h | ⟨h, _⟩
      · exact ⟨fun hl => lr o hl o (List.mem_append_left _ h) rfl, fun hr => sr o h o hr rfl⟩
      · rw [was] at h
        exact ⟨fun hl => h (List.mem_append_left _ hl),
          fun hr => h (List.mem_append_right _ (List.mem_append_right _ hr))⟩
    rw [now]
    refine List.nodup_append.mpr ⟨nl, List.nodup_append.mpr ⟨passes.once, nr, fun x hx y hy eq => ?_⟩,
      fun x hx y hy eq => ?_⟩
    · subst eq
      exact (apart x hx).2 hy
    · subst eq
      rcases List.mem_append.mp hy with hy | hy
      · exact (apart x hy).1 hx
      · exact lr x hx x (List.mem_append_right _ hy) rfl
  · have still : ∀ o ∈ releasing m.strands, o ∉ gone →
        life m₂ o = some false ∧ Home m₂.store o := fun o ho off =>
      ⟨mv.over o (old.released o ho).1, mv.states o (old.spare ho st mem) off (old.released o ho).2⟩
    intro o ho
    rw [now] at ho
    rcases List.mem_append.mp ho with h | h
    · exact still o (by rw [was]; exact List.mem_append_left _ h) fun off =>
        (passes.left o off).1.elim (fun mine => lr o h o (List.mem_append_left _ mine) rfl) fun none_ =>
          none_.1 (by rw [was]; exact List.mem_append_left _ h)
    · rcases List.mem_append.mp h with h | h
      · rcases passes.here o h with h' | ⟨_, done⟩
        · exact still o (by rw [was]; exact List.mem_append_right _ (List.mem_append_left _ h')) fun off =>
            (passes.left o off).2 h
        · exact done
      · exact still o (by rw [was]; exact List.mem_append_right _ (List.mem_append_right _ h)) fun off =>
          (passes.left o off).1.elim (fun mine => sr o mine o h rfl) fun none_ =>
            none_.1 (by rw [was]; exact List.mem_append_right _ (List.mem_append_right _ h))

/-- A step after which the strand owes nothing, as before it, has the same to
join, holds what it held, and keeps its frames' activations. -/
theorem Count.same {k k' a b : ObjId → Nat} {s : StrandId} {st st' : Strand P} (old : Count R k m hist)
    (live : m.ended = none) (nd : (m.strands.map Strand.id).Nodup)
    (mv : Moves R.order.home s st.holding [] [] [] a b m m₂ (says R hist' m₂.strands))
    (mem : st ∈ m.strands) (sid : st.id = s) (id : st'.id = st.id) (strands : m₂.strands = setL m.strands st')
    (target : st'.resultTo = st.resultTo) (result : st'.result = st.result) (children : (kids st').Perm (kids st))
    (sum : ∀ o, mark st' o + k' o + a o = mark st o + k o + b o)
    (holding : ∀ o ∈ st.holding, o ∈ st'.holding) (was : st.pending = []) (now : st'.pending = [])
    (open_ : st.completed = false) (frames : ∀ g ∈ st.frames, ∃ g' ∈ st'.frames, g'.act = g.act)
    (wait : ∀ i ∈ awaited st'.mode, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
      (∃ a n, d.root = .binding a n ∧ R.order.home a.1 = s) ∧ Quiet m₂.store d)
    (whole : Whole R s m m₂ hist') (linked : ∀ a i, Linked st' a i → Linked st a i)
    (grew : ∀ o ∈ st'.holding, o ∈ st.holding ∨ Shared m₂ o := by exact fun _ h => .inl h) :
    Count R k' m₂ hist' := by
  have nil : m.strands ++ [] = m.strands := List.append_nil _
  refine old.next (extra := []) live mv mem sid id (by rw [nil]; exact strands) (by rw [nil]; exact nd) target
    (fun _ h => by cases h) (fun o => ?_) (fun o ho no => (no (holding o ho)).elim) (.empty now) (fun _ h => by cases h)
    (fun o _ owes => (owes.not_empty was).elim) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun x _ _ c => ?_) wait (.empty now) whole ⟨fun _ h => (nomatch h), fun a i l => .inl (linked a i l)⟩
    (fun _ _ _ h => .inl (result ▸ h)) (fun _ _ => .empty now) grew
  · have all := hands_keep nd mem id children result o
    have here := sum o
    rw [strands]
    omega
  · rcases c with (⟨g, hg, act⟩ | c | ⟨done, _⟩) | c
    · obtain ⟨g', hg', eq⟩ := frames g hg
      exact .inr (.inl ⟨g', hg', eq.trans act⟩)
    · rw [was] at c
      cases c
    · rw [open_] at done
      cases done
    · cases c

/-- A step of one strand that starts and joins none. -/
theorem Count.one {k k' a b : ObjId → Nat} {s : StrandId} {st st' : Strand P}
    {gone : List ObjId} {ps : List Pending} (old : Count R k m hist) (live : m.ended = none)
    (nd : (m.strands.map Strand.id).Nodup)
      (mv : Moves R.order.home s st.holding gone [] ps a b m m₂ (says R hist' m₂.strands))
    (mem : st ∈ m.strands) (sid : st.id = s) (id : st'.id = st.id)
    (strands : m₂.strands = setL m.strands st') (target : st'.resultTo = st.resultTo)
    (sum : ∀ o, hands (setL m.strands st') o + k' o + a o = hands m.strands o + k o + b o)
    (held : ∀ o ∈ st.holding, o ∉ st'.holding → Home m₂.store o ∧
      ∀ (k : ObjKind) w v, m₂.walk? o = some w → m₂.store.root? (k.root o) = some (.owned v) → Visits (w v) v)
    (queue : Queue (Edged R m₂) R.order.home m₂ st') (owing : ∀ p ∈ ps, p ∈ st'.pending)
    (kept : ∀ o, Home m₂.store o → StrandCount.Owes st o → StrandCount.Owes st' o)
    (cover : ∀ x ∈ m₂.store.acts, R.order.home x.1 = s → Covers m.store st x → Covers m₂.store st' x)
    (wait : ∀ i ∈ awaited st'.mode, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
      (∃ a n, d.root = .binding a n ∧ R.order.home a.1 = s) ∧ Quiet m₂.store d)
    (passes : Passes m m₂ gone st.pending st'.pending) (whole : Whole R s m m₂ hist')
    (linked : ∀ a i, Linked st' a i → Linked st a i)
    (given : ∀ H, hist' = some H → ∀ v, st'.result = some v → st.result = some v ∨
      ∀ a x, st'.resultTo = some (Place.binding a x) → (∃ z ∈ m.strands, Linked z a st.id) →
        ∀ t, TypedRoot R H m₂.strands (.binding a x) t → GoodHeld R.tc H t v)
    (delivers : ∀ H, hist' = some H → Delivers R H st')
    (grew : ∀ o ∈ st'.holding, o ∈ st.holding ∨ Shared m₂ o := by exact fun _ h => .inl h) :
    Count R k' m₂ hist' := by
  have nil : m.strands ++ [] = m.strands := List.append_nil _
  exact old.next (extra := []) live mv mem sid id (by rw [nil]; exact strands) (by rw [nil]; exact nd) target
    (fun _ h => by cases h) (fun o => by rw [strands]; exact sum o) held queue owing kept (fun _ h => by cases h)
    (fun _ h => by cases h) (fun x hx eq c => .inr (cover x hx eq (c.elim (fun h => h) fun h => by cases h))) wait passes whole
    ⟨fun _ h => (nomatch h), fun a i l => .inl (linked a i l)⟩ given delivers grew

end StrandCount
end Kernel
