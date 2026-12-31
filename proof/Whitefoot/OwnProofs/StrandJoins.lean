module

public import Whitefoot.OwnProofs.CallReturn
public import Whitefoot.OwnProofs.ExitHolding
public import Whitefoot.OwnStatements

/-!
# Which strands a machine has still to join

A started strand is joined once: exactly one frame of its starter lists it as
a child, or its starter waits for it at a join, until the join takes it
(`Joins`). A strand that has not completed is one of these, unless it is the
root. So the result a strand returns counts among the handles the machine
holds from the strand's last return to its join and no longer
(`handlesHeld`), and no strand is left running when the root returns, which
is a machine where the root joins none (`rest_done`).

A strand that owes the release of its own result keeps the walk its start
carried, which is the walk of the result type of the function it began with
(`StartsWalkTheirType`). A started strand whose result no binding receives has
one until it returns, if that function declares a result (`Joins.walked`).
-/

@[expose] public section


namespace Kernel
namespace StrandJoins

open ExitFacts Strands Hold

/-- The strands a waiting strand waits to join. -/
def awaited {P : Type} : Mode P → List StrandId
  | .joining ids _ _ => ids
  | _ => []

/-- The strands a strand has still to join: those it waits for and those its
frames started. -/
def kids {P : Type} (y : Strand P) : List StrandId := awaited y.mode ++ y.frames.flatMap (·.children)

/-- The strands some strand of a list has still to join. -/
def claimed {P : Type} (xs : List (Strand P)) : List StrandId := xs.flatMap kids

section Lists
variable {P : Type}

theorem joinsLater_iff (m : Machine P) (i : StrandId) : m.joinsLater i = true ↔ i ∈ claimed m.strands := by
  unfold Machine.joinsLater claimed
  rw [List.any_eq_true, List.mem_flatMap]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [Bool.or_eq_true, kids, List.mem_append, List.mem_flatMap, List.any_eq_true]
  refine or_congr ?_ (exists_congr fun f => and_congr_right fun _ => List.contains_iff_mem)
  cases x.mode <;> simp [Mode.joins, awaited]

/-- Replacing a strand of a list whose identities are distinct changes one
place of the list. -/
theorem split_set {xs : List (Strand P)} (nd : (xs.map Strand.id).Nodup) {st st' : Strand P} (mem : st ∈ xs)
    (id : st'.id = st.id) : ∃ l r, xs = l ++ st :: r ∧ setL xs st' = l ++ st' :: r := by
  obtain ⟨l, r, split⟩ := List.append_of_mem mem
  refine ⟨l, r, split, ?_⟩
  rw [split, List.map_append, List.map_cons] at nd
  have apart := List.nodup_append.mp nd
  have off : ∀ ys : List (Strand P), (∀ y ∈ ys, y.id ≠ st.id) → setL ys st' = ys := by
    intro ys ne
    unfold setL
    refine (List.map_congr_left fun y hy => ?_).trans (List.map_id ys)
    have no : (y.id == st'.id) = false := by rw [id]; simpa using ne y hy
    simp [no]
  have left := off l fun y hy eq =>
    apart.2.2 y.id (List.mem_map_of_mem hy) st.id List.mem_cons_self eq
  have right := off r fun y hy eq =>
    (List.nodup_cons.mp apart.2.1).1 (by rw [← eq]; exact List.mem_map_of_mem hy)
  rw [split]
  unfold setL at left right ⊢
  rw [List.map_append, List.map_cons, left, right]
  simp [id]

theorem claimed_append (xs ys : List (Strand P)) : claimed (xs ++ ys) = claimed xs ++ claimed ys :=
  List.flatMap_append

theorem claimed_cons (x : Strand P) (xs : List (Strand P)) : claimed (x :: xs) = kids x ++ claimed xs := rfl

end Lists

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-- Where no binding receives the strand's result, the strand is no member of
an overlap site and keeps the walk that releases one, if the function it began
with declares one. A started function declares at most one. -/
def Walked (R : SeqRun C P Ty) (y : Strand P) : Prop :=
  y.resultTo = none → ∀ fn b, lastFn R.nodeOf y.frames = some fn → R.prog[fn]? = some b → b.results ≠ [] →
    y.member = false ∧ ∃ w, y.resultRelease = some w

/-- What a run keeps of the strands that are still to join. -/
structure Joins (R : SeqRun C P Ty) (xs : List (Strand P)) : Prop where
  /-- No strand is to be joined twice. -/
  once : (claimed xs).Nodup
  /-- A strand that has not completed is to be joined, unless it is the root. -/
  later : ∀ y ∈ xs, y.completed = false → y.id ≠ [] → y.id ∈ claimed xs
  /-- A completed strand owes no step. -/
  done : ∀ y ∈ xs, y.completed = true → y.pending = []
  /-- A strand has a result once it has completed. -/
  unfinished : ∀ y ∈ xs, y.completed = false → y.result = none
  /-- A strand whose result no binding receives has none. -/
  unbound : ∀ y ∈ xs, y.resultTo = none → y.result = none
  /-- A strand joins strands started in an origin it runs. -/
  child : ∀ y ∈ xs, ∀ i ∈ kids y, ∃ w, w ≠ [] ∧ i = y.id ++ w
  /-- The walk a strand keeps for its own result is that of the result type of
  the function it began with. -/
  walk : ∀ y ∈ xs, y.completed = false → ∀ w, y.resultRelease = some w → y.resultTo = none ∧
    ∃ fn b t, lastFn R.nodeOf y.frames = some fn ∧ R.prog[fn]? = some b ∧ b.results = [t] ∧
      w = releaseWalk R.tc t
  /-- A started strand is no member and keeps such a walk until it returns. -/
  walked : ∀ y ∈ xs, y.completed = false → y.id ≠ [] → Walked R y
  /-- The root began with the entry function. -/
  entry : ∀ y ∈ xs, y.completed = false → y.id = [] → ∀ fn, lastFn R.nodeOf y.frames = some fn → fn = 0

/-- A strand to be joined is a strand of the machine. -/
theorem claimed_strand (reach : R.Reached m) {i : StrandId} (h : i ∈ claimed m.strands) :
    ∃ y ∈ m.strands, y.id = i := by
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.mp h
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 x hx
  have found : ∀ g : Frame P, ChildOf R.tc R.prog R.nodeOf m.strands g i → ∃ y ∈ m.strands, y.id = i := by
    rintro g ⟨y, hy, _⟩
    exact ⟨y, strandAt_some hy⟩
  rcases List.mem_append.mp mem with mem | mem
  · rcases shape.mode with mode | ⟨g, _, ids, next, _, mode, joins⟩ | ⟨_, _, _, _, _, _, _, mode, _⟩ |
        ⟨_, _, _, _, _, _, _, mode⟩
    · rw [mode] at mem
      cases mem
    · rw [mode] at mem
      obtain ⟨_, _, _, _, _, _, _, _, _, kids⟩ := joins
      exact found g (kids i mem)
    · rw [mode] at mem
      cases mem
    · rw [mode] at mem
      cases mem
  · obtain ⟨g, hg, mem⟩ := List.mem_flatMap.mp mem
    exact found g (shape.children g hg i mem)

omit [Code C P] [DecidableEq Ty] in
/-- One strand is replaced, `gone` leave the strands to be joined and `extra`
are added and are now to be joined. -/
theorem Joins.replace {xs extra : List (Strand P)} {st st' : Strand P} {gone : List StrandId} (h : Joins R xs)
    (nd : ((xs ++ extra).map Strand.id).Nodup) (mem : st ∈ xs) (id : st'.id = st.id)
    (moved : (gone ++ kids st').Perm (kids st ++ extra.map Strand.id))
    (ended : ∀ i ∈ gone, ∀ y ∈ xs ++ extra, y.id = i → y.completed = true)
    (fresh : ∀ S ∈ extra, S.id ∉ claimed xs)
    (alone : ∀ S ∈ extra, kids S = [] ∧ S.pending = [] ∧ S.result = none ∧ ∀ w, S.resultRelease = some w →
      S.resultTo = none ∧ ∃ fn b t, lastFn R.nodeOf S.frames = some fn ∧ R.prog[fn]? = some b ∧
        b.results = [t] ∧ w = releaseWalk R.tc t)
    (was : st.completed = false)
    (done : st'.completed = true → st'.pending = [])
    (unfinished : st'.completed = false → st'.result = none)
    (unbound : st'.resultTo = none → st'.result = none)
    (child : ∀ S ∈ extra, ∃ w, w ≠ [] ∧ S.id = st.id ++ w)
    (walk : st'.completed = false → ∀ w, st'.resultRelease = some w → st'.resultTo = none ∧
      ∃ fn b t, lastFn R.nodeOf st'.frames = some fn ∧ R.prog[fn]? = some b ∧ b.results = [t] ∧
        w = releaseWalk R.tc t)
    (begun : ∀ S ∈ extra, Walked R S) (walked : st'.completed = false → st'.id ≠ [] → Walked R st')
    (last : ∀ fn, st'.completed = false → lastFn R.nodeOf st'.frames = some fn →
      lastFn R.nodeOf st.frames = some fn) :
    Joins R (setL (xs ++ extra) st') := by
  have ndx : (xs.map Strand.id).Nodup := by
    rw [List.map_append] at nd
    exact (List.nodup_append.mp nd).1
  obtain ⟨l, r, split, set⟩ := split_set ndx mem id
  have setAll : setL (xs ++ extra) st' = l ++ st' :: (r ++ extra) := by
    have off : setL extra st' = extra := by
      unfold setL
      refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
      have ne : y.id ≠ st'.id := by
        rw [id]
        rw [List.map_append] at nd
        exact fun eq => (List.nodup_append.mp nd).2.2 st.id (List.mem_map_of_mem mem) y.id (List.mem_map_of_mem hy)
          eq.symm
      have no : (y.id == st'.id) = false := by simpa using ne
      simp [no]
    have both : setL (xs ++ extra) st' = setL xs st' ++ setL extra st' := List.map_append
    rw [both, set, off, List.append_assoc, List.cons_append]
  have none_ : claimed extra = [] := List.flatMap_eq_nil_iff.mpr fun S hS => (alone S hS).1
  have perm : (gone ++ claimed (setL (xs ++ extra) st')).Perm (claimed xs ++ extra.map Strand.id) := by
    rw [setAll, split]
    simp only [claimed_append, claimed_cons, none_, List.append_nil]
    refine List.perm_iff_count.mpr fun a => ?_
    have eq := moved.count_eq a
    simp only [List.count_append] at eq ⊢
    omega
  have fromOld : ∀ y ∈ setL (xs ++ extra) st', y = st' ∨ y ∈ xs ∨ y ∈ extra := by
    intro y hy
    rcases mem_setL hy with ⟨eq, _⟩ | ⟨mem, _⟩
    · exact .inl eq
    · exact .inr (List.mem_append.mp mem)
  have distinct : (claimed xs ++ extra.map Strand.id).Nodup := by
    rw [List.map_append] at nd
    refine List.nodup_append.mpr ⟨h.once, (List.nodup_append.mp nd).2.1, fun a ha b hb eq => ?_⟩
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hb
    exact fresh S hS (eq ▸ ha)
  constructor
  · exact (List.nodup_append.mp (perm.nodup_iff.mpr distinct)).2.1
  · intro y hy open_ ne
    have before : y.id ∈ claimed xs ++ extra.map Strand.id := by
      rcases fromOld y hy with rfl | old | new
      · exact List.mem_append_left _ (by rw [id]; exact h.later st mem was (by rw [← id]; exact ne))
      · exact List.mem_append_left _ (h.later y old open_ ne)
      · exact List.mem_append_right _ (List.mem_map_of_mem new)
    rcases List.mem_append.mp (perm.mem_iff.mpr before) with g | c
    · exfalso
      rcases fromOld y hy with rfl | old | new
      · rw [ended _ g st (List.mem_append_left _ mem) id.symm] at was
        cases was
      · rw [ended _ g y (List.mem_append_left _ old) rfl] at open_
        cases open_
      · rw [ended _ g y (List.mem_append_right _ new) rfl] at open_
        cases open_
    · exact c
  · intro y hy ends
    rcases fromOld y hy with rfl | old | new
    · exact done ends
    · exact h.done y old ends
    · exact (alone y new).2.1
  · intro y hy open_
    rcases fromOld y hy with rfl | old | new
    · exact unfinished open_
    · exact h.unfinished y old open_
    · exact (alone y new).2.2.1
  · intro y hy none_
    rcases fromOld y hy with rfl | old | new
    · exact unbound none_
    · exact h.unbound y old none_
    · exact (alone y new).2.2.1
  · intro y hy i hi
    rcases fromOld y hy with rfl | old | new
    · rcases List.mem_append.mp (moved.mem_iff.mp (List.mem_append_right _ hi)) with k | e
      · rw [id]
        exact h.child st mem i k
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp e
        rw [id]
        exact child S hS
    · exact h.child y old i hi
    · rw [(alone y new).1] at hi
      cases hi
  · intro y hy open_ w hw
    rcases fromOld y hy with rfl | old | new
    · exact walk open_ w hw
    · exact h.walk y old open_ w hw
    · exact (alone y new).2.2.2 w hw
  · intro y hy open_ ne
    rcases fromOld y hy with rfl | old | new
    · exact walked open_ ne
    · exact h.walked y old open_ ne
    · exact begun y new
  · intro y hy open_ root fn began
    rcases fromOld y hy with rfl | old | new
    · exact h.entry st mem was (id.symm.trans root) fn (last fn open_ began)
    · exact h.entry y old open_ root fn began
    · obtain ⟨n, some_, eq⟩ := child y new
      exact absurd (List.append_eq_nil_iff.mp (eq.symm.trans root)).2 some_

omit [Code C P] [DecidableEq Ty] in
/-- One strand is replaced by one with the same strands to join, that has not
completed and keeps the result and the function it began with. -/
theorem Joins.keep {xs : List (Strand P)} {st st' : Strand P} (h : Joins R xs)
    (nd : (xs.map Strand.id).Nodup) (mem : st ∈ xs) (id : st'.id = st.id) (kids_ : (kids st').Perm (kids st))
    (was : st.completed = false) (open_ : st'.completed = false) (result : st'.result = st.result)
    (to : st'.resultTo = st.resultTo) (release : st'.resultRelease = st.resultRelease)
    (last : lastFn R.nodeOf st'.frames = lastFn R.nodeOf st.frames) (member : st'.member = st.member) :
    Joins R (setL xs st') := by
  have all := h.replace (extra := []) (gone := []) (st' := st') (by rw [List.append_nil]; exact nd) mem id
    (by simpa using kids_) (fun _ hi => by cases hi) (fun _ hS => by cases hS) (fun _ hS => by cases hS) was
    (fun c => by rw [open_] at c; cases c) (fun _ => by rw [result]; exact h.unfinished st mem was)
    (fun none_ => by rw [result]; exact h.unbound st mem (by rw [← to]; exact none_)) (fun _ hS => by cases hS)
    (fun _ w hw => by
      rw [to, last]
      exact h.walk st mem was w (by rw [← release]; exact hw))
    (fun _ hS => by cases hS) (fun _ ne none_ fn b began body declared => by
      rw [release, member]
      exact h.walked st mem was (by rw [← id]; exact ne) (by rw [← to]; exact none_) fn b
        (last.symm.trans began) body declared)
    (fun _ _ began => last.symm.trans began)
  rwa [List.append_nil] at all

/-! ## The strands each step leaves -/

section Steps
variable {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {accs : List Access} {eff e : List Effect}

omit [Code C P] in
/-- The last return of a strand: the root's ends the execution, and any
other's completes the strand, or leaves it to release a result no binding
receives. -/
theorem ret_last {r : List Owned} (h : applyControl env m1 st f [] (.ret r) accs eff = .next m₂ e) :
    f.children = [] ∧
    ((st.id = [] ∧ m₂.strands = m1.strands) ∨
      (∃ res : Option Held, m₂.strands = setL m1.strands { st with completed := true, frames := [], result := res } ∧
        (st.resultTo = none → res = none)) ∨
      ∃ walk, m₂.strands = setL m1.strands { st with
        frames := []
        resultRelease := none
        pending := [.release (discardedResultPlace f.act) walk, .drop f.act] }) := by
  have alone : f.children = [] := by
    cases hc : f.children with
    | nil => rfl
    | cons i is => simp [applyControl, hc] at h
  refine ⟨alone, ?_⟩
  simp only [applyControl, alone, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_true] at h
  split at h
  · rename_i root
    cases h
    exact .inl ⟨List.isEmpty_iff.mp root, Machine.emit_strands _ _ _⟩
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i hw; have same := lifecycleWrite_strands hw; cases h
       exact .inr (.inr ⟨_, by rw [setStrand_strands, same]⟩))
    | (cases h
       rw [setStrand_strands, Machine.lastReturn_strands]
       exact .inr (.inl ⟨_, rfl, fun none_ => by
         first | (simp; done) | (rename_i got; simp [none_] at got)⟩))

/-- A start appends the strand it starts. -/
theorem start_full {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)}
    (h : applyControl env m1 st f callers (.start entry args dest n walk) accs eff = .next m₂ e) :
    m₂.strands = setL (m1.strands ++
        [{ id := f.origin ++ [(m1.counts f.origin).started]
           frames := [{ point := entry, act := (f.origin ++ [(m1.counts f.origin).started], 0)
                        origin := f.origin ++ [(m1.counts f.origin).started] }]
           resultTo := dest, resultRelease := walk }])
      { st with frames := { f with point := n
                                   children := f.children ++ [f.origin ++ [(m1.counts f.origin).started]] } ::
        callers } := by
  simp only [applyControl] at h
  cases h
  (rw [setStrand_strands, Machine.emit_strands, setCounts_strands]) <;> rfl

/-- The joining step resumes the strand at the join's next point. -/
theorem joining_full {c : C} {m m₂ : Machine P} {s : StrandId} {ids : List StrandId} {next : P} {g : Frame P}
    {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    m₂.strands = setL m.strands
      { st with steps := st.steps + 1, mode := .run, frames := { g with point := next } :: rest } := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    split at h
    · rename_i m₄ h₄
      cases h
      rw [setStrand_strands]
      simp only [Machine.dropActivations, Machine.emit_strands, joinResults_strands _ _ _ h₄,
        reduceCells_strands _ _ _ _ h₃, Strand.goto, hfr, hc, hp]
    · cases h
  · cases h

/-- A step at an atomic statement keeps waiting, or takes effect. -/
theorem atomic_full {c : C} {m m₂ : Machine P} {s : StrandId} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} {g : Frame P} {rest : List (Frame P)}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next)
    (hfr : st.frames = g :: rest) (h : stepStrand c env m s = .next m₂ e) :
    (∃ seen', m₂.strands = setL m.strands
      { st with steps := st.steps + 1, mode := .atomic o hd seen' next }) ∨
    m₂.strands = setL m.strands
      { st with steps := st.steps + 1, mode := .run, holding := hd.held o, readOnly := hd.readOnly
                frames := { g with point := next } :: rest } := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  simp only [atomicStep] at h
  split at h
  · split at h
    · cases h
      exact .inl ⟨_, by simp only [setStrand_strands, Machine.emit_strands, hc, hp]; rfl⟩
    · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact .inr (by simp only [setStrand_strands, Machine.emit_strands, Strand.goto, hfr, hc, hp])
      · split at h
        · cases h
          exact .inl ⟨_, by simp only [setStrand_strands, hc, hp]; rfl⟩
        · cases h

end Steps

/-- The strands a step leaves keep what a run keeps of the strands to join. -/
theorem step_joins (starts : R.StartsWalkTheirTypeAt m) (reach : R.Reached m) (old : Joins R m.strands)
    {s : StrandId} {m₂ : Machine P} {e : List Effect} (hss : stepStrand R.code R.env m s = .next m₂ e) :
    Joins R m₂.strands := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have all := reached_inv1 reach.1 reach.2.2.1
  have nd := all.1.1
  have shape := all.1.2.2 st mem
  have same : ∀ {st' : Strand P}, m₂.strands = setL m.strands st' → st'.id = st.id → (kids st').Perm (kids st) →
      st'.completed = false → st'.result = st.result → st'.resultTo = st.resultTo →
      st'.resultRelease = st.resultRelease → lastFn R.nodeOf st'.frames = lastFn R.nodeOf st.frames →
      ∀ (_ : st'.member = st.member := by rfl), Joins R m₂.strands := by
    intro st' strands id k open_ result to release last member
    rw [strands]
    exact old.keep nd mem id k hcomp open_ result to release last member
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        exact same (st' := { st with steps := st.steps + 1, pending := pend ++ rest })
          (by rw [setStrand_strands, release_strands hr]) rfl (.refl _) hcomp rfl rfl rfl rfl
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        exact same (st' := { st with steps := st.steps + 1, pending := pend ++ rest })
          (by rw [setStrand_strands, endOfLife_strands hr]) rfl (.refl _) hcomp rfl rfl rfl rfl
    | drop act =>
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        rw [setStrand_strands, Machine.dropActivation_strands, Machine.emit_strands]
        have next := old.replace (extra := []) (gone := [])
          (st' := { st with steps := st.steps + 1, pending := rest
                            completed := st.completed || (st.frames.isEmpty && rest.isEmpty) })
          (by rw [List.append_nil]; exact nd) mem rfl (by rw [List.map_nil, List.append_nil]; exact .refl _)
          (fun _ hi => by cases hi) (fun _ hS => by cases hS) (fun _ hS => by cases hS) hcomp
          (fun c => by
            have c : (st.completed || (st.frames.isEmpty && rest.isEmpty)) = true := c
            rw [hcomp, Bool.false_or, Bool.and_eq_true] at c
            exact List.isEmpty_iff.mp c.2)
          (fun _ => old.unfinished st mem hcomp) (old.unbound st mem) (fun _ hS => by cases hS)
          (fun _ w hw => old.walk st mem hcomp w hw)
          (fun _ hS => by cases hS) (fun _ ne => old.walked st mem hcomp ne) (fun _ _ began => began)
        rwa [List.append_nil] at next
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have running : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl, hss⟩
          obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
          have k0 : kids st = f.children ++ callers.flatMap (·.children) := by
            simp [kids, awaited, hmode, hfr]
          have moved : ∀ n k, R.nodeOf n = some (fn, k) →
              lastFn R.nodeOf ({ f with point := n } :: callers) = lastFn R.nodeOf st.frames := by
            intro n k hn
            rw [hfr]
            exact lastFn_head (fst_eq hn rf.point)
          have go : ∀ (n : P) (k : Nat) (st' : Strand P), R.nodeOf n = some (fn, k) →
              m₂.strands = setL m.strands st' → st'.id = st.id → st'.mode = st.mode →
              st'.frames = { f with point := n } :: callers → st'.completed = false → st'.result = st.result →
              st'.resultTo = st.resultTo → st'.resultRelease = st.resultRelease →
              ∀ (_ : st'.member = st.member := by rfl), Joins R m₂.strands := by
            intro n k st' hn strands id mode frames open_ result to release member
            refine same strands id (by rw [k0]; simp [kids, awaited, mode, hmode, frames]) open_ result to release ?_ member
            rw [frames]
            exact moved n k hn
          cases ctl with
          | goto n =>
            have h2 := goto_strands hss
            rw [hM1s] at h2
            obtain ⟨_, k, hn, _⟩ := rf.edge
            exact go n k _ hn h2 rfl rfl rfl hcomp rfl rfl rfl
          | scopeExit es rs n =>
            obtain ⟨ps, h2⟩ := scopeExit_strands hss
            rw [hM1s] at h2
            obtain ⟨_, k, hn, _⟩ := rf.edge
            exact go n k _ hn h2 rfl rfl rfl hcomp rfl rfl rfl
          | call entry args dests resume =>
            have h2 := call_strands hss
            rw [hM1s] at h2
            obtain ⟨_, _, k, hn, _⟩ := rf.edge
            refine same h2 rfl (by rw [k0]; simp [kids, awaited, hmode]) hcomp rfl rfl rfl ?_
            exact (lastFn_cons_cons R.nodeOf _ _ _).trans (moved resume k hn)
          | ret r =>
            cases callers with
            | nil =>
              obtain ⟨alone, cases_⟩ := ret_last hss
              have none_ : kids st = [] := by rw [k0, alone]; rfl
              rcases cases_ with ⟨_, h2⟩ | ⟨out, h2, unbound⟩ | ⟨walk, h2⟩
              · rw [h2, hM1s]
                exact old
              · rw [hM1s] at h2
                rw [h2]
                have next := old.replace (extra := []) (gone := [])
                  (st' := { st with steps := st.steps + 1, completed := true, frames := [], result := out })
                  (by rw [List.append_nil]; exact nd) mem rfl
                  (by rw [none_]; simp [kids, awaited, hmode])
                  (fun _ hi => by cases hi) (fun _ hS => by cases hS) (fun _ hS => by cases hS) hcomp
                  (fun _ => hp) (fun c => by cases c) unbound (fun _ hS => by cases hS) (fun c => by cases c)
                  (fun _ hS => by cases hS) (fun c => by cases c) (fun _ c => by cases c)
                rwa [List.append_nil] at next
              · rw [hM1s] at h2
                rw [h2]
                have next := old.replace (extra := []) (gone := [])
                  (st' := { st with steps := st.steps + 1, frames := [], resultRelease := none
                                    pending := [.release (discardedResultPlace f.act) walk, .drop f.act] })
                  (by rw [List.append_nil]; exact nd) mem rfl
                  (by rw [none_]; simp [kids, awaited, hmode])
                  (fun _ hi => by cases hi) (fun _ hS => by cases hS) (fun _ hS => by cases hS) hcomp
                  (fun c => by
                    have c : st.completed = true := c
                    rw [hcomp] at c
                    cases c)
                  (fun _ => old.unfinished st mem hcomp) (old.unbound st mem) (fun _ hS => by cases hS)
                  (fun _ w hw => by cases hw)
                  (fun _ hS => by cases hS) (fun _ _ _ fn _ began => nomatch (show (none : Option Nat) = some fn from began))
                  (fun fn _ began => nomatch (show (none : Option Nat) = some fn from began))
                rwa [List.append_nil] at next
            | cons g rest =>
              have alone : f.children = [] := by
                cases hc : f.children with
                | nil => rfl
                | cons i is => simp [applyControl, hc] at hss
              obtain ⟨y, wrote, eq, _⟩ := applyControl_ret_cons hss
              have h2 := congrArg Machine.strands eq
              rw [setStrand_strands, writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands,
                hM1s] at h2
              refine same h2 rfl (by rw [k0, alone]; simp [kids, awaited, hmode]) hcomp rfl rfl rfl ?_
              show lastFn R.nodeOf (g :: rest) = _
              rw [hfr, lastFn_cons_cons]
          | create kind w v dest n =>
            have h2 := ctlCreate_strands hss
            rw [hM1s] at h2
            obtain ⟨_, k, hn, _⟩ := rf.edge
            exact go n k _ hn h2 rfl rfl rfl hcomp rfl rfl rfl
          | start entry args dest n walk =>
            have h2 := start_full hss
            rw [hM1s, hM1c] at h2
            obtain ⟨_, ⟨f', _, _, _, hentry⟩, k, hn, _⟩ := rf.edge
            obtain ⟨w, origin⟩ : st.id <+: f.origin := by
              rw [StepWalk.found_id hs]
              exact ((reach.2.2.1.everyone s st hs).ran f (by rw [hfr]; exact List.mem_cons_self)).under
            have fresh : ∀ y ∈ m.strands, y.id ≠ f.origin ++ [(m.counts f.origin).started] := fun y hy =>
              id_ne_started reach hy f.origin
            obtain ⟨actual, entered, agrees⟩ := starts s st f store evs _ running res
            have same := NodeMap.entryFunction_source hentry entered
            subst actual
            rw [h2]
            refine old.replace (gone := []) (st' := _) ?_ mem rfl ?_ (fun _ hi => by cases hi) ?_ ?_ hcomp
              (fun c => by
                have c : st.completed = true := c
                rw [hcomp] at c
                cases c)
              (fun _ => old.unfinished st mem hcomp) (old.unbound st mem) ?_ ?_ ?_ ?_ ?_
            · rw [List.map_append]
              refine List.nodup_append.mpr ⟨nd, by simp, fun a ha b hb eq => ?_⟩
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
              exact fresh y hy (eq.trans (List.mem_singleton.mp hb))
            · rw [k0]
              refine List.perm_iff_count.mpr fun a => ?_
              simp only [kids, awaited, hmode, List.nil_append, List.flatMap_cons, List.count_append, List.map_cons,
                List.map_nil]
              omega
            · intro S hS mem'
              rw [List.mem_singleton.mp hS] at mem'
              obtain ⟨y, hy, eq⟩ := claimed_strand reach mem'
              exact fresh y hy eq
            · intro S hS
              rw [List.mem_singleton.mp hS]
              refine ⟨rfl, rfl, rfl, fun w hw => ?_⟩
              have hw : walk = some w := hw
              have agrees : walk = startResultWalk R.tc R.prog[f']? dest.isSome := agrees
              rw [hw] at agrees
              unfold startResultWalk at agrees
              cases dest with
              | some d => simp at agrees
              | none =>
                cases hb : R.prog[f']? with
                | none => simp [hb] at agrees
                | some cb =>
                  cases ht : cb.results with
                  | nil => simp [hb, ht] at agrees
                  | cons t ts =>
                    cases ts with
                    | cons _ _ =>
                      have few := rf.startOne _ _ _ _ _ rfl f' cb hentry hb
                      simp [ht] at few
                    | nil =>
                      simp [hb, ht] at agrees
                      exact ⟨rfl, f', cb, t, lastFn_single hentry, hb, ht, agrees⟩
            · intro S hS
              rw [List.mem_singleton.mp hS]
              exact ⟨w ++ [(m.counts f.origin).started], by simp, by rw [← origin, List.append_assoc]⟩
            · intro _ w hw
              have last : lastFn R.nodeOf ({ f with point := n, children := f.children ++
                  [f.origin ++ [(m.counts f.origin).started]] } :: callers) = lastFn R.nodeOf st.frames := by
                rw [hfr]
                exact lastFn_head (fst_eq hn rf.point)
              have before := old.walk st mem hcomp w hw
              rw [← last] at before
              exact before
            · intro S hS
              rw [List.mem_singleton.mp hS]
              intro to fn₀ b₀ began body declared
              have to : dest = none := to
              have agrees : walk = startResultWalk R.tc R.prog[f']? dest.isSome := agrees
              obtain rfl : f' = fn₀ := Option.some.inj ((lastFn_single hentry).symm.trans began)
              rw [to, body] at agrees
              obtain ⟨t, ts, eq⟩ := List.exists_cons_of_ne_nil declared
              exact ⟨rfl, releaseWalk R.tc t, agrees.trans (by simp [startResultWalk, eq])⟩
            · intro _ ne to fn₀ b₀ began
              refine old.walked st mem hcomp ne to fn₀ b₀ (Eq.trans ?_ began)
              rw [hfr]
              exact (lastFn_head (fst_eq hn rf.point)).symm
            · intro fn₀ _ began
              rw [hfr]
              exact (lastFn_head (fst_eq hn rf.point)).symm.trans began
          | join n =>
            have h2 := join_strands hss
            rw [hM1s] at h2
            refine same h2 rfl (by rw [k0]; simp [kids, awaited]) hcomp rfl rfl rfl ?_
            rw [hfr]
            exact lastFn_head rfl
          | joinOne dest n =>
            obtain ⟨i, y, hi, _, _, h2⟩ := joinOne_strands hss
            rw [hM1s] at h2
            refine same h2 rfl ?_ hcomp rfl rfl rfl ?_
            · have once : f.children.Nodup := by
                have sub : f.children.Sublist (claimed m.strands) :=
                  (by rw [k0]; exact List.sublist_append_left _ _ : f.children.Sublist (kids st)).trans
                    (List.sublist_flatten_of_mem (List.mem_map_of_mem mem))
                exact sub.nodup old.once
              rw [k0]
              have one : ([i] ++ f.children.filter (· != i)).Perm f.children := by
                rw [← once.erase_eq_filter i]
                exact (List.perm_cons_erase hi).symm
              have := one.append_right (callers.flatMap (·.children))
              simpa [kids, awaited] using this
            · rw [hfr]
              exact lastFn_head rfl
          | share o dest n =>
            have h2 := ctlShare_strands hss
            rw [hM1s] at h2
            obtain ⟨_, k, hn, _⟩ := rf.edge
            exact go n k _ hn h2 rfl rfl rfl hcomp rfl rfl rfl
          | close handle dest n =>
            obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
            rw [hM1s] at h2
            obtain ⟨_, k, hn, _⟩ := rf.edge
            exact go n k _ hn h2 rfl rfl rfl hcomp rfl rfl rfl
          | atomicBegin o hd n =>
            obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
            rw [hM1s] at h2
            refine same h2 rfl (by rw [k0]; simp [kids, awaited]) hcomp rfl rfl rfl ?_
            rw [hfr]
          | atomicEnd n =>
            obtain ⟨_, h2⟩ := ctlAtomicEnd_strands hss
            rw [hM1s] at h2
            obtain ⟨⟨k, hn, _⟩, _⟩ := rf.edge
            exact go n k _ hn h2 rfl rfl rfl hcomp rfl rfl rfl
          | input dest n =>
            have h2 := ctlInput_strands hss
            rw [hM1s] at h2
            obtain ⟨_, k, hn, _⟩ := rf.edge
            exact go n k _ hn h2 rfl rfl rfl hcomp rfl rfl rfl
          | host name args waits dest writes n =>
            obtain ⟨mode, h2, kind⟩ := ctlHost_strands hss
            rw [hM1s] at h2
            obtain ⟨_, k, hn, _⟩ := rf.edge
            have none_ : awaited mode = [] := by
              rcases kind with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq] <;> simp [awaited, hmode]
            refine same h2 rfl (by rw [k0]; simp [kids, none_]) hcomp rfl rfl rfl ?_
            exact moved n k hn
          | endExecution =>
            rw [ctlEnd_strands hss, hM1s]
            exact old
          | tail entry args rel =>
            have h2 := tail_strands hss
            rw [hM1s] at h2
            have entered : R.nodeOf entry = some (fn, 0) := rf.edge.2
            refine same h2 rfl (by rw [k0, tail_joined hss]; simp [kids, awaited, hmode]) hcomp rfl rfl rfl ?_
            rw [hfr]
            exact lastFn_head (fst_eq entered rf.point)
          | overlap => exact False.elim rf.edge
    · have h2 := joining_full hend hs hcomp hexh hp hmode hfr hss
      have ready := joining_done hend hs hcomp hexh hp hmode hss
      obtain ⟨fn, j, b, node, hg, hb, hnd, ⟨k, hn, _⟩, _, _⟩ := hjoin
      rw [h2]
      have last : lastFn R.nodeOf ({ g with point := next } :: rest) = lastFn R.nodeOf st.frames := by
        rw [hfr]
        exact lastFn_head (fst_eq hn hg)
      have next_ := old.replace (extra := []) (gone := ids)
        (st' := { st with steps := st.steps + 1, mode := .run, frames := { g with point := next } :: rest })
        (by rw [List.append_nil]; exact nd) mem rfl
        (by simp [kids, awaited, hmode, hfr])
        (fun i hi y hy eq => by
          rw [List.append_nil] at hy
          have found : m.strand? i = some y := by
            rw [← eq]
            exact strand?_of_nodup nd hy
          have no := List.find?_eq_none.mp ready i hi
          simpa [found] using no)
        (fun _ hS => by cases hS) (fun _ hS => by cases hS) hcomp
        (fun _ => hp) (fun _ => old.unfinished st mem hcomp) (old.unbound st mem) (fun _ hS => by cases hS)
        (fun _ w hw => by
          have before := old.walk st mem hcomp w hw
          rw [← last] at before
          exact before)
        (fun _ hS => by cases hS)
        (fun _ ne to fn₀ b₀ began => old.walked st mem hcomp ne to fn₀ b₀ (last.symm.trans began))
        (fun _ _ began => last.symm.trans began)
      rwa [List.append_nil] at next_
    · rcases atomic_full hend hs hcomp hexh hp hmode hfr hss with ⟨seen', h2⟩ | h2
      · exact same h2 rfl (by simp [kids, awaited, hmode]) hcomp rfl rfl rfl rfl
      · obtain ⟨fn, j, b, node, hg, hb, hnd, ⟨k, hn, _⟩, _⟩ := hwait
        refine same h2 rfl (by simp [kids, awaited, hmode, hfr]) hcomp rfl rfl rfl ?_
        rw [hfr]
        exact lastFn_head (fst_eq hn hg)
    · exact same (resumed_strands hend hs hcomp hexh hp hfr hmode hss) rfl (by simp [kids, awaited, hmode]) hcomp
        rfl rfl rfl rfl

/-- Every machine a realized run reaches keeps what `Joins` says. -/
theorem joins_before (starts : ∀ u, R.PassesThrough m u → R.StartsWalkTheirTypeAt u)
    (reach : R.Reached m) : Joins R m.strands := by
  refine reach.invariant (fun x => R.Passes x m → Joins R x.strands) ?_ ?_ (.refl _)
  · intro _
    have point : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
    constructor <;> simp [Machine.start, Machine.startAt, claimed, kids, awaited, lastFn, NodeMap.functionAt, point]
  · intro m₁ m₂ src here _ old step rest
    have path : R.Passes m₁ m := .step _ _ _ src step rest
    have old := old path
    cases here.2.2.1.steps step with
    | shift sh =>
      have all := reached_inv1 here.1 here.2.2.1
      obtain ⟨_, _, _, point, _⟩ := here.2.2.1.idles.node _ sh.waits
      rw [sh.strands]
      exact old.keep all.1.1 (List.mem_of_find?_eq_some sh.found) rfl
        (by simp [kids, awaited, sh.mode, sh.frames, SeqRun.shiftedTo]) sh.going sh.going rfl rfl rfl
        (by rw [sh.frames]; exact lastFn_head (fst_eq (sh.node.trans point) point)) rfl
    | honest step => ?_
    cases src with
    | strand s =>
      have taken : stepBy R.code R.env m₁ s = some m₂ := step
      obtain ⟨u, e, hu⟩ := stepBy_next taken
      have eq : m₂ = commit u e := by
        have next := taken
        unfold stepBy at next
        simp only [hu] at next
        split at next
        · exact (Option.some.inj next).symm
        · cases next
      rw [eq]
      have next : Joins R u.strands := step_joins (starts m₁ ⟨here.2.2.1, path⟩) here old hu
      exact next
    | host s =>
      obtain ⟨st, k, dest, writes, next, _, _, mem, _, open_, mode, same⟩ := HostCalls.produced_strands step
      rw [same]
      exact old.keep
        (st' := { st with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) })
        (reached_inv1 here.1 here.2.2.1).1.1 mem rfl (by simp [kids, awaited, mode]) open_ open_ rfl rfl rfl rfl rfl
    | terminate =>
      obtain ⟨_, _, _, hs, _⟩ := stepAt_terminate step
      rw [hs]
      exact old

theorem reached_joins (starts : R.StartsWalkTheirType) (reach : R.Reached m) : Joins R m.strands :=
  joins_before (fun u _ => starts u) reach

/-! ## A machine whose root has nothing left to join -/

omit [Code C P] [DecidableEq Ty] in
/-- Where the root has nothing left to join, every other strand has completed:
one that has not is waited for by a strand that has not completed either, and
so on up to the root. -/
theorem rest_done {xs : List (Strand P)} (h : Joins R xs)
    (root : ∀ y ∈ xs, y.id = [] → kids y = []) (idle : ∀ y ∈ xs, y.completed = true → kids y = []) :
    ∀ y ∈ xs, y.id ≠ [] → y.completed = true := by
  have climb : ∀ (n : Nat), ∀ y ∈ xs, y.id.length ≤ n → y.id ≠ [] → y.completed = true := by
    intro n
    induction n with
    | zero => exact fun y _ len ne => absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp len)) ne
    | succ n ih =>
      intro y hy len ne
      cases open_ : y.completed with
      | true => rfl
      | false =>
        obtain ⟨x, hx, mem⟩ := List.mem_flatMap.mp (h.later y hy open_ ne)
        obtain ⟨w, some_, eq⟩ := h.child x hx _ mem
        have none_ : kids x = [] := by
          by_cases top : x.id = []
          · exact root x hx top
          · refine idle x hx (ih x hx ?_ top)
            have := congrArg List.length eq
            rw [List.length_append] at this
            have := List.length_pos_iff.mpr some_
            omega
        rw [none_] at mem
        cases mem
  exact fun y hy ne => climb _ y hy (Nat.le_refl _) ne

end StrandJoins
end Kernel
