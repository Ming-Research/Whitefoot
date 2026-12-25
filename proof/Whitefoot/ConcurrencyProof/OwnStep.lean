import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.OwnProofs.Common

/-! # A step on the stepping strand's own record, and distinct strand ids

Two facts of part L1's machine that part L8's arrivals read
(`ReadyArrivalsProof.lean`): a step of strand `s` leaves `s`'s record as it
was or advances it, one more step counted and no frame where it had none
(`ownStep`); and the strands of a machine an execution reaches have distinct
ids (`strandIds_nodup`), the first conjunct of `ReachableWellFormed`. Both
come from one instance of the walk over every kind of step (`StepWalk`), whose
relation `Kept` also carries the frame relation of `FrameStep.lean`, from
which a started strand's id is fresh: the ids a machine's strands have are
reserved by its counts, and a start's is not.

It also holds what the operations of a step do for every walk: the work the end of
a handle, a completed statement and a close queue, and the strands each
operation leaves.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace OwnStep

open FrameStep

variable {P : Type}

/-! ## The work an operation of a step queues -/

/-- The ends of handles leave only ends of life to do. -/
theorem endHandle_ends {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : endHandle m s o r = .ok (n, ps)) : ∀ q ∈ ps, ∃ o r, q = .endOfLife o r := by
  unfold endHandle at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
        intro q hq
        exact ⟨_, _, List.mem_singleton.mp hq⟩
      · cases h
        intro q hq
        cases hq

theorem complete_ends {s : StrandId} : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m s os = .ok (n, ps) → ∀ q ∈ ps, ∃ o r, q = .endOfLife o r
  | [], m, n, ps, h => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    intro q hq
    cases hq
  | o :: os, m, n, ps, h => by
    rw [completeStatement] at h
    split at h
    · cases h
    · rename_i first
      split at h
      · cases h
      · rename_i rest
        cases h
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact endHandle_ends first q hq
        · exact complete_ends rest q hq

theorem close_ends {m n : Machine P} {s : StrandId} {hs : List ObjId} {p d : Place} {ps : List Pending}
    (h : Kernel.close m s hs p d = .ok (n, ps)) : ∀ q ∈ ps, ∃ o r, q = .endOfLife o r := by
  simp only [Kernel.close] at h
  split at h
  · exact endHandle_ends h
  all_goals cases h

/-- An object's root names the object. -/
theorem root_identity {k k' : ObjKind} {o o' : ObjId} (h : k.root o = k'.root o') : o = o' := by
  cases k <;> cases k' <;> simp [ObjKind.root] at h <;> exact h

/-! ## The strands each operation of a step leaves -/

theorem share_strands {m n : Machine P} {y : StrandId} {hs : List ObjId} {o : ObjId} {p : Place}
    (ok : Kernel.share m y hs o p = .ok n) : n.strands = m.strands := by
  simp only [Kernel.share] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (rw [lifecycleWrite_strands ok, Machine.emit_strands] <;> rfl)

theorem begin_strands {m n : Machine P} {y : StrandId} {o : ObjId} (ok : beginStatement m y o = .ok n) :
    n.strands = m.strands := by
  simp only [beginStatement] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; rw [Machine.emit_strands] <;> rfl)

theorem close_strands {m n : Machine P} {y : StrandId} {hs : List ObjId} {h d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs h d = .ok (n, ps)) : n.strands = m.strands := by
  simp only [Kernel.close] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (rw [endHandle_strands ok, Machine.emit_strands] <;> rfl)

theorem complete_strands {y : StrandId} (os : List ObjId) :
    ∀ {m n : Machine P} {ps : List Pending}, completeStatement m y os = .ok (n, ps) → n.strands = m.strands := by
  induction os with
  | nil =>
    intro m n ps ok
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.1]
  | cons o os ih =>
    intro m n ps ok
    cases h1 : endHandle (m.emit y [.atomicEnd o]) y o none with
    | error e => simp [completeStatement, h1] at ok
    | ok r1 =>
      obtain ⟨m1, p⟩ := r1
      cases h2 : completeStatement m1 y os with
      | error e => simp [completeStatement, h1, h2] at ok
      | ok r2 =>
        obtain ⟨m2, q⟩ := r2
        simp only [completeStatement, h1, h2, Except.ok.injEq, Prod.mk.injEq] at ok
        rw [← ok.1, ih h2, endHandle_strands h1, Machine.emit_strands]

theorem reduceCell_strands {m n : Machine P} {y : StrandId} {r : StrandReach} {acts : List ActId}
    {i : Nat} {cl : Cell} (ok : reduceCell m y r acts i cl = .ok n) : n.strands = m.strands := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (rw [lifecycleWrite_strands ok, Machine.emit_strands])
    | (cases ok; exact Machine.emit_strands _ _ _)

theorem reduceCells_strands {y : StrandId} {r : StrandReach} {acts : List ActId} (cells : List Cell) :
    ∀ {m n : Machine P} {i : Nat}, reduceCells m y r acts i cells = .ok n → n.strands = m.strands := by
  induction cells with
  | nil =>
    intro m n i ok
    simp only [reduceCells, Except.ok.injEq] at ok
    rw [ok]
  | cons cl cs ih =>
    intro m n i ok
    cases h1 : reduceCell m y r acts i cl with
    | error e => simp [reduceCells, h1] at ok
    | ok m1 =>
      simp only [reduceCells, h1] at ok
      rw [ih ok, reduceCell_strands h1]

theorem joinResults_strands {y : StrandId} {r : StrandReach} (ids : List StrandId) :
    ∀ {m n : Machine P}, joinResults m y r ids = .ok n → n.strands = m.strands := by
  induction ids with
  | nil =>
    intro m n ok
    simp only [joinResults, Except.ok.injEq] at ok
    rw [ok]
  | cons i is ih =>
    intro m n ok
    simp only [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact ih ok
      | (rename_i hw; rw [ih ok, lifecycleWrite_strands hw])

theorem setCounts_strands (m : Machine P) (o : StrandId) (k : Counts) :
    (m.setCounts o k).strands = m.strands := rfl

/-- The first member an overlap site starts is one more strand, whose id is
its origin's next child. -/
theorem startNext_strands (m : Machine P) (y o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entry : P) (args : List (String × Held)) :
    ∃ z : Strand P, (startNext m y o site cells r k entry args).strands = m.strands ++ [z] ∧
      z.id = o ++ [(m.counts o).started] := by
  unfold startNext
  rw [Machine.emit_strands]
  exact ⟨_, rfl, rfl⟩

/-- Setting a strand's record keeps the strands' ids. -/
theorem replaced_ids (st : Strand P) : ∀ (l : List (Strand P)),
    (l.map fun x => if x.id == st.id then st else x).map (·.id) = l.map (·.id)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, replaced_ids st xs, List.cons.injEq, and_true]
    split
    · rename_i h
      exact (beq_iff_eq.mp h).symm
    · rfl

theorem setStrand_ids (m : Machine P) (st : Strand P) :
    (m.setStrand st).strands.map (·.id) = m.strands.map (·.id) :=
  replaced_ids st m.strands

/-- A strand an origin starts next has an id no strand of the machine has. -/
theorem fresh_child {m : Machine P} (inv : Inv m) (o : StrandId) :
    ∀ y ∈ m.strands, y.id ≠ o ++ [(m.counts o).started] := by
  intro y hy e
  have lt := inv.ids y hy o (m.counts o).started (by rw [e]; exact List.prefix_refl _)
  exact Nat.lt_irrefl _ lt

/-- Two strands of `l` with one id are one, where the ids are distinct. -/
theorem sameId {L : List (Strand P)} (nd : (L.map (·.id)).Nodup) {a b : Strand P} (ha : a ∈ L)
    (hb : b ∈ L) (e : a.id = b.id) : a = b := by
  induction L with
  | nil => cases ha
  | cons c L ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have notIn : ∀ t ∈ L, t.id ≠ c.id := fun t ht he => nd.1 (List.mem_map.mpr ⟨t, ht, he⟩)
    rcases List.mem_cons.mp ha with h1 | ha' <;> rcases List.mem_cons.mp hb with h2 | hb'
    · rw [h1, h2]
    · subst h1
      exact absurd e.symm (notIn b hb')
    · subst h2
      exact absurd e (notIn a ha')
    · exact ih nd.2 ha' hb'

/-- The strand of `l` an id finds is the one that has it, where the ids are
distinct. -/
theorem find?_of_nodup : ∀ {l : List (Strand P)} {y : Strand P}, (l.map (·.id)).Nodup → y ∈ l →
    l.find? (·.id == y.id) = some y
  | [], _, _, hy => by cases hy
  | z :: zs, y, nd, hy => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hy with rfl | hm
    · simp
    · have ne : (z.id == y.id) = false := by
        cases h : (z.id == y.id) with
        | false => rfl
        | true =>
          exact absurd (by rw [beq_iff_eq.mp h]; exact List.mem_map_of_mem hm) nd.1
      simp only [List.find?_cons, ne]
      exact find?_of_nodup nd.2 hm

/-! ## The relation the walk carries -/

/-- What a step of strand `s` from `a` keeps in the machine `m` it has built
so far: the frame relation, distinct strand ids, and a record of `s` that is
the one at `a` or advances it. -/
structure Kept (s : StrandId) (a m : Machine P) : Prop where
  rel : FrameStep.Rel s a m
  ids : (m.strands.map (·.id)).Nodup
  own : ∀ x, a.strand? s = some x → ∃ y, m.strand? s = some y ∧ (y = x ∨ Advances x y)

variable {s : StrandId} {a m n : Machine P} {x st : Strand P}

theorem Kept.keep (h : Kept s a m) (r : FrameStep.Rel s a n) (e : n.strands = m.strands) : Kept s a n where
  rel := r
  ids := by rw [e]; exact h.ids
  own := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h.own x hx
    refine ⟨y, ?_, hxy⟩
    show n.strands.find? (·.id == s) = some y
    rw [e]
    exact hy

theorem Kept.append (h : Kept s a m) (r : FrameStep.Rel s a n) {z : Strand P} (e : n.strands = m.strands ++ [z])
    (fresh : ∀ y ∈ m.strands, y.id ≠ z.id) : Kept s a n where
  rel := r
  ids := by
    rw [e, List.map_append]
    refine List.nodup_append.mpr ⟨h.ids, by simp [List.nodup_cons], ?_⟩
    intro u hu v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    have hv' : v = z.id := by simpa using hv
    rw [hv']
    exact fresh y hy
  own := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h.own x hx
    refine ⟨y, ?_, hxy⟩
    show n.strands.find? (·.id == s) = some y
    rw [e]
    exact find?_append_some (show m.strands.find? (·.id == s) = some y from hy)

theorem Kept.set (h : Kept s a m) (r : FrameStep.Rel s a (m.setStrand st)) (hx : a.strand? s = some x)
    (hid : st.id = s) (adv : Advances x st) : Kept s a (m.setStrand st) where
  rel := r
  ids := by rw [setStrand_ids]; exact h.ids
  own := fun x' hx' => by
    have e : x = x' := Option.some.inj (hx.symm.trans hx')
    obtain ⟨y, hy, _⟩ := h.own x hx
    exact ⟨st, strand?_setStrand_self m hid hy, .inr (e ▸ adv)⟩

theorem Kept.launch {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x) (y : StrandId)
    (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Kept s a m →
      Kept s a (startMembers m y o site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    refine Kept.launch ho hx y site cells r rest _ (k + 1) ?_
    obtain ⟨z, e, hz⟩ := startNext_strands m y o site cells r k entry args
    exact h.append (h.rel.memberNext ho hx y site cells r k entry args) e
      (by rw [hz]; exact fresh_child h.rel.now o)

/-! ## The walk -/

theorem keptWalk {C : Type} [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Kept (P := P) s) where
  pending := by
    intro a n x st p es h hs ok hid hp hfr hsteps hm same
    have r := (frameWalk c env s).pending h.rel hs ok hid hp hfr hsteps hm same
    cases p with
    | release q w =>
      cases hr : Kernel.release w a st.id q with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact (h.keep (h.rel.release hr) (release_strands hr)).set r hs hid (.of_frames hsteps hfr)
    | endOfLife o rcv =>
      cases hr : endOfLife a st.id o rcv with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact (h.keep (h.rel.life hr) (endOfLife_strands hr)).set r hs hid (.of_frames hsteps hfr)
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        exact (h.keep ((h.rel.emit _ _).drop act) (Machine.emit_strands _ _ _)).set r hs hid
          (.of_frames hsteps hfr)
  row := fun h ok src => h.keep ((frameWalk c env s).row h.rel ok src)
    (by rw [Machine.noteClaims_strands, Machine.emit_strands])
  set := fun h hs hid _ fr _ adv _ _ => h.set (h.rel.set hs hid fr) hs hid adv
  emit := fun h q still => h.keep ((frameWalk c env s).emit h.rel q still) (Machine.emit_strands _ _ _)
  ended := fun h => h.keep ((frameWalk c env s).ended h.rel) rfl
  drop := fun h owed => h.keep ((frameWalk c env s).drop h.rel owed) rfl
  write := fun h ok own => h.keep ((frameWalk c env s).write h.rel ok own) (lifecycleWrite_strands ok)
  counts := fun h ho ha hs hc => h.keep ((frameWalk c env s).counts h.rel ho ha hs hc) rfl
  call := fun h ho hx => h.keep ((frameWalk c env s).call h.rel ho hx)
    (by rw [setCounts_strands, Machine.emit_strands] <;> rfl)
  start := by
    intro a m y o entry args dest walk h ho hx source
    refine h.append
      (z := { id := o ++ [(m.counts o).started],
              frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                           origin := o ++ [(m.counts o).started] }],
              resultTo := dest, resultRelease := walk })
      ((frameWalk c env s).start h.rel ho hx source) ?_ (fresh_child h.rel.now o)
    rw [Machine.emit_strands, setCounts_strands] <;> rfl
  launch := fun h ho hx => Kept.launch ho hx _ _ _ _ _ _ _ h
  inOrder := fun h ho hx => h.keep ((frameWalk c env s).inOrder h.rel ho hx) (inOrderMembers_strands _ _ _ _ _)
  create := fun h ho ok source own first => h.keep ((frameWalk c env s).create h.rel ho ok source own first)
    (by rw [setCounts_strands, create_strands ok])
  share := fun h ok own => h.keep ((frameWalk c env s).share h.rel ok own) (share_strands ok)
  close := fun h ok hs hid hp fr adv hm same own reach take =>
    (h.keep (h.rel.close ok) (close_strands ok)).set
      ((frameWalk c env s).close h.rel ok hs hid hp fr adv hm same own reach take)
      hs hid adv
  begin := fun h ok => h.keep ((frameWalk c env s).begin h.rel ok) (begin_strands ok)
  complete := fun h ok hs hid hp fr adv hm same take =>
    (h.keep (FrameStep.Rel.complete h.rel ok) (complete_strands _ ok)).set
      ((frameWalk c env s).complete h.rel ok hs hid hp fr adv hm same take) hs hid adv
  reduce := fun h ok own => h.keep ((frameWalk c env s).reduce h.rel ok own) (reduceCells_strands _ ok)
  results := fun h ok own => h.keep ((frameWalk c env s).results h.rel ok own) (joinResults_strands _ ok)
  commit := fun h => h.keep ((frameWalk c env s).commit h.rel) rfl

/-! ## The host's steps -/

/-- A step of the host, a production or a termination, keeps the strands'
ids: a production sets the record of the strand whose call it concerns. -/
theorem host_ids {C : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource}
    (hsrc : ∀ t, src ≠ .strand t) (step : stepAt c env m src = some m') :
    m'.strands.map (·.id) = m.strands.map (·.id) := by
  cases src with
  | strand t => exact absurd rfl (hsrc t)
  | host t =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i b made
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok u =>
      change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
      cases made
      cases step
      show ((u.markHost m.trace.size).setStrand _).strands.map (·.id) = _
      rw [setStrand_ids]
      show u.strands.map (·.id) = _
      rw [writePairs_strands hpairs, Machine.emit_strands]
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    rfl

end OwnStep

/-- A join of strands whose results no name receives changes nothing. -/
theorem joinResults_unbound {P : Type} {m : Machine P} {r : StrandReach} {y : StrandId} : ∀ {ids : List StrandId},
    (∀ z ∈ ids, ∀ st, m.strand? z = some st → st.resultTo = none) → joinResults m y r ids = .ok m
  | [], _ => rfl
  | z :: ids, unread => by
    have rest := joinResults_unbound (r := r) (y := y) (ids := ids) fun i hi => unread i (List.mem_cons_of_mem _ hi)
    rw [joinResults]
    cases look : m.strand? z with
    | none => exact rest
    | some x =>
      simp only [unread z List.mem_cons_self x look]
      exact rest

open FrameStep OwnStep in
/-- The strands of every machine an execution reaches have distinct ids. -/
theorem strandIds_nodup {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) : (m.strands.map (·.id)).Nodup := by
  have key := reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => Inv m ∧ (m.strands.map (·.id)).Nodup)
    ⟨inv_start c, by simp [Machine.start, List.nodup_cons]⟩
    (fun m m' src _ h step => by
      cases src with
      | strand s =>
        simp only [stepAt] at step
        have k := (keptWalk c env s).step ⟨FrameStep.Rel.refl h.1, h.2, fun x hx => ⟨x, hx, .inl rfl⟩⟩ step
        exact ⟨k.rel.now, k.ids⟩
      | host s =>
        exact ⟨(stepAt_rel h.1 step).now, by rw [host_ids (fun _ e => by cases e) step]; exact h.2⟩
      | terminate =>
        exact ⟨(stepAt_rel h.1 step).now, by rw [host_ids (fun _ e => by cases e) step]; exact h.2⟩)
    reach
  exact key.2

open FrameStep OwnStep in
/-- From a machine an execution reaches, a step of strand `s` leaves `s`'s
record as it was or advances it (`Advances`). -/
theorem ownStep {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    {x y : Strand P} (reach : Reaches c env (Machine.start c) m) (step : stepBy c env m s = some m')
    (hx : m.strand? s = some x) (hy : m'.strand? s = some y) : y = x ∨ Advances x y := by
  have k := (keptWalk c env s).step
    ⟨FrameStep.Rel.refl (inv_reaches reach (inv_start c)), strandIds_nodup reach, fun x hx => ⟨x, hx, .inl rfl⟩⟩ step
  obtain ⟨y', hy', h⟩ := k.own x hx
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  exact h

/-- Where the strands' ids are distinct, the record an id finds is each strand
that has it. -/
theorem strand?_of_nodup {P : Type} {m : Machine P} {y : Strand P} (nd : (m.strands.map (·.id)).Nodup)
    (hy : y ∈ m.strands) : m.strand? y.id = some y :=
  OwnStep.find?_of_nodup nd hy

/-- A step from a machine whose execution has ended is none. -/
theorem running_of_stepAt {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource}
    (step : stepAt c env m src = some m') : m.ended = none := by
  cases h : m.ended with
  | none => rfl
  | some v =>
    have hnone : stepAt c env m src = none := endedTakesNoStep C P c env m src (by simp [h])
    rw [hnone] at step
    cases step

theorem Machine.emit_members {P : Type} (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).members = m.members := by
  unfold Machine.emit
  split <;> rfl

/-- The record of a machine with one strand's record replaced, found by that
strand's identity, is the record set. -/
theorem strand?_setStrand_found {P : Type} {m : Machine P} {X y : Strand P} {t : StrandId}
    (ht : X.id = t) (h : (m.setStrand X).strand? t = some y) : y = X := by
  have hid : y.id = t := by simpa using List.find?_some h
  obtain ⟨x, _, hx⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  by_cases e : x.id = X.id
  · simpa [e] using hx.symm
  · have hx' : x = y := by simpa [e] using hx
    subst hx'
    exact absurd (hid.trans ht.symm) e

theorem strand?_congr {P : Type} {m n : Machine P} (h : n.strands = m.strands) (s : StrandId) :
    n.strand? s = m.strand? s := by
  unfold Machine.strand?
  rw [h]

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.OwnStep
export Kernel (inOrderMembers_strands)
end Kernel.OwnStep
