module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.OwnProofs.Common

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

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace OwnStep

open FrameStep

variable {P : Type}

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

theorem begins_strands {m n : Machine P} {y : StrandId} {os : List ObjId}
    (ok : beginStatements m y os = .ok n) : n.strands = m.strands :=
  beginStatements_keeps (R := fun u => u.strands = m.strands)
    (fun _ kept one => (begin_strands one).trans kept) rfl ok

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
    {cl : CellPart} (ok : reduceCell m y r acts cl = .ok n) : n.strands = m.strands := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (rw [lifecycleWrite_strands ok, Machine.emit_strands])
    | (cases ok; exact Machine.emit_strands _ _ _)

theorem reduceCells_strands {y : StrandId} {r : StrandReach} {acts : List ActId} (cells : List Cell)
    {m n : Machine P} {i : Nat} (ok : reduceCells m y r acts i cells = .ok n) : n.strands = m.strands :=
  reduceCells_keeps (R := fun n => n.strands = m.strands) ok (fun _ _ => Machine.emit_strands _ _ _)
    (fun _ _ _ _ g first => (reduceCell_strands first).trans g)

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

theorem inOrderMembers_strands (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      (inOrderMembers m o site i entries).1.strands = m.strands
  | [], _, _ => rfl
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    exact (inOrderMembers_strands o site rest _ (i + 1)).trans rfl

/-- The first member an overlap site starts is one more strand, whose id is
its origin's next child. -/
theorem startNext_empty (m : Machine P) (y o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entry : P) (args : List (String × Held)) :
    ∃ z : Strand P, (startNext m y o site cells r k entry args).strands = m.strands ++ [z] ∧
      z.id = o ++ [(m.counts o).started] ∧ z.attempt = none := by
  unfold startNext
  rw [Machine.emit_strands]
  exact ⟨_, rfl, rfl, rfl⟩

theorem startNext_strands (m : Machine P) (y o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entry : P) (args : List (String × Held)) :
    ∃ z : Strand P, (startNext m y o site cells r k entry args).strands = m.strands ++ [z] ∧
      z.id = o ++ [(m.counts o).started] := by
  obtain ⟨z, e, hz, _⟩ := startNext_empty m y o site cells r k entry args
  exact ⟨z, e, hz⟩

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

/-- A live attempt has a predecessor on this very step. No newly
launched strand can inherit a reservation by reusing an old id. -/
def AttemptsFrom (a m : Machine P) : Prop :=
  ∀ y ∈ m.strands, ∀ g, y.attempt = some g →
    ∃ x ∈ a.strands, y.id = x.id ∧ AttemptFrom a x y

theorem AttemptsFrom.refl (a : Machine P) : AttemptsFrom a a :=
  fun y hy _ _ => ⟨y, hy, rfl, .kept rfl⟩

/-- What a step of strand `s` from `a` keeps in the machine `m` it has built
so far: the frame relation, distinct strand ids, and a record of `s` that is
the one at `a` or advances it. -/
structure Kept (s : StrandId) (a m : Machine P) : Prop where
  rel : FrameStep.Rel s a m
  ids : (m.strands.map (·.id)).Nodup
  own : ∀ x, a.strand? s = some x → ∃ y, m.strand? s = some y ∧ (y = x ∨ Advances a x y)
  attempts : AttemptsFrom a m

/-- After the last operation the frame relation also accounts for
retirement. The stepping strand still exists and advances as usual. -/
structure Finished (s : StrandId) (a m : Machine P) : Prop where
  rel : FrameStep.After s a m
  ids : (m.strands.map (·.id)).Nodup
  own : ∀ x, a.strand? s = some x → ∃ y, m.strand? s = some y ∧ (y = x ∨ Advances a x y)
  attempts : AttemptsFrom a m

variable {s : StrandId} {a m n : Machine P} {x st : Strand P}

theorem Kept.initial (s : StrandId) (inv : Inv a) (ids : (a.strands.map (·.id)).Nodup) : Kept s a a :=
  ⟨Rel.refl inv, ids, (fun x hx => ⟨x, hx, .inl rfl⟩), .refl a⟩

theorem Kept.keep (h : Kept s a m) (r : FrameStep.Rel s a n) (e : n.strands = m.strands) : Kept s a n where
  rel := r
  ids := by rw [e]; exact h.ids
  attempts := fun y hy => h.attempts y (e ▸ hy)
  own := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h.own x hx
    refine ⟨y, ?_, hxy⟩
    show n.strands.find? (·.id == s) = some y
    rw [e]
    exact hy

theorem Kept.append (h : Kept s a m) (r : FrameStep.Rel s a n) {z : Strand P} (e : n.strands = m.strands ++ [z])
    (fresh : ∀ y ∈ m.strands, y.id ≠ z.id) (clear : z.attempt = none) : Kept s a n where
  attempts := by
    intro y hy g hg
    rw [e] at hy
    rcases List.mem_append.mp hy with old | new
    · exact h.attempts y old g hg
    · obtain rfl := List.mem_singleton.mp new
      rw [clear] at hg
      cases hg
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

theorem Finished.install (r : FrameStep.After s a (m.setStrand st))
    (ids : (m.strands.map (·.id)).Nodup) (hx : a.strand? s = some x)
    (hid : st.id = s) (adv : Advances a x st) (present : ∃ y, m.strand? s = some y)
    (prior : AttemptsFrom a m) :
    Finished s a (m.setStrand st) where
  rel := r
  ids := by rw [setStrand_ids]; exact ids
  attempts := by
    intro y hy g hg
    rcases setStrand_mem hy with rfl | old
    · exact ⟨x, List.mem_of_find?_eq_some hx, hid.trans (StepWalk.found_id hx).symm, adv.attempt⟩
    · exact prior y old g hg
  own := fun x' hx' => by
    have e : x = x' := Option.some.inj (hx.symm.trans hx')
    obtain ⟨y, hy⟩ := present
    exact ⟨st, strand?_setStrand_self m hid hy, .inr (e ▸ adv)⟩

theorem Kept.set (h : Kept s a m) (r : FrameStep.After s a (m.setStrand st)) (hx : a.strand? s = some x)
    (hid : st.id = s) (adv : Advances a x st) : Finished s a (m.setStrand st) :=
  Finished.install r h.ids hx hid adv (by obtain ⟨y, hy, _⟩ := h.own x hx; exact ⟨y, hy⟩) h.attempts

theorem Kept.guardReturn (h : Kept s a m) {g : GuardAttempt P} {f : Frame P}
    {order : List StrandId} {eff es : List Effect} (hs : a.strand? s = some x)
    (hid : st.id = s) (attempt : x.attempt = some g) (stack : x.frames = f :: st.frames)
    (steps : st.steps = x.steps + 1) (origins : st.frames.map Frame.origin = g.frames.map Frame.origin)
    (ok : finishGuard order eff m st g = .next n es) : Finished s a n := by
  have rel := h.rel.guardReturn hs hid attempt stack origins ok
  obtain ⟨y, hy, _⟩ := h.own x hs
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads test
    let u := ({ m with store := m.store.setRoot g.result none } : Machine P).emit st.id
      (g.resultEvents reads)
    have same : u.strands = m.strands := Machine.emit_strands _ _ _
    have lookup : u.strand? s = some y := by unfold Machine.strand?; rw [same]; exact hy
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      refine Finished.install rel ?_ hs hid (.of_cons steps stack (.clear rfl)) ⟨y, ?_⟩ ?_
      · change ((u.emit st.id (g.header.effects g.target)).strands.map (·.id)).Nodup
        rw [Machine.emit_strands, same]
        exact h.ids
      · unfold Machine.strand?
        rw [Machine.emit_strands]
        exact lookup
      · intro t ht
        change t ∈ (u.emit st.id (g.header.effects g.target)).strands at ht
        rw [Machine.emit_strands, same] at ht
        exact h.attempts t ht
    · by_cases ready : g.canRetire u st.id = true
      · rw [ite_eq_left ready] at ok
        cases ok
        refine Finished.install rel ?_ hs hid (.of_cons steps stack (.clear rfl)) ⟨y, ?_⟩ ?_
        · have nd : (u.strands.map (·.id)).Nodup := by rw [same]; exact h.ids
          exact List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) nd
        · have outside : g.child s = false := by
            simp only [GuardAttempt.canRetire, hid, Bool.and_eq_true, Bool.not_eq_true'] at ready
            exact ready.1.1.1.2
          change (g.retire u).strand? s = some y
          rw [StepWalk.strand_retire, outside, ite_eq_right (by decide : ¬ false = true), lookup]
        · intro t ht
          change t ∈ (g.retire u).strands at ht
          have old : t ∈ u.strands := (List.mem_filter.mp ht).1
          exact h.attempts t (same ▸ old)
      · rw [ite_eq_right ready] at ok
        cases ok

theorem Kept.launch {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x) (y : StrandId)
    (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Kept s a m →
      Kept s a (startMembers m y o site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    refine Kept.launch ho hx y site cells r rest _ (k + 1) ?_
    obtain ⟨z, e, hz, clear⟩ := startNext_empty m y o site cells r k entry args
    exact h.append (h.rel.memberNext ho hx y site cells r k entry args) e
      (by rw [hz]; exact fresh_child h.rel.now o) clear

/-! ## The walk -/

theorem keptWalk {C : Type} [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Kept (P := P) s) (Finished s) where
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
        exact (h.keep (h.rel.release hr) (release_strands hr)).set r hs hid (.of_frames hsteps hfr (.kept same.attempt))
    | endOfLife o rcv =>
      cases hr : endOfLife a st.id o rcv with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact (h.keep (h.rel.life hr) (endOfLife_strands hr)).set r hs hid (.of_frames hsteps hfr (.kept same.attempt))
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        exact (h.keep ((h.rel.emit _ _).drop act)
          (Machine.emit_strands _ _ _)).set r hs hid (.of_frames hsteps hfr (.kept same.attempt))
  row := fun h ok src => h.keep ((frameWalk c env s).row h.rel ok src)
    (by rw [Machine.noteClaims_strands, Machine.emit_strands])
  set := fun h hs hid _ fr _ adv _ _ => h.set (.ordinary (h.rel.set hs hid fr)) hs hid adv
  emit := fun h q still => h.keep ((frameWalk c env s).emit h.rel q still) (Machine.emit_strands _ _ _)
  ended := fun h => h.keep ((frameWalk c env s).ended h.rel) rfl
  drop := fun h owed left => h.keep ((frameWalk c env s).drop h.rel owed left) rfl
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
      ((frameWalk c env s).start h.rel ho hx source) ?_ (fresh_child h.rel.now o) rfl
    rw [Machine.emit_strands, setCounts_strands] <;> rfl
  launch := fun h ho hx => Kept.launch ho hx _ _ _ _ _ _ _ h
  inOrder := fun h ho hx => h.keep ((frameWalk c env s).inOrder h.rel ho hx) (inOrderMembers_strands _ _ _ _ _)
  create := fun h ho ok source own first => h.keep ((frameWalk c env s).create h.rel ho ok source own first)
    (by rw [setCounts_strands, create_strands ok])
  share := fun h ok own src => h.keep ((frameWalk c env s).share h.rel ok own src) (share_strands ok)
  close := fun h ok hs hid hp fr adv hm same own reach take =>
    (h.keep (h.rel.close ok) (close_strands ok)).set
      ((frameWalk c env s).close h.rel ok hs hid hp fr adv hm same own reach take)
      hs hid adv
  begin := fun h ok src => h.keep ((frameWalk c env s).begin h.rel ok src) (begin_strands ok)
  complete := fun h ok hs hid hp fr adv hm same take =>
    (h.keep (FrameStep.Rel.complete h.rel ok) (complete_strands _ ok)).set
      ((frameWalk c env s).complete h.rel ok hs hid hp fr adv hm same take) hs hid adv
  reduce := fun h ok own => h.keep ((frameWalk c env s).reduce h.rel ok own) (reduceCells_strands _ ok)
  results := fun h ok own => h.keep ((frameWalk c env s).results h.rel ok own) (joinResults_strands _ ok)
  guardReturn := fun h hs hid attempt _ stack _ steps _ _ _ _ origins _ ok =>
    h.guardReturn hs hid attempt stack steps origins ok
  commit := fun h => ⟨h.rel.committed _, h.ids, h.own, h.attempts⟩
  finish := fun h => ⟨.ordinary h.rel, h.ids, h.own, h.attempts⟩
  note := fun h => h.keep ((frameWalk c env s).note h.rel) rfl

/-! ## The host's steps -/

/-- A step of the host, a production or a termination, keeps the strands'
ids: a production sets the record of the strand whose call it concerns. -/
theorem host_records {C : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource}
    (hsrc : ∀ t, src ≠ .strand t) (step : stepAt c env m src = some m') :
    m'.strands.map (·.id) = m.strands.map (·.id) ∧ AttemptsFrom m m' := by
  cases src with
  | strand t => exact absurd rfl (hsrc t)
  | host t =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i st found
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
      have same : u.strands = m.strands := by rw [writePairs_strands hpairs, Machine.emit_strands]
      constructor
      · show ((u.markHost m.trace.size).setStrand _).strands.map (·.id) = _
        rw [setStrand_ids]
        exact congrArg (List.map Strand.id) same
      · intro y hy g hg
        simp only [commit] at hy
        rcases setStrand_mem hy with rfl | old
        · exact ⟨st, List.mem_of_find?_eq_some found, rfl, .kept rfl⟩
        · change y ∈ u.strands at old
          exact ⟨y, same ▸ old, rfl, .kept rfl⟩
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact ⟨rfl, .refl m⟩

theorem host_ids {C : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource}
    (hsrc : ∀ t, src ≠ .strand t) (step : stepAt c env m src = some m') :
    m'.strands.map (·.id) = m.strands.map (·.id) :=
  (host_records hsrc step).1

end OwnStep

open FrameStep OwnStep in
/-- The strands of every machine an execution reaches have distinct ids. -/
theorem strandIds_nodup {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) : (m.strands.map (·.id)).Nodup := by
  have key := reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => Inv m ∧ (m.strands.map (·.id)).Nodup)
    ⟨inv_start c, by simp [Machine.start, Machine.startAt, List.nodup_cons]⟩
    (fun m m' src _ h step => by
      cases src with
      | strand s =>
        simp only [stepAt] at step
        have k := (keptWalk c env s).step (.initial _ h.1 (h.2)) step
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
    (hx : m.strand? s = some x) (hy : m'.strand? s = some y) : y = x ∨ Advances m x y := by
  have k := (keptWalk c env s).step
    (.initial _ (inv_reaches reach (inv_start c)) (strandIds_nodup reach)) step
  obtain ⟨y', hy', h⟩ := k.own x hx
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  exact h

/-- Where the strands' ids are distinct, the record an id finds is each strand
that has it. -/
theorem strand?_of_nodup {P : Type} {m : Machine P} {y : Strand P} (nd : (m.strands.map (·.id)).Nodup)
    (hy : y ∈ m.strands) : m.strand? y.id = some y :=
  OwnStep.find?_of_nodup nd hy

/-- The wait that supplied a reservation, including its real scheduler
step. A reused strand id alone does not identify this caller. -/
structure GuardSavedAt {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P)
    (s : StrandId) (g : GuardAttempt P) (u : Machine P) : Prop where
  before : Reaches c env (Machine.start c) u
  later : ∃ src v, stepAt c env u src = some v ∧ Reaches c env v m
  base : g.base = u.counts g.origin
  caller : ∃ x ∈ u.strands, s = x.id ∧ x.frames = g.frames ∧
    ∃ seen, x.mode = .atomic g.target g.header seen g.entry
  selected : g.header.resultBinding = some g.name
  head : ∃ f fs, g.frames = f :: fs ∧ g.receiver = f.act ∧ g.origin = f.origin

open FrameStep OwnStep in
theorem Reaches.savedCaller {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) :
    ∀ t ∈ m.strands, ∀ g, t.attempt = some g → ∃ u, GuardSavedAt c env m t.id g u := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun n => ∀ t ∈ n.strands, ∀ g, t.attempt = some g → ∃ u, GuardSavedAt c env n t.id g u)
    ?_ ?_ reach
  · intro t mem g active
    obtain rfl := List.mem_singleton.mp mem
    cases active
  intro a b src before ih step t mem g active
  have prior : AttemptsFrom a b := by
    cases src with
    | strand s =>
      exact ((keptWalk c env s).step
        (.initial s (inv_reaches before (inv_start c)) (strandIds_nodup before)) step).attempts
    | host _ | terminate => exact (host_records (fun _ e => by cases e) step).2
  obtain ⟨x, old, idEq, fromStep⟩ := prior t mem g active
  rw [idEq]
  rcases fromStep g active with inherited | ⟨frames, mode, base, selected, head⟩
  · obtain ⟨u, start, ⟨action, v, first, rest⟩, base, caller, selected, head⟩ := ih x old g inherited
    exact ⟨u, start, ⟨action, v, first, rest.tail step⟩, base, caller, selected, head⟩
  · exact ⟨a, before, ⟨src, b, step, .refl _⟩, base, ⟨x, old, rfl, frames, mode⟩, selected, head⟩

/-! ## At a machine of a run -/

section
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P}

omit [Code C P] in
/-- What a shift changes but for the strand's record leaves the strands. -/
theorem SeqRun.Shifts.strands {s : StrandId} {f : Frame P} {rest : List (Frame P)} {origin : StrandId}
    {base : Machine P} (h : R.Shifts m s f rest origin base) : base.strands = m.strands := by
  cases h with
  | turn _ _ _ _ _ _ => rfl
  | note _ => rfl
  | begins _ _ _ _ _ _ _ _ =>
    rw [Machine.emit_strands]
    exact OwnStep.inOrderMembers_strands _ _ _ _ _
  | retires _ _ _ _ _ _ => exact Machine.emit_strands _ _ _

omit [Code C P] in
/-- A shift changes its strand's record alone. -/
theorem SeqRun.Shift.strands {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') :
    m'.strands = (m.setStrand (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin)).strands := by
  refine (congrArg Machine.strands sh.after).trans ?_
  show sh.base.strands.map _ = m.strands.map _
  rw [sh.shifts.strands]
  rfl

omit [Code C P] in
/-- The record of the strand a shift moves on. -/
theorem SeqRun.Shift.now {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') :
    m'.strand? s = some (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin) := by
  refine (congrArg (fun n : Machine P => n.strand? s) sh.after).trans ?_
  refine FrameStep.strand?_setStrand_self sh.base (show sh.st.id = s from StepWalk.found_id (m := m) sh.found)
    (y := sh.st) ?_
  show sh.base.strands.find? (·.id == s) = some sh.st
  rw [sh.shifts.strands]
  exact sh.found

omit [Code C P] in
/-- A shift leaves the records of the other strands. -/
theorem SeqRun.Shift.others {s t : StrandId} {m' : Machine P} (sh : R.Shift m s m') (ne : t ≠ s) :
    m'.strand? t = m.strand? t := by
  have id : sh.st.id = s := StepWalk.found_id (m := m) sh.found
  have kept : m'.strand? t = sh.base.strand? t := by
    refine (congrArg (fun n : Machine P => n.strand? t) sh.after).trans ?_
    exact FrameStep.strand?_setStrand_other sh.base fun e => ne (e.trans id)
  refine kept.trans ?_
  show sh.base.strands.find? (·.id == t) = m.strands.find? (·.id == t)
  rw [sh.shifts.strands]

/-- The first activation of the member a shift may begin. -/
def SeqRun.Shift.next {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') : ActId :=
  (sh.f.origin ++ [(m.counts sh.f.origin).started], 0)

/-- The first activation of the member a shift may end. -/
def SeqRun.Shift.last {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') : ActId := (sh.f.origin, 0)

/-- What a shift that ends a member gives of the member's first activation. -/
structure SeqRun.Shift.Retires {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') : Prop where
  member : sh.f.origin ≠ s
  home : R.order.home sh.f.origin = s
  there : sh.last ∈ m.store.acts
  unheld : ∀ y ∈ m.strands, (∀ g ∈ y.frames, g.act ≠ sh.last) ∧ Pending.drop sh.last ∉ y.pending
  clean : (m.store.activation sh.last).any Held.releaseWork = false

/-- A shift may begin or end the activation `t`, which is of its strand and
above the strand's frames. -/
def SeqRun.Shift.Changes {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') (t : ActId) : Prop :=
  R.order.home t.1 = s ∧ (∀ g ∈ sh.f :: sh.rest, R.order.rank g.act < R.order.rank t) ∧
    (t = sh.next ∨ (t = sh.last ∧ sh.Retires))

omit [Code C P] in
/-- A shift changes no object, and what the machine records of the walks
stands. -/
theorem SeqRun.Shift.same {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') :
    m'.objects = m.objects ∧ m'.walks = m.walks ∧ m'.record = m.record ∧ m'.ended = m.ended := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, shifts, after⟩ := sh
  subst after
  have emitted : ∀ (n : Machine P) (ks : List EvKind), (n.emit s ks).objects = n.objects ∧
      (n.emit s ks).walks = n.walks ∧ (n.emit s ks).record = n.record ∧ (n.emit s ks).ended = n.ended := by
    intro n ks
    unfold Machine.emit
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  cases shifts with
  | turn _ _ _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | note _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | begins _ _ _ _ _ _ _ _ => exact emitted _ _
  | retires _ _ _ _ _ _ => exact emitted _ _

omit [Code C P] in
/-- A shift leaves who ended the execution. -/
theorem SeqRun.Shift.source {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') :
    m'.endedByHost = m.endedByHost := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, shifts, after⟩ := sh
  subst after
  have emitted : ∀ (n : Machine P) (ks : List EvKind), (n.emit s ks).endedByHost = n.endedByHost := by
    intro n ks
    unfold Machine.emit
    split <;> rfl
  cases shifts with
  | turn _ _ _ _ _ _ => rfl
  | note _ => rfl
  | begins _ _ _ _ _ _ _ _ => exact emitted _ _
  | retires _ _ _ _ _ _ => exact emitted _ _

omit [Code C P] in
/-- A shift leaves the store and the trace, or begins the activation of a
member, whose bindings refer to those of the running frame's, or ends that of
one. -/
theorem SeqRun.Shift.begun {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') :
    (m'.store = m.store ∧ m'.trace = m.trace) ∨
    (∃ args : List (String × Held), (args.map (·.1)).Nodup ∧
      (∀ z ∈ args, SeqRun.MemberInput m.store sh.f.act z) ∧
      R.order.home sh.next.1 = s ∧ (∀ g ∈ sh.f :: sh.rest, R.order.rank g.act < R.order.rank sh.next) ∧
      sh.origin = sh.f.origin ∧ m'.store = bindArgs m.store sh.next args ∧
      m'.trace = (m.emit s (bindEvents sh.next args)).trace) ∨
    (R.order.home sh.last.1 = s ∧ (∀ g ∈ sh.f :: sh.rest, R.order.rank g.act < R.order.rank sh.last) ∧
      sh.Retires ∧ m'.store = m.store.dropActivation sh.last ∧
      m'.trace = ((m.emit s (activationEnd m sh.last)).dropActivation sh.last).trace) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, shifts, after⟩ := sh
  subst after
  cases shifts with
  | turn _ _ _ _ _ _ => exact .inl ⟨rfl, rfl⟩
  | note _ => exact .inl ⟨rfl, rfl⟩
  | begins _ _ _ args names refs home above =>
    refine .inr (.inl ⟨args, names, refs, home, above, rfl, Machine.emit_store _ _ _, ?_⟩)
    have traced : ∀ (n : Machine P) (ks : List EvKind), n.record = m.record → n.trace = m.trace →
        n.originOf s = m.originOf s → (n.emit s ks).trace = (m.emit s ks).trace := by
      intro n ks r t o
      unfold Machine.emit
      rw [r]
      split
      · show n.trace ++ _ = m.trace ++ _
        rw [t, o]
      · exact t
    exact traced _ _ rfl rfl rfl
  | retires member home there unheld clean above =>
    refine .inr (.inr ⟨home, above, ⟨member, home, there, unheld, clean⟩, ?_, rfl⟩)
    exact congrArg (fun t : Store => t.dropActivation _) (Machine.emit_store _ _ _)

omit [Code C P] in
/-- The activation a shift may begin is of none the machine's counts have
numbered. -/
theorem SeqRun.Shift.fresh {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') {a : ActId}
    (old : FrameStep.Allocated m a) : a ≠ sh.next := by
  intro e
  have r := old.2 sh.f.origin (m.counts sh.f.origin).started
  rw [e] at r
  exact Nat.lt_irrefl _ (r (List.prefix_refl _))

omit [Code C P] in
/-- A shift leaves every root but the bindings of the activation it may begin
or end. -/
theorem SeqRun.Shift.root {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') {r : Root}
    (other : ∀ t, sh.Changes t → ∀ x, r ≠ .binding t x) : m'.store.root? r = m.store.root? r := by
  rcases sh.begun with ⟨store, _⟩ | ⟨args, _, _, home, above, _, store, _⟩ | ⟨home, above, gone, store, _⟩
  · rw [store]
  · rw [store]
    exact (FrameStep.bindArgs_roots _ _ _).2 r (other _ ⟨home, above, .inl rfl⟩)
  · rw [store]
    exact FrameStep.root?_drop_other _ _ (other _ ⟨home, above, .inr ⟨rfl, gone⟩⟩)

omit [Code C P] in
/-- No frame runs the activation a shift may begin or end. -/
theorem SeqRun.Shift.unframed {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') {t : ActId}
    (changes : sh.Changes t) {y : Strand P} (mem : y ∈ m.strands) {g : Frame P} (hg : g ∈ y.frames)
    (old : FrameStep.Allocated m g.act) : g.act ≠ t := by
  rcases changes.2.2 with rfl | ⟨rfl, gone⟩
  · exact sh.fresh old
  · exact (gone.unheld y mem).1 g hg

omit [Code C P] in
/-- A shift leaves its frame in the origin it was in, or in one whose next
activation is above the frame's. -/
theorem SeqRun.Shift.above {s : StrandId} {m' : Machine P} (sh : R.Shift m s m') :
    sh.origin = sh.f.origin ∨
      R.order.rank sh.f.act < R.order.rank (sh.origin, (m.counts sh.origin).acts) := by
  have shifts := sh.shifts
  generalize sh.origin = origin at shifts ⊢
  generalize sh.base = base at shifts
  cases shifts with
  | turn _ _ _ _ _ above => exact .inr (above _ List.mem_cons_self)
  | note _ => exact .inl rfl
  | begins _ _ _ _ _ _ _ _ => exact .inl rfl
  | retires _ _ _ _ _ _ => exact .inl rfl

open FrameStep OwnStep in
/-- A step of a run keeps the strands' ids distinct, and leaves the record of
the strand it is of as it was or advances it. -/
theorem SeqRun.Steps.kept {s : StrandId} {m' : Machine P} (inv : Inv m) (ids : (m.strands.map (·.id)).Nodup)
    (step : R.Steps m (.strand s) m') : Finished s m m' := by
  have base : Kept s m m := (.initial _ inv (ids))
  cases step with
  | honest step => exact (keptWalk R.code R.env s).step base step
  | shift sh =>
    refine StepWalk.shifted (keptWalk R.code R.env s).toControlWalk base sh
      (fun _ act k => k.keep (k.rel.drop act) rfl) fun x _ _ _ _ turn => ?_
    exact base.set (.ordinary (turn.rel inv)) turn.found (show x.id = s from StepWalk.found_id (m := m) turn.found)
      (.of_cons rfl turn.frames (.kept rfl))

open FrameStep OwnStep in
theorem SeqRun.At.strandIds_nodup (h : R.At m) : (m.strands.map (·.id)).Nodup := by
  refine (h.invariant (fun m => Inv m ∧ (m.strands.map (·.id)).Nodup)
    ⟨inv_start R.code, by simp [Machine.start, Machine.startAt]⟩ fun u m' src here old goes => ?_).2
  have step := here.steps goes
  refine ⟨(step.rel old.1).now, ?_⟩
  cases src with
  | strand s => exact (step.kept old.1 old.2).ids
  | host s =>
    cases step with
    | honest step => rw [host_ids (fun _ e => by cases e) step]; exact old.2
  | terminate =>
    cases step with
    | honest step => rw [host_ids (fun _ e => by cases e) step]; exact old.2

/-- Every reservation still present in this prefix was saved at an
earlier atomic wait in the same run, with that wait's actual caller stack.
Follow adjacent records, including across other turns and host steps. -/
theorem SeqRun.At.savedCaller (h : R.At m) :
    ∀ y ∈ m.strands, ∀ g, y.attempt = some g →
      ∃ u, R.StrictlyBefore m u ∧ g.base = u.counts g.origin ∧ ∃ x ∈ u.strands, y.id = x.id ∧ x.frames = g.frames ∧
        ∃ seen, x.mode = .atomic g.target g.header seen g.entry := by
  refine SeqRun.At.invariant (fun n => ∀ y ∈ n.strands, ∀ g, y.attempt = some g →
    ∃ u, R.StrictlyBefore n u ∧ g.base = u.counts g.origin ∧ ∃ x ∈ u.strands, y.id = x.id ∧ x.frames = g.frames ∧
      ∃ seen, x.mode = .atomic g.target g.header seen g.entry) ?_ ?_ h
  · intro y hy g hg
    obtain rfl := List.mem_singleton.mp hy
    cases hg
  · intro a b src here ih goes y hy g hg
    have prior : OwnStep.AttemptsFrom a b := by
      have one := here.steps goes
      cases src with
      | strand s => exact (SeqRun.Steps.kept here.inv here.strandIds_nodup one).attempts
      | host _ | terminate =>
        cases one with
        | honest step => exact (OwnStep.host_records (fun _ e => by cases e) step).2
    obtain ⟨x, hx, idEq, fromStep⟩ := prior y hy g hg
    rcases fromStep g hg with inherited | ⟨frames, wait, base, _⟩
    · obtain ⟨u, ⟨atU, v, action, first, rest⟩, base, z, hz, same, stack, wait⟩ := ih x hx g inherited
      change StepPath R.Goes v a at rest
      exact ⟨u, ⟨atU, v, action, first, rest.tail goes⟩, base, z, hz, idEq.trans same, stack, wait⟩
    · exact ⟨a, ⟨here, b, src, goes, .refl _⟩, base, x, hx, idEq, frames, wait⟩

/-- The private numbering range of a reservation excludes every strand
and allocated activation at its start, including earlier children of the
same origin. This uses the counts at the saved wait, before any reset. -/
theorem SeqRun.At.attemptFresh (h : R.At m) {y : Strand P} (hy : y ∈ m.strands)
    {g : GuardAttempt P} (active : y.attempt = some g) :
    ∃ u, R.StrictlyBefore m u ∧ g.base = u.counts g.origin ∧
      (∀ t ∈ u.strands, g.child t.id = false) ∧
      (∀ act, FrameStep.Allocated u act → g.localAct act = false) := by
  obtain ⟨u, past, base, _⟩ := h.savedCaller y hy g active
  have outside : ∀ t, Lineage.Reserved u t → g.child t = false := by
    intro t reserved
    cases hit : g.child t with
    | false => rfl
    | true =>
      obtain ⟨i, bound, pre⟩ := (StepWalk.child_iff g t).mp hit
      rw [base] at bound
      exact False.elim (Nat.not_lt_of_ge bound (reserved g.origin i pre))
  refine ⟨u, past, base, fun t ht => outside t.id (past.1.inv.ids t ht), ?_⟩
  intro act allocated
  have older : act.1 = g.origin → ¬ g.base.acts ≤ act.2 := by
    intro same
    rw [base, ← same]
    exact Nat.not_le_of_lt allocated.1
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [GuardAttempt.localAct, outside act.1 allocated.2, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
  exact older hit.1 hit.2

/-- A retired member could not have been a live strand at the wait
that supplied the reservation. Its former number can be reused. -/
theorem SeqRun.At.removedMember {n : Machine P} {src : StepSource}
    (h : R.At m) (goes : R.Goes m src n) {key : StrandId × MemberKey}
    (old : key ∈ m.members) (gone : key ∉ n.members) :
    ∃ u, R.StrictlyBefore m u ∧ ∀ t ∈ u.strands, t.id ≠ key.1 := by
  obtain ⟨x, g, found, active, edge⟩ := ((h.steps goes).rel h.inv).removed old gone
  obtain ⟨u, past, _, outside, _⟩ := h.attemptFresh (y := x) (List.mem_of_find?_eq_some found) active
  refine ⟨u, past, fun t ht eq => ?_⟩
  have miss := outside t ht
  rw [eq, (StepWalk.child_iff g key.1).mpr edge] at miss
  cases miss

/-- An actual turn of the run, including a shift of the sequential view,
can only introduce a new saved caller at the corresponding atomic wait.
The two lookups refer to adjacent machines, so the conclusion needs no
assumption that a strand id identifies one invocation across retries. -/
theorem SeqRun.At.attemptFrom {m' : Machine P} {s : StrandId} {x y : Strand P} (h : R.At m)
    (goes : R.Goes m (.strand s) m') (hx : m.strand? s = some x) (hy : m'.strand? s = some y) :
    AttemptFrom m x y := by
  obtain ⟨y', hy', kept⟩ := (SeqRun.Steps.kept h.inv h.strandIds_nodup (h.steps goes)).own x hx
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  rcases kept with rfl | adv
  · exact .kept rfl
  · exact adv.attempt

open FrameStep OwnStep in
/-- A step of strand `s` leaves `s`'s record as it was or advances it. -/
theorem SeqRun.At.ownStep {m' : Machine P} {s : StrandId} {x y : Strand P} (h : R.At m)
    (step : stepBy R.code R.env m s = some m') (hx : m.strand? s = some x) (hy : m'.strand? s = some y) :
    y = x ∨ Advances m x y := by
  obtain ⟨y', hy', kept⟩ := (SeqRun.Steps.kept h.inv h.strandIds_nodup (.honest step)).own x hx
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  exact kept

end

end Kernel
