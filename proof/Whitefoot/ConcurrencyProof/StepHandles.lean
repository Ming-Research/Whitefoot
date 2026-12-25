import Whitefoot.ConcurrencyProof.HandleLeaves
import Whitefoot.ConcurrencyProof.HandleSources
import Whitefoot.ConcurrencyProof.MemberLineage.Invariant
import Whitefoot.ConcurrencyProof.OwnStep
import Whitefoot.ConcurrencyProof.RootChanges
import Whitefoot.ConcurrencyProof.StepKeeps
import Whitefoot.OwnProofs.StrandCount

/-! # What one step does to the handles of one object

An object's count of handles rises only at a row that shares it or begins a
statement on it (`rise`). A step a strand owes puts no handle at a new place
but in the receiver of a close (`owedLeaf`). A step of a member keeps the
handles the strands hold outside the store (`memberHands`): a member holds no
object, returns no value and starts no context.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for `OutsideHandles.lean`.
-/

namespace Kernel
namespace StepHandles

open HandleCount (Unique unique_set put_root_value)

variable {C P : Type} {o : ObjId} {a m n u v : Machine P} {y : StrandId} {hs : List ObjId}
  {ps : List Pending}

/-! ## The count of one object's handles -/

/-- Object `o`, where `m` has it, is one `n` has, with no more handles. -/
def Less (o : ObjId) (m n : Machine P) : Prop :=
  ∀ b, m.obj? o = some b → ∃ b', n.obj? o = some b' ∧ b'.handles ≤ b.handles

theorem Less.refl (m : Machine P) : Less o m m := fun b h => ⟨b, h, Nat.le_refl _⟩

theorem Less.trans (h : Less o a m) (g : Less o m n) : Less o a n := by
  intro b hb
  obtain ⟨b₁, h₁, le₁⟩ := h b hb
  obtain ⟨b₂, h₂, le₂⟩ := g b₁ h₁
  exact ⟨b₂, h₂, Nat.le_trans le₂ le₁⟩

theorem Less.of (objects : n.objects = m.objects) : Less o m n := by
  intro b h
  refine ⟨b, ?_, Nat.le_refl _⟩
  unfold Machine.obj? at h ⊢
  rw [objects]
  exact h

theorem Less.counts (h : Less o m n) {x : StrandId} {k : Counts} : Less o m (n.setCounts x k) :=
  h.trans (.of rfl)

theorem Less.emit (m : Machine P) (y : StrandId) (ks : List EvKind) : Less o m (m.emit y ks) :=
  .of (ReplayOwed.emit_objects _ _ _)

theorem Less.set {x : ObjId} {ob w : Obj} (found : m.obj? x = some ob)
    (le : o = x → w.handles ≤ ob.handles) : Less o m (m.setObj x w) := by
  intro b h
  rw [ReplayOwed.obj_set, h]
  by_cases eq : o = x
  · subst eq
    cases Option.some.inj (found.symm.trans h)
    exact ⟨w, by simp, le rfl⟩
  · exact ⟨b, by simp [eq], Nat.le_refl _⟩

theorem Less.write {p : Place} {w : Held} (ok : lifecycleWrite m y hs p w = .ok n) : Less o m n := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  cases ok
  exact .of ((ReplayOwed.emit_objects _ _ _).trans rfl)

theorem Less.pairs {ws : List (Place × Held)} (ok : writePairs m y hs ws = .ok n) : Less o m n := by
  induction ws generalizing m with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact .refl _
  | cons pair ws ih =>
    obtain ⟨p, w⟩ := pair
    simp only [writePairs] at ok
    split at ok <;> try contradiction
    rename_i first
    exact (Less.write first).trans (ih ok)

theorem Less.handle {x : ObjId} {d : Option Place} (ok : endHandle m y x d = .ok (n, ps)) : Less o m n := by
  simp only [endHandle] at ok
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  have keep : Less o m ((m.setObj x { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit y
      [.handleEnd x]) :=
    (Less.set found (w := { ob with handles := ob.handles - 1, ended := ob.ended + 1 })
      fun _ => Nat.sub_le _ _).trans (.emit _ _ _)
  split at ok <;> cases ok <;> exact keep

theorem Less.handles : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → Less o m n
  | [], _, _, _, ok => by
    cases ok
    exact .refl _
  | x :: os, m, n, ps, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact (Less.handle first).trans (Less.handles rest)

theorem Less.complete : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → Less o m n
  | [], _, _, _, ok => by
    cases ok
    exact .refl _
  | x :: os, m, n, ps, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact ((Less.emit _ _ _).trans (Less.handle first)).trans (Less.complete rest)

theorem Less.close {h d : Place} (ok : Kernel.close m y hs h d = .ok (n, ps)) : Less o m n := by
  simp only [Kernel.close] at ok
  split at ok <;> try contradiction
  refine Less.trans ?_ (Less.handle ok)
  exact .of ((ReplayOwed.emit_objects _ _ _).trans rfl)

theorem Less.create {i : ObjId} {k : ObjKind} {w : Owned → List ObjId} {x : Owned} {p : Place}
    (ok : Kernel.create m y hs i k w x p = .ok n) : Less o m n := by
  have write : lifecycleWrite ((RootChanges.added m i k w x).emit y
      [.create i, .access { kind := .write, place := ⟨k.root i, []⟩ }]) y hs p (.owned (.handle i)) = .ok n := ok
  have base : Less o m (RootChanges.added m i k w x) := fun b h => ⟨b, RootChanges.added_old h, Nat.le_refl _⟩
  exact base.trans ((Less.emit _ _ _).trans (.write write))

theorem Less.shareOther {x : ObjId} {p : Place} (ok : Kernel.share m y hs x p = .ok n) (ne : o ≠ x) :
    Less o m n := by
  unfold Kernel.share at ok
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  exact ((Less.set found (w := { ob with handles := ob.handles + 1 }) fun e => absurd e ne).trans
    (.emit _ _ _)).trans (.write ok)

theorem Less.beginOther {x : ObjId} (ok : beginStatement m y x = .ok n) (ne : o ≠ x) : Less o m n := by
  unfold beginStatement at ok
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  cases ok
  exact (Less.set found (w := { ob with handles := ob.handles + 1 }) fun e => absurd e ne).trans
    (.emit _ _ _)

theorem Less.reduce {r : StrandReach} {acts : List ActId} {i : Nat} {cells : List Cell}
    (ok : reduceCells m y r acts i cells = .ok n) : Less o m n := by
  induction cells generalizing m i with
  | nil =>
    simp only [reduceCells] at ok
    cases ok
    exact .refl _
  | cons cl cells ih =>
    rw [reduceCells] at ok
    split at ok <;> try contradiction
    rename_i first
    refine Less.trans ?_ (ih ok)
    simp only [reduceCell] at first
    split at first
    · split at first <;> try contradiction
      split at first <;> try contradiction
      exact (Less.emit _ _ _).trans (.write first)
    · split at first
      · exact (Less.emit _ _ _).trans (.write first)
      · cases first
        exact .emit _ _ _

theorem Less.results {r : StrandReach} {ids : List StrandId} (ok : joinResults m y r ids = .ok n) :
    Less o m n := by
  induction ids generalizing m with
  | nil =>
    simp only [joinResults] at ok
    cases ok
    exact .refl _
  | cons id rest ih =>
    rw [joinResults] at ok
    split at ok <;> try exact ih ok
    split at ok <;> try contradiction
    · split at ok <;> try contradiction
      rename_i first
      exact (Less.write first).trans (ih ok)
    · exact ih ok

theorem Less.launch (y z : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Less o m (startMembers m y z site cells r i entries).1
  | [], m, _ => .refl m
  | (entry, args) :: rest, m, i => by
    rw [startMembers_cons]
    refine Less.trans ?_ (Less.launch y z site cells r rest _ (i + 1))
    unfold startNext startBase
    exact .of ((ReplayOwed.emit_objects _ _ _).trans rfl)

theorem Less.inOrder (z : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Less o m (inOrderMembers m z site i entries).1
  | [], m, _ => .refl m
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    refine Less.trans ?_ (Less.inOrder z site rest _ (i + 1))
    exact .of rfl

/-- The control adds a handle of `o`. -/
def Adds (o : ObjId) (ctl : Control P) : Prop :=
  (∃ d next, ctl = .share o d next) ∨ ∃ h next, ctl = .atomicBegin o h next

/-- `m` has no more handles of `o` than `a`, or the control adds one. -/
def Up (ctl : Control P) (o : ObjId) (a m : Machine P) : Prop := Less o a m ∨ Adds o ctl

theorem Up.keep {ctl : Control P} (h : Up ctl o a m) (g : Less o m n) : Up ctl o a n := h.imp (·.trans g) id

theorem walk [Code C P] (c : C) (env : Env) (s : StrandId) (ctl : Control P)
    (only : ∀ f ctl', FromRow c f ctl' → Adds o ctl' → Adds o ctl) :
    ControlWalk c env s (Up (P := P) ctl o) where
  set := fun h _ _ _ _ _ _ _ _ => h.keep (.of rfl)
  emit := fun h _ _ => h.keep (.emit _ _ _)
  ended := fun h => h.keep (.of rfl)
  drop := fun h _ => h.keep (.of rfl)
  write := fun h ok _ => h.keep (.write ok)
  counts := fun h _ _ _ _ => h.keep (.of rfl)
  call := fun h _ _ => h.keep (Less.counts (by exact .of ((ReplayOwed.emit_objects _ _ _).trans rfl)))
  start := fun h _ _ _ => h.keep (.of ((ReplayOwed.emit_objects _ _ _).trans rfl))
  launch := fun h _ _ => h.keep (.launch _ _ _ _ _ _ _ _)
  inOrder := fun h _ _ => h.keep (.inOrder _ _ _ _ _)
  create := fun h _ ok _ _ _ => h.keep ((Less.create ok).trans (.of rfl))
  share := by
    rintro a m n y hs x p h ok _ ⟨_, f, _, dest, next, _, _, row⟩
    by_cases eq : o = x
    · subst eq
      exact .inr (only f _ row (.inl ⟨dest, next, rfl⟩))
    · exact h.keep (.shareOther ok eq)
  close := fun h ok _ _ _ _ _ _ _ _ _ _ => h.keep ((Less.close ok).trans (.of rfl))
  begin := by
    rintro a m n y x h ok ⟨_, f, _, header, next, _, _, row⟩
    by_cases eq : o = x
    · subst eq
      exact .inr (only f _ row (.inr ⟨header, next, rfl⟩))
    · exact h.keep (.beginOther ok eq)
  complete := fun h ok _ _ _ _ _ _ _ _ => h.keep ((Less.complete ok).trans (.of rfl))
  reduce := fun h ok _ => h.keep (.reduce ok)
  results := fun h ok _ => h.keep (.results ok)
  commit := fun h => h.keep (.of rfl)

/-- A row's control leaves no more handles of `o`, or it adds one. -/
theorem control {env : Env} {f : Frame P} {callers : List (Frame P)} {x st : Strand P} {s : StrandId}
    {ctl : Control P} {accs : List Access} {eff es : List Effect}
    (look : a.strand? s = some x) (frames : x.frames = f :: callers) (owed : x.pending = [])
    (mode : x.mode = .run) (live : x.completed = false) (eq : st = { x with steps := x.steps + 1 })
    (ok : applyControl env a st f callers ctl accs eff = .next n es) : Up ctl o a n := by
  subst eq
  let c : RootChanges.OneRow P := ⟨f.point, .finish ctl⟩
  refine (walk (o := o) c env s ctl ?_).controls (.inl (.refl a)) look frames ok
    (show x.id = s from StepWalk.found_id look) owed rfl ?_ rfl mode rfl ?_ live rfl rfl (fun _ => rfl) owed mode
  · intro f' ctl' row adds
    exact row (fun q => Adds o q → Adds o ctl) (.finish _ id) adds
  · simp only [Machine.originOf, look, Strand.origin, frames]
  · intro Q fin
    cases fin
    assumption

/-- The step of a strand that owes nothing and runs no row adds no handle. -/
theorem idle [Code C P] {c : C} {env : Env} {x : Strand P} {s : StrandId} {es : List Effect}
    (look : a.strand? s = some x) (owed : x.pending = []) (mode : x.mode ≠ .run)
    (raw : stepStrand c env a s = .next n es) : Less o a n := by
  let c' : RootChanges.OneRow P := ⟨Code.entry c, .outside ""⟩
  have same : stepStrand c' env a s = .next n es := by
    obtain ⟨live, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
    cases look.symm.trans look'
    rw [← raw]
    simp only [stepStrand, live, look, active, room, owed, Bool.false_eq_true, ↓reduceIte]
    cases kind : x.mode with
    | run => exact absurd kind mode
    | joining | host | atomic => rfl
  have up : Up (P := P) (.goto (Code.entry c)) o a n := by
    refine (walk (o := o) c' env s (.goto (Code.entry c)) ?_).modes (.inl (.refl a)) look owed mode same
    intro f ctl' row
    exact row (fun _ => Adds o ctl' → Adds o _) (.outside _)
  rcases up with less | ⟨_, _, e⟩ | ⟨_, _, e⟩
  · exact less
  · cases e
  · cases e

/-- A step a strand owes adds no handle. -/
theorem owed {st : Strand P} {p : Pending} {es : List Effect} (ok : pendingStep a st p = .next n es) :
    Less o a n := by
  cases p with
  | release q w =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i m' _ done
    cases ok
    refine Less.trans ?_ (Less.of (m := m') rfl)
    unfold release at done
    split at done <;> try contradiction
    split at done
    · cases done
      exact .of ((ReplayOwed.emit_objects _ _ _).trans rfl)
    · cases done
      exact .of ((ReplayOwed.emit_objects _ _ _).trans rfl)
    · refine Less.trans ?_ (.handles done)
      split
      · exact .of ((ReplayOwed.emit_objects _ _ _).trans rfl)
      · exact .of ((ReplayOwed.emit_objects _ _ _).trans ((ReplayOwed.emit_objects _ _ _).trans rfl))
  | endOfLife i r =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i m' _ done
    cases ok
    refine Less.trans ?_ (Less.of (m := m') rfl)
    simp only [endOfLife] at done
    split at done <;> try contradiction
    rename_i ob found
    split at done <;> try contradiction
    have first : Less o a ((a.setObj i { ob with live := false }).emit st.id [.endOfLife i r.isSome]) :=
      (Less.set found (w := { ob with live := false }) fun _ => Nat.le_refl _).trans (.emit _ _ _)
    split at done
    · split at done <;> try contradiction
      cases done
      exact first
    · split at done <;> try contradiction
      split at done <;> try contradiction
      split at done <;> try contradiction
      cases done
      exact first.trans (.of ((ReplayOwed.emit_objects _ _ _).trans rfl))
  | drop act =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    cases ok
    exact .of ((show _ = (a.emit _ _).objects from rfl).trans (ReplayOwed.emit_objects _ _ _))

/-- An object's count of handles rises only at a row that shares the object
or begins a statement on it. -/
theorem rise [Code C P] {c : C} {env : Env} {src : StepSource} {b b' : Obj}
    (step : stepAt c env u src = some v) (before : u.obj? o = some b) (after : v.obj? o = some b')
    (more : b.handles < b'.handles) :
    ∃ x f fs s evs ctl, src = .strand x.id ∧ u.strand? x.id = some x ∧ x.mode = .run ∧ x.pending = [] ∧
      x.frames = f :: fs ∧ execRow x.reach (Code.rowAt c f.point f.act) u.store [] = .ok s evs ctl ∧
      stepBy c env u x.id = some v ∧ Adds o ctl := by
  have no : ¬ Less o u v := fun less => by
    obtain ⟨w, found, le⟩ := less b before
    cases Option.some.inj (found.symm.trans after)
    omega
  cases src with
  | terminate =>
    obtain ⟨_, _, _, _, objects, _⟩ := stepAt_terminate step
    exact absurd (Less.of objects) no
  | host y =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i made
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok w =>
      change (Except.ok (w.markHost u.trace.size) : Except String (Machine P)) = .ok _ at made
      cases made
      cases step
      exact absurd (((Less.emit _ _ _).trans (.pairs hpairs)).trans (.of rfl)) no
  | strand y =>
    have whole : stepBy c env u y = some v := step
    obtain ⟨n, e, raw⟩ := stepBy_next whole
    have eq := ReplaySteps.commitOf whole raw
    subst eq
    have no : ¬ Less o u n := fun less => no (less.trans (.of rfl))
    obtain ⟨live, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
    obtain ⟨_, id⟩ := Strands.strandAt_some look
    cases hp : x.pending with
    | cons p rest =>
      rw [stepStrand_pending live look active room hp] at raw
      exact absurd (owed raw) no
    | nil =>
      by_cases hm : x.mode = .run
      · cases frames : x.frames with
        | nil =>
          rw [stepStrand_row live look active room hp hm] at raw
          simp [rowStep, frames] at raw
        | cons f fs =>
          obtain ⟨s, evs, ctl, m₂, e', row, ctlStep, done⟩ := ReplaySteps.rowNext whole look hp hm frames
          have rowLook : (ReplaySteps.rowMachine u x.id s evs).strand? y = some x := by
            unfold Machine.strand?
            rw [ReplaySteps.rowMachine_strands]
            exact look
          have up := control (o := o) rowLook frames hp hm active rfl ctlStep
          refine ⟨x, f, fs, s, evs, ctl, by rw [id], by rw [id]; exact look, hm, hp, frames, row,
            by rw [id]; exact whole, ?_⟩
          refine up.resolve_left fun less => ?_
          have start : Less o u (ReplaySteps.rowMachine u x.id s evs) := by
            intro d found
            have same : ((ReplaySteps.rowMachine u x.id s evs).obj? o).map Obj.handles =
                (u.obj? o).map Obj.handles := by
              unfold ReplaySteps.rowMachine
              (rw [HeldLive.handles_noteClaims, HeldLive.obj?_emit]) <;> rfl
            rw [found] at same
            obtain ⟨d', found', eq⟩ := Option.map_eq_some_iff.mp same
            exact ⟨d', found', Nat.le_of_eq eq⟩
          obtain ⟨w, found, le⟩ := (start.trans less) b before
          have later : m₂.obj? o = some b' := by
            have now := after
            rw [done] at now
            exact now
          cases Option.some.inj (found.symm.trans later)
          omega
      · exact absurd (idle look hp hm raw) no

/-! ## The places of handles after a step a strand owes -/

/-- A write leaves a handle where one was, or below the place it wrote. -/
theorem put_leaf {s t : Store} {p q : Place} {w : Option Held} (put : s.put p w = some t)
    (leaf : HandleLeaves.Leaf t o q) : HandleLeaves.Leaf s o q ∨ p.covers q = true := by
  by_cases over : p.overlaps q = true
  · simp only [Place.overlaps, Bool.or_eq_true] at over
    rcases over with down | up
    · exact .inr down
    · refine .inr ?_
      rw [HandleLeaves.above put leaf up]
      exact ov_covers_refl _
  · have apart : p.overlaps q = false := by simpa using over
    refine .inl ?_
    unfold HandleLeaves.Leaf at leaf ⊢
    rwa [StateProof.get?_put_apart put apart] at leaf

/-- Nothing is below a place a write left empty. -/
theorem put_none_leaf {s t : Store} {p q : Place} (put : s.put p none = some t) (leaf : HandleLeaves.Leaf t o q) :
    HandleLeaves.Leaf s o q := by
  refine (put_leaf put leaf).resolve_right fun down => ?_
  obtain ⟨root, d, path⟩ := ov_covers_iff.mp down
  have gone := StorePut.get?_append t p d
  rw [StateProof.get?_put_self put] at gone
  have same : (⟨p.root, p.path ++ d⟩ : Place) = q := by
    obtain ⟨rr, rp⟩ := q
    dsimp only at root path
    rw [root, path]
  unfold HandleLeaves.Leaf at leaf
  rw [same, leaf] at gone
  cases d <;> cases gone

theorem drop_leaf {s : Store} {act : ActId} {q : Place} (leaf : HandleLeaves.Leaf (s.dropActivation act) o q) :
    HandleLeaves.Leaf s o q := by
  obtain ⟨r, path⟩ := q
  by_cases mine : ∃ name, r = .binding act name
  · obtain ⟨name, rfl⟩ := mine
    obtain ⟨w, found, _⟩ := rel_get?_owned leaf
    rw [FrameStep.root?_drop_self] at found
    cases found
  · have same := FrameStep.root?_drop_other s act (r := r) fun name e => mine ⟨name, e⟩
    unfold HandleLeaves.Leaf at leaf ⊢
    cases path with
    | nil =>
      simp only [Store.get?] at leaf ⊢
      exact same.symm.trans leaf
    | cons i path =>
      simp only [Store.get?] at leaf ⊢
      rw [same] at leaf
      exact leaf

/-- After a step a strand owes a handle lies where one lay, or under the root
of the place a close gives an object's state to. -/
theorem owedLeaf {st : Strand P} {p : Pending} {es : List Effect} {q : Place}
    (ok : pendingStep a st p = .next n es) (leaf : HandleLeaves.Leaf n.store o q) :
    HandleLeaves.Leaf a.store o q ∨ ∃ i d, p = .endOfLife i (some d) ∧ d.root = q.root := by
  cases p with
  | release r w =>
    refine .inl ?_
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i m' pend done
    cases ok
    replace leaf : HandleLeaves.Leaf m'.store o q := leaf
    unfold release at done
    split at done <;> try contradiction
    rename_i s _ put
    refine put_none_leaf put ?_
    split at done
    · cases done
      rwa [Machine.emit_store] at leaf
    · cases done
      rwa [Machine.emit_store] at leaf
    · have store := (ReplayOwed.ends done).store
      rw [store] at leaf
      split at leaf
      · rwa [Machine.emit_store] at leaf
      · rwa [Machine.emit_store, Machine.emit_store] at leaf
  | endOfLife i r =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i m' pend done
    cases ok
    replace leaf : HandleLeaves.Leaf m'.store o q := leaf
    simp only [endOfLife] at done
    split at done <;> try contradiction
    rename_i ob found
    split at done <;> try contradiction
    split at done
    · split at done <;> try contradiction
      cases done
      rw [Machine.emit_store] at leaf
      exact .inl leaf
    · rename_i d
      split at done <;> try contradiction
      split at done <;> try contradiction
      split at done <;> try contradiction
      rename_i s put
      cases done
      rw [Machine.emit_store] at leaf
      rcases put_leaf put leaf with was | down
      · refine .inl ?_
        have cut : ((a.setObj i { ob with live := false }).emit st.id [.endOfLife i true]).store.put
            ⟨ob.kind.root i, []⟩ none = some
              (((a.setObj i { ob with live := false }).emit st.id [.endOfLife i true]).store.setRoot
                (ob.kind.root i) none) := Store.put_root _ _ _
        have old := put_none_leaf cut was
        rw [Machine.emit_store] at old
        exact old
      · exact .inr ⟨i, d, rfl, (ov_covers_iff.mp down).1.symm⟩
  | drop act =>
    refine .inl ?_
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    cases ok
    replace leaf : HandleLeaves.Leaf ((a.emit st.id (activationEnd a act)).store.dropActivation act) o q := leaf
    rw [Machine.emit_store] at leaf
    exact drop_leaf leaf

/-! ## The handles held outside the store across a member's step -/

theorem sum_le {f g : Strand P → Nat} : ∀ {xs ys : List (Strand P)}, (xs.map Strand.id).Nodup →
    (∀ z ∈ xs, f z = 0 ∨ (z ∈ ys ∧ f z ≤ g z)) → (xs.map f).sum ≤ (ys.map g).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, nd, each => by
    have nd := List.nodup_cons.mp nd
    rcases each x List.mem_cons_self with zero | ⟨mem, le⟩
    · have rest := sum_le nd.2 fun z hz => each z (List.mem_cons_of_mem _ hz)
      simp only [List.map_cons, List.sum_cons, zero]
      omega
    · obtain ⟨l, r, split⟩ := List.append_of_mem mem
      have rest : (xs.map f).sum ≤ ((l ++ r).map g).sum := sum_le nd.2 fun z hz => by
        refine (each z (List.mem_cons_of_mem _ hz)).imp_right fun ⟨there, small⟩ => ⟨?_, small⟩
        rw [split] at there
        rcases List.mem_append.mp there with left | right
        · exact List.mem_append_left _ left
        · rcases List.mem_cons.mp right with same | right
          · exact absurd (same ▸ List.mem_map_of_mem hz) nd.1
          · exact List.mem_append_right _ right
      subst split
      simp only [List.map_append, List.map_cons, List.sum_cons, List.sum_append] at rest ⊢
      omega

/-- With distinct identities the record of an identity is the one listed. -/
theorem listed {xs : List (Strand P)} {z : Strand P} (nd : (xs.map Strand.id).Nodup) (mem : z ∈ xs) :
    xs.find? (·.id == z.id) = some z := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with same | old
    · rw [same, List.find?_cons_of_pos (by simp)]
    · have ne : x.id ≠ z.id := by
        intro e
        exact nd.1 (by rw [e]; exact List.mem_map_of_mem old)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih nd.2 old

theorem kids_mem {z : Strand P} {i : StrandId} :
    i ∈ StrandJoins.kids z ↔ i ∈ StrandOrigins.kidsOf z.frames z.mode := by
  unfold StrandJoins.kids StrandOrigins.kidsOf
  rw [List.mem_append, List.mem_append, or_comm]
  refine or_congr Iff.rfl ?_
  cases z.mode <;> exact Iff.rfl

/-- A strand that holds no object, has begun on none and has no result holds
no handle outside the store. -/
theorem part_none {xs : List StrandId} {z : Strand P} (result : z.result = none) (holding : z.holding = [])
    (begun : z.mode.begun o = false) : StrandCount.part xs z o = 0 := by
  unfold StrandCount.part StrandCount.mark
  rw [result, holding, begun]
  simp [HandleCount.heldCount]

/-- A step of a member leaves the handles held outside the store as they
are. -/
theorem memberHands [Code C P] {c : C} {env : Env} {last last' : Machine P} {src : StepSource} {x : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (before : Lineage.State c env last u) (after : Lineage.State c env last' v)
    (look : u.strand? src.concerns = some x) (isMember : x.member = true) :
    StrandCount.hands v.strands o = StrandCount.hands u.strands o := by
  have reach' : Reaches c env (Machine.start c) v := Lineage.append reach (.step _ _ _ src step (.refl _))
  by_cases live : src = .terminate
  · subst live
    rw [HeldLive.terminateStrands step]
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have nd := strandIds_nodup reach
  have nd' := strandIds_nodup reach'
  obtain ⟨x₁, X, look₁, here, keeps⟩ :=
    StepKeeps.kept inv.record (fun x hx => (StepKeeps.sound reach _ x hx).fit) step live
  obtain rfl : x₁ = x := Option.some.inj (look₁.symm.trans look)
  have idx : x₁.id = src.concerns := Lineage.foundId look
  have idX : X.id = src.concerns := Lineage.foundId here
  obtain ⟨x₂, _, look₂, moved⟩ :=
    (StrandOrigins.moved inv (StrandOrigins.everyone reach) step).resolve_left live
  obtain rfl : x₂ = x₁ := Option.some.inj (look₂.symm.trans look)
  have memberX : X.member = true := by
    rcases HeldLive.stepRecords step with ⟨x', X', look', _, here', fol, _⟩ | same
    · obtain rfl : x' = x₂ := Option.some.inj (look'.symm.trans look)
      obtain rfl : X' = X := Option.some.inj (here'.symm.trans here)
      exact fol.same.member.trans isMember
    · have old : u.strand? src.concerns = some X := (StrandOrigins.strand?_same same _).symm.trans here
      cases Option.some.inj (old.symm.trans look)
      exact isMember
  -- what the stepping member and a strand it starts count
  have own : ∀ {m : Machine P} {l : Machine P} {z : Strand P} {ks : List StrandId},
      Reaches c env (Machine.start c) m → Lineage.State c env l m → m.strand? z.id = some z →
      z.member = true → StrandCount.part ks z o = 0 := by
    intro m l z ks reach state hz isMember
    have ok := state.sound z hz
    refine part_none (StepKeeps.memberResult reach hz isMember) (ok.empty isMember) ?_
    cases mode : z.mode with
    | atomic t h seen next =>
      have no := (ok.atomic t h seen next mode).1
      rw [isMember] at no
      cases no
    | run | joining | host => rfl
  -- no context lies below the member
  have below : ∀ {z : Strand P}, u.strand? z.id = some z → z.member = false → ¬ src.concerns <+: z.id := by
    intro z hz context pre
    obtain ⟨w, hw, no⟩ := before.contexts z hz context _ ⟨x₂, look⟩ pre
    cases Option.some.inj (hw.symm.trans look)
    rw [isMember] at no
    cases no
  have oldKid : ∀ {z : Strand P}, u.strand? z.id = some z → z.member = false →
      z.id ∉ StrandJoins.kids x₂ := by
    intro z hz context kid
    obtain ⟨org, j, eq, owner⟩ := (StepKeeps.sound reach _ _ look).kids _ (kids_mem.mp kid)
    exact below hz context (eq ▸ owner.under.trans (List.prefix_append _ _))
  have newKid : ∀ {z : Strand P}, u.strand? z.id = some z → z.member = false → z.id ∉ StrandJoins.kids X := by
    intro z hz context kid
    rcases keeps.kids _ (kids_mem.mp kid) with old | ⟨j, eq⟩
    · exact oldKid hz context (kids_mem.mpr old)
    · have under := (before.get look).owner.under
      rw [idx] at under
      exact below hz context (eq ▸ under.trans (List.prefix_append _ _))
  -- the other strands
  have stays : ∀ {z : Strand P}, z ∈ u.strands → z.id ≠ src.concerns → z ∈ v.strands := by
    intro z mem ne
    have hz : u.strand? z.id = some z := listed nd mem
    have same : v.strand? z.id = u.strand? z.id := by
      by_cases eq : v.strand? z.id = u.strand? z.id
      · exact eq
      · have gone := ((frameRecords C P c env u v src reach step).1 z.id ne eq).1
        rw [hz] at gone
        cases gone
    exact List.mem_of_find?_eq_some (same.trans hz)
  have others : ∀ {z : Strand P}, z ∈ v.strands → z.id ≠ src.concerns →
      z ∈ u.strands ∨ StrandOrigins.Begun v z.id z := fun mem ne =>
    (moved.others _ _ ne (listed nd' mem)).imp List.mem_of_find?_eq_some And.left
  have claimedSame : ∀ {z : Strand P}, u.strand? z.id = some z → z.member = false →
      (z.id ∈ StrandJoins.claimed u.strands ↔ z.id ∈ StrandJoins.claimed v.strands) := by
    intro z hz context
    unfold StrandJoins.claimed
    rw [List.mem_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨w, mem, kid⟩
      by_cases eq : w.id = src.concerns
      · have found : u.strand? w.id = some w := listed nd mem
        rw [eq, look] at found
        cases Option.some.inj found
        exact absurd kid (oldKid hz context)
      · exact ⟨w, stays mem eq, kid⟩
    · rintro ⟨w, mem, kid⟩
      by_cases eq : w.id = src.concerns
      · have found : v.strand? w.id = some w := listed nd' mem
        rw [eq, here] at found
        cases Option.some.inj found
        exact absurd kid (newKid hz context)
      · rcases others mem eq with old | begun
        · exact ⟨w, old, kid⟩
        · obtain ⟨p, frames⟩ := begun.frames
          rw [kids_mem, frames, begun.mode] at kid
          cases kid
  have partSame : ∀ {z : Strand P}, z ∈ u.strands → z.id ≠ src.concerns →
      StrandCount.part (StrandJoins.claimed u.strands) z o = StrandCount.part (StrandJoins.claimed v.strands) z o := by
    intro z mem ne
    have hz : u.strand? z.id = some z := listed nd mem
    have hz' : v.strand? z.id = some z := listed nd' (stays mem ne)
    cases context : z.member with
    | true => rw [own reach before hz context, own reach' after hz' context]
    | false =>
      unfold StrandCount.part
      simp only [claimedSame hz context]
  unfold StrandCount.hands
  refine Nat.le_antisymm (sum_le nd' fun z mem => ?_) (sum_le nd fun z mem => ?_)
  · by_cases eq : z.id = src.concerns
    · have found : v.strand? z.id = some z := listed nd' mem
      refine .inl (own reach' after found ?_)
      rw [eq, here] at found
      cases Option.some.inj found
      exact memberX
    · rcases others mem eq with old | begun
      · exact .inr ⟨old, Nat.le_of_eq (partSame old eq).symm⟩
      · by_cases old : z ∈ u.strands
        · exact .inr ⟨old, Nat.le_of_eq (partSame old eq).symm⟩
        · refine .inl (part_none begun.result ?_ (by rw [begun.mode]; rfl))
          rcases HeldLive.stepRecords step with ⟨x', X', _, _, here', _, all⟩ | same
          · rcases all z mem with was | rfl | born
            · exact absurd was old
            · exact absurd (Lineage.foundId here') eq
            · exact born.holding
          · exact absurd (same ▸ mem) old
  · by_cases eq : z.id = src.concerns
    · have found : u.strand? z.id = some z := listed nd mem
      refine .inl (own reach before found ?_)
      rw [eq, look] at found
      cases Option.some.inj found
      exact isMember
    · exact .inr ⟨stays mem eq, Nat.le_of_eq (partSame mem eq)⟩

end StepHandles
end Kernel
