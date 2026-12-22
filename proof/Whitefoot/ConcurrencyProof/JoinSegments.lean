import Whitefoot.ConcurrencyProof.JoinStart
import Whitefoot.ConcurrencyProof.FrameStep

/-! # Replay in entry order and the accumulated values (#1163)

`memberJoinSegments` proves `MemberJoinSegments` of `ConcurrencyLemmas.lean`.
From the isolated launch it replays the children one at a time in entry
order with `MemberJoinReplay`. Each child starts from the actual launch store
with its copies set to the values its targets hold at the cut, a legal start
of `MemberSite.Contributions`. The cut's inputs compare the cut with the
actual launch at the accesses of the child's isolated return; they move to
the varied start once, since the two starts differ only at the child's
copies. The child's contribution relates its two returns, the replay puts
the varied return's copies at the targets, and each link of `JoinPrefix`
follows by rewriting.

A target exists at the next cut where the child's copy exists at its varied
return. That copy exists because the child's first activation is still there
at its return: started from a value at every copy, the child leaves a value
at each (`Family.Leaves`), and a binding that holds a value belongs to an
activation that exists (`FrameStep.Inv`). The returns from the two starts
have the same activations.
-/

namespace Kernel

namespace Segments

variable {C P Q : Type}

/-! ## A varied start -/

/-- The store with copy `i` of activation `(z, 0)` set to `init i` for every
`i < n`, as `MemberSite.CopyStarts` writes a varied start. -/
def copyStore (s : Store) (z : StrandId) (init : Nat → Option Held) (n : Nat) : Store :=
  (List.range n).foldl (fun store i => store.setRoot (copyPlace (z, 0) i).root (init i)) s

section
variable {s : Store} {z : StrandId} {init : Nat → Option Held} {n : Nat}

theorem copyStore_succ (s : Store) (z : StrandId) (init : Nat → Option Held) (n : Nat) :
    copyStore s z init (n + 1) =
      (copyStore s z init n).setRoot (copyPlace (z, 0) n).root (init n) := by
  simp only [copyStore, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem copyStore_acts : (copyStore s z init n).acts = s.acts := by
  induction n with
  | zero => simp [copyStore]
  | succ n ih => rw [copyStore_succ, FrameStep.setRoot_acts, ih]

theorem copyStore_rootExists (r : Root) : (copyStore s z init n).rootExists r = s.rootExists r := by
  induction n with
  | zero => simp [copyStore]
  | succ n ih => rw [copyStore_succ, FrameStep.rootExists_setRoot, ih]

theorem copyRoot_inj {a : ActId} {i j : Nat} (h : (copyPlace a i).root = (copyPlace a j).root) :
    i = j := by
  obtain ⟨_, names⟩ := Root.binding.inj h
  exact Nat.repr_inj.mp ((String.append_right_inj copyPrefix).mp names)

theorem copyStore_root_other {r : Root} (away : ∀ j, j < n → r ≠ (copyPlace (z, 0) j).root) :
    (copyStore s z init n).root? r = s.root? r := by
  induction n with
  | zero => simp [copyStore]
  | succ n ih =>
    rw [copyStore_succ, Store.root?_setRoot_other _ _ (away n (Nat.lt_succ_self n))]
    exact ih (fun j lt => away j (Nat.lt_succ_of_lt lt))

theorem copyStore_get_copy {i : Nat} (lt : i < n) :
    (copyStore s z init n).get? (copyPlace (z, 0) i) = init i := by
  induction n with
  | zero => exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    show (copyStore s z init (n + 1)).root? (copyPlace (z, 0) i).root = init i
    rw [copyStore_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · rw [Store.root?_setRoot_other _ _ (fun e => Nat.ne_of_lt lt (copyRoot_inj e))]
      exact ih lt
    · exact Store.root?_setRoot_self _ _ _

/-- A value set at a binding of an activation that exists keeps every
binding's value bound to an existing activation. -/
theorem setRoot_bound_act {t : Store} (bound : FrameStep.Bound t) {act : ActId} {name : String}
    (h : Option Held) (mem : act ∈ t.acts) : FrameStep.Bound (t.setRoot (.binding act name) h) := by
  intro a x hs
  rw [FrameStep.setRoot_acts]
  rcases Classical.em (Root.binding a x = Root.binding act name) with e | e
  · obtain ⟨rfl, -⟩ := Root.binding.inj e
    exact mem
  · rw [Store.root?_setRoot_other _ _ e] at hs
    exact bound a x hs

theorem copyStore_bound (bound : FrameStep.Bound s) (mem : (z, 0) ∈ s.acts) (n : Nat) :
    FrameStep.Bound (copyStore s z init n) := by
  induction n with
  | zero => simpa [copyStore] using bound
  | succ n ih =>
    rw [copyStore_succ]
    exact setRoot_bound_act ih _ (by rw [copyStore_acts]; exact mem)

end

theorem copyStarts (i : Nat) : (copyName i).startsWith copyPrefix = true := by
  rw [copyName, String.startsWith_string_iff, String.toList_append]
  exact ⟨_, rfl⟩

/-- A program name is no copy's. -/
theorem notCopy {a a' : ActId} {name : String} (plain : name.startsWith copyPrefix = false)
    (j : Nat) : (Place.binding a name).root ≠ (copyPlace a' j).root := by
  intro e
  obtain ⟨_, hn⟩ := Root.binding.inj e
  have h := copyStarts j
  rw [← hn, plain] at h
  cases h

/-- A copy exists while its activation does. -/
theorem copyExists {t : Store} {a : ActId} (h : a ∈ t.acts) (i : Nat) :
    t.placeExists (copyPlace a i) = true := by
  simp [Store.placeExists, Store.rootExists, copyPlace, Place.binding, h]

/-! ## Legal starts -/

/-- A legal start of a member's copy of a cell of family `f` at the values
`T` (`MemberSite.CopyStarts`). -/
def Legal (T : Owned → Prop) (f : Family) (w : Option Held) : Prop :=
  f.Starts T w ∧ (w = none ∨ ∃ v, w = some (.owned v) ∧ T v)

/-- A value of the cell's type for each family: an operation's identity, a
mark's constant. -/
def sample : Family → Owned
  | .op identity _ => identity
  | .mark constant => constant

/-- A value at every copy. -/
def sampleInit (cells : List Cell) (j : Nat) : Option Held :=
  (cells[j]?).map fun cl => .owned (sample cl.family)

/-- Each copy starts from what its target holds at the cut `q`. -/
def entryInit (b : MemberSite P) (q : Machine P) (j : Nat) : Option Held :=
  (b.cells[j]?).bind fun cl => q.store.get? (b.starter.reached cl.cell)

theorem legal_of_holds {T : Owned → Prop} {f : Family} {w : Option Held} (holds : f.Holds T w)
    (mark : ∀ v, f = .mark v → w = none ∨ ∃ x, w = some (.owned x) ∧ T x) : Legal T f w := by
  cases f with
  | mark v => exact ⟨trivial, mark v rfl⟩
  | op identity combine =>
    rcases w with _ | ⟨x | _ | _⟩
    · exact (holds : False).elim
    · exact ⟨holds, .inr ⟨x, rfl, holds⟩⟩
    · exact (holds : False).elim
    · exact (holds : False).elim

/-- A member started from a value leaves a value. -/
theorem leaves_isSome {T : Owned → Prop} {f : Family} {w₁ w₂ e₁ e₂ : Option Held}
    (hw : w₂.isSome = true) (h : f.Leaves T w₁ w₂ e₁ e₂) : e₂.isSome = true := by
  cases f with
  | mark constant =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact hw
  | op identity combine =>
    rcases w₁ with _ | ⟨u₁ | _ | _⟩ <;> rcases w₂ with _ | ⟨u₂ | _ | _⟩ <;>
      first
      | exact (h : False).elim
      | (obtain ⟨_, _, _, rfl⟩ := h; rfl)

/-- A member started from a legal value leaves one: an operation's row is
closed on its type, and a mark writes a value of the cell's type. -/
theorem leaves_legal {T : Owned → Prop} {f : Family} {w₁ w₂ e₁ e₂ : Option Held}
    (lawful : f.Lawful T) (mark : ∀ v, f = .mark v → T v) (legal : Legal T f w₂)
    (h : f.Leaves T w₁ w₂ e₁ e₂) : Legal T f e₂ := by
  cases f with
  | mark constant =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨trivial, .inr ⟨_, rfl, mark constant rfl⟩⟩
    · exact legal
  | op identity combine =>
    rcases w₁ with _ | ⟨u₁ | _ | _⟩ <;> rcases w₂ with _ | ⟨u₂ | _ | _⟩ <;>
      first
      | exact (h : False).elim
      | (obtain ⟨d, td, _, rfl⟩ := h
         have closed : T (combine u₂ d) := lawful.2.1 u₂ d legal.1 td
         exact ⟨closed, .inr ⟨_, rfl, closed⟩⟩)

/-- What the launch row lists of a mark: its constant is of the cell's type,
and so is what the target holds. -/
theorem markTargets {b : MemberSite P} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
    (targets : b.Targets V den T) {cl : Cell} (mem : cl ∈ b.cells) {w : Owned}
    (hf : cl.family = .mark w) :
    T cl.cell w ∧ (b.store.get? (b.starter.reached cl.cell) = none ∨
      ∃ x, b.store.get? (b.starter.reached cl.cell) = some (.owned x) ∧ T cl.cell x) := by
  have h := (targets.2 cl mem).1
  rw [hf] at h
  exact h

/-! ## The children and the starter's record -/

theorem dropAt {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    l.drop k = x :: l.drop (k + 1) := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons lt, e]

theorem atLength {α : Type} (l : List α) (x : α) (r : List α) : (l ++ x :: r)[l.length]? = some x := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using ih

theorem if_prefix {α : Type} {z o : StrandId} {x y : α} (h : z <+: o) :
    (if z.isPrefixOf o then x else y) = x := by
  simp [List.isPrefixOf_iff_prefix.mpr h]

theorem if_apart {α : Type} {z o : StrandId} {x y : α} (h : ¬ z <+: o) :
    (if z.isPrefixOf o then x else y) = y := by
  have e : ¬ z.isPrefixOf o = true := fun e => h (List.isPrefixOf_iff_prefix.mp e)
  simp [e]

section
variable {b : MemberSite P} {ids : List StrandId} {n after : Machine P}

/-- Each child extends the launching frame's origin by one index. -/
theorem idLength (h : JoinLaunch b ids n after) {z : StrandId} (hz : z ∈ ids) :
    z.length = b.frame.origin.length + 1 := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [h.size] at lt
  obtain ⟨entry, args, ha⟩ : ∃ entry args, b.entries[j]? = some (entry, args) :=
    ⟨b.entries[j].1, b.entries[j].2, List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := h.stack
  rw [(indexed j z entry args hj ha).1]
  simp

/-- Two children under one origin are the same child. -/
theorem sibling (h : JoinLaunch b ids n after) {z w o : StrandId} (hz : z ∈ ids) (hw : w ∈ ids)
    (zo : z <+: o) (wo : w <+: o) : z = w := by
  have e : z.length = w.length := by rw [idLength h hz, idLength h hw]
  exact Lineage.equal (Lineage.shorter zo wo (Nat.le_of_eq e)) (Nat.le_of_eq e.symm)

end

theorem objectReleaseAt_congr {u v : Machine P} (trace : v.trace = u.trace)
    (objects : v.objects = u.objects) (i : Nat) : v.objectReleaseAt i = u.objectReleaseAt i := by
  cases u
  cases v
  dsimp only at trace objects
  subst trace
  subst objects
  rfl

theorem memberControl_of {m n : Machine P} {t s : Strand P} (frames : t.frames = s.frames)
    (completed : t.completed = false) (sCompleted : s.completed = false) (reach : t.reach = s.reach)
    (pending : t.pending = []) (sPending : s.pending = []) (mode : t.mode = .run)
    (sMode : s.mode = .run) (id : t.id = s.id) (member : t.member = true)
    (sMember : s.member = true) (result : t.resultTo = none) (sResult : s.resultTo = none) :
    MemberControl m n t s :=
  ⟨frames, completed.trans sCompleted.symm, reach, by simp [pending, sPending],
    by simp [sPending], mode, sMode, id, member, sMember, result, sResult⟩

section
variable [Code C P] {c : C} {env : Env}

theorem weaken {s : StrandId} {inside inside' : Machine P → Prop} {a b : Machine P}
    (h : ∀ x, inside x → inside' x) (path : StepsAlone c env s inside a b) :
    StepsAlone c env s inside' a b := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ here move _ ih => exact .step _ _ _ (h _ here) move ih

/-- A completed child that started from its actual copies still has its
first activation: started instead from a value at every copy, it leaves a
value at each, which a binding holds only while its activation exists, and
the two returns have the same activations. A transfer from the child's first
frame, which would end it, is not made by a member PAR-1 lets overlap
(`StepsFaithful.firstFrame`, `Turn.firstFrameKept`); the contribution here
says it of the isolated run. -/
theorem firstKept {b : MemberSite P} {T : Place → Owned → Prop} {z : StrandId} {key : MemberKey}
    {u : Machine P} {tc : Strand P} {i : Nat} {cl : Cell}
    (contributions : b.Contributions c env T) (born : (z, key) ∈ b.start.members)
    (fresh : (z, key) ∉ b.before.members) (inv : FrameStep.Inv b.start)
    (inStart : (z, 0) ∈ b.start.store.acts)
    (samples : ∀ (j : Nat) (cl : Cell), b.cells[j]? = some cl →
      Legal (T cl.cell) cl.family (some (.owned (sample cl.family))))
    (alone : StepsAlone c env.solo z (fun _ => True) b.start u)
    (hu : u.strand? z = some tc) (finished : tc.completed = true) (hi : b.cells[i]? = some cl) :
    (z, 0) ∈ u.store.acts := by
  obtain ⟨_, actual, run⟩ := contributions z key born fresh
  have legal : b.CopyStarts T z (copyStore b.start.store z (sampleInit b.cells) b.cells.length) := by
    refine ⟨.inr ⟨sampleInit b.cells, rfl⟩, fun j cl' hj => ?_⟩
    show Legal (T cl'.cell) cl'.family
      ((copyStore b.start.store z (sampleInit b.cells) b.cells.length).get? (copyPlace (z, 0) j))
    rw [copyStore_get_copy (List.getElem?_eq_some_iff.mp hj).1]
    have e : sampleInit b.cells j = some (.owned (sample cl'.family)) := by simp [sampleInit, hj]
    rw [e]
    exact samples j cl' hj
  obtain ⟨_, v, path, _, _, _, _, acts, _, _, leaves⟩ := run _ _ actual legal u alone
  have filled : (v.store.get? (copyPlace (z, 0) i)).isSome = true := by
    refine leaves_isSome ?_ (leaves tc hu finished i cl hi)
    rw [copyStore_get_copy (List.getElem?_eq_some_iff.mp hi).1]
    simp [sampleInit, hi]
  have reached : FrameStep.Inv v := by
    refine FrameStep.inv_reaches path.reaches ?_
    refine ⟨inv.record, copyStore_bound inv.bound inStart _, fun act h => inv.acts act ?_,
      inv.ids, inv.frames, inv.first⟩
    rw [← copyStore_acts (s := b.start.store) (z := z) (init := sampleInit b.cells)
      (n := b.cells.length)]
    exact h
  rw [← acts]
  exact reached.bound (z, 0) (copyName i) filled

end

/-- A cut of the replay in entry order: `done` replayed and `rest` to come,
at `q`. The starter runs the frames of `rest` above the continuation, the
counts are the actual ones under each replayed child and the launch's
elsewhere, and each target exists and holds a legal start for the next
child's copy. -/
structure ReplayCut [Code C P] (c : C) (env : Env) (T : Place → Owned → Prop) (m : Machine P)
    (st : Strand P) (b : MemberSite P) (ids : List StrandId) (after : Machine P) (t₀ : Strand P)
    (frames resume : List (Frame P)) (done rest : List StrandId) (q : Machine P) : Prop where
  chain : JoinPrefix c env T m st b ids after done rest q
  parts : ids = done ++ rest
  path : StepsAlone c env.solo b.starter.id
    (fun a => ∀ z ∈ rest, ¬ z <+: a.originOf b.starter.id) after q
  stack : ∃ steps, q.strand? b.starter.id =
    some { t₀ with frames := frames.drop done.length ++ resume, steps }
  inside : ∀ o, (∃ z ∈ done, z <+: o) → q.counts o = m.counts o
  outside : ∀ o, (∀ z ∈ done, ¬ z <+: o) → q.counts o = after.counts o
  present : ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl →
    q.store.placeExists (b.starter.reached cl.cell) = true
  legal : ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl →
    Legal (T cl.cell) cl.family (q.store.get? (b.starter.reached cl.cell))

end Segments

open Segments in
theorem memberJoinSegments : MemberJoinSegments := by
  intro replay begun _ C P Q _ c env J V den T m y k st b ids n start after next t ctx inputs
  have started := begun C P Q c env J V den T m y k st b ids n start after next t ctx
  have places := memberPlacesStable_of memberPlaceFrame memberLineage memberPlaceSources
    memberOrdinaryPlaces memberObjectPlaces
  obtain ⟨t₀, frames, callers, starterFrames, ht₀, t₀frames, t₀reach, t₀mode, t₀pending, t₀done,
    framesLen, indexed⟩ := ctx.launched.stack
  obtain ⟨resume, hresume⟩ : ∃ r : List (Frame P), r = { b.frame with point := b.next } :: callers :=
    ⟨_, rfl⟩
  rw [← hresume] at t₀frames
  obtain ⟨siteTargets, contributions⟩ := ctx.facts.sites b ctx.ready.wait.launch
  obtain ⟨reached, _, _, _, _, _, _, occStep, _⟩ := ctx.ready.wait.launch
  have invStart : FrameStep.Inv b.start :=
    FrameStep.inv_reaches (.step _ _ _ (.strand _) occStep (.refl _))
      (FrameStep.inv_reaches reached (FrameStep.inv_start c))
  have reach : ∀ p, st.reached p = b.starter.reached p := fun p => by
    simp only [Strand.reached, ctx.available.reach]
  have samples : ∀ (j : Nat) (cl : Cell), b.cells[j]? = some cl →
      Legal (T cl.cell) cl.family (some (.owned (sample cl.family))) := by
    intro j cl hj
    have mem := List.mem_of_getElem? hj
    have lawful := (ctx.available.targets cl mem).1
    cases hf : cl.family with
    | op identity combine =>
      rw [hf] at lawful
      exact ⟨lawful.1, .inr ⟨_, rfl, lawful.1⟩⟩
    | mark w =>
      have tw := (markTargets siteTargets mem hf).1
      exact ⟨trivial, .inr ⟨_, rfl, tw⟩⟩
  -- The cut at the launch.
  have base : ReplayCut c env T m st b ids after t₀ frames resume [] ids after := {
    chain := .launch
    parts := (List.nil_append ids).symm
    path := .refl _
    stack := ⟨t₀.steps, by rw [List.length_nil, List.drop_zero, ← t₀frames]; exact ht₀⟩
    inside := fun _ ⟨_, hz, _⟩ => by simp at hz
    outside := fun _ _ => rfl
    present := fun i cl hi => by
      have h := (started.initial i cl hi).2
      rwa [reach] at h
    legal := fun i cl hi => by
      have mem := List.mem_of_getElem? hi
      obtain ⟨_, holds, same, _, _⟩ := ctx.available.targets cl mem
      have init := (started.initial i cl hi).1
      rw [reach] at init holds same
      rw [← init]
      refine legal_of_holds holds fun w hf => ?_
      rw [same.2 _ (ov_covers_refl _)]
      exact (markTargets siteTargets mem hf).2 }
  -- One more child.
  have extend : ∀ (done : List StrandId) (z : StrandId) (rest : List StrandId) (q : Machine P),
      ReplayCut c env T m st b ids after t₀ frames resume done (z :: rest) q →
      ∃ out, ReplayCut c env T m st b ids after t₀ frames resume (done ++ [z]) rest out := by
    intro done z rest q cut
    obtain ⟨steps, hq⟩ := cut.stack
    have nd : List.Pairwise (· ≠ ·) (done ++ z :: rest) := by
      rw [← cut.parts]
      exact ctx.launched.distinct
    obtain ⟨_, ndRest, cross⟩ := List.pairwise_append.mp nd
    have notDone : z ∉ done := fun hd => cross z hd z (by simp) rfl
    have notRest : z ∉ rest := fun hr => (List.pairwise_cons.mp ndRest).1 z hr rfl
    have inIds : ∀ x, x ∈ done ∨ x ∈ z :: rest → x ∈ ids := fun x hx => by
      rw [cut.parts]
      exact List.mem_append.mpr hx
    have hz : z ∈ ids := inIds z (.inr (by simp))
    -- The child's actual position and its contribution.
    obtain ⟨child, key, u, childDone, _, fresh, pos, copies⟩ := ctx.available.children z hz
    obtain ⟨tc, hu, uctl, _⟩ := pos.control
    have tcDone : tc.completed = true := uctl.2.1.symm.trans childDone
    obtain ⟨_, _, _, _, _, _, born, _⟩ := pos.birth
    obtain ⟨initCopies, actual, run⟩ := contributions z key born fresh
    obtain ⟨⟨actIn, argsIn, ordAccess⟩, objectIn⟩ := inputs done z rest q cut.chain child key u pos
    -- Its entry and its frame on the starter's stack.
    have hk : ids[done.length]? = some z := by
      rw [cut.parts]
      exact atLength done z rest
    have klt : done.length < b.entries.length := by
      rw [← ctx.launched.size]
      exact (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨entry, args, ha⟩ : ∃ entry args, b.entries[done.length]? = some (entry, args) :=
      ⟨b.entries[done.length].1, b.entries[done.length].2,
        List.getElem?_eq_some_iff.mpr ⟨klt, rfl⟩⟩
    obtain ⟨_, hframe, _, _, _, _, inStart, _, ⟨ch, hch, _, chFrames, _⟩, _⟩ :=
      indexed done.length z entry args hk ha
    -- The varied start: each copy holds what its target holds at the cut.
    obtain ⟨varied, hvaried⟩ :
        ∃ s : Store, s = copyStore b.start.store z (entryInit b q) b.cells.length := ⟨_, rfl⟩
    have variedCopy : ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl →
        varied.get? (copyPlace (z, 0) i) = q.store.get? (b.starter.reached cl.cell) := by
      intro i cl hi
      rw [hvaried, copyStore_get_copy (List.getElem?_eq_some_iff.mp hi).1]
      simp [entryInit, hi]
    have variedAgrees : ∀ p : Place,
        (∀ j, j < b.cells.length → p.root ≠ (copyPlace (z, 0) j).root) →
        PlaceAgrees b.start.store varied p := by
      intro p away
      rw [hvaried]
      exact PlaceFrame.by_root (copyStore_rootExists _).symm (copyStore_root_other away).symm
    have variedLegal : b.CopyStarts T z varied := by
      refine ⟨.inr ⟨entryInit b q, hvaried⟩, fun i cl hi => ?_⟩
      show Legal (T cl.cell) cl.family (varied.get? (copyPlace (z, 0) i))
      rw [variedCopy i cl hi]
      exact cut.legal i cl hi
    obtain ⟨_, v, vpath, strand', trace', origins', objects', acts', other', _, leaves⟩ :=
      run _ _ actual variedLegal u pos.alone
    have contribution : JoinContribution b T z b.start.store varied u v :=
      ⟨strand', trace', origins', objects', acts', other', fun i cl hi => leaves tc hu tcDone i cl hi⟩
    have leavesAt : ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl →
        cl.family.Leaves (T cl.cell) (b.start.store.get? (copyPlace (z, 0) i))
          (varied.get? (copyPlace (z, 0) i)) (u.store.get? (copyPlace (z, 0) i))
          (v.store.get? (copyPlace (z, 0) i)) :=
      fun i cl hi => leaves tc hu tcDone i cl hi
    have release : ∀ i, v.objectReleaseAt i = u.objectReleaseAt i :=
      objectReleaseAt_congr trace' objects'
    have vcounts : ∀ o, v.counts o = u.counts o := fun o => by
      simp only [Machine.counts, origins']
    -- The replay of this child from the cut.
    have input : JoinReplayInput c env T b ids after z varied v q
        { t₀ with frames := frames.drop done.length ++ resume, steps }
        (frames.drop (done.length + 1) ++ resume) := {
      child := hz
      legal := variedLegal
      isolated := vpath
      complete := ⟨tc, strand'.trans hu, tcDone⟩
      earlier := weaken (fun _ h => h z (by simp)) cut.path
      running := ⟨hq, t₀mode, t₀pending, t₀done, t₀reach⟩
      frame := ⟨by rw [hresume]; simp, ch, _, hch, chFrames, by
        show frames.drop done.length ++ resume = _ :: (frames.drop (done.length + 1) ++ resume)
        rw [dropAt hframe, List.cons_append]⟩
      counts := fun o zo => (cut.outside o fun x hx xo =>
          notDone (sibling ctx.launched (inIds x (.inl hx)) hz xo zo ▸ hx)).trans
        (started.fresh z hz o zo)
      arguments := ⟨actIn, fun name plain => (argsIn name plain).trans
        ((variedAgrees (Place.binding (z, 0) name) fun j _ => notCopy plain j).2 _
          (ov_covers_refl _))⟩
      copies := fun i cl hi => ⟨cut.present i cl hi, (variedCopy i cl hi).symm⟩
      places := fun i e a le he kind hrel away lives => by
        rw [trace'] at he
        rw [release] at hrel
        refine PlaceFrame.chain ?_ (variedAgrees a.place away)
        rcases Classical.em (OrdinaryRoot a.place.root) with ord | ord
        · exact ordAccess i e a le he kind hrel ord away
        · exact objectIn i e a le he kind hrel ord lives }
    obtain ⟨out, replayed⟩ := replay C P Q c env J V den T m ctx.facts y k st b ids n start after
      ctx.ready ctx.paused ctx.launch ctx.launched z varied v q _ _ input
    -- Each target's link across the child's frames.
    have links : ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl →
        let p := st.reached cl.cell
        cl.family.Leaves (T cl.cell) cl.family.initialCopy (q.store.get? p)
          (m.store.get? (copyPlace (z, 0) i)) (out.store.get? p) := by
      intro i cl hi
      have h := leavesAt i cl hi
      have mu : m.store.get? (copyPlace (z, 0) i) = u.store.get? (copyPlace (z, 0) i) :=
        (copies i cl hi).1
      rw [initCopies i cl hi, variedCopy i cl hi, ← mu, ← replayed.targets i cl hi] at h
      show cl.family.Leaves (T cl.cell) cl.family.initialCopy (q.store.get? (st.reached cl.cell))
        (m.store.get? (copyPlace (z, 0) i)) (out.store.get? (st.reached cl.cell))
      rw [reach]
      exact h
    have kept : ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl → (z, 0) ∈ v.store.acts :=
      fun i cl hi => by
        rw [acts']
        exact firstKept contributions born fresh invStart inStart samples pos.alone hu tcDone hi
    have before : StepsAlone c env.solo b.starter.id
        (fun a => ∀ x ∈ rest, ¬ x <+: a.originOf b.starter.id) after q :=
      weaken (fun _ h x hx => h x (List.mem_cons_of_mem _ hx)) cut.path
    have during : StepsAlone c env.solo b.starter.id
        (fun a => ∀ x ∈ rest, ¬ x <+: a.originOf b.starter.id) q out :=
      weaken (fun _ zo x hx xo => notRest (sibling ctx.launched hz
        (inIds x (.inr (List.mem_cons_of_mem _ hx))) zo xo ▸ hx)) replayed.path
    refine ⟨out, {
      chain := .extend done rest z q child key u varied v _ _ out cut.chain pos input contribution
        replayed links
      parts := by rw [cut.parts]; simp
      path := before.trans during
      stack := by
        obtain ⟨s', hs'⟩ := replayed.stack
        refine ⟨s', ?_⟩
        rw [List.length_append, List.length_singleton]
        exact hs'
      inside := fun o ⟨x, hx, xo⟩ => by
        rw [replayed.counts o]
        rcases List.mem_append.mp hx with old | new
        · have apart : ¬ z <+: o := fun zo =>
            notDone (sibling ctx.launched hz (inIds x (.inl old)) zo xo ▸ old)
          rw [if_apart apart]
          exact cut.inside o ⟨x, old, xo⟩
        · have e : x = z := List.mem_singleton.mp new
          rw [e] at xo
          rw [if_prefix xo, vcounts]
          exact (pos.counts o xo).symm
      outside := fun o away => by
        rw [replayed.counts o, if_apart (away z (by simp))]
        exact cut.outside o fun x hx => away x (List.mem_append_left _ hx)
      present := fun i cl hi => by
        rw [replayed.present i cl hi]
        exact copyExists (kept i cl hi) i
      legal := fun i cl hi => by
        rw [replayed.targets i cl hi]
        have mem := List.mem_of_getElem? hi
        refine leaves_legal (ctx.available.targets cl mem).1
          (fun w hf => (markTargets siteTargets mem hf).1) ?_ (leavesAt i cl hi)
        rw [variedCopy i cl hi]
        exact cut.legal i cl hi }⟩
  -- Every child in entry order.
  have finish : ∀ (rest done : List StrandId) (q : Machine P),
      ReplayCut c env T m st b ids after t₀ frames resume done rest q →
      ∃ u, ReplayCut c env T m st b ids after t₀ frames resume ids [] u := by
    intro rest
    induction rest with
    | nil =>
      intro done q cut
      have e : done = ids := by rw [cut.parts, List.append_nil]
      rw [e] at cut
      exact ⟨q, cut⟩
    | cons z rest ih =>
      intro done q cut
      obtain ⟨out, next⟩ := extend done z rest q cut
      exact ih _ _ next
  obtain ⟨u, cut⟩ := finish ids [] after base
  obtain ⟨s', hs⟩ := cut.stack
  have dropAll : frames.drop ids.length = [] := by
    rw [← framesLen]
    simp
  -- The starter's record at the launch and at the reduction.
  obtain ⟨tt, htt, ⟨_, _, _, _, _, _, _, _, sMember, tMember, sResult, tResult⟩, _⟩ :=
    ctx.paused.control
  obtain ⟨after', t', x, step', ht', hx, xMember, xResult⟩ :=
    Launch.launchRecord memberFactsRestrict places ctx.facts ctx.ready.wait ctx.paused
  have e1 : after' = after := Option.some.inj (step'.symm.trans ctx.launch)
  rw [e1] at ht'
  have e2 : t' = t₀ := Option.some.inj (ht'.symm.trans ht₀)
  have e3 : x = tt := Option.some.inj (hx.symm.trans htt)
  rw [e2, e3] at xMember xResult
  obtain ⟨stMember, stResult⟩ := JoinProtection.waitingRecord ctx.ready.wait
  have stFrames : st.frames = b.frame :: callers := started.frames.trans starterFrames
  have resumed : t = { st with
      mode := .run, steps := st.steps + 1, frames := { b.frame with point := b.next } :: callers } := by
    rw [ctx.reduced.resumed]
    simp only [Strand.goto, stFrames]
  refine ⟨u, cut.chain, ?_, { t₀ with frames := frames.drop ids.length ++ resume, steps := s' },
    ?_, ?_⟩
  · intro o yo
    rcases Classical.em (∃ z ∈ ids, z <+: o) with under | away
    · exact (cut.inside o under).symm
    · have apart : ∀ z ∈ ids, ¬ z <+: o := fun z hz zo => away ⟨z, hz, zo⟩
      exact (started.outside o yo apart).trans (cut.outside o apart).symm
  · rw [← ctx.paused.id]
    exact hs
  · refine memberControl_of ?_ ctx.reduced.running t₀done
      ((congrArg Strand.reach resumed).trans (ctx.available.reach.trans t₀reach.symm))
      ((congrArg Strand.pending resumed).trans ctx.available.pending) t₀pending
      (congrArg Strand.mode resumed) t₀mode
      (ctx.reduced.id.trans ((Lineage.foundId ht₀).trans ctx.paused.id).symm)
      ((congrArg Strand.member resumed).trans (stMember.trans sMember))
      (xMember.trans tMember)
      ((congrArg Strand.resultTo resumed).trans (stResult.trans sResult))
      (xResult.trans tResult)
    show t.frames = frames.drop ids.length ++ resume
    rw [dropAll, List.nil_append, hresume]
    exact congrArg Strand.frames resumed

end Kernel
