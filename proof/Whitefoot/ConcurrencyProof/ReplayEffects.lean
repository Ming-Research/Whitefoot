module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.OwnProofs.Strands
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-! # What a control that does not wait does beside the store (#1168)

From the running frame and its origin's counts alone, a control that does
not wait, other than a return, fixes the frames it leaves above the
callers, the code places it releases, the drop it owes, the origin's
counts and the activations it begins (`controlEffect`). Two strands that take the
same control from the same frame and counts take the same effect, whatever
their callers and redirects (`local_moves`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace ReplayEffects

variable {P : Type}

open Strands (setL)

/-! ## The machine operations -/

theorem setStrand_counts (m : Machine P) (st : Strand P) (o : StrandId) :
    (m.setStrand st).counts o = m.counts o := rfl

theorem setStrand_store (m : Machine P) (st : Strand P) : (m.setStrand st).store = m.store := rfl

theorem setCounts_store (m : Machine P) (o : StrandId) (k : Counts) :
    (m.setCounts o k).store = m.store := rfl

theorem emit_objects (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).objects = m.objects := by
  unfold Machine.emit
  split <;> rfl

/-- A machine's counts, as the same counts at one origin. -/
theorem ite_counts (m : Machine P) (x o : StrandId) :
    m.counts o = if o = x then m.counts x else m.counts o := by
  split
  · rename_i e
    rw [e]
  · rfl

theorem lifecycleWrite_acts {m n : Machine P} {s : StrandId} {hs : List ObjId} {p : Place}
    {v : Held} (h : lifecycleWrite m s hs p v = .ok n) : n.store.acts = m.store.acts := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    rw [Machine.emit_store]
    exact FrameStep.put_acts ‹_›
  · cases h

theorem writePairs_moves {s : StrandId} {hs : List ObjId} {pairs : List (Place × Held)} :
    ∀ {m n : Machine P}, writePairs m s hs pairs = .ok n →
      n.store.acts = m.store.acts ∧ ∀ o, n.counts o = m.counts o := by
  induction pairs with
  | nil =>
    intro m n h
    simp only [writePairs, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ => rfl⟩
  | cons pv rest ih =>
    intro m n h
    obtain ⟨p, v⟩ := pv
    cases h1 : lifecycleWrite m s hs p v with
    | error err => simp [writePairs, h1] at h
    | ok m1 =>
      simp only [writePairs, h1] at h
      obtain ⟨a, c⟩ := ih h
      exact ⟨a.trans (lifecycleWrite_acts h1),
        fun o => (c o).trans (StepWalk.lifecycleWrite_counts h1 o)⟩

theorem create_acts {m n : Machine P} {s : StrandId} {hs : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (h : create m s hs o kind walk value dest = .ok n) : n.store.acts = m.store.acts := by
  simp only [create] at h
  rw [lifecycleWrite_acts h, Machine.emit_store]
  exact FrameStep.setRoot_acts _ _ _

theorem share_moves {m n : Machine P} {s : StrandId} {hs : List ObjId} {o : ObjId} {dest : Place}
    (h : share m s hs o dest = .ok n) : n.store.acts = m.store.acts ∧ ∀ x, n.counts x = m.counts x := by
  simp only [share] at h
  split at h
  · split at h
    · refine ⟨(lifecycleWrite_acts h).trans ?_, fun x => (StepWalk.lifecycleWrite_counts h x).trans ?_⟩
      · simp only [Machine.emit_store, Machine.setObj]
      · exact (StepWalk.counts_emit _ _ _ _).trans rfl
    · cases h
  · cases h

/-! ## Overlap sites run in order -/

/-- The frames an overlap site's members run in order put above the site's
successor: the first activation of each new origin, numbered from `d`. -/
def orderedFrames (o : StrandId) : Nat → List (P × List (String × Held)) → List (Frame P)
  | _, [] => []
  | d, (entry, _) :: rest =>
    { point := entry, act := (o ++ [d], 0), origin := o ++ [d] } :: orderedFrames o (d + 1) rest

theorem inOrder_frames (o : StrandId) (site : Nat) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      (inOrderMembers m o site i es).2 = orderedFrames o (m.counts o).started es
  | [], _, _ => rfl
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons, inOrder_frames o site rest]
    simp only [orderedFrames, inOrderNext, StepWalk.counts_setCounts]

theorem inOrder_counts_other (o : StrandId) (site : Nat) {x : StrandId} (ne : x ≠ o) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      (inOrderMembers m o site i es).1.counts x = m.counts x
  | [], _, _ => rfl
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    exact (inOrder_counts_other o site ne rest _ _).trans (StepWalk.counts_setCounts_other _ _ ne)

theorem inOrder_counts_self (o : StrandId) (site : Nat) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      (inOrderMembers m o site i es).1.counts o =
        { m.counts o with started := (m.counts o).started + es.length }
  | [], _, _ => rfl
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    show (inOrderMembers (inOrderNext m o site i args) o site (i + 1) rest).1.counts o = _
    rw [inOrder_counts_self o site rest]
    have sum : (m.counts o).started + 1 + rest.length = (m.counts o).started + (rest.length + 1) := by
      omega
    simp only [inOrderNext, StepWalk.counts_setCounts, List.length_cons, sum]

theorem inOrder_acts (o : StrandId) (site : Nat) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat) (a : ActId),
      a ∈ (inOrderMembers m o site i es).1.store.acts ↔
        a ∈ m.store.acts ∨ a ∈ (inOrderMembers m o site i es).2.map (·.act)
  | [], _, _, a => by simp [inOrderMembers]
  | (entry, args) :: rest, m, i, a => by
    rw [inOrderMembers_cons]
    show a ∈ (inOrderMembers (inOrderNext m o site i args) o site (i + 1) rest).1.store.acts ↔
      a ∈ m.store.acts ∨ a ∈ ((_ : Frame P) ::
        (inOrderMembers (inOrderNext m o site i args) o site (i + 1) rest).2).map (·.act)
    rw [inOrder_acts o site rest]
    have head : (inOrderNext m o site i args).store.acts =
        (o ++ [(m.counts o).started], 0) :: m.store.acts :=
      (FrameStep.bindArgs_roots _ _ _).1
    rw [head, List.map_cons, List.mem_cons, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h

/-! ## The effect of a control -/

/-- What a control that does not wait, other than a return, leaves beside
the store: the frames above the callers, the code places it releases, the
activations it owes to drop, its origin's counts and the activations it
begins. -/
structure ControlEffect (P : Type) where
  top : List (Frame P)
  rel : List (Place × (Owned → List ObjId))
  drops : List ActId
  counts : Counts
  begun : List ActId

/-- The effect of a control from the running frame `f` and its origin's
counts `c`; none for a return and for the controls that wait. -/
def controlEffect (f : Frame P) (c : Counts) : Control P → Option (ControlEffect P)
  | .goto n => some ⟨[{ f with point := n }], [], [], c, []⟩
  | .call entry _ dests resume =>
    some ⟨[{ point := entry, act := (f.origin, c.acts), dests, origin := f.origin },
        { f with point := resume }], [], [], { c with acts := c.acts + 1 }, [(f.origin, c.acts)]⟩
  | .tail entry _ rel =>
    some ⟨[{ point := entry, act := (f.origin, c.acts), dests := f.dests, origin := f.origin }],
      rel, [f.act], { c with acts := c.acts + 1 }, [(f.origin, c.acts)]⟩
  | .overlap members _ next =>
    some ⟨orderedFrames f.origin c.started members ++ [{ f with point := next }], [], [],
      { c with sites := c.sites + 1, started := c.started + members.length },
      (orderedFrames f.origin c.started members).map (·.act)⟩
  | .create _ _ _ _ next =>
    some ⟨[{ f with point := next }], [], [], { c with creations := c.creations + 1 }, []⟩
  | .share _ _ next => some ⟨[{ f with point := next }], [], [], c, []⟩
  | .scopeExit _ rel next => some ⟨[{ f with point := next }], rel, [], c, []⟩
  | .host _ _ false _ _ next =>
    some ⟨[{ f with point := next }], [], [], { c with hostCalls := c.hostCalls + 1 }, []⟩
  | .input _ next =>
    some ⟨[{ f with point := next }], [], [], { c with inputs := c.inputs + 1 }, []⟩
  | _ => none

theorem orderedFrames_act (o : StrandId) :
    ∀ (d : Nat) (es : List (P × List (String × Held))),
      ∀ g ∈ orderedFrames o d es, ∃ j, g.origin = o ++ [j] ∧ g.act = (o ++ [j], 0)
  | _, [] => by simp [orderedFrames]
  | d, (entry, _) :: rest => by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hm
    · exact ⟨d, rfl, rfl⟩
    · exact orderedFrames_act o (d + 1) rest g hm

/-- The frames an effect leaves, the activations it begins and the drops it
owes, as the running frame `f` stands. -/
theorem effect_shape {f : Frame P} {c : Counts} {ctl : Control P} {E : ControlEffect P}
    (shape : controlEffect f c ctl = some E) :
    (∀ a ∈ E.begun, a ∈ E.top.map (·.act) ∧ f.origin <+: a.1) ∧
    (f.act ∈ E.top.map (·.act) ∨ f.act ∈ E.drops) ∧ (∀ a ∈ E.drops, a = f.act) ∧
    (∀ g ∈ E.top, (g.origin = f.origin ∧ (g.act = f.act ∨ g.act.1 = f.origin)) ∨
      ∃ j, g.origin = f.origin ++ [j] ∧ g.act = (f.origin ++ [j], 0)) := by
  cases ctl
  case host fn args waits dest writes next =>
    cases waits
    · obtain rfl := Option.some.inj shape
      refine ⟨by simp, .inl (by simp), by simp, ?_⟩
      intro g hg
      rw [List.mem_singleton.mp hg]
      exact .inl ⟨rfl, .inl rfl⟩
    · cases shape
  case goto n =>
    obtain rfl := Option.some.inj shape
    refine ⟨by simp, .inl (by simp), by simp, ?_⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact .inl ⟨rfl, .inl rfl⟩
  case call entry args dests resume =>
    obtain rfl := Option.some.inj shape
    refine ⟨?_, .inl (by simp), by simp, ?_⟩
    · intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨by simp, List.prefix_refl _⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inl ⟨rfl, .inr rfl⟩
      · rw [List.mem_singleton.mp hg]
        exact .inl ⟨rfl, .inl rfl⟩
  case tail entry args rel =>
    obtain rfl := Option.some.inj shape
    refine ⟨?_, .inr (by simp), by simp, ?_⟩
    · intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨by simp, List.prefix_refl _⟩
    · intro g hg
      rw [List.mem_singleton.mp hg]
      exact .inl ⟨rfl, .inr rfl⟩
  case overlap members cells next =>
    obtain rfl := Option.some.inj shape
    refine ⟨?_, .inl (by simp), by simp, ?_⟩
    · intro a ha
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      refine ⟨List.mem_map.mpr ⟨g, List.mem_append_left _ hg, rfl⟩, ?_⟩
      obtain ⟨j, _, act⟩ := orderedFrames_act _ _ _ g hg
      rw [act]
      exact List.prefix_append _ _
    · intro g hg
      rcases List.mem_append.mp hg with new | old
      · exact .inr (orderedFrames_act _ _ _ g new)
      · rw [List.mem_singleton.mp old]
        exact .inl ⟨rfl, .inl rfl⟩
  case create kind walk value dest next =>
    obtain rfl := Option.some.inj shape
    refine ⟨by simp, .inl (by simp), by simp, ?_⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact .inl ⟨rfl, .inl rfl⟩
  case share o dest next =>
    obtain rfl := Option.some.inj shape
    refine ⟨by simp, .inl (by simp), by simp, ?_⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact .inl ⟨rfl, .inl rfl⟩
  case scopeExit ends rel next =>
    obtain rfl := Option.some.inj shape
    refine ⟨by simp, .inl (by simp), by simp, ?_⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact .inl ⟨rfl, .inl rfl⟩
  case input dest next =>
    obtain rfl := Option.some.inj shape
    refine ⟨by simp, .inl (by simp), by simp, ?_⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact .inl ⟨rfl, .inl rfl⟩
  all_goals cases shape

/-- A control with an effect, in an execution that runs every overlap site
in order: the strand's record, the counts, the activations and, where it
queues releases, the objects. The running frame's children stay on its
successor frames. -/
theorem local_moves {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Kernel.Effect}
    {E : ControlEffect P} (order : ∀ o i, env.overlap o i = false)
    (shape : controlEffect f (m1.counts f.origin) ctl = some E)
    (h : applyControl env m1 st f callers ctl accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with
      frames := E.top ++ callers,
      pending := st.pending ++ (E.rel.map fun x => (st.reached x.1, x.2)).map
        (fun x => Pending.release x.1 x.2) ++ E.drops.map Pending.drop } ∧
    (∀ o, m₂.counts o = if o = f.origin then E.counts else m1.counts o) ∧
    (∀ a, a ∈ m₂.store.acts ↔ a ∈ m1.store.acts ∨ a ∈ E.begun) ∧
    (E.rel ≠ [] → m₂.objects = m1.objects) ∧
    (∀ x ∈ f.children, ∃ g ∈ E.top, x ∈ g.children) := by
  have kept : ∀ pt : P, ∀ x ∈ f.children, ∃ g ∈ [{ f with point := pt }], x ∈ g.children :=
    fun pt x hx => ⟨_, List.mem_singleton_self _, hx⟩
  have none : ∀ a, a ∈ m1.store.acts ↔ a ∈ m1.store.acts ∨ a ∈ ([] : List ActId) :=
    fun a => ⟨Or.inl, fun h => h.elim id (fun h => by cases h)⟩
  cases ctl
  case host fn args waits dest writes next =>
    cases waits
    · obtain rfl := Option.some.inj shape
      simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i v pairs
        split at h
        · rename_i v' write
          cases h
          obtain ⟨pa, pc⟩ := writePairs_moves pairs
          refine ⟨?_, ?_, ?_, fun no => absurd rfl no, kept next⟩
          · (simp only [Strands.setStrand_strands, lifecycleWrite_strands write, writePairs_strands pairs,
              Machine.emit_strands, Strands.setCounts_strands, List.map_nil, List.append_nil]) <;> rfl
          · intro o
            (rw [setStrand_counts, StepWalk.lifecycleWrite_counts write, pc, StepWalk.counts_emit,
              FrameStep.counts_ite]) <;> rfl
          · intro a
            rw [setStrand_store, lifecycleWrite_acts write, pa, Machine.emit_store]
            exact none a
        · cases h
    · cases shape
  case goto n =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    cases h
    refine ⟨?_, fun o => ite_counts _ _ o, none, fun no => absurd rfl no, kept n⟩
    (simp only [Strands.setStrand_strands, List.map_nil, List.append_nil]) <;> rfl
  case call entry args dests resume =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    cases h
    refine ⟨?_, ?_, ?_, fun no => absurd rfl no, ?_⟩
    · (simp only [Strands.setStrand_strands, Strands.setCounts_strands, Machine.emit_strands,
        List.map_nil, List.append_nil]) <;> rfl
    · intro o
      (rw [setStrand_counts, FrameStep.counts_ite, StepWalk.counts_emit]) <;> rfl
    · intro a
      rw [setStrand_store, setCounts_store, Machine.emit_store]
      (simp only [(FrameStep.bindArgs_roots _ _ _).1, List.mem_cons, List.mem_nil_iff, or_false]) <;>
        exact Or.comm
    · intro x hx
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hx⟩
  case tail entry args rel =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    split at h
    · cases h
    rename_i childless
    split at h
    · cases h
    cases h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · (rw [Strands.setStrand_strands, Strands.setCounts_strands, Machine.emit_strands]) <;> rfl
    · intro o
      (rw [setStrand_counts, FrameStep.counts_ite, StepWalk.counts_emit]) <;> rfl
    · intro a
      rw [setStrand_store, setCounts_store, Machine.emit_store]
      (simp only [(FrameStep.bindArgs_roots _ _ _).1, List.mem_cons, List.mem_nil_iff, or_false]) <;>
        exact Or.comm
    · intro _
      exact emit_objects _ _ _
    · intro x hx
      have empty : f.children = [] := by
        cases hc : f.children with
        | nil => rfl
        | cons _ _ => simp [hc] at childless
      rw [empty] at hx
      cases hx
  case overlap members cells next =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    split at h
    · rename_i yes
      rw [order] at yes
      cases yes
    · cases h
      have frames := inOrder_frames f.origin (m1.counts f.origin).sites members
        (m1.setCounts f.origin { m1.counts f.origin with sites := (m1.counts f.origin).sites + 1 }) 0
      rw [StepWalk.counts_setCounts] at frames
      refine ⟨?_, ?_, ?_, fun no => absurd rfl no, ?_⟩
      · rw [Strands.setStrand_strands, Machine.noteLaunch_strands, Machine.emit_strands,
          OwnStep.inOrderMembers_strands, frames]
        (simp only [Strands.setCounts_strands, List.map_nil, List.append_nil, List.append_assoc,
          List.singleton_append]) <;> rfl
      · intro o
        rw [setStrand_counts, Machine.noteLaunch_counts, StepWalk.counts_emit]
        by_cases ho : o = f.origin
        · subst ho
          (rw [ite_eq_left rfl, inOrder_counts_self, StepWalk.counts_setCounts]) <;> rfl
        · (rw [ite_eq_right ho, inOrder_counts_other _ _ ho, StepWalk.counts_setCounts_other _ _ ho]) <;> rfl
      · intro a
        (rw [setStrand_store, Machine.noteLaunch_store, Machine.emit_store, inOrder_acts, frames]) <;> rfl
      · intro x hx
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hx⟩
  case create kind walk value dest next =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    split at h
    · rename_i m' made
      cases h
      refine ⟨?_, ?_, ?_, fun no => absurd rfl no, kept next⟩
      · (simp only [Strands.setStrand_strands, Strands.setCounts_strands, create_strands made,
          List.map_nil, List.append_nil]) <;> rfl
      · intro o
        (rw [setStrand_counts, FrameStep.counts_ite, StepWalk.create_counts made]) <;> rfl
      · intro a
        rw [setStrand_store, setCounts_store, create_acts made]
        exact none a
    · cases h
  case share o dest next =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    split at h
    · rename_i m' shared
      cases h
      obtain ⟨sa, sc⟩ := share_moves shared
      refine ⟨?_, ?_, ?_, fun no => absurd rfl no, kept next⟩
      · (simp only [Strands.setStrand_strands, OwnStep.share_strands shared, List.map_nil,
          List.append_nil]) <;> rfl
      · intro x
        rw [setStrand_counts, sc]
        exact ite_counts _ _ x
      · intro a
        rw [setStrand_store, sa]
        exact none a
    · cases h
  case scopeExit ends rel next =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    split at h
    · split at h
      all_goals
        cases h
        refine ⟨?_, ?_, ?_, fun _ => ?_, kept next⟩
        · (simp only [Strands.setStrand_strands, Machine.emit_strands, List.map_nil,
            List.append_nil]) <;> rfl
        · intro o
          rw [setStrand_counts]
          first
            | exact ite_counts _ _ o
            | (rw [StepWalk.counts_emit]; exact ite_counts _ _ o)
        · intro a
          rw [setStrand_store]
          first
            | exact none a
            | (rw [Machine.emit_store]; exact none a)
        · first
            | rfl
            | exact emit_objects _ _ _
    · cases h
  case input dest next =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    split at h
    · rename_i m' write
      cases h
      refine ⟨?_, ?_, ?_, fun no => absurd rfl no, kept next⟩
      · (simp only [Strands.setStrand_strands, Strands.setCounts_strands, lifecycleWrite_strands write,
          List.map_nil, List.append_nil]) <;> rfl
      · intro o
        (rw [setStrand_counts, FrameStep.counts_ite, StepWalk.lifecycleWrite_counts write]) <;> rfl
      · intro a
        rw [setStrand_store, setCounts_store, lifecycleWrite_acts write]
        exact none a
    · cases h
  all_goals cases shape

/-! ## Which controls have an effect, and what a return leaves -/

/-- A control that does not wait, other than a return or an atomic
statement's end, has an effect. -/
theorem controlEffect_some (f : Frame P) (c : Counts) {ctl : Control P} (now : ctl.waits = false)
    (notEnd : ∀ n, ctl ≠ .atomicEnd n) (notRet : ∀ r, ctl ≠ .ret r) :
    ∃ E, controlEffect f c ctl = some E := by
  cases ctl
  case ret r => exact absurd rfl (notRet r)
  case atomicEnd n => exact absurd rfl (notEnd n)
  case host fn args waits dest writes next =>
    cases waits
    · exact ⟨_, rfl⟩
    · simp [Control.waits] at now
  all_goals first
    | exact ⟨_, rfl⟩
    | simp [Control.waits] at now

theorem notNotTrue {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

/-- Each place a control's effect releases is one the strand may consume. -/
theorem released_admitted {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Kernel.Effect}
    {c : Counts} {E : ControlEffect P} (shape : controlEffect f c ctl = some E)
    (h : applyControl env m1 st f callers ctl accs eff = .next m₂ e) :
    ∀ x ∈ E.rel, ({ kind := .consume, place := st.reached x.1 } : Access).admitted st.writes = true := by
  cases ctl
  case tail entry args rel =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i _ ok
        intro ⟨p, w⟩ hx
        exact List.all_eq_true.mp (notNotTrue ok) (st.reached p, w) (List.mem_map.mpr ⟨(p, w), hx, rfl⟩)
  case scopeExit ends rel next =>
    obtain rfl := Option.some.inj shape
    simp only [applyControl] at h
    split at h
    · rename_i ok
      intro ⟨p, w⟩ hx
      exact List.all_eq_true.mp ok (st.reached p, w) (List.mem_map.mpr ⟨(p, w), hx, rfl⟩)
    · cases h
  case host fn args waits dest writes next =>
    cases waits
    · obtain rfl := Option.some.inj shape
      intro x hx
      simp at hx
    · cases shape
  all_goals first
    | (obtain rfl := Option.some.inj shape
       intro x hx
       simp at hx)
    | cases shape

/-- Settling a guard can rewind counts but cannot bring back the callee. -/
theorem resume_acts {order : List StrandId} {eff e : List Kernel.Effect}
    {m n : Machine P} {st : Strand P} {ds : List Place}
    (ok : resumeCaller order eff m st ds = .next n e) : n.store.acts = m.store.acts := by
  unfold resumeCaller at ok
  split at ok
  · split at ok
    · split at ok
      · unfold finishGuard at ok
        split at ok
        · cases ok
        · simp only [settleGuard] at ok
          split at ok
          · cases ok
            rw [ReplaySteps.setStrandActs, Machine.emit_store, Machine.emit_store]
            exact FrameStep.setRoot_acts _ _ _
          · split at ok
            · cases ok
              simp only [ReplaySteps.setStrandActs, GuardAttempt.retire, Machine.setCounts,
                Machine.emit_store, FrameStep.setRoot_acts]
            · cases ok
      · cases ok
    · cases ok; rfl
  · cases ok; rfl

theorem ret_acts {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f g : Frame P}
    {callers gs : List (Frame P)} {r : List Owned} {accs : List Access} {eff e : List Kernel.Effect}
    (h : applyControl env m1 st f callers (.ret r) accs eff = .next m₂ e) (hc : callers = g :: gs) :
    ∀ a, a ∈ m₂.store.acts ↔ a ∈ m1.store.acts ∧ a ≠ f.act := by
  subst hc
  obtain ⟨_, hw, resumed, _⟩ := applyControl_ret_cons h
  intro a
  rw [resume_acts resumed, (writePairs_moves hw).1, ReplaySteps.dropActs, Machine.emit_store,
    ReplaySteps.memDrop]

/-- A member return to a caller frame: the returning activation ends, the caller
runs, and no count changes. -/
theorem ret_cons {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f g : Frame P}
    {callers gs : List (Frame P)} {r : List Owned} {accs : List Access} {eff e : List Kernel.Effect}
    (h : applyControl env m1 st f callers (.ret r) accs eff = .next m₂ e) (hc : callers = g :: gs)
    (member : st.member = true) :
    f.children = [] ∧ m₂.strands = setL m1.strands { st with frames := callers } ∧
      (∀ o, m₂.counts o = m1.counts o) ∧ (∀ a, a ∈ m₂.store.acts ↔ a ∈ m1.store.acts ∧ a ≠ f.act) := by
  subst hc
  have childless : f.children = [] := by
    cases hch : f.children with
    | nil => rfl
    | cons x xs =>
      simp only [applyControl] at h
      split at h
      · cases h
      · rename_i full
        rw [hch] at full
        exact absurd rfl full
  refine ⟨childless, ?_⟩
  obtain ⟨v, hw, resumed, _⟩ := applyControl_ret_cons h
  have eq : m₂ = v.setStrand { st with frames := g :: gs } := by
    simp only [resumeCaller, member, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at resumed ⊢
    split at resumed <;> cases resumed <;> rfl
  refine ⟨?_, ?_, ret_acts h rfl⟩
  · rw [eq, Strands.setStrand_strands, writePairs_strands hw, Machine.dropActivation_strands,
      Machine.emit_strands]
  · intro o
    rw [eq]
    exact ((writePairs_moves hw).2 o).trans
      ((ReplaySteps.dropCounts _ _ o).trans (StepWalk.counts_emit _ _ _ o))

/-- A last return keeps every count. -/
theorem lastReturn_counts (m : Machine P) (s : StrandId) (act : ActId) (o : StrandId) :
    (m.lastReturn s act).counts o = m.counts o := by
  rcases Machine.lastReturn_cases m s act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  exact (ReplaySteps.dropCounts _ _ o).trans (StepWalk.counts_emit _ _ _ o)

/-- A last return keeps every activation but the one it ends, which is not
the strand's first. -/
theorem lastReturn_acts (m : Machine P) (s : StrandId) (act a : ActId)
    (h : a ∈ (m.lastReturn s act).store.acts) : a ∈ m.store.acts ∧ (a = act → act = (s, 0)) := by
  rcases Machine.lastReturn_cases m s act with ⟨first, eq⟩ | ⟨_, eq⟩ <;> rw [eq] at h
  · exact ⟨h, fun _ => first⟩
  · rw [ReplaySteps.dropActs, Machine.emit_store, ReplaySteps.memDrop] at h
    exact ⟨h.1, fun e => absurd e h.2⟩

/-- The last return of a member that is no root context completes it, keeps
every count, and ends no activation but the running one where a self-tail
transfer began it. -/
theorem ret_last {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {r : List Owned} {accs : List Access} {eff e : List Kernel.Effect}
    (h : applyControl env m1 st f [] (.ret r) accs eff = .next m₂ e)
    (member : st.member = true) (named : st.id.isEmpty = false) :
    (∃ res, m₂.strands = setL m1.strands { st with completed := true, frames := [], result := res }) ∧
      (∀ o, m₂.counts o = m1.counts o) ∧
      ∀ a, a ∈ m₂.store.acts → a ∈ m1.store.acts ∧ (a = f.act → f.act = (st.id, 0)) := by
  have joins : (st.member = true) = True := eq_true member
  simp only [applyControl, named, joins, List.isEmpty_nil, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       exact ⟨⟨_, (Strands.setStrand_strands _ _).trans
           (congrArg (fun l => setL l _) (Machine.lastReturn_strands _ _ _))⟩,
         fun o => lastReturn_counts m1 st.id f.act o, fun a mem => lastReturn_acts m1 st.id f.act a mem⟩)

end ReplayEffects
end Kernel
