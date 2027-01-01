module

public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.ObjectRoots
public import Whitefoot.ConcurrencyProof.StepOrders
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.SafetyMachine

/-! # What a step keeps of the strands' records

One case split over the step function (`own`) says of the record of the
strand that steps what the walks over a step's operations do not carry
(`Keeps`): where its result goes stays; a strand it is to join was one before
or is a child of the origin it ran in; what it holds changes only where the
step makes the event of that object's statement taking effect or completing;
a statement it has begun, taken effect or not, was begun before or is begun by
the step, and one begun before stays begun or completes in the step, each with
its event; and a word its begun statement's guard has read is of an object
that exists.

So at every machine an execution reaches a strand is to join only children of
origins it owns, and no strand is to be joined by two (`kidsApart`); a strand
that owes a step runs rows (`owesRuns`); and the words a guard has read
belong to objects that exist (`readExists`). Of one step from such a machine:
no other step than the events above changes whether a strand holds an object
(`holders`); one after which the execution has ended makes an event that ends
it (`endingEvent`); and a join's step makes the event of each strand it joins
(`joinEvents`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.StepKeeps

open FrameStep Lineage StrandOrigins
open Strands (setL strandAt)

variable {C P : Type} {u m n m₂ M : Machine P} {s t o : StrandId} {x X y : Strand P} {f f' : Frame P}
  {callers : List (Frame P)}

/-! ## The record that steps -/

/-- The guard of the statement a mode has begun has read the word `p`. -/
def Read (md : Mode P) (p : Place) : Prop :=
  ∃ (k : ObjId) (h : Atomic) (seen : List (Held × Nat)) (next : P) (i : Nat),
    md = .atomic k h seen next ∧ i < seen.length ∧ h.words[i]? = some p

/-- The next step of the strand with this record reads the word `p` of the
guard of the statement it has begun. -/
def Reads (x : Strand P) (p : Place) : Prop :=
  x.pending = [] ∧ ∃ (k : ObjId) (h : Atomic) (seen : List (Held × Nat)) (next : P),
    x.mode = .atomic k h seen next ∧ h.words[seen.length]? = some p

theorem Read.not_run {p : Place} (h : Read (.run : Mode P) p) : False := by
  obtain ⟨_, _, _, _, _, e, _⟩ := h
  cases e

/-- A record that owes a step runs rows, and one whose statement has begun
holds nothing. -/
structure Fit (x : Strand P) : Prop where
  owing : x.pending ≠ [] → x.mode = .run
  idle : ∀ k, x.mode.begun k = true → x.holding = []

/-- The step from `u` to `n` makes the event of a statement on `k` that takes
effect or completes. -/
def Told (u n : Machine P) (k : ObjId) : Prop :=
  ∃ e ∈ stepEvents u n, (∃ point, e.kind = .atomicEffect k point) ∨ e.kind = .atomicEnd k

/-- What the record `X` that a step from `u` to `n` leaves of a strand keeps
of its record `x` at `u`, `o` being the origin it ran in. -/
structure Keeps (u n : Machine P) (o : StrandId) (x X : Strand P) : Prop where
  result : X.resultTo = x.resultTo
  fit : Fit X
  kids : ∀ i ∈ kidsOf X.frames X.mode, i ∈ kidsOf x.frames x.mode ∨ ∃ j, i = o ++ [j]
  held : ∀ k, (k ∈ X.holding ↔ k ∈ x.holding) ∨ Told u n k
  read : ∀ p, Read X.mode p →
    X.frames = x.frames ∧ (Read x.mode p ∨ Reads x p ∧ u.store.root? p.root ≠ none)
  /-- A statement the strand has begun is one it had begun or begins. -/
  stated : ∀ k, HeldLive.Holds X k → HeldLive.Holds x k ∨ ∃ e ∈ stepEvents u n, e.kind = .atomicBegin k
  /-- A statement it had begun stays begun, or completes. -/
  marks : ∀ k, HeldLive.Holds x k → HeldLive.Holds X k ∨ ∃ e ∈ stepEvents u n, e.kind = .atomicEnd k
  bare : x.resultTo = none → x.result = none → X.result = none

theorem Keeps.refl (fx : Fit x) : Keeps u n o x x :=
  ⟨rfl, fx, fun _ h => .inl h, fun _ => .inl Iff.rfl, fun _ h => ⟨rfl, .inl h⟩, fun _ h => .inl h,
    fun _ h => .inl h, fun _ h => h⟩

/-- A record that runs rows and holds what it held. -/
theorem Keeps.runs (was : ∀ k, x.mode.begun k = false) (mode : X.mode = .run)
    (result : X.resultTo = x.resultTo) (held : X.holding = x.holding)
    (kids : ∀ i ∈ kidsOf X.frames X.mode, i ∈ kidsOf x.frames x.mode ∨ ∃ j, i = o ++ [j])
    (bare : x.resultTo = none → x.result = none → X.result = none := by exact fun _ h => h) :
    Keeps u n o x X where
  result := result
  bare := bare
  fit := ⟨fun _ => mode, fun k h => by rw [mode] at h; simp [Mode.begun] at h⟩
  kids := kids
  held := fun k => .inl (by rw [held])
  read := fun p h => by
    rw [mode] at h
    exact h.not_run.elim
  stated := fun k h => .inl (by
    rcases h with h | h
    · exact .inl (held ▸ h)
    · rw [mode] at h
      simp [Mode.begun] at h)
  marks := fun k h => .inl (by
    rcases h with h | h
    · exact .inl (held ▸ h)
    · rw [was k] at h
      cases h)

/-- A record that owes nothing, holds what it held and waits at a join or a
host call. -/
theorem Keeps.waits (was : ∀ k, x.mode.begun k = false) (owes : X.pending = []) (begun : ∀ k, X.mode.begun k = false)
    (result : X.resultTo = x.resultTo) (held : X.holding = x.holding)
    (kids : ∀ i ∈ kidsOf X.frames X.mode, i ∈ kidsOf x.frames x.mode ∨ ∃ j, i = o ++ [j])
    (bare : x.resultTo = none → x.result = none → X.result = none := by exact fun _ h => h) :
    Keeps u n o x X where
  result := result
  bare := bare
  fit := ⟨fun h => absurd owes h, fun k h => by rw [begun k] at h; cases h⟩
  kids := kids
  held := fun k => .inl (by rw [held])
  read := by
    rintro p ⟨k, h, seen, next, i, e, _⟩
    have no := begun k
    rw [e] at no
    simp [Mode.begun, Atomic.target_mem_held] at no
  stated := fun k h => .inl (by
    rcases h with h | h
    · exact .inl (held ▸ h)
    · rw [begun k] at h
      cases h)
  marks := fun k h => .inl (by
    rcases h with h | h
    · exact .inl (held ▸ h)
    · rw [was k] at h
      cases h)

theorem goto_result (t : Strand P) (pt : P) : (t.goto pt).resultTo = t.resultTo := by
  unfold Strand.goto
  split <;> rfl

theorem goto_value (t : Strand P) (pt : P) : (t.goto pt).result = t.result := by
  unfold Strand.goto
  split <;> rfl

/-- The record at another point, waiting for nothing more. -/
theorem Keeps.resumes {t : Strand P} (pt : P) (was : ∀ k, x.mode.begun k = false)
    (frames : t.frames = x.frames) (mode : t.mode = .run)
    (result : t.resultTo = x.resultTo) (held : t.holding = x.holding) (value : t.result = x.result) :
    Keeps u n o x (t.goto pt) := by
  refine .runs was ((HeldLive.goto_mode t pt).trans mode) ((goto_result t pt).trans result)
    ((HeldLive.goto_holding t pt).trans held) (fun i hi => .inl ?_)
    fun _ h => (goto_value t pt).trans (value.trans h)
  rw [goto_kids, frames, mode] at hi
  exact less_kids rfl i hi

/-- The strands to join, where the running frame alone changes. -/
theorem headKids (e : x.frames = f :: callers) (hX : X.frames = f' :: callers)
    (sub : ∀ i ∈ f'.children ++ joined X.mode, i ∈ f.children ∨ ∃ j, i = o ++ [j]) :
    ∀ i ∈ kidsOf X.frames X.mode, i ∈ kidsOf x.frames x.mode ∨ ∃ j, i = o ++ [j] := by
  intro i hi
  rw [hX] at hi
  rcases kids_cons hi with hi | hi
  · exact (sub i hi).imp (fun h => List.mem_append_left _
      (List.mem_flatMap.mpr ⟨f, by rw [e]; exact List.mem_cons_self, h⟩)) id
  · obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp hi
    exact .inl (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨g, by rw [e]; exact List.mem_cons_of_mem _ hg, hi⟩))

/-- The strands to join, where the record runs only frames it ran. -/
theorem fewerKids (mode : X.mode = .run) (sub : ∀ g ∈ X.frames, g ∈ x.frames) :
    ∀ i ∈ kidsOf X.frames X.mode, i ∈ kidsOf x.frames x.mode ∨ ∃ j, i = o ++ [j] := by
  intro i hi
  obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp (idle (by rw [mode]; rfl) hi)
  exact .inl (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, sub g hg, hi⟩))

/-- The step from `u` to `n` of strand `s` leaves it a record that keeps what
`Keeps` says. -/
def Kept (u n : Machine P) (s : StrandId) : Prop :=
  ∃ x X, u.strand? s = some x ∧ n.strand? s = some X ∧ Keeps u n x.origin x X

theorem Kept.set {L : List (Strand P)} (look : u.strand? s = some x) (hL : strandAt L s = some x)
    (hs : n.strands = setL L X) (id : X.id = x.id) (k : Keeps u n x.origin x X) : Kept u n s := by
  refine ⟨x, X, look, ?_, k⟩
  show strandAt n.strands s = some X
  rw [hs]
  exact Strands.strandAt_setL_self hL id.symm

theorem Kept.commits (h : Kept u n s) (es : List Effect) : Kept u (commit n es) s := by
  obtain ⟨x, X, look, here, k⟩ := h
  exact ⟨x, X, look, here, k.result, k.fit, k.kids, k.held, k.read, k.stated, k.marks, k.bare⟩

theorem launch_ids (z o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      ∀ i ∈ (startMembers m z o site cells r k entries).2, ∃ j, i = o ++ [j]
  | [], _, _, _, h => by cases h
  | (entry, args) :: rest, m, k, i, h => by
    have h' : i ∈ (o ++ [(m.counts o).started]) ::
        (startMembers (startNext m z o site cells r k entry args) z o site cells r (k + 1) rest).2 := h
    rcases List.mem_cons.mp h' with e | h'
    · exact ⟨_, e⟩
    · exact launch_ids z o site cells r rest _ _ i h'

/-- A statement's completion makes the event of each object it completes
on. -/
theorem completes {z : StrandId} : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    m.record = true → completeStatement m z os = .ok (n, ps) →
    ∃ new, n.trace.toList = m.trace.toList ++ new ∧ ∀ k ∈ os, ∃ e ∈ new, e.kind = .atomicEnd k
  | [], m, n, ps, _, ok => by
    cases ok
    exact ⟨[], by simp, fun _ h => by cases h⟩
  | k :: os, m, n, ps, hr, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i m₁ p₁ first
    split at ok <;> try contradiction
    rename_i m₂ p₂ rest
    cases ok
    have hr' : (m.emit z [.atomicEnd k]).record = true := (Machine.emit_record _ _ _).trans hr
    have one := StepCounts.endOne hr' first
    obtain ⟨new₁, tr₁, _⟩ := one.events
    obtain ⟨new₂, tr₂, each⟩ := completes (one.record.trans hr') rest
    refine ⟨[({ strand := z, kind := .atomicEnd k, origin := m.originOf z } : Event)] ++ (new₁ ++ new₂), ?_, ?_⟩
    · rw [tr₂, tr₁, PlaceFrame.emit_trace m z _ hr]
      simp
    · intro k' hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, rfl⟩
      · obtain ⟨e, he, kind⟩ := each k' hk
        exact ⟨e, List.mem_append_right _ (List.mem_append_right _ he), kind⟩

/-- The beginning of a statement on one object makes its one event. -/
theorem begin {z : StrandId} {k : ObjId} (hr : m.record = true) (ok : beginStatement m z k = .ok n) :
    ∃ e, n.trace.toList = m.trace.toList ++ [e] ∧ e.kind = .atomicBegin k := by
  unfold beginStatement at ok
  split at ok
  · rename_i ob _
    split at ok
    · cases ok
      exact ⟨_, PlaceFrame.emit_trace (m.setObj k { ob with handles := ob.handles + 1 }) z [.atomicBegin k] hr, rfl⟩
    · cases ok
  · cases ok

/-- The beginning of a statement makes the event of each object it names. -/
theorem begins {z : StrandId} : ∀ {os : List ObjId} {m n : Machine P}, m.record = true →
    beginStatements m z os = .ok n →
    ∃ new, n.trace.toList = m.trace.toList ++ new ∧ ∀ k ∈ os, ∃ e ∈ new, e.kind = .atomicBegin k
  | [], m, n, _, ok => by
    cases ok
    exact ⟨[], by simp, fun _ h => by cases h⟩
  | k :: os, m, n, hr, ok => by
    simp only [beginStatements] at ok
    split at ok
    · cases ok
    rename_i m₁ first
    obtain ⟨e, tr₁, kind⟩ := begin hr first
    have hr' : m₁.record = true := by
      simp only [beginStatement] at first
      repeat' split at first
      all_goals first
        | contradiction
        | (cases first; exact (Machine.emit_record _ _ _).trans hr)
    obtain ⟨new, tr₂, each⟩ := begins hr' ok
    refine ⟨e :: new, by rw [tr₂, tr₁]; simp, fun k' hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨e, List.mem_cons_self, kind⟩
    · obtain ⟨e', he, kind'⟩ := each k' hk
      exact ⟨e', List.mem_cons_of_mem _ he, kind'⟩

/-- The last return of a strand whose result goes nowhere leaves it no result
it did not have. -/
theorem last_bare {env : Env} {results : List Owned} {accs : List Access} {eff es : List Effect}
    (ok : applyControl env M x f [] (.ret results) accs eff = .next m₂ es) (to : x.resultTo = none) :
    m₂.strands = M.strands ∨
      ∃ X, m₂.strands = setL M.strands X ∧ X.id = x.id ∧ (x.result = none → X.result = none) := by
  simp only [applyControl, to] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; left; simp only [Machine.emit_strands]; done)
    | (rename_i hw; have same := lifecycleWrite_strands hw; cases ok
       refine .inr ⟨_, (Strands.setStrand_strands _ _).trans (congrArg (setL · _) same), ?_, ?_⟩
       · rfl
       · exact fun h => h)
    | (cases ok
       refine .inr ⟨_, (Strands.setStrand_strands _ _).trans
         (congrArg (setL · _) (Machine.lastReturn_strands _ _ _)), ?_, ?_⟩
       · rfl
       · intro h
         first | rfl | exact h | simp_all)

/-- The record a last return sets has no result where the strand had none and
its result goes nowhere. -/
theorem ret_bare {env : Env} {results : List Owned} {accs : List Access} {eff es : List Effect}
    (ok : applyControl env M x f callers (.ret results) accs eff = .next m₂ es) (last : callers = [])
    (look : strandAt M.strands s = some y) (id : y.id = x.id) (value : y.result = x.result)
    (strands : m₂.strands = setL M.strands X) (idX : X.id = x.id)
    (to : x.resultTo = none) (none_ : x.result = none) : X.result = none := by
  subst last
  have here : strandAt m₂.strands s = some X := by
    rw [strands]
    exact Strands.strandAt_setL_self look (id.trans idX.symm)
  rcases last_bare ok to with same | ⟨X', other, id', bare⟩
  · rw [same, look] at here
    cases here
    exact value.trans none_
  · rw [other, Strands.strandAt_setL_self look (id.trans id'.symm)] at here
    cases here
    exact bare none_

/-- What a row's control leaves of the record. -/
theorem controls {windows : List (ActId × List WindowExtent)} {env : Env} {ctl : Control P} {accs : List Access} {eff es : List Effect}
    (look : u.strand? s = some x) (hp : x.pending = []) (hm : x.mode = .run) (frames : x.frames = f :: callers)
    (strands : M.strands = u.strands) (record : M.record = true)
    (trace : ∃ new, M.trace.toList = u.trace.toList ++ new)
    (ok : applyControl env M { x with steps := x.steps + 1, windows := windows } f callers ctl accs eff = .next m₂ es) :
    Kept u m₂ s := by
  have origin : x.origin = f.origin := by simp only [Strand.origin, frames]
  have fx : Fit x := ⟨fun h => absurd hp h, fun k h => by rw [hm] at h; simp [Mode.begun] at h⟩
  have calm : ∀ k, x.mode.begun k = false := fun k => by
    rw [hm]
    rfl
  have hL : strandAt M.strands s = some x := by
    rw [strands]
    exact look
  have own : ∀ i ∈ f.children ++ joined x.mode, i ∈ f.children ∨ ∃ j, i = x.origin ++ [j] :=
    fun i hi => .inl (idle (by rw [hm]; rfl) hi)
  have bare : ∀ i ∈ ([] : List StrandId) ++ joined x.mode, i ∈ f.children ∨ ∃ j, i = x.origin ++ [j] := by
    intro i hi
    have hi := idle (by rw [hm]; rfl) hi
    cases hi
  cases ctl with
  | goto next => exact .set look hL (Strands.goto_strands ok) rfl (.runs calm hm rfl rfl (headKids frames rfl own))
  | call entry args dests resume =>
    refine .set look hL (Strands.call_strands ok) rfl (.runs calm hm rfl rfl fun i hi => ?_)
    rcases kids_cons hi with hi | hi
    · have hi : i ∈ ([] : List StrandId) := idle (by show joined x.mode = []; rw [hm]; rfl) hi
      cases hi
    · obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp hi
      refine .inl (List.mem_append_left _ (List.mem_flatMap.mpr ?_))
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨f, by rw [frames]; exact List.mem_cons_self, hi⟩
      · exact ⟨g, by rw [frames]; exact List.mem_cons_of_mem _ hg, hi⟩
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨last, res, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨g, rest, e, hs⟩
    · refine ⟨x, x, look, ?_, .refl fx⟩
      show strandAt m₂.strands s = some x
      rw [same]
      exact hL
    · exact .set look hL hs rfl (.runs calm hm rfl rfl (fewerKids hm fun _ h => by cases h)
        fun to none_ => ret_bare ok last hL rfl rfl hs rfl to none_)
    · exact .set look hL hs rfl (.runs calm hm rfl rfl (fewerKids hm fun _ h => by cases h))
    · refine .set look hL hs rfl (.runs calm hm rfl rfl (fewerKids hm fun g' h => ?_))
      rw [frames, e]
      exact List.mem_cons_of_mem _ h
  | tail entry args rel =>
    exact .set look hL (Strands.tail_strands ok) rfl (.runs calm hm rfl rfl (headKids frames rfl bare))
  | start entry args dest next walk =>
    obtain ⟨S, hs, id, _⟩ := Strands.start_strands ok
    refine .set look (Strands.strandAt_append_some hL) hs rfl (.runs calm hm rfl rfl (headKids frames rfl ?_))
    intro i hi
    rcases List.mem_append.mp (idle (by show joined x.mode = []; rw [hm]; rfl) hi) with hi | hi
    · exact .inl hi
    · exact .inr ⟨_, by rw [origin, ← id]; exact List.mem_singleton.mp hi⟩
  | join next =>
    exact .set look hL (Strands.join_strands ok) rfl
      (.waits calm hp (fun _ => rfl) rfl rfl (headKids frames rfl fun i hi => .inl hi))
  | joinOne dest next =>
    obtain ⟨i, _, mem, _, _, hs⟩ := Strands.joinOne_strands ok
    refine .set look hL hs rfl (.waits calm hp (fun _ => rfl) rfl rfl (headKids frames rfl fun i' hi => .inl ?_))
    rcases List.mem_append.mp hi with hi | hi
    · exact (List.mem_filter.mp hi).1
    · rw [List.mem_singleton.mp hi]
      exact mem
  | overlap members cells next =>
    by_cases ord : env.overlap f.origin (M.counts f.origin).sites = true
    · simp only [applyControl] at ok
      split at ok
      · cases ok
        refine .set look (HeldLive.launch_keeps _ _ _ _ _ _ _ _ (by
          unfold Machine.strand?
          rw [Strands.setCounts_strands]
          exact hL)) (Strands.setStrand_strands _ _) rfl
          (.waits calm hp (fun _ => rfl) rfl rfl (headKids frames frames ?_))
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact .inl hi
        · rw [origin]
          exact .inr (launch_ids _ _ _ _ _ _ _ _ i hi)
      · contradiction
    · refine .set look hL (ReplaySteps.inOrder_strands (Bool.eq_false_iff.mpr ord) ok) rfl
        (.runs calm hm rfl rfl fun i hi => ?_)
      obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp (idle (by show joined x.mode = []; rw [hm]; rfl) hi)
      rcases List.mem_append.mp hg with hg | hg
      · rw [((ordered f.origin _ members _ 0).2.2 g hg).2.2.1] at hi
        cases hi
      · refine .inl (List.mem_append_left _ (List.mem_flatMap.mpr ?_))
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨f, by rw [frames]; exact List.mem_cons_self, hi⟩
        · exact ⟨g, by rw [frames]; exact List.mem_cons_of_mem _ hg, hi⟩
  | create kind walk value dest next =>
    exact .set look hL (Strands.ctlCreate_strands ok) rfl (.runs calm hm rfl rfl (headKids frames rfl own))
  | share k dest next =>
    exact .set look hL (Strands.ctlShare_strands ok) rfl (.runs calm hm rfl rfl (headKids frames rfl own))
  | close handle dest next =>
    obtain ⟨_, _, _, hs⟩ := ReplaySteps.close_strands ok
    exact .set look hL hs rfl (.runs calm hm rfl rfl (headKids frames rfl own))
  | scopeExit ends rel next =>
    exact .set look hL (ReplaySteps.scopeExit_exact ok) rfl (.runs calm hm rfl rfl (headKids frames rfl own))
  | atomicBegin k hd next =>
    obtain ⟨empty, hs⟩ := Strands.ctlAtomicBegin_strands ok
    refine .set look hL hs rfl ⟨rfl, ⟨fun h => absurd hp h, fun _ _ => empty⟩, fun i hi => .inl ?_,
      fun _ => .inl Iff.rfl, ?_, fun j h => ?_, fun j h => ?_, fun _ h => h⟩
    · exact less_kids (md := .atomic k hd [] next) rfl i hi
    · rintro p ⟨_, _, _, _, i, e, lt, _⟩
      obtain ⟨_, _, rfl, _⟩ := Mode.atomic.inj e
      cases lt
    · rcases h with h | h
      · exact .inl (.inl h)
      · have named : j ∈ hd.held k := List.contains_iff_mem.mp h
        refine .inr ?_
        obtain ⟨old, tr⟩ := trace
        simp only [applyControl] at ok
        split at ok
        · cases ok
        split at ok
        · rename_i b began
          cases ok
          obtain ⟨new, tr', each⟩ := begins record began
          obtain ⟨e, he, kind⟩ := each j named
          have ev : stepEvents u (b.setStrand { ({ x with steps := x.steps + 1, windows := windows } : Strand P) with
              mode := .atomic k hd [] next }) = old ++ new :=
            StepCounts.stepEvents_append (by rw [← List.append_assoc, ← tr]; exact tr')
          exact ⟨e, by rw [ev]; exact List.mem_append_right _ he, kind⟩
        · cases ok
    · rcases h with h | h
      · exact .inl (.inl h)
      · rw [calm j] at h
        cases h
  | atomicEnd next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i m' pend done
      cases ok
      obtain ⟨new, tr, each⟩ := completes record done
      obtain ⟨old, tr'⟩ := trace
      refine .set look hL (X := { x with
          steps := x.steps + 1, windows := windows, holding := [], readOnly := false,
          frames := { f with point := next } :: callers, pending := pend ++ x.pending })
        (by (rw [Strands.setStrand_strands, OwnStep.complete_strands _ done]) <;> rfl) rfl ⟨rfl,
          ⟨fun _ => hm, fun _ h => rfl⟩, headKids frames rfl own, fun k => ?_, fun p h => ?_,
            fun k h => ?_, fun k h => ?_, fun _ h => h⟩
      · by_cases hk : k ∈ x.holding
        · obtain ⟨e, he, kind⟩ := each k hk
          have ev : stepEvents u (m'.setStrand { ({ x with steps := x.steps + 1, windows := windows } : Strand P) with
              holding := [], readOnly := false, frames := { f with point := next } :: callers,
              pending := pend ++ x.pending }) = old ++ new :=
            StepCounts.stepEvents_append (by rw [← List.append_assoc, ← tr']; exact tr)
          exact .inr ⟨e, by rw [ev]; exact List.mem_append_right _ he, .inr kind⟩
        · exact .inl ⟨fun h => (by cases h), fun h => absurd h hk⟩
      · have h : Read x.mode p := h
        rw [hm] at h
        exact h.not_run.elim
      · rcases h with h | h
        · cases h
        · have := calm k
          rw [show x.mode.begun k = true from h] at this
          cases this
      · rcases h with h | h
        · obtain ⟨e, he, kind⟩ := each k h
          have ev : stepEvents u (m'.setStrand { ({ x with steps := x.steps + 1, windows := windows } : Strand P) with
              holding := [], readOnly := false, frames := { f with point := next } :: callers,
              pending := pend ++ x.pending }) = old ++ new :=
            StepCounts.stepEvents_append (by rw [← List.append_assoc, ← tr']; exact tr)
          exact .inr ⟨e, by rw [ev]; exact List.mem_append_right _ he, kind⟩
        · rw [calm k] at h
          cases h
    · cases ok
  | host fn args waits dest writes next =>
    cases hw : waits
    · exact .set look hL (ReplaySteps.hostNow_strands hw ok) rfl (.runs calm hm rfl rfl (headKids frames rfl own))
    · subst hw
      simp only [applyControl, ↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        exact .set look hL (X := { x with
            steps := x.steps + 1, windows := windows, frames := { f with point := next } :: callers,
            mode := .host (M.counts f.origin).hostCalls dest writes next none })
          (by (rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]) <;> rfl) rfl
          (.waits calm hp (fun _ => rfl) rfl rfl (headKids frames rfl fun i hi => .inl (idle rfl hi)))
  | input dest next =>
    exact .set look hL (ReplaySteps.input_strands ok) rfl (.runs calm hm rfl rfl (headKids frames rfl own))
  | endExecution fn args status dest =>
    have same : m₂.strands = M.strands := by
      simp only [applyControl] at ok
      split at ok
      · cases ok
      · cases ok
        simp only [Strands.setCounts_strands, Machine.emit_strands]
    refine ⟨x, x, look, ?_, .refl fx⟩
    show strandAt m₂.strands s = some x
    rw [same]
    exact hL

/-- What a step at a begun atomic statement leaves of the record. -/
theorem statements {k : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    {es : List Effect} (look : u.strand? s = some x) (fx : Fit x) (record : u.record = true)
    (hp : x.pending = []) (hm : x.mode = .atomic k hd seen next)
    (ok : atomicStep u { x with steps := x.steps + 1 } k hd seen next = .next m₂ es) : Kept u m₂ s := by
  have empty : x.holding = [] := fx.idle k (by rw [hm]; exact List.contains_iff_mem.mpr (hd.target_mem_held k))
  have emits : ∀ ks, (u.emit x.id ks).strands = u.strands := fun ks => Machine.emit_strands _ _ _
  simp only [atomicStep] at ok
  split at ok
  · rename_i p found
    split at ok
    · rename_i w v _ _ get
      cases ok
      refine .set look (L := u.strands) look (X := { x with
          steps := x.steps + 1, mode := .atomic k hd (seen ++ [(v, ((u.obj? w).map (·.claims)).getD 0)]) next })
        (by (rw [Strands.setStrand_strands, emits]) <;> rfl) rfl
        ⟨rfl, ⟨fun h => absurd hp h, fun _ _ => empty⟩, fun i hi => .inl ?_, fun _ => .inl Iff.rfl, ?_,
          fun j h => .inl ?_, fun j h => .inl ?_, fun _ h => h⟩
      · exact less_kids (md := .atomic k hd (seen ++ [(v, _)]) next) rfl i hi
      · rintro p' ⟨_, _, _, _, i, e, lt, at'⟩
        obtain ⟨_, rfl, rfl, _⟩ := Mode.atomic.inj e
        by_cases old : i < seen.length
        · exact ⟨rfl, .inl ⟨k, hd, seen, next, i, hm, old, at'⟩⟩
        · have eq : i = seen.length := by
            simp only [List.length_append, List.length_singleton] at lt
            omega
          subst eq
          obtain rfl : p = p' := Option.some.inj (found.symm.trans at')
          refine ⟨rfl, .inr ⟨⟨hp, k, hd, seen, next, hm, found⟩, fun h => ?_⟩⟩
          rw [get?_of_root?_none h] at get
          cases get
      · exact h.imp id fun h => by rw [hm]; exact h
      · exact h.imp id fun h => by rw [hm] at h; exact h
    · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i reads _
        cases ok
        refine .set look (L := u.strands) look (X := Strand.goto { x with
            steps := x.steps + 1, mode := .run, holding := hd.held k, readOnly := hd.readOnly } next)
          (by (rw [Strands.setStrand_strands, emits]) <;> rfl) (StepWalk.goto_id _ _) ?_
        refine ⟨goto_result _ _, ⟨fun _ => HeldLive.goto_mode _ _, fun j h => ?_⟩, fun i hi => .inl ?_,
          fun j => ?_, fun p h => ?_, fun j h => .inl ?_, fun j h => .inl ?_, fun _ h => (goto_value _ _).trans h⟩
        · rw [HeldLive.goto_mode] at h
          simp [Mode.begun] at h
        · rw [goto_kids] at hi
          exact less_kids (md := .run) rfl i hi
        · rw [HeldLive.goto_holding]
          by_cases named : j ∈ hd.held k
          · obtain ⟨point, mem⟩ := Atomic.effect_mem named
            refine .inr ⟨{ strand := x.id, kind := .atomicEffect j point, origin := u.originOf x.id }, ?_,
              .inl ⟨point, rfl⟩⟩
            unfold stepEvents
            show _ ∈ (u.emit x.id (hd.effects k ++ reads.map EvKind.access)).trace.toList.drop _
            rw [PlaceFrame.emit_trace u x.id _ record, ← Array.length_toList, List.drop_left]
            exact List.mem_map_of_mem (f := fun k => ({ strand := x.id, kind := k, origin := u.originOf x.id } : Event))
              (List.mem_append_left _ mem)
          · exact .inl ⟨fun h => absurd h named, fun h => by rw [empty] at h; cases h⟩
        · rw [HeldLive.goto_mode] at h
          exact h.not_run.elim
        · rcases h with h | h
          · rw [HeldLive.goto_holding] at h
            exact .inr (by rw [hm]; exact List.contains_iff_mem.mpr h)
          · rw [HeldLive.goto_mode] at h
            simp [Mode.begun] at h
        · rcases h with h | h
          · rw [empty] at h
            cases h
          · rw [hm] at h
            exact .inl (by rw [HeldLive.goto_holding]; exact List.contains_iff_mem.mp h)
      · split at ok
        · cases ok
          refine .set look (L := u.strands) look
            (X := { x with steps := x.steps + 1, mode := .atomic k hd [] next }) rfl rfl
            ⟨rfl, ⟨fun h => absurd hp h, fun _ _ => empty⟩, fun i hi => .inl ?_, fun _ => .inl Iff.rfl, ?_,
              fun j h => .inl ?_, fun j h => .inl ?_, fun _ h => h⟩
          · exact less_kids (md := .atomic k hd [] next) rfl i hi
          · rintro p ⟨_, _, _, _, i, e, lt, _⟩
            obtain ⟨_, _, rfl, _⟩ := Mode.atomic.inj e
            cases lt
          · exact h.imp id fun h => by rw [hm]; exact h
          · exact h.imp id fun h => by rw [hm] at h; exact h
        · cases ok

/-- A step of strand `s`. -/
theorem own [Code C P] {c : C} {env : Env} {es : List Effect} (record : u.record = true)
    (fit : ∀ x, u.strand? s = some x → Fit x) (raw : stepStrand c env u s = .next m₂ es) : Kept u m₂ s := by
  obtain ⟨hend, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  have fx := fit x look
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    have mode := fx.owing (by rw [hp]; simp)
    rcases ReplaySteps.pending_strands raw with ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩
    · exact .set look (L := u.strands) look hs rfl (.runs (fun k => by rw [mode]; rfl) mode rfl rfl fun _ h => .inl h)
    · exact .set look (L := u.strands) look hs rfl (.runs (fun k => by rw [mode]; rfl) mode rfl rfl fun _ h => .inl h)
  | nil =>
    cases hm : x.mode with
    | joining ids cells next =>
      exact .set look (L := u.strands) look (ReplaySteps.joining_strands hend look active room hp hm raw)
        (StepWalk.goto_id _ _) (.resumes _ (fun k => by rw [hm]; rfl) rfl rfl rfl rfl rfl)
    | host k dest writes next produced =>
      exact .set look (L := u.strands) look (ReplaySteps.resume_strands hend look active room hp hm raw)
        (StepWalk.goto_id _ _) (.resumes _ (fun k => by rw [hm]; rfl) rfl rfl rfl rfl rfl)
    | atomic k hd seen next =>
      refine statements look fx record hp hm (es := es) ?_
      rw [← raw]
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte]
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f callers frames
        split at raw
        · cases raw
        · rename_i store evs ctl _
          have tally := StepCounts.rowTally record store x.id evs (rowStamp c u store x f callers ctl)
          obtain ⟨new, tr, _⟩ := tally.events
          exact controls (windows := (windowStrand x callers ctl (windowBoundary c u.store store x f callers ctl)).windows)
            look hp hm frames (by rw [Machine.noteClaims_strands, Machine.emit_strands])
            (tally.record.trans record) ⟨new, tr⟩ raw

/-- The host's production of an outcome. -/
theorem produced {env : Env} (fit : ∀ x, u.strand? s = some x → Fit x)
    (ok : produceStep env u s = some n) : Kept u n s := by
  unfold produceStep at ok
  split at ok <;> try contradiction
  rename_i x look
  have fx := fit x look
  split at ok <;> try contradiction
  rename_i k dest writes next mode
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok w =>
    change (Except.ok (w.markHost u.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases ok
    have owes : x.pending = [] := Classical.byContradiction fun h => by
      have := fx.owing h
      rw [mode] at this
      cases this
    have same : w.strands = u.strands := by rw [writePairs_strands hpairs, Machine.emit_strands]
    refine .set look (L := w.strands) (by rw [same]; exact look)
      (X := { x with mode := .host k dest writes next (some (env.inputs.hostOutcome x.origin k)) }) rfl rfl
      (.waits (fun k => by rw [mode]; rfl) owes (fun _ => rfl) rfl rfl fun i hi => .inl ?_)
    exact less_kids (md := .host k dest writes next (some (env.inputs.hostOutcome x.origin k))) rfl i hi

/-- A step of any source but the host's termination. -/
theorem kept [Code C P] {c : C} {env : Env} {src : StepSource} (record : u.record = true)
    (fit : ∀ x, u.strand? src.concerns = some x → Fit x) (step : stepAt c env u src = some n)
    (live : src ≠ .terminate) : Kept u n src.concerns := by
  cases src with
  | strand s =>
    obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env u s = some n)
    rw [ReplaySteps.commitOf step raw]
    exact (own record fit raw).commits es
  | host s =>
    simp only [stepAt] at step
    split at step
    · exact produced fit step
    · cases step
  | terminate => exact absurd rfl live

/-! ## Every reached machine -/

/-- What the record `y` of strand `t` keeps at every machine an execution
reaches. -/
structure Sound (m : Machine P) (t : StrandId) (y : Strand P) : Prop where
  fit : Fit y
  kids : ∀ i ∈ kidsOf y.frames y.mode, ∃ o j, i = o ++ [j] ∧ Owner m t o
  read : ∀ p, Read y.mode p → ∀ w, p.root = .word w → m.obj? w ≠ none

section Reached

variable [Code C P] {c : C} {env : Env} {src : StepSource}

theorem sound (reach : Reaches c env (Machine.start c) m) : ∀ t y, m.strand? t = some y → Sound m t y := by
  refine reaches_invariant (c := c) (env := env)
    (fun m : Machine P => ∀ t y, m.strand? t = some y → Sound m t y) ?_ ?_ reach
  · intro t y hy
    have mem : y ∈ (Machine.start c : Machine P).strands := List.mem_of_find?_eq_some hy
    have eq : y = { id := [], frames :=
        [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] } :=
      List.mem_singleton.mp mem
    subst eq
    exact ⟨⟨fun h => absurd rfl h, fun _ h => by simp [Mode.begun] at h⟩, fun i hi => (by cases hi),
      fun _ h => h.not_run.elim⟩
  · intro m n src reach ih step t y hy
    have inv := inv_reaches reach (inv_start c)
    have lives : ∀ w, m.obj? w ≠ none → n.obj? w ≠ none := by
      intro w h
      cases hw : m.obj? w with
      | none => exact absurd hw h
      | some ob =>
        rw [((frameFromEvents C P c env m n src reach step).1 w ob hw).1]
        simp
    by_cases live : src = .terminate
    · subst live
      have was := HeldLive.terminateStrands step
      have old := ih t y ((strand?_same was t).symm.trans hy)
      have rel := stepAt_rel inv step
      have growth : Growth m n := ⟨fun y => (rel.grow y).1, fun y => (rel.grow y).2,
        fun t ⟨z, hz⟩ => ⟨z, (strand?_same was t).trans hz⟩,
        fun t _ ⟨z, hz⟩ => ⟨z, (strand?_same was t).symm.trans hz⟩⟩
      exact ⟨old.fit, fun i hi => (old.kids i hi).imp fun _ => Exists.imp fun _ h => ⟨h.1, growth.owner h.2⟩,
        fun p hp w hw => lives w (old.read p hp w hw)⟩
    · obtain ⟨x, X, look, mv⟩ := (moved inv (everyone reach) step).resolve_left live
      have growth := mv.growth (stepAt_rel inv step) look
      by_cases e : t = src.concerns
      · subst e
        obtain ⟨x', X', look', here, k⟩ := kept inv.record (fun x hx => (ih _ x hx).fit) step live
        obtain rfl : X' = y := Option.some.inj (here.symm.trans hy)
        have old := ih _ x' look'
        refine ⟨k.fit, fun i hi => ?_, fun p hp w hw => ?_⟩
        · rcases k.kids i hi with h | ⟨j, h⟩
          · exact (old.kids i h).imp fun _ => Exists.imp fun _ h => ⟨h.1, growth.owner h.2⟩
          · have own := (everyone reach _ x' look').origin inv look'
            have at' : m.originOf src.concerns = x'.origin := by simp only [Machine.originOf, look']
            exact ⟨x'.origin, j, h, growth.owner (at' ▸ own)⟩
        · rcases (k.read p hp).2 with h | ⟨_, h⟩
          · exact lives w (old.read p h w hw)
          · refine lives w fun gone => h ?_
            rw [hw]
            exact ((ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) reach).1 w
              ((ObjectPlaces.life_none m w).mpr gone)).2
      · rcases mv.others t y e hy with old | ⟨bg, _⟩
        · have old := ih t y old
          exact ⟨old.fit, fun i hi => (old.kids i hi).imp fun _ => Exists.imp fun _ h => ⟨h.1, growth.owner h.2⟩,
            fun p hp w hw => lives w (old.read p hp w hw)⟩
        · obtain ⟨p, frames⟩ := bg.frames
          refine ⟨⟨fun h => absurd bg.pending h, fun _ h => by rw [bg.mode] at h; simp [Mode.begun] at h⟩,
            fun i hi => ?_, fun p h => ?_⟩
          · rw [frames, bg.mode] at hi
            cases hi
          · rw [bg.mode] at h
            exact h.not_run.elim

/-- A strand whose result goes nowhere has none. -/
theorem bareResult (reach : Reaches c env (Machine.start c) m) (ht : m.strand? t = some y)
    (to : y.resultTo = none) : y.result = none := by
  suffices all : ∀ t y, m.strand? t = some y → y.resultTo = none → y.result = none from all t y ht to
  refine reaches_invariant (c := c) (env := env)
    (fun m : Machine P => ∀ t y, m.strand? t = some y → y.resultTo = none → y.result = none) ?_ ?_ reach
  · intro t y hy _
    have mem : y ∈ (Machine.start c : Machine P).strands := List.mem_of_find?_eq_some hy
    rw [show y = { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] }
      from List.mem_singleton.mp mem]
  · intro m n src reach ih step t y hy to
    have inv := inv_reaches reach (inv_start c)
    by_cases live : src = .terminate
    · subst live
      exact ih t y ((strand?_same (HeldLive.terminateStrands step) t).symm.trans hy) to
    · by_cases e : t = src.concerns
      · subst e
        obtain ⟨x, X, look, here, k⟩ := kept inv.record (fun x hx => (sound reach _ x hx).fit) step live
        obtain rfl : X = y := Option.some.inj (here.symm.trans hy)
        have to' := k.result.symm.trans to
        exact k.bare to' (ih _ x look to')
      · obtain ⟨x, X, look, mv⟩ := (moved inv (everyone reach) step).resolve_left live
        rcases mv.others t y e hy with old | ⟨bg, _⟩
        · exact ih t y old to
        · exact bg.result

/-- A member's result goes nowhere. -/
theorem memberUnbound (reach : Reaches c env (Machine.start c) m) (ht : m.strand? t = some y)
    (member : y.member = true) : y.resultTo = none := by
  suffices all : ∀ t y, m.strand? t = some y → y.member = true → y.resultTo = none from all t y ht member
  refine reaches_invariant (c := c) (env := env)
    (fun m : Machine P => ∀ t y, m.strand? t = some y → y.member = true → y.resultTo = none) ?_ ?_ reach
  · intro t y hy _
    have mem : y ∈ (Machine.start c : Machine P).strands := List.mem_of_find?_eq_some hy
    rw [show y = { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] }
      from List.mem_singleton.mp mem]
  · intro m n src reach ih step t y hy isMember
    have inv := inv_reaches reach (inv_start c)
    by_cases live : src = .terminate
    · subst live
      exact ih t y ((strand?_same (HeldLive.terminateStrands step) t).symm.trans hy) isMember
    · by_cases e : t = src.concerns
      · subst e
        obtain ⟨x, X, look, here, k⟩ := kept inv.record (fun x hx => (sound reach _ x hx).fit) step live
        obtain rfl : X = y := Option.some.inj (here.symm.trans hy)
        rcases HeldLive.stepRecords step with ⟨x', X', look', _, here', fol, _⟩ | same
        · obtain rfl : x' = x := Option.some.inj (look'.symm.trans look)
          obtain rfl : X' = X := Option.some.inj (here'.symm.trans hy)
          exact k.result.trans (ih _ x' look (fol.same.member.symm.trans isMember))
        · exact ih _ X ((strand?_same same _).symm.trans hy) isMember
      · obtain ⟨x, X, look, mv⟩ := (moved inv (everyone reach) step).resolve_left live
        rcases mv.others t y e hy with old | ⟨bg, _⟩
        · exact ih t y old isMember
        · exact bg.unbound isMember

/-- A member's result goes nowhere, so it has none. -/
theorem memberResult (reach : Reaches c env (Machine.start c) m) (ht : m.strand? t = some y)
    (member : y.member = true) : y.result = none :=
  bareResult reach ht (memberUnbound reach ht member)

/-- No strand is to be joined by two: at a reached machine a strand that two
strands' frames started, or two joins wait for, is one strand's. -/
theorem kidsApart (reach : Reaches c env (Machine.start c) m) (hs : m.strand? s = some x)
    (ht : m.strand? t = some y) {i : StrandId} (hi : i ∈ kidsOf x.frames x.mode)
    (hi' : i ∈ kidsOf y.frames y.mode) : s = t := by
  obtain ⟨o, j, e, own⟩ := (sound reach s x hs).kids i hi
  obtain ⟨o', j', e', own'⟩ := (sound reach t y ht).kids i hi'
  obtain ⟨rfl, _⟩ := sameEdge (e.symm.trans e')
  exact own.unique own' ⟨x, hs⟩ ⟨y, ht⟩

/-- At a reached machine a strand that owes a step runs rows. -/
theorem owesRuns (reach : Reaches c env (Machine.start c) m) (hs : m.strand? s = some x)
    (owes : x.pending ≠ []) : x.mode = .run :=
  (sound reach s x hs).fit.owing owes

/-- The object of each word a guard has read exists. -/
theorem readExists (reach : Reaches c env (Machine.start c) m) (hs : m.strand? s = some x) {p : Place}
    (hp : Read x.mode p) {w : ObjId} (hw : p.root = .word w) : m.obj? w ≠ none :=
  (sound reach s x hs).read p hp w hw

/-- A strand that is there keeps where its result goes. -/
theorem resultKept (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (ht : m.strand? t = some y) : (n.strand? t).map (·.resultTo) = (m.strand? t).map (·.resultTo) := by
  have records := (frameRecords C P c env m n src reach step).1
  by_cases same : n.strand? t = m.strand? t
  · rw [same]
  by_cases e : t = src.concerns
  · subst e
    by_cases live : src = .terminate
    · subst live
      exact absurd (strand?_same (HeldLive.terminateStrands step) _) same
    · obtain ⟨x, X, look, here, k⟩ := kept (inv_reaches reach (inv_start c)).record
        (fun x hx => (sound reach _ x hx).fit) step live
      rw [here, look, Option.map_some, Option.map_some, k.result]
  · have := (records t e same).1
    rw [ht] at this
    cases this

/-- A step that makes no event of a statement on `k` taking effect or
completing changes for no other strand whether some strand but it holds
`k`. -/
theorem holders {k : ObjId} {r : StrandId} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (no : ¬ Told m n k) :
    (∃ x ∈ n.strands, x.id ≠ r ∧ k ∈ x.holding) ↔ ∃ x ∈ m.strands, x.id ≠ r ∧ k ∈ x.holding := by
  by_cases live : src = .terminate
  · subst live
    rw [HeldLive.terminateStrands step]
  obtain ⟨x, X, look, here, keeps⟩ := kept (inv_reaches reach (inv_start c)).record
    (fun x hx => (sound reach _ x hx).fit) step live
  have held := (keeps.held k).resolve_right no
  have ids : X.id = x.id := (foundId here).trans (foundId look).symm
  constructor
  · rintro ⟨z, hz, ne, hk⟩
    rcases HeldLive.stepRecords step with ⟨x', X', look', _, here', _, each⟩ | same
    · obtain rfl : x' = x := Option.some.inj (look'.symm.trans look)
      obtain rfl : X' = X := Option.some.inj (here'.symm.trans here)
      rcases each z hz with old | rfl | born
      · exact ⟨z, old, ne, hk⟩
      · exact ⟨x', List.mem_of_find?_eq_some look, ids ▸ ne, held.mp hk⟩
      · rw [born.holding] at hk
        cases hk
    · exact ⟨z, same ▸ hz, ne, hk⟩
  · rintro ⟨z, hz, ne, hk⟩
    have found := strand?_of_nodup (strandIds_nodup reach) hz
    by_cases e : z.id = src.concerns
    · obtain rfl : z = x := Option.some.inj (found.symm.trans (e ▸ look))
      exact ⟨X, List.mem_of_find?_eq_some here, ids ▸ ne, held.mpr hk⟩
    · have same : n.strand? z.id = m.strand? z.id := Classical.byContradiction fun d => by
        have := ((frameRecords C P c env m n src reach step).1 _ e d).1
        rw [found] at this
        cases this
      exact ⟨z, List.mem_of_find?_eq_some (same.trans found), ne, hk⟩

theorem emit_ends (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).ends = m.ends := by
  unfold Machine.emit
  split <;> rfl

/-- A step after which the execution has ended makes an event that ends
it. -/
theorem endingEvent (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (running : m.ended = none) (ended : n.ended ≠ none) : ∃ e ∈ stepEvents m n, e.ending = true := by
  have counted := (stepCountsFromEvents C P c env m n src reach step).2.2
  suffices more : m.ends < n.ends by
    refine List.countP_pos_iff.mp ?_
    omega
  rcases endsOnlyByItsSource C P c env m n src step running ended with
    rfl | ⟨s, fs, ctl, rfl, ⟨st, f, store, evs, look, pending, mode, frames, exec⟩, how⟩
  · simp only [stepAt] at step
    split at step
    · obtain ⟨_, _, _, _, ends, _⟩ := StepCounts.terminated (inv_reaches reach (inv_start c)).record step
      omega
    · cases step
  · have id := foundId look
    obtain ⟨store', evs', ctl', m₂, e, exec', control, eq⟩ :=
      ReplaySteps.rowNext (show stepBy c env m s = some n from step) look pending mode frames
    rw [exec] at exec'
    cases exec'
    have rowEnds : (ReplaySteps.rowMachine m st.id store evs).ends = m.ends := by
      unfold ReplaySteps.rowMachine
      obtain ⟨os, e⟩ := FrameReads.noteClaims_objects (RowEvent.accesses evs)
        (({ m with store := store } : Machine P).emit st.id (evs.map RowEvent.toEvKind))
      rw [e]
      exact emit_ends _ _ _
    suffices both : m₂.ends = m.ends ∧ 0 < e.count .ending by
      have : n.ends = m₂.ends + e.count .ending := by rw [eq]; rfl
      omega
    rcases how with ⟨root, rfl, results, rfl⟩ | ⟨fn, args, status, dest, rfl⟩
    · have empty : st.id = [] := id.trans root
      rw [empty] at rowEnds
      simp only [applyControl, empty, List.isEmpty_nil, ↓reduceIte] at control
      split at control
      · cases control
      · cases control
        exact ⟨(emit_ends _ _ _).trans rowEnds, by simp [List.count_append]⟩
    · simp only [applyControl] at control
      split at control
      · cases control
      · cases control
        exact ⟨(emit_ends _ _ _).trans rowEnds, by simp [List.count_append]⟩

/-- A strand that is joining and steps makes the event of each strand it
joins. -/
theorem joinEvents (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) (hs : m.strand? src.concerns = some x) {ids : List StrandId} {cells : List Cell}
    {next : P} (hm : x.mode = .joining ids cells next) {i : StrandId} (hi : i ∈ ids) :
    ∃ e ∈ stepEvents m n, e.kind = .join i := by
  have inv := inv_reaches reach (inv_start c)
  have hp : x.pending = [] := Classical.byContradiction fun h => by
    have := owesRuns reach hs h
    rw [hm] at this
    cases this
  cases src with
  | terminate => exact absurd rfl live
  | host s =>
    simp only [stepAt] at step
    have hs : m.strand? s = some x := hs
    split at step
    · simp only [produceStep, hs, hm] at step
      cases step
    · cases step
  | strand s =>
    have hs : m.strand? s = some x := hs
    obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
    obtain ⟨hend, ⟨x', hs', active⟩, room⟩ := stepStrand_next_shape raw
    obtain rfl : x = x' := Option.some.inj (hs.symm.trans hs')
    rw [ReplaySteps.commitOf step raw]
    simp only [stepStrand, hend, hs, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
    split at raw
    · cases raw
    split at raw <;> try contradiction
    rename_i m₃ h₃
    split at raw <;> try contradiction
    rename_i m₄ h₄
    cases raw
    have base := ((FrameStep.Rel.refl (s := s) inv).emit s (ids.map EvKind.join)).now
    have rel := (FrameStep.Rel.results (FrameStep.Rel.reduceAll (FrameStep.Rel.refl (s := s) base) h₃) h₄).emit s
      ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₄))
    obtain ⟨more, tr⟩ := rel.trace
    rw [PlaceFrame.emit_trace m s _ inv.record, List.append_assoc] at tr
    refine ⟨{ strand := s, kind := .join i, origin := m.originOf s }, ?_, rfl⟩
    have ev := StepCounts.stepEvents_append (m := m) (n := (m₄.emit s
      ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₄)))) tr.symm
    show _ ∈ stepEvents m (m₄.emit s ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₄)))
    rw [ev]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map_of_mem hi, rfl⟩)

end Reached

end Kernel.StepKeeps
