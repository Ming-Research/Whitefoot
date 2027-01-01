module

public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.SuppliedEntry
public import Whitefoot.OwnProofs.CallWrites
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.StackLocal
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.StateHeld

/-!
# The references a library function was passed stay valid (part L8, #2176)

`suppliedReferencesValid` gives the second half of `SuppliedReturnsReadThere`. A
library definition is entered with each reference parameter bound to a valid
reference, and the same one at the binding that keeps it (`LibraryRun`). From
there to the return (`kept_since`):

- a step of the strand, or of the host for it, gives the event bounds
  (`ParameterEvents`). `CallWrites.valid_over` lifts them to the history;
- a step of another source ends no reference through a root the strand can read
  (`Others.source_apart`), and what the two references select and depend on is in
  such roots: bindings of the strand, constants, and the states of objects the
  strand holds (`roots_readable`).

The steps are those of the execution. No part of this reads a node of the
definition's.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.SuppliedReferences

open StrandLocal ReadyArrivalsProof

/-- An event apart from the roots a reference needs does not end it. -/
theorem preserves_of_apart {Z : Root → Prop} {e : Event} (h : EvApart Z e) {r : Root} {ts : List Place}
    {base : RefSupport} (own : Z r) (roots : ExitFacts.rootsOf ts base Z) : CallWrites.PreservesRef r ts base e := by
  have all : ∀ q ∈ ts ++ base.places, Z q.root := fun q hq =>
    (List.mem_append.1 hq).elim (roots.1 q) (roots.2 q)
  constructor
  · intro q us b kind same
    exact h.1 q us b kind (by rw [same]; exact own)
  · intro rs kind x hx
    exact ⟨fun same => h.2.2.1 rs kind x hx (by rw [same]; exact own),
      fun q hq same => h.2.2.1 rs kind x hx (by rw [← same]; exact all q hq)⟩
  · intro o kind q hq same
    exact h.2.2.2 o kind (by rw [← same]; exact all q hq)
  · intro a kind ne
    refine ⟨fun q hq => Bool.eq_false_iff.2 fun over => h.2.1 a kind ne ?_,
      fun q hq => Bool.eq_false_iff.2 fun over => h.2.1 a kind ne ?_⟩
    · simp only [machineRel, Bool.and_eq_true, beq_iff_eq] at over
      rw [over.1.1]
      exact roots.1 q hq
    · rw [← (ov_covers_iff.1 over).1]
      exact roots.2 q hq
  · intro a kind takes _ q hq
    refine Bool.eq_false_iff.2 fun over => h.2.1 a kind (by rw [takes]; decide) ?_
    rw [← (ov_covers_iff.1 over).1]
    exact roots.1 q hq

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- What the last reference bound at an entry copy selects and depends on is in
roots the activation's strand can read, in each machine in which a strand has a
frame of the activation: it holds each object whose state is among them. -/
theorem roots_readable {m : Machine SourcePt} (reach : (w.realized src env start received).run.Reached m)
    (live : m.ended = none) {s : StrandId} {st : Strand SourcePt} (found : m.strand? s = some st)
    {g : Frame SourcePt} (hg : g ∈ st.frames) (own : g.act.1 = s) {x : String} {i : Nat} {ts : List Place}
    {base : RefSupport} (last : lastBind m.trace (.binding g.act (entryName x)) = some (i, ts, base))
    (near : ExitFacts.rootsOf ts base (ExitFacts.accessible .machine g.act))
    (plain : ExitFacts.rootsOf ts base (·.isFrozen = false)) :
    ExitFacts.rootsOf ts base (Readable ActOrder.machine.home s st.holding) := by
  have held : ∀ o, ExitFacts.UsesState ts base o → o ∈ st.holding := fun o uses =>
    StateHeld.named_held atomicStackHolds reach live found g hg o (.inl ⟨x, i, ts, base, last, uses⟩)
  constructor
  · intro q hq
    refine readable_of_accessible (ord := .machine) (act := g.act) own _ (plain.1 q hq) (near.1 q hq) ?_
    cases eq : q.root with
    | state o => exact held o (.inl (.inl ⟨q, hq, eq⟩))
    | _ => exact True.intro
  · intro q hq
    refine readable_of_accessible (ord := .machine) (act := g.act) own _ (plain.2 q hq) (near.2 q hq) ?_
    cases eq : q.root with
    | state o =>
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
        exact held o (.inl (.inr ⟨b, Option.mem_toList.1 hb, eq⟩))
      · exact held o (.inr ⟨q, hq, eq⟩)
    | _ => exact True.intro

/-- From the entry of an activation of the strand `s` on, as long as a strand has
a frame of it, the bindings `x` and `entryName x` hold the reference they were
given, and it is valid, where the strand's own steps keep the two
(`ParameterKept.kept`). -/
theorem kept_since (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {ms : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env ms) {m₀ : Machine SourcePt} {before : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} (own : act.1 = s) {x : String} {ts : List Place} {base : RefSupport}
    (near : ExitFacts.rootsOf ts base (ExitFacts.accessible .machine act))
    (plain : ExitFacts.rootsOf ts base (·.isFrozen = false))
    {v : Held} (targets : v.targets = some ts) (support : v.support = base)
    (kept : ∀ m m' by_, Reaches (R.code src) env m₀ m → by_ = .strand s ∨ by_ = .host s →
      stepAt (R.code src) env m by_ = some m' → (∃ st ∈ m'.strands, ∃ g ∈ st.frames, g.act = act) →
      ∀ y, y = x ∨ y = entryName x → ParameterEvents m.trace m'.trace (.binding act y) v)
    (given : ∀ y, y = x ∨ y = entryName x →
      (∃ i, lastBind m₀.trace (.binding act y) = some (i, ts, base)) ∧ refValid m₀.trace (.binding act y) = true)
    (stays : ∀ n later, (m₀ :: before) <:+ (n :: later) → (n :: later) <:+ ms →
      ∃ y ∈ n.strands, ∃ g ∈ y.frames, g.act = act) :
    ∀ (later : List (Machine SourcePt)) (n : Machine SourcePt), (m₀ :: before) <:+ (n :: later) →
      (n :: later) <:+ ms → n.ended = none → Reaches (R.code src) env m₀ n ∧ ∀ y, y = x ∨ y = entryName x →
        (∃ i, lastBind n.trace (.binding act y) = some (i, ts, base)) ∧ refValid n.trace (.binding act y) = true := by
  intro later
  induction later with
  | nil =>
    intro n since _ _
    obtain ⟨rfl, _⟩ := List.cons.inj (since.eq_of_length_le (by simp))
    exact ⟨.refl _, given⟩
  | cons p rest ih =>
    intro n since upTo live
    rcases List.suffix_cons_iff.1 since with eq | since'
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨.refl _, given⟩
    · have ex' := execution_suffix _ n (p :: rest) ex upTo
      obtain ⟨⟨by_, step⟩, ex0⟩ := execution_tail ex'
      have upTo' : (p :: rest) <:+ ms := (List.suffix_cons _ _).trans upTo
      have liveP := running_of_stepAt step
      obtain ⟨reach, was⟩ := ih p since' upTo' liveP
      have step' : stepAt (R.code src) env p by_ = some n := (stepAt_started _ _ _ _).symm.trans step
      refine ⟨reach.tail step', fun y hy => ?_⟩
      obtain ⟨⟨i, last⟩, valid⟩ := was y hy
      by_cases mine : by_ = .strand s ∨ by_ = .host s
      · obtain ⟨events, trace, facts⟩ := kept p n by_ reach mine step' (stays n _ since upTo) y hy
        rw [trace]
        have preserves := facts ts targets
        rw [support] at preserves
        obtain ⟨last', valid'⟩ := CallWrites.valid_over events last valid preserves
        exact ⟨⟨i, last'⟩, valid'⟩
      · obtain ⟨st, hst, g, hg, act_⟩ := stays p rest since' upTo'
        obtain ⟨reached, run⟩ := (h.runsAt free (newest_reached ex0)).owned
        have ids : g.act.1 = st.id := ExitHistory.frame_ids reached liveP hst g hg
        have id_ : st.id = s := ids.symm.trans ((congrArg Prod.fst act_).trans own)
        have found : p.strand? s = some st := by
          rw [← id_]
          exact OtherRoots.strand_of reached hst
        obtain ⟨⟨j, copy⟩, _⟩ := was (entryName x) (.inr rfl)
        have roots := roots_readable reached liveP found hg (ids.trans id_) (by rw [act_]; exact copy)
          (by rw [act_]; exact near) plain
        obtain ⟨new, trace, apart⟩ := Others.source_apart (R := (w.realized src env start received).run) reached run
          ((h.lands free ex').edge (newest_reached ex0) step) step live (fun e => mine (.inl e)) (fun e => mine (.inr e))
          found (List.ne_nil_of_mem hg)
        rw [trace]
        obtain ⟨last', valid'⟩ := CallWrites.valid_over new last valid fun e he =>
          preserves_of_apart (apart e he) (show act.1 = s from own) roots
        exact ⟨⟨i, last'⟩, valid'⟩

/-- Validity at both histories and the type of the final contents, for a
reference of the particular activation the call entered. -/
theorem kept_at_return (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {n m₀ atEnd : Machine SourcePt} {later before prior : List (Machine SourcePt)}
    {s : StrandId} {st : Strand SourcePt} {k f₀ : Frame SourcePt} {rs : List Owned}
    {store₀ : Store} {args : List (String × Held)} {x : String} {v : Held} {ts : List Place}
    {sig : EntrySig (R.setting src)} {xty : (R.setting src).Ty}
    (ex : Execution (R.started src start received) env (n :: later))
    (returns : FrameReturns R src prior s st n later k rs atEnd)
    (run : RunningFrom (R.code src) env (R.startOf src start) n s st k)
    (same : k.act = f₀.act) (own₀ : f₀.act.1 = s) (within : (m₀ :: before) <:+ (n :: later))
    (stays : ∀ u l, (m₀ :: before) <:+ (u :: l) → (u :: l) <:+ (n :: later) →
      ∃ y ∈ u.strands, ∃ j ∈ y.frames, j.act = f₀.act)
    (bindings : EntryRows.Bound m₀ store₀ f₀.act args)
    (given : (x, v) ∈ args) (copy : (entryName x, v) ∈ args) (targets : v.targets = some ts)
    (keeps : ParameterKept R src env start sig m₀ s f₀.act x xty v) :
    (R.setting src).refValid (R.history src n.trace) (.binding k.act x) = true ∧
    (R.setting src).refValid (R.history src atEnd.trace) (.binding k.act (entryName x)) = true ∧
    ∀ rty q, (R.setting src).referent xty = some rty →
      captureTyped (R.setting src) rty (sig.ranges.lookup x) m₀.store q v = true →
      captureTyped (R.setting src) rty (sig.ranges.lookup x) atEnd.store q v = true := by
  have ex₀ := execution_suffix _ m₀ before ex within
  obtain ⟨reached₀, _⟩ := (h.runsAt free (newest_reached ex₀)).owned
  have bound : ∀ y, (y, v) ∈ args → m₀.store.root? (.binding f₀.act y) = some v := fun y mem => by
    rw [bindings.stored]
    exact bindArgs_lookup _ _ _ bindings.distinct mem
  have recorded : ∀ y, y = x ∨ y = entryName x → (∃ i, lastBind m₀.trace (.binding f₀.act y) = some (i, ts, v.support)) ∧
      refValid m₀.trace (.binding f₀.act y) = true := by
    intro y hy
    have mem : (y, v) ∈ args := by rcases hy with rfl | rfl <;> assumption
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt reached₀ _ _ _ (bound y mem) targets
    exact ⟨⟨i, last⟩, bindings.valid y v ts mem targets⟩
  obtain ⟨since, all⟩ := kept_since h free ex own₀ (StackOrder.targetsAt reached₀ (bound x given) targets)
    (((h.frozenUnread m₀ (newest_reached ex₀)).1).roots (bound x given) targets)
    targets rfl keeps.kept recorded stays later n within (List.suffix_refl _) returns.ready.1
  obtain ⟨store, events, row, rfl⟩ := returns.row
  rw [same]
  have end_ := keeps.atEnd n st k store events rs since run same row
  obtain ⟨new, trace, facts⟩ := end_.1
  obtain ⟨⟨_, last⟩, valid⟩ := all _ (.inr rfl)
  have still := (CallWrites.valid_over new last valid (facts ts targets)).2
  rw [← trace] at still
  exact ⟨(h.validity _ _).1.trans (all x (.inl rfl)).2,
    (h.validity _ _).1.trans still, by rw [Machine.afterRow_store]; exact end_.2⟩

end DescribeProof.SuppliedReferences

open DescribeProof DescribeProof.SuppliedReferences in
/-- Where a library function returned, each reference parameter that a clause of
a call's return reads through is valid (`SuppliedReferencesValid`). -/
theorem suppliedReferencesValid :
    RowsPassArguments → EntryArgumentsApart → BeforeReads fun R src _ _ _ prior => SuppliedReferencesValid R src prior := by
  intro passes apart covered formed typed others rows ways references R w permits src env start received h free m prior so
    s under n later k rs atEnd returns fn sig ty written marked decl q p acts info after into callee x xty param reads
  have so' := soFar_before so returns.before
  obtain ⟨live, st, found, _, owes, mode, rest, frames⟩ := returns.ready
  obtain rfl := Option.some.inj (found.symm.trans returns.running)
  have run : RunningFrom (R.code src) env (R.startOf src start) n s st k :=
    ⟨reaches_started.1 (newest_reached so'.execution), live, found, owes, mode, rest, frames⟩
  obtain ⟨m₀, before, s₀, st₀, f₀, fn', sig', ty', written', store₀, args, entered⟩ :=
    libraryEntered passes apart covered formed typed others rows ways references R w permits src env start received
      h free n later so' s st k run (h.placed.supplied _ (by rw [marked]; rfl))
  obtain rfl := Option.some.inj (marked.symm.trans entered.run.point)
  cases decl.symm.trans entered.run.declared
  -- the activation is of the strand that returns
  have ex₀ := execution_suffix _ m₀ before so'.execution entered.within
  obtain ⟨reached₀, _⟩ := (h.runsAt free (newest_reached ex₀)).owned
  obtain ⟨reached, _⟩ := (h.runsAt free (newest_reached so'.execution)).owned
  obtain ⟨_, live₀, found₀, _, _, rest₀, frames₀⟩ := entered.run.began
  have own₀ : f₀.act.1 = s₀ := (ExitHistory.frame_ids reached₀ live₀ (List.mem_of_find?_eq_some found₀) f₀
    (by rw [frames₀]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found₀)
  have own : k.act.1 = s := (ExitHistory.frame_ids reached live (List.mem_of_find?_eq_some found) k
    (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
  have same := entered.run.act
  obtain rfl : s₀ = s := by rw [← own₀, ← own, same]
  -- its entry bound the reference
  obtain ⟨v, ts, given, copy, targets⟩ := entered.references x xty param
  refine (kept_at_return (sig := sig) (xty := xty) h free so'.execution returns run same own₀ entered.within entered.stays entered.bound
    given copy targets ?_).imp_right And.left
  exact h.keeps m₀ _ st₀ f₀ _ _ _ _
    ⟨entered.run.began, entered.run.entry, entered.run.first, .refl _, entered.run.began, rfl, entered.run.first,
      entered.run.declared, entered.run.meets⟩ q p acts info after into callee x xty v param reads (by
        rw [entered.bound.stored]
        exact bindArgs_lookup _ _ _ entered.bound.distinct given)

end Kernel
