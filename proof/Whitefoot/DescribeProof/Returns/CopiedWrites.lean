module

public import Whitefoot.CallProof.OutsideKept
public import Whitefoot.DescribeProof.Returns.CallBeside
public import Whitefoot.DescribeProof.HeldReferences.Spots
public import Whitefoot.DescribeProof.WaysKept.WindowStart

/-!
# What a call leaves around a destination that kept its value

An in-place update that copies its first argument leaves the value at its destination, and
the callee's row writes no place that meets it [OP-12, EFF-5]. The callee can still write
beside it in the same root, and can change the length of a window the destination lies in.
So the value at the destination is the same when the callee has returned, and so is the
head of each value around it. Of a window around it the words but the length are the same,
and where the length is not, the window is a value of its type at both ends (`CopiedStore`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallWrites StepHeads _root_.Kernel.WaysKept
open RowKept (SameHead)
open HeldReferences (covers_comparable)

/-- What a call left of the place `dest` and of what lies around it. -/
structure CopiedStore {T : Type} (tc : TypeCells T) (rt : Root → Option T) (s t : Store) (dest : Place) : Prop where
  value : ∀ q : Place, dest.covers q = true → t.get? q = s.get? q
  heads : ∀ z : Place, z.covers dest = true → z ≠ dest → SameHead (s.get? z) (t.get? z)
  words : ∀ (p : Place) (u : T) (c d : Owned), RowEdit.storageAt tc s rt p = some u → p.covers dest = true → p ≠ dest →
    s.get? p = some (.owned c) → t.get? p = some (.owned d) →
      (∀ i, i ≠ Layout.slots → i ≠ Layout.len → d.at? [i] = c.at? [i]) ∧
        (d.at? [Layout.len] = c.at? [Layout.len] ∨
          (∃ n, fitsF tc n u c [] = true) ∧ ∃ n, fitsF tc n u d [] = true)

private theorem owned_inj : ∀ {x y : Option Owned}, x.map Held.owned = y.map Held.owned → x = y
  | none, none, _ => rfl
  | some _, some _, h => by
    cases h
    rfl
  | none, some _, h => by cases h
  | some _, none, h => by cases h

private theorem shape_of_head {x y : Option Held} (h : SameHead x y) : x.map Held.shape = y.map Held.shape := by
  cases h with
  | same => rfl
  | agg len => simp [Held.shape, len]
  | keyed numbers => simp [Held.shape, numbers]

section Machines

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m n : Machine P}
  {st : Strand P} {f : Frame P} {before store : Store} {evs : List RowEvent} {w : Ongoing R.run}
  {args : List (String × Held)} {rt : Root → Option Ty} {dest p : Place}

/-- No place the call writes at meets one saved for its result, unless that is a whole
binding of the caller. -/
theorem chosen_apart (h : CallWrites.Begun w m before args) (checked : Checked w before args rt)
    {k g : Frame P} {rest : List (Frame P)} {x : Strand P} (there : m.strand? w.call.strand = some x)
    (frames : x.frames = k :: g :: rest) (listed : dest ∈ k.dests) (other : ∀ y, dest ≠ Place.binding g.act y) :
    ∀ c, w.chosen c → dest.overlaps c = false := by
  obtain ⟨y, g', run, act⟩ := h.running
  have reach := h.reached
  have history := allAgree_of_agreeing returnAgrees R.run m reach
  obtain ⟨_, live, found, pending, mode, cs, stack⟩ := run
  obtain rfl := Option.some.inj (found.symm.trans there)
  obtain ⟨rfl, _⟩ := List.cons.inj (frames.symm.trans stack)
  obtain ⟨above, g'', shape, act', ⟨_, point⟩, _⟩ := h.under.parts found
  have order := WaitingWrites.order_of reach live found
  rw [frames] at order shape
  obtain ⟨rfl, rfl⟩ := (front_order shape order.acts).2.2.2 (act.trans act'.symm)
  have all := history.agree.2 live _ _ found
  rw [Strand.awaited_run mode, pending, frames] at all
  obtain ⟨_, low⟩ := all
  obtain ⟨_, waits, _⟩ := low
  obtain ⟨_, _, b, _, held⟩ := WaitingWrites.waits_of reach waits
  intro c hc
  obtain ⟨e, inRow, cat, v, passed, sel⟩ := checked.writes c hc
  have writes : WaitingWrites.Writes R.run m id k c := by
    refine ⟨w.call.fn, w.body, by simp [NodeMap.functionAt, point], h.under.body, ?_⟩
    show c ∈ writeEntryPlaces m.store w.body k.act
    rw [act]
    refine List.mem_flatMap.mpr ⟨e, inRow, ?_⟩
    simp only [cat, beq_self_eq_true, ↓reduceIte]
    rw [h.root passed]
    exact sel
  have prot : dest ∈ protectedDest R.tc b g.act k.dests := Classical.byContradiction fun no => by
    obtain ⟨y, _, eq, _⟩ := WaitingKept.unprotected listed no
    exact other y eq
  have apart := List.all_eq_true.mp (held.allows c writes).2.2 dest prot
  simpa using apart

/-- An event of the call that replaces a place there before it, or one above it, does so
under a place the call writes at. -/
theorem covered_chosen {ctl : Control P} (h : CallWrites.Begun w m before args)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n) (reach : R.run.Reached n)
    (run : R.run.Running n w.call.strand st f) (res : R.result n st f = .ok store evs ctl) (old : w.Old p.root)
    (covered : Covered (stepEvents m (n.afterRow w.call.strand store evs)) p) :
    ∃ c, w.chosen c ∧ c.covers p = true := by
  obtain ⟨k, le, atEnd, new, grows, spares⟩ :=
    h.under.steps_across h.reached.2.2.1 (Realized.run_passesAbove.mpr path) reach fun _ => run.2.1
  obtain ⟨more, longer, rows⟩ :=
    ExitSeparate.afterRow_new n w.call.strand store evs (ExitHistory.recording reach)
  have events : stepEvents m (n.afterRow w.call.strand store evs) = new ++ more :=
    StepCounts.stepEvents_append (by rw [longer, grows]; simp)
  obtain ⟨e, he, x, kind, writes, over⟩ := covered
  have root : x.place.root = p.root := (ov_covers_iff.mp over).1.symm
  have ne : x.kind ≠ .read := fun read => by simp [Access.writes, read] at writes
  have finish : ∀ j hj, (w.atNumber j hj).Spares e → ∃ c, w.chosen c ∧ c.covers p = true := fun j hj spared => by
    have older : (w.atNumber j hj).Old x.place.root := by
      rw [root]
      exact old
    obtain ⟨c, chosen, above, _⟩ := spared.changes x kind ne older
    exact ⟨c, chosen, ov_covers_trans above over⟩
  rw [events] at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨j, hj, _, spared⟩ := spares e he
    exact finish j hj spared
  · obtain ⟨ev, mem, made⟩ := rows e he
    exact finish k le (atEnd.row reach (allAgree_of_agreeing returnAgrees R.run n reach) run res mem made)

/-- What the whole call leaves around a place that no place it writes at meets. The types
`rt` are those of the roots at the calling row. -/
theorem copied_store {out : List Owned} (h : CallWrites.Begun w m before args) (checked : Checked w before args rt)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n) (reach : R.run.Reached n)
    (run : R.run.Running n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (current : ∃ k le, (w.atNumber k le).At n ∧ f.act = (w.atNumber k le).call.act)
    (written : ∀ y T, (y, T, BindMode.ref) ∈ w.body.params → w.body.writesParam y = true → ∀ u,
      (entryName y, u) ∈ args → selFitsExcept R.tc store [] T u.sel? = true)
    (old : w.Old dest.root) (present : before.holds dest = true)
    (lower : ∀ p T, p.root = dest.root → RowEdit.storageAt R.tc before rt p = some T →
      RowEdit.storageAt R.tc m.store (R.run.rootTy w.below m.store) p = some T)
    (apart : ∀ c, w.chosen c → dest.overlaps c = false) : CopiedStore R.tc rt before store dest := by
  have unmoved := h.unmoved old
  have first : ∀ q : Place, q.root = dest.root → m.store.get? q = before.get? q := fun q eq =>
    FrameStep.get?_of_root (by rw [eq]; exact unmoved)
  have law : LawfulCells R.tc := CountRows.cells_lawful reach
  obtain ⟨edits, _⟩ :=
    h.ready.edits_above (Realized.run_passesAbove.mpr path) reach run res rfl current old present unmoved
  have kept : CallProof.KeptOutside (fun r => r = dest.root) w.chosen before store := fun r eq => by
    rw [eq]
    exact edits
  have clear : ∀ c, w.chosen c → ∀ z : Place, z.covers dest = true → c.covers z = false := fun c hc z over =>
    Bool.eq_false_iff.mpr fun hit =>
      Bool.false_ne_true ((Bool.or_eq_false_iff.mp (apart c hc)).2.symm.trans (ov_covers_trans hit over))
  have heads : ∀ z : Place, z.covers dest = true → z ≠ dest → SameHead (before.get? z) (store.get? z) :=
    fun z over _ => kept.head (ov_covers_iff.mp over).1.symm fun c hc => clear c hc z over
  refine ⟨fun q over => kept.apart (ov_covers_iff.mp over).1 fun c hc => ?_, heads, fun p T c d storage over ne left right => ?_⟩
  · have off := Bool.or_eq_false_iff.mp (apart c hc)
    exact ov_apart_of_covers (Bool.or_eq_false_iff.mpr ⟨off.2, off.1⟩) (ov_covers_refl c) over
  have root : p.root = dest.root := (ov_covers_iff.mp over).1.symm
  have word : ∀ i, store.get? (p.below [i]) = before.get? (p.below [i]) → d.at? [i] = c.at? [i] := fun i eq => by
    rw [ov_get_path left, ov_get_path right] at eq
    exact owned_inj eq
  by_cases constant : ∃ n, dest.root = .constant n
  · obtain ⟨n, eq⟩ := constant
    have still : store.root? p.root = before.root? p.root := by
      rw [root, eq]
      exact h.consts reach res n
    exact ⟨fun i _ _ => word i (FrameStep.get?_of_root (q := p.below [i]) still),
      .inl (word _ (FrameStep.get?_of_root (q := p.below [Layout.len]) still))⟩
  refine ⟨fun i slots len => word i ?_, ?_⟩
  · have older : w.Old p.root := by
      rw [root]
      exact old
    have there : m.store.holds p = true := by
      unfold Store.holds
      rw [first p root, left]
      rfl
    rcases call_word h checked path reach run res older (h.standing there) (fun n eq => constant ⟨n, root.symm.trans eq⟩)
        (lower p T root storage) slots len with covered | same
    · obtain ⟨z, hz, hit⟩ := covered_chosen h path reach run res older covered
      rw [clear z hz p over] at hit
      cases hit
    · exact same.trans (first (p.below [i]) root)
  by_cases same : store.get? (p.below [Layout.len]) = before.get? (p.below [Layout.len])
  · exact .inl (word _ same)
  refine .inr ?_
  obtain ⟨z, hz, hit⟩ : ∃ z, w.chosen z ∧ z.overlaps (p.below [Layout.len]) = true :=
    Classical.byContradiction fun none_ => same (kept.apart (q := p.below [Layout.len]) root fun z hz =>
      Bool.eq_false_iff.mpr fun hit => none_ ⟨z, hz, hit⟩)
  have zroot : z.root = dest.root := by
    rcases Bool.or_eq_true_iff.mp hit with up | down
    · exact (ov_covers_iff.mp up).1.symm.trans root
    · exact (ov_covers_iff.mp down).1.trans root
  have holes := h.ready.holes checked written dest.root
  obtain ⟨y, hy, above⟩ := holes.over z hz zroot
  obtain ⟨U, typed, fitCall, fitEnd⟩ := holes.typed y hy
  have address : RowEdit.addressTy R.tc before rt y = some U :=
    CallFill.address_of_typed (fun n eq => constant ⟨n, (holes.root y hy).symm.trans eq⟩) typed
  have off : (p.below [Layout.len]).covers y = false := RowEditAccess.word_apart storage (by decide) address
  have wordUnder : y.covers (p.below [Layout.len]) = true := by
    rcases Bool.or_eq_true_iff.mp hit with up | down
    · exact ov_covers_trans above up
    · rcases covers_comparable above down with yes | no
      · exact yes
      · rw [off] at no
        cases no
  have under : y.covers p = true := by
    rcases cover_one wordUnder with yes | eq
    · exact yes
    · rw [eq, ov_covers_refl] at off
      cases off
  have types : ∀ q : Place, q.covers p = true → RowEdit.addressTy R.tc before rt q = RowEdit.addressTy R.tc store rt q :=
    fun q hq => address_shapes fun z up strict => shape_of_head (heads z (ov_covers_trans up (ov_covers_trans hq over))
      fun eq => by
        have around : q.covers z = true := by
          rw [eq]
          exact ov_covers_trans hq over
        rw [strict] at around
        cases around)
  have addressP := (RowEdit.storage_facts storage).1
  exact ⟨FitEdit.fit_down law fitCall address addressP under left,
    FitEdit.fit_down law fitEnd ((types y under).symm.trans address)
      ((types p (ov_covers_refl p)).symm.trans addressP) under right⟩

end Machines

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

open ClauseReads in
/-- **A call that enters a body** and was made with a value at its destination. The
destination lies in a root of what the call passed, as any that the call can change does. -/
theorem body_copied (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    {dest : Place} (listed : dest ∈ dests) (present : store.holds dest = true)
    (other : ∀ y, dest ≠ Place.binding g.act y)
    {name : String} {v : Held} {us : List Place} (given : (name, v) ∈ passed) (ht : v.targets = some us)
    {q : Place} (target : q ∈ us) (inRoot : dest.root = q.root) :
    CopiedStore (R.cells src) ((w.realized src env start received).run.rootTy strand.frames store) store atEnd.store
      dest := by
  obtain ⟨under, n, later, below, callers, returns, afterRow, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready (h.lands free (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior)))) now,
      Others.read_ready (h.runsAt free reach₀).toLandsAt row.ready, eq]
  obtain ⟨n₁, step, path, segment⟩ := callee_segment ex row returns afterRow frames waits same
  obtain ⟨owned₀, run₀⟩ := (h.runsAt free reach₀).owned
  have owned₁ := (h.runsAt free (reach₀.tail (s := .strand s) step)).source
  have ownedₙ := (h.runsAt free reachₙ).source
  have from_ : (w.realized src env start received).run.StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.edge owned₀.2.2.1 (src := .strand s) step, step⟩
  obtain ⟨live, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans foundₙ)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  have running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env made s
      strand g := ⟨reach₀, live, row.running, pending, mode, rest, stack⟩
  have runₙ : RunningFrame (w.realized src env start received).code (w.realized src env start received).env n s
      under k := ⟨reachₙ, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩
  obtain ⟨fn, j, b, node, e, fa, ws, cb, _, point, caller, atNode, last, called, _, body, _⟩ :=
    call_sides h.static owned₀ run₀ running stack row.row
  obtain ⟨_, begun, checked, _⟩ := CallWrites.call_checked_with_destinations from_ owned₁ pending mode stack
    row.row point caller atNode last called body
  obtain ⟨number, le, current⟩ :=
    begun.under.along owned₁.2.2.1 ((Realized.run_passesAbove (R := w.realized src env start received)).mpr path) ownedₙ
  obtain ⟨lastAct, lastStack, _⟩ := waiting_top current ownedₙ runₙ
    ⟨below, callers, frames, { g with point := resume }, List.mem_cons_self, waits⟩
  obtain ⟨_, _, _, _, copy⟩ := passed_reference begun checked given ht
  obtain ⟨_, _, run₁, act₁⟩ := begun.running
  have old := (begun.under.passed_old begun.first begun.reached run₁ act₁ (begun.root copy) ht).1 q target
  rw [← inRoot] at old
  have endEx := execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior))
  have written := written_chain (h.runsAt free reachₙ) endEx segment begun.ready checked runₙ lastStack resₙ rfl
  obtain ⟨_, _, _, x, found, stacked⟩ := from_.callControl pending mode stack row.row
  rw [Machine.afterRow_store]
  exact copied_store begun checked path ownedₙ (Realized.run_running.mpr runₙ) resₙ ⟨number, le, current, lastAct⟩
    written old present
    (fun p T root storage => calling_storage from_ pending mode stack row.row
      (by rw [root]; exact begun.unmoved old) storage)
    (chosen_apart begun checked found stacked listed other)

end Kernel.DescribeProof.Returns
