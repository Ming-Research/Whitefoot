module

public import Whitefoot.ConcurrencyProof.StepActs
public import Whitefoot.OwnProofs.WritesUnder
public import Whitefoot.OwnProofs.CallWrites
public import Whitefoot.OwnProofs.ReturnPlaces
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.ConcurrencyProof.StepCounts

/-!
# How a call changes the stores of its machines (#2030)

`CallWrites` bounds the events of a call, and `WritesUnder` says what a type's
value is after writes under given places. This file relates the two: from the
machine after the calling step to the callee's last row, an old root
(`Ongoing.Old`) of an activation that exists goes from its value to its value
by writes under the places the call's written paths select (`Ongoing.At.moves`,
`Ongoing.At.last`).

A chosen place itself may be emptied on the way: an update in the callee takes
its target's value out, and the function it calls returns the next one. At each
machine of the call the place then holds a value, or is saved in a frame above
the callee's, whose return writes it, or is where the strand writes what it
waits on the host for (`Ongoing.Present`). When the callee returns, no frame is
above its own and its strand runs rows, so the place holds a value there.
-/

@[expose] public section


namespace Kernel
namespace CallWrites

open StateHeld Strands StrandLocal
open FrameStep (Edits WrittenAt)
open StepCounts (stepEvents_append)
open WritesUnder (Under Spared)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {R : SeqRun C P Ty} {m m' n : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {store : Store} {evs : List RowEvent} {ctl : Control P} {w : Ongoing R} {r : Root} {q : Place}

/-- The activation of a binding exists; any other root needs none. -/
def Standing (r : Root) (t : Store) : Prop := ∀ act name, r = .binding act name → act ∈ t.acts

/-- The place holds a value, or a frame above the callee's writes it when it
returns, or the strand writes it when it takes what it waits on the host for. -/
def Ongoing.Present (w : Ongoing R) (m : Machine P) (q : Place) : Prop :=
  m.store.holds q = true ∨ (∃ st above g k, m.strand? w.call.strand = some st ∧
    st.frames = above ++ g :: w.below ∧ k ∈ above ∧ q ∈ k.dests) ∨ w.Awaits m q

/-- A place under a selected one that is not strictly above `q` and that covers
`q` is `q`, and so is the selected one. -/
theorem spared_same {chosen : Place → Prop} {c p : Place} (spared : Spared chosen q) (hc : chosen c)
    (above : c.covers p = true) (over : p.covers q = true) : p = q ∧ p.path.length ≤ c.path.length := by
  have whole := ov_covers_trans above over
  have le : q.path.length ≤ c.path.length :=
    Nat.le_of_not_lt fun lt => spared c hc c whole lt (ov_covers_refl c)
  obtain ⟨root, l, path⟩ := ov_covers_iff.mp over
  have first := (ov_covers_iff.mp above).2.length_le
  have size := congrArg List.length path
  rw [List.length_append] at size
  have none : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst none
  rw [List.append_nil] at path
  refine ⟨?_, by omega⟩
  cases p
  cases q
  simp only at root path
  rw [root, path]

/-- The event writes no place above `q`, and at `q` itself it leaves a value, or
takes one whose place a call's result fills again. -/
def Passes (e : Event) (q : Place) : Prop :=
  ∀ a, e.kind = .access a → a.writes = true → a.place.covers q = true →
    a.place = q ∧ (a.kind = .consume → a.updateTarget = true)

omit [Code C P] [DecidableEq Ty] in
/-- An event the call lets happen passes each place of an old root that no
selected place lies strictly above. -/
theorem Ongoing.Spares.passes {e : Event} (h : w.Spares e) (old : w.Old q.root) (spared : Spared w.chosen q) :
    Passes e q := by
  intro a kind writes over
  obtain ⟨c, hc, above, strict⟩ := h.changes a kind (fun read => by simp [Access.writes, read] at writes)
    (by rw [(ov_covers_iff.mp over).1] at old; exact old)
  obtain ⟨eq, le⟩ := spared_same spared hc above over
  refine ⟨eq, fun take => ?_⟩
  cases mark : a.updateTarget with
  | true => rfl
  | false => exact absurd (strict take mark) (Nat.not_lt.mpr le)

/-- The events between two machines come in the parts a machine between them cuts. -/
theorem events_split {a b c : Machine P} {xs ys : List Event} (first : b.trace = a.trace ++ xs.toArray)
    (second : c.trace = b.trace ++ ys.toArray) : stepEvents a c = stepEvents a b ++ stepEvents b c := by
  rw [stepEvents_append (m := a) (n := b) (new := xs) (by rw [first]; simp),
    stepEvents_append (m := b) (n := c) (new := ys) (by rw [second]; simp),
    stepEvents_append (m := a) (n := c) (new := xs ++ ys) (by rw [second, first]; simp)]

/-- The callee's activation is numbered under the call's strand. -/
theorem Ongoing.At.callee_strand (at' : w.At m) (reach : R.Reached m) (live : m.ended = none) :
    R.order.home w.call.act.1 = w.call.strand := by
  obtain ⟨y, above, g, there, shape, act, _⟩ := at'.stack
  rw [← act, ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some there) g (by rw [shape]; simp),
    ExitOthers.strand_id there]

/-- A step that leaves the callee on its stack drops no older activation of its
strand: a return drops the running frame's, a join those of strands that are
done, and a strand that is done its first. -/
theorem Ongoing.At.standing (at' : w.At m) (h : R.StepFrom m s st m')
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    (old : w.Old r) (there : Standing r m.store) :
    Standing r m'.store := by
  intro act name eq
  subst eq
  have old : act.1 = w.call.act.1 ∧ act.2 < w.first.val := old
=======
    (direct : RunDirect R m) (old : w.Old r) (there : Standing r m.store) :
    Standing r m'.store := by
  intro act name eq
  subst eq
  have old : R.order.home act.1 = R.order.home w.call.act.1 ∧ R.order.rank act < R.order.rank w.call.act := old
>>>>>>> de7dcff8b2
  have was := there act name rfl
  apply Classical.byContradiction
  intro gone
  obtain ⟨reach, _, found, step, _⟩ := id h
  have begins := StepActs.begins (src := .strand s) step
  obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (found.symm.trans found')
  have own := at'.callee_strand reach live
  obtain ⟨y, above, g, callee, shape, calleeAct, _⟩ := at'.stack
  have acts : st ∈ m.strands := List.mem_of_find?_eq_some found
  obtain ⟨x, is, cases⟩ := (begins.kept act was).resolve_left gone
  obtain rfl : st = x := Option.some.inj (found.symm.trans is)
  rcases cases with ⟨rest, pending⟩ | ⟨pending, ids, cells, next, mode, t, mem, rfl⟩ |
    ⟨_, _, f, rest, stack, rfl⟩
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  · obtain ⟨past, ours, _⟩ : (st.frames = [] ∨ ExitFacts.replaced st.frames act) ∧ act.1 = s ∧ rest = [] :=
      pendingHeadOrigin C P Ty R m s st _ rest reach live found pending
    exact at'.dropped found own ours past (by rw [pending]; exact List.mem_cons_self) name (.inl old)
  · have same : t = w.call.strand := old.1.trans own
=======
  · obtain ⟨_, ours, _⟩ : (st.frames = [] ∨ ExitFacts.replaced R.order st.frames act) ∧ R.order.home act.1 = s ∧ rest = [] :=
      pendingHeadOrigin C P Ty R m s st _ rest reach live found pending
    have none := direct.drops st acts act (by rw [pending]; exact List.mem_cons_self)
    have same : s = w.call.strand := ours.symm.trans (old.1.trans own)
    subst same
    obtain rfl := Option.some.inj (found.symm.trans callee)
    rw [none] at shape
    simp at shape
  · have strand : R.order.home t = w.call.strand := old.1.trans own
>>>>>>> de7dcff8b2
    have shapes := (reached_strands reach.1 reach.2.2.1).2.2
    have joined : cells = [] ∧ R.order.home t = t := by
      rcases (shapes st acts).mode with run | ⟨_, _, _, _, _, join, joins⟩ | ⟨_, _, _, _, _, _, _, atomic, _⟩ |
        ⟨_, _, _, _, _, _, _, host⟩
      · rw [mode] at run
        cases run
      · rw [mode] at join
        cases join
        exact ⟨rfl, joins.home reach.2.2.1 t mem⟩
      · rw [mode] at atomic
        cases atomic
      · rw [mode] at host
        cases host
    obtain ⟨rfl, home⟩ := joined
    have same := home.symm.trans strand
    have done := Hold.joining_done live found going supplied pending mode taken
    have waits := List.find?_eq_none.mp (show ids.find? _ = none from done) t mem
    rw [same] at waits
    simp only [callee] at waits
    have completed : y.completed = true := by simpa using waits
    have none := (shapes y (List.mem_of_find?_eq_some callee)).done completed
    rw [none] at shape
    simp at shape
  · have ours : R.order.home f.act.1 = s :=
      (ExitHistory.frame_ids reach live acts f (by rw [stack]; exact List.mem_cons_self)).trans
        (ExitOthers.strand_id found)
    have same : s = w.call.strand := ours.symm.trans (old.1.trans own)
    subst same
    obtain rfl := Option.some.inj (found.symm.trans callee)
    have order := StackOrder.activationOrder reach acts
    rw [stack] at shape order
    have later := (front_order shape order).2.2.1
    rw [calleeAct] at later
    exact Nat.not_lt.mpr (Nat.le_trans w.first.property later) old.2

/-- Each of the places a return writes, at roots of their own, holds a value
after the writes. -/
private theorem written_held {holding : List ObjId} : ∀ (ws : List (Place × Held)) {x y : Machine P},
    ws.Pairwise (fun p q => p.1.root ≠ q.1.root) → writePairs x s holding ws = .ok y →
      ∀ w ∈ ws, y.store.holds w.1 = true
  | [], _, _, _, _, _, mem => by cases mem
  | (p, v) :: ws, x, y, distinct, wrote, w, mem => by
    obtain ⟨first, later⟩ := List.pairwise_cons.mp distinct
    simp only [writePairs] at wrote
    split at wrote
    · rename_i z one
      rcases List.mem_cons.mp mem with rfl | mem
      · unfold Store.holds
        have kept := ReturnPlaces.writePairs_get (q := p) ws wrote fun x hx => ov_overlaps_of_root (first x hx).symm
        show (y.store.get? p).isSome = true
        rw [kept, StateProof.get?_put_self (StoreSame.lifecycleWrite_put one)]
        rfl
      · exact written_held ws later wrote w mem
    · cases wrote

/-- A frame above the callee's that saves the place keeps it saved until its
return, which writes a value there. -/
private theorem saved_present (h : R.StepFrom m s st m')
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
=======
    (direct : RunDirect R m)
>>>>>>> de7dcff8b2
    {y : Strand P} {above : List (Frame P)} {g k : Frame P} (there : m.strand? w.call.strand = some y)
    (shape : y.frames = above ++ g :: w.below) (mem : k ∈ above) (dest : q ∈ k.dests) : w.Present m' q := by
  by_cases same : w.call.strand = s
  case neg => exact .inr (.inl ⟨y, above, g, k, other_record h same there, shape, mem, dest⟩)
  subst same
  obtain rfl := Option.some.inj (h.2.2.1.symm.trans there)
  obtain ⟨X, now, move⟩ := own_move h
  cases above with
  | nil => cases mem
  | cons z above =>
    cases move with
    | same frames _ => exact .inr (.inl ⟨X, z :: above, g, k, now, frames.trans shape, mem, dest⟩)
    | @top f f' cs was frames _ dests _ =>
      rw [was] at shape
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr (.inl ⟨X, f' :: above, g, f', now, frames, List.mem_cons_self, by rw [dests]; exact dest⟩)
      · exact .inr (.inl ⟨X, f' :: above, g, k, now, frames, List.mem_cons_of_mem _ mem, dest⟩)
    | @push f f' z' cs _ _ _ _ _ _ _ _ was _ frames _ _ dests _ =>
      rw [was] at shape
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr (.inl ⟨X, z' :: f' :: above, g, f', now, frames, by simp, by rw [dests]; exact dest⟩)
      · exact .inr (.inl ⟨X, z' :: f' :: above, g, k, now, frames, by simp [mem], dest⟩)
    | @pop f cs store evs out pending mode res was frames _ =>
      rw [was] at shape
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      rcases List.mem_cons.mp mem with rfl | mem
      · cases rest : above ++ g :: w.below with
        | nil => simp at rest
        | cons x xs =>
          have was : st.frames = _ :: x :: xs := was.trans (congrArg (List.cons _) rest)
          obtain ⟨⟨fn, j, b, _, point, body, _⟩, _⟩ := h.beforeRow pending mode was
          obtain ⟨one, two, _⟩ := h.received pending mode was res point body (List.ne_nil_of_mem dest)
          have apart := (h.1.savedResults h.live h.2.2.1 was point body).1.distinct
          obtain ⟨_, _, _, wrote, stored, _⟩ := ReturnStep.returned h pending mode was res
          have places : (k.dests.zip (out.map Held.owned)).map Prod.fst = k.dests :=
            List.map_fst_zip (by rw [List.length_map, one, two]; exact Nat.le_refl _)
          rw [← places] at apart dest
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp dest
          refine .inl ?_
          rw [stored]
          have roots := List.pairwise_map.mp apart
          exact written_held _ roots wrote x hx
      · exact .inr (.inl ⟨X, above, g, k, now, frames, mem, dest⟩)

/-- A place the call's strand awaits a value for from the host stays awaited
until the strand takes the value, which it writes there. -/
private theorem waited_present (h : R.StepFrom m s st m') (waits : w.Awaits m q) : w.Present m' q := by
  obtain ⟨y, k, ws, p, v, there, mode⟩ := waits
  by_cases same : w.call.strand = s
  case neg => exact .inr (.inr ⟨y, k, ws, p, v, other_record h same there, mode⟩)
  subst same
  obtain ⟨reach, _, found, step, _⟩ := id h
  obtain rfl := Option.some.inj (found.symm.trans there)
  obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (found.symm.trans found')
  have mem := List.mem_of_find?_eq_some found
  have straight := ((reached_strands reach.1 reach.2.2.1).2.2 _ mem).redirect
  have idle := HostCalls.idle reach.1 reach.2.2.1 mem ⟨_, _, _, _, _, mode⟩
  have now := HostPlaces.resume_holds live found going supplied idle mode straight taken
  refine .inl ?_
  rw [eq]
  exact now

omit [DecidableEq Ty] in
/-- A step that keeps the call under way and whose events spare what was there
before it changes an old root that stands by writes under the selected places,
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
and keeps a place present that none of them lies strictly above, if a frame
that saves it (`saves`) and a wait for its value (`waited`) keep it so. -/
private theorem spared_moves {n' : Machine P} (next : ∃ k le, (w.atNumber k le).At n') {new : List Event}
=======
and keeps a place present that its events pass, if a frame that saves it
(`saves`) and a wait for its value (`waited`) keep it so. -/
private theorem spared_moves {n' : Machine P} (next : w.At n') {new : List Event}
>>>>>>> de7dcff8b2
    (grows : n'.trace = m.trace ++ new.toArray) (all : ∀ e ∈ new, w.Leaves m n' e) (rel : FrameStep.Rel s m n')
    (old : w.Old r) (there : Standing r m.store) (stands : Standing r n'.store)
    (saves : ∀ {q : Place} {y : Strand P} {above : List (Frame P)} {g k : Frame P}, m.strand? w.call.strand = some y →
      y.frames = above ++ g :: w.below → k ∈ above → q ∈ k.dests → w.Present n' q)
    (waited : ∀ {q : Place}, w.Awaits m q → w.Present n' q) :
    Edits (Under w.chosen) r m.store n'.store ∧
      ∀ q, q.root = r → (∀ e ∈ stepEvents m n', Passes e q) → w.Present m q → w.Present n' q := by
  have events : stepEvents m n' = new := stepEvents_append (by rw [grows]; simp)
  have edits := rel.edits r fun act name eq => ⟨there act name eq, stands act name eq⟩
  rw [events] at edits ⊢
  -- A write in the old root is under a selected place.
  have under : ∀ p v, WrittenAt new p v → p.root = r → ∃ c, w.chosen c ∧ c.covers p = true := by
    rintro p v ⟨e, he, a, kind, writes, rfl, _⟩ root
    obtain ⟨c, hc, over, _⟩ := (all e he).spares.changes a kind
      (fun read => by simp [Access.writes, read] at writes) (by rw [root]; exact old)
    exact ⟨c, hc, over⟩
  refine ⟨edits.within under, fun q root passes present => ?_⟩
  by_cases taken : ∃ e ∈ new, ∃ a, e.kind = .access a ∧ a.kind = .consume ∧ a.updateTarget = true ∧ a.place = q
  · obtain ⟨e, he, a, kind, take, mark, rfl⟩ := taken
    rcases (all e he).takes a kind take mark (by rw [root]; exact old) with
      ⟨X, k, rest, now, frames, deep, dest⟩ | holds | waits
    rotate_left
    · exact .inl holds
    · exact .inr (.inr waits)
    obtain ⟨_, _, next⟩ := next
    obtain ⟨above, g, shape, _⟩ := next.parts now
    cases above with
    | nil =>
      rw [shape, List.nil_append, List.length_cons, next.depth] at deep
      exact (Nat.lt_irrefl _ deep).elim
    | cons z above =>
      rw [frames] at shape
      obtain ⟨rfl, tail⟩ := List.cons.inj shape
      exact .inr (.inl ⟨X, k :: above, g, k, now, by rw [frames, tail]; rfl, List.mem_cons_self, dest⟩)
  rcases present with holds | ⟨y, above, g, k, found, shape, mem, dest⟩ | waits
  · refine .inl (WritesUnder.holds_after edits root (fun p v here over => ?_) holds)
    obtain ⟨e, he, a, kind, writes, rfl, takes⟩ := here
    obtain ⟨eq, marked⟩ := passes e he a kind writes over
    exact ⟨eq, fun none => taken ⟨e, he, a, kind, takes none, marked (takes none), eq⟩⟩
  · exact saves found shape mem dest
  · exact waited waits

/-- One step of a strand that leaves the callee on its stack: an old root that
stands changes by writes under the selected places, and a place its events pass
stays present. -/
theorem Ongoing.At.move (at' : w.At m) (h : R.StepFrom m s st m')
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    (stays : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length)
    (goes : w.below = [] → m'.ended = none) (old : w.Old r) (there : Standing r m.store) :
    Standing r m'.store ∧ Edits (Under w.chosen) r m.store m'.store ∧
      ∀ q, q.root = r → Spared w.chosen q → w.Present m q → w.Present m' q := by
  obtain ⟨new, grows, all⟩ := at'.events h stays goes
  have next := at'.forward h.1 h.2.2.2.2.2.2 h.2.2.2.1 stays
  have stands := at'.standing h old there
  have rel := FrameStep.stepAt_rel (src := .strand s)
    (FrameStep.inv_reaches h.1.2.2.1 (FrameStep.inv_start R.code)) h.2.2.2.1
  exact ⟨stands, spared_moves next grows all rel old there stands (saved_present h) (waited_present h)⟩
=======
    (direct : RunDirect R m)
    (stays : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length)
    (goes : w.below = [] → m'.ended = none) (old : w.Old r) (there : Standing r m.store) :
    Standing r m'.store ∧ Edits (Under w.chosen) r m.store m'.store ∧
      ∀ q, q.root = r → (∀ e ∈ stepEvents m m', Passes e q) → w.Present m q → w.Present m' q := by
  obtain ⟨next, new, grows, all⟩ := at'.step h direct stays goes
  have stands := at'.standing h direct old there
  have rel := FrameStep.stepAt_rel (src := .strand s)
    h.1.2.2.1.inv h.2.2.2.1
  exact ⟨stands, spared_moves next grows all rel old there stands (saved_present h direct) (waited_present h)⟩
>>>>>>> de7dcff8b2

/-- `Ongoing.At.move` for the host's production of an outcome, which moves no
frame. -/
theorem Ongoing.At.produce (at' : w.At m) (reach : R.Reached m) (step : stepAt R.code R.env m (.host s) = some m')
    (old : w.Old r) (there : Standing r m.store) :
    Standing r m'.store ∧ Edits (Under w.chosen) r m.store m'.store ∧
      ∀ q, q.root = r → (∀ e ∈ stepEvents m m', Passes e q) → w.Present m q → w.Present m' q := by
  obtain ⟨next, new, grows, all⟩ := at'.production reach step
  obtain ⟨x, k, dest, writes, resume, _, found, mem, id, _, mode, strands⟩ := HostCalls.produced_strands step
  have straight := ((reached_strands reach.1 reach.2.2.1).2.2 x mem).redirect
  have stands : Standing r m'.store := fun act name eq => by
    rw [(HostPlaces.production_written step found mode straight).acts]
    exact there act name eq
  have rel := FrameStep.stepAt_rel (src := .host s)
    reach.2.2.1.inv step
  -- The step changes at most the outcome in the mode of the call's strand.
  have kept : ∀ {y : Strand P}, m.strand? w.call.strand = some y → m'.strand? w.call.strand = some y ∨
      x = y ∧ m'.strand? w.call.strand =
        some { x with mode := .host k dest writes resume (some (R.env.inputs.hostOutcome x.origin k)) } := by
    intro y seen
    by_cases same : y.id = x.id
    · refine .inr ⟨Option.some.inj (found.symm.trans (by
        rw [← id, ← same, ExitOthers.strand_id seen]
        exact seen)), ?_⟩
      show strandAt m'.strands _ = _
      rw [strands]
      exact strandAt_setL_self seen same
    · refine .inl ?_
      show strandAt m'.strands _ = _
      rw [strands]
      exact strandAt_setL_other seen same
  refine ⟨stands, spared_moves (w := w) ⟨_, Nat.le_refl _, next⟩ grows all rel old there stands
    (fun {q y above g z} seen shape mem dest => ?_) (fun {q} waits => ?_)⟩
  · rcases kept seen with now | ⟨rfl, now⟩
    · exact .inr (.inl ⟨y, above, g, z, now, shape, mem, dest⟩)
    · exact .inr (.inl ⟨_, above, g, z, now, shape, mem, dest⟩)
  · obtain ⟨y, k', ws, p, v, seen, mode'⟩ := waits
    rcases kept seen with now | ⟨rfl, now⟩
    · exact .inr (.inr ⟨y, k', ws, p, v, now, mode'⟩)
    · rw [mode] at mode'
      cases mode'
      exact .inr (.inr ⟨_, _, _, _, _, now, rfl⟩)

/-- Installing or retiring a member preserves old storage. When the
top frame changes point it keeps every saved destination. -/
private theorem shift_present (at' : w.At m) (reach : R.Reached m) (sh : R.Shift m s m')
    (old : w.Old r) (there : Standing r m.store) :
    Standing r m'.store ∧ Edits (Under w.chosen) r m.store m'.store ∧
      ∀ q, q.root = r → (∀ e ∈ stepEvents m m', Passes e q) → w.Present m q → w.Present m' q := by
  have untouched : ∀ a, sh.Changes a → ∀ x, r ≠ .binding a x := by
    intro a change x eq
    exact at'.unchanged reach sh a change x (.inl (eq ▸ old))
  have same := sh.root untouched
  refine ⟨?_, .same .refl same, ?_⟩
  · intro a name eq
    have mem := there a name eq
    rcases sh.begun with ⟨store, _⟩ | ⟨args, _, _, _, _, _, store, _⟩ |
        ⟨home, above, gone, store, _⟩
    · rw [store]; exact mem
    · rw [store, (FrameStep.bindArgs_roots _ _ _).1]
      exact List.mem_cons_of_mem _ mem
    · rw [store, FrameStep.mem_drop]
      exact ⟨mem, fun e => untouched _ ⟨home, above, .inr ⟨rfl, gone⟩⟩ name (by rw [eq, e])⟩
  · intro q root _ present
    rcases present with holds | ⟨y, above, g, k, found, frames, hk, dest⟩ | ⟨y, k, ws, p, v, found, mode⟩
    · left
      unfold Store.holds
      rw [FrameStep.get?_of_root (show m'.store.root? q.root = m.store.root? q.root by rw [root]; exact same)]
      exact holds
    · right; left
      by_cases eq : w.call.strand = s
      · subst s
        obtain rfl := Option.some.inj (found.symm.trans sh.found)
        cases above with
        | nil => cases hk
        | cons z above =>
          rw [sh.frames] at frames
          obtain ⟨eq, tail⟩ := List.cons.inj frames
          subst z
          let h := { sh.f with point := sh.pt, origin := sh.origin }
          rcases List.mem_cons.mp hk with rfl | hk
          · exact ⟨_, h :: above, g, h, sh.now, congrArg (List.cons h) tail, List.mem_cons_self, dest⟩
          · exact ⟨_, h :: above, g, k, sh.now, congrArg (List.cons h) tail, List.mem_cons_of_mem _ hk, dest⟩
      · exact ⟨y, above, g, k, (sh.others eq).trans found, frames, hk, dest⟩
    · right; right
      by_cases eq : w.call.strand = s
      · subst s
        obtain rfl := Option.some.inj (found.symm.trans sh.found)
        exact ⟨_, k, ws, p, v, sh.now, mode⟩
      · exact ⟨y, k, ws, p, v, (sh.others eq).trans found, mode⟩

/-- **What a call does to an old root**, from one of its machines to a later
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
one: writes under the places its written paths select. -/
theorem Ongoing.At.moves (at' : w.At m) (start : Reaches R.code R.env (Machine.start R.code) m)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none) (old : w.Old r) (there : Standing r m.store) :
    Standing r n.store ∧ Edits (Under w.chosen) r m.store n.store ∧
      ∀ q, q.root = r → Spared w.chosen q → w.Present m q → w.Present n q := by
  suffices ∀ k le, (w.atNumber k le).At m → Standing r n.store ∧
      Edits (Under w.chosen) r m.store n.store ∧
      ∀ q, q.root = r → Spared w.chosen q → w.Present m q → w.Present n q from
    this _ (Nat.le_refl _) at'
  clear at'
  induction path with
  | refl => exact fun _ _ _ => ⟨there, .refl, fun _ _ _ present => present⟩
  | step m m' n src step deep rest ih =>
    intro j hj at'
    have here : R.Reached m := reach.earlier start (CallScope.reaches_of_above (.step _ _ _ src step deep rest))
    have next : R.Reached m' := reach.earlier (start.tail step) (CallScope.reaches_of_above rest)
    obtain ⟨k, le, now⟩ := at'.forward here (next.edge here.2.2.1 step) step deep
    have one : Standing r m'.store ∧ Edits (Under w.chosen) r m.store m'.store ∧
        ∀ q, q.root = r → Spared w.chosen q → w.Present m q → w.Present m' q := by
      cases src with
      | strand s =>
        have byStep : stepBy R.code R.env m s = some m' := step
        obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
        obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
        have run := allAgree_of_agreeing returnAgrees R m here
        exact at'.move ⟨here, run.agree, found, byStep, run.share, run, next.edge here.2.2.1 byStep⟩ deep
          (fun empty => goes_before rest (goes empty)) old there
      | host s => exact at'.produce here step old there
      | terminate =>
        obtain ⟨_, _, _, strands, _, _, store, _⟩ := stepAt_terminate step
        have kept : m'.strand? w.call.strand = m.strand? w.call.strand := by
          show strandAt m'.strands _ = strandAt m.strands _
          rw [strands]
        refine ⟨by rw [store]; exact there, by rw [store]; exact .refl, fun q _ _ present => ?_⟩
        rcases present with holds | ⟨y, above, g, k, found, more⟩ | ⟨y, k, ws, p, v, found, more⟩
        · exact .inl (by rw [store]; exact holds)
        · exact .inr (.inl ⟨y, above, g, k, kept.trans found, more⟩)
        · exact .inr (.inr ⟨y, k, ws, p, v, kept.trans found, more⟩)
    obtain ⟨last, more, stay⟩ := ih (start.tail step) reach goes one.1 k (Nat.le_trans hj le) now
    exact ⟨last, one.2.1.trans more, fun q root spared present => stay q root spared (one.2.2 q root spared present)⟩

/-- **What the callee's last row does to an old root**: writes under the places
the call's written paths select. A place none of them lies strictly above holds
a value after it, if it was present before. -/
theorem Ongoing.At.last (at' : w.At n) (reach : R.Reached n) (history : R.AgreedRun n)
    (run : RunningFrame R.code R.env n w.call.strand st f) {ctl : Control P}
    (res : R.result n st f = .ok store evs ctl) (empty : ctl.pendingDest = []) (callee : f.act = w.call.act) (old : w.Old r) :
=======
one: writes under the places its written paths select. A place its events pass
stays present. -/
theorem Ongoing.At.moves_passing (at' : w.At m) (start : R.At m)
    (path : RunDirectPath R w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none) (old : w.Old r) (there : Standing r m.store) :
    Standing r n.store ∧ Edits (Under w.chosen) r m.store n.store ∧
      ∀ q, q.root = r → (∀ e ∈ stepEvents m n, Passes e q) → w.Present m q → w.Present n q := by
  induction path with
  | refl => exact ⟨there, .refl, fun _ _ _ present => present⟩
  | step m m' n src step deep direct rest ih =>
    have here : R.Reached m := reach.earlier start (CallScope.reaches_of_above (.step _ _ _ src step deep rest.above))
    have next : R.Reached m' := reach.earlier (start.tail step) (CallScope.reaches_of_above rest.above)
    obtain ⟨now, _, first, _⟩ := at'.steps start (.step _ _ _ src step deep direct (.refl _)) next
      fun empty => goes_before next.2.2.1 rest.above (goes empty)
    obtain ⟨_, _, second, _⟩ := now.steps (start.tail step) rest reach goes
    have parts := events_split first second
    have one : Standing r m'.store ∧ Edits (Under w.chosen) r m.store m'.store ∧
        ∀ q, q.root = r → (∀ e ∈ stepEvents m m', Passes e q) → w.Present m q → w.Present m' q := by
      have goesStep := step
      cases start.steps step with
      | shift sh => exact shift_present at' here sh old there
      | honest step =>
        cases src with
        | strand s =>
          have byStep : stepBy R.code R.env m s = some m' := step
          obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
          obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
          have run := allAgree_of_agreeing returnAgrees R m here
          exact at'.move ⟨here, run.agree, found, byStep, run.share, run, next.edge here.2.2.1 goesStep, goesStep⟩ direct deep
            (fun empty => goes_before next.2.2.1 rest.above (goes empty)) old there
        | host s => exact at'.produce here step old there
        | terminate =>
          obtain ⟨_, _, _, strands, _, _, store, _⟩ := stepAt_terminate step
          have kept : m'.strand? w.call.strand = m.strand? w.call.strand := by
            show strandAt m'.strands _ = strandAt m.strands _
            rw [strands]
          refine ⟨by rw [store]; exact there, by rw [store]; exact .refl, fun q _ _ present => ?_⟩
          rcases present with holds | ⟨y, above, g, k, found, more⟩ | ⟨y, k, ws, p, v, found, more⟩
          · exact .inl (by rw [store]; exact holds)
          · exact .inr (.inl ⟨y, above, g, k, kept.trans found, more⟩)
          · exact .inr (.inr ⟨y, k, ws, p, v, kept.trans found, more⟩)
    obtain ⟨last, more, stay⟩ := ih now (start.tail step) reach goes one.1
    rw [parts]
    exact ⟨last, one.2.1.trans more, fun q root passes present =>
      stay q root (fun e he => passes e (List.mem_append_right _ he))
        (one.2.2 q root (fun e he => passes e (List.mem_append_left _ he)) present)⟩

/-- `Ongoing.At.moves_passing` of a place that no selected place lies strictly above. -/
theorem Ongoing.At.moves (at' : w.At m) (start : R.At m)
    (path : RunDirectPath R w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none) (old : w.Old r) (there : Standing r m.store) :
    Standing r n.store ∧ Edits (Under w.chosen) r m.store n.store ∧
      ∀ q, q.root = r → Spared w.chosen q → w.Present m q → w.Present n q := by
  obtain ⟨stands, edits, stay⟩ := at'.moves_passing start path reach goes old there
  obtain ⟨_, new, grows, all⟩ := at'.steps start path reach goes
  refine ⟨stands, edits, fun q root spared => stay q root fun e he => ?_⟩
  rw [stepEvents_append (new := new) (by rw [grows]; simp)] at he
  exact (all e he).passes (by rw [root]; exact old) spared

/-- **What the callee's last row does to an old root**: writes under the places
the call's written paths select. A place the row's events pass holds a value
after it, if it was present before. -/
theorem Ongoing.At.last_passing (at' : w.At n) (reach : R.Reached n) (history : R.AgreedRun n)
    (run : R.Running n w.call.strand st f) {out : List Owned}
    (res : R.result n st f = .ok store evs (.ret out)) (callee : f.act = w.call.act) (old : w.Old r) :
>>>>>>> de7dcff8b2
    Edits (Under w.chosen) r n.store store ∧
      ∀ q, q.root = r → (∀ ev ∈ evs, ∀ e : Event, e.kind = ev.toEvKind → Passes e q) → w.Present n q →
        store.holds q = true := by
  have bound := reach.2.2.1.inv.bound
  have edits := (FrameStep.execRow_frame _ _ _ _ _ _ res bound).2.2 r
  refine ⟨edits.within fun p v here root => ?_, fun q root passes present => ?_⟩
  · obtain ⟨a, u, mem, writes, rfl, _⟩ := here
    obtain ⟨c, hc, over, _⟩ := (at'.row reach history run res mem
      (e := ⟨w.call.strand, _, w.call.strand, false⟩) rfl).changes a rfl
      (fun read => by simp [Access.writes, read] at writes) (by rw [root]; exact old)
    exact ⟨c, hc, over⟩
  obtain ⟨fn, j, b, node, a₀, left, here⟩ := SharesKept.at_of reach run res
  have acts := here.acts
  simp only [stepActs, Bool.and_eq_true] at acts
  rcases present with holds | ⟨y, above, g, k, found, shape, mem, _⟩ | ⟨y, k, ws, p, v, found, mode⟩
  rotate_right
  · obtain rfl := Option.some.inj (run.2.2.1.symm.trans found)
    rw [run.2.2.2.2.1] at mode
    cases mode
  · refine WritesUnder.holds_after edits root (fun p v here over => ?_) holds
    obtain ⟨a, u, mem, writes, rfl, takes⟩ := here
    obtain ⟨eq, marked⟩ := passes _ mem ⟨w.call.strand, _, w.call.strand, false⟩ rfl a rfl writes over
    refine ⟨eq, fun none => ?_⟩
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    cases mark : a.updateTarget with
    | true =>
      have dest := Dests.marked_dest acts.1.2 a (List.mem_filterMap.mpr ⟨_, mem, rfl⟩) mark
      rw [empty] at dest
      cases dest
    | false => exact Nat.not_lt.mpr le (strict (takes none) mark)
=======
    have dest := Dests.marked_dest acts.1.2 a (List.mem_filterMap.mpr ⟨_, mem, rfl⟩) (marked (takes none))
    cases dest
>>>>>>> de7dcff8b2
  · exfalso
    obtain rfl := Option.some.inj (run.2.2.1.symm.trans found)
    obtain ⟨callers, stack⟩ := run.2.2.2.2.2
    have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some found)
    obtain ⟨above', g', shape', act, _⟩ := at'.parts found
    rw [stack] at shape shape' order
    obtain ⟨none, _⟩ := (front_order shape' order).2.2.2 (callee.trans act.symm)
    have size := congrArg List.length (shape.symm.trans shape')
    rw [none] at size
    simp only [List.length_append, List.length_cons, List.length_nil] at size
    have some := List.length_pos_of_mem mem
    omega

/-- `Ongoing.At.last_passing` of a place that no selected place lies strictly above. -/
theorem Ongoing.At.last (at' : w.At n) (reach : R.Reached n) (history : R.AgreedRun n)
    (run : R.Running n w.call.strand st f) {out : List Owned}
    (res : R.result n st f = .ok store evs (.ret out)) (callee : f.act = w.call.act) (old : w.Old r) :
    Edits (Under w.chosen) r n.store store ∧
      ∀ q, q.root = r → Spared w.chosen q → w.Present n q → store.holds q = true := by
  obtain ⟨edits, stay⟩ := at'.last_passing reach history run res callee old
  exact ⟨edits, fun q root spared => stay q root fun ev mem e kind =>
    (at'.row reach history run res mem kind).passes (by rw [root]; exact old) spared⟩

end CallWrites
end Kernel
