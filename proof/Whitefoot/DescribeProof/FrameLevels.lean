module

public import Whitefoot.DescribeProof.CallPath
public import Whitefoot.DescribeProof.EntrySteps
public import Whitefoot.OwnProofs.BegunFrames

/-!
# The call that entered a frame above a waiting one (part L8, #2176)

A strand's frame stays at one level of the stack (`FrameReach.At`) while any strand
has a frame of its activation (`level_step`), and so do those below it
(`level_kept`). So where a callee returns to a caller that has waited since the
last row it executed, the callee's activation is the one that row's call began
(`entered_by`): an earlier call's callee would still be above the caller where
the caller executed that row, and a started strand has no caller's frame.

This takes nothing of what the callee's rows do.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

namespace FrameLevels

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {from_ : StepSource} {s : StrandId}
  {a b : ActId} {j k : Nat}

private theorem no_shorter {l A B : List FrameReach.Key} {ks ks' : List StrandId} (nodup : (l.map (·.1)).Nodup)
    (h : (a, ks) :: A <:+ l) (h' : (a, ks') :: B <:+ l) : ¬ A.length < B.length := by
  intro lt
  have whole : (a, ks) :: A <:+ (a, ks') :: B :=
    List.suffix_of_suffix_length_le h h' (by simp only [List.length_cons]; omega)
  have low : (a, ks) :: A <:+ B := FrameReach.suffix_below whole (by simp only [List.length_cons]; omega)
  have once := nodup.sublist (h'.sublist.map (·.1))
  rw [List.map_cons, List.nodup_cons] at once
  exact once.1 (List.mem_map.2 ⟨(a, ks), low.subset List.mem_cons_self, rfl⟩)

/-- An activation has one level in a strand. -/
theorem level_unique (w : FrameReach.Struct m) (h : FrameReach.At m s j a) (h' : FrameReach.At m s k a) : j = k := by
  obtain ⟨x, ks, A, look, suf, len, _⟩ := h
  obtain ⟨x', ks', B, look', suf', len', _⟩ := h'
  obtain rfl := Option.some.inj (look.symm.trans look')
  have own := w.once x (List.mem_of_find?_eq_some look)
  unfold FrameReach.owned at own
  have nodup := (List.nodup_append.1 own).1
  have one := no_shorter nodup suf suf'
  have two := no_shorter nodup suf' suf
  omega

/-- A level of a strand has one activation. -/
theorem level_act (h : FrameReach.At m s j a) (h' : FrameReach.At m s j b) : a = b := by
  obtain ⟨x, ks, A, look, suf, len, _⟩ := h
  obtain ⟨x', ks', B, look', suf', len', _⟩ := h'
  obtain rfl := Option.some.inj (look.symm.trans look')
  have same : (a, ks) :: A = (b, ks') :: B :=
    (List.suffix_of_suffix_length_le suf suf' (by simp only [List.length_cons]; omega)).eq_of_length
      (by simp only [List.length_cons]; omega)
  exact congrArg Prod.fst (List.cons.inj same).1

/-- A frame is at the level that the number of the frames below it gives. -/
theorem at_frames {x : Strand P} (found : m.strand? s = some x) {above callers : List (Frame P)} {g : Frame P}
    (frames : x.frames = above ++ g :: callers) (quiet : above = [] → FrameReach.drops x.pending = []) :
    FrameReach.At m s callers.length g.act := by
  refine ⟨x, g.children, callers.map FrameReach.key, found, ⟨above.map FrameReach.key, ?_⟩, List.length_map _,
    fun eq => quiet (List.eq_nil_of_length_eq_zero ?_)⟩
  · rw [FrameReach.keys, frames, List.map_append]
    rfl
  · have len := congrArg List.length eq
    rw [FrameReach.keys, List.length_map, frames, List.length_append, List.length_cons, List.length_cons,
      List.length_map] at len
    omega

/-- A strand that executes a row of `g` next has it at the top. -/
theorem at_ready {g : Frame P} (ready : Ready m s g) : ∃ x callers, m.strand? s = some x ∧ x.frames = g :: callers ∧
    FrameReach.At m s callers.length g.act := by
  obtain ⟨_, x, found, _, pending, _, callers, frames⟩ := ready
  exact ⟨x, callers, found, frames, at_frames found (above := []) frames fun _ => by rw [pending]; rfl⟩

/-- A step after which a strand still has a frame of an activation leaves it its
level. -/
theorem level_step (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m from_ = some n)
    (h : FrameReach.At m s j a) (alive : ∃ y ∈ n.strands, ∃ g ∈ y.frames, g.act = a) : FrameReach.At n s j a := by
  obtain ⟨x, ks, A, look, suf, len, calm⟩ := h
  have w := FrameReach.struct_reaches reach
  have mem := List.mem_of_find?_eq_some look
  rcases FrameReach.record reach step look with same | ⟨X, new, gone, B, found, moved⟩
  · exact ⟨x, ks, A, same, suf, len, calm⟩
  by_cases below : ((a, ks) :: A).length < (FrameReach.keys x).length
  · obtain ⟨suf', calm'⟩ := moved.turn.lower suf below
    exact ⟨X, ks, A, found, suf', len, calm'⟩
  have top : (a, ks) :: A = FrameReach.keys x := suf.eq_of_length (by
    have := suf.length_le
    omega)
  have quiet := calm top.symm
  have apart : a ∉ A.map (·.1) := running_apart w mem top.symm
  have own : a ∈ FrameReach.owned x := by
    unfold FrameReach.owned
    rw [← top]
    exact List.mem_append_left _ List.mem_cons_self
  have old : FrameStep.Allocated m a := w.allocated mem own
  -- the frame of the activation is in the strand's own record
  have here : a ∈ (FrameReach.keys X).map (·.1) := by
    obtain ⟨y, hy, g, hg, act⟩ := alive
    have inY : a ∈ (FrameReach.keys y).map (·.1) :=
      List.mem_map.2 ⟨FrameReach.key g, List.mem_map.2 ⟨g, hg, rfl⟩, act⟩
    rcases moved.strands y hy with eq | ⟨before, ne⟩ | born
    · rw [← eq]
      exact inY
    · exact absurd ((w.apart y before x mem a (List.mem_append_left _ inY)).1 a own rfl) ne
    · have new' := FrameReach.Struct.moved_born moved y born
      rw [new'.keys] at inY
      have eq : a = (y.id, 0) := by simpa using inY
      exact absurd (show Lineage.Reserved m y.id from by have r := old.2; rw [eq] at r; exact r) new'.fresh
  have turn := moved.turn
  clear moved
  cases turn with
  | same hk hd => exact ⟨X, ks, A, found, by rw [hk]; exact suf, len, fun _ => by rw [hd]; exact quiet⟩
  | drop hk hd =>
    rw [quiet] at hd
    cases hd
  | joined _ hk hp => exact ⟨X, ks, A, found, by rw [hk]; exact suf, len, fun _ => by rw [hp]; rfl⟩
  | push _ _ hk hK _ _ _ hp =>
    refine ⟨X, ks, A, found, ?_, len, fun _ => by rw [hp]; rfl⟩
    rw [hK, ← hk, ← top]
    exact List.suffix_append _ _
  | pop _ _ hk hK =>
    obtain ⟨_, rest⟩ := List.cons.inj (top.trans hk)
    rw [hK, ← rest] at here
    exact absurd here apart
  | discard _ _ _ hK =>
    rw [hK] at here
    cases here
  | tail _ _ hk hK _ fresh =>
    obtain ⟨_, rest⟩ := List.cons.inj (top.trans hk)
    rw [hK, List.map_cons, ← rest] at here
    rcases List.mem_cons.1 here with eq | low
    · exact (fresh (by rw [eq] at old; exact old)).elim
    · exact absurd low apart
  | link _ _ hk hK hp =>
    obtain ⟨same, rest⟩ := List.cons.inj (top.trans hk)
    obtain ⟨act, _⟩ := Prod.mk.inj same
    rw [← rest, ← act] at hK
    exact ⟨X, _, A, found, ⟨[], hK.symm⟩, len, fun _ => by rw [hp]; rfl⟩

/-- From a machine `m₀` on, as long as a strand has a frame of the activation
`a`, the frame keeps its level, and so does each below it. -/
theorem level_kept {m₀ : Machine P} {before : List (Machine P)} (first : FrameReach.At m₀ s j a) :
    ∀ (later : List (Machine P)) (n : Machine P), Execution c env (n :: later) → (m₀ :: before) <:+ (n :: later) →
      (∀ k l, (m₀ :: before) <:+ (k :: l) → (k :: l) <:+ (n :: later) → ∃ y ∈ k.strands, ∃ g ∈ y.frames, g.act = a) →
      FrameReach.At n s j a ∧ ∀ i b, i < j → FrameReach.At m₀ s i b → FrameReach.At n s i b
  | [], n, _, since, _ => by
    obtain ⟨rfl, _⟩ := List.cons.inj (since.eq_of_length_le (by simp))
    exact ⟨first, fun _ _ _ h => h⟩
  | p :: rest, n, ex, since, stays => by
    rcases List.suffix_cons_iff.1 since with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨first, fun _ _ _ h => h⟩
    · obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
      obtain ⟨at_, lower⟩ := level_kept first rest p older shorter
        fun k l since' upTo => stays k l since' (upTo.trans (List.suffix_cons _ _))
      have reach := newest_reached older
      exact ⟨level_step reach step at_ (stays n _ since (List.suffix_refl _)),
        fun i b lt h => FrameReach.stays_one reach step lt at_.deep (lower i b lt h)⟩

/-- A strand in run mode can change only by its own step, including
when it still owes pending releases. -/
theorem run_step (reach : Reaches c env (Machine.start c) m) {st : Strand P}
    (running : m.strand? s = some st) (hm : st.mode = .run)
    (step : stepAt c env m from_ = some n) (live : n.ended = none) (changed : ¬ n.strand? s = m.strand? s) :
    stepBy c env m s = some n := by
  have own : from_.concerns = s := by
    by_cases own : from_.concerns = s
    · exact own
    · have := ((frameRecords C P c env m n from_ reach step).1 s (Ne.symm own) changed).1
      rw [running] at this
      cases this
  cases from_ with
  | host t =>
    obtain rfl : t = s := own
    simp only [stepAt] at step
    split at step
    · simp [produceStep, running, hm] at step
    · cases step
  | terminate =>
    have e := terminate_ended step
    rw [live] at e
    cases e
  | strand t =>
    obtain rfl : t = s := own
    exact step

/-- A step that changes a strand that executes a row next, and does not end the
execution, is the strand's own. -/
theorem own_step (reach : Reaches c env (Machine.start c) m) {g : Frame P} (ready : Ready m s g)
    (step : stepAt c env m from_ = some n) (live : n.ended = none) (changed : ¬ n.strand? s = m.strand? s) :
    stepBy c env m s = some n := by
  obtain ⟨_, st, running, _, _, hm, _⟩ := ready
  exact run_step reach running hm step live changed

/-- The frames that a call leaves its strand. -/
theorem call_stack (step : stepBy c env m s = some n) {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {store : Store} {events : List RowEvent} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (row : RanRow c m s st f callers store events (.call entry args dests resume)) :
    ∃ X, n.strand? s = some X ∧ X.frames =
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } ::
        { f with point := resume } :: callers := by
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw]
  obtain ⟨hend, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (row.found.symm.trans look)
  obtain ⟨_, y, found, _, owes, mode, _⟩ := row.ready
  obtain rfl := Option.some.inj (row.found.symm.trans found)
  rw [stepStrand_row hend look active room owes mode] at raw
  unfold rowStep at raw
  have same : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [same] at raw
  simp only [row.frames, row.ran] at raw
  obtain ⟨accs, eff, raw⟩ : ∃ (accs : List Access) (eff : List Effect),
      applyControl env (m.afterRow st.id store events) { st with steps := st.steps + 1, frames := f :: callers } f callers
        (.call entry args dests resume) accs eff = .next m₂ e := ⟨_, _, raw⟩
  have hs := Strands.call_strands raw
  rw [Machine.afterRow_strands, Machine.afterRow_counts] at hs
  refine ⟨{ st with steps := st.steps + 1, frames :=
    { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } ::
      { f with point := resume } :: callers }, ?_, rfl⟩
  rw [ExitOthers.commit_strand?]
  show Strands.strandAt m₂.strands s = _
  rw [hs]
  exact Strands.strandAt_setL_self look rfl

/-- A strand that a step starts has one frame. -/
theorem born_alone (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m from_ = some n) {y : Strand P}
    (found : n.strand? s = some y) (new : ¬ Lineage.Reserved m s) : ∃ b, FrameReach.keys y = [(b, [])] := by
  have w := FrameReach.struct_reaches reach
  have id : y.id = s := ExitOthers.strand_id found
  have mem := List.mem_of_find?_eq_some found
  rcases FrameReach.taken w.inv w.nd w.org step with ⟨hs, _⟩ | ⟨x, X, _, _, B, look, moved, _⟩
  · rw [hs] at mem
    exact absurd (id ▸ w.inv.ids y mem) new
  · rcases moved.strands y mem with eq | ⟨old, _⟩ | born
    · have here := w.inv.ids x (List.mem_of_find?_eq_some look)
      rw [← moved.id, ← eq, id] at here
      exact absurd here new
    · exact absurd (id ▸ w.inv.ids y old) new
    · exact ⟨_, (FrameReach.Struct.moved_born moved y born).keys⟩

/-- **The call that entered a frame above a waiting one.** The step from `made₀` to
`m₀` began an activation, of which a strand has had a frame in each machine since.
In the later machine `n` it is the running frame `k` of the strand `s`, above
the frame `below`. The last row that the activation of `below` executed before
`n`, in the machine `made`, is the call that began it. -/
theorem entered_by {later : List (Machine P)} (ex : Execution c env (n :: later)) {m₀ made₀ made : Machine P}
    {earlier₀ earlier : List (Machine P)} (since : (m₀ :: made₀ :: earlier₀) <:+ (n :: later)) {f₀ : Frame P}
    (ready₀ : Ready m₀ s f₀) (began : Began c made₀ m₀ s f₀)
    (stays : ∀ p l, (m₀ :: made₀ :: earlier₀) <:+ (p :: l) → (p :: l) <:+ (n :: later) →
      ∃ y ∈ p.strands, ∃ g ∈ y.frames, g.act = f₀.act)
    {under : Strand P} {k below : Frame P} {callers : List (Frame P)} (readyₙ : Ready n s k)
    (found : n.strand? s = some under) (frames : under.frames = k :: below :: callers) (act : k.act = f₀.act)
    (sub : (made :: earlier) <:+ later) {g : Frame P} (ready : Ready made s g) (own : below.act = g.act)
    (last : ∀ p l, (p :: l) <:+ later → earlier.length < l.length → ∀ g', g'.act = g.act → ¬ Ready p s g') :
    made₀ = made ∧ earlier₀ = earlier ∧ ∃ st callers store events args dests resume,
      RanRow c made s st g callers store events (.call f₀.point args dests resume) ∧
        m₀.store = bindArgs store f₀.act args ∧
        (made.record = true → ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
          refValid m₀.trace (.binding f₀.act x) = true) := by
  have ex₀ := execution_suffix _ m₀ (made₀ :: earlier₀) ex since
  obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex₀
  have reach := newest_reached older
  have wₙ := FrameReach.struct_reaches (newest_reached ex)
  have topₙ : FrameReach.At n s (callers.length + 1) f₀.act := by
    rw [← act]
    refine at_frames found (above := []) (callers := below :: callers) frames fun _ => ?_
    obtain ⟨_, x, foundx, _, pending, _⟩ := readyₙ
    obtain rfl := Option.some.inj (found.symm.trans foundx)
    rw [pending]
    rfl
  have belowₙ : FrameReach.At n s callers.length below.act :=
    at_frames found (above := [k]) frames fun no => by cases no
  cases began with
  | @start _ _ f _ _ _ _ _ _ _ _ row stored valid =>
    exfalso
    have new : ¬ Lineage.Reserved made₀ (f.origin ++ [(made₀.counts f.origin).started]) := fun r =>
      BegunFrames.start_unnumbered f.origin ⟨(FrameReach.struct_reaches reach).inv.first _, r⟩
    obtain ⟨y, rest, foundy, framesy, at₀⟩ := at_ready ready₀
    obtain ⟨b, alone⟩ := born_alone reach step foundy new
    have len := congrArg List.length alone
    rw [FrameReach.keys, List.length_map, framesy, List.length_cons, List.length_singleton] at len
    have eq := level_unique wₙ (level_kept at₀ later n ex since stays).1 topₙ
    omega
  | @call s st f callers₀ store events entry resume args dests row stored valid =>
    have step' : stepBy c env made₀ s = some m₀ := by
      refine own_step reach row.ready step ready₀.1 fun same => ?_
      obtain ⟨_, y, foundy, _, _, _, rest, framesy⟩ := ready₀
      rw [same] at foundy
      refine BegunFrames.call_unnumbered f.origin ((FrameReach.struct_reaches reach).allocated
        (List.mem_of_find?_eq_some foundy) (List.mem_append_left _ ?_))
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, by rw [framesy]; exact List.mem_cons_self, rfl⟩, rfl⟩
    obtain ⟨X, foundX, framesX⟩ := call_stack step' row
    have top : FrameReach.At m₀ s (callers₀.length + 1) (f.origin, (made₀.counts f.origin).acts) := by
      have quiet : FrameReach.drops X.pending = [] := by
        obtain ⟨_, x, foundx, _, pending, _⟩ := ready₀
        obtain rfl := Option.some.inj (foundX.symm.trans foundx)
        rw [pending]
        rfl
      have there := at_frames foundX (above := []) (callers := { f with point := resume } :: callers₀) framesX
        fun _ => quiet
      exact there
    have low : FrameReach.At m₀ s callers₀.length f.act :=
      at_frames foundX (above := [_]) (g := { f with point := resume }) framesX fun no => by cases no
    have keptₙ := level_kept top later n ex since stays
    have len : callers₀.length = callers.length := Nat.succ.inj (level_unique wₙ keptₙ.1 topₙ)
    have same : f.act = g.act := by
      have lowₙ := keptₙ.2 _ _ (Nat.lt_succ_self _) low
      rw [len] at lowₙ
      exact (level_act lowₙ belowₙ).trans own
    have sub₀ : (made₀ :: earlier₀) <:+ later := by
      rcases List.suffix_cons_iff.1 since with eq | shorter
      · have tails := (List.cons.inj eq).2
        subst tails
        exact List.suffix_refl _
      · exact (List.suffix_cons _ _).trans shorter
    have eq : earlier₀.length = earlier.length := by
      rcases Nat.lt_trichotomy earlier₀.length earlier.length with lt | eq | gt
      · exfalso
        have upTo : (made :: earlier) <:+ (n :: later) := sub.trans (List.suffix_cons _ _)
        have since' : (m₀ :: made₀ :: earlier₀) <:+ (made :: earlier) :=
          List.suffix_of_suffix_length_le since upTo (by simp only [List.length_cons]; omega)
        have ex' := execution_suffix _ made earlier ex upTo
        obtain ⟨topAt, lowAt⟩ := level_kept top earlier made ex' since' fun p l a b => stays p l a (b.trans upTo)
        obtain ⟨x, cg, foundx, framesx, atg⟩ := at_ready ready
        have lowg := lowAt _ _ (Nat.lt_succ_self _) low
        rw [same] at lowg
        have eq := level_unique (FrameReach.struct_reaches (newest_reached ex')) lowg atg
        have deep := topAt.deep x foundx
        rw [framesx, List.length_cons] at deep
        omega
      · exact eq
      · exact (last made₀ earlier₀ sub₀ gt f same row.ready).elim
    have whole : made₀ :: earlier₀ = made :: earlier :=
      (List.suffix_of_suffix_length_le sub₀ sub (by simp only [List.length_cons]; omega)).eq_of_length
        (by simp only [List.length_cons]; omega)
    obtain ⟨rfl, rfl⟩ := List.cons.inj whole
    obtain rfl := ready_frame row.ready ready
    exact ⟨rfl, rfl, st, callers₀, store, events, args, dests, resume, row, stored, valid⟩

end FrameLevels

end DescribeProof

end Kernel
