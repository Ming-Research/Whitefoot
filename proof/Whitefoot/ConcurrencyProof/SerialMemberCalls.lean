module

public import Whitefoot.ConcurrencyProof.SerialMemberClose
public import Whitefoot.ConcurrencyProof.SerialMemberShared
public import Whitefoot.ConcurrencyProof.SerialRowShared

/-!
# A member's call, return to a caller and tail transfer

`member_called`: where the running member's row ends in one of the three and the
member goes on, the starter's step below does the same. The control's own form
is read once (`Turned`): it begins an activation, or ends one and writes the
results to the destinations. The starter begins the same activation with the
same arguments (`MemberSite.Beside.begin`), or ends the same one and writes each
result at the place the member's destination stands for
(`MemberSite.Beside.drop`, `beside_puts`).

The member's row in `n` may end in another control of the kind than the run
`varied`'s, since it read its own copies. The two leave the member the same
frames and owed steps, for the two runs do (`RowTwins`).
-/

@[expose] public section


namespace Kernel.SerialMemberCalls

open SerialSites SerialMember SerialMemberStart SerialMemberTwin SerialMemberStep SerialMemberClose
open SerialBeside (Near Lands)
open ReplayKeep (OnSite)
open SerialRowShared (Same same_emit same_writes like_same)

/-! ## What the controls do -/

section control
variable {P : Type} {env : Env} {m n u v m₂ n₂ : Machine P} {t t' : Strand P} {f : Frame P}
  {fs fs' : List (Frame P)} {ctl ctl' : Control P} {accs : List Access} {eff e : List Effect}

theorem same_ended (m : Machine P) (y : StrandId) (act : ActId) : Same m (ReplayTurn.ended m y act) :=
  (same_emit m y (SerialStep.quietOne m act)).trans
    ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A row leaves every strand's record. -/
theorem row_look {i : StrandId} (s : StrandId) (store : Store) (evs : List RowEvent) (look : m.strand? i = some t) :
    (ReplaySteps.rowMachine m s store evs).strand? i = some t :=
  (StrandOrigins.strand?_same (ReplaySteps.rowMachine_strands _ s store evs) _).trans look

theorem stamped_look {i : StrandId} (stamp : WindowStamp) (s : StrandId) (store : Store)
    (evs : List RowEvent) (look : m.strand? i = some t) :
    (m.afterStampedRow s store evs stamp).strand? i = some t :=
  (StrandOrigins.strand?_same (ReplaySteps.stamped_strands _ s store evs stamp) _).trans look

theorem frees_none (n : Machine P) (empty : t.pending = []) : n.Frees t = fun _ => False := by
  funext r
  refine propext ⟨?_, False.elim⟩
  rintro ⟨_, _, _, _, pend, _⟩
  rw [empty] at pend
  cases pend

/-- The arguments of the activation a control begins. -/
def begun : Control P → Option (List (String × Held))
  | .call _ args _ _ => some args
  | .tail _ args _ => some args
  | _ => none

/-- The frames a call, a return to a caller or a tail transfer leaves, where the
activation it begins is the `a`th of its origin. -/
def stack (f : Frame P) (fs : List (Frame P)) (a : Nat) : Control P → List (Frame P)
  | .call entry _ dests resume =>
    { point := entry, act := (f.origin, a), dests, origin := f.origin } :: { f with point := resume } :: fs
  | .tail entry _ _ => { point := entry, act := (f.origin, a), dests := f.dests, origin := f.origin } :: fs
  | _ => fs

/-- What the strand owes after one. -/
def owing (t : Strand P) (f : Frame P) : Control P → List Pending
  | .tail _ _ rel => t.pending ++ (rel.map fun (p, w) => (t.reached p, w)).map (fun (p, w) => Pending.release p w) ++
      [Pending.drop f.act]
  | _ => t.pending

/-- The strand's record after one. -/
def after (t : Strand P) (f : Frame P) (fs : List (Frame P)) (a : Nat) (ctl : Control P) : Strand P :=
  { t with frames := stack f fs a ctl, pending := owing t f ctl }

/-- What a call, a return to a caller or a tail transfer makes of a machine. -/
inductive Turned (m : Machine P) (t : Strand P) (f : Frame P) (fs : List (Frame P)) :
    Control P → Machine P → Prop
  | begins {ctl : Control P} (args : List (String × Held)) (h : begun ctl = some args) :
    Turned m t f fs ctl (((({ m with store := bindArgs m.store (f.origin, (m.counts f.origin).acts) args } :
      Machine P).emit t.id (bindEvents (f.origin, (m.counts f.origin).acts) args)).setCounts f.origin
        { m.counts f.origin with acts := (m.counts f.origin).acts + 1 }).setStrand
          (after t f fs (m.counts f.origin).acts ctl))
  | returns (r : List Owned) (x : Machine P) (inside : fs ≠ [])
      (ok : writePairs (ReplayTurn.ended m t.id f.act) t.id t.writes
        ((f.dests.map t.reached).zip (r.map Held.owned)) = .ok x) :
    Turned m t f fs (.ret r) (x.setStrand (after t f fs (m.counts f.origin).acts (.ret r)))

theorem turned (calls : ctl.serialKind = .calls) (last : fs = [] → ∀ r, ctl ≠ .ret r)
    (h : applyControl env m t f fs ctl accs eff = .next m₂ e) : Turned m t f fs ctl m₂ := by
  cases ctl
  case call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    exact .begins args rfl
  case tail entry args rel =>
    simp only [applyControl] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    exact .begins args rfl
  case ret r =>
    cases fs with
    | nil => exact absurd rfl (last rfl r)
    | cons g gs =>
      obtain ⟨x, ok, rfl⟩ := ReplayTurn.ret_parts h
      exact .returns r x (List.cons_ne_nil _ _) ok
  all_goals cases calls

/-- A member's last return leaves its record completed. -/
theorem last_strand {r : List Owned} {t₀ : Strand P} (member : t.member = true) (named : t.id.isEmpty = false)
    (h : applyControl env m t f [] (.ret r) accs eff = .next m₂ e) (look : m.strand? t.id = some t₀) :
    ∃ res, m₂.strand? t.id = some { t with completed := true, frames := [], result := res } := by
  obtain ⟨⟨res, strands⟩, _⟩ := ReplayEffects.ret_last h member named
  exact ⟨res, ReplaySteps.found look rfl strands⟩

/-- Where a control leaves the same frames as another, both begin an activation
or neither does. -/
theorem begun_same {a : Nat} (calls : ctl.serialKind = .calls) (calls' : ctl'.serialKind = .calls)
    (same : stack f fs a ctl = stack f fs a ctl') : (begun ctl).isSome = (begun ctl').isSome := by
  have len := congrArg List.length same
  cases ctl <;> cases calls <;> cases ctl' <;> cases calls' <;> first
    | rfl
    | (exfalso; simp only [stack, List.length_cons] at len; omega)

theorem stack_append (a : Nat) (gs : List (Frame P)) : stack f (fs ++ gs) a ctl = stack f fs a ctl ++ gs := by
  cases ctl <;> rfl

/-- Keep the starter's entries in order across a row, including a
scope exit which records a change before its continuation runs. -/
theorem serial_windows {C : Type} [Code C P] (c : C) (before result : Store)
    {z : StrandId} {starter current child : Strand P} (rest : List (Frame P))
    (prior : ReplayPlaces.WindowStack z current starter child)
    (frames : child.frames = f :: fs)
    (inside : ∀ g ∈ child.frames, z <+: g.origin ∧ g.act.1 = g.origin)
    (apart : ∀ g ∈ rest, ¬ z <+: g.origin)
    (next : Strand P)
    (shape : (∃ r g gs, ctl = .ret r ∧ fs = g :: gs ∧ next.frames = fs) ∨
      ∃ counts E, ReplayEffects.controlEffect f counts ctl = some E ∧ next.frames = E.top ++ fs) :
    ReplayPlaces.WindowStack z current
      (windowStrand { starter with steps := starter.steps + 1 } (fs ++ rest) ctl
        (windowBoundary c before result starter f (fs ++ rest) ctl)) next := by
  obtain ⟨outside, waiting⟩ := prior
  rw [frames] at waiting inside
  constructor
  · refine (ReplayPlaces.outsideWindows_row c before result starter f (fs ++ rest) ctl ?_).trans outside
    intro g mem same
    rcases List.mem_append.mp mem with localFrame | suffix
    · obtain ⟨under, eq⟩ := inside g (List.mem_cons_of_mem _ localFrame)
      rw [eq]
      exact under
    · exfalso
      apply apart g suffix
      rw [← same]
      exact (inside f List.mem_cons_self).1
  rcases shape with ⟨r, g, gs, rfl, rfl, tail⟩ | ⟨counts, E, effect, top⟩
  · rw [tail]
    exact ReplayPlaces.waitingWindowReturn c before result starter f g gs rest r
      (inside g (List.mem_cons_of_mem _ List.mem_cons_self)).1 apart waiting
  · rw [top]
    exact ReplayPlaces.waitingWindowEffect c before result starter f fs rest ctl effect
      (inside f List.mem_cons_self).1 apart waiting

/-- A continuation keeps the current activation on the stack. Its
scope exit can nevertheless add a window change for the caller. -/
theorem continued_windows {C : Type} [Code C P] (c : C) (before result : Store)
    {z : StrandId} {starter current child : Strand P} (rest : List (Frame P))
    (prior : ReplayPlaces.WindowStack z current starter child)
    (frames : child.frames = f :: fs)
    (inside : ∀ g ∈ child.frames, z <+: g.origin ∧ g.act.1 = g.origin)
    (apart : ∀ g ∈ rest, ¬ z <+: g.origin)
    {point : P} {rel : List (Place × (Owned → List ObjId))}
    (goes : SerialRowShared.goesOn ctl = some (point, rel)) :
    ReplayPlaces.WindowStack z current
      (windowStrand { starter with steps := starter.steps + 1 } (fs ++ rest) ctl
        (windowBoundary c before result starter f (fs ++ rest) ctl))
      { child with frames := { f with point } :: fs } := by
  refine serial_windows (ctl := ctl) c before result rest prior frames inside apart
    { child with frames := { f with point } :: fs } (.inr ?_)
  cases ctl
  case host fn args waits dest writes next =>
    cases waits
    · cases goes
      exact ⟨{}, _, rfl, rfl⟩
    · cases goes
  all_goals cases goes <;> exact ⟨{}, _, rfl, rfl⟩

/-- A serial call can change the starter's pending list while the member
runs. Only its waiting frames can own the temporary entries. -/
theorem called_windows {C : Type} [Code C P] (c : C) (before result : Store)
    {z : StrandId} {starter current child : Strand P} (rest : List (Frame P)) (a : Nat)
    (prior : ReplayPlaces.WindowStack z current starter child)
    (frames : child.frames = f :: fs)
    (inside : ∀ g ∈ child.frames, z <+: g.origin ∧ g.act.1 = g.origin)
    (apart : ∀ g ∈ rest, ¬ z <+: g.origin)
    (calls : ctl.serialKind = .calls) (last : fs = [] → ∀ r, ctl ≠ .ret r) :
    ReplayPlaces.WindowStack z current
      (after (windowStrand { starter with steps := starter.steps + 1 } (fs ++ rest) ctl
        (windowBoundary c before result starter f (fs ++ rest) ctl)) f (fs ++ rest) a ctl)
      (after child f fs a ctl) := by
  refine serial_windows (ctl := ctl) c before result rest prior frames inside apart
    (after child f fs a ctl) ?_
  cases ctl
  case call => exact .inr ⟨{ acts := a }, _, rfl, rfl⟩
  case tail => exact .inr ⟨{ acts := a }, _, rfl, rfl⟩
  case ret r =>
    cases fs with
    | nil => exact (last rfl r rfl).elim
    | cons g gs => exact .inl ⟨r, g, gs, rfl, rfl, rfl⟩
  all_goals cases calls

/-- There is no member-local entry at the transition to a sibling or
back to the starter, even when the starter itself was inside a call. -/
theorem finished_windows {z : StrandId} {starter current child : Strand P}
    (prior : ReplayPlaces.WindowStack z current starter child)
    (frames : child.frames = [f]) : starter.windows = current.windows := by
  apply ReplayPlaces.outsideWindows_back prior.1
  intro x mem localKey
  have waiting := prior.2 x mem localKey
  rw [frames] at waiting
  exact waiting.single

theorem owing_same (pending : t.pending = t'.pending) (reach : t.reach = t'.reach) :
    owing t f ctl = owing t' f ctl := by
  have reached : t.reached = t'.reached :=
    funext fun p => congrArg (fun r : StrandReach => p.redirectBy r.redirect) reach
  cases ctl <;> simp only [owing, pending, reached]

theorem owing_stack {b : MemberSite P} {z : StrandId} (empty : t.pending = []) (empty' : t'.pending = [])
    (places : ∀ p ∈ ctl.places, t'.reached p = b.onStack z (t.reached p)) :
    owing t' f ctl = (owing t f ctl).map (Pending.onStack b z) := by
  cases ctl
  case tail entry args rel =>
    simp only [owing, empty, empty', List.nil_append, List.map_append, List.map_map, List.map_cons, List.map_nil]
    refine congrArg (· ++ [Pending.drop f.act]) (List.map_congr_left fun x hx => ?_)
    obtain ⟨p, w⟩ := x
    exact congrArg (Pending.release · w) (places p (List.mem_map.mpr ⟨(p, w), hx, rfl⟩))
  all_goals simp only [owing, empty, empty', List.map_nil]

theorem drops_released (rel : List (Place × (Owned → List ObjId))) :
    StrandOrigins.dropsOf (rel.map fun (p, w) => Pending.release p w) = [] := by
  induction rel with
  | nil => rfl
  | cons x rel ih => exact ih

/-- The activations the strand holds after one are those it held, and the one it
began. -/
theorem after_acts {a : Nat} (empty : t.pending = []) (frames : t.frames = f :: fs) {act : ActId}
    (held : act ∈ (after t f fs a ctl).activations) :
    act ∈ t.activations ∨ ((begun ctl).isSome = true ∧ act = (f.origin, a)) := by
  rw [activations_held] at held ⊢
  have old : ∀ g : Frame P, g.act = f.act → act ∈ (g :: fs).map Frame.act →
      act ∈ StrandOrigins.heldOf t.frames t.pending := by
    intro g eq mem
    refine List.mem_append_left _ ?_
    rw [frames]
    rw [List.map_cons, eq] at mem
    exact mem
  have rest : act ∈ fs.map Frame.act → act ∈ StrandOrigins.heldOf t.frames t.pending :=
    fun mem => old f rfl (List.mem_cons_of_mem _ mem)
  have none_ : act ∉ StrandOrigins.dropsOf t.pending := by
    rw [empty]
    exact List.not_mem_nil
  cases ctl
  case call entry args dests resume =>
    rcases List.mem_append.mp held with mem | mem
    · rcases List.mem_cons.mp (show act ∈ (f.origin, a) :: ({ f with point := resume } :: fs).map Frame.act from mem)
        with eq | mem
      · exact .inr ⟨rfl, eq⟩
      · exact .inl (old _ rfl mem)
    · exact absurd mem none_
  case tail entry args rel =>
    rcases List.mem_append.mp held with mem | mem
    · rcases List.mem_cons.mp (show act ∈ (f.origin, a) :: fs.map Frame.act from mem) with eq | mem
      · exact .inr ⟨rfl, eq⟩
      · exact .inl (rest mem)
    · have mem : act ∈ StrandOrigins.dropsOf (t.pending ++
          (rel.map fun (p, w) => (t.reached p, w)).map (fun (p, w) => Pending.release p w) ++
            [Pending.drop f.act]) := mem
      rw [StrandOrigins.dropsOf_append, StrandOrigins.dropsOf_append, drops_released, empty] at mem
      have eq : act = f.act := List.mem_singleton.mp mem
      exact .inl (old f rfl (by rw [eq]; exact List.mem_cons_self))
  all_goals
    rcases List.mem_append.mp held with mem | mem
    · exact .inl (rest mem)
    · exact absurd mem none_

theorem begun_held {a : Nat} (h : (begun ctl).isSome = true) :
    (f.origin, a) ∈ (after t f fs a ctl).activations := by
  rw [activations_held]
  refine List.mem_append_left _ ?_
  cases ctl <;> first
    | (cases h; done)
    | exact List.mem_cons_self

theorem Turned.strand (h : Turned m t f fs ctl m₂) {t₀ : Strand P} (look : m.strand? t.id = some t₀) :
    m₂.strand? t.id = some (after t f fs (m.counts f.origin).acts ctl) := by
  cases h with
  | begins args _ =>
    refine FrameStep.strand?_setStrand_self _ rfl ((StrandOrigins.strand?_same ?_ _).trans look)
    exact (Strands.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _)
  | returns r x _ ok =>
    exact FrameStep.strand?_setStrand_self _ rfl ((StrandOrigins.strand?_same
      ((same_ended m t.id f.act).trans (same_writes ok)).strands _).trans look)

/-- Two machines that share what `LevelShared` names share it after two such
controls that both begin an activation, or neither. -/
theorem turned_like {G : StrandId → Bool} {L : Nat} {S : StrandId}
    (h : SerialLike.Like (fun _ => False) (fun _ => False) G L S m n) (a : Turned m t f fs ctl m₂)
    (b : Turned n t' f fs' ctl' n₂) (same : (begun ctl).isSome = (begun ctl').isSome) :
    ∃ u v, SerialLike.Like (fun _ => False) (fun _ => False) G L S u v ∧
      m₂ = u.setStrand (after t f fs (m.counts f.origin).acts ctl) ∧
      n₂ = v.setStrand (after t' f fs' (n.counts f.origin).acts ctl') ∧ u.strands = m.strands := by
  cases a with
  | begins args ha =>
    cases b with
    | begins args' hb =>
      refine ⟨_, _, ?_, rfl, rfl, (Strands.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _)⟩
      rw [h.counts f.origin]
      exact ((h.store (fun _ no => no.elim) fun _ no => no.elim).quietBoth t.id t'.id
        (SerialLike.quiet_bind _ args) (SerialLike.quiet_bind _ args')).setCounts f.origin _
    | returns r x _ ok =>
      rw [ha] at same
      cases same
  | returns r x _ ok =>
    have left := (same_ended m t.id f.act).trans (same_writes ok)
    cases b with
    | begins args' hb =>
      rw [hb] at same
      cases same
    | returns r' x' _ ok' =>
      exact ⟨x, x', like_same h left ((same_ended n t'.id f.act).trans (same_writes ok')), rfl, rfl,
        left.strands⟩

end control

/-! ## The accesses a run makes -/

section logs
variable {P : Type} {m n u v : Machine P} {log log' : List Access}

/-- The accesses among the events that take `m` to `u` are those of `log`. -/
def Logs (m u : Machine P) (log : List Access) : Prop :=
  ∃ es, u.trace.toList = m.trace.toList ++ es ∧ ∀ a, a ∈ log ↔ ∃ ev ∈ es, ev.kind = .access a

theorem Logs.trans (h : Logs m u log) (g : Logs u v log') : Logs m v (log ++ log') := by
  obtain ⟨es, eq, same⟩ := h
  obtain ⟨ds, eq', same'⟩ := g
  refine ⟨es ++ ds, by rw [eq', eq, List.append_assoc], fun a => ?_⟩
  rw [List.mem_append, same, same']
  constructor
  · rintro (⟨ev, mem, kind⟩ | ⟨ev, mem, kind⟩)
    · exact ⟨ev, List.mem_append_left _ mem, kind⟩
    · exact ⟨ev, List.mem_append_right _ mem, kind⟩
  · rintro ⟨ev, mem, kind⟩
    exact (List.mem_append.mp mem).imp (fun h => ⟨ev, h, kind⟩) fun h => ⟨ev, h, kind⟩

theorem Logs.events (h : Logs m u log) (a : Access) : a ∈ log ↔ ∃ ev ∈ stepEvents m u, ev.kind = .access a := by
  obtain ⟨es, eq, same⟩ := h
  have new : stepEvents m u = es := by
    unfold stepEvents
    rw [eq, show m.trace.size = m.trace.toList.length by simp, List.drop_left]
  rw [new]
  exact same a

theorem Logs.still (trace : u.trace = m.trace) : Logs m u [] :=
  ⟨[], by rw [trace, List.append_nil], fun _ => ⟨fun no => (List.not_mem_nil no).elim,
    fun ⟨_, no, _⟩ => (List.not_mem_nil no).elim⟩⟩

theorem logs_emit (record : m.record = true) (y : StrandId) {ks : List EvKind}
    (same : ∀ a, a ∈ log ↔ EvKind.access a ∈ ks) : Logs m (m.emit y ks) log := by
  refine ⟨_, ChildEvents.emit_trace m y ks record, fun a => (same a).trans ⟨fun mem => ?_, ?_⟩⟩
  · exact ⟨_, List.mem_map.mpr ⟨_, mem, rfl⟩, rfl⟩
  · rintro ⟨ev, mem, kind⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    have kind : k = .access a := kind
    rw [← kind]
    exact hk

theorem logs_silent (record : m.record = true) (y : StrandId) {ks : List EvKind}
    (silent : ∀ k ∈ ks, ChildEvents.NonAcc k) : Logs m (m.emit y ks) [] :=
  logs_emit record y fun a => ⟨fun no => (List.not_mem_nil no).elim, fun mem => absurd rfl (silent _ mem a)⟩

theorem row_kinds (evs : List RowEvent) (a : Access) :
    a ∈ RowEvent.accesses evs ↔ EvKind.access a ∈ evs.map RowEvent.toEvKind := by
  constructor
  · intro mem
    obtain ⟨ev, hev, eq⟩ := List.mem_filterMap.mp mem
    refine List.mem_map.mpr ⟨ev, hev, ?_⟩
    cases ev with
    | access b _ =>
      cases eq
      rfl
    | refBind _ _ _ => cases eq
  · intro mem
    obtain ⟨ev, hev, eq⟩ := List.mem_map.mp mem
    refine List.mem_filterMap.mpr ⟨ev, hev, ?_⟩
    cases ev with
    | access b _ =>
      cases eq
      rfl
    | refBind _ _ _ => cases eq

theorem logs_row (record : m.record = true) (y : StrandId) (store : Store) (evs : List RowEvent) :
    Logs m (ReplaySteps.rowMachine m y store evs) (RowEvent.accesses evs) := by
  obtain ⟨es, eq, same⟩ := logs_emit (m := { m with store }) record y (row_kinds evs)
  refine ⟨es, ?_, same⟩
  unfold ReplaySteps.rowMachine
  rw [FrameSample.claims_trace]
  exact eq

theorem logs_stamped (stamp : WindowStamp) (record : m.record = true) (y : StrandId)
    (store : Store) (evs : List RowEvent) :
    Logs m (m.afterStampedRow y store evs stamp) ((RowEvent.accesses evs).map stamp.access) := by
  have same : ∀ a, a ∈ (RowEvent.accesses evs).map stamp.access ↔ EvKind.access a ∈ stamp.kinds evs :=
    fun _ => List.mem_map.trans stamp.mem.symm
  obtain ⟨es, eq, kinds⟩ := logs_emit (m := { m with store }) record y same
  refine ⟨es, ?_, kinds⟩
  rw [Machine.afterStampedRow_eq, FrameSample.claims_trace]
  exact eq

/-- The trace retains deferred holders. The store comparison uses only
the place and write flag of each access. -/
theorem stamped_beside {b : MemberSite P} {parts : List CellPart} {z : StrandId}
    {base below alone : Store} {acts : ActId → Prop} {freed : Root → Prop}
    (stamp : WindowStamp) (h : b.Beside parts z base acts log freed below alone) :
    b.Beside parts z base acts (log.map stamp.access) freed below alone := by
  refine ⟨h.cells, h.own, h.copies, ?_, ?_, h.others⟩
  · intro a mem
    obtain ⟨raw, here, rfl⟩ := List.mem_map.mp mem
    exact h.accessed raw here
  · intro p outside live untouched
    exact h.kept p outside live fun a mem =>
      untouched (stamp.access a) (List.mem_map.mpr ⟨a, mem, rfl⟩)

/-- The access of a write a control makes. -/
def writeAt (p : Place) : Access := { kind := .write, place := p }

theorem logs_writes {y : StrandId} {hs : List ObjId} : ∀ (ps : List (Place × Held)) {m u : Machine P},
    m.record = true → writePairs m y hs ps = .ok u → Logs m u (ps.map fun x => writeAt x.1)
  | [], m, u, _, ok => by
    simp only [writePairs] at ok
    cases ok
    exact Logs.still rfl
  | (p, h) :: ps, m, u, record, ok => by
    simp only [writePairs] at ok
    split at ok
    · rename_i w first
      obtain ⟨_, store, _, rfl⟩ := ReplayKeep.lifecycle_parts first
      have one : Logs m (({ m with store } : Machine P).emit y (EvKind.ofWrite (writeAt p) p h)) [writeAt p] := by
        refine logs_emit (m := { m with store }) record y fun a => ?_
        rw [← ChildWrites.accesses_ofWrite (writeAt p) p h]
        exact row_kinds _ a
      exact one.trans (logs_writes ps ((Machine.emit_record _ _ _).trans record) ok)
    · cases ok

end logs

/-! ## The stores -/

section stores
variable {P : Type} {b : MemberSite P} {parts : List CellPart} {z : StrandId} {base : Store} {acts : ActId → Prop}
  {freed : Root → Prop}

/-- Writing `ps` in turn, each at a place that exists, takes the first store to
the second. -/
def Puts : Store → List (Place × Held) → Store → Prop
  | s, [], t => t = s
  | s, x :: ps, t => ∃ u, s.placeExists x.1 = true ∧ s.put x.1 (some x.2) = some u ∧ Puts u ps t

theorem Puts.append : ∀ {ps qs : List (Place × Held)} {s t u : Store}, Puts s ps t → Puts t qs u →
    Puts s (ps ++ qs) u
  | [], _, _, _, _, a, b => by
    obtain rfl := a
    exact b
  | _ :: _, _, _, _, _, ⟨v, live, put, rest⟩, b => ⟨v, live, put, rest.append b⟩

theorem puts_writes {y : StrandId} {hs : List ObjId} : ∀ (ps : List (Place × Held)) {m u : Machine P},
    writePairs m y hs ps = .ok u → Puts m.store ps u.store
  | [], m, u, ok => by
    simp only [writePairs] at ok
    cases ok
    show _ = _
    rfl
  | (p, h) :: ps, m, u, ok => by
    simp only [writePairs] at ok
    split at ok
    · rename_i w first
      obtain ⟨defined, store, put, rfl⟩ := ReplayKeep.lifecycle_parts first
      have rest := puts_writes ps ok
      rw [Machine.emit_store] at rest
      exact ⟨store, ReplayRows.defined_exists defined, put, rest⟩
    · cases ok

/-- The same values written at places and at those they stand for. -/
theorem beside_puts (near : Near b parts z acts) :
    ∀ {ps : List (Place × Held)} {log : List Access} {s t s' t' : Store},
      b.Beside parts z base acts log freed t s →
      (∀ a ∈ log, OnSite b (· ∈ parts) z a.place) → (∀ x ∈ ps, Lands b parts z x.1) → Puts s ps s' →
      Puts t (ps.map fun x => (b.onStack z x.1, x.2)) t' →
      b.Beside parts z base acts (log ++ ps.map fun x => writeAt x.1) freed t' s'
  | [], log, _, _, _, _, S, _, _, ps, pt => by
    obtain rfl := ps
    obtain rfl := pt
    rw [List.map_nil, List.append_nil]
    exact S
  | x :: _, log, _, _, _, _, S, sites, lands, ⟨_, es, ps, rs⟩, ⟨_, et, pt, rt⟩ => by
    have land := lands x List.mem_cons_self
    have one := S.put near sites (x := writeAt x.1) land rfl es et ps pt
    have all := beside_puts near one (fun a ha => by
      rcases List.mem_append.mp ha with old | new
      · exact sites a old
      · rw [List.mem_singleton.mp new]
        exact land.1) (fun q hq => lands q (List.mem_cons_of_mem _ hq)) rs rt
    rw [List.append_assoc] at all
    exact all

variable {m n m₂ n₂ : Machine P} {t t' : Strand P} {f : Frame P} {fs fs' : List (Frame P)} {ctl : Control P}
  {log : List Access}

/-- One such control of the run and of the starter, whose stores lie beside each
other before it, leaves them so. The places the run writes are known from the
events of its step. -/
theorem turned_beside (near : Near b parts z acts) (recordM : FrameStep.Inv m) (inv : FrameStep.Inv n)
    (S : b.Beside parts z base acts log freed m.store n.store) (sites : ∀ y ∈ log, OnSite b (· ∈ parts) z y.place)
    (counts : m.counts f.origin = n.counts f.origin) (under : z <+: f.origin)
    (first : (f.origin, (n.counts f.origin).acts) ≠ (z, 0)) (own : acts f.act)
    (inside : fs ≠ [] → f.act ≠ (z, 0))
    (stands : ∀ d ∈ f.dests, b.onStack z (t'.reached d) = t.reached d)
    (copies : ∀ d ∈ f.dests, (t'.reached d).root.copyOf z →
      ∃ i, i < b.cells.length ∧ (t'.reached d).root = (copyPlace (z, 0) i).root)
    (written : ∀ log', Logs n n₂ log' → ∀ y ∈ log', OnSite b (· ∈ parts) z y.place)
    (below : Turned m t f fs' ctl m₂) (alone : Turned n t' f fs ctl n₂) :
    ∃ log', Logs n n₂ log' ∧ b.Beside parts z base
      (fun a => acts a ∨ ((begun ctl).isSome = true ∧ a = (f.origin, (n.counts f.origin).acts)))
      (log ++ log') freed m₂.store n₂.store := by
  cases alone with
  | begins args h =>
    cases below with
    | returns _ _ _ _ => cases h
    | begins args' h' =>
      obtain rfl := Option.some.inj (h.symm.trans h')
      refine ⟨[], ?_, ?_⟩
      · exact logs_silent (m := { n with store := bindArgs n.store (f.origin, (n.counts f.origin).acts) args })
          inv.record t'.id (ChildEvents.bindEvents_nonAcc _ _)
      · have acts' : (fun a => acts a ∨ ((begun ctl).isSome = true ∧ a = (f.origin, (n.counts f.origin).acts))) =
            fun a => acts a ∨ a = (f.origin, (n.counts f.origin).acts) :=
          funext fun a => propext ⟨fun held => held.imp id And.right,
            fun held => held.imp id fun eq => ⟨by rw [h]; rfl, eq⟩⟩
        have storeM : ∀ (w : Machine P) (y : StrandId) (ks : List EvKind) (o : StrandId) (k : Counts) (r : Strand P),
            (((w.emit y ks).setCounts o k).setStrand r).store = w.store := fun w y ks _ _ _ =>
          Machine.emit_store w y ks
        rw [acts', List.append_nil, storeM, storeM, counts]
        refine S.begin near sites first under fun name => ⟨?_, ?_⟩
        · exact ReplayTurn.none_of_absent inv ((FrameStep.Rel.refl (s := z) inv).freshCall f.origin) name
        · refine ReplayTurn.none_of_absent recordM ?_ name
          rw [← counts]
          exact (FrameStep.Rel.refl (s := z) recordM).freshCall f.origin
  | returns r x more ok =>
    cases below with
    | begins _ h => cases h
    | returns _ y _ ok' =>
      have acts' : (fun a => acts a ∨ ((begun (.ret r : Control P)).isSome = true ∧
          a = (f.origin, (n.counts f.origin).acts))) = acts :=
        funext fun a => propext ⟨fun h => h.elim id fun no => (by cases no.1), .inl⟩
      have logs : Logs n x (((f.dests.map t'.reached).zip (r.map Held.owned)).map fun x => writeAt x.1) := by
        have ended : Logs n (ReplayTurn.ended n t'.id f.act) [] :=
          (logs_silent inv.record t'.id (ChildEvents.activationEnd_nonAcc _ _)).trans
            (Logs.still (u := ReplayTurn.ended n t'.id f.act) rfl)
        exact ended.trans (logs_writes _ (ReplayTurn.ended_record inv.record _ _) ok)
      refine ⟨_, logs, ?_⟩
      rw [acts']
      have dropped : b.Beside parts z base acts log freed (ReplayTurn.ended m t.id f.act).store
          (ReplayTurn.ended n t'.id f.act).store := by
        rw [ReplayTurn.ended_store, ReplayTurn.ended_store]
        exact S.drop near sites own (.inl (inside more))
      rw [ReplayTurn.zipMap (σ := b.onStack z) (a := t'.reached) (d := t.reached) f.dests _ stands] at ok'
      show b.Beside parts z base acts _ freed y.store x.store
      refine beside_puts near dropped sites (fun x hx => ?_) (puts_writes _ ok) (puts_writes _ ok')
      refine ⟨written _ logs (writeAt x.1) (List.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
      obtain ⟨p, q⟩ := x
      obtain ⟨d, hd, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).1
      rw [← show t'.reached d = p from eq]
      exact copies d hd

end stores

/-! ## The running member -/

section running
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n n₁ : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st : Strand P} {later : List (Strand P)}
  {k : MemberKey} {e : List Effect}

/-- Only the running member's own frames can receive its window changes.
A sibling owns a different identifier at the same depth. A waiting starter
owns a prefix of its current origin, strictly shorter than the member. -/
theorem window_frames (h : Runner c env J T L n os o x st k)
    (first : (o.split n).2 = x :: later) :
    (∀ g ∈ x.frames, x.id <+: g.origin ∧ g.act.1 = g.origin) ∧
    ∀ g ∈ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames,
      ¬ x.id <+: g.origin := by
  constructor
  · intro g mem
    have frame := ((state h).get h.look).stack.frame g mem
    exact ⟨frame.owner.under, frame.origin⟩
  intro g mem under
  obtain ⟨i, xi⟩ := h.waiter.members x.id h.listed
  rcases List.mem_append.mp mem with siblings | parent
  · obtain ⟨w, hw, frame⟩ := List.mem_flatMap.mp siblings
    obtain ⟨ne, listed, look⟩ := SerialMemberRuns.later_member h first hw
    apply Ne.symm ne
    have owner := (((state h).get look).stack.frame g frame).owner
    obtain ⟨j, wj⟩ := h.waiter.members w.id listed
    exact Lineage.equal (owner.longest x.id ⟨x, h.look⟩ under) (by simp [xi, wj])
  · obtain ⟨u, look, _, _, frames⟩ := h.site.waiting
    have same : u = st := Option.some.inj (look.symm.trans h.known.look)
    rw [same] at frames
    have stack := ((state h).get h.waiter.look).stack
    rw [frames] at stack
    have below : Lineage.Stack n st.id (Strand.goto o.site.starter o.site.next).frames := by
      unfold Strand.goto
      split
      · rename_i eq
        rw [eq] at stack
        exact stack.point _
      · exact stack
    have le := Lineage.lengthLe ((below.frame g parent).owner.longest x.id ⟨x, h.look⟩ under)
    have bound := Lineage.lengthLe ((state h).get h.waiter.look).owner.under
    rw [xi, List.length_append, List.length_singleton] at le
    omega

/-- A frame of the running member over another is not of its first activation. -/
theorem over_first (h : Runner c env J T L n os o x st k) {f : Frame P} {fs : List (Frame P)}
    (frames : x.frames = f :: fs) (more : fs ≠ []) : f.act ≠ (x.id, 0) := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have bottom := SerialFirst.first mf h.stage.live x.id x h.look ((state h).member h.look h.taken) h.live
  have once := (StrandOrigins.everyone mf.reached x.id x h.look).nodup
  rw [frames] at bottom once
  cases fs with
  | nil => exact absurd rfl more
  | cons g gs =>
    have mem : (x.id, 0) ∈ (g :: gs).map Frame.act := SerialFirst.bottom_mem (fs := g :: gs) bottom
    have apart := (List.nodup_append.mp once).1
    exact fun eq => (List.nodup_cons.mp apart).1 (by rw [eq]; exact mem)

/-- Where the row of the running member ends in a call, a return to a caller or a
tail transfer, its starter's step below is the member's. -/
theorem member_called (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (early : ¬ AfterIncomplete n (n.originOf x.id)) (step : stepBy c (env.below (L + 1)) n x.id = some (commit n₁ e))
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e) {ps : List Place}
    (held : ∀ q ∈ os, q.Holds c env ps) (sub : ∀ p ∈ n₁.touches, p ∈ ps) (empty : x.pending = []) {f : Frame P}
    {fs : List (Frame P)} (frames : x.frames = f :: fs) {above : Store} {evs : List RowEvent} {ctl : Control P}
    (row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl)
    (calls : ctl.serialKind = .calls) (last : fs = [] → ∀ r, ctl ≠ .ret r) :
    ¬ AfterIncomplete m (m.originOf (StepSource.under L n (.strand x.id)).concerns) ∧
      ∃ m', stepAt c (env.below L) m (StepSource.under L n (.strand x.id)) = some m' ∧
        LevelRelatedAt c env T L ps m' (commit n₁ e) := by
  obtain ⟨st, k, h⟩ := runner faithful run
  have ne := member_nonroot h.starts
  obtain ⟨⟨_, _, _, _, layer⟩, framesY, ⟨modeY, pendingY, liveY⟩, ⟨_, _, redirectY⟩, _⟩ :=
    memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  obtain ⟨_, completed, _, _, _, mode, _, _, _, memberT, _⟩ := id control
  have listed : o.Holds c env n₁.touches := (held o run.listed).mono sub
  -- The rows of the member, of the two runs and of the starter.
  obtain ⟨v, alone, below, evs', ctl', ⟨lookV, emptyV, framesV, reachV⟩, rowV, checked, rowM, kind, beside, sites,
      claims, twins⟩ :=
    row_lowers faithful run empty mode frames row raw listed
  obtain ⟨storeA, u₁, w₁, uc, wc, eA, eV, stepA, stepV, ctlA, rfl, ctlV, rfl, tw⟩ := twins
  have calls' : ctl'.serialKind = .calls := kind.trans calls
  have tv : t = v := Option.some.inj (lookA.symm.trans (h.twin.strand.symm.trans lookV))
  rw [tv] at completed memberT control
  have activeV : v.completed = false := completed.symm.trans h.live
  have idV : v.id = x.id := ReplaySteps.foundId lookV
  have namedV : v.id.isEmpty = false := by
    rw [idV]
    exact List.isEmpty_eq_false_iff.mpr ne
  obtain ⟨hend, _, full⟩ := stepStrand_next_shape raw
  have up := raw
  rw [MemberRows.rowThen hend h.look h.live full empty mode frames row] at up
  obtain ⟨m₁, low⟩ := SerialMemberEffect.of_row faithful run empty raw listed
  have emptyY : y.pending = [] := by
    rw [pendingY, empty]
    rfl
  have framesM : y.frames =
      f :: (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) := by
    rw [framesY, frames]
    rfl
  have down := low
  rw [MemberRows.rowThen (run.pair.related.shared.ended.1.trans run.unended) run.starter liveY
    (room faithful run.pair.inside.reaches) emptyY (modeY.trans mode) framesM rowM] at down
  -- What each control does.
  have origin : x.id <+: f.origin := by
    have own := ((state h).get h.look).owner.under
    unfold Strand.origin at own
    rw [frames] at own
    exact own
  let rest := fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames
  let stampM := rowStamp c m below y f rest ctl'
  let stampN := rowStamp c n above x f fs ctl
  let stampV := rowStamp c o.varied alone v f fs ctl'
  let stampA := rowStamp c o.actual storeA v f fs ctl
  let nextM := windowStrand { y with steps := y.steps + 1 } rest ctl' stampM.localBoundary
  let nextN := windowStrand { x with steps := x.steps + 1 } fs ctl stampN.localBoundary
  let nextA := windowStrand { v with steps := v.steps + 1 } fs ctl stampA.localBoundary
  let nextV := windowStrand { v with steps := v.steps + 1 } fs ctl' stampV.localBoundary
  have countsM : ∀ s store evs stamp, (m.afterStampedRow s store evs stamp).counts f.origin = n.counts f.origin :=
    fun _ _ _ _ => (ReplaySteps.stamped_counts _ _ _ _ _ _).trans (run.pair.related.shared.counts _)
  have countsN : ∀ s store evs stamp, (n.afterStampedRow s store evs stamp).counts f.origin = n.counts f.origin :=
    fun _ _ _ _ => ReplaySteps.stamped_counts _ _ _ _ _ _
  have countsA : ∀ s store evs stamp,
      (o.actual.afterStampedRow s store evs stamp).counts f.origin = n.counts f.origin :=
    fun _ _ _ _ => (ReplaySteps.stamped_counts _ _ _ _ _ _).trans (h.position.counts _ origin).symm
  have countsV : ∀ s store evs stamp,
      (o.varied.afterStampedRow s store evs stamp).counts f.origin = n.counts f.origin := by
    intro s store evs stamp
    refine (ReplaySteps.stamped_counts _ _ _ _ _ _).trans (Eq.trans ?_ (h.position.counts _ origin).symm)
    unfold Machine.counts
    rw [h.twin.origins]
  have lookV' : o.varied.strand? v.id = some v := by rw [idV]; exact lookV
  have lookA' : o.actual.strand? v.id = some v := by rw [idV, ← tv]; exact lookA
  have turnA := turned calls last ctlA
  have strandA : uc.strand? v.id = _ := turnA.strand (stamped_look stampA v.id storeA evs lookA')
  have twins : wc.strand? v.id = uc.strand? v.id := by
    rw [idV]
    exact tw.strand
  have last' : fs = [] → ∀ r, ctl' ≠ .ret r := by
    rintro rfl r rfl
    obtain ⟨res, over⟩ := last_strand (t := { v with steps := v.steps + 1 }) memberT namedV ctlV
      (row_look v.id alone evs' lookV')
    have no : true = v.completed :=
      congrArg Strand.completed (Option.some.inj (over.symm.trans (twins.trans strandA)))
    rw [activeV] at no
    cases no
  have turnV := turned calls' last' ctlV
  have turnN := turned calls last up
  have turnM := turned calls' (fun none_ => by
    obtain ⟨gs, eq⟩ := h.site.launch.2.2.2.2.1
    exfalso
    have no := (List.append_eq_nil_iff.mp none_).2
    simp only [Strand.goto, eq] at no
    cases no) down
  have same := (turnV.strand (stamped_look stampV v.id alone evs' lookV')).symm.trans (twins.trans strandA)
  rw [countsV, countsA] at same
  have same := Option.some.inj same
  have stacks : stack f fs (n.counts f.origin).acts ctl' = stack f fs (n.counts f.origin).acts ctl :=
    congrArg Strand.frames same
  have owe : owing nextN f ctl' =
      owing nextN f ctl :=
    (owing_same (t := nextN) (t' := nextV) (empty.trans emptyV.symm) reachV.symm).trans
      ((congrArg Strand.pending same).trans
        (owing_same (t := nextA) (t' := nextN) (emptyV.trans empty.symm) reachV))
  have record : after nextN f fs (n.counts f.origin).acts ctl =
      after nextN f fs (n.counts f.origin).acts ctl' := by
    unfold after
    rw [stacks, owe]
  -- What the levels share.
  have like := SerialMemberShared.stamped_shared stampM stampN h run.listed (like_running faithful run) sites
    (claims (by rintro i rfl; cases calls')) y.id x.id below above
  obtain ⟨u, w, both, eqU, eqV, strandsU⟩ := turned_like like turnM turnN
    (begun_same calls' calls (a := (n.counts f.origin).acts) stacks)
  rw [countsM] at eqU
  rw [countsN] at eqV
  change n₁ = w.setStrand (after nextN f fs (n.counts f.origin).acts ctl) at eqV
  rw [record] at eqV
  -- The places named.
  have reached : ∀ p : Place, p.outsideCopies = true → y.reached p = o.site.onStack x.id (x.reached p) :=
    fun p plain => names_below h layer redirectY plain
  have reachedV : ∀ p, v.reached p = x.reached p :=
    fun p => congrArg (fun r : StrandReach => p.redirectBy r.redirect) reachV
  have plainCtl : ∀ p ∈ ctl'.places, p.outsideCopies = true :=
    fun p hp => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (ReplayPlaces.checkedControl checked)).1 p
      (List.mem_append_left _ hp)
  have dests := (SerialMemberShared.dests h).plain f (by rw [frames]; exact List.mem_cons_self)
  -- The stores.
  have invV : FrameStep.Inv o.varied := by
    obtain ⟨_, _, _, _, inv, _⟩ := twin_step h run.first stepA
    exact inv
  have invM := FrameStep.inv_reaches run.pair.inside.reaches (FrameStep.inv_start c)
  have invN := FrameStep.inv_reaches h.stage.reach (FrameStep.inv_start c)
  have rowInvM : FrameStep.Inv (m.afterStampedRow y.id below (evs'.map (RowEvent.onStack o.site x.id)) stampM) := by
    rw [Machine.afterStampedRow_eq]
    exact (FrameStep.Rel.row (stamp := stampM) (FrameStep.Rel.refl (s := y.id) invM) rowM).now
  have rowInvV : FrameStep.Inv (o.varied.afterStampedRow v.id alone evs' stampV) := by
    rw [Machine.afterStampedRow_eq]
    exact (FrameStep.Rel.row (stamp := stampV) (FrameStep.Rel.refl (s := v.id) invV) rowV).now
  have fresh : (f.origin, (n.counts f.origin).acts) ≠ (x.id, 0) := fun eq =>
    (FrameStep.Rel.refl (s := x.id) invN).freshCall f.origin (by rw [eq]; exact first_live h)
  have acts : (fun a => a ∈ x.activations ∨
      ((begun ctl').isSome = true ∧ a = (f.origin, (n.counts f.origin).acts))) =
      fun a => a ∈ x.activations ∨
        a ∈ (after nextN f fs (n.counts f.origin).acts ctl').activations := by
    refine funext fun a => propext ⟨fun held => held.imp id ?_, fun held => held.elim .inl fun held => ?_⟩
    · rintro ⟨begins, rfl⟩
      exact begun_held begins
    · exact after_acts (t := nextN) empty frames held
  have rowLogs : Logs o.varied (o.varied.afterStampedRow v.id alone evs' stampV)
      ((RowEvent.accesses evs').map stampV.access) :=
    logs_stamped stampV invV.record _ _ _
  have written : ∀ log', Logs (o.varied.afterStampedRow v.id alone evs' stampV) wc log' →
      ∀ a ∈ log', OnSite o.site (· ∈ o.parts) x.id a.place := by
    intro log' logs a ha
    obtain ⟨ev, inStep, kind⟩ := ((rowLogs.trans logs).events a).mp (List.mem_append_right _ ha)
    obtain ⟨_, _, _, access, _⟩ := twin_step h run.first stepA
    have trace : wc.trace = uc.trace := tw.trace
    unfold stepEvents at inStep
    rw [trace, h.twin.trace] at inStep
    have reached := row_touches h frames up (tv ▸ lookA) control ctlA
      (by cases ctl <;> first | rfl | cases calls) (by rintro i rfl; cases calls) ev inStep a kind
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp inStep
    rw [List.getElem?_drop, Array.getElem?_toList] at hj
    exact held_at h listed (event_places h stepA access (Nat.le_add_right _ _) hj kind).1 reached
  have beside' : o.site.Beside o.parts x.id m.store (· ∈ x.activations) (RowEvent.accesses evs') (fun _ => False)
      (m.afterStampedRow y.id below (evs'.map (RowEvent.onStack o.site x.id)) stampM).store
      (o.varied.afterStampedRow v.id alone evs' stampV).store := by
    rw [ReplaySteps.stamped_store, ReplaySteps.stamped_store]
    exact beside
  obtain ⟨log', logs, stores⟩ := turned_beside (t := nextM) (t' := nextV) (near h) rowInvM rowInvV (stamped_beside stampV beside') (fun a ha => by
      obtain ⟨raw, mem, rfl⟩ := List.mem_map.mp ha
      exact sites raw mem)
    ((countsM y.id below (evs'.map (RowEvent.onStack o.site x.id)) stampM).trans
      (countsV v.id alone evs' stampV).symm) origin (by rw [countsV]; exact fresh)
    (by rw [activations_held, frames]; exact List.mem_append_left _ List.mem_cons_self) (over_first h frames)
    (fun d hd => ((reached d (dests d hd)).trans (congrArg (o.site.onStack x.id) (reachedV d).symm)).symm)
    (fun d hd copy => by
      have eq : nextV.reached d = x.reached d := reachedV d
      rw [eq] at copy ⊢
      exact copy_under h layer (dests d hd) copy) written turnM turnV
  rw [countsV] at stores
  have stores' : o.site.Beside o.parts x.id m.store (fun a => a ∈ x.activations ∨
      a ∈ (after nextN f fs (n.counts f.origin).acts ctl').activations)
      ((RowEvent.accesses evs').map stampV.access ++ log') (fun _ => False) m₁.store wc.store := by
    rw [← acts]
    exact stores
  have none := frees_none n empty
  have idY : y.id = o.site.starter.id := Lineage.foundId run.starter
  refine member_lowers (x' := after nextN f fs (n.counts f.origin).acts ctl')
    (y' := after nextM f
      (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
      (n.counts f.origin).acts ctl')
    faithful run early step raw held sub low (by rw [eqU, eqV]; exact like_shared both _ _ e)
    (by rw [eqU, eqV]; exact both.members) ?_ h.live (fun v₁ goes => ?_) (fun r freed => ?_) ?_ ?_ fun s other => ?_
  · have found : n₁.strand? x.id = some (after nextN f fs (n.counts f.origin).acts ctl) := by
      have seen := turnN.strand (stamped_look stampN x.id above evs h.look)
      rw [countsN] at seen
      exact seen
    rw [record] at found
    exact found
  · rcases goes with ⟨⟨r, _, _, look, pend, _⟩, _⟩ | ⟨_, move⟩
    · obtain rfl := Option.some.inj (h.look.symm.trans look)
      rw [empty] at pend
      cases pend
    · have move : stepBy c (env.below (L + 1)).solo o.varied x.id = some v₁ := move
      obtain rfl := Option.some.inj (move.symm.trans stepV)
      rw [none]
      exact ⟨_, (rowLogs.trans logs).events, stores'⟩
  · rw [none] at freed
    exact freed.elim
  · have found := turnM.strand (stamped_look stampM y.id below _ (by rw [idY]; exact run.starter))
    rw [countsM] at found
    rw [← idY]
    exact found
  · refine ⟨?_, fun current prior => by
      obtain ⟨inside, apart⟩ := window_frames h run.first
      have kept := called_windows c m.store below
        (later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
        (n.counts f.origin).acts prior frames inside apart calls' last'
      rw [← List.append_assoc] at kept
      exact ⟨kept.1, kept.2⟩⟩
    -- The frames and pending releases follow the varied control.
    have pend : owing nextM f ctl' =
        (owing nextN f ctl').map (Pending.onStack o.site x.id) :=
      owing_stack (t := nextN) (t' := nextM) empty emptyY
        fun p hp => reached p (plainCtl p hp)
    show ({ nextM with
        steps := 0
        frames := stack f (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
          (n.counts f.origin).acts ctl'
        pending := owing nextM f ctl' } : Strand P) = _
    rw [stack_append, stack_append, pend]
    rfl
  · rw [eqU]
    refine (FrameStep.strand?_setStrand_other u ?_).trans (StrandOrigins.strand?_same
      (strandsU.trans (ReplaySteps.stamped_strands _ _ _ _ _)) s)
    exact fun eq => other (eq.trans idY)

end running

section kinds
variable {C P : Type} [Code C P] {c : C} {n : Machine P} {s : StrandId} {y : Strand P}

/-- A strand whose next step is of kind `calls` owes nothing and its row ends in
a control of the kind. -/
theorem kind_calls (look : n.strand? s = some y) (kind : serialKind c n (.strand s) = .calls) :
    y.pending = [] ∧ ∃ f fs store evs ctl, y.frames = f :: fs ∧
      execRow y.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs ctl ∧ ctl.serialKind = .calls := by
  cases owes : y.pending with
  | cons q rest => simp [serialKind, look, owes] at kind
  | nil =>
    refine ⟨rfl, ?_⟩
    simp only [serialKind, look, owes, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at kind
    cases mode : y.mode with
    | run =>
      cases frames : y.frames with
      | nil => simp [mode, frames] at kind
      | cons f fs =>
        rw [mode, frames] at kind
        dsimp only at kind
        split at kind
        · rename_i store evs ctl row
          exact ⟨f, fs, store, evs, ctl, rfl, row, kind⟩
        · cases kind
    | _ => simp [mode] at kind

end kinds

end Kernel.SerialMemberCalls
