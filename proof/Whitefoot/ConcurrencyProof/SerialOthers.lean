import Whitefoot.ConcurrencyProof.SerialLower
import Whitefoot.ReadyArrivalsProof

/-!
# The host's steps and contexts between two adjacent levels

`SerialOthers` says that the host's production of an outcome and its
termination, the resumption of a waiting host call, and the rows that start or
join contexts each match one a level down. No member makes a waiting call
[PAR-1, PAR-2], so the strand such a step concerns is a context
(`others_context`), and a context is outside every open site
(`context_outside`). The step below is then `outsideStepLowers`'s.

The host's termination is a step of no strand: the root may wait at an open
site's join. It changes what no site reads (`terminated`), and it is taken
where the level above takes it, since the two levels have taken the same host
effects (`terminate_lowers`).
-/

namespace Kernel

/-- A step of the host, the resumption of a waiting host call, and the row that
starts or joins a context matches one step of the level below. -/
def SerialOthers : Prop :=
  SerialStepsMatch .others

end Kernel

namespace Kernel.SerialSites

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {a m n n' u v : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {s : StrandId} {src : StepSource}
  {y : Strand P}

/-! ## The strand of the step -/

/-- A strand whose next step is of kind `others` is a context, and does not
wait at a join. -/
theorem others_context (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) n)
    (live : n.ended = none) (look : n.strand? s = some y) (active : y.completed = false)
    (kind : serialKind c n (.strand s) = .others) :
    y.member = false ∧ ∀ ids cells next, y.mode ≠ .joining ids cells next := by
  obtain ⟨_, _, facts⟩ := all n reach
  have state := all.state reach live
  simp only [serialKind, look] at kind
  cases owed : y.pending with
  | cons p rest => simp [owed] at kind
  | nil =>
    simp only [owed, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at kind
    cases mode : y.mode with
    | host k d ws next produced =>
      exact ⟨((state.get look).host _ _ _ _ _ mode).2.2.2, fun _ _ _ h => by cases h⟩
    | joining ids cells next => simp [mode] at kind
    | atomic i hd seen next => simp [mode] at kind
    | run =>
      refine ⟨?_, fun _ _ _ h => by cases h⟩
      cases frames : y.frames with
      | nil => simp [mode, frames] at kind
      | cons f fs =>
        rw [mode, frames] at kind
        dsimp only at kind
        split at kind
        · rename_i store evs ctl row
          have wait : ctl.waits = true := by
            cases ctl <;> first | rfl | simp [Control.serialKind] at kind
          exact state.contextOfWait (Lineage.lookupSelf look) active ⟨reach, .refl _⟩ facts.faithful.sites
            facts.permitted mode owed frames row wait
        · cases kind

/-- So is the strand the host produces an outcome for. -/
theorem produced_context (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) n)
    (live : n.ended = none) (look : n.strand? s = some y) (step : stepAt c env n (.host s) = some n') :
    y.member = false ∧ ∀ ids cells next, y.mode ≠ .joining ids cells next := by
  simp only [stepAt] at step
  split at step
  case isFalse => cases step
  unfold produceStep at step
  rw [look] at step
  dsimp only at step
  cases mode : y.mode with
  | host k d ws next produced =>
    exact ⟨(((all.state reach live).get look).host _ _ _ _ _ mode).2.2.2, fun _ _ _ h => by cases h⟩
  | _ => simp [mode] at step

/-- A context that waits at no join is outside every open site: it is not the
starter, which waits, and no context is under a member. -/
theorem context_outside (b : Between c env J T L m n n os) (look : n.strand? src.concerns = some y)
    (free : y.member = false) (idle : ∀ ids cells next, y.mode ≠ .joining ids cells next) :
    (∀ o ∈ os, o.Outside src) ∧ n.levelMember L src.concerns = false := by
  refine ⟨fun o ho => ?_, ?_⟩
  · obtain ⟨st, w, _⟩ := b.waiter ho
    refine ⟨fun same => ?_, fun z hz pre => ?_⟩
    · have here := w.look
      rw [w.id, ← same, look] at here
      cases here
      exact idle _ _ _ w.mode
    · obtain ⟨x, hx, member⟩ := w.present z hz
      obtain ⟨x', hx', context⟩ := b.state.contexts y (Lineage.lookupSelf look) free z ⟨x, hx⟩
        (by rw [Lineage.foundId look]; exact pre)
      cases hx.symm.trans hx'
      rw [member] at context
      cases context
  · cases level : n.levelMember L src.concerns with
    | false => rfl
    | true =>
      obtain ⟨k, taken, _⟩ := level_member.mp level
      rw [b.state.member look taken] at free
      cases free

/-! ## The relation after the step -/

theorem serial_tail (path : SerialReaches c env a u) (early : ¬ AfterIncomplete u (u.originOf src.concerns))
    (step : stepAt c env u src = some v) : SerialReaches c env a v := by
  induction path with
  | refl m => exact .step _ _ _ src early step (.refl _)
  | step m m' m'' s late first _ ih => exact .step _ _ _ s late first (ih early step)

/-- The relation of two adjacent levels, from its reading site by site. -/
theorem related_of (above : LevelAbove c env J T L n) (shared : m.LevelShared n)
    (sites : n.LevelSites c env T L os) (holds : m.LevelAt L n os) {ps : List Place}
    (held : ∀ o ∈ os, o.Holds c env ps) : LevelRelatedAt c env T L ps m n := by
  obtain ⟨defined, together⟩ := (relatedByRegion C P Q c env J T L m n os above sites).mpr holds
  exact ⟨shared, os, sites.distinct, fun o ho => ⟨(sites.sites o ho).level, (sites.sites o ho).isOpen⟩,
    sites.covers, defined, together, held⟩

/-- The sites `LevelRelated` gives, with the relation read site by site. -/
theorem sites_of (above : LevelAbove c env J T L n) (related : LevelRelated c env T L m n)
    (ps : List Place) : ∃ os, n.LevelSites c env T L os ∧ m.LevelAt L n os ∧ ∀ o ∈ os, o.Holds c env ps := by
  obtain ⟨_, os, distinct, opens, cover, defined, together, held⟩ := related ps
  have sites : n.LevelSites c env T L os := ⟨distinct, fun o ho => ⟨(opens o ho).1, (opens o ho).2⟩, cover⟩
  exact ⟨os, sites, (relatedByRegion C P Q c env J T L m n os above sites).mp ⟨defined, together⟩, held⟩

/-- A step of a source outside every open site, which is no member of a site of
the level, launches none and is not the host's termination, is its step below. -/
theorem source_lowers (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (early : ¬ AfterIncomplete n (n.originOf src.concerns)) (kind : serialKind c n src ≠ .launch)
    (host : src ≠ .terminate)
    (apart : ∀ os : List (LevelSite P), Between c env J T L m n n os →
      (∀ o ∈ os, o.Outside src) ∧ n.levelMember L src.concerns = false)
    (step : stepAt c (env.below (L + 1)) n src = some n') :
    ¬ AfterIncomplete m (m.originOf (src.under L n).concerns) ∧
      ∃ m', stepAt c (env.below L) m (src.under L n) = some m' ∧ LevelRelated c env T L m' n' := by
  have all : Everywhere (P := P) c (env.below (L + 1)) J T := everywhere faithful _
  have reach := pair.outside.reaches
  obtain ⟨y, look, active, idle⟩ := stepping all reach step host
  have apart' := fun os sites holds => apart os
    ⟨all, pair.outside, ReadyArrivalsProof.running_of_stepAt step, .refl n, reach, sites, holds⟩
  have free : n.levelMember L src.concerns = false := by
    obtain ⟨os, sites, holds, _⟩ := sites_of ⟨faithful, pair.outside⟩ pair.related []
    exact (apart' os sites holds).2
  have stays : src.under L n = src := by
    cases src with
    | strand z => simp [StepSource.under, show n.levelMember L z = false from free]
    | host z => rfl
    | terminate => rfl
  have kept := (serialTurnKept C P Q c env J T L m n src faithful pair
    (fun z eq => by subst eq; exact free)
    ⟨y, look, active, fun ids cells next mode pending =>
      SerialLower.waiting_of_clear (idle ids cells next mode pending)⟩ early).2.1
  rw [stays] at kept ⊢
  refine ⟨kept, .of_each fun ps => ?_⟩
  obtain ⟨os, sites, holds, held⟩ := sites_of ⟨faithful, pair.outside⟩ pair.related ps
  obtain ⟨m', below, shared, sites', holds'⟩ := outsideStepLowers C P Q c env J T L m n n' os src faithful pair
    sites holds host (apart' os sites holds).1 early (fun launch => absurd launch kind) step
  exact ⟨m', below, related_of ⟨faithful, serial_tail pair.outside early step⟩ shared sites' holds' held⟩

/-- A step of kind `others` that a strand takes, or the host for a strand, is
one below. -/
theorem others_lowers (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (early : ¬ AfterIncomplete n (n.originOf src.concerns)) (kind : serialKind c n src = .others)
    (host : src ≠ .terminate) (step : stepAt c (env.below (L + 1)) n src = some n') :
    ¬ AfterIncomplete m (m.originOf (src.under L n).concerns) ∧
      ∃ m', stepAt c (env.below L) m (src.under L n) = some m' ∧ LevelRelated c env T L m' n' := by
  have all : Everywhere (P := P) c (env.below (L + 1)) J T := everywhere faithful _
  have reach := pair.outside.reaches
  have live := ReadyArrivalsProof.running_of_stepAt step
  obtain ⟨y, look, active, _⟩ := stepping all reach step host
  obtain ⟨context, joins⟩ : y.member = false ∧ ∀ ids cells next, y.mode ≠ .joining ids cells next := by
    cases src with
    | strand z => exact others_context all reach live look active kind
    | host z => exact produced_context all reach live look step
    | terminate => exact absurd rfl host
  exact source_lowers faithful pair early (fun launch => by rw [kind] at launch; cases launch) host
    (fun _ b => context_outside b look context joins) step

/-! ## The host's termination -/

/-- `n` once the host has terminated the execution with `status`. -/
def terminated (n : Machine P) (status : Held) : Machine P :=
  commit { n with
    ended := some status
    endedByHost := true
    trace := if n.record then n.trace.push
      { strand := [], kind := .hostTermination status, origin := [], byHost := true } else n.trace }
    [.host, .ending]

theorem terminate_at (step : stepAt c env n .terminate = some n') :
    ∃ k status, env.inputs.termination = some (k, status) ∧ k ≤ n.hostDone ∧ n' = terminated n status := by
  simp only [stepAt] at step
  split at step
  case isFalse => cases step
  unfold terminateStep at step
  split at step
  case h_2 => cases step
  rename_i k status input
  split at step
  · rename_i le
    exact ⟨k, status, input, le, (Option.some.inj step).symm⟩
  · cases step

theorem terminate_of {k : Nat} {status : Held} (live : m.ended = none) (room : m.exhausted env = false)
    (input : env.inputs.termination = some (k, status)) (le : k ≤ m.hostDone) :
    stepAt c env m .terminate = some (terminated m status) := by
  have may : m.hostMay env = true := by
    unfold Machine.hostMay
    rw [live, room]
    rfl
  show (if m.hostMay env then terminateStep env m else none) = _
  rw [ite_eq_left may]
  unfold terminateStep
  rw [input]
  show (if k ≤ m.hostDone then some (terminated m status) else none) = _
  exact ite_eq_left le

/-- The root is never late: a member's id is its origin and an index, so no
member's is a prefix of the root's. -/
theorem root_early (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) m)
    (live : m.ended = none) : ¬ AfterIncomplete m (m.originOf []) := by
  rintro ⟨k, ⟨y, pre, mem⟩, taken, _⟩
  have state := all.state reach live
  obtain ⟨i, e⟩ := key_child all reach live ⟨mem, taken⟩
  have under : y <+: [] := by
    cases look : m.strand? [] with
    | none => simpa [Machine.originOf, look] using pre
    | some r =>
      have pre' : y <+: r.origin := by simpa [Machine.originOf, look] using pre
      obtain ⟨x, hx, _⟩ := state.taken y k ⟨mem, taken⟩
      have sub := (state.get look).owner.longest y ⟨x, hx⟩ pre'
      rwa [Lineage.foundId look] at sub
  rw [List.prefix_nil.mp under] at e
  exact absurd e (by simp)

/-- The termination keeps where a member is in its run alone. -/
theorem terminated_position {status : Held} {z : StrandId} {k : MemberKey} {start w : Machine P}
    (step : stepAt c env n .terminate = some (terminated n status))
    (pos : MemberPosition c env n z k y start w) :
    MemberPosition c env (terminated n status) z k y start w := by
  obtain ⟨before, by_, past, launch, path, rest⟩ := pos.birth
  obtain ⟨t, solo, control, agree⟩ := pos.control
  refine ⟨⟨before, by_, past, launch, path.tail step, rest⟩, pos.alone, pos.strand, pos.id, pos.counts, t, solo,
    control, fun p kept stable => ?_⟩
  exact agree p kept fun u v i first next suffix => stable u v i first next (suffix.tail step)

/-- The termination changes nothing at a site. -/
theorem terminated_same (o : LevelSite P) (n : Machine P) (status : Held) : o.SameAt n (terminated n status) :=
  ⟨fun _ _ => rfl, fun _ _ => Iff.rfl, rfl, fun _ _ => rfl⟩

theorem terminated_open {status : Held} (all : Everywhere (P := P) c env J T)
    (reach : Reaches c env (Machine.start c) n) (step : stepAt c env n .terminate = some (terminated n status))
    (site : o.Open c env T n) : o.Open c env T (terminated n status) := by
  refine ⟨?_, site.waiting, site.children, site.ordered, fun z later first => ?_⟩
  · obtain ⟨a, b, c', d, e, f, g, h, rest⟩ := site.launch
    exact ⟨a, b, c', d, e, f, g, h, rest.tail step⟩
  · obtain ⟨rest, ⟨k, starts, pos⟩, copies, r, cs, red, hold, alone, record, trace, fits⟩ :=
      site.running z later first
    obtain ⟨_, known⟩ := known all reach site
    obtain ⟨r', red', keep, _⟩ := known.reduced_same (terminated_same o n status) red
    refine ⟨rest, ⟨k, starts, terminated_position step pos⟩, copies, r', cs, red', fun i cl hc => ?_, alone,
      record, trace, fun i cl hc => ?_⟩
    · rw [hold i cl hc]
      exact (keep.get? _ (region_targets ⟨cl, List.mem_of_getElem? hc, rfl⟩)).symm
    · obtain ⟨s, put⟩ := Option.isSome_iff_exists.mp (fits i cl hc)
      obtain ⟨_, _, put'⟩ := SerialJoins.put_like
        (keep.root _ (region_targets ⟨cl, List.mem_of_getElem? hc, rfl⟩)) put
      rw [put']
      rfl

theorem terminated_shared {status : Held} (shared : m.LevelShared n) :
    (terminated m status).LevelShared (terminated n status) := by
  refine ⟨shared.objects, shared.walks, shared.counts, ?_, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_⟩, shared.record⟩
  · have before := shared.history
    unfold terminated commit
    unfold Kernel.history at before ⊢
    dsimp only
    rw [shared.record]
    by_cases records : n.record = true
    · simp only [records, ↓reduceIte, Array.toList_push, List.filter_append, List.map_append]
      rw [before]
    · simp only [records, Bool.false_eq_true, ↓reduceIte]
      exact before
  · show m.shared + _ = n.shared + _
    rw [shared.taken.1]
  · show m.hostDone + _ = n.hostDone + _
    rw [shared.taken.2.1]
  · show m.ends + _ = n.ends + _
    rw [shared.taken.2.2]

/-- The host terminates the execution below where it does above, whatever the
root waits for. -/
theorem terminate_lowers (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (step : stepAt c (env.below (L + 1)) n .terminate = some n') :
    ¬ AfterIncomplete m (m.originOf []) ∧
      ∃ m', stepAt c (env.below L) m .terminate = some m' ∧ LevelRelated c env T L m' n' := by
  have all : Everywhere (P := P) c (env.below (L + 1)) J T := everywhere faithful _
  have allM : Everywhere (P := P) c (env.below L) J T := everywhere faithful _
  have reach := pair.outside.reaches
  have live := ReadyArrivalsProof.running_of_stepAt step
  have shared := pair.related.shared
  have liveM : m.ended = none := shared.ended.1.trans live
  have room : m.exhausted (env.below L) = false := by
    obtain ⟨_, _, facts⟩ := allM m pair.inside.reaches
    simp only [Machine.exhausted, List.any_eq_false]
    intro t _
    simp [facts.inexhaustible t.id t.steps]
  obtain ⟨k, status, input, le, rfl⟩ := terminate_at step
  refine ⟨root_early allM pair.inside.reaches liveM, .of_each fun ps => ?_⟩
  obtain ⟨os, sites, holds, held⟩ := sites_of ⟨faithful, pair.outside⟩ pair.related ps
  refine ⟨terminated m status,
    terminate_of liveM room input (by rw [shared.taken.2.1]; exact le),
    related_of (os := os)
      ⟨faithful, serial_tail (src := .terminate) pair.outside (root_early all reach live) step⟩
      (terminated_shared shared)
      ⟨sites.distinct, fun o ho => ⟨(sites.sites o ho).level,
        terminated_open all reach step (sites.sites o ho).isOpen⟩, sites.covers⟩
      ⟨fun o ho => ?_, holds.roots, holds.acts, holds.gone, holds.strands, holds.members⟩ held⟩
  obtain ⟨r, low, roots, acts, starter⟩ := holds.sites o ho
  obtain ⟨r', low', same⟩ := (lowerLocal C P Q c env J T L n o ⟨faithful, pair.outside⟩ (sites.sites o ho) r
    low).2.2.2.2 _ (terminated_same o n status)
  exact ⟨r', low', fun x hx => (roots x hx).trans (same.roots x hx).symm,
    fun a ha => (acts a ha).trans (same.acts a ha).symm,
    starter.trans (congrArg (Option.map Strand.bare) same.starter).symm⟩

end

end Kernel.SerialSites

namespace Kernel

open SerialSites in
/-- No member of a site takes a step of kind `others`, so the second half of
`SerialStepsMatch` says nothing here. -/
theorem serialOthers : SerialOthers := by
  intro C P Q _ c env J T L m n faithful pair
  refine ⟨fun s n' early kind step => ?_, fun z n' e member _ kind step => ?_⟩
  · by_cases host : s = .terminate
    · subst host
      exact terminate_lowers faithful pair step
    · exact others_lowers faithful pair early kind host step
  · obtain ⟨live, ⟨y, look, active⟩, _⟩ := stepStrand_next_shape step
    have all : Everywhere (P := P) c (env.below (L + 1)) J T := everywhere faithful _
    have reach := pair.outside.reaches
    obtain ⟨k, taken, _⟩ := level_member.mp member
    have free := (others_context all reach live look active kind).1
    rw [(all.state reach live).member look taken] at free
    cases free

end Kernel
