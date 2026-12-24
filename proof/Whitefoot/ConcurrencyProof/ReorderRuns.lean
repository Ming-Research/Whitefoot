import Whitefoot.ConcurrencyProof.ReorderPairs

/-!
# The serial part and the late steps of a rearranged execution (#1870)

An execution that takes the items of a path in the serial order is a serial
execution up to the first late item (`serialPart`): an earlier member of a
site that has not completed where a later member steps would complete at a
later item, which the order puts first. The items after it are late steps
(`latePart`). Where the execution rearranged owes nothing at its end, the
cleanups left at the end of the serial part are done there, by strands that
are not late, and those left after the late steps by late strands: a strand
that takes no item owes no cleanup of its own.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace ReorderRuns

open ReorderItems ReorderTree SerialOrder StrandTrace LateSteps ReorderPairs StepCounts

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop}
  {b m n q u v k : Machine P} {a s t z : StrandId} {i j : Item} {w sl tl : List Item} {r : Strand P}
  {who : StrandId → Prop}

/-! ## Which strands owe a step -/

/-- Strand `t` owes a step. -/
def Pend (v : Machine P) (t : StrandId) : Prop := ∃ y, v.strand? t = some y ∧ y.pending ≠ []

theorem pend_of_cleans (h : v.cleansNext s = true) : Pend v s := by
  unfold Machine.cleansNext at h
  cases look : v.strand? s with
  | none => simp [look] at h
  | some st =>
    refine ⟨st, look, fun nil => ?_⟩
    simp [look, nil] at h

theorem pendStep {src : StepSource} (reach : Reaches c env.unordered (Machine.start c) u)
    (step : stepAt c env.unordered u src = some v) (no : src ≠ .terminate) (h : Pend v t) :
    t = src.concerns ∨ Pend u t := by
  obtain ⟨y, look, owes⟩ := h
  by_cases eq : t = src.concerns
  · exact .inl eq
  · obtain ⟨_, _, mv⟩ := moves reach step no
    rcases mv.each t y eq look with old | ⟨_, ar⟩
    · exact .inr ⟨y, old, owes⟩
    · exact absurd ar.pending owes

theorem pendClean (path : CleanupReaches c env who u v) :
    Reaches c env.unordered (Machine.start c) u → Pend v t → Pend u t := by
  induction path with
  | refl => exact fun _ h => h
  | step a b d s _ cleans step _ ih =>
    intro reach h
    rcases pendStep reach step (by intro h; cases h) (ih (reach.tail step) h) with eq | old
    · have eq : t = s := eq
      rw [eq]
      exact pend_of_cleans cleans
    · exact old

theorem runs_pend (h : Runs c env m w n) : Reaches c env.unordered (Machine.start c) m → Pend n t →
    (∃ i ∈ w, i.strand = t) ∨ Pend m t := by
  induction h with
  | nil m => exact fun _ h => .inr h
  | item m m₁ m₂ n x l w clean taken label _ _ ih =>
    intro reach h
    have reach₁ := reaches_append reach clean.reaches
    have source : l.source = x.label.source := label.1.1
    rcases ih (reach₁.tail taken.step) h with ⟨i, hi, eq⟩ | old
    · exact .inl ⟨i, List.mem_cons_of_mem _ hi, eq⟩
    · rcases pendStep reach₁ taken.step taken.strand old with eq | old
      · exact .inl ⟨x, List.mem_cons_self, by rw [eq, source]⟩
      · exact .inr (pendClean clean reach old)

theorem start_calm : ¬ Pend (Machine.start c : Machine P) t := by
  rintro ⟨y, look, owes⟩
  have mem := List.mem_of_find?_eq_some look
  simp only [Machine.start, List.mem_singleton] at mem
  subst mem
  exact owes rfl

theorem calm_iff (distinct : (v.strands.map (·.id)).Nodup) : v.OwesNothing ↔ ∀ t, ¬ Pend v t := by
  constructor
  · rintro h t ⟨y, look, owes⟩
    exact owes (h y (List.mem_of_find?_eq_some look))
  · intro h st mem
    exact Classical.byContradiction fun owes => h st.id ⟨st, strand?_of_nodup distinct mem, owes⟩

theorem owes_alike (distinct : (n.strands.map (·.id)).Nodup) (alike : Machine.AlikeButCleanup m n)
    (h : m.OwesNothing) : n.OwesNothing := by
  intro st mem
  have same := alike.strands st.id
  rw [strand?_of_nodup distinct mem] at same
  cases found : m.strand? st.id with
  | none =>
    rw [found] at same
    cases same
  | some y =>
    rw [found] at same
    have queues := congrArg Strand.pending (a₁ := y.untimed) (a₂ := st.untimed) (Option.some.inj same)
    exact queues.symm.trans (h y (List.mem_of_find?_eq_some found))

/-! ## What items leave of a strand -/

theorem runs_kept (h : Runs c env m w n) : Reaches c env.unordered (Machine.start c) m →
    (∀ i ∈ w, i.strand ≠ t) → m.strand? t = some r → n.strand? t = some r := by
  induction h with
  | nil m => exact fun _ _ h => h
  | item m m₁ m₂ n x l w clean taken label _ _ ih =>
    intro reach apart look
    have reach₁ := reaches_append reach clean.reaches
    have source : l.source = x.label.source := label.1.1
    have ne : t ≠ x.strand := Ne.symm (apart x List.mem_cons_self)
    have look₁ := MemberBeside.cleanupSpares clean reach ne look
    obtain ⟨_, _, mv⟩ := moves reach₁ taken.step taken.strand
    exact ih (reach₁.tail taken.step) (fun i hi => apart i (List.mem_cons_of_mem _ hi))
      (mv.adds.kept t r (by rw [source]; exact ne) look₁)

/-- A strand that completes along items completes at one of its own. -/
theorem runs_completes (hp : CleanupPremises c env) (h : Runs c env m w n) :
    Reaches c env.unordered (Machine.start c) m → Open m a → ¬ Open n a → ∃ i ∈ w, i.strand = a := by
  induction h with
  | nil m => exact fun _ h no => absurd h no
  | item m m₁ m₂ n x l w clean taken label _ _ ih =>
    intro reach op no
    by_cases eq : x.strand = a
    · exact ⟨x, List.mem_cons_self, eq⟩
    · have reach₁ := reaches_append reach clean.reaches
      have source : l.source = x.label.source := label.1.1
      have same := (cleaned hp clean reach (liveBefore clean (live_of_step taken.step))).2.2
      obtain ⟨st, look, active⟩ := open_of_bare same op
      obtain ⟨_, _, mv⟩ := moves reach₁ taken.step taken.strand
      have look₂ := mv.adds.kept a st (by rw [source]; exact Ne.symm eq) look
      obtain ⟨i, hi, eq⟩ := ih (reach₁.tail taken.step) ⟨st, look₂, active⟩ no
      exact ⟨i, List.mem_cons_of_mem _ hi, eq⟩

/-- An item's strand is above its origin, and late where the origin is. -/
theorem Given.itemStrand (G : Given c env J T b) (h : Runs c env m w n)
    (reach : Reaches c env.unordered (Machine.start c) m) (toEnd : Reaches c env.unordered n q)
    (like : Bare b q) (hi : i ∈ w) :
    i.strand <+: i.origin ∧ (ReorderTree.Late b i.strand ↔ ReorderTree.Late b i.origin) := by
  obtain ⟨u, _, r, reachU, _, _, look, origin, path⟩ := runs_ran h reach i hi
  have under := (MemberBeside.ownerOf reachU look).under
  have same := lateOrigin reachU (reaches_append path toEnd) look
  rw [origin] at under same
  rw [late_bare like]
  exact ⟨under, same.symm⟩

theorem late_kept (like : Bare b q) (h : LateReaches c env.unordered b u v) :
    Reaches c env.unordered (Machine.start c) u → Reaches c env.unordered v q → ¬ ReorderTree.Late b t →
      u.strand? t = some r → v.strand? t = some r := by
  induction h with
  | refl => exact fun _ _ _ h => h
  | step a d z src late step rest ih =>
    intro reach toEnd early look
    refine ih (reach.tail step) toEnd early ?_
    by_cases no : src = .terminate
    · subst no
      exact (StrandOrigins.strand?_same (HeldLive.terminateStrands step) t).trans look
    · obtain ⟨_, _, mv⟩ := moves reach step no
      refine mv.adds.kept t r (fun eq => early ?_) look
      have path : Reaches c env.unordered a q := .step _ _ _ _ step (reaches_append (latePath rest) toEnd)
      have late := late_iff.mpr late
      rw [late_bare like] at late ⊢
      rw [eq]
      exact (lateOrigin reach path mv.before).mp late

/-! ## Serial and late executions -/

theorem serial_append (h : SerialReaches c env u v) : SerialReaches c env v n → SerialReaches c env u n := by
  induction h with
  | refl => exact id
  | step m m' m'' s early step _ ih => exact fun g => .step m m' n s early step (ih g)

theorem late_append (h : LateReaches c env b u v) : LateReaches c env b v n → LateReaches c env b u n := by
  induction h with
  | refl => exact id
  | step m m' m'' s late step _ ih => exact fun g => .step m m' n s late step (ih g)

theorem cleanSerial (path : CleanupReaches c env who u v) :
    (∀ v' s, CleanupReaches c env who u v' → who s → v'.cleansNext s = true → Reaches c env.unordered v' v →
      ¬ AfterIncomplete v' (v'.originOf s)) → SerialReaches c env.unordered u v := by
  induction path with
  | refl => exact fun _ => .refl _
  | step a b d s own cleans step rest ih =>
    intro h
    exact .step a b d (.strand s) (h a s (.refl a) own cleans (.step _ _ _ _ step rest.reaches)) step
      (ih fun v' s' p o cl r => h v' s' (.step _ _ _ s own cleans step p) o cl r)

theorem cleanLate {l : Machine P} (path : CleanupReaches c env who u v) :
    (∀ v' s, CleanupReaches c env who u v' → who s → v'.cleansNext s = true →
      AfterIncomplete l (v'.originOf s)) → LateReaches c env.unordered l u v := by
  induction path with
  | refl => exact fun _ => .refl _
  | step a b d s own cleans step _ ih =>
    intro h
    exact .step a b d (.strand s) (h a s (.refl a) own cleans) step
      (ih fun v' s' p o cl => h v' s' (.step _ _ _ s own cleans step p) o cl)

/-- A strand that is not late steps in the serial order where no later step
completes an earlier member. -/
theorem serialAt (like : Bare b q) (reach : Reaches c env.unordered (Machine.start c) v)
    (path : Reaches c env.unordered v q) (look : v.strand? s = some r) (early : ¬ ReorderTree.Late b s)
    (future : ∀ a z, Sib b a z → z <+: v.originOf s → Open v a → ¬ Open b a → False) :
    ¬ AfterIncomplete v (v.originOf s) := by
  intro h
  obtain ⟨a, z, ⟨ka, kz, memA, memZ, rest⟩, op, pre⟩ := late_iff.mpr h
  have keeps := keepsPath path reach
  have sib : Sib b a z := by
    rw [sib_bare like]
    exact ⟨ka, kz, keeps.members _ memA, keeps.members _ memZ, rest⟩
  by_cases still : Open b a
  · have late : ReorderTree.Late b (v.originOf s) := ⟨a, z, sib, still, pre⟩
    rw [late_bare like] at late early
    exact early ((lateOrigin reach path look).mp late)
  · exact future a z sib pre op still

theorem Given.serialRuns (G : Given c env J T b) (like : Bare b q) (h : Runs c env m w n) :
    Reaches c env.unordered (Machine.start c) m → Reaches c env.unordered n q →
      ∀ rest, Sorted (Sib b) (Open b) Item.origin (w ++ rest) → (∀ i ∈ w, ¬ ReorderTree.Late b i.origin) →
        (∀ a, Open n a → ¬ Open b a → ∃ j ∈ rest, a <+: j.origin) → SerialReaches c env.unordered m n := by
  induction h with
  | nil m => exact fun _ _ _ _ _ _ => .refl m
  | item m m₁ m₂ n x l w clean taken label origin runs ih =>
    intro reach toEnd rest sorted early future
    have whole : Runs c env m (x :: w) n := .item m m₁ m₂ n x l w clean taken label origin runs
    have reach₁ := reaches_append reach clean.reaches
    have reach₂ := reach₁.tail taken.step
    have source : l.source = x.label.source := label.1.1
    have live := liveBefore clean (live_of_step taken.step)
    have same := (cleaned G.premises clean reach live).2.2
    have path₁ : Reaches c env.unordered m₁ q := .step _ _ _ _ taken.step (reaches_append runs.reaches toEnd)
    obtain ⟨head, sorted'⟩ := List.pairwise_cons.mp sorted
    have tail := ih reach₂ toEnd rest sorted' (fun i hi => early i (List.mem_cons_of_mem _ hi)) future
    have earlyX : ¬ ReorderTree.Late b x.strand := fun late =>
      early x List.mem_cons_self
        (((Given.itemStrand G whole reach toEnd like List.mem_cons_self).2).mp late)
    have ahead : ∀ a z, Sib b a z → z <+: x.origin → Open m a → ¬ Open b a → False := by
      intro a z sib pre op done
      have later : ∀ j ∈ w ++ rest, a <+: j.origin → False := fun j hj sub =>
        head j hj (.inl ⟨a, z, sib, sub, pre⟩)
      by_cases still : Open n a
      · obtain ⟨j, hj, sub⟩ := future a still done
        exact later j (List.mem_append_right _ hj) sub
      · obtain ⟨i, hi, eq⟩ := runs_completes G.premises whole reach op still
        have under := (Given.itemStrand G whole reach toEnd like hi).1
        rw [eq] at under
        rcases List.mem_cons.mp hi with rfl | hi
        · exact G.tree.apart sib under pre
        · exact later i (List.mem_append_left _ hi) under
    have cleans : SerialReaches c env.unordered m m₁ := cleanSerial clean fun v' s p own next r => by
      have own : s = x.strand := own
      subst own
      obtain ⟨y, look, _⟩ := pend_of_cleans next
      have same' := (cleaned G.premises p reach live).2.2
      refine serialAt like (reaches_append reach p.reaches) (reaches_append r path₁) look earlyX
        fun a z sib pre op done => ahead a z sib ?_ (open_of_bare same'.symm op) done
      rw [← same'.origin, same.origin, origin] at pre
      exact pre
    obtain ⟨y, _, mv⟩ := moves reach₁ taken.step taken.strand
    have look := mv.before
    rw [source] at look
    refine serial_append cleans (.step m₁ m₂ n l.source ?_ taken.step tail)
    rw [source]
    refine serialAt like reach₁ path₁ look earlyX fun a z sib pre op done =>
      ahead a z sib ?_ (open_of_bare same.symm op) done
    have eq : m₁.originOf x.label.source.concerns = x.origin := origin
    rw [eq] at pre
    exact pre

theorem lateRuns (hp : CleanupPremises c env) (h : Runs c env m w n) :
    Reaches c env.unordered (Machine.start c) m → (∀ i ∈ w, ReorderTree.Late b i.origin) →
      LateReaches c env.unordered b m n := by
  induction h with
  | nil m => exact fun _ _ => .refl m
  | item m m₁ m₂ n x l w clean taken label origin _ ih =>
    intro reach late
    have reach₁ := reaches_append reach clean.reaches
    have source : l.source = x.label.source := label.1.1
    have live := liveBefore clean (live_of_step taken.step)
    have same := (cleaned hp clean reach live).2.2
    have lateX := late_iff.mp (late x List.mem_cons_self)
    refine late_append (cleanLate clean fun v' s p own _ => ?_)
      (.step m₁ m₂ n l.source ?_ taken.step
        (ih (reach₁.tail taken.step) fun i hi => late i (List.mem_cons_of_mem _ hi)))
    · have own : s = x.strand := own
      rw [own, ← (cleaned hp p reach live).2.2.origin, same.origin, origin]
      exact lateX
    · have eq : m₁.originOf x.label.source.concerns = x.origin := origin
      rw [source, eq]
      exact lateX

/-! ## A cleanup owed later is one now -/

/-- The step a strand owes next is no cleanup later that it is not now: its
object is there, since the step is defined, and keeps its kind. -/
theorem Given.entryKept (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) u)
    (path : Reaches c env.unordered u v) (live : v.ended = none) (look : u.strand? s = some r)
    (active : r.completed = false) {p : Pending} {rest : List Pending} (owes : r.pending = p :: rest)
    (entry : v.cleanupEntry p = true) : u.cleanupEntry p = true := by
  have liveU := Lineage.openOfReaches path live
  cases p with
  | drop _ => simp [Machine.cleanupEntry] at entry
  | endOfLife o receiver =>
    have e : v.unshared o = true := entry
    show u.unshared o = true
    cases found : u.obj? o with
    | none =>
      exfalso
      refine (G.all env.unordered u (.refl _) reach).2 s "the end of life of no object" ?_
      rw [stepStrand_pending liveU look active exhausted_unordered owes]
      simp [pendingStep, endOfLife, found]
    | some ob =>
      obtain ⟨ob', found', kind⟩ := kindKept reach path found
      simp only [Machine.unshared, found', Option.any_some, kind] at e
      simp only [Machine.unshared, found, Option.any_some]
      exact e
  | release place walk =>
    have e : (v.cleanupObject? place).any v.unshared = true := entry
    cases clean : v.cleanupObject? place with
    | none => simp [clean] at e
    | some o =>
      rw [clean] at e
      have e : v.unshared o = true := e
      obtain ⟨ob, found, _, _, at'⟩ := ReplayCleanup.cleanup_some clean
      have other : ob.kind ≠ .shared := by
        intro h
        simp [Machine.unshared, found, h] at e
      have root : place.root = .frozen o ∨ place.root = .word o := by
        rw [at']
        cases kind : ob.kind with
        | shared => exact absurd kind other
        | frozen => exact .inl rfl
        | word => exact .inr rfl
      have ok := cleanable_of_reaches G.premises reach
      have here := (ok.follows r (List.mem_of_find?_eq_some look) [] rest place walk o owes root).1
      obtain ⟨ob₀, found₀, _⟩ := ReplayCleanup.cleanup_some here
      obtain ⟨ob', found', kind⟩ := kindKept reach path found₀
      show (u.cleanupObject? place).any u.unshared = true
      rw [here]
      show u.unshared o = true
      simp only [Machine.unshared, found', Option.any_some, kind] at e
      simp only [Machine.unshared, found₀, Option.any_some]
      exact e

/-! ## The two parts -/

/-- The end of the serial part. -/
structure Serial (c : C) (env : Env) (b : Machine P) (sl tl : List Item) (k u : Machine P) : Prop where
  reach : Reaches c env.unordered (Machine.start c) u
  serial : SerialReaches c env.unordered (Machine.start c) u
  alike : Machine.AlikeButCleanup u.drain k
  distinct : k.Distinct
  calm : b.OwesNothing → u.OwesNothing
  owed : ∀ t, Pend u t → ¬ ReorderTree.Late b t
  follows : ∀ f, Relevant b f →
    u.trace.toList.filter (ordered f) = sl.flatMap fun x => x.label.events.filter (ordered f)
  opens : ∀ a, Open u a → ¬ Open b a → ∃ j ∈ tl, a <+: j.origin

theorem Given.finished (G : Given c env J T b) (last : Machine.AlikeButCleanup b.drain n)
    (calm : b.OwesNothing) (reach : Reaches c env.unordered (Machine.start c) q)
    (alike : Machine.AlikeButCleanup q.drain n) : q.drain.OwesNothing := by
  rw [drain_of_owesNothing calm] at last
  exact owes_alike (drain_distinct (distinct_of_reaches reach)).1.strands (last.trans alike.symm) calm

/-- Of a machine whose strands' next steps are no cleanups, from which only
late items follow, a strand that is not late owes nothing where the end does
not. -/
theorem Given.settled (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) u)
    (own : ∀ s, u.cleansNext s = false) (runs : Runs c env u w q) (live : q.ended = none)
    (done : q.drain.OwesNothing) (look : u.strand? s = some r) (apart : ∀ i ∈ w, i.strand ≠ s) :
    r.pending = [] := by
  cases owes : r.pending with
  | nil => rfl
  | cons p rest =>
    exfalso
    have mem := List.mem_of_find?_eq_some look
    have ok := cleanable_of_reaches G.premises reach
    have active : r.completed = false := by
      cases h : r.completed with
      | false => rfl
      | true =>
        have := ok.done r mem h
        rw [owes] at this
        cases this
    have entry : u.cleanupEntry p = false := by
      have h := own s
      simpa [Machine.cleansNext, look, active, owes] using h
    have look' := runs_kept runs reach apart look
    have entry' : q.cleanupEntry p = false := by
      cases h : q.cleanupEntry p with
      | false => rfl
      | true =>
        have := Given.entryKept G reach runs.reaches live look active owes h
        rw [entry] at this
        cases this
    have own' : q.cleansNext s = false := by
      simp [Machine.cleansNext, look', active, owes, entry']
    have ok' := cleanable_of_reaches G.premises (reaches_append reach runs.reaches)
    have head := (CleanupParts.heads_along (cleanupsSettle.1 P) ((cleanupsSettle.1 P).drains q ok').1 ok' own').2
    rw [look'] at head
    cases found : q.drain.strand? s with
    | none =>
      rw [found] at head
      cases head
    | some y =>
      rw [found] at head
      have empty := done y (List.mem_of_find?_eq_some found)
      simp [empty, owes] at head

theorem Given.serialPart (G : Given c env J T b)
    (first : Confluence.Path (itemStep c env) (Machine.start c : Machine P).drain sl k)
    (second : Confluence.Path (itemStep c env) k tl n) (last : Machine.AlikeButCleanup b.drain n)
    (sorted : Sorted (Sib b) (Open b) Item.origin (sl ++ tl)) (early : ∀ i ∈ sl, ¬ ReorderTree.Late b i.origin)
    (late : ∀ i ∈ tl, ReorderTree.Late b i.origin) : ∃ u, Serial c env b sl tl k u := by
  obtain ⟨u, runs, alike, distinct⟩ :=
    expandPath G.cleanup G.premises first (.refl _) startDrained.1 (.refl _)
  have reach := runs.reaches
  obtain ⟨q, after, alikeQ, _⟩ := expandPath G.cleanup G.premises second reach distinct alike
  have like : Bare b q := G.bareEnd last (reaches_append reach after.reaches) alikeQ
  have liveQ : q.ended = none := like.ended.symm.trans G.live
  have live := Lineage.openOfReaches after.reaches liveQ
  have opens : ∀ a, Open u a → ¬ Open b a → ∃ j ∈ tl, a <+: j.origin := by
    intro a op done
    rw [open_bare like] at done
    obtain ⟨i, hi, eq⟩ := runs_completes G.premises after reach op done
    exact ⟨i, hi, eq ▸ (Given.itemStrand G after reach (.refl _) like hi).1⟩
  have serial := Given.serialRuns G like runs (.refl _) after.reaches tl sorted early opens
  have owed : ∀ t, Pend u t → ¬ ReorderTree.Late b t := by
    intro t owes
    rcases runs_pend runs (.refl _) owes with ⟨i, hi, rfl⟩ | bad
    · exact fun h => early i hi ((Given.itemStrand G runs (.refl _) after.reaches like hi).2.mp h)
    · exact absurd bad start_calm
  have follows : ∀ f, Relevant b f →
      u.trace.toList.filter (ordered f) = sl.flatMap fun x => x.label.events.filter (ordered f) :=
    fun f rel => (runs.follows G.premises (.refl _) ((rel.bare like).back reach after.reaches)).trans
      (List.nil_append _)
  by_cases calm : b.OwesNothing
  · obtain ⟨v, clean, own⟩ := (cleanupsSettle.2 C P c env u G.premises reach live).2 fun _ => True
    obtain ⟨_, drained, same⟩ := cleaned G.premises clean reach live
    have reachV := reaches_append reach clean.reaches
    have alikeV := drained.symm.trans alike
    obtain ⟨q', after', alikeQ', _⟩ := expandPath G.cleanup G.premises second reachV distinct alikeV
    have reachQ' := reaches_append reachV after'.reaches
    have like' : Bare b q' := G.bareEnd last reachQ' alikeQ'
    refine ⟨v, reachV, serial_append serial (cleanSerial clean fun v' s p _ next r => ?_), alikeV, distinct,
      fun _ => ?_, fun t owes => owed t (pendClean clean reach owes), fun f rel => ?_, fun a op done =>
        opens a (open_of_bare same.symm op) done⟩
    · obtain ⟨y, look, owes⟩ := pend_of_cleans next
      have same' := (cleaned G.premises p reach live).2.2
      have reachV' := reaches_append reach p.reaches
      have earlyS := owed s (pendClean p reach ⟨y, look, owes⟩)
      have toEnd := reaches_append r after'.reaches
      refine serialAt like' reachV' toEnd look earlyS fun a z sib pre op done => ?_
      obtain ⟨j, hj, sub⟩ := opens a (open_of_bare same'.symm op) done
      have bad : ReorderTree.Late b (v'.originOf s) := G.tree.lateAfter sib sub pre (late j hj)
      rw [late_bare like'] at bad earlyS
      exact earlyS ((lateOrigin reachV' toEnd look).mp bad)
    · intro st mem
      have look := strand?_of_nodup (distinct_of_reaches reachV).strands mem
      refine Classical.byContradiction fun owes => owes (Given.settled G reachV (fun s => own s trivial) after'
        (like'.ended.symm.trans G.live) (Given.finished G last calm reachQ' alikeQ') look fun i hi eq => ?_)
      have lateI := (Given.itemStrand G after' reachV (.refl _) like' hi).2.mpr (late i hi)
      rw [eq] at lateI
      exact owed st.id (pendClean clean reach ⟨st, look, owes⟩) lateI
    · rw [cleanupQuiet G.premises clean reach live ((rel.bare like').back reachV after'.reaches)]
      exact follows f rel
  · exact ⟨u, reach, serial, alike, distinct, fun h => absurd h calm, owed, follows, opens⟩

/-- The machine after the late steps. -/
structure After (c : C) (env : Env) (b : Machine P) (tl : List Item) (n u v : Machine P) : Prop where
  late : LateReaches c env.unordered b u v
  reach : Reaches c env.unordered (Machine.start c) v
  alike : Machine.AlikeButCleanup v.drain n
  distinct : n.Distinct
  calm : b.OwesNothing → v.OwesNothing
  follows : ∀ f, Relevant b f → v.trace.toList.filter (ordered f) =
    u.trace.toList.filter (ordered f) ++ tl.flatMap fun x => x.label.events.filter (ordered f)
  like : Bare b v

theorem Given.latePart (G : Given c env J T b) (reach : Reaches c env.unordered (Machine.start c) u)
    (alike : Machine.AlikeButCleanup u.drain k) (distinct : k.Distinct)
    (second : Confluence.Path (itemStep c env) k tl n) (last : Machine.AlikeButCleanup b.drain n)
    (late : ∀ i ∈ tl, ReorderTree.Late b i.origin)
    (owed : b.OwesNothing → ∀ t, Pend u t → ReorderTree.Late b t) : ∃ v, After c env b tl n u v := by
  obtain ⟨q, runs, alikeQ, distinct'⟩ := expandPath G.cleanup G.premises second reach distinct alike
  have reachQ := reaches_append reach runs.reaches
  have like : Bare b q := G.bareEnd last reachQ alikeQ
  have live : q.ended = none := like.ended.symm.trans G.live
  have follows : ∀ f, Relevant b f → q.trace.toList.filter (ordered f) =
      u.trace.toList.filter (ordered f) ++ tl.flatMap fun x => x.label.events.filter (ordered f) :=
    fun f rel => runs.follows G.premises reach (rel.bare like)
  have steps := lateRuns (b := b) G.premises runs reach late
  by_cases calm : b.OwesNothing
  · obtain ⟨v, clean, _, owes, _⟩ :=
      cleanupFinishes C P c env q G.premises reachQ live (Given.finished G last calm reachQ alikeQ)
    obtain ⟨_, drained, same⟩ := cleaned G.premises clean reachQ live
    refine ⟨v, late_append steps (cleanLate clean fun v' s p _ next => ?_), reaches_append reachQ clean.reaches,
      drained.symm.trans alikeQ, distinct', fun _ => owes, fun f rel => ?_, like.trans same⟩
    · obtain ⟨y, look, still⟩ := pend_of_cleans next
      have lateS : ReorderTree.Late b s := by
        rcases runs_pend runs reach (pendClean p reachQ ⟨y, look, still⟩) with ⟨i, hi, rfl⟩ | old
        · exact (Given.itemStrand G runs reach (.refl _) like hi).2.mpr (late i hi)
        · exact owed calm s old
      exact late_iff.mp (late_above lateS (MemberBeside.ownerOf (reaches_append reachQ p.reaches) look).under)
    · rw [cleanupQuiet G.premises clean reachQ live (rel.bare (like.trans same))]
      exact follows f rel
  · exact ⟨q, steps, reachQ, alikeQ, distinct', fun h => absurd h calm, follows, like⟩

end ReorderRuns
end Kernel
