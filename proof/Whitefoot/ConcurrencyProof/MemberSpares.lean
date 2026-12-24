import Whitefoot.ConcurrencyProof.MemberGuards

/-! # A member's step and a step outside it spare each other (#1959)

`MemberStepsSpare`: neither step touches what the other reads or changes that
its events alone do not show. The names the two labels carry stand on two
sides of the member's id (`MemberScopes.lean`), and the member's step leaves
what a guard outside it reads (`MemberGuards.lean`). What remains here is where
the two steps of a pair stand: both from one machine, or one after the other
with the cleanup that strand owes between them. A strand that owes cleanup
tests no guard, so where the outer step tests one it follows the member's at
once.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel

namespace MemberSpares

open Lineage
open Strands (setL strandAt)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop}
  {last m n u v : Machine P} {a b o p s z : StrandId} {k : MemberKey} {src : StepSource} {st : Strand P}

/-! ## The cleanup a strand owes -/

/-- A cleanup step leaves its strand's frames, and the strand runs rows. -/
theorem cleaned (reach : Reaches c env (Machine.start c) u) (owes : u.cleansNext s = true)
    (step : stepBy c env u s = some v) :
    ∃ x X, u.strand? s = some x ∧ x.mode = .run ∧ v.strand? s = some X ∧ X.frames = x.frames ∧
      X.mode = .run ∧ X.id = x.id := by
  obtain ⟨n, es, raw⟩ := stepBy_next step
  obtain ⟨running, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  have eq := ReplaySteps.commitOf step raw
  unfold Machine.cleansNext at owes
  rw [look] at owes
  cases pending : x.pending with
  | nil => simp [pending] at owes
  | cons q rest =>
    have mode := StepKeeps.owesRuns reach look (by rw [pending]; exact List.cons_ne_nil _ _)
    rw [stepStrand_pending running look active room pending] at raw
    rcases ReplaySteps.pending_strands raw with ⟨pend, _, _, strands⟩ | ⟨_, _, strands⟩
    · have here : v.strand? s = some { x with steps := x.steps + 1, pending := pend ++ rest } := by
        rw [eq]
        show strandAt n.strands s = _
        rw [strands]
        exact Strands.strandAt_setL_self look rfl
      exact ⟨x, _, look, mode, here, rfl, mode, rfl⟩
    · have here : v.strand? s = some { x with
          steps := x.steps + 1, pending := rest,
          completed := x.completed || (x.frames.isEmpty && rest.isEmpty) } := by
        rw [eq]
        show strandAt n.strands s = _
        rw [strands]
        exact Strands.strandAt_setL_self look rfl
      exact ⟨x, _, look, mode, here, rfl, mode, rfl⟩

/-- Cleanup of strand `s` leaves the origin it runs in, and unless there is
none the strand is one that runs rows. -/
theorem cleanup (path : CleanupReaches c env (· = s) u v) :
    Reaches c env.unordered (Machine.start c) u → Runs c env.unordered s u v ∧
      v.originOf s = u.originOf s ∧
      (u = v ∨ (∃ x, u.strand? s = some x ∧ x.mode = .run) ∧
        ∃ x, v.strand? s = some x ∧ x.mode = .run) := by
  induction path with
  | refl u => exact fun _ => ⟨.refl u, rfl, .inl rfl⟩
  | step u v w r who owes step _ ih =>
    intro reach
    have who : r = s := who
    subst who
    obtain ⟨x, X, look, mode, look', frames, mode', id⟩ := cleaned (env := env.unordered) reach owes step
    obtain ⟨runs, origin, stands⟩ := ih (reach.tail step)
    refine ⟨.step u v w (.strand r) rfl (fun h => by cases h) step runs, ?_, .inr ⟨⟨x, look, mode⟩, ?_⟩⟩
    · rw [origin]
      simp only [Machine.originOf, look, look', Strand.origin, frames, id]
    · rcases stands with rfl | ⟨_, last⟩
      · exact ⟨X, look', mode'⟩
      · exact last

/-- Steps of one strand leave the record of every other. -/
theorem Runs.others (path : Runs c env a u v) : Reaches c env (Machine.start c) u →
    ∀ {x : StrandId} {d : Strand P}, u.strand? x = some d → x ≠ a → v.strand? x = some d := by
  induction path with
  | refl => exact fun _ _ _ look _ => look
  | step u v w src concerns _ step _ ih =>
    intro reach x d look ne
    exact ih (reach.tail step) (StrandSteps.otherKeeps reach step look (concerns ▸ ne)) ne

/-- A machine from which a step is taken has not ended. -/
theorem unended (step : stepAt c env u src = some v) : u.ended = none := by
  cases src with
  | strand s =>
    obtain ⟨_, _, raw⟩ := stepBy_next step
    exact (stepStrand_next_shape raw).1
  | host s =>
    simp only [stepAt] at step
    split at step
    · rename_i may
      simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at may
      exact may.1
    · cases step
  | terminate =>
    simp only [stepAt] at step
    split at step
    · rename_i may
      simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at may
      exact may.1
    · cases step

/-! ## The three placements -/

variable {ua va ub vb : Machine P} {sa sb : StepSource}

/-- A pair's two strands stand beside each other at `m`, where the outer
strand is there or began in the step of the member's. -/
theorem stands (state : Lineage.State c env last m)
    (look : m.strand? z = some st) (live : st.completed = false) (taken : Taken m z k)
    (below : z <+: m.originOf a) (outside : ¬ z <+: m.originOf b) (other : m.originOf b ≠ k.origin)
    (thereB : Present m b ∨ ∃ i, b = m.originOf a ++ [i]) : Beside m k.origin z a b := by
  have absent : ∀ {s}, ¬ Present m s → m.originOf s = s := by
    intro s no
    unfold Machine.originOf
    cases h : m.strand? s with
    | none => rfl
    | some r => exact absurd ⟨r, h⟩ no
  have id := foundId look
  have edge : ∃ j, z = k.origin ++ [j] := by
    obtain ⟨_, _, ⟨_, _, _, _, eq, _⟩, _⟩ := state.launch st (lookupSelf look) live k
      (by rw [id]; exact taken)
    exact ⟨_, id.symm.trans eq⟩
  have member : st.member = true := state.member look taken
  refine ⟨edge, ⟨st, look, member, live⟩, ?_, ?_, outside, other⟩
  · by_cases there : Present m a
    · obtain ⟨r, lookA⟩ := there
      have own := (state.get lookA).owner
      rw [foundId lookA] at own
      exact own.longest z ⟨st, look⟩ (by simpa only [Machine.originOf, lookA] using below)
    · rw [absent there] at below
      exact below
  · rcases thereB with there | ⟨i, eq⟩
    · exact there
    · refine Classical.byContradiction fun no => outside ?_
      rw [absent no, eq]
      exact chain below ⟨[i], rfl⟩

/-- The two labels spare each other. The outer strand's step is from `ub`,
where it runs in the origin it ran in at `m`; the member's strand takes only
its own steps from `w` to its step from `ua` to `va`. Where the outer step
tests a guard, its record is the one it had at `m`, and the storage it reads is
that of `w`, where it stands alone at the statement's object, or that of
`va`. -/
theorem placed (zone : Zone c env last m p z sa.concerns sb.concerns k) (facts : Facts (P := P) Q c env J T)
    (handles : ∀ u : Machine P, Reaches c env (Machine.start c) u → StoredHandlesLive u)
    (running : last.ended = none) (strandA : sa ≠ .terminate) (strandB : sb ≠ .terminate) {w : Machine P}
    (toW : Reaches c env m w) (path : Runs c env sa.concerns w ua) (stepA : stepAt c env ua sa = some va)
    (tail : Reaches c env va last) (toB : Reaches c env m ub) (stepB : stepAt c env ub sb = some vb)
    (restB : Reaches c env ub last) (origin : ub.originOf sb.concerns = m.originOf sb.concerns)
    (alive : ∀ x, x ≠ sa.concerns → x ≠ sb.concerns → Active m x → Active ub x)
    (guarded : ∀ g, sb = .strand sb.concerns → ub.guardReads sb.concerns = some g →
      ub.strand? sb.concerns = m.strand? sb.concerns ∧ Guarded w sb.concerns g.object ∧
        ((w.store = ub.store ∧ Reaches c env ub w) ∨ ub = va)) :
    (drainedLabelOf ub vb sb).beforeEnd.Spares (drainedLabelOf ua va sa).toStepLabel ∧
      (drainedLabelOf ua va sa).Spares (drainedLabelOf ub vb sb).toStepLabel := by
  have toA := append toW path.reaches
  have reachA := append zone.reach toA
  have reachB := append zone.reach toB
  have restA : Reaches c env ua last := .step _ _ _ _ stepA tail
  have stateA := zone.state toA restA
  obtain ⟨t, look⟩ := stepsThere reachA stepA strandA
  have beside := zone.beside
  obtain ⟨j, zeq⟩ := beside.edge
  have na := names facts strandA reachA (openOfReaches restA running) stepA
  have nb := names facts strandB reachB (openOfReaches restB running) stepB
  have belowO : z <+: ua.originOf sa.concerns := chain beside.below (originUnder stateA look)
  obtain ⟨r, there⟩ := stepsThere reachB stepB strandB
  have owner := originUnder (zone.state toB restB) there
  obtain ⟨V, den, atLast⟩ := facts last (append zone.reach zone.rest)
  have accesses : ∀ e ∈ stepEvents ua va, ∀ acc act name, e.kind = .access acc →
      acc.place.root = .binding act name → Edge ub (ub.originOf sb.concerns) act.1 → False := by
    intro e he acc act name kind root edge
    obtain ⟨i, near⟩ := na.near he (act := act) (name := name) (by
      show Event.names e _
      unfold Event.names
      rw [kind]
      exact root)
    have made : e.strand = sa.concerns := by
      rcases StepEvents.source stepA he with ⟨eq, _⟩ | ⟨_, _, other⟩
      · exact eq
      · rw [kind] at other
        cases other
    have here : e ∈ last.trace.toList :=
      (prefix_of_reaches (reachA.tail stepA) tail).subset (List.mem_of_mem_drop he)
    refine beside.reaches (zone.state (.refl _) zone.rest) (fun _ h => zone.contexts h)
      (append zone.reach zone.rest) atLast.faithful.stayLocal atLast.values zone.free here made kind root near
      (chain belowO ⟨[i], rfl⟩) ?_
    rw [origin] at edge
    rcases edge with same | ⟨⟨i, eq⟩, dead⟩
    · exact .inl same
    · refine .inr ⟨⟨i, eq⟩, fun active => dead (alive _ ?_ ?_ active)⟩
      · intro same
        exact beside.apart (x := act.1) (i := i) (by rw [eq]; exact self _)
          (by rw [same]; exact beside.below)
      · intro same
        have le := lengthLe owner
        have len := congrArg List.length (same.symm.trans eq)
        rw [origin] at le
        simp only [List.length_append, List.length_singleton] at len
        omega
  have both : ∀ g, (stepLabelOf ub vb sb).guard = some g →
      (∀ e ∈ stepEvents ua va, g.Keeps e) ∧ ∀ d ∈ g.reads, Local (ub.originOf sb.concerns) d.place := by
    intro g guard
    cases sb with
    | strand s =>
      obtain ⟨record, stand, link⟩ := guarded g rfl guard
      exact zone.keeps facts handles running toW path stepA rfl strandA tail stepB guard toB restB record
        stand link
    | host s => cases guard
    | terminate => cases guard
  subst zeq
  exact spares na nb strandA stepA look (stateA.get look)
    (memberBelow stateA (zone.takenAt toA restA) look beside.below) beside.below belowO
    (by rw [origin]; exact beside.outside)
    (by rw [origin]; exact beside.other) owner accesses (fun g h => (both g h).2)
    (fun g h => (both g h).1)

end MemberSpares

open MemberSpares Lineage in
theorem memberStepsSpare : MemberStepsSpare := by
  intro C P Q _ c env J T m a b faithful owned pair
  have within : env.unordered.Within env := by
    obtain ⟨⟨_, _, here⟩, _⟩ := faithful env (Machine.start c) (.refl env) (.refl _)
    exact Env.Within.unordered here.inexhaustible
  have facts : Facts (P := P) Q c env.unordered J T := fun u reach => (faithful _ u within reach).1
  have handles : ∀ u : Machine P, Reaches c env.unordered (Machine.start c) u → StoredHandlesLive u :=
    fun u reach => (owned _ u within reach).owed.live
  obtain ⟨reach, live, ⟨z, k, t, recorded, chosen, look, active, below, outside, other⟩, placed'⟩ := pair
  have taken : Taken m z k := ⟨recorded, chosen⟩
  -- the member's step ends no execution
  have goesOn : ∀ {u v : Machine P}, Reaches c env.unordered m u → Taken u z k → u.ended = none →
      z <+: a.source.concerns → TakesStep c env u v a → v.ended = none := by
    intro u v path takenU running belowA takes
    cases ended : v.ended with
    | none => rfl
    | some w =>
      exfalso
      have pre := append reach path
      have state := stateOf facts pre running
      obtain ⟨r, there⟩ := stepsThere pre takes.step takes.strand
      have member := memberBelow state takenU there belowA
      obtain ⟨e, he, ends⟩ := StepKeeps.endingEvent pre takes.step running
        (by rw [ended]; exact Option.some_ne_none w)
      have fits := StepEvents.fitting takes.strand takes.step there he
      obtain ⟨j, eq⟩ : ∃ j, z = k.origin ++ [j] := by
        obtain ⟨_, _, ⟨_, _, _, _, eq, _⟩, _⟩ := (stateOf facts reach live).launch t (lookupSelf look) active k
          (by rw [foundId look]; exact taken)
        exact ⟨_, (foundId look).symm.trans eq⟩
      cases kind : e.kind with
      | ended =>
        rw [kind] at fits
        rcases fits with root | context
        · have := lengthLe (root ▸ belowA)
          simp [eq] at this
        · rw [member] at context
          cases context
      | hostTermination w =>
        rw [kind] at fits
        cases fits
      | _ => simp [Event.ending, kind] at ends
  -- the premises of a stretch that ends at `last`
  have zoneOf : ∀ {last : Machine P}, Reaches c env.unordered m last → last.ended = none →
      Beside m k.origin z a.source.concerns b.source.concerns → ¬ Waits m b.source.concerns z →
      Zone c env.unordered last m k.origin z a.source.concerns b.source.concerns k := by
    intro last path running beside free
    obtain ⟨_, _, here⟩ := facts last (append reach path)
    exact ⟨preserves facts (append reach path) running, Ordinary.advances here running, here.faithful.counted,
      reach, path, beside, taken, free⟩
  have start := stateOf facts reach live
  have standing := stands start look active taken below outside other
  -- a strand that steps at `m` waits for nothing
  have moves : ∀ {l : DrainedLabel} {v : Machine P}, TakesStep c env m v l → ¬ Waits m l.source.concerns z := by
    rintro l v takes ⟨r, js, cells, next, w, there, pending, mode, child, running, _⟩
    have none := stuck facts takes.strand reach live there pending mode child running
    rw [takes.step] at none
    cases none
  have testedAt : ∀ {u v : Machine P} {g : GuardReads}, TakesStep c env u v b →
      b.source = .strand b.source.concerns → u.guardReads b.source.concerns = some g →
      ∃ st h seen next t, Tested u v b.source.concerns g st h seen next t := by
    intro u v g takes eq guard
    have step := takes.step
    rw [eq] at step
    exact tested step guard
  rcases placed' with ⟨va, vb, ta, tb⟩ | ⟨va, n, vb, ta, clean, tb⟩ | ⟨vb, n, va, tb, clean, ta⟩
  · -- both from `m`
    have beside := standing (.inl (stepsThere reach tb.step tb.strand))
    have running := goesOn (.refl m) taken live beside.below ta
    have path : Reaches c env.unordered m va := .step _ _ _ _ ta.step (.refl _)
    have zone := zoneOf path running beside (moves tb)
    rw [ta.label, tb.label]
    refine placed zone facts handles running ta.strand tb.strand (.refl m) (.refl m) ta.step (.refl _) (.refl m)
      tb.step path rfl (fun _ _ _ h => h) ?_
    intro g eq guard
    obtain ⟨st, h, seen, next, t, test⟩ := testedAt tb eq guard
    exact ⟨rfl, ⟨⟨st, test.look, test.live, .inr (by simp [test.mode, Mode.begun])⟩, test.alone⟩,
      .inl ⟨rfl, .refl m⟩⟩
  · -- the outer step after the member's
    have reachV := reach.tail ta.step
    obtain ⟨runs, origin, clear⟩ := cleanup clean reachV
    have reachN := append reachV runs.reaches
    have thereV : Present va b.source.concerns := by
      rcases clear with rfl | ⟨⟨r, h, _⟩, _⟩
      · exact stepsThere reachV tb.step tb.strand
      · exact ⟨r, h⟩
    have beside := standing (wasThere reach ta.step ta.strand thereV)
    have running := goesOn (.refl m) taken live beside.below ta
    have path : Reaches c env.unordered m n := .step _ _ _ _ ta.step runs.reaches
    have ends := unended tb.step
    obtain ⟨r, there⟩ := beside.there
    have ne : b.source.concerns ≠ a.source.concerns := by
      intro same
      exact beside.outside (chain (by rw [same]; exact beside.below) (originUnder start there))
    have kept := StrandSteps.otherKeeps reach ta.step there ne
    have alive : ∀ x, x ≠ a.source.concerns → x ≠ b.source.concerns → Active m x → Active n x := by
      rintro x notA notB ⟨d, h, going⟩
      have next := StrandSteps.otherKeeps reach ta.step h notA
      exact ⟨d, runs.others reachV next notB, going⟩
    have free : ¬ Waits m b.source.concerns z := by
      rintro ⟨d, js, cells, next, w, h, pending, mode, child, going, sub⟩
      obtain rfl : r = d := Option.some.inj (there.symm.trans h)
      obtain ⟨_, i, eq⟩ := ((start.get there).joining _ _ _ mode).1 w child
      have home : m.originOf b.source.concerns = r.origin := by simp only [Machine.originOf, there]
      have notA : w ≠ a.source.concerns := by
        intro same
        exact beside.apart (x := w) (i := i) (by rw [home, eq]; exact self _)
          (by rw [same]; exact beside.below)
      have active' : Active va w := by
        obtain ⟨d, h, going⟩ := going
        exact ⟨d, StrandSteps.otherKeeps reach ta.step h notA, going⟩
      rcases clear with rfl | ⟨⟨d, h, runs⟩, _⟩
      · have none := stuck facts tb.strand reachV running kept pending mode child active'
        rw [tb.step] at none
        cases none
      · obtain rfl : r = d := Option.some.inj (kept.symm.trans h)
        rw [mode] at runs
        cases runs
    have zone := zoneOf path ends beside free
    rw [ta.label, tb.label]
    refine placed zone facts handles ends ta.strand tb.strand (.refl m) (.refl m) ta.step runs.reaches path tb.step
      (.refl n) ?_ alive ?_
    · rw [origin]
      simp only [Machine.originOf, kept, there]
    · intro g eq guard
      obtain ⟨st, h, seen, next, t, test⟩ := testedAt tb eq guard
      rcases clear with rfl | ⟨_, ⟨d, h, runs⟩⟩
      · exact ⟨kept.trans there.symm, zone.back (.refl m) ta.step (.refl _) rfl ta.strand ⟨r, there⟩
          ⟨⟨st, test.look, test.live, .inr (by simp [test.mode, Mode.begun])⟩, test.alone⟩, .inr rfl⟩
      · obtain rfl : st = d := Option.some.inj (test.look.symm.trans h)
        have := test.mode
        rw [runs] at this
        cases this
  · -- the member's step after the outer one
    have reachV := reach.tail tb.step
    obtain ⟨runs, _, _⟩ := cleanup clean reachV
    have reachN := append reachV runs.reaches
    have beside := standing (.inl (stepsThere reach tb.step tb.strand))
    have first : Reaches c env.unordered m vb := .step _ _ _ _ tb.step (.refl _)
    have toN : Reaches c env.unordered m n := .step _ _ _ _ tb.step runs.reaches
    have ends := unended ta.step
    have takenN : Taken n z k :=
      ⟨((preserves facts reachN ends).interval reach
        ((preserves facts reachN ends).state ⟨reach, toN⟩) toN (.refl _)).2.records _ recorded, chosen⟩
    have running := goesOn toN takenN ends beside.below ta
    have path : Reaches c env.unordered m va := toN.tail ta.step
    have zone := zoneOf path running beside (moves tb)
    rw [ta.label, tb.label]
    refine placed zone facts handles running ta.strand tb.strand first runs ta.step (.refl _) (.refl m) tb.step path
      rfl (fun _ _ _ h => h) ?_
    intro g eq guard
    obtain ⟨st, h, seen, next, t, test⟩ := testedAt tb eq guard
    obtain ⟨X, strands, id, going, holds⟩ := test.after
    have here : vb.strand? b.source.concerns = some X := by
      show Strands.strandAt vb.strands _ = _
      rw [strands]
      exact Strands.strandAt_setL_self test.look ((foundId test.look).trans id.symm)
    refine ⟨rfl, ⟨⟨X, here, going, holds⟩, ?_⟩, .inl ⟨test.store, first⟩⟩
    intro r hr owns
    rw [strands] at hr
    obtain ⟨y, old, eq⟩ := List.mem_map.mp hr
    have eq : (if (y.id == X.id) = true then X else y) = r := eq
    by_cases same : (y.id == X.id) = true
    · rw [ite_eq_left same] at eq
      exact eq ▸ id
    · rw [ite_eq_right same] at eq
      subst eq
      exact test.alone y old owns

end Kernel
