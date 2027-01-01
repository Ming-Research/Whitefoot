module

public import Whitefoot.CallProof.PrefixRoom
public import Whitefoot.ConcurrencyLemmas

/-! # Comparing a member before a step with the original exhaustion policy

Only the comparison runs with exhaustion removed. Its views and denotations
are the original ones, including the choice of a launch. -/

@[expose] public section

namespace Kernel.PrefixRoom

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {a b m : Machine P}
  {J : Judges Q} {V : Views Q} {den : Denotes Q} {D : CellDomain}

structure Cut (env : Env) (m : Machine P) : Prop where
  running : m.ended = none
  bound : Room env m

theorem Cut.passed (cut : Cut env m) (path : PassesThrough c env.noExhaustion m a) :
    PassesThrough c env m a ∧ Cut env a := by
  obtain ⟨here, after⟩ := restrict path.1 path.2 cut.running cut.bound
  have going : a.ended = none := by
    cases after with
    | refl => exact cut.running
    | step _ _ _ _ edge _ => exact live edge
  exact ⟨⟨(restrict (.refl _) path.1 going here).2, after⟩, going, here⟩

theorem Cut.edge (cut : Cut env m) {src : StepSource}
    (reach : Reaches c env.noExhaustion (Machine.start c) a)
    (step : stepAt c env.noExhaustion a src = some b) (rest : Reaches c env.noExhaustion b m) :
    Reaches c env (Machine.start c) a ∧ stepAt c env a src = some b ∧ Reaches c env b m := by
  obtain ⟨pa, here⟩ := cut.passed (a := a) ⟨reach, .step _ _ _ _ step rest⟩
  have after := (cut.passed (a := b) ⟨reach.tail step, rest⟩).1.2
  rw [stepAt_noExhaustion c env a src (here.bound.clear reach)] at step
  exact ⟨pa.1, step, after⟩

theorem Cut.taken (cut : Cut env m) {s : StrandId} (move : StepTaken c env.noExhaustion m a s) :
    StepTaken c env m a s := by
  obtain ⟨reach, b, step, rest⟩ := move
  obtain ⟨r, e, p⟩ := cut.edge (src := .strand s) reach step rest
  exact ⟨r, b, e, p⟩

theorem Cut.birth (cut : Cut env m) {y : StrandId} {k : MemberKey}
    (birth : MemberStart c env.noExhaustion m y k a) : MemberStart c env m y k a := by
  obtain ⟨u, s, reach, step, rest, more⟩ := birth
  obtain ⟨r, e, p⟩ := cut.edge (src := .strand s) reach step rest
  exact ⟨u, s, r, e, p, more⟩

theorem Cut.site (cut : Cut env m) {s : MemberSite P} (site : s.Occurs c env.noExhaustion m) :
    s.Occurs c env m ∧ Cut env s.before := by
  obtain ⟨reach, look, run, pending, frames, row, taken, step, rest⟩ := site
  obtain ⟨r, e, p⟩ := cut.edge (src := .strand s.starter.id) reach step rest
  exact ⟨⟨r, look, run, pending, frames, row, taken, e, p⟩, live e, room r e⟩

private theorem sources {st : Strand P} {f : Frame P} {es : List RowEvent} {ctl : Control P}
    (h : RowSources env m st f es ctl) : RowSources env.noExhaustion m st f es ctl := by
  have eq : ctl.receivesValue env.noExhaustion m f.origin = ctl.receivesValue env m f.origin := by
    cases ctl <;> rfl
  exact ⟨eq.trans h.1, h.2⟩

theorem Cut.rows (cut : Cut env m) (rows : RowsStayLocalIn c env m) : RowsStayLocalIn c env.noExhaustion m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u st f fs store es ctl step mem mode empty top row
    exact sources (rows.1 u st f fs store es ctl (cut.taken step) mem mode empty top row)
  · intro u v st k d ws next reach step rest
    obtain ⟨r, e, p⟩ := cut.edge reach step rest
    exact rows.2.1 u v st k d ws next r e p
  · intro u st f fs o h seen next p step
    exact rows.2.2.1 u st f fs o h seen next p (cut.taken step)
  · intro u st f fs o h seen next b reads path mem mode top len test
    obtain ⟨handle, local_⟩ := rows.2.2.2 u st f fs o h seen next b reads (cut.passed path).1 mem mode top len test
    exact ⟨fun step => handle (cut.taken step), local_⟩

theorem Cut.faithful (cut : Cut env m) (h : StepsFaithful c env J V den m) :
    StepsFaithful c env.noExhaustion J V den m where
  covered := h.covered
  positions := h.positions
  sites := ⟨fun u st f fs store es entries cells next path =>
      h.sites.1 u st f fs store es entries cells next (cut.passed path).1,
    fun u st f fs store es ctl y k path => h.sites.2.1 u st f fs store es ctl y k (cut.passed path).1,
    fun u path => h.sites.2.2 u (cut.passed path).1⟩
  stayLocal := cut.rows h.stayLocal
  layered := by
    apply RowsKeptBy.mono (kept := FrozenBorrow.Order.Supported c env V den m)
    · rintro u actor o ⟨ls, held, layers⟩
      exact ⟨ls, held, fun l mem base b y z k key site =>
        layers l mem base b y z k key (cut.site site).1⟩
    exact ⟨fun u st f fs store es ctl step =>
      h.layered.1 u st f fs store es ctl (cut.taken step),
      fun u st f fs o hd seen next test reads step =>
        h.layered.2 u st f fs o hd seen next test reads (cut.taken step)⟩
  counted u path := h.counted u (cut.passed path).1
  firstFrame u st f fs store es ctl y k path := h.firstFrame u st f fs store es ctl y k (cut.passed path).1
  names u y step := h.names u y (cut.taken step)

/-- The fields available from the original prefix suffice. In particular
the duties at a birth still quantify over all isolated continuations. -/
theorem Cut.facts (cut : Cut env m) (reach : Reaches c env (Machine.start c) m)
    (separation : SeparationSound J V den) (permitted : PermittedChoice J V env) (values : StartArgsAreValues c)
    (faithful : StepsFaithful c env J V den m)
    (obligations : ObligationsSound c J V den env m) (lawful : CellsLawfulIn c D env m)
    (sites : ∀ s : MemberSite P, s.Occurs c env m → s.Targets c env V den D ∧ s.Contributions c env D)
    (resources : ∀ n, PassesThrough c env m n → ∀ st ∈ n.strands, st.member = true → MemberResources n st)
    (soloHandles : ∀ y k start, MemberStart c env m y k start →
      ∀ n, StepsAlone c env.solo y (fun _ => True) start n → StoredHandlesLive n ∧ HandlesCountedIn n) :
    MemberFacts c env.noExhaustion J V den D m where
  separation := separation
  permitted := permitted
  values := values
  inexhaustible := fun _ _ => rfl
  reached := reaches_noExhaustion reach
  faithful := cut.faithful faithful
  obligations := by
    intro y k start birth proved n path
    obtain ⟨safe, rows, apart, cover, layers⟩ := obligations y k start (cut.birth birth) proved n path
    refine ⟨safe, ?_, apart, cover, ?_⟩
    · intro st f fs store es ctl look mode pending top row
      obtain ⟨waits, source, others⟩ := rows st f fs store es ctl look mode pending top row
      exact ⟨waits, sources source, others⟩
    intro st f fs store es ctl look mode pending top row
    refine (layers st f fs store es ctl look mode pending top row).mono ?_
    rintro o ⟨ls, held, routes⟩
    refine ⟨ls, held, fun l mem base => ?_⟩
    have old := routes l mem base
    refine ⟨old.localRoot, old.ordinary, old.held, ?_⟩
    intro b z w left right site prior
    obtain ⟨_, s, reach, step, rest, _⟩ := birth
    have here := (cut.passed (a := start) ⟨reach.tail (s := .strand s) step, rest⟩).2
    have original := (cut.site site).1
    obtain ⟨pre, _, _, _, _, _, _, edge, _⟩ := site
    exact old.layer b z w left right original
      (restrict (pre.tail (s := .strand b.starter.id) edge) prior here.running here.bound).2
  lawful := by
    intro u st f fs store es entries cells next x path mem mode pending top row part
    obtain ⟨law, holds, joins⟩ := lawful u st f fs store es entries cells next x
      (cut.passed path).1 mem mode pending top row part
    exact ⟨law, holds, fun n t ids pre => joins n t ids (cut.passed pre).1⟩
  sites s occurred := sites s (cut.site occurred).1
  resources n path := resources n (cut.passed path).1
  soloHandles y k start birth := soloHandles y k start (cut.birth birth)

variable {y : StrandId} {k : MemberKey} {st : Strand P}

theorem Cut.position (cut : Cut env m) (pos : MemberPosition c env.noExhaustion m y k st a b) :
    MemberPosition c env m y k st a b := by
  obtain ⟨birth, path, look, id, counts, t, top, ctrl, agrees⟩ := pos
  have original := cut.birth birth
  obtain ⟨u, s, reach, step, _, _⟩ := birth
  have began := reach.tail (s := .strand s) step
  refine ⟨original, path, look, id, counts,
    t, top, ctrl, ?_⟩
  intro p kept outside
  apply agrees p kept
  intro i j src pre edge rest other
  obtain ⟨_, e, after⟩ := cut.edge (began.trans pre) edge rest
  have here := (cut.passed (a := i) ⟨began.trans pre, .step _ _ _ _ edge rest⟩).2
  exact outside i j src (restrict began pre here.running here.bound).2 e after other

/-- Apply the comparison at a strict predecessor only. The waiting
parent's paused position is transferred at its own earlier launch. -/
theorem Cut.compare (cut : Cut env m) (compare : MemberPrefixesMatch)
    (facts : MemberFacts c env.noExhaustion J V den D m)
    (member : (y, k) ∈ m.members) (taken : k.taken = true) (look : m.strand? y = some st)
    (active : st.completed = false) : MemberComparison c env m y k st := by
  rcases compare C P Q c env.noExhaustion J V den D m facts y k st member taken cut.running look active with
    ⟨start, n, pos⟩ | ⟨site, ids, n, wait⟩
  · exact .inl ⟨start, n, cut.position pos⟩
  obtain ⟨launch, before⟩ := cut.site wait.launch
  obtain ⟨start, paused⟩ := wait.paused
  refine .inr ⟨site, ids, n, launch, ⟨start, before.position paused⟩, wait.current, wait.waiting,
    wait.pending, wait.same, ?_⟩
  intro z mem
  obtain ⟨child, key, here, listed, fresh, completed⟩ := wait.children z mem
  refine ⟨child, key, here, listed, fresh, ?_⟩
  intro done
  obtain ⟨u, pos⟩ := completed done
  exact ⟨u, cut.position pos⟩

#print axioms Cut.facts
#print axioms Cut.compare

end Kernel.PrefixRoom
