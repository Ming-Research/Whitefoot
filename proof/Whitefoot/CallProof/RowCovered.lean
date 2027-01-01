module

public import Whitefoot.CallProof.RowNodes
public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.StepCongr

/-!
# Nodes, rows and returned member bindings [EFF-2, EFF-5]

`Reading.base` gives an ordinary access at a place its own activation was passed a path
of the node that made it, and so an entry of the row of the activation's
function. What made it is one of a few steps (`cause`): the step of a running
frame (`RowPremises.node_here`), the effect of a guarded statement, whose reads
lie under a path of the statement's node, what a join combines, which the row covers
(`JoinCoveredByRowAt`), or the write of a call's result, of a
host's outcome or of a joined context's result where an earlier control of the
activation named (`Reading.named_node`). `Reading.rise` follows it to each
activation it was made for. For a binding returned by a member,
`PassedHandBack.atLayer` identifies the same launch at each relevant
layer in `rowCoveredFromStart` and `nodesCoverAccesses`.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

open Joins RowComparison StrandLocal

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env} {ms : Nat → Machine P} {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}

/-! ## The access's own activation -/

/-- A path of the node that a frame of the activation executes covers the access:
the two claims. -/
theorem Reading.at_node (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g fr : Frame P} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act) (lt : j < p)
    (from_ : BegunFrom c env ms p fr.act x) (passed : PassedTo c env r ms p fr.act t a.place) {q e : Nat} (le : q ≤ e)
    (upto : e ≤ t) {s₁ : StrandId} {st : Strand P} (run : RunningFrame c env (ms q) s₁ st fr) {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} (at_ : AtNode prog r fr.point fn i f b)
    (executing : Executing c env ms p fr.act q s₁ st fr t s x)
    (when : e = q ∨ e = t ∧ x = fr.act ∧ ∃ st' o h seen next, (ms t).strand? s = some st' ∧
      st'.mode = .atomic o h seen next)
    (has : (ms e).hasFrame fr.act) (h : NodePath prog r (ms q) fr (ms e).store fn i b a.writes a.place) :
    Claim prog c r env ms t n j fr.act a.writes a.place ∧ NodeClaim prog c r env ms p t s x j fr.act a.writes a.place := by
  have R := F.all
  have tp := F.lt
  obtain ⟨bound, X, mem, ⟨y, root⟩, write, cov⟩ := h
  refine ⟨F.from_contributed begins lt from_ passed le upto run at_ bound mem write root (covers_same (fun R' => ?_) cov),
    .inr (.inr ⟨q, s₁, st, fr, fr.act, fn, i, f, b, run, .self, .self, at_, executing, X, mem, ⟨y, root⟩, write, e, when, cov⟩)⟩
  exact (root_store_same root (R.same_entry (by omega) (by omega) (running_has run) has y) R').symm

/-- As `at_node`, for a place that an earlier control of the activation named. -/
theorem Reading.named_node (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g : Frame P} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) x) (lt : j < p) (no : ¬ SuppliedRun r ms p x)
    (passed : PassedTo c env r ms p x t a.place) (idle : ∀ st' fr', ¬ RunningFrame c env (ms t) s st' fr') {d : Place}
    (h : NamedAt Control.callWrites c env ms t x d) (here : a.place = d) :
    Claim prog c r env ms t n j x a.writes a.place ∧ NodeClaim prog c r env ms p t s x j x a.writes a.place := by
  have R := F.all
  have tp := F.lt
  obtain ⟨q, s₁, st, fr, ctl, less, _, row, rfl, z, mem, rfl⟩ := h
  rcases at_row R.run R.laid R.paths (by omega) row.1 no with ⟨fn, i, f, b, at_, _⟩ | last
  · exact F.at_node begins lt .self passed (Nat.le_refl q) (Nat.le_of_lt less) row.1 at_ (.inr ⟨less, .inr ⟨rfl, idle⟩⟩)
      (.inl rfl) (running_has row.1)
      (R.node_writes (by omega) (Nat.le_of_lt less) row at_ mem (by rw [here]; exact ov_covers_refl _) passed _)
  · obtain ⟨_, _, _, ran⟩ := row
    obtain ⟨_, rfl⟩ := last _ _ _ ran
    cases mem

/-- What the join of a member that runs statements of `A` itself combines lies
under an entry of the row of `A`: the two claims. -/
theorem Reading.at_join (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P} {g : Frame P}
    {A : ActId} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A) (lt : j < p) (no : ¬ SuppliedRun r ms p A)
    (function : FunctionAt c env ms p A) (from_ : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    (red : JoinReduces (ms t) s a.place) (within : RunsWithin c env prog r ms p A x) (now : (ms t).hasFrame A) :
    Claim prog c r env ms t n j A a.writes a.place ∧ NodeClaim prog c r env ms p t s x j A a.writes a.place := by
  have R := F.all
  have tp := F.lt
  refine ⟨?_, .inr (.inl ⟨red, within.runsFor⟩)⟩
  obtain ⟨y, look, act⟩ := F.made.actor
  obtain ⟨q, s₁, st, fr, fn, i, _, b, leq, run, rfl, at_, e, he, wr, cov⟩ :=
    R.joins t tp s y x A a.place look act red within function no passed
  have cov := covers_less (w := a.writes) (fun _ => rfl) (ov_covers_refl _) cov
  have cov := covers_same (E := rootStore (ms q).store (ms t).store fr.act ⟨.refParam e.root, e.steps⟩) (fun R' => (root_store_same rfl
    (R.same_entry (by omega) (by omega) (running_has run) now e.root) R').symm) cov
  exact F.settled begins lt from_ passed (t₁ := t) (n₁ := 0) (.inr ⟨rfl, Nat.zero_le _⟩) leq (.inl ⟨rfl, rfl⟩) run at_
    he (fun _ => wr rfl) true cov

/-- The access is a read of the test with which the frame of `x` that began an
atomic statement takes it to effect in this step. -/
def GuardRead (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop :=
  ∃ y f rest o h seen next reads, (ms t).strand? s = some y ∧ stepBy c env (ms t) s = some (ms (t + 1)) ∧
    y.pending = [] ∧ y.mode = .atomic o h seen next ∧ h.words[seen.length]? = none ∧ y.frames = f :: rest ∧ f.act = x ∧
    evalTest (h.held o) (h.test (seen.map (·.1))) (ms t).store [] = .ok (true, reads) ∧ a ∈ reads

/-- Sources available before the row induction excludes earlier writes.
The last two sources are a reduction and a guard in a suspended frame. -/
def BaseCause (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (ms : Nat → Machine P) (t n j : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop :=
  ((∃ z fr fn i f b, RunningFrame c env (ms t) s z fr ∧ fr.act = x ∧
    stepBy c env (ms t) s = some (ms (t + 1)) ∧ AtNode prog r fr.point fn i f b) ∨
   PassedHandBack c r env ms t n s x a) ∨
  (InResult (ms (j + 1)) x a.place ∧ Leaves c env ms t n x) ∨
  ((∀ z fr, ¬ RunningFrame c env (ms t) s z fr) ∧ NamedAt Control.callWrites c env ms t x a.place) ∨
  (JoinReduces (ms t) s a.place ∧ (ms t).hasFrame x) ∨ GuardRead c env ms t s x a

theorem CausePremises.base_cause (R : CausePremises prog c r env ms p)
    (tp : t < p) (event : MadeAt ms t n s x a) (program : ¬ OwnRelease (ms t) s a)
    {j : Nat} {s₀ : StrandId} {st₀ : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) x) (lt : j < p) (no : ¬ SuppliedRun r ms p x)
    (passed : PassedTo c env r ms p x t a.place) :
    BaseCause prog c r env ms t n j s x a := by
  have le : t ≤ p := Nat.le_of_lt tp
  have reach := R.run.started le
  obtain ⟨src, step⟩ := R.run.2 t tp
  obtain ⟨con, live, y, look, why⟩ := cause reach step event.listed
  obtain ⟨y', look', act⟩ := event.actor
  obtain rfl : y = y' := Option.some.inj (look.symm.trans look')
  have hy : y ∈ (ms t).strands := List.mem_of_find?_eq_some look
  have held := kept R.run t le y hy
  have after : j < t := begun_later R.run begins lt .self le (actor_allocated reach hy act)
  have wait := HostWaits.waits_reaches reach y hy
  have headed : ∀ {f : Frame P} {rest : List (Frame P)}, y.pending = [] → y.frames = f :: rest → f.act = x :=
    fun owes frames => Option.some.inj ((actor_head owes frames).symm.trans act)
  have idle : y.mode ≠ .run → ∀ st' fr', ¬ RunningFrame c env (ms t) s st' fr' := fun blocked st' fr' run => by
    obtain ⟨_, _, look', _, mode, _⟩ := run
    obtain rfl := Option.some.inj (look.symm.trans look')
    exact blocked mode
  -- The step of a frame at a node.
  have own : ∀ {f : Frame P} {fn : String} {i : Nat} {f' : Fn T K} {b : BodyView T}, f.act = x →
      RunningFrame c env (ms t) s y f → AtNode prog r f.point fn i f' b →
      BaseCause prog c r env ms t n j s x a := by
    intro f fn i f' b same run at_
    exact .inl (.inl ⟨y, f, fn, i, f', b, run, same,
      by_strand step con live look (by rw [run.2.2.2.2.1]; exact fun h => h), at_⟩)
  cases why with
  | @row f fs store evs ctl ran stamped =>
    obtain ⟨physical, here, recorded⟩ := Option.map_eq_some_iff.mp stamped
    have same := headed ran.owes ran.frames
    have row : RowAt c env (ms t) s y f ctl := con ▸ ran_row reach step (con.symm ▸ look) ran
    rcases at_row R.run R.laid R.paths le row.1 (same ▸ no) with ⟨_, _, _, _, at_, _⟩ | last
    · exact own same row.1 at_
    · obtain ⟨⟨name, owner, names, marked, shape, trace⟩, _⟩ := last _ _ _ ran.row
      subst same
      obtain ⟨now, hnow, put⟩ := passed_return (p := p) (r := r) row.1 shape trace here
        (by rw [← recorded] at passed; exact passed)
      -- A binding handed back is written, and only a consumption is deferred.
      have plain : ∀ w : WindowStamp, w.access physical = physical := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, written, _⟩ := put
        subst written
        exact fun _ => rfl
      have same : physical = a := (plain _).symm.trans recorded
      rw [same] at here
      have cut : HandBackAt c r env ms t n s y f name owner names store evs a now :=
        ⟨row.1, marked, shape, trace, here, hnow⟩
      exact .inl (.inr ((R.sources t tp).passed cut passed))
  | @control f fs store evs ctl ran made since =>
    have same := headed ran.owes ran.frames
    have row : RowAt c env (ms t) s y f ctl := con ▸ ran_row reach step (con.symm ▸ look) ran
    rcases at_row R.run R.laid R.paths le row.1 (same ▸ no) with ⟨_, _, _, _, at_, _⟩ | last
    · exact own same row.1 at_
    subst same
    obtain ⟨_, rfl⟩ := last _ _ _ ran.row
    cases made with
    | named q mem adm => rcases mem with mem | mem <;> cases mem
    | closed q mem adm => cases mem
    | returned q mem vs ret adm =>
      have res : InResult (ms (j + 1)) f.act (y.reached q) :=
        ⟨_, held.dests f (by rw [ran.frames]; exact List.mem_cons_self) q mem j s₀ st₀ g after begins, ov_covers_refl _⟩
      cases ret
      have mine := by_strand step con live look (by rw [ran.mode]; exact fun h => h)
      exact .inr (.inl ⟨res, .returned row.1 mine ran.row (.inr ⟨rfl, since⟩)⟩)
    | discarded vs ret => exact (passed.not_own rfl .self).elim
    | created kind walk v dest next is => cases is
  | late made =>
    cases made with
    | release owes =>
      rcases held.owed _ (by rw [owes]; exact List.mem_cons_self) with whole | ⟨b, act', named | rfl⟩
      · exact (program ⟨rfl, whole, y, look, by rw [owes]; exact List.cons_ne_nil _ _⟩).elim
      · obtain rfl : x = b := Option.some.inj (act.symm.trans act')
        exact (R.own_earlier tp no named passed).elim
      · obtain rfl : x = b := Option.some.inj (act.symm.trans act')
        exact (passed.not_own rfl .self).elim
    | emptied owes found =>
      exact (program ⟨rfl, ⟨_, _, rfl, ended_soon reach hy owes⟩, y, look, by rw [owes]; exact List.cons_ne_nil _ _⟩).elim
    | given owes =>
      obtain ⟨b, act', named⟩ := held.owed _ (by rw [owes]; exact List.mem_cons_self)
      obtain rfl : x = b := Option.some.inj (act.symm.trans act')
      exact (R.own_earlier tp no named passed).elim
    | copied b i _ owes mode _ _ => exact (passed.1 ⟨b, i, rfl⟩).elim
    | reduced owes mode mem here _ =>
      obtain ⟨f, rest, frames, is⟩ := actor_frame owes act
      have red : JoinReduces (ms t) s a.place := ⟨y, _, _, _, look, owes, mode, _, mem, here⟩
      exact .inr (.inr (.inr (.inl ⟨red, ⟨y, hy, f, by rw [frames]; exact List.mem_cons_self, is⟩⟩)))
    | joined owes mode mem there to _ =>
      obtain ⟨f, rest, frames, each⟩ := held.joins _ _ _ mode
      have named := each _ mem _ (List.mem_of_find?_eq_some there) (StepCongr.found_id there) _ to
      rw [headed owes frames] at named
      exact .inr (.inr (.inl ⟨idle (by rw [mode]; exact fun h => nomatch h), named⟩))
    | word owes mode root =>
      rcases passed.kind with ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [root] at e <;> cases e
    | test owes mode all tested mem =>
      obtain ⟨f, rest, frames, is⟩ := actor_frame owes act
      have mine := by_strand step con live look (by rw [mode]; exact fun h => h)
      exact .inr (.inr (.inr (.inr ⟨y, f, rest, _, _, _, _, _, look, mine, owes, mode, all, frames, is, tested, mem⟩)))
    | resumed owes mode _ =>
      obtain ⟨f, rest, frames, each⟩ := held.hosts _ _ _ _ _ mode
      have named := each _ List.mem_cons_self
      rw [headed owes frames] at named
      exact .inr (.inr (.inl ⟨idle (by rw [mode]; exact fun h => nomatch h), named⟩))
    | produced mode mem _ =>
      have owes := wait (by rw [mode]; trivial)
      obtain ⟨f, rest, frames, each⟩ := held.hosts _ _ _ _ _ mode
      have named := each _ (List.mem_cons_of_mem _ mem)
      rw [headed owes frames] at named
      exact .inr (.inr (.inl ⟨idle (by rw [mode]; exact fun h => nomatch h), named⟩))

/-- A guard's read lies under a path of the node that its frame ran as it began
the statement, read in the store of this turn. -/
theorem RowPremises.guard_path (R : RowPremises prog c r env ms p) (tp : t < p)
    (passed : PassedTo c env r ms p x t a.place) (guard : GuardRead c env ms t s x a) :
    ∃ q z fr fn i f b, q ≤ t ∧ RunningFrame c env (ms q) s z fr ∧ fr.act = x ∧
      AtNode prog r fr.point fn i f b ∧ Executing c env ms p x q s z fr t s x ∧
      (∃ st o h seen next, (ms t).strand? s = some st ∧ st.mode = .atomic o h seen next) ∧
      (ms t).hasFrame x ∧ NodePath prog r (ms q) fr (ms t).store fn i b a.writes a.place := by
  obtain ⟨y, f, rest, _, _, _, _, _, look, mine, owes, mode, all, frames, rfl, tested, mem⟩ := guard
  have hy : y ∈ (ms t).strands := List.mem_of_find?_eq_some look
  have hh : f ∈ y.frames := by rw [frames]; exact List.mem_cons_self
  have idle : ∀ st' fr', ¬ RunningFrame c env (ms t) s st' fr' := fun st' fr' run => by
    obtain ⟨_, _, look', _, mode', _⟩ := run
    obtain rfl := Option.some.inj (look.symm.trans look')
    cases mode.symm.trans mode'
  obtain ⟨q, st, fn, i, f', b, le', run, at_, reaches⟩ := R.guards t tp s y f rest _ _ _ _ _ a look mine owes mode all
    frames tested mem (fun fn i site => passed_in passed (Nat.le_refl t) hy hh .self site (.inl rfl)) passed.1
  have reads : a.writes = false := by
    have kind := StepWalk.evalTest_reads tested (fun _ h => by cases h) a mem
    unfold Access.writes
    rw [kind]
    rfl
  rw [← reads] at reaches
  have has : (ms t).hasFrame f.act := ⟨y, hy, f, hh, rfl⟩
  refine ⟨q, st, f, fn, i, f', b, le', run, rfl, at_, ?_, ⟨y, _, _, _, _, look, mode⟩, has,
    R.node_reached (Nat.le_refl t) (by omega) tp has (.inl ⟨rfl, rfl⟩) run at_ reaches passed.unfrozen ?_⟩
  · rcases Nat.lt_or_ge q t with less | ge
    · exact .inr ⟨less, .inr ⟨rfl, idle⟩⟩
    · exact .inl (Nat.le_antisymm le' ge)
  · rintro ⟨t', n', _, _, _, since, pre, _⟩
    unfold Precedes at pre
    omega

/-- An access at a place the activation it is made for was passed: the two claims. -/
theorem Reading.base (F : Reading prog c r env ms p t n s x a)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) x) (lt : j < p) (no : ¬ SuppliedRun r ms p x)
    (function : FunctionAt c env ms p x) (passed : PassedTo c env r ms p x t a.place) :
    Claim prog c r env ms t n j x a.writes a.place ∧ NodeClaim prog c r env ms p t s x j x a.writes a.place := by
  have R := F.all
  have tp := F.lt
  rcases R.causes.base_cause tp F.made F.named begins lt no passed with
      (⟨_, f, _, _, _, _, run, rfl, mine, at_⟩ |
       transfer) | res | ⟨idle, named⟩ |
      ⟨red, now⟩ | guard
  · rcases R.node_here tp run mine at_ begins lt function n s f.act a F.made passed with res | h
    · exact ⟨.inl res, .inl res.1⟩
    · exact F.at_node begins lt .self passed (Nat.le_refl t) (Nat.le_refl t) run at_ (.inl rfl) (.inl rfl) (running_has run) h
  · exact (ordinary transfer).elim
  · exact ⟨.inl res, .inl res.1⟩
  · exact F.named_node begins lt no passed idle named rfl
  · exact F.at_join begins lt no function .self passed red .self now
  · obtain ⟨q, _, _, _, _, _, _, leq, run, rfl, at_, exec, mode, has, path⟩ := R.guard_path tp passed guard
    exact F.at_node begins lt .self passed leq (Nat.le_refl t) run at_ exec
      (.inr ⟨rfl, rfl, mode⟩) has path

/-! ## The activations above it -/

/-- A function supplies its two claims. A wrapper supplies its installed
operand and, where needed, a path of the launching node or of a node that a
member ran. Only a supplied definition can use a result destination in the
second branch, and its caller's node contributes the path in the third. -/
def Followed (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (p t n : Nat) (s' : StrandId) (x y : ActId) (a : Access) : Prop :=
  ∀ q s st g, BeginsAt c env (ms q) s st g (ms (q + 1)) y → q < p →
    (FunctionAt c env ms p y ∧ Claim prog c r env ms t n q y a.writes a.place ∧
      NodeClaim prog c r env ms p t s' x q y a.writes a.place) ∨
    (SuppliedRun r ms p y ∧ InResult (ms (q + 1)) y a.place) ∨
    (SuppliedRun r ms p y ∧
      (FunctionAt c env ms p g.act → PassedTo c env r ms p g.act t a.place → LaunchPath prog r ms q g a)) ∨
    InstalledLayer c r env ms q st g y t n s' x a ∧ ParentPath prog c r env ms p q t s' x g a

theorem Reading.over_base (F : Reading prog c r env ms p t n s x a)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a) (passed : PassedTo c env r ms p x t a.place) :
    Followed prog c r env ms p t n s x x a := by
  intro q s₁ st₁ g begins lt
  have R := F.all
  by_cases function : FunctionAt c env ms p x
  case neg =>
    obtain ⟨layer, path⟩ := R.wrappers t n s x a q s₁ st₁ g x F.lt F.made F.named ordinary begins lt .self passed function
    exact .inr (.inr (.inr ⟨layer, path⟩))
  by_cases supplied : SuppliedRun r ms p x
  · obtain ⟨gn, k, gf, gb, at_, _⟩ := beginner R.run R.laid R.paths begins lt
    obtain ⟨site, node⟩ := supplied_call R.run R.laid R.paths begins lt supplied at_
    rcases R.supplied q s₁ st₁ g x gn k gf gb t n s a begins lt at_ supplied F.lt F.made passed F.named with
      res | ⟨X, mem, write, root, cov⟩
    · exact .inr (.inl ⟨supplied, res⟩)
    · exact .inr (.inr (.inl ⟨supplied, fun _ parent =>
        ⟨gn, k, gf, gb, X, at_, call_bound node, mem, write, root parent, cov⟩⟩))
  · exact .inl ⟨function, F.base ordinary begins lt supplied function passed⟩

/-- A path of the node that began an activation the access was made for, read in
the store the step left, covers the access: the two claims. What the same step
wrote before, a path of the node covers too. -/
theorem Reading.at_call (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g₀ g : Frame P} (begins₀ : BeginsAt c env (ms j) s₀ st₀ g₀ (ms (j + 1)) g.act) (lt₀ : j < p) (function : FunctionAt c env ms p g.act) {q : Nat} {s₁ : StrandId}
    {st₁ : Strand P} {next : ActId} (begins : BeginsAt c env (ms q) s₁ st₁ g (ms (q + 1)) next) (lt : q < p)
    (below : BegunFrom c env ms p next x) (passed : PassedTo c env r ms p g.act t a.place) (less : q < t) {gn : String}
    {k : Nat} {gf : Fn T K} {gb : BodyView T} (at_ : AtNode prog r g.point gn k gf gb) (bound : k < gb.nodes.length)
    {X : PathAccess} (mem : X ∈ nodeContributes prog gb k) (write : a.writes = true → X.write = true) {y : String}
    (root : X.path.root = .refParam y)
    (cov : (r.states gn k).CoversDuring (r.val (ms q) g) (rootStore (ms q).store (ms (q + 1)).store g.act X.path) g.act
      (r.targets (ms q) g) a.writes X.path a.place) :
    Claim prog c r env ms t n j g.act a.writes a.place ∧ NodeClaim prog c r env ms p t s x j g.act a.writes a.place := by
  have R := F.all
  have tp := F.lt
  have qp := Nat.le_of_lt lt
  have run := begins.running
  have from_ : BegunFrom c env ms p g.act x := (BegunFrom.step .self begins lt).trans below
  have part := covers_cut cov (anchorSteps X.path.steps).length
  refine ⟨F.from_contributed begins₀ lt₀ from_ passed (Nat.le_succ q) less run at_ bound mem write root part, ?_⟩
  have executing : Executing c env ms p g.act q s₁ st₁ g t s x := .inr ⟨less, .inl ⟨next, begins, below⟩⟩
  have claim : NodePath prog r (ms q) g (ms q).store gn k gb a.writes a.place →
      NodeClaim prog c r env ms p t s x j g.act a.writes a.place := fun ⟨_, X, mem, root, write, cov⟩ =>
    .inr (.inr ⟨q, s₁, st₁, g, g.act, gn, k, gf, gb, run, .self, .self, at_, executing, X, mem, root, write, q, .inl rfl, cov⟩)
  by_cases touched : Touched ms q (q + 1) 0 a.place
  · obtain ⟨t', n', s', x', a', since, pre, made, writes, over⟩ := touched
    have same : t' = q := by
      unfold Precedes at pre
      omega
    rw [same] at made
    rcases R.node_here lt run begins.step at_ begins₀ lt₀ function n' s' x' a' made
      ((passed.root (covers_root over).symm).less (Nat.le_of_lt less)) with ⟨⟨z, res, there⟩, _⟩ | h
    · exact .inl ⟨z, res, ov_covers_trans there over⟩
    · exact claim (h.less (fun _ => writes) over)
  · refine claim ⟨bound, X, mem, ⟨y, root⟩, write, R.node_covers (Nat.le_succ q) qp (by omega) (running_has run)
      (.inl ⟨rfl, rfl⟩) run at_ mem root passed.unfrozen true (fun m lem => ?_) touched⟩
    have here := cov m (Nat.le_trans lem (List.takeWhile_prefix _).length_le)
    exact here

/-- What holds of an activation holds of the one that began it. -/
theorem Reading.rise (F : Reading prog c r env ms p t n s x a) {q : Nat} {s₁ : StrandId} {st₁ : Strand P} {g : Frame P}
    {next : ActId} (begins : BeginsAt c env (ms q) s₁ st₁ g (ms (q + 1)) next) (lt : q < p)
    (below : BegunFrom c env ms p next x) (passed : PassedTo c env r ms p g.act t a.place)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a)
    (h : Followed prog c r env ms p t n s x next a) :
    Followed prog c r env ms p t n s x g.act a := by
  intro j s₀ st₀ g₀ begins₀ lt₀
  have R := F.all
  have tp := F.lt
  have le : t ≤ p := Nat.le_of_lt tp
  have qp := Nat.le_of_lt lt
  have from_ : BegunFrom c env ms p g.act x := (BegunFrom.step .self begins lt).trans below
  obtain ⟨y, look, act⟩ := F.made.actor
  have less : q < t := begun_later R.run begins lt below le
    (actor_allocated (R.run.started le) (List.mem_of_find?_eq_some look) act)
  by_cases function : FunctionAt c env ms p g.act
  case neg =>
    obtain ⟨layer, path⟩ := R.wrappers t n s x a j s₀ st₀ g₀ g.act tp F.made F.named ordinary
      begins₀ lt₀ from_ passed function
    exact .inr (.inr (.inr ⟨layer, path⟩))
  obtain ⟨gn, k, gf, gb, at_, reached⟩ := beginner R.run R.laid R.paths begins lt
  have no := not_supplied R.run R.laid R.paths begins₀ lt₀ qp begins.running rfl at_
  refine .inl ⟨function, ?_⟩
  have before : j < q := begun_later R.run begins₀ lt₀ .self qp (running_allocated begins.running)
  have result : InResult (ms (q + 1)) next a.place →
      (Claim prog c r env ms t n j g.act a.writes a.place ∨ Leaves c env ms t n next ∨ SuppliedRun r ms p next) →
      Claim prog c r env ms t n j g.act a.writes a.place ∧ NodeClaim prog c r env ms p t s x j g.act a.writes a.place := by
    rintro ⟨z, res, cov⟩ delivery
    rcases result_named R.run lt begins res with ⟨ctl, row, d, mem, rfl⟩ | ⟨over, d, mem, rfl⟩
    · exact F.at_node begins₀ lt₀ from_ passed (Nat.le_refl q) (Nat.le_of_lt less) row.1 at_
        (.inr ⟨less, .inl ⟨next, begins, below⟩⟩) (.inl rfl) (running_has row.1)
        (R.node_writes lt (Nat.le_of_lt less) row at_ mem cov passed _)
    · obtain ⟨hy, hh⟩ := running_mem begins.running
      have res : InResult (ms (j + 1)) g.act a.place :=
        ⟨_, (kept R.run q qp st₁ hy).dests g hh d mem j s₀ st₀ g₀ before begins₀, cov⟩
      obtain ⟨entry, args, rel, run, store, evs, ran⟩ := over
      rcases delivery with claim | left | supplied
      · exact ⟨claim, .inl res⟩
      · exact ⟨.inl ⟨res, .transfer begins ran less left⟩, .inl res⟩
      -- A self transfer has the same body. It cannot start supplied code.
      obtain ⟨site, node⟩ := supplied_call R.run R.laid R.paths begins lt supplied at_
      have tail : ∃ site facts, gb.node k = .tail site facts := by
        apply Classical.byContradiction
        intro ne
        have row : RowAt c env (ms q) s₁ st₁ g (.tail entry args rel) := ⟨run, store, evs, ran⟩
        exact (call_control R.laid row at_ reached node (fun u v eq => ne ⟨u, v, eq⟩)).1 _ _ _ rfl
      obtain ⟨site', facts, eq⟩ := tail
      rw [eq] at node
      have same : site' = site := Option.some.inj node
      subst site
      have direct : facts.directSelf = true := by
        have ok := (R.laid.node at_.fn at_.body reached).2
        rw [eq] at ok
        cases d : facts.directSelf with
        | true => rfl
        | false => simp [nodeCheck, fn10Check, d] at ok
      obtain ⟨u, leu, fn, f, began, found, none_⟩ := supplied_of R.run R.laid R.paths supplied
      have name := Began.callee R.run begins lt at_ (site := site') (by rw [eq]; rfl) leu began
      rw [name, R.paths.selfTail gn gf gb k site' facts at_.fn at_.body eq direct] at found
      obtain rfl := Option.some.inj (at_.fn.symm.trans found)
      rw [at_.body] at none_
      cases none_
  rcases h q s₁ st₁ g begins lt with ⟨_, ⟨res, left⟩ | ⟨e, le', first, row⟩, node⟩ |
    ⟨supplied, res⟩ | ⟨_, path⟩ | ⟨_, path⟩
  · exact result res (.inr (.inl left))
  · -- The entry read as the step left the store, and the claim of the row from it.
    have after := first.after
    have over : (RowCovers c env prog r ms t next (ms (q + 1)).store a.writes a.place →
        Claim prog c r env ms t n j g.act a.writes a.place) → Claim prog c r env ms t n j g.act a.writes a.place := by
      intro then_
      by_cases touched : Touched ms (q + 1) e 0 a.place
      · obtain ⟨e₀, le₀, first₀⟩ := first_exists before begins.running rfl
        have refers := R.refers_up begins lt le less (by omega) first.has at_ passed row
        exact F.answer begins₀ lt₀ no from_ passed first₀
          (R.refers_same qp (by omega) (running_has begins.running) first₀.has refers) (by omega) (touched.sooner (by omega))
      · exact then_ (R.earlier (by omega) (by omega) le begins.begun first.has row passed.unfrozen touched)
    have same_fn : ((gb.node k).callSite? = none ∨ ∃ site facts, gb.node k = .tail site facts) →
        Claim prog c r env ms t n j g.act a.writes a.place →
        Claim prog c r env ms t n j g.act a.writes a.place ∧ NodeClaim prog c r env ms p t s x j g.act a.writes a.place := by
      intro kind claim
      rcases node.up (j' := j) (.member .self begins lt at_ kind) with res | up
      · exact result res (.inl claim)
      · exact ⟨claim, up⟩
    cases node_ : (gb.node k).callSite? with
    | none => exact same_fn (.inl node_) (over fun row => F.rise_member begins₀ lt₀ from_ passed begins less at_ node_ row)
    | some site =>
      by_cases tail : ∃ site facts, gb.node k = .tail site facts
      · refine same_fn (.inr tail) (over fun row => ?_)
        obtain ⟨X, mem, write, ⟨y, root⟩, cov⟩ := R.call_over lt less le begins at_ node_ passed row
        exact (F.at_call begins₀ lt₀ function begins lt below passed less at_ (call_bound node_) mem write root cov).1
      · obtain ⟨_, _, look₁, owes, mode, _, frames⟩ := begins.running
        obtain ⟨store, evs, ctl, _, _, ran, _⟩ := ReplaySteps.rowNext begins.step look₁ owes mode frames
        have row_ : RowAt c env (ms q) s₁ st₁ g ctl := ⟨begins.running, store, evs, ran⟩
        obtain ⟨none_, alone⟩ := call_control R.laid row_ at_ reached node_ fun site facts e => tail ⟨site, facts, e⟩
        have now := first_run R.run (by omega) begins row_ none_ alone
        obtain rfl : e = q + 1 := by
          rcases Nat.lt_or_ge (q + 1) e with later | ge
          · obtain ⟨_, _, _, runs, is⟩ := now.runs
            exact (first.first _ _ _ _ (Nat.lt_succ_self q) later runs is).elim
          · omega
        obtain ⟨X, mem, write, ⟨y, root⟩, cov⟩ := R.call_over lt less le begins at_ node_ passed row
        exact F.at_call begins₀ lt₀ function begins lt below passed less at_ (call_bound node_) mem write root cov
  · exact result res (.inr (.inr supplied))
  · obtain ⟨_, _, _, _, X, at', bound, mem, write, ⟨y, root⟩, cov⟩ := path function passed
    exact F.at_call begins₀ lt₀ function begins lt below passed less at' bound mem write root cov
  · rcases path function passed with ⟨_, _, _, _, X, at', bound, mem, write, ⟨y, root⟩, cov⟩ |
      ⟨u, s₂, st₂, fr, fn, i, f, b, X, run, within, at', exec, bound, mem, write, ⟨y, root⟩, e, when, has, cov⟩ |
      ⟨red, within, now⟩
    · exact F.at_call begins₀ lt₀ function begins lt below passed less at' bound mem write root cov
    · have times := executing_times exec when
      exact ⟨F.from_within begins₀ lt₀ from_ passed times.1 times.2 run within at' bound mem write root has cov,
        .inr (.inr ⟨u, s₂, st₂, fr, g.act, fn, i, f, b, run, .self, within, at', exec, X, mem, ⟨y, root⟩, write,
          e, when, cov⟩)⟩
    · exact F.at_join begins₀ lt₀ no function from_ passed red within now

theorem Reading.climb (F : Reading prog c r env ms p t n s x a) {A y : ActId}
    (ordinary : ¬ PassedHandBack c r env ms t n s x a) (above : BegunFrom c env ms p A y) :
    BegunFrom c env ms p y x → PassedTo c env r ms p A t a.place → Followed prog c r env ms p t n s x y a →
      Followed prog c r env ms p t n s x A a := by
  induction above with
  | self => exact fun _ _ h => h
  | step above begins lt ih =>
    exact fun below passed h => ih ((BegunFrom.step .self begins lt).trans below) passed
      (F.rise begins lt below (passed.under above) ordinary h)

/-- A wrapper uses its launch route. For a function, both claims follow
from earlier writes and local exclusion. -/
theorem Reading.both (F : Reading prog c r env ms p t n s x a)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P} {g : Frame P} {A : ActId}
    (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A) (ltj : j < p) (no : ¬ SuppliedRun r ms p A)
    (from_ : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place) :
    InstalledLayer c r env ms j st₀ g A t n s x a ∨
    Claim prog c r env ms t n j A a.writes a.place ∧ NodeClaim prog c r env ms p t s x j A a.writes a.place := by
  rcases F.climb ordinary from_ .self passed (F.over_base ordinary (passed.under from_))
      j s₀ st₀ g begins ltj with ⟨_, both⟩ | ⟨supplied, _⟩ | ⟨supplied, _⟩ | ⟨wrapper, _⟩
  · exact .inr both
  · exact absurd supplied no
  · exact absurd supplied no
  · exact .inl wrapper

theorem Reading.row (F : Reading prog c r env ms p t n s x a) : RowAtAccess prog c r env ms p t n s x a := by
  intro j s₀ st₀ g A begins lt no from_ passed
  by_cases transfer : PassedHandBack c r env ms t n s x a
  · exact .inr (.inl (transfer.atLayer F.all.run F.lt from_ passed begins lt))
  rcases F.both transfer begins lt no from_ passed with wrapper | ⟨claim, _⟩
  · exact .inr (.inr wrapper)
  · exact .inl claim

/-- Only earlier program writes and consumptions contribute to the next
comparison. `listed` records what each enclosing launch says of that access. -/
def EarlierWrites (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (p t n : Nat) (listed : Nat → Nat → StrandId → ActId → Access → Prop) : Prop :=
  ∀ t' n', Precedes t' n' t n → ∀ s' x' a', MadeAt ms t' n' s' x' a' →
    a'.writes = true → ¬ OwnRelease (ms t') s' a' →
    RowAtAccess prog c r env ms p t' n' s' x' a' ∧ listed t' n' s' x' a'

/-- The induction hypothesis used at an access contains just the earlier
program writes, including consumptions in the same turn. -/
theorem RowPremises.inductWrites (R : RowPremises prog c r env ms p)
    (listed : Nat → Nat → StrandId → ActId → Access → Prop)
    (step : ∀ t n s x a, t < p → MadeAt ms t n s x a → a.writes = true → ¬ OwnRelease (ms t) s a →
      EarlierWrites prog c r env ms p t n listed →
      OutsideAt c env r ms p t n x a ∧ (Reading prog c r env ms p t n s x a → listed t n s x a)) :
    ∀ t, t < p → ∀ n s x a, MadeAt ms t n s x a → a.writes = true → ¬ OwnRelease (ms t) s a →
      Reading prog c r env ms p t n s x a ∧ listed t n s x a := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t earlier =>
    intro lt n
    induction n using Nat.strongRecOn with
    | _ n first =>
      intro s x a made write named
      have history : EarlierWrites prog c r env ms p t n listed := by
        intro t' n' pre s' x' a' made' write' named'
        rcases pre with less | ⟨rfl, less⟩
        · obtain ⟨F, h⟩ := earlier t' less (Nat.lt_trans less lt) n' s' x' a' made' write' named'
          exact ⟨F.row, h⟩
        · obtain ⟨F, h⟩ := first n' less s' x' a' made' write' named'
          exact ⟨F.row, h⟩
      obtain ⟨outside, finish⟩ := step t n s x a lt made write named history
      have F : Reading prog c r env ms p t n s x a :=
        ⟨R, lt, made, named, outside, fun i k pre y b u h w no => (history i k pre y b u h w no).1⟩
      exact ⟨F, finish F⟩

/-- Establish exclusion first, then use the row and node proofs for the
actual mode. The result applies to reads as well as writes. -/
theorem RowPremises.induct (R : RowPremises prog c r env ms p)
    (listed : Nat → Nat → StrandId → ActId → Access → Prop)
    (step : ∀ t n s x a, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
      EarlierWrites prog c r env ms p t n listed →
      OutsideAt c env r ms p t n x a ∧ (Reading prog c r env ms p t n s x a → listed t n s x a)) :
    ∀ t, t < p → ∀ n s x a, MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
      Reading prog c r env ms p t n s x a ∧ listed t n s x a := by
  intro t lt n s x a made named
  have history : EarlierWrites prog c r env ms p t n listed := by
    intro u m pre z w d prior write program
    have bound : u < p := by unfold Precedes at pre; omega
    obtain ⟨F, h⟩ := R.inductWrites listed
      (fun i j y b e hi event _ live => step i j y b e hi event live)
      u bound m z w d prior write program
    exact ⟨F.row, h⟩
  obtain ⟨outside, finish⟩ := step t n s x a lt made named history
  have F : Reading prog c r env ms p t n s x a :=
    ⟨R, lt, made, named, outside, fun i k pre y b u h w no => (history i k pre y b u h w no).1⟩
  exact ⟨F, finish F⟩

theorem RowPremises.reading (R : RowPremises prog c r env ms p)
    (outside : ∀ j s st g A, BeginsAt c env (ms j) s st g (ms (j + 1)) A → j < p → ¬ SuppliedRun r ms p A →
      RowUntouchedFromOutside c env r ms p j A)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a) :
    Reading prog c r env ms p t n s x a := by
  refine (R.induct (fun _ _ _ _ _ => True) ?_ t lt n s x a made named).1
  intro i k y b u hi h no _
  refine ⟨?_, fun _ => trivial⟩
  intro j s₀ st g A begins hj ordinary e i' k' y' b' u' first from_ passed refers
  exact outside j s₀ st g A begins hj ordinary e i k y b u i' k' y' b' u' first hi h from_ passed refers no

theorem RowPremises.done (R : RowPremises prog c r env ms p)
    (outside : ∀ j s st g A, BeginsAt c env (ms j) s st g (ms (j + 1)) A → j < p → ¬ SuppliedRun r ms p A →
      RowUntouchedFromOutside c env r ms p j A) : ∀ t, t < p → ∀ n, Done prog c r env ms p t n :=
  fun _ lt _ _ _ _ made named => (R.reading outside lt made named).row

section
variable (run : RunTo c env ms p) (accepted : Accepted prog r.states)
  (realized : RealizesCalls c env prog r) (structural : ControlCellsStructural c prog r)
  (members : MembersRealized c prog r) (confined : SuppliedCodeConfined c prog r) (paths : PathsResolveByStep prog r)
  (unnamed : ∀ f ∈ prog, f.boundary.NamesNoSummary) (parts : PartsEndPaths prog r)
  (written : writtenPathsResolve prog r.states = true) (refs : ReferencesKept c env prog r ms p)
  (passed : PassedPathsStandAt c env prog r (ms p)) (positions : ∀ q, q ≤ p → CoverPositionsKeptAt c env prog r (ms q))
  (stored : ∀ q, q < p → CoverTargetsStoredAt c env prog r (ms q))
  (arguments : ∀ q, q < p → WrittenArgumentsStoredAt c env prog r (ms q) (ms (q + 1)))
  (rows : ∀ q, q < p → RowReachedByNodeAt c env prog r (ms q) (FunctionAt c env ms p))
  (wrappers : WrapperInputs prog c r env ms p)
  (handBack : ∀ t, t < p → HandBackSource c r env ms p t)
  (guards : ∀ q, q < p → GuardReadsReachedAt c env prog r ms q)
  (joins : ∀ q, q < p → JoinCoveredByRowAt c env prog r ms p q) (supplied : SuppliedKeepsRow c env prog r ms p)
  (controls : ∀ q, q < p → ControlsNameOwnAt c env prog r (ms q)) (crossing : CrossingSlotsTouched c env prog r ms p)
  (outside : ∀ j s st g A, BeginsAt c env (ms j) s st g (ms (j + 1)) A → j < p → ¬ SuppliedRun r ms p A →
    RowUntouchedFromOutside c env r ms p j A)
include run accepted realized structural members confined paths unnamed parts written refs passed positions stored
  arguments rows wrappers handBack guards joins supplied controls crossing outside

/-- `RowCoveredFromStart`, and that an ordinary access in a destination of the results of
`A` that no entry covers is made as `A` ends or after it (`Leaves`). -/
theorem coveredUntilLeft : ∀ (j : Nat) (s₀ : StrandId) (st₀ : Strand P) (g : Frame P) (A : ActId) (t n : Nat)
    (s : StrandId) (x : ActId) (a : Access), BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A → j < p →
    ¬ SuppliedRun r ms p A → t < p → MadeAt ms t n s x a → BegunFrom c env ms p A x →
    PassedTo c env r ms p A t a.place → ¬ OwnRelease (ms t) s a →
    Claim prog c r env ms t n j A a.writes a.place ∨ ReturnLayer c r env ms j st₀ g t n s x a ∨
      InstalledLayer c r env ms j st₀ g A t n s x a := by
  have R : RowPremises prog c r env ms p := ⟨⟨(fun q _ => realized.2.1 (ms q)),
    refs, passed, positions, written, stored, arguments, rows, guards, joins, supplied, controls, parts, crossing⟩,
    run, ⟨accepted, realized.1, structural, members, confined⟩, paths, unnamed, wrappers, handBack⟩
  intro j s₀ st₀ g A t n s x a begins ltj no lt made from_ told named
  exact R.done outside t lt n s x a made named j s₀ st₀ g A begins ltj no from_ told

/-- An access to a passed place by the activation or a descendant can be
a wrapper operand or a handback at the indexed access when the activation began at a member
launch. Otherwise it must fall in a result destination or under a row entry
read in the store where the activation first runs [EFF-2, EFF-5]. -/
theorem rowCoveredFromStart : RowCoveredFromStart c env prog r ms p := by
  intro j s₀ st₀ g A t n s x a begins ltj no lt made from_ told named
  rcases (coveredUntilLeft run accepted realized structural members confined paths unnamed parts written refs passed
    positions stored arguments rows wrappers handBack guards joins supplied controls crossing outside j s₀ st₀ g A t n s x a begins ltj no
    lt made from_ told named) with claim | transfer | wrapper
  · exact .inr (.inr (claim.imp (·.1) id))
  · exact .inr (.inl transfer)
  · exact .inl wrapper

/-- Apart from wrapper operands and handbacks at a launch, each such access in no destination lies under a path of the node that the
activation, or one that runs its function for it, executes [EFF-2]. -/
theorem nodesCoverAccesses : NodesCoverAccesses c env prog r ms p := by
  have R : RowPremises prog c r env ms p := ⟨⟨(fun q _ => realized.2.1 (ms q)),
    refs, passed, positions, written, stored, arguments, rows, guards, joins, supplied, controls, parts, crossing⟩,
    run, ⟨accepted, realized.1, structural, members, confined⟩, paths, unnamed, wrappers, handBack⟩
  intro j s₀ st₀ g A t n s x a begins ltj no lt made from_ told named other
  by_cases transfer : PassedHandBack c r env ms t n s x a
  · exact .inr (.inl (transfer.atLayer run lt from_ told begins ltj))
  rcases (R.reading outside lt made named).both transfer begins ltj no from_ told with wrapper | ⟨_, nodes⟩
  · exact .inl wrapper
  right
  right
  rcases nodes with res | red | node
  · exact .inl res
  · exact absurd red other
  · exact .inr node

end

end CallProof
end Kernel
