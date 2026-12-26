import Whitefoot.CallProof.RowClimb
import Whitefoot.ConcurrencyProof.StepWalk

/-!
# Where an access at a place passed is made [EFF-2, EFF-5]

`Reading.base` gives an access at a place its own activation was passed an entry
of the row of the activation's function. What made it is one of a few steps
(`cause`): an access of the row lies under a path of the frame's node, one of a
guard under a path of its statement's node, and the write of a call's result, of
a host's outcome or of a joined context's result where an earlier control of the
activation named (`Reading.written`). `rowCoveredFromStart` follows it from there
to each activation it was made for.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

namespace Kernel
namespace CallProof

open Joins RowComparison RowTail StrandLocal

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env} {ms : Nat → Machine P} {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}

/-! ## The access's own activation -/

/-- A path of a node covers the access: so does an entry of the row. -/
theorem Reading.from_node (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g fr : Frame P} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act) (lt : j < p)
    (from_ : BegunFrom c env ms p fr.act x) (passed : PassedTo c env r ms p fr.act t a.place) {q n₁ : Nat} (le : q ≤ t)
    (upto : n₁ ≤ n) {S : Store} (at_S : StoreAt c env ms t n₁ S) {s₁ : StrandId} {st : Strand P}
    (run : RunningFrame c env (ms q) s₁ st fr) {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r fr.point fn i f b) (h : NodeReaches prog r (ms q) fr S fn i b a.writes a.place) :
    Claim prog c r env ms t j fr.act a.writes a.place := by
  have R := F.all
  have tp := F.lt
  have qp : q ≤ p := by omega
  obtain ⟨bound, X, mem, ⟨y, root⟩, write, reaches⟩ := h
  obtain ⟨e, he, wr, cuts⟩ := entry_named R.laid.accepted (R.unnamed _ (ViewsProof.fn_name at_.fn).1) at_ bound mem root
  obtain ⟨ts, k₀, E⟩ := R.entry qp run at_ he
  refine F.settled begins lt from_ passed (.inr ⟨rfl, upto⟩) le at_S run at_ he (fun w => wr (write w)) false
    fun m le => ?_
  obtain ⟨leA, _, eq⟩ := cuts m le
  obtain ⟨z, hz, cov⟩ := reaches m leA
  rw [← eq] at hz
  unfold Realization.reachedAt at hz
  obtain ⟨l, hl, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨ss, rfl, _⟩ := reached_path (E.cuts m) (fun mem => E.plain (List.mem_of_mem_take mem)) hl
  obtain ⟨sel, hsel, hz⟩ := ViewsProof.mem_places hz
  exact ⟨_, hl, sel, hsel, z, hz, cov⟩

/-- A place over the access that the control of a frame's row wrote, or left to
be written, lies under an entry of the frame's row. -/
theorem Reading.written (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g fr : Frame P} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act) (lt : j < p)
    (no : ¬ SuppliedRun r ms p fr.act) (from_ : BegunFrom c env ms p fr.act x)
    (passed : PassedTo c env r ms p fr.act t a.place) {q : Nat} (le : q ≤ t) {s₁ : StrandId} {st : Strand P}
    {ctl : Control P} (row : RowAt c env (ms q) s₁ st fr ctl) {z : Place} (mem : z ∈ ctl.callWrites)
    (cov : (st.reached z).covers a.place = true) : Claim prog c r env ms t j fr.act a.writes a.place := by
  have R := F.all
  have tp := F.lt
  have qp : q ≤ p := by omega
  obtain ⟨run, store, evs, ran⟩ := row
  obtain ⟨hy, hh⟩ := running_mem run
  rcases at_row R.run R.laid R.paths qp run no with ⟨fn, i, f, b, at_, _⟩ | last
  rotate_left
  · obtain ⟨_, rfl⟩ := last _ _ _ ran
    cases mem
  have root := covers_root cov
  rcases reached_or_copy (R.run.started qp) hy z with same | copy
  rotate_left
  · rw [← root] at copy
    exact (passed.1 copy).elim
  rw [same] at cov root
  obtain ⟨e, he, ew, cuts⟩ := writtenBackCovered R.laid.accepted R.laid.realized R.written (R.stored q (by omega)) s₁ st fr
    fn i f b store evs ctl run at_.site at_.fn at_.body ran z mem
    (passed_in (passed.root root.symm) le hy hh .self at_.site (.inl rfl))
  obtain ⟨w, hw, wc, holds⟩ := ViewsProof.entry_of_cuts R.laid.accepted at_.fn at_.body he
    (holds := fun a' => ∀ m ≤ a'.steps.length, ∃ y ∈ r.placesAt (ms q) fr fn i (a'.upTo m), y.covers z = true)
    (fun n₁ le₁ m le' => by
      have le' : m ≤ (e.path.steps.take n₁).length := le'
      rw [List.length_take] at le'
      obtain ⟨y, hy, over⟩ := cuts m (by omega)
      refine ⟨y, ?_, over⟩
      show y ∈ r.placesAt (ms q) fr fn i ⟨e.path.root, (e.path.steps.take n₁).take m⟩
      rw [List.take_take, Nat.min_eq_left (by omega)]
      exact hy)
  refine F.settled begins lt from_ passed (t₁ := q) (n₁ := 0) (by omega) (Nat.le_refl q) (.inl ⟨rfl, rfl⟩) run at_ hw
    (fun _ => wc ew) false fun m le => ?_
  obtain ⟨y, hy, over⟩ := holds m le
  unfold Realization.placesAt OverlapAt.places at hy
  obtain ⟨sel, hsel, hy⟩ := ViewsProof.mem_places hy
  unfold OverlapAt.selected at hsel
  obtain ⟨l, res, hsel⟩ := Option.bind_eq_some_iff.mp hsel
  refine ⟨l, ?_, sel, ?_, y, ?_, ov_covers_trans over cov⟩
  · unfold OverlapAt.reached
    have res : (r.states fn i).resolve ⟨.refParam w.root, w.steps.take m⟩ = some l := res
    rw [res]
    exact List.mem_cons_self
  · exact (select_same root_store_self fr.act _ l).trans hsel
  · exact accessed_less (v := true) (fun _ => rfl) hy

/-- As `written`, for a place that an earlier row of the activation named. -/
theorem Reading.named_earlier (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g : Frame P} {A : ActId} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A) (lt : j < p)
    (no : ¬ SuppliedRun r ms p A) (from_ : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    {d : Place} (h : NamedAt Control.callWrites c env ms t A d) (here : a.place = d) :
    Claim prog c r env ms t j A a.writes a.place := by
  obtain ⟨q, s₁, st, fr, ctl, less, row, rfl, z, mem, rfl⟩ := h
  exact F.written begins lt no from_ passed (Nat.le_of_lt less) row mem (by rw [here]; exact ov_covers_refl _)

/-- A place that a control names for the activation's own is none it was passed. -/
theorem RowPremises.own_place (R : RowPremises prog c r env ms p) {q : Nat} (lt : q < p) (le : q ≤ t) {s₁ : StrandId}
    {st : Strand P} {fr : Frame P} {ctl : Control P} (row : RowAt c env (ms q) s₁ st fr ctl)
    (no : ¬ SuppliedRun r ms p fr.act) {z : Place} (mem : z ∈ ctl.ownPlaces)
    (passed : PassedTo c env r ms p fr.act t (st.reached z)) : False := by
  obtain ⟨run, store, evs, ran⟩ := row
  obtain ⟨hy, hh⟩ := running_mem run
  rcases at_row R.run R.laid R.paths (Nat.le_of_lt lt) run no with ⟨fn, i, f, b, at_, _⟩ | last
  · rcases (R.controls q lt s₁ st fr store evs ctl run ran z mem).2 fn i f b at_ with copy | out
    · exact passed.1 copy
    · exact out (passed_in passed le hy hh .self at_.site (.inl rfl))
  · obtain ⟨_, rfl⟩ := last _ _ _ ran
    cases mem

theorem RowPremises.own_earlier (R : RowPremises prog c r env ms p) (lt : t < p) {A : ActId}
    (no : ¬ SuppliedRun r ms p A) {d : Place} (h : NamedAt Control.ownPlaces c env ms t A d)
    (passed : PassedTo c env r ms p A t d) : False := by
  obtain ⟨q, s₁, st, fr, ctl, less, row, rfl, z, mem, rfl⟩ := h
  exact R.own_place (Nat.lt_trans less lt) (Nat.le_of_lt less) row no mem passed

/-- An access at a place the activation it is made for was passed lies in a
destination of its results or under an entry of its function's row. -/
theorem Reading.base (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) x) (lt : j < p) (no : ¬ SuppliedRun r ms p x)
    (passed : PassedTo c env r ms p x t a.place) : Claim prog c r env ms t j x a.writes a.place := by
  have R := F.all
  have tp := F.lt
  have le : t ≤ p := Nat.le_of_lt tp
  have reach := R.run.started le
  obtain ⟨src, step⟩ := R.run.2 t tp
  obtain ⟨con, live, y, look, why⟩ := cause reach step F.made.listed
  obtain ⟨y', look', act⟩ := F.made.actor
  obtain rfl : y = y' := Option.some.inj (look.symm.trans look')
  have hy : y ∈ (ms t).strands := List.mem_of_find?_eq_some look
  have K := kept R.run t le y hy
  have after : j < t := begun_later R.run begins lt .self le (actor_allocated reach hy act)
  have wait := HostWaits.waits_reaches reach y hy
  have headed : ∀ {f : Frame P} {rest : List (Frame P)}, y.pending = [] → y.frames = f :: rest → f.act = x :=
    fun owes frames => Option.some.inj ((actor_head owes frames).symm.trans act)
  have rowOf : ∀ {f : Frame P} {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P},
      StepUses.Ran c (ms t) y f fs store evs ctl → RowAt c env (ms t) s y f ctl := fun ran =>
    con ▸ ran_row reach step (con.symm ▸ look) ran
  cases why with
  | @row f fs store evs ctl ran here =>
    obtain rfl := headed ran.owes ran.frames
    obtain ⟨run, _⟩ := rowOf ran
    have mine := by_strand step con live look (by rw [ran.mode]; exact fun h => h)
    rcases at_row R.run R.laid R.paths le run no with ⟨fn, i, f', b, at_, _⟩ | last
    · obtain ⟨less, _⟩ := List.getElem?_eq_some_iff.mp here
      obtain ⟨now, hnow⟩ := prefix_store (point := f.point) ran.row less
      have hnow : rowStoreBefore c (ms t) y f n = some now := hnow
      obtain ⟨_, hh⟩ := running_mem run
      have reaches := R.rows t tp s y f fn i f' b store evs ctl n a now run at_ ran.row here hnow
        (passed_in passed (Nat.le_refl t) hy hh .self at_.site (.inr ⟨n, hnow⟩)) passed.1
      exact F.from_node begins lt .self passed (Nat.le_refl t) (Nat.le_refl n)
        (.inr ⟨s, y, f, run, mine, (List.getElem?_eq_some_iff.mp F.made.listed).1, hnow⟩) run at_ reaches
    · obtain ⟨rfl, _⟩ := last _ _ _ ran.row
      cases here
  | @control f fs store evs ctl ran made =>
    obtain rfl := headed ran.owes ran.frames
    have row := rowOf ran
    cases made with
    | named q mem adm =>
      rcases mem with mem | mem
      · exact F.written begins lt no .self passed (Nat.le_refl t) row mem (ov_covers_refl _)
      · exact (R.own_place tp (Nat.le_refl t) row no mem passed).elim
    | closed q mem adm => exact (R.own_place tp (Nat.le_refl t) row no mem passed).elim
    | returned q mem vs ret adm =>
      exact .inl ⟨_, K.dests f (by rw [ran.frames]; exact List.mem_cons_self) q mem j s₀ st₀ g after begins,
        ov_covers_refl _⟩
    | discarded vs ret => exact (passed.not_own rfl .self).elim
    | created kind walk v dest next is =>
      subst is
      have mine := by_strand step con live look (by rw [ran.mode]; exact fun h => h)
      rcases passed.2 with ⟨d, i, root, _⟩ | ⟨o, root, _, new⟩
      · cases kind <;> cases root
      · refine (new ⟨t, s, y, f.act, Nat.le_refl t, mine, ?_, look, act, .self⟩).elim
        cases kind <;> cases root
        exact create_event reach mine look ran
  | late made =>
    cases made with
    | release owes =>
      rcases K.owed _ (by rw [owes]; exact List.mem_cons_self) with whole | ⟨b, act', named | rfl⟩
      · exact (F.named (.inr ⟨rfl, whole, y, look, by rw [owes]; exact List.cons_ne_nil _ _⟩)).elim
      · obtain rfl : x = b := Option.some.inj (act.symm.trans act')
        exact (R.own_earlier tp no named passed).elim
      · obtain rfl : x = b := Option.some.inj (act.symm.trans act')
        exact (passed.not_own rfl .self).elim
    | emptied owes found =>
      exact (F.named (.inr ⟨rfl, ⟨_, _, rfl, ended_soon reach hy owes⟩, y, look, by rw [owes]; exact List.cons_ne_nil _ _⟩)).elim
    | given owes =>
      obtain ⟨b, act', named⟩ := K.owed _ (by rw [owes]; exact List.mem_cons_self)
      obtain rfl : x = b := Option.some.inj (act.symm.trans act')
      exact (R.own_earlier tp no named passed).elim
    | copied b i owes mode => exact (passed.1 ⟨b, i, rfl⟩).elim
    | reduced owes mode mem here _ => exact (F.named (.inl ⟨y, _, _, _, look, owes, mode, _, mem, here⟩)).elim
    | joined owes mode mem there to _ =>
      obtain ⟨f, rest, frames, each⟩ := K.joins _ _ _ mode
      have named := each _ mem _ (List.mem_of_find?_eq_some there) (StepCongr.found_id there) _ to
      rw [headed owes frames] at named
      exact F.named_earlier begins lt no .self passed named rfl
    | word owes mode root =>
      rcases passed.kind with ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [root] at e <;> cases e
    | test owes mode all tested mem =>
      obtain ⟨f, rest, frames, rfl⟩ := actor_frame owes act
      have hh : f ∈ y.frames := by rw [frames]; exact List.mem_cons_self
      have mine := by_strand step con live look (by rw [mode]; exact fun h => h)
      obtain ⟨q, st, fn, i, f', b, le', run, at_, reaches⟩ := R.guards t tp s y f rest _ _ _ _ _ a look mine owes mode all
        frames tested mem (fun fn i site => passed_in passed (Nat.le_refl t) hy hh .self site (.inl rfl)) passed.1
      have reads : a.writes = false := by
        have kind := StepWalk.evalTest_reads tested (fun _ h => by cases h) a mem
        unfold Access.writes
        rw [kind]
        rfl
      rw [← reads] at reaches
      exact F.from_node begins lt .self passed le' (Nat.zero_le n) (.inl ⟨rfl, rfl⟩) run at_ reaches
    | resumed owes mode _ =>
      obtain ⟨f, rest, frames, each⟩ := K.hosts _ _ _ _ _ mode
      have named := each _ List.mem_cons_self
      rw [headed owes frames] at named
      exact F.named_earlier begins lt no .self passed named rfl
    | produced mode mem _ =>
      have owes := wait (by rw [mode]; trivial)
      obtain ⟨f, rest, frames, each⟩ := K.hosts _ _ _ _ _ mode
      have named := each _ (List.mem_cons_of_mem _ mem)
      rw [headed owes frames] at named
      exact F.named_earlier begins lt no .self passed named rfl

/-! ## The activations above it -/

/-- What holds of an activation the access was made for or below: the claim of the
statement, or, of a supplied definition, a path of the node that called it that
covers the access. -/
def Followed (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (p t : Nat) (y : ActId)
    (w : Bool) (d : Place) : Prop :=
  ∀ (q : Nat) (s : StrandId) (st : Strand P) (g : Frame P), BeginsAt c env (ms q) s st g (ms (q + 1)) y → q < p →
    Claim prog c r env ms t q y w d ∨ SuppliedRun r ms p y ∧ ∃ (gn : String) (k : Nat) (gf : Fn T K) (gb : BodyView T)
      (X : PathAccess), AtNode prog r g.point gn k gf gb ∧ k < gb.nodes.length ∧ X ∈ nodeContributes prog gb k ∧
        (w = true → X.write = true) ∧ (PassedTo c env r ms p g.act t d → ∃ y, X.path.root = .refParam y) ∧
        (r.states gn k).CoversDuring (r.val (ms q) g) ((ms q).store.recall (ms (q + 1)).store g.act) g.act
          (r.targets (ms q) g) w X.path d

theorem Reading.over_base (F : Reading prog c r env ms p t n s x a) (passed : PassedTo c env r ms p x t a.place) :
    Followed prog c r env ms p t x a.writes a.place := by
  intro q s₁ st₁ g begins lt
  have R := F.all
  by_cases supplied : SuppliedRun r ms p x
  · obtain ⟨gn, k, gf, gb, at_, _⟩ := beginner R.run R.laid R.paths begins lt
    obtain ⟨site, node⟩ := supplied_call R.run R.laid R.paths begins lt supplied at_
    rcases R.supplied q s₁ st₁ g x gn k gf gb t n s a begins lt at_ supplied F.lt F.made passed F.named with
      res | ⟨X, mem, write, root, cov⟩
    · exact .inl (.inl res)
    · exact .inr ⟨supplied, gn, k, gf, gb, X, at_, call_bound node, mem, write, root, cov⟩
  · exact .inl (F.base begins lt supplied passed)

/-- What holds of an activation holds of the one that began it. -/
theorem Reading.rise (F : Reading prog c r env ms p t n s x a) {q : Nat} {s₁ : StrandId} {st₁ : Strand P} {g : Frame P}
    {next : ActId} (begins : BeginsAt c env (ms q) s₁ st₁ g (ms (q + 1)) next) (lt : q < p)
    (below : BegunFrom c env ms p next x) (passed : PassedTo c env r ms p g.act t a.place)
    (h : Followed prog c r env ms p t next a.writes a.place) : Followed prog c r env ms p t g.act a.writes a.place := by
  intro j s₀ st₀ g₀ begins₀ lt₀
  have R := F.all
  have le : t ≤ p := Nat.le_of_lt F.lt
  have qp := Nat.le_of_lt lt
  have from_ : BegunFrom c env ms p g.act x := (BegunFrom.step .self begins lt).trans below
  obtain ⟨y, look, act⟩ := F.made.actor
  have less : q < t := begun_later R.run begins lt below le
    (actor_allocated (R.run.started le) (List.mem_of_find?_eq_some look) act)
  obtain ⟨gn, k, gf, gb, at_, _⟩ := beginner R.run R.laid R.paths begins lt
  have no := not_supplied R.run R.laid R.paths begins₀ lt₀ qp begins.running rfl at_
  left
  have before : j < q := begun_later R.run begins₀ lt₀ .self qp (running_allocated begins.running)
  rcases h q s₁ st₁ g begins lt with (⟨z, res, cov⟩ | ⟨e, le', first, row⟩) | ⟨_, gn', k', gf', gb', X, at', bound, mem, write, root, cov⟩
  · rcases result_named R.run lt begins res with ⟨ctl, row, d, mem, rfl⟩ | ⟨d, mem, rfl⟩
    · exact F.written begins₀ lt₀ no from_ passed (Nat.le_of_lt less) row mem cov
    · obtain ⟨hy, hh⟩ := running_mem begins.running
      exact .inl ⟨_, (kept R.run q qp st₁ hy).dests g hh d mem j s₀ st₀ g₀ before begins₀, cov⟩
  · have tp := F.lt
    have after := first.after
    by_cases touched : Touched ms (q + 1) e 0 a.place
    · obtain ⟨e₀, le₀, first₀⟩ := first_exists before begins.running rfl
      have refers := R.refers_up begins lt le less (by omega) first.has at_ passed row
      exact F.answer begins₀ lt₀ no from_ passed first₀
        (R.refers_same qp (by omega) (running_has begins.running) first₀.has refers) (by omega) (touched.sooner (by omega))
    have row := R.earlier (by omega) (by omega) le begins.begun first.has row touched
    cases node : (gb.node k).callSite? with
    | some site => exact F.rise_call begins₀ lt₀ from_ passed begins less at_ node row
    | none => exact F.rise_member begins₀ lt₀ from_ passed begins less at_ node row
  · obtain ⟨y, root⟩ := root passed
    exact F.from_contributed begins₀ lt₀ from_ passed begins.running less at' bound mem write root cov

theorem Reading.climb (F : Reading prog c r env ms p t n s x a) {A y : ActId} (above : BegunFrom c env ms p A y) :
    BegunFrom c env ms p y x → PassedTo c env r ms p A t a.place → Followed prog c r env ms p t y a.writes a.place →
      Followed prog c r env ms p t A a.writes a.place := by
  induction above with
  | self => exact fun _ _ h => h
  | step above begins lt ih =>
    exact fun below passed h => ih ((BegunFrom.step .self begins lt).trans below) passed
      (F.rise begins lt below (passed.under above) h)

/-- The statement holds of an access where it does of those before it. -/
theorem RowPremises.next (R : RowPremises prog c r env ms p) (lt : t < p)
    (before : ∀ t' n', Precedes t' n' t n → Done prog c r env ms p t' n') : Done prog c r env ms p t n := by
  intro s x a made named j s₀ st₀ g A begins ltj no from_ passed
  have F : Reading prog c r env ms p t n s x a := ⟨R, lt, made, named, before⟩
  rcases F.climb from_ .self passed (F.over_base (passed.under from_)) j s₀ st₀ g begins ltj with claim | ⟨supplied, _⟩
  · exact claim
  · exact absurd supplied no

theorem RowPremises.done (R : RowPremises prog c r env ms p) : ∀ t, t < p → ∀ n, Done prog c r env ms p t n := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t earlier =>
    intro lt n
    induction n using Nat.strongRecOn with
    | _ n first =>
      refine R.next lt fun t' n' pre => ?_
      rcases pre with less | ⟨rfl, less⟩
      · exact earlier t' less (Nat.lt_trans less lt) n'
      · exact first n' less

/-- Each access for an activation, or for one begun from it, at a place the
activation was passed, is in a destination of its results or lies under an entry
of its function's row read in the store it began in [EFF-2, EFF-5]. -/
theorem rowCoveredFromStart (run : RunTo c env ms p) (accepted : Accepted prog r.states)
    (realized : RealizesCalls c env prog r) (structural : ControlCellsStructural c prog r)
    (members : MembersRealized c prog r) (confined : SuppliedCodeConfined c prog r) (paths : PathsResolveByStep prog r)
    (unnamed : ∀ f ∈ prog, f.boundary.NamesNoSummary) (parts : PartsEndPaths prog r)
    (written : writtenPathsResolve prog r.states = true) (refs : ReferencesKept c env prog r ms p)
    (passed : PassedPathsStandAt c env prog r (ms p)) (positions : ∀ q, q ≤ p → CoverPositionsKeptAt c env prog r (ms q))
    (stored : ∀ q, q < p → CoverTargetsStoredAt c env prog r (ms q))
    (arguments : ∀ q, q < p → WrittenArgumentsStoredAt c env prog r (ms q) (ms (q + 1)))
    (rows : ∀ q, q < p → RowReachedByNodeAt c env prog r (ms q))
    (guards : ∀ q, q < p → GuardReadsReachedAt c env prog r ms q) (supplied : SuppliedKeepsRow c env prog r ms p)
    (controls : ∀ q, q < p → ControlsNameOwnAt c env prog r (ms q)) (crossing : CrossingSlotsTouched c env prog r ms p)
    (outside : ∀ j s st g A, BeginsAt c env (ms j) s st g (ms (j + 1)) A → j < p → ¬ SuppliedRun r ms p A →
      RowUntouchedFromOutside c env r ms p j A) : RowCoveredFromStart c env prog r ms p := by
  have R : RowPremises prog c r env ms p := ⟨run, ⟨accepted, realized, structural, members, confined⟩, paths, unnamed,
    refs, passed, positions, written, stored, arguments, rows, guards, supplied, controls, parts, crossing, outside⟩
  intro j s₀ st₀ g A t n s x a begins ltj no lt made from_ told named
  exact R.done t lt n s x a made named j s₀ st₀ g A begins ltj no from_ told

end CallProof
end Kernel
