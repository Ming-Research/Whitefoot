module

public import Whitefoot.SafetyProof.EdgeTracking
public import Whitefoot.ViewsProof.Typed

/-! # The row and saved arguments at a first reading

At program start the entry checks supply the two bindings. For a
call or start, compare them in the store made by binding that row's
arguments. Neither comparison needs a return. -/

@[expose] public section


namespace Kernel.ReferentVersions

variable {R : Reader} {w : Witness R} {src : SourceProgram} {g : SourceFn} {body : Body R.BodyTy}

/-- Read the row directly at the mapped entry node, without asking
for the frame to have taken a step there. -/
theorem FnRow.of_node
    (views : letI := R.bodyTypes src;
      ViewsAgree (R.cells src) (R.answers src) (R.bodies src) (R.functions src) (R.nodeStates src) w.views)
    {i j : Nat} (node : w.nodeOf.node (entryOf g) = some (i, j))
    (code : (R.bodies src)[i]? = some body) (inside : j < body.nodes.length) :
    FnRow R w src g body := by
  letI := R.bodyTypes src
  have cl := ViewsProof.clauses views.program
  obtain ⟨fn, v, found, has, _⟩ := ViewsProof.view_exists cl.functions cl.numbered code
    (List.getElem?_eq_getElem inside)
  refine ⟨i, j, fn, v, w.views.node i j, R.nodeStates src (w.views.name i) (w.views.node i j),
    node, code, ?_, ?_⟩
  · unfold viewAt
    rw [found, Option.bind_some, has]
    rfl
  · have rows := (Bool.and_eq_true_iff.mp (ViewsProof.functionsAll_at cl.rows code found)).1
    exact List.all_eq_true.mp rows j (List.mem_range.mpr inside)

/-- The facts used from one actual installation, before tracing
the activation to any of its later points. -/
def EntryRowFacts (w : Witness R) (src : SourceProgram) (fn : SourceFn) (store : Store) (act : ActId) : Prop :=
  ∃ b, FnRow R w src fn b ∧ ParameterWritesApart store b act ∧ ElementsKept store b act ∧
    ∀ x t, (x, t, BindMode.ref) ∈ b.params →
      store.root? (.binding act (entryName x)) = store.root? (.binding act x)

open DescribeProof

/-- Only pairs from different parameters with a write need a
comparison. Keep the entire arguments, including range bases. -/
def PassedRowsApart {T : Type} (b : Body T) (args : List (String × Held)) : Prop :=
  ∀ e ∈ b.row, e.cat = .writes → ∀ other ∈ b.row, other.path.param ≠ e.path.param →
    ∀ v w, (e.path.param, v) ∈ args → (other.path.param, w) ∈ args →
      ∀ p ∈ heldRowPlaces e.path (some v), rowApartFrom p (some w) other.path = true

theorem PassedRowsApart.of_checked {Ty : Type} [DecidableEq Ty] {c : Ctx Ty}
    {val : Valuation} {st store : Store} {act fresh : ActId} {sa : AState Ty} {b : Body Ty}
    {args : List (String × Held)} {written : List (Arg Ty)} {off : Nat}
    (h : CheckedCall c val st store act sa b args written off)
    (hb : EntryBindings b store fresh args)
    (href : ∀ e ∈ b.row, ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params)
    (hcomp : ComparedRows c sa b written off)
    {u : Store} {G : TargetMap} {rt : Root → Option Ty}
    (good : Joins.Good (fun _ => True) sa)
    (shared : targetsShared c.tc val u rt c.body act G sa = true)
    (facts : RowComparison.Facts c.tc c.proves val st u act)
    (roots : ∀ name, rootSel u act (.refParam name) = rootSel st act (.refParam name))
    (ground : RowComparison.Ground c val st act) (opened : StatesOpened c.body st u act)
    (formed : ∀ e i p v, RowActual c val st store act sa b written off e i p v →
      resolveFormation c val u act [] p = v.sel?) :
    PassedRowsApart b args := by
  intro e he write other ho different v w one two
  obtain ⟨_, _, x, left, _, atLeft⟩ := h.rowActual (e := e) hb (href e he)
  obtain ⟨_, _, y, right, _, atRight⟩ := h.rowActual (e := other) hb (href other ho)
  obtain rfl : x = v := Option.some.inj ((hb.lookup (List.mem_of_getElem? atLeft)).symm.trans (hb.lookup one))
  obtain rfl : y = w := Option.some.inj ((hb.lookup (List.mem_of_getElem? atRight)).symm.trans (hb.lookup two))
  exact List.all_eq_true.mp (h.actualsApart hcomp good shared facts roots ground opened formed
    he write ho different left right)

#print axioms PassedRowsApart.of_checked

/-- The control passes its arguments to parameters that can be references: a
call or a self-tail transfer. A start passes only values. -/
def Compares (ctl : Control SourcePt) (entry : SourcePt) (args : List (String × Held)) : Prop :=
  (∃ dests resume, ctl = .call entry args dests resume) ∨ ∃ rel, ctl = .tail entry args rel

theorem apart_of_passed {T : Type} [DecidableEq T] {tc : TypeCells T}
    {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool} {i : Nat} {b : Body T}
    (formed : programFormed tc pr prog = true)
    (code : prog[i]? = some b) {ctl : Control SourcePt} {entry : SourcePt}
    {args : List (String × Held)} {store : Store} {fresh : ActId}
    (copies : ∀ x t, (x, t, BindMode.ref) ∈ b.params →
      Compares ctl entry args ∧ ∃ v, (x, v) ∈ args ∧ (entryName x, v) ∈ args)
    (distinct : (args.map Prod.fst).Nodup)
    (compared : Compares ctl entry args → PassedRowsApart b args) :
    rowsApartHeld (bindArgs store fresh args) b fresh = true := by
  have rows : rowsOnRefParams prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
  have param : ∀ e ∈ b.row, ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params := by
    intro e he
    obtain ⟨⟨x, t, mode⟩, mem, both⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp rows b (List.mem_of_getElem? code)) e he)
    simp only [Bool.and_eq_true, beq_iff_eq] at both
    obtain ⟨rfl, rfl⟩ := both
    exact ⟨t, mem⟩
  unfold rowsApartHeld
  apply List.all_eq_true.mpr
  intro e he
  by_cases write : e.cat = .writes
  · simp only [write, bne_self_eq_false, Bool.false_or]
    apply List.all_eq_true.mpr
    intro other ho
    by_cases same : other.path.param = e.path.param
    · simp [same]
    obtain ⟨t, left⟩ := param e he
    obtain ⟨u, right⟩ := param other ho
    obtain ⟨passes, v, actual, saved⟩ := copies _ t left
    obtain ⟨w, second, kept⟩ := (copies _ u right).2
    simp only [beq_eq_false_iff_ne.mpr same, Bool.false_or,
      bindArgs_lookup store fresh args distinct saved, bindArgs_lookup store fresh args distinct kept]
    exact List.all_eq_true.mpr (compared passes e he write other ho same v w actual second)
  · simp [write]

theorem installed_of_entering
    (views : letI := R.bodyTypes src;
      ViewsAgree (R.cells src) (R.answers src) (R.bodies src) (R.functions src) (R.nodeStates src) w.views)
    (formed : programFormed (R.cells src) (R.answers src) (R.bodies src) = true)
    (names : namesFormed (R.bodies src) = true)
    {val : Valuation} {caller j : Nat} {st store : Store} {act fresh : ActId}
    {before : Nat → Option Store} {frames : List (Frame SourcePt)} {events : List RowEvent}
    {ctl : Control SourcePt} {args : List (String × Held)}
    (enters : EntryRows.Entering ctl (entryOf g) args)
    (real : stepRealizes (R.cells src) val (R.bodies src) w.nodeOf (R.answers src)
      caller j st act before frames (.ok store events ctl) = true)
    {m : Machine SourcePt}
    (stored : ∀ x, m.store.root? (.binding fresh x) = (bindArgs store fresh args).root? (.binding fresh x))
    (entry : ∀ i, w.nodeOf (entryOf g) = some (i, 0) →
      ∃ b, (R.bodies src)[i]? = some b ∧ 0 < b.nodes.length ∧
        (Compares ctl (entryOf g) args → PassedRowsApart b args)) :
    EntryRowFacts w src g m.store fresh := by
  obtain ⟨i, node, _⟩ := EntryRows.entering_names enters real
  obtain ⟨b, code, inside, compared⟩ := entry i node
  have distinct := EntryRows.entering_distinct names enters real
  have apart : rowsApartHeld m.store b fresh = true := by
    have same : rowsApartHeld m.store b fresh = rowsApartHeld (bindArgs store fresh args) b fresh := by
      simp only [rowsApartHeld, stored]
    rw [same]
    exact apart_of_passed formed code
      (fun _ _ param => EntryArguments.entering_reference enters real node code param) distinct compared
  refine ⟨b, FnRow.of_node (w := w) views node code inside, parameterWritesApart apart, elementsKept apart, ?_⟩
  intro x t param
  obtain ⟨v, one, two⟩ := EntryArguments.entering_copies enters real node code param
  rw [stored, stored]
  exact (bindArgs_lookup store fresh args distinct two).trans (bindArgs_lookup store fresh args distinct one).symm

/-- A call member can resume at the point of the frame below.
Its callee and ordered arguments are unchanged by that reading. -/
theorem entering_read {store : Store} {caller started : Nat} {b : Body R.BodyTy}
    {f : Frame SourcePt} {rest : List (Frame SourcePt)} {node : Node R.BodyTy}
    {ctl seen : Control SourcePt} {args : List (String × Held)} {entry : SourcePt}
    (enters : EntryRows.Entering ctl entry args)
    (read : MemberControl.read store b caller w.nodeOf f rest started node ctl = some seen) :
    EntryRows.Entering seen entry args := by
  rcases enters with ⟨dests, resume, rfl⟩ | ⟨dest, next, walk, rfl⟩ | ⟨rel, rfl⟩
  · cases dests with
    | nil =>
      cases rest with
      | nil =>
        simp only [MemberControl.read] at read
        split at read
        · cases read
          exact .inl ⟨_, _, rfl⟩
        · cases read
      | cons below tail =>
        simp only [MemberControl.read] at read
        split at read
        · cases read
          exact .inl ⟨_, _, rfl⟩
        · split at read
          · cases read
            exact .inl ⟨_, _, rfl⟩
          · cases read
    | cons q qs =>
      simp only [MemberControl.read] at read
      split at read
      · cases read
        exact .inl ⟨_, _, rfl⟩
      · cases read
  · simp only [MemberControl.read] at read
    split at read
    · cases read
      exact .inr (.inl ⟨_, _, _, rfl⟩)
    · cases read
  · simp only [MemberControl.read] at read
    split at read
    · cases read
      exact .inr (.inr ⟨_, rfl⟩)
    · cases read

/-- Apply the comparison to the actual successful frame, even when
its physical activation differs from the one interpreting the row. -/
theorem installed_of_frame
    (views : letI := R.bodyTypes src;
      ViewsAgree (R.cells src) (R.answers src) (R.bodies src) (R.functions src) (R.nodeStates src) w.views)
    (formed : programFormed (R.cells src) (R.answers src) (R.bodies src) = true)
    (names : namesFormed (R.bodies src) = true)
    {val : Valuation} {caller j started : Nat} {st store : Store} {fresh : ActId}
    {before : Nat → Option Store} {f : Frame SourcePt} {rest : List (Frame SourcePt)}
    {events : List RowEvent} {ctl : Control SourcePt} {args : List (String × Held)}
    (enters : EntryRows.Entering ctl (entryOf g) args)
    (real : frameRealizes (R.cells src) val (R.bodies src) w.nodeOf (R.answers src)
      caller j st before f rest started (.ok store events ctl) = true)
    {m : Machine SourcePt}
    (stored : ∀ x, m.store.root? (.binding fresh x) = (bindArgs store fresh args).root? (.binding fresh x))
    (entry : ∀ i, w.nodeOf (entryOf g) = some (i, 0) →
      ∃ b, (R.bodies src)[i]? = some b ∧ 0 < b.nodes.length ∧
        (Compares ctl (entryOf g) args → PassedRowsApart b args)) :
    EntryRowFacts w src g m.store fresh := by
  unfold frameRealizes frameRealizesAt at real
  obtain ⟨at_, found, ok⟩ := (Option.any_eq_true _ _).mp real
  obtain ⟨seen, saw, acts⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨control, read, rfl⟩ := seenResult_ok saw
  have realized : stepRealizes (R.cells src) val (R.bodies src) w.nodeOf (R.answers src)
      caller j st f.readAct before (readFrames w.nodeOf (f :: rest)) (.ok store events control) = true := by
    unfold stepRealizes
    rw [found]
    exact acts
  refine installed_of_entering (w := w) (src := src) (m := m) views formed names
    (entering_read (w := w) enters read) realized stored ?_
  intro i node
  obtain ⟨b, code, inside, compare⟩ := entry i node
  refine ⟨b, code, inside, ?_⟩
  intro passes
  rcases enters with ⟨ds, r, eq⟩ | ⟨_, _, _, rfl⟩ | ⟨rel, eq⟩
  · exact compare (.inl ⟨ds, r, eq⟩)
  · simp only [MemberControl.read] at read
    split at read <;> cases read
    rcases passes with ⟨_, _, eq⟩ | ⟨_, eq⟩ <;> cases eq
  · exact compare (.inr ⟨rel, eq⟩)

#print axioms installed_of_frame
#print axioms installed_of_entering

end Kernel.ReferentVersions

namespace Kernel.SafetyAssembly.Input

open DescribeProof ReferentVersions

variable {R : Reader} {i : Input R} {d : Reading R}

/-- The caller's row at a strict predecessor. The exceptional input
is needed only on machines with a running call member. That member
can be on a different strand from the caller. -/
def MemberEntryRows (i : Input R) (d : Reading R) (xs : Path) : Prop :=
  ∀ u ys, u :: ys <:+ xs →
    (∃ s st h act, RunningFrame i.code i.env u s st h ∧ h.point.caller = some (.call act)) →
    ∀ {k st h rest store events ctl entry args},
      RanRow i.code u k st h rest store events ctl → EntryRows.Entering ctl entry args →
      ∃ caller j, d.nodes h.point = some (caller, j) ∧
        frameRealizes (R.cells i.src) (d.ownVal u h) (R.bodies i.src) d.nodes (R.answers i.src)
          caller j u.store (rowStoreBefore i.code u st h) h rest (u.counts h.origin).started
          (.ok store events ctl) = true

theorem Past.ordinary_rows {read : Event → Store} {m u : Event} {xs ys : Path}
    (past : i.Past d read m) (ex : Execution i.code i.env (m :: xs)) (plain : i.Plain m xs)
    (sub : u :: ys <:+ xs)
    (active : ¬ ∃ s x f act, RunningFrame i.code i.env u s x f ∧ f.point.caller = some (.call act)) :
    RowEvidence i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src) d.nodes d.ownVal u := by
  have earlier := earlier_history (X := fun n zs => i.Done d read n zs) ex
    (fun n v src reach step path zs run => (past n v src reach step path zs run).1) u ys sub
  have calls := plain u (List.mem_cons_of_mem _ (sub.subset List.mem_cons_self))
  exact earlier.rows (by
    intro x hx f hf
    rcases (calls x hx f hf).1 with eq | ⟨_, eq⟩ <;> simp [SourcePt.inside, eq]) (by
    intro s x f run
    obtain ⟨fs, frames⟩ := run.2.2.2.2.2
    have mem : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
    rcases (calls x (List.mem_of_find?_eq_some run.2.2.1) f mem).1 with eq | ⟨act, eq⟩
    · exact eq
    exact (active ⟨s, x, f, act, run, eq⟩).elim)

theorem Past.entering_row {read : Event → Store} {m u : Event} {xs ys : Path}
    (past : i.Past d read m) (ex : Execution i.code i.env (m :: xs)) (plain : i.Plain m xs)
    (members : i.MemberEntryRows d xs) (sub : u :: ys <:+ xs)
    {k st h rest store events ctl entry args}
    (row : RanRow i.code u k st h rest store events ctl) (enters : EntryRows.Entering ctl entry args) :
    ∃ caller j, d.nodes h.point = some (caller, j) ∧
      frameRealizes (R.cells i.src) (d.ownVal u h) (R.bodies i.src) d.nodes (R.answers i.src)
        caller j u.store (rowStoreBefore i.code u st h) h rest (u.counts h.origin).started
        (.ok store events ctl) = true := by
  by_cases active : ∃ s x f act, RunningFrame i.code i.env u s x f ∧ f.point.caller = some (.call act)
  · exact members u ys sub active row enters
  have evidence := Past.ordinary_rows past ex plain sub active
  have running : RunningFrame i.code i.env u k st h := by
    obtain ⟨live, x, found, _, empty, mode, frames⟩ := row.ready
    obtain rfl := Option.some.inj (found.symm.trans row.found)
    exact ⟨newest_reached (execution_suffix _ u ys ex (sub.trans (List.suffix_cons _ _))),
      live, found, empty, mode, frames⟩
  rcases evidence.control k st h rest running row.frames with ⟨caller, j, node, real, _⟩ | ⟨_, _, _, ends⟩
  · rw [row.ran] at real
    exact ⟨caller, j, node, real⟩
  · have ran := row.ran
    unfold MemberControl.ends at ends
    split at ends
    · rename_i eq
      rw [eq, execRow] at ran
      rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases ran
    · cases ends

#print axioms Past.entering_row

/-- A row of a strict predecessor identifies the entry it takes. -/
def EntryOrigin (i : Input R) (p : SourcePt) : Control SourcePt → Prop
  | .call entry .. | .start entry .. | .tail entry .. =>
    ∃ name, EntryOf (R.params i.src) (R.source i.src) p.fn entry name
  | _ => True

private theorem member_origins (i : Input R) (pt : SourcePt) (act : ActId) :
    RowFinishes (i.EntryOrigin pt) (memberCallRow (R.params i.src) (R.source i.src) pt act) := by
  unfold memberCallRow
  split
  · exact .outside _
  split
  · split
    · exact .outside _
    split
    · rename_i g args call
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp call
      have fn := OwedRows.callOf_fn found
      apply OwedRows.callRow_ends_at
      intro e ps vs resume entered _
      exact ⟨g.name, .inl ⟨g, List.mem_of_find?_eq_some fn, (congrArg Prod.fst entered).symm, rfl⟩⟩
    · exact .outside _
  · exact .outside _

private theorem member_origin {u : Event} {k st h rest store events ctl act}
    (settle : RowsSettle i.code (R.code i.src).Good)
    (reach : Reaches i.code i.env (Machine.start i.code) u)
    (row : RanRow i.code u k st h rest store events ctl)
    (caller : h.point.caller = some (.call act)) : i.EntryOrigin h.point ctl := by
  have good := (SourceStops.settled settle reach st (List.mem_of_find?_eq_some row.found)).1 h
    (by rw [row.frames]; exact List.mem_cons_self)
  simp only [SiteCode.Good, caller, SiteCode.callHeld, Bool.and_eq_true] at good
  have ran : execRow st.reach ((R.code i.src).rowAt h.point h.act) u.store [] =
      .ok store events ctl := row.ran
  cases site : (R.code i.src).siteAt h.point with
  | some z =>
    simp only [SiteCode.rowAt, site] at ran
    have stop := own_execRow_finishes st.reach (EntryRows.site_begins (ph := 0)) ran
    cases ctl <;> first | exact True.intro | exact False.elim stop
  | none =>
    simp only [SiteCode.rowAt, site, caller, good.2.1, ite_true] at ran
    by_cases ret : h.point.returnsMember = true
    · rw [ite_eq_left ret, execRow] at ran
      cases ran
      exact True.intro
    · have zero := good.1.resolve_right ret
      rw [ite_eq_right ret, ite_eq_left (beq_iff_eq.mpr zero)] at ran
      exact own_execRow_finishes st.reach (member_origins i h.point act) ran

section Origins

variable {read : Event → Store} {m : Event} {xs : Path}
    (past : i.Past d read m) (ex : Execution i.code i.env (m :: xs)) (plain : i.Plain m xs)
    (know : FormalsApart.RunsKnown R i.src) (formed : SitesFormed (R.code i.src))
    (settle : RowsSettle i.code (R.code i.src).Good)

include past ex plain know formed settle

theorem Past.entry_origin {u : Event} {ys : Path} (sub : u :: ys <:+ xs)
    {k st h rest store events ctl} (row : RanRow i.code u k st h rest store events ctl) :
    i.EntryOrigin h.point ctl := by
  have calls := plain u (List.mem_cons_of_mem _ (sub.subset List.mem_cons_self))
  have mem : h ∈ st.frames := by rw [row.frames]; exact List.mem_cons_self
  rcases (calls st (List.mem_of_find?_eq_some row.found) h mem).1 with caller | ⟨_, caller⟩
  · have done := earlier_history (X := fun n zs => i.Done d read n zs) ex
      (fun n v src reach step path zs run => (past n v src reach step path zs run).1) u ys sub
    have described := (done.plain (fun n hn => plain n (List.mem_cons_of_mem _ (sub.subset hn)))).1
    have source : R.InSource i.src h.point := SiteCode.has_of_ran formed caller row.ran
    obtain ⟨inputs, walk, _⟩ := described.1 k h row.ready source
    obtain ⟨_, _, state, _⟩ := know.covered _ _ inputs (traced_run walk.traced)
    cases ctl with
    | call | start | tail =>
      obtain ⟨name, origin, _⟩ := EntryCalls.row_begins i.accepts know.reads caller state
        (EntryRows.source_begins (ph := 0) caller (by exact fun no => no) row.ran)
      exact ⟨name, origin⟩
    | _ => exact True.intro
  · exact member_origin settle (newest_reached (execution_suffix _ u ys ex
      (sub.trans (List.suffix_cons _ _)))) row caller

theorem Past.entered_function (decls : DeclarationsAgree R i.src)
    {u : Event} {ys : Path} (sub : u :: ys <:+ xs)
    {k st h rest store events ctl entry args}
    (row : RanRow i.code u k st h rest store events ctl) (enters : EntryRows.Entering ctl entry args)
    {fn : SourceFn} (mem : fn ∈ (R.source i.src).fns) (name : entry.fn = fn.name) :
    entry = entryOf fn := by
  have origin := Past.entry_origin past ex plain know formed settle sub row
  have named : ∃ n, EntryOf (R.params i.src) (R.source i.src) h.point.fn entry n := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact origin
  rcases named with ⟨_, ⟨g, hg, rfl, _⟩ | ⟨_, _, there, kind, _⟩⟩
  · obtain rfl := Formed.function_same know.reads hg mem ((Formed.entry_point g).1.symm.trans name)
    rfl
  · obtain ⟨_, _, _, _, _, _, agrees⟩ := decls _ _ _ there
    have absent := (agrees.entered entry kind).2.2
    rw [name, Formed.found_fn know.reads mem] at absent
    cases absent

end Origins

#print axioms Past.entered_function

/-- An empty predecessor list identifies the actual program entry,
including its node, argument copies and effect row. -/
theorem Initial.installed (initial : i.Initial d)
    (views : letI := R.bodyTypes i.src;
      ViewsAgree (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
               (R.nodeStates i.src) d.views)
    (reads : R.Reads i.src) {m n : Event} {xs : Path} {s : StrandId} {act : ActId}
    {p e : SPt} {a : ArrivalAt (R.setting i.src)} {f : Frame SourcePt} {fn : SourceFn}
    (ex : Execution i.code i.env (m :: xs))
    (began : BeganWith R i.src s act (m :: xs) p a n [] f e)
    (member : fn ∈ (R.source i.src).fns) (name : p.fn = fn.name) :
    f.point = entryOf fn ∧ EntryRowFacts d.witness i.src fn n.store act := by
  obtain ⟨rfl, rfl, rfl⟩ := first_start (R := R) (src := i.src) (entryStart := i.start)
    (received := i.base.entry.2.formed) (execution_suffix _ n [] ex began.sub) began.ready
  obtain ⟨sig, signature, _⟩ := i.base.entry.1
  obtain ⟨g, found, _⟩ := Option.bind_eq_some_iff.mp signature
  have point : (R.entryFrame i.src i.start).point = entryOf g := by
    show (R.source i.src).entryPt = entryOf g
    simp only [Source.entryPt, found]
  have plain : (R.entryFrame i.src i.start).point.caller = none := (R.code i.src).entry_caller
  have same := began.fn
  rw [SPt.of_plain plain] at same
  have named : (R.entryFrame i.src i.start).point.fn = fn.name := same.symm.trans name
  rw [point, (Formed.entry_point g).1] at named
  have eq := Formed.function_same reads (List.mem_of_find?_eq_some found) member named
  subst fn
  have own : i.start.act = act := by
    have role : (R.entryFrame i.src i.start).point.memberOf = none := by
      simp [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, plain]
    exact (MemberStacks.readAct_of_none (f := R.entryFrame i.src i.start) role).symm.trans began.act_
  rw [← own]
  obtain ⟨b, code, inside⟩ := initial.first
  have node : d.witness.nodeOf.node (entryOf g) = some (0, 0) := by
    rw [← point]
    exact initial.entry
  have args := initial.received.args b code
  refine ⟨point, b, FnRow.of_node (R := R) (src := i.src) (w := d.witness) views node code inside,
    parameterWritesApart args.apart, elementsKept args.apart, ?_⟩
  intro x t param
  obtain ⟨v, one, two, _⟩ := entry_pair args.names args.copies param
  have lookup : ∀ y, (y, v) ∈ i.start.args →
      (Machine.start i.code : Machine SourcePt).store.root? (.binding i.start.act y) = some v :=
    fun _ arg => Machine.start_arg (c := i.code) arg
  exact (lookup _ two).trans (lookup _ one).symm

#print axioms Initial.installed

end Kernel.SafetyAssembly.Input
