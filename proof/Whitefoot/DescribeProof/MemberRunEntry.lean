module

public import Whitefoot.DescribeProof.MemberRunRecord

/-!
# The first arrival supplying an entry reference

Follow an entry store back through the projected records, keeping the
suffix of the original execution. At a noninitial arrival retain both
the actual step and the absence of a previous record for the key.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open Others ViewedArrivals ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {s : StrandId} {act : ActId}

private theorem newArrival {m u : Machine SourcePt} {before : ReadOrigins.History}
    {r : ArrivalRecord SourcePt}
    (missing : recordOf R src (m :: before) s act = none)
    (found : recordOf R src (u :: m :: before) s act = some r) :
    ∃ a ∈ stepArrivals m u, (s, act) = (a.strand, a.frame.readAct) := by
  obtain ⟨w, records⟩ := recordsOf_some (R := R) (src := src) m before
  unfold recordOf at missing found
  rw [records, Option.bind_some] at missing
  rw [recordsOf_cons, records, Option.map_some, Option.bind_some] at found
  by_cases hit : ∃ a ∈ stepArrivals m u, (s, act) = (a.strand, a.frame.readAct)
  · exact hit
  rw [into_get_other _ w (fun a ha e => hit ⟨a, ha, e⟩), missing] at found
  cases found

def FirstStore (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId)
    (start : EntryStart) (received : start.Formed) (env : Env) (ms : ReadOrigins.History) (store : Store) : Prop :=
  ∃ u prior, u :: prior <:+ ms ∧ Execution (R.started src start received) env (u :: prior) ∧
    store = (u.asStatements (R.code src)).store ∧
    (prior = [] ∨ ∃ m before from_ f, prior = m :: before ∧
      recordOf R src (prior.map (Machine.asStatements (R.code src))) s act = none ∧
      Ready (u.asStatements (R.code src)) s f ∧ f.readAct = act ∧
      stepAt (R.started src start received) env m from_ = some u)

theorem firstStore :
    ∀ {prior : ReadOrigins.History} {u : Machine SourcePt} {r : ArrivalRecord SourcePt},
    Execution (R.started src start received) env (u :: prior) →
    recordOf R src ((u :: prior).map (Machine.asStatements (R.code src))) s act = some r →
    FirstStore R src s act start received env (u :: prior) r.entry
  | [], u, _, ex, found => by
    exact ⟨u, [], List.suffix_refl _, ex, Parameters.record_first (u.asStatements (R.code src)) []
      (fun _ _ eq => by cases eq) found, .inl rfl⟩
  | m :: before, u, r, ex, found => by
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    let view := Machine.asStatements (R.code src)
    cases old : recordOf R src (view m :: before.map view) s act with
    | some previous =>
      obtain ⟨now, record, same⟩ := Parameters.record_kept (view u) _ _ old
      have eq : r = now := Option.some.inj (found.symm.trans record)
      rw [eq, same]
      obtain ⟨t, rest, sub, path, store, first⟩ := firstStore (prior := before) (u := m) earlier old
      exact ⟨t, rest, sub.trans (List.suffix_cons _ _), path, store, first⟩
    | none =>
      have store := Parameters.record_first (view u) (view m :: before.map view) (fun _ _ _ => old) found
      obtain ⟨a, ha, key⟩ := newArrival old (u := view u) found
      obtain ⟨live, y, hy, id, active, pending, mode, fs, head⟩ := mem_stepArrivals ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj key
      have look := strand?_of_nodup (viewed_nodup ex) hy
      rw [id] at look
      exact ⟨u, m :: before, List.suffix_refl _, ex, store,
        .inr ⟨m, before, from_, a.frame, rfl, old,
          ⟨live, y, look, active, pending, mode, fs, head⟩, rfl, step⟩⟩

/-- A first record rules out any earlier ready source row at the
same key, even if the strand has changed physical frames since then. -/
theorem unseen {prior : ReadOrigins.History} {t : Machine SourcePt}
    {rest : ReadOrigins.History} {g : Frame SourcePt}
    (sites : (R.code src).sites.isEmpty = false)
    (path : Execution (R.started src start received) env prior)
    (missing : recordOf R src (prior.map (Machine.asStatements (R.code src))) s act = none)
    (sub : t :: rest <:+ prior) (ready : Ready t s g) (on : (R.code src).between g.point = false) :
    g.readAct ≠ act := by
  intro same
  have earlier := execution_suffix _ _ _ path sub
  obtain ⟨r, record, _⟩ := viewed_record sites earlier (viewed_ready sites ready on)
  rw [frame_reads, same] at record
  let view := Machine.asStatements (R.code src)
  have keep : ∀ front : ReadOrigins.History,
      (recordOf R src ((front ++ t :: rest).map view) s act).isSome = true := by
    intro front
    induction front with
    | nil =>
      change (recordOf R src (view t :: rest.map view) s act).isSome = true
      rw [record]
      rfl
    | cons _ _ ih => exact recordOf_later ih
  obtain ⟨front, eq⟩ := sub
  have has := keep front
  rw [eq, missing] at has
  cases has

/-- At a first arrival after the start, either the strand itself
stepped or the step created it. An unchanged strand would already
have had a record at the same reading activation. -/
theorem firstTurn {m u : Machine SourcePt} {before : ReadOrigins.History}
    {f : Frame SourcePt} {from_ : StepSource}
    (sites : (R.code src).sites.isEmpty = false)
    (path : Execution (R.started src start received) env (m :: before))
    (step : stepAt (R.started src start received) env m from_ = some u)
    (missing : recordOf R src ((m :: before).map (Machine.asStatements (R.code src))) s f.readAct = none)
    (ready : Ready (u.asStatements (R.code src)) s f) :
    u.strand? s ≠ m.strand? s ∧
      (s = from_.concerns ∨ m.strand? s = none ∧ ∃ e ∈ stepEvents m u, e.kind = .start s) := by
  have changed : u.strand? s ≠ m.strand? s := by
    intro same
    obtain ⟨g, raw, on, rfl⟩ := ready_viewed sites ready
    rw [frame_reads] at missing
    exact unseen sites path missing (List.suffix_refl _)
      (ready_of_same (running_of_stepAt step) raw same) on rfl
  refine ⟨changed, ?_⟩
  by_cases own : s = from_.concerns
  · exact .inl own
  obtain ⟨_, ⟨_, _, found, _⟩, _⟩ := ready_viewed sites ready
  exact .inr ((frameRecords (Started SiteCode) SourcePt _ _ _ _ _ (newest_reached path) step).started
    own changed found)

#print axioms unseen
#print axioms firstTurn

section Caller

variable {b : Started SiteCode} {m : Machine SourcePt} {a : ActId} {n : String}

theorem lentOutside (reach : Reaches b env (Machine.start b) m)
    (caller : FrameReach.Lends b a) : ∀ base, ¬ Family m base a := by
  rintro base ⟨st, hs, f, hf, eq, _⟩
  apply (FrameReach.lends_reaches reach caller).2.2 st hs
  exact List.mem_append_left _ (List.mem_map.mpr ⟨FrameReach.key f, List.mem_map_of_mem hf, eq⟩)

/-- A reference stored in the caller's activation can only name other
caller bindings. Neither endpoint belongs to any running family. -/
theorem InScope.caller (reach : Reaches b env (Machine.start b) m)
    (rows : RowsStayLocalIn b env m) (here : Located b.code m) (caller : FrameReach.Lends b a)
    (g : Frame SourcePt) (fn : SourceFn) (p : SPos) (pi : PosInfo) (n : String) :
    InScope m g fn p pi a n := by
  have away := lentOutside reach caller
  refine .inr ⟨away _, ?_⟩
  intro q eq v get d name target
  have same := viewNames_injective m.running _ _ (eq.trans (here.unframed away n).symm)
  subst q
  obtain ⟨z, hz, root⟩ := MemberInputs.namedPlace target
  exact lentOutside reach ((FrameReach.refs_reaches rows reach).lent a n v caller get z hz d name root) _

theorem initialCaller {x : String} {q : Place}
    (points : Parameters.PointsTo
      ((Machine.start b : Machine SourcePt).asStatements b.code).store act x q)
    (root : q.root = .binding a n) : FrameReach.Lends b a := by
  have plain : (Machine.start b : Machine SourcePt).asSource = Machine.start b := by
    apply Machine.asSource_plain
    intro st hs f hf
    cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp hf
    change (Code.entry b.code : SourcePt).inside = none
    simp only [SourcePt.inside, b.code.entry_caller]
  have same : ((Machine.start b : Machine SourcePt).asStatements b.code).store =
      (Machine.start b : Machine SourcePt).store := by
    unfold Machine.asStatements
    rw [plain]
    split <;> rfl
  rw [same] at points
  obtain ⟨v, ts, get, ref, place⟩ := points
  obtain ⟨_, _, admits⟩ := StartState.reference get ref
  obtain ⟨eq, lent⟩ := EntryStart.admits_binding (admits q (Parameters.points_place place)) root
  refine ⟨eq, fun empty => ?_⟩
  rw [empty] at lent
  cases lent

end Caller

#print axioms InScope.caller
#print axioms initialCaller
#print axioms firstStore

end Kernel.DescribeProof.MemberStacks
