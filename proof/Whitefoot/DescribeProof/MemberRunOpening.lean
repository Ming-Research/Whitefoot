module

public import Whitefoot.DescribeProof.MemberRunRecord

/-!
# The arrival that recorded an atomic opening

A later opening replaces its key even if its lookup failed. Trace the
surviving pair to an arrival with that key, retaining the original step
and the preceding record that selected the opening.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open Others ViewedArrivals ReadyArrivalsProof

private theorem openedFrom (t : Store) (act : ActId) (key : String) (p : Place) :
    ∀ pairs os, (key, p) ∈ openedAfter t act pairs os →
      ((key, p) ∈ os ∧ ∀ x, (key, x) ∉ pairs) ∨
        ∃ x, (key, x) ∈ pairs ∧ referredPlace t act x = some p
  | [], _, mem => .inl ⟨mem, fun _ bad => by cases bad⟩
  | (r, x) :: rest, os, mem => by
    let next := (referredPlace t act x).toList.map (r, ·) ++ os.filter (·.1 != r)
    rcases openedFrom t act key p rest next mem with ⟨kept, other⟩ | ⟨y, hy, get⟩
    · rcases List.mem_append.mp kept with made | old
      · obtain ⟨q, hq, eq⟩ := List.mem_map.mp made
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact .inr ⟨x, List.mem_cons_self, Option.mem_toList.mp hq⟩
      · obtain ⟨before, ne⟩ := List.mem_filter.mp old
        refine .inl ⟨before, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with eq | later
        · exact (bne_iff_ne.mp ne) (Prod.mk.inj eq).1
        · exact other y later
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, get⟩

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {s : StrandId} {act : ActId} {key : String} {p : Place}

def OpeningStep (R : Reader) (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (s : StrandId) (act : ActId) (key : String) (p : Place)
    (ms : ReadOrigins.History) : Prop :=
  let view := Machine.asStatements (R.code src)
  ∃ u m before from_ a old x, u :: m :: before <:+ ms ∧
    stepAt (R.started src start received) env m from_ = some u ∧
    a ∈ stepArrivals (view m) (view u) ∧ (s, act) = (a.strand, a.frame.readAct) ∧
    recordOf R src ((m :: before).map view) s act = some old ∧
    (key, x) ∈ (R.symbolic src).opens (PointReading.statement old.last) ∧
    referredPlace (view u).store act x = some p

private theorem priorOpening :
    ∀ {prior : ReadOrigins.History} {u : Machine SourcePt} {r : ArrivalRecord SourcePt},
    Execution (R.started src start received) env (u :: prior) →
    recordOf R src ((u :: prior).map (Machine.asStatements (R.code src))) s act = some r →
    (key, p) ∈ r.opened → OpeningStep R src start received env s act key p (u :: prior)
  | [], u, _, ex, record, mem => by
    let t := u.asStatements (R.code src)
    have one : R.recordsOf src [t] = _ := recordsAt_one t
    unfold recordOf at record
    rw [List.map_cons, List.map_nil, one, Option.bind_some] at record
    by_cases hit : ∃ a ∈ startArrivals t, (s, act) = (a.strand, a.frame.readAct)
    · obtain ⟨a, ha, eq⟩ := hit
      rw [eq, into_get_self _ [] (startArrivals_strands (viewed_nodup ex)) ha, step_get_self] at record
      cases record
      cases mem
    · rw [into_get_other _ [] fun a ha eq => hit ⟨a, ha, eq⟩] at record
      cases record
  | m :: before, u, r, ex, record, mem => by
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    let view := Machine.asStatements (R.code src)
    obtain ⟨w, hw⟩ := recordsOf_some (R := R) (src := src) (view m) (before.map view)
    have back : ∀ old : ArrivalRecord SourcePt, w.get (s, act) = some old → (key, p) ∈ old.opened →
        OpeningStep R src start received env s act key p (u :: m :: before) := by
      intro old get kept
      have rec0 : recordOf R src (view m :: before.map view) s act = some old := by
        rw [recordOf, hw, Option.bind_some]
        exact get
      obtain ⟨v, t, rest, source, a, prev, x, sub, facts⟩ :=
        priorOpening (prior := before) (u := m) earlier rec0 kept
      exact ⟨v, t, rest, source, a, prev, x, sub.trans (List.suffix_cons _ _), facts⟩
    change recordOf R src (view u :: view m :: before.map view) s act = some r at record
    rw [recordOf, recordsOf_cons, hw, Option.map_some, Option.bind_some] at record
    by_cases hit : ∃ a ∈ stepArrivals (view m) (view u), (s, act) = (a.strand, a.frame.readAct)
    · obtain ⟨a, ha, eq⟩ := hit
      rw [eq, into_get_self _ w (stepArrivals_strands (viewed_nodup ex)) ha, step_get_self] at record
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      cases get : w.get (a.strand, a.frame.readAct) with
      | none =>
        rw [get] at record
        cases record
        cases mem
      | some old =>
        rw [get] at record
        cases record
        rcases openedFrom (view u).store a.frame.readAct key p
            ((R.symbolic src).opens (PointReading.statement old.last)) old.opened mem with
          ⟨kept, _⟩ | ⟨x, named, points⟩
        · exact back old get kept
        refine ⟨u, m, before, from_, a, old, x, List.suffix_refl _, step, ha, rfl, ?_, named, points⟩
        change recordOf R src (view m :: before.map view) _ _ = _
        rw [recordOf, hw, Option.bind_some]
        exact get
    · rw [into_get_other _ w fun a ha eq => hit ⟨a, ha, eq⟩] at record
      exact back r record mem

theorem openingStep {prior : ReadOrigins.History} {u : Machine SourcePt} {r : ArrivalRecord SourcePt}
    (ex : Execution (R.started src start received) env (u :: prior))
    (record : recordOf R src ((u :: prior).map (Machine.asStatements (R.code src))) s act = some r)
    (found : r.opened.lookup key = some p) :
    OpeningStep R src start received env s act key p (u :: prior) :=
  priorOpening ex record (Opening.mem_of_lookup found)

#print axioms openingStep

end Kernel.DescribeProof.MemberStacks
