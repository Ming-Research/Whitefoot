import Whitefoot.DescribeProof.MemberRunRecord

/-!
# The first arrival supplying an entry reference

Follow an entry store back through the projected records, keeping the
suffix of the original execution. At a noninitial arrival retain both
the actual step and the absence of a previous record for the key.
-/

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

#print axioms firstStore

end Kernel.DescribeProof.MemberStacks
