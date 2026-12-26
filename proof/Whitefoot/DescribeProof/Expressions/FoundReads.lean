import Whitefoot.DescribeProof.Expressions.FoundPlaces
import Whitefoot.DescribeProof.Expressions.ReadRoutes
import Whitefoot.DescribeProof.Expressions.TargetReads

/-!
# A read through a reference that resolves (part L8, #2181)

`found_through_read` takes a read through a reference at the place its path leads
to, from what is so of the reference: it selects one target, which resolves in the
store (`SelectedSource`), and the read finds that target (`TargetKept`).
-/

namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-- The place a target leads to does not depend on which conditions select it. -/
theorem throughPlace_under {st : State σ} {v : SValuation} {S : Store} {ref : String} {t : RefTarget} {path : SPath}
    {q : Place} (place : throughPlace σ st v S ref t path = some q) {c : Cond} (holds : v.holds c = true) :
    throughPlace σ st v S ref { t with cond := c } path = some q := by
  unfold throughPlace at place ⊢
  dsimp only at place ⊢
  obtain ⟨_, chosen, rest⟩ := Option.bind_eq_some_iff.1 place
  have chosen : RefTarget.selected v (evalAll σ v st) t = true := of_guard_some chosen
  have same : RefTarget.selected v (evalAll σ v st) { t with cond := c } = true := by
    unfold RefTarget.selected at chosen ⊢
    rw [Bool.and_eq_true] at chosen
    dsimp only
    rw [holds, chosen.2]
    rfl
  refine Option.bind_eq_some_iff.2 ⟨(), ?_, rest⟩
  rw [same]
  rfl

theorem targetAt_under {st : State σ} {v : SValuation} {S : Store} {t : RefTarget} {h : Held} {ty : σ.Ty} (c : Cond) :
    targetAt σ st v S { t with cond := c } h ty = targetAt σ st v S t h ty := rfl

/-- What a read through a reference reads is one of its reads' targets, of the type
its path leads to. -/
theorem refReads_parts {st : State σ} {ref : String} {path : SPath} {ty : σ.Ty} {selection : RefSelection}
    {reads : List RefRead} (h : st.refReads ref path = some (ty, selection, reads)) :
    (∃ rty, (st.tyOf (st.canon ref)).bind σ.referent = some rty ∧ pathTy σ rty (path.canonical st.canon) = some ty) ∧
      ∀ r ∈ reads, ∃ origin, st.refReadAt ty ref (path.canonical st.canon) origin r.target = some r := by
  unfold State.refReads at h
  obtain ⟨_, type, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, each, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨rty, refers, type⟩ := Option.bind_eq_some_iff.1 type
  refine ⟨⟨rty, refers, type⟩, fun r inside => ?_⟩
  obtain ⟨⟨origin, target⟩, _, read⟩ := mapM_mem _ each r inside
  dsimp only at read
  exact ⟨origin, by rw [(refReadAt_target read).2]; exact read⟩

/-- A read through a reference is taken and names what the store holds at the place
the reference and the path lead to, where the reference selects one target that
resolves and the read finds it. -/
theorem found_through_read (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {name ref : String} {path : SPath}
    (formed : (Act.readThrough name ref path : Act σ).formedIn st = true) (valid : referenceValid st a v ref = true)
    {h : Held} {rty : σ.Ty} (held : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (selected : SelectedSource σ st v a.store ref h rty)
    (kept : TargetKept σ st v ref) {q : Place}
    (place : ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      throughPlace σ st v a.store ref t path = some q)
    {u : Owned} (got : a.store.get? q = some (.owned u))
    (fits : ∀ ty, pathTy σ rty (path.canonical st.canon) = some ty → σ.typed u ty = true) :
    ActTaken σ st v a a (.readThrough name ref path) ∧
      contentIn (evalAll σ v (st.perform (.readThrough name ref path)))
        ((st.perform (.readThrough name ref path)).canon name) = some (.owned u) ∧
      (st.perform (.readThrough name ref path)).isVal ((st.perform (.readThrough name ref path)).canon name) = true := by
  obtain ⟨t, one, resolves⟩ := selected
  obtain ⟨t', one', leads⟩ := place
  rw [one] at one'
  cases one'
  obtain ⟨c, holds, reads⟩ := readTargets_selected well covers.2.2.1 one (kept t one)
  have inside : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
    rw [one]
    exact List.mem_singleton_self t
  have ok := targetsOf_ok (wellFormed_iff.1 well) _ _ t (List.mem_filter.1 inside).1
  have leads' := throughPlace_under leads holds
  refine through_read_taken laws well formed valid reads leads' got (fun ty selection rs all_ => ?_)
    (fun ty selection rs all_ r listed target => ?_)
  · obtain ⟨⟨rty', refers', type⟩, _⟩ := refReads_parts all_
    rw [refers] at refers'
    cases refers'
    exact fits ty type
  · obtain ⟨_, each⟩ := refReads_parts all_
    obtain ⟨origin, read⟩ := each r listed
    rw [target] at read
    refine target_content laws well runs covers (t := { t with cond := c }) (fun y listed => ?_) held refers
      (by rw [targetAt_under]; exact resolves) leads' got read
    rcases List.mem_append.1 listed with listed | listed
    · exact ok.path y listed
    · exact ok.operands y listed

end FormsProof

end Kernel
