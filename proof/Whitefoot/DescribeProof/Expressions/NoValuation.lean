module

public import Whitefoot.DescribeProof.Walks
public import Whitefoot.DescribeProof.Expressions.Walking

/-!
# Acts taken where no valuation covers the arrival

`ActsTaken` asks of an act only what the valuations that cover its arrival say. Where none
does, the acts are taken to any arrival, and so to the one the row's walk leaves
(`walk_without`).
-/

@[expose] public section


namespace Kernel.DescribeProof

variable {σ : StateSetting}

theorem taken_without : ∀ (acts : List (Act σ)) (st : State σ) (b : ArrivalAt σ) (prior : SValuation → Prop),
    (∀ v, ¬ prior v) → ∃ out, ActsTaken σ st acts b b prior out ∧ ∀ v, ¬ out v
  | [], st, b, prior, no => ⟨prior, .nil st b prior, no⟩
  | act :: acts, st, b, prior, no => by
    obtain ⟨out, rest, none_⟩ := taken_without acts (st.perform act) b (FromAct st act b b prior)
      (fun _ from_ => by
        obtain ⟨u, _, holds, _⟩ := from_
        exact no u holds)
    exact ⟨out, .cons st act acts b b b prior out (permit := .vacuous fun v holds _ => no v holds) (fun v holds _ => (no v holds).elim) rest, none_⟩

/-- With no valuation at the arrival, a first act and those after it lead to any other. -/
theorem taken_anywhere {st : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop} (act : Act σ) (acts : List (Act σ))
    (b : ArrivalAt σ) (no : ∀ v, prior v → ¬ CoversUnder σ st a v) :
    ∃ out, ActsTaken σ st (act :: acts) a b prior out ∧ ∀ v, ¬ out v := by
  obtain ⟨out, rest, none_⟩ := taken_without acts (st.perform act) b (FromAct st act a b prior) (fun _ from_ => by
    obtain ⟨u, _, holds, covers, _⟩ := from_
    exact no u holds covers)
  exact ⟨out, .cons st act acts a b b prior out (permit := .vacuous no) (fun v holds covers => (no v holds covers).elim) rest, none_⟩

/-- So the walk that gives a value takes them, whatever is said of the value. -/
theorem walk_without {P α : Type} {hist : Array Event → σ.History} (validity : ReadsTrace σ hist) {m : Machine P}
    {s : StrandId} {name : ActId} {acc events : List RowEvent} {st : State σ} {act : Act σ} {acts : List (Act σ)}
    {a : ArrivalAt σ} {held : SValuation → Prop} (no : ∀ v, held v → ¬ CoversUnder σ st a v)
    {says : ArrivalAt σ → SValuation → α → Prop} {target : List ActPath} {store : Store} {x : α} :
    WalkTaken st (act :: acts) a held
      (fun es b => ValidOn m s name acc es st a (st.applyAll (act :: acts)) b) says target (.gives store events x) := by
  let t := (m.emit s ((acc ++ events).map RowEvent.toEvKind)).trace
  obtain ⟨out, taken, none_⟩ := taken_anywhere (st := st) act acts { a with store := store, history := hist t } no
  refine ⟨_, out, taken, rfl, ⟨?_, fun _ r _ => (validity t (.binding name r.1)).1,
    fun _ r _ => (validity t (.binding name (entryName r.1))).1⟩, fun v holds => (none_ v holds).elim⟩
  refine List.all_eq_true.2 fun r _ => ?_
  show (!Kernel.refValid t (.binding name r.1) || σ.refValid (hist t) (.binding name r.1)) = true
  rw [(validity t (.binding name r.1)).1]
  exact Bool.not_or_self _

end Kernel.DescribeProof
