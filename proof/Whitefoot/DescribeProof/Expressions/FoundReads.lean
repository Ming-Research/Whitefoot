module

public import Whitefoot.DescribeProof.Expressions.Entries
public import Whitefoot.DescribeProof.Expressions.FoundPlaces
public import Whitefoot.DescribeProof.Expressions.ReadRoutes
public import Whitefoot.DescribeProof.Expressions.TargetReads
public import Whitefoot.DescribeProof.Forms.Taken

/-!
# A read through a reference that resolves (part L8, #2181)

`found_through_read` takes a read through a reference at the place its path leads
to, from what is so of the reference: it selects one target, which resolves in the
store (`SelectedSource`), and the read finds that target (`TargetKept`).
`place_read` takes the read of a place a walk has found, by either way.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-- What a read through a reference reads is one of its reads' targets, of the type
its path leads to. -/
theorem refReads_parts {st : State σ} {ref : String} {path : SPath} {ty : σ.Ty} {selection : RefSelection}
    {reads : List RefRead} {m : Option String} (h : st.refReads ref path m = some (ty, selection, reads)) :
    (∃ rty, (st.tyOf (st.canon ref)).bind σ.referent = some rty ∧ pathTy σ rty (path.canonical st.canon) = some ty) ∧
      ∀ r ∈ reads, ∃ origin, st.refReadAt ty ref (path.canonical st.canon) origin r.target m = some r := by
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
  refine through_read_taken laws well formed valid one holds reads (throughReadPlace_of leads) got (fun ty selection rs all_ => ?_)
    (fun ty selection rs all_ r listed target => ?_)
  · obtain ⟨⟨rty', refers', type⟩, _⟩ := refReads_parts all_
    rw [refers] at refers'
    cases refers'
    exact fits ty type
  · obtain ⟨_, each⟩ := refReads_parts all_
    obtain ⟨origin, read⟩ := each r listed
    rw [target] at read
    refine target_content laws well runs covers (t := t) (c := c) (fun y listed => ?_) held refers
      resolves leads got read
    rcases List.mem_append.1 listed with listed | listed
    · exact ok.path y listed
    · exact ok.operands y listed

/-- The scalar dereference uses the captured number, without a writable path. -/
theorem number_read (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {name ref ver : String}
    {t : RefTarget} {w : EntriesWord}
    (formed : (Act.readThrough name ref [] : Act σ).formedIn st = true)
    (valid : referenceValid st a v ref = true)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (kept : TargetKept σ st v ref) (other : t.capture ≠ .plain)
    (position : NumberAt st v a.store ref t [] ver w)
    (got : a.store.get? w.place = some (.owned w.value))
    (fits : ∀ ty, (st.tyOf (st.canon ref)).bind σ.referent = some ty → σ.typed w.value ty = true) :
    ActTaken σ st v a a (.readThrough name ref []) ∧
      contentIn (evalAll σ v (st.perform (.readThrough name ref [])))
        ((st.perform (.readThrough name ref [])).canon name) = some (.owned w.value) ∧
      (st.perform (.readThrough name ref [])).isVal ((st.perform (.readThrough name ref [])).canon name) = true := by
  obtain ⟨c, holds, reads⟩ := readTargets_selected well covers.2.2.1 one (kept t one)
  have chosen := (List.mem_filter.1 (one.symm ▸ List.mem_singleton.2 rfl :
    t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).2
  refine through_read_taken laws well formed valid one holds reads (position.place chosen) got
    (fun ty selection rs all_ => ?_) (fun ty selection rs all_ r listed target => ?_)
  · obtain ⟨⟨rty, refers, type⟩, _⟩ := refReads_parts all_
    change some rty = some ty at type
    exact fits ty (refers.trans type)
  · obtain ⟨origin, read⟩ := (refReads_parts all_).2 r listed
    rw [target] at read
    exact position.content other read

/-! ## A read at a place its acts name -/

/-- What a read of the value `u` at the place `p` takes of the state and the arrival,
beside that `q` names the place there (`PlaceAt.Names`).

- `root`: below the referent of a parameter, whose version has the parts the contract
  names alone, what `FormalReadAt` says. Of another root there is nothing to ask.
- `through`: below a reference alone, that it is valid, selects one target that resolves,
  and that the read finds it. -/
structure ReadsAt (st : State σ) (a : ArrivalAt σ) (v : SValuation) (q : PlaceAt) (p : Place) (u : Owned) : Prop where
  root : ∀ r, q.root = some r → ∀ d, st.formal? r = some d → FormalReadAt σ st v a r q.path p u d
  through : q.root = none → ∀ ref, q.through = some ref → referenceValid st a v ref = true ∧ ∃ h rty,
    contentIn (evalAll σ v st) (st.canon ref) = some h ∧ (st.tyOf (st.canon ref)).bind σ.referent = some rty ∧
      SelectedSource σ st v a.store ref h rty ∧ TargetKept σ st v ref ∧
      ∀ ty, pathTy σ rty (q.path.canonical st.canon) = some ty → σ.typed u ty = true

/-- The place an act at `q` names is `p`: where the acts know the root its path leads there,
and else the one target the reference selects does. -/
def _root_.Kernel.PlaceAt.Names (q : PlaceAt) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p : Place) : Prop :=
  (∀ r, q.root = some r → placeUnder σ st v r q.path = some p) ∧
    (q.root = none → ∀ ref, q.through = some ref → ∃ t,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        throughPlace σ st v a.store ref t q.path = some p)

theorem _root_.Kernel.PlaceAt.Is.names {q : PlaceAt} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {p : Place}
    (is_ : q.Is st a v p) : q.Names st a v p :=
  ⟨fun r root => (is_.1 r root).1, fun _ ref through => (is_.2 ref through).1⟩

theorem throughPlace_supply {st : State σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (s : Store) (ref : String) (t : RefTarget) (path : SPath) :
    throughPlace σ st (v.supply batch) s ref t path = throughPlace σ st v s ref t path :=
  Writes.throughPlace_val (u := v.supply batch) (v := v) rfl rfl (evalAll_supply v st batch fresh) s ref t path

theorem throughReadPlace_supply {st : State σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (s : Store) (ref : String) (t : RefTarget) (path : SPath) :
    throughReadPlace σ st (v.supply batch) s ref t path = throughReadPlace σ st v s ref t path := by
  have places : (v.supply batch).place = v.place := rfl
  have holds : ∀ memo, RefTarget.selected (v.supply batch) memo t = RefTarget.selected v memo t := fun _ => rfl
  simp only [throughReadPlace, throughPlace_supply fresh, evalAll_supply v st batch fresh, places, holds]

/-- The number is the same under inputs given to values the state does not have. -/
theorem _root_.Kernel.NumberAt.supply {st : State σ} {v : SValuation} {s : Store} {ref ver : String} {t : RefTarget}
    {path : SPath} {w : EntriesWord} (n : NumberAt st v s ref t path ver w) {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) : NumberAt st (v.supply batch) s ref t path ver w := by
  have memo := evalAll_supply v st batch fresh
  exact {
    marked := n.marked
    canonical := n.canonical
    version := n.version
    present := by rw [memo]; exact n.present
    physical := by rw [memo]; exact n.physical
    table := n.table
    immutable := by rw [throughPlace_supply fresh]; exact n.immutable
    source := by rw [memo]; exact n.source }

/-- The read of a place its acts name is taken, and names what the store has there. -/
theorem place_read_from (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {prior : SValuation → Prop} {q : PlaceAt} {name : String} {act : Act σ}
    (reading : q.reading name = some act) (formed : act.formedIn st = true) {p : Place} {u : Owned}
    (got : a.store.get? p = some (.owned u))
    (each : ∀ v, prior v → CoversUnder σ st a v → q.Names st a v p ∧ ReadsAt st a v q p u) :
    ActsTaken σ st [act] a a prior (FromAct st act a a prior) ∧
      ∀ w, FromAct st act a a prior w → contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some (.owned u) := by
  cases root : q.root with
  | some r =>
    simp only [PlaceAt.reading, root, Option.some.injEq] at reading
    subst reading
    have all_ := fun v holds covers =>
      let ⟨is_, reads⟩ := each v holds covers
      root_read_taken laws well formed covers (is_.1 r root) got
        (Option.some_get (by
          have formed := formed
          simp only [Act.formedIn, Bool.and_eq_true] at formed
          have capture := formed.1.2
          unfold State.capturePath at capture
          rw [Bool.and_eq_true] at capture
          exact capture.1)).symm
        (reads.root r root)
    refine ⟨taken_one fun v holds covers => (all_ v holds covers).1, fun w from_ => ?_⟩
    obtain ⟨v, batch, holds, covers, fresh, taken, _, same⟩ := from_
    obtain ⟨content, isVal⟩ := (all_ v holds covers).2 batch fresh taken
    rw [← same _ isVal]
    exact content
  | none =>
    cases through : q.through with
    | none => simp [PlaceAt.reading, root, through] at reading
    | some ref =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reading
      subst reading
      have all_ := fun v holds covers =>
        let ⟨is_, reads⟩ := each v holds covers
        let ⟨valid, _, _, held, refers, selected, kept, fits⟩ := reads.through root ref through
        found_through_read laws well runs covers formed valid held refers selected kept (is_.2 root ref through) got fits
      refine ⟨taken_one fun v holds covers => ⟨[], fun _ _ => rfl, (all_ v holds covers).1⟩, fun w from_ => ?_⟩
      obtain ⟨v, batch, holds, covers, fresh, taken, _, same⟩ := from_
      obtain ⟨⟨_, _, _, t, p1, h, ⟨one, _⟩, place, there, content, _⟩, value, isVal⟩ := all_ v holds covers
      obtain ⟨_, _, _, t', p2, h', ⟨one', _⟩, place', there', content', _⟩ := taken
      have one' : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t'] := by
        rw [evalAll_supply v st batch fresh] at one'
        exact one'
      rw [one] at one'
      cases one'
      rw [throughReadPlace_supply fresh, place] at place'
      cases place'
      rw [there] at there'
      cases there'
      have value : contentIn (evalAll σ v (st.readThrough name ref q.path)) ((st.readThrough name ref q.path).canon name) =
          some (.owned u) := value
      rw [content] at value
      cases value
      rw [← same _ isVal]
      exact content'

theorem place_read (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {prior : SValuation → Prop} {q : PlaceAt} {name : String} {act : Act σ}
    (reading : q.reading name = some act) (formed : act.formedIn st = true) {p : Place} {u : Owned}
    (got : a.store.get? p = some (.owned u))
    (each : ∀ v, prior v → CoversUnder σ st a v → q.Names st a v p ∧ ReadsAt st a v q p u) :
    ∃ last, ActsTaken σ st [act] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some (.owned u) :=
  ⟨_, place_read_from laws well runs reading formed got each⟩

end FormsProof

end Kernel
