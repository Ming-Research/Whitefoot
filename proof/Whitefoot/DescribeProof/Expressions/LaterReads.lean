module

public import Whitefoot.DescribeProof.Expressions.FoundReads
public import Whitefoot.DescribeProof.Expressions.StaysFound
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.Forms.Held

/-!
# A read at a place found before other reads (part L8, #2181)

`found_read` takes the read of a place a row has found, after other acts of the edge
that only read (`steady`). What the walk found is of the state after its own acts, and
`Later` brings it to the state the read is made in. A reference that a binding holds
resolves there by `SelectsReferences`, and one that no binding holds resolves as it did
when the walk made it.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.Extend

section State

variable {σ : StateSetting}

/-- No root holds a reference value that is a temporary. -/
theorem temporary_unheld {st : State σ} {ref : String} (temporary : st.temporaryReference (st.canon ref) = true) :
    st.holdersOf ref = [] := by
  unfold State.temporaryReference at temporary
  obtain ⟨made, unheld⟩ := Bool.and_eq_true_iff.1 temporary
  unfold State.holdersOf
  refine List.filter_eq_nil_iff.2 fun r _ held => ?_
  obtain ⟨root, ver⟩ := r
  dsimp only at held
  rcases Bool.or_eq_true_iff.1 held with one | one
  · cases node : st.node? (st.canon ref) with
    | none =>
      rw [node] at one
      exact Bool.noConfusion (one : false = true)
    | some n =>
      rw [node] at one made
      obtain ⟨_, kind, _⟩ := n
      cases kind with
      | ver _ => exact Bool.noConfusion (made : false = true)
      | val sv =>
        cases sv <;> first
          | exact Bool.noConfusion (made : false = true)
          | exact Bool.noConfusion (one : false = true)
  · cases node : st.node? ver with
    | none =>
      rw [node] at one
      exact Bool.noConfusion (one : false = true)
    | some n =>
      have here := List.all_eq_true.1 unheld n (node?_mem node).1
      rw [node] at one
      obtain ⟨_, kind, _⟩ := n
      cases kind with
      | val _ => exact Bool.noConfusion (one : false = true)
      | ver k =>
        cases k with
        | value y =>
          have same : st.canon ref = y := eq_of_beq (one : (st.canon ref == y) = true)
          have other : (y != st.canon ref) = true := here
          rw [same] at other
          simp at other
        | write old path w =>
          cases path with
          | cons _ _ => exact Bool.noConfusion (one : false = true)
          | nil =>
            cases w with
            | value y =>
              have same : st.canon ref = y := eq_of_beq (one : (st.canon ref == y) = true)
              have other : (y != st.canon ref) = true := here
              rw [same] at other
              simp at other
            | effect => exact Bool.noConfusion (one : false = true)
            | consumed => exact Bool.noConfusion (one : false = true)
        | _ => exact Bool.noConfusion (one : false = true)

/-- What a read of the value `u` at the place takes of the state it is made in, beside
that `q` is the place (`PlaceAt.Is`).

- `root`: `FormalReadAt`, below a parameter's referent.
- `through`: below a reference alone, that the state reads its target, and that the
  value has the type its path leads to. -/
structure ReadsThere (st : State σ) (a : ArrivalAt σ) (v : SValuation) (q : PlaceAt) (p : Place) (u : Owned) :
    Prop where
  root : ∀ r, q.root = some r → ∀ d, st.formal? r = some d → FormalReadAt σ st v a r q.path p u d
  through : q.root = none → ∀ ref, q.through = some ref → st.readsTarget ref = true ∧
    ∀ rty ty, (st.tyOf (st.canon ref)).bind σ.referent = some rty → pathTy σ rty (q.path.canonical st.canon) = some ty →
      σ.typed u ty = true

/-- A place its acts name through a reference is one whose reference has a content, of a
reference type. -/
theorem through_held {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} (place : throughPlace σ st v s ref t path = some p) : ∃ h rty,
      contentIn (evalAll σ v st) (st.canon ref) = some h ∧ (st.tyOf (st.canon ref)).bind σ.referent = some rty := by
  unfold throughPlace at place
  obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
  obtain ⟨h, content, place⟩ := Option.bind_eq_some_iff.1 place
  obtain ⟨rty, refers, _⟩ := Option.bind_eq_some_iff.1 place
  exact ⟨h, rty, content, refers⟩

/-- The same of a read's place, which may be the length of selected entries. -/
theorem through_read_held {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} (place : throughReadPlace σ st v s ref t path = some p) : ∃ h rty,
      contentIn (evalAll σ v st) (st.canon ref) = some h ∧ (st.tyOf (st.canon ref)).bind σ.referent = some rty := by
  rcases orElse_cases place with ordinary | place
  · exact through_held ordinary
  · obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
    obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
    obtain ⟨h, content, place⟩ := Option.bind_eq_some_iff.1 place
    obtain ⟨rty, refers, _⟩ := Option.bind_eq_some_iff.1 place
    exact ⟨h, rty, content, refers⟩

/-- What the read takes, from what the walk found and what is so where the read is. -/
theorem reads_later {S T : State σ} {v w : SValuation} (h : Later S T v w) {a : ArrivalAt σ} {q : PlaceAt} {p : Place}
    {u : Owned} (is_ : q.Is S a v p) (there : ReadsThere T a w q p u)
    (resolves : ∀ ref held t ty, q.root = none → q.through = some ref → T.holdersOf ref ≠ [] →
      heldReferenceValid T a w ref = true → contentIn (evalAll σ w T) (T.canon ref) = some held →
      T.tyOf (T.canon ref) = some t → σ.referent t = some ty → T.readsTarget ref = true →
      SelectedSource σ T w a.store ref held ty ∧ TargetKept σ T w ref) : ReadsAt T a w q p u := by
  refine ⟨there.root, fun root ref through => ?_⟩
  obtain ⟨⟨t, _, place⟩, _, temporary⟩ := is_.2 ref through
  obtain ⟨held, _, content, _⟩ := through_held place
  have known := known_of_content content
  have has_ : S.has (S.canon ref) = true := by
    obtain ⟨n, mem, name⟩ := node_of_content content
    rw [← name]
    exact has_of_mem mem
  obtain ⟨⟨t', _, place'⟩, valid', _⟩ := (is_later h is_).2 ref through
  obtain ⟨held', rty, content', refers⟩ := through_held place'
  obtain ⟨reads, fits⟩ := there.through root ref through
  obtain ⟨tr, type, refers'⟩ := Option.bind_eq_some_iff.1 refers
  refine ⟨valid', held', rty, content', refers, ?_⟩
  suffices both : SelectedSource σ T w a.store ref held' rty ∧ TargetKept σ T w ref from
    ⟨both.1, both.2, fun ty leads => fits rty ty refers leads⟩
  by_cases unheld : T.holdersOf ref = []
  · obtain ⟨tg, one, at_, inputs, _⟩ := resolves_later h known has_ temporary unheld held' tr rty content' type refers'
    refine ⟨⟨tg, one, at_⟩, fun u eq => ?_⟩
    rw [one] at eq
    cases eq
    exact inputs
  · refine resolves ref held' tr rty root through unheld ?_ content' type refers' reads
    unfold referenceValid at valid'
    rcases Bool.or_eq_true_iff.1 valid' with one | one
    · exact one
    · exact absurd (temporary_unheld (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 one).1).1) unheld

end State

section Way

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done mid : List (Act (R.setting src))} {b : ArrivalAt (R.setting src)}

/-- A place a row has found is the place after other acts that only read, and what a read of it
takes is so there. The act to come next is one through the reference where the acts know no
root of the place, so the state knows the reference's targets (`known`). -/
theorem found_later (laws : StateLaws (R.setting src)) (well : st0.WellFormed = true)
    (selects : SelectsReferences R src env start m prior) (along : Along R src m prior s f st0 inputs done b held)
    {q : PlaceAt} {place : Place}
    (is_ : ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) b v →
      q.Is (st0.applyAll done) b v place)
    (still : ∀ act ∈ mid, steady act = true) {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (st0.applyAll done) mid b b held out) {act : Act (R.setting src)}
    (edge : OnEdge R src f st0 (done ++ mid ++ [act])) (formed : st0.actsFormed (done ++ mid) = true)
    (known : q.root = none → ∀ ref, q.through = some ref → (st0.applyAll (done ++ mid)).placesKnown ref = true)
    {w : SValuation} (holds : out w) (covers : CoversUnder (R.setting src) (st0.applyAll (done ++ mid)) b w) :
    q.Is (st0.applyAll (done ++ mid)) b w place ∧ ∀ {u : Owned},
      ReadsThere (st0.applyAll (done ++ mid)) b w q place u → ReadsAt (st0.applyAll (done ++ mid)) b w q place u := by
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨formedDone, formedMid⟩ := formed
  have wellDone := acts_wellFormed laws well formedDone
  have way := along.step taken fun _ => rfl
  obtain ⟨after, listed⟩ := edge
  have covers' := covers
  rw [State.applyAll_append] at covers'
  obtain ⟨v, holds', before, later⟩ := later_of_acts laws taken wellDone formedMid still w holds covers'
  rw [← State.applyAll_append] at later
  have is_ := is_ v holds' before
  refine ⟨is_later later is_, fun there => reads_later later is_ there
    fun ref h t ty root through holders valid content type refers _ => ?_⟩
  exact (selects s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs along.stands st0
    (done ++ mid ++ [act] ++ after) (done ++ mid) ([act] ++ after) listed along.state (List.append_assoc _ _ _) b out
    way.taken w holds covers).1 ref h t ty content type refers (known root ref through)
      (.held _ _ _ _ _ valid holders)

/-- The state knows the targets of a reference that a read it forms goes through. -/
theorem reading_known {σ : StateSetting} {st : State σ} {q : PlaceAt} {name : String} {act : Act σ} (reading : q.reading name = some act)
    (formed : act.formedIn st = true) (root : q.root = none) (ref : String) (through : q.through = some ref) :
    st.placesKnown ref = true := by
  simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reading
  subst reading
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  exact formed.2

/-- The read of a place a row has found is taken after other acts that only read, and
names what the store has there. -/
theorem found_read (laws : StateLaws (R.setting src)) (well : st0.WellFormed = true)
    (selects : SelectsReferences R src env start m prior) (along : Along R src m prior s f st0 inputs done b held)
    {q : PlaceAt} {place : Place}
    (is_ : ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) b v →
      q.Is (st0.applyAll done) b v place)
    (still : ∀ act ∈ mid, steady act = true) {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (st0.applyAll done) mid b b held out) {name : String}
    {act : Act (R.setting src)} (reading : q.reading name = some act)
    (edge : OnEdge R src f st0 (done ++ mid ++ [act])) (formed : st0.actsFormed (done ++ mid ++ [act]) = true)
    (runs : RunsListed (R.setting src) (st0.applyAll (done ++ mid))) {u : Owned}
    (got : b.store.get? place = some (.owned u))
    (there : ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ mid)) b w →
      ReadsThere (st0.applyAll (done ++ mid)) b w q place u) :
    ∃ last, ActsTaken (R.setting src) (st0.applyAll (done ++ mid)) [act] b b out last ∧
      ∀ w, last w → contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ mid ++ [act])))
        ((st0.applyAll (done ++ mid ++ [act])).canon name) = some (.owned u) := by
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨formed, formedAct⟩ := formed
  have wellMid := acts_wellFormed laws well formed
  have one : act.formedIn (st0.applyAll (done ++ mid)) = true := by
    simpa only [State.actsFormed, Bool.and_true] using formedAct
  have both := place_read laws wellMid runs (prior := out) reading one got fun w holds covers =>
    let ⟨is_, reads⟩ := found_later laws well selects along is_ still taken edge formed (reading_known reading one)
      holds covers
    ⟨is_.names, reads (there w holds covers)⟩
  obtain ⟨last, acts, content⟩ := both
  refine ⟨last, acts, fun w holds => ?_⟩
  rw [State.applyAll_append st0 (done ++ mid)]
  exact content w holds

end Way

end FormsProof

end Kernel
