module

public import Whitefoot.DescribeProof.Expressions.FoundRuns
public import Whitefoot.DescribeProof.Expressions.KnownMeasures
public import Whitefoot.DescribeProof.Expressions.LaterReads
public import Whitefoot.DescribeProof.Expressions.ThroughMeasures

/-!
# A place found before other reads, and what is made of it (part L8, #2181)

A row that has found a place reads it, reads a measure there, or forms a reference to
it or to a run of its elements. Each is one act, which this file takes as `place_read`
takes the read, for every valuation the acts before it admit:

- `place_measured`: a measure at the place.
- `place_formed`: a reference to the place.
- `run_named`, `slice_named`: a reference to a run of elements.
- `length_named`: the length of such a run.
- `entries_formed`, `number_place_read`: a reference to the length of selected entries,
  and the read through one.

`found_then` puts such an act after others that only read (`steady`), as `found_read`
does for the read: what the walk found is brought to the state the act is made in.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section State

variable {σ : StateSetting}

/-! ## The values an act has as input -/

/-- What the state has is the same under inputs given to values it does not have. -/
theorem Later.supply {st : State σ} {v : SValuation} (well : st.WellFormed = true)
    {batch : List (String × Option Held)} (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) :
    Later st st v (v.supply batch) :=
  ⟨well, well, .refl st, fun _ _ => rfl, fun n _ => by rw [evalAll_supply v st batch fresh], rfl, rfl⟩

/-- An act is taken where each valuation admitted before it takes it with some inputs of
its own, and what its name stands for has the property `P` where it has it with whatever
inputs the act is taken. -/
theorem act_named {st : State σ} {act : Act σ} {name : String} {a : ArrivalAt σ} {prior : SValuation → Prop}
    (P : Option Held → Prop)
    (each : ∀ v, prior v → CoversUnder σ st a v →
      (∃ batch : List (String × Option Held), (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧
        ActTaken σ st (v.supply batch) a a act) ∧
      ∀ batch : List (String × Option Held), (∀ n ∈ st.nodes, batch.lookup n.name = none) →
        ActTaken σ st (v.supply batch) a a act →
        P (contentIn (evalAll σ (v.supply batch) (st.perform act)) ((st.perform act).canon name)) ∧
          (st.perform act).isVal ((st.perform act).canon name) = true)
    (permit : ExchangeOrigin.Permit st act a a prior := by exact .ordinary trivial) :
    ∃ last, ActsTaken σ st [act] a a prior last ∧
      ∀ w, last w → P (contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name)) := by
  refine ⟨_, taken_one (fun v holds covers => (each v holds covers).1) permit, fun w from_ => ?_⟩
  obtain ⟨v, batch, holds, covers, fresh, taken, _, same⟩ := from_
  obtain ⟨has_, isVal⟩ := (each v holds covers).2 batch fresh taken
  rw [← same _ isVal]
  exact has_

/-- `act_named` for an act that has no input of its own. -/
theorem act_named_plain {st : State σ} {act : Act σ} {name : String} {a : ArrivalAt σ} {prior : SValuation → Prop}
    (P : Option Held → Prop)
    (each : ∀ v, prior v → CoversUnder σ st a v → ∀ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) → ActTaken σ st (v.supply batch) a a act ∧
        P (contentIn (evalAll σ (v.supply batch) (st.perform act)) ((st.perform act).canon name)) ∧
          (st.perform act).isVal ((st.perform act).canon name) = true)
    (permit : ExchangeOrigin.Permit st act a a prior := by exact .ordinary trivial) :
    ∃ last, ActsTaken σ st [act] a a prior last ∧
      ∀ w, last w → P (contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name)) :=
  act_named P (fun v holds covers =>
    ⟨⟨[], fun _ _ => rfl, (each v holds covers [] fun _ _ => rfl).1⟩,
      fun batch fresh _ => (each v holds covers batch fresh).2⟩) permit

/-! ## The length of selected entries -/

/-- The number is found the same under inputs given to values the state does not have. -/
theorem _root_.Kernel.NumberFound.supply {st : State σ} {a : ArrivalAt σ} {v : SValuation} {ref ver : String}
    {path : SPath} {t : RefTarget} {w : EntriesWord} (found : NumberFound st a v ref path t ver w)
    (well : st.WellFormed = true) {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) : NumberFound st a (v.supply batch) ref path t ver w := by
  have later : Later st st v (v.supply batch) := .supply well fresh
  obtain ⟨h, _, held, _⟩ := found.number.physical
  obtain ⟨n, mem, called⟩ := node_of_content held
  have known := known_of_content held
  have has_ : st.has (st.canon ref) = true := by rw [← called]; exact has_of_mem mem
  exact {
    one := by rw [filter_later later known has_]; exact found.one
    valid := valid_later later known has_ found.valid
    resolves := selects_later later known has_ found.resolves
    other := found.other
    recorded := found.recorded
    number := found.number.supply fresh }

/-- The read of a place that is the length of selected entries is taken, and names the
number the store has in the map's table, which the version gives too. -/
theorem number_place_read_from (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {a : ArrivalAt σ} {prior : SValuation → Prop} {q : PlaceAt} {name : String} {act : Act σ}
    (reading : q.reading name = some act) (formed : act.formedIn st = true) {p : Place} {u : Owned}
    (got : a.store.get? p = some (.owned u))
    (each : ∀ v, prior v → CoversUnder σ st a v → ∃ w : EntriesWord, w.place = p ∧ w.value = u ∧
      q.IsNumber st a v w ∧ ∀ ref, q.through = some ref → TargetKept σ st v ref ∧
        ∀ ty, (st.tyOf (st.canon ref)).bind σ.referent = some ty → σ.typed u ty = true) :
    ActsTaken σ st [act] a a prior (FromAct st act a a prior) ∧
      ∀ w, FromAct st act a a prior w → contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some (.owned u) := by
  suffices all : ∀ v, prior v → CoversUnder σ st a v → ∀ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) → ActTaken σ st (v.supply batch) a a act ∧
        contentIn (evalAll σ (v.supply batch) (st.perform act)) ((st.perform act).canon name) = some (.owned u) ∧
        (st.perform act).isVal ((st.perform act).canon name) = true by
    refine ⟨taken_one (fun v holds covers => ⟨[], fun _ _ => rfl, (all v holds covers [] fun _ _ => rfl).1⟩)
      (.ordinary (ExchangeOrigin.reading_ordinary reading _ _ _)), ?_⟩
    rintro w ⟨v, batch, holds, covers, fresh, _, _, same⟩
    obtain ⟨_, content, value⟩ := all v holds covers batch fresh
    exact (same _ value).symm.trans content
  intro v holds covers batch fresh
  obtain ⟨w, at_, value, ⟨root, empty, ref, through, t, ver, _, found⟩, there⟩ := each v holds covers
  simp only [PlaceAt.reading, root, through, empty, Option.map_some, Option.some.injEq] at reading
  subst reading
  obtain ⟨kept, fits⟩ := there ref through
  subst value
  subst at_
  have later := found.supply well fresh
  exact number_read laws well (coversUnder_supply batch fresh covers) formed later.valid later.one
    (fun t' one => kept t' (by
      rw [later.one] at one
      cases one
      exact found.one)) later.other later.number got fits

theorem number_place_read (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {a : ArrivalAt σ} {prior : SValuation → Prop} {q : PlaceAt} {name : String} {act : Act σ}
    (reading : q.reading name = some act) (formed : act.formedIn st = true) {p : Place} {u : Owned}
    (got : a.store.get? p = some (.owned u))
    (each : ∀ v, prior v → CoversUnder σ st a v → ∃ w : EntriesWord, w.place = p ∧ w.value = u ∧
      q.IsNumber st a v w ∧ ∀ ref, q.through = some ref → TargetKept σ st v ref ∧
        ∀ ty, (st.tyOf (st.canon ref)).bind σ.referent = some ty → σ.typed u ty = true) :
    ∃ last, ActsTaken σ st [act] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some (.owned u) :=
  ⟨_, number_place_read_from laws well reading formed got each⟩

/-- The one input of an act is of a name the state does not have. -/
theorem own_fresh {st : State σ} {name : String} (new : st.fresh name = true) (h : Held) :
    ∀ n ∈ st.nodes, ([(name, some h)] : List (String × Option Held)).lookup n.name = none := by
  intro n inside
  have other : (n.name == name) = false := by simpa using not_named (fresh_parts new).1 inside
  rw [List.lookup_cons, other]
  rfl

theorem own_given (v : SValuation) (name : String) (h : Held) : (v.supply [(name, some h)]).own name = some h := by
  simp [SValuation.supply]

/-- A reference its place is reached through has a content, and the state has it. -/
theorem through_known {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} (place : throughPlace σ st v s ref t path = some p) :
    Known st ref ∧ st.has (st.canon ref) = true := by
  obtain ⟨h, _, content, _⟩ := through_held place
  obtain ⟨n, mem, name⟩ := node_of_content content
  exact ⟨known_of_content content, by rw [← name]; exact has_of_mem mem⟩

/-! ## A measure -/

/-- The act that reads the measure `m` at the place, named `name`. -/
def _root_.Kernel.PlaceAt.measuring (q : PlaceAt) (name m : String) : Option (Act σ) :=
  match q.root with
  | some root => some (.measureAt name root q.path m)
  | none => q.through.map fun ref => .measureThrough name ref q.path m

/-- The version of the one root a measure at the place is read of is typed: the root the acts
know to be a parameter's referent, or else that of the target the reference selects. -/
def _root_.Kernel.PlaceAt.Based (q : PlaceAt) (st : State σ) (v : SValuation) : Prop :=
  (∀ r, q.root = some r → st.formal? r ≠ none → VersionTyped st v r) ∧
    (q.root = none → ∀ ref t, q.through = some ref →
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] → VersionTyped st v t.root)

/-- What reading the measure `m` of the value `u` at the place takes of the state: what
a read of the place does, what the version it reads holds (`PlaceAt.Based`), and that the path
leads to the type `ty`, of which `u` has the measure `z`. -/
structure MeasuresAt (st : State σ) (a : ArrivalAt σ) (v : SValuation) (q : PlaceAt) (p : Place) (u : Owned)
    (ty : σ.Ty) : Prop where
  reads : ReadsAt st a v q p u
  based : q.Based st v
  root : ∀ r, q.root = some r → st.versionType r q.path = some ty
  through : q.root = none → ∀ ref rty, q.through = some ref → (st.tyOf (st.canon ref)).bind σ.referent = some rty →
    pathTy σ rty (q.path.canonical st.canon) = some ty

/-- The measure at a place its acts name is taken, and names the measure of what the
store has there. -/
theorem place_measured (laws : StateLaws σ)
    (counts : ∀ z : Int, inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true →
      σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st) {a : ArrivalAt σ} {prior : SValuation → Prop}
    {q : PlaceAt} {name m : String} {act : Act σ} (measuring : q.measuring name m = some act)
    (formed : act.formedIn st = true) {p : Place} {u : Owned} (got : a.store.get? p = some (.owned u)) {ty : σ.Ty}
    (typed : σ.typed u ty = true) (measured : σ.hasMeasure ty m = true) {z : Int} (value : σ.measure ty m u = some z)
    (each : ∀ v, prior v → CoversUnder σ st a v → q.Is st a v p ∧ MeasuresAt st a v q p u ty) :
    ∃ last, ActsTaken σ st [act] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) =
        some (.owned (.int 64 false z)) := by
  cases root : q.root with
  | some r =>
    simp only [PlaceAt.measuring, root, Option.some.injEq] at measuring
    subst measuring
    refine act_named (fun x => x = some (.owned (.int 64 false z))) fun v holds covers => ?_
    obtain ⟨is_, there⟩ := each v holds covers
    have valid : formalValid st a r = true := by
      cases formal : st.formal? r with
      | none =>
        unfold formalValid
        rw [formal]
        rfl
      | some d => exact (there.reads.root r root d formal).valid
    obtain ⟨taken, z', value', names⟩ := measure_at_taken laws counts well formed covers (is_.1 r root).1 got
      (there.root r root) typed measured valid (there.reads.root r root) (there.based.1 r root)
    rw [value] at value'
    cases value'
    exact ⟨taken, names⟩
  | none =>
    cases through : q.through with
    | none => simp [PlaceAt.measuring, root, through] at measuring
    | some ref =>
      simp only [PlaceAt.measuring, root, through, Option.map_some, Option.some.injEq] at measuring
      subst measuring
      refine act_named_plain (fun x => x = some (.owned (.int 64 false z))) fun v holds covers batch fresh => ?_
      obtain ⟨is_, there⟩ := each v holds covers
      have later : Later st st v (v.supply batch) := .supply well fresh
      obtain ⟨valid, h, rty, held, refers, selected, kept, _⟩ := there.reads.through root ref through
      obtain ⟨⟨_, _, place⟩, _, _⟩ := is_.2 ref through
      obtain ⟨known, has_⟩ := through_known place
      have leads := there.through root ref rty through refers
      obtain ⟨taken, ty', z', type, value', content, isVal⟩ := through_measure_taken laws counts well runs
        (coversUnder_supply batch fresh covers) formed (valid_later later known has_ valid)
        (by rw [evalAll_supply v st batch fresh]; exact held) refers (source_later later known has_ selected)
        (kept_later later known has_ kept) ((is_later later is_).2 ref through).1 got
        (fun t one => (there.based.2 root ref t through (by
          rw [← filter_later later known has_]
          exact one)).supply fresh)
        (fun ty' type => by
          rw [leads] at type
          cases type
          exact ⟨typed, measured⟩)
      rw [leads] at type
      cases type
      rw [value] at value'
      cases value'
      exact ⟨taken, content, isVal⟩

/-! ## A reference to the place -/

/-- What forming a reference to the place takes of the state, beside that `q` is the
place there. The reference carries the key sets `keys` [REF-2].

- `root`: below a root, that a parameter's binding is valid and its path leads where the
  contract's does, below the store's tags. A root as a whole has a value. Its paths are selected through a
  reference with those key sets, which is what the state has as the root's projection.
- `through`: below a reference alone, that it is valid, and of the target it selects that
  its root's projection is the state's, where the reference is to a place itself. The
  reference carries those key sets, and so does what the target is an address from: its
  root's projection, or the run whose element it is. The place it leads to is below the
  store's tags. -/
structure FormsAt (st : State σ) (a : ArrivalAt σ) (v : SValuation) (q : PlaceAt) (keys : List Place) : Prop where
  counted : PathCounted σ st v q.path
  root : ∀ r, q.root = some r → formalValid st a r = true ∧ leadsAlike σ st v a r q.path = true ∧
    (q.path = [] → st.projectionOf r = none → ∃ V, (st.rootVer r).bind (contentValue (evalAll σ v st)) = some V) ∧
    rootKeys st a r = keys ∧
    (∀ ref, st.projectionOf r = some ref → ((contentIn (evalAll σ v st) ref).map Held.selectors).getD [] = keys) ∧
    tagsAlike σ st v a r ((placeUnder σ st v r q.path).map (.ref · [])) = true
  through : q.root = none → ∀ ref, q.through = some ref → referenceValid st a v ref = true ∧
    (contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors = some keys ∧
    ∀ t ∈ st.targetsOf st.nodes.length ref, t.selected v (evalAll σ v st) = true →
      (t.capture.isRun = false → t.capture.isSaved = false → t.projection = st.projectionOf t.root) ∧
      (t.path ++ q.path = [] → st.projectionOf t.root = none →
        ∃ V, (st.rootVer t.root).bind (contentValue (evalAll σ v st)) = some V) ∧
      (∀ own : Option Held, (own.map Held.selectors).getD [] = keys →
        partKeys st (evalAll σ v st) (st.canon ref) own t = keys) ∧
      ∀ p, throughPlace σ st v a.store ref t q.path = some p → tagsAlike σ st v a t.root (some (.ref p [])) = true

theorem tagsAlike_supply {st : State σ} {a : ArrivalAt σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (root : String) (held : Option Held) :
    tagsAlike σ st (v.supply batch) a root held = tagsAlike σ st v a root held := by
  unfold tagsAlike
  rw [evalAll_supply v st batch fresh]
  rfl

/-- Fresh inputs change no subscript of a path. -/
theorem counted_supply {st : State σ} {v : SValuation} {path : SPath} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (h : PathCounted σ st v path) :
    PathCounted σ st (v.supply batch) path := by
  unfold PathCounted
  rw [evalAll_supply v st batch fresh]
  exact h

/-- A reference to a place its acts name is formed, and names the place with the key sets
its root or the reference it is formed through has. A place that is the length of
selected entries is formed through the reference to it, with its key sets. -/
theorem place_formed (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {prior : SValuation → Prop} {q : PlaceAt} {name : String} {ty : σ.Ty} {act : Act σ}
    (forming : q.forming name ty = some act) (formed : act.formedIn st = true) {p : Place} {keys : List Place}
    (each : ∀ v, prior v → CoversUnder σ st a v → (q.Is st a v p ∧ FormsAt st a v q keys) ∨
      ∃ w : EntriesWord, w.place = p ∧ w.keys = keys ∧ q.IsNumber st a v w) :
    ∃ last, ActsTaken σ st [act] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some (.ref p keys) := by
  cases root : q.root with
  | some r =>
    simp only [PlaceAt.forming, PlaceAt.formationRoot, root, Option.some.injEq] at forming
    subst forming
    have new : st.fresh name = true := by
      have formed := formed
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      exact formed.1.1
    refine act_named (fun x => x = some (.ref p keys)) fun v holds covers => ?_
    rcases each v holds covers with ⟨is_, there⟩ | ⟨_, _, _, unknown, _⟩
    rotate_left
    · exact absurd (root.symm.trans unknown) (by simp)
    obtain ⟨valid, alike, whole, rooted, read, tags⟩ := there.root r root
    rw [(is_.1 r root).1] at tags
    have given_ := fun (batch : List (String × Option Held)) (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) =>
      form_taken (v := v.supply batch) laws well formed (by rw [placeUnder_supply fresh]; exact (is_.1 r root).1) valid
        (by
          unfold leadsAlike at alike ⊢
          rw [placeUnder_supply fresh, formalPlace_supply fresh]
          exact alike)
        (by rw [evalAll_supply v st batch fresh]; exact whole) (by rw [tagsAlike_supply fresh]; exact tags)
        (counted_supply fresh there.counted)
    refine ⟨⟨[(name, some (.ref p keys))], own_fresh new _,
        (given_ [(name, some (.ref p keys))] (own_fresh new _)).1.2 ?_⟩,
      fun batch fresh taken => ?_⟩
    · rw [rooted]
      exact keysHeld_eq (by rw [evalAll_supply v st _ (own_fresh new _)]; exact read)
          (congrArg (fun own => (Option.map Held.selectors own).getD []) (own_given v name _))
    · obtain ⟨iff_, content, isVal⟩ := given_ batch fresh
      exact ⟨content.trans (congrArg (fun ks => some (Held.ref p ks)) ((iff_.1 taken).trans rooted)), isVal⟩
  | none =>
    cases through : q.through with
    | none => simp [PlaceAt.forming, PlaceAt.formationRoot, root, through] at forming
    | some ref =>
      simp only [PlaceAt.forming, PlaceAt.formationRoot, root, through, Option.map_some, Option.some.injEq] at forming
      subst forming
      have new : st.fresh name = true := by
        have formed := formed
        simp only [Act.formedIn, Bool.and_eq_true] at formed
        exact formed.1.1.1.1.1
      refine act_named (fun x => x = some (.ref p keys)) fun v holds covers => ?_
      rcases each v holds covers with ⟨is_, there⟩ | ⟨w, at_, carried, _, empty, ref', through', t, ver, _, found⟩
      rotate_left
      · cases through.symm.trans through'
        rw [← empty] at found
        have given_ := fun (batch : List (String × Option Held)) (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) =>
          number_form (v := v.supply batch) laws well formed (found.supply well fresh)
            (by rw [empty]; exact counted_nil)
        exact ⟨⟨[], fun _ _ => rfl, (given_ [] fun _ _ => rfl).1⟩, fun batch fresh _ =>
          ⟨(given_ batch fresh).2.1.trans (by show some (Held.ref w.place w.keys) = _; rw [at_, carried]),
            (given_ batch fresh).2.2⟩⟩
      obtain ⟨valid, carried, of_⟩ := there.through root ref through
      obtain ⟨⟨t, one, place⟩, _, _⟩ := is_.2 ref through
      obtain ⟨known, has_⟩ := through_known place
      have inside : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
        rw [one]
        exact List.mem_singleton_self t
      obtain ⟨listed, chosen⟩ := List.mem_filter.1 inside
      obtain ⟨recorded, whole, keyed, tags⟩ := of_ t listed chosen
      have given_ := fun (batch : List (String × Option Held)) (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) =>
        have later : Later st st v (v.supply batch) := .supply well fresh
        refPart_taken (v := v.supply batch) laws well formed (t := t) (p := p)
          (by rw [filter_later later known has_]; exact one) (by rw [throughPlace_supply fresh]; exact place)
          (valid_later later known has_ valid) recorded (targetsOf_ok (wellFormed_iff.1 well) _ _ t listed).operands
          (by rw [evalAll_supply v st batch fresh]; exact whole) (by rw [tagsAlike_supply fresh]; exact tags p place)
          (by rw [evalAll_supply v st batch fresh]; exact carried) (counted_supply fresh there.counted)
      refine ⟨⟨[(name, some (.ref p keys))], own_fresh new _,
        (given_ [(name, some (.ref p keys))] (own_fresh new _)).1.2 ?_⟩,
        fun batch fresh taken => ?_⟩
      · rw [evalAll_supply v st _ (own_fresh new _)]
        exact keyed _
          (congrArg (fun own => (Option.map Held.selectors own).getD []) (own_given v name _))
      · obtain ⟨iff_, content, isVal⟩ := given_ batch fresh
        exact ⟨content.trans (congrArg (fun ks => some (Held.ref p ks)) (iff_.1 taken)), isVal⟩

/-- A reference to the length of selected entries is formed below the selection a
reference holds, and names the map's number with the selection's key sets. -/
theorem entries_formed (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {prior : SValuation → Prop} {name ref : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true) {m : Place} {es ks : List Place}
    (each : ∀ v, prior v → CoversUnder σ st a v → path = [.field "len"] ∧
      contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks) ∧ EntriesFacts st a v ref m es ks) :
    ∃ last, ActsTaken σ st [.refPart name ref path ty] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform (.refPart name ref path ty)))
        ((st.perform (.refPart name ref path ty)).canon name) =
          some (.ref (m.below [Layout.lengths, es.length]) ks) := by
  refine act_named_plain (fun x => x = some (.ref (m.below [Layout.lengths, es.length]) ks))
    fun v holds covers batch fresh => ?_
  obtain ⟨rfl, content, facts⟩ := each v holds covers
  obtain ⟨_, _, found⟩ := entries_found well formed content facts
  exact number_form (v := v.supply batch) laws well formed (found.supply well fresh) (counted_field "len")

/-! ## A reference to a run of elements -/

theorem runBase_supply {st : State σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (a : ArrivalAt σ) (ver : String) (p : Place) (source : Held)
    (path : SPath) : runBase σ st (v.supply batch) a ver p source path = runBase σ st v a ver p source path := by
  unfold runBase
  rw [evalAll_supply v st batch fresh]

theorem leadsAlike_supply {st : State σ} {a : ArrivalAt σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (root : String) (path : SPath) :
    leadsAlike σ st (v.supply batch) a root path = leadsAlike σ st v a root path := by
  unfold leadsAlike placeUnder formalPlace placeAtPath rangeAddress
  rw [evalAll_supply v st batch fresh]
  rfl

theorem runInVersion_supply {st : State σ} {a : ArrivalAt σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (root : String) (run : Option Held) :
    runInVersion σ st (v.supply batch) a root run = runInVersion σ st v a root run := by
  unfold runInVersion
  rw [tagsAlike_supply fresh]
  rw [evalAll_supply v st batch fresh]
  rfl

/-- A run formed below a root is taken, its value being the run the selector gives at the
storage the root's path leads to, and names it (`formRange_taken`). -/
theorem run_named (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {prior : SValuation → Prop} {name len root lo hi : String} {path : SPath} {ty : σ.Ty} {mode : RangeMode}
    {parent : Option String}
    (formed : (Act.formRange name len root path ty (.interval mode lo hi parent) (.sub (.name hi) (.name lo)) :
      Act σ).formedIn st = true) {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc) {target base el : σ.Ty}
    (refers : σ.referent ty = some target) (elements : σ.element target = some el)
    (type : st.versionType root path = some base) (element : σ.element base = some el)
    (holds : parent = none → ∃ w, σ.typed w base = true) {p b : Place} {source : Held} (at_ : a.place root = some p)
    (from_ : rootSource st a root = some source) {r : RunBase} {es ks : List Place}
    (captured : captureTyped σ target (some mode) a.store b (.range r es ks) = true)
    (counted : σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true)
    (each : ∀ v, prior v → CoversUnder σ st a v →
      (∀ ver, st.rootVer root = some ver → runBase σ st v a ver p source (path.canonical st.canon) = some b) ∧
      selectionAt tc a.store b base (contentIn (evalAll σ v st))
        (.interval mode (st.canon lo) (st.canon hi) (parent.map st.canon)) source.selectors =
          some (.range r es ks) ∧
      (∀ x, parent = some x → validReferenceSource st a (evalAll σ v st) (st.canon x) true = true) ∧
      (parent = none →
        leadsAlike σ st v a root path = true ∧ runInVersion σ st v a root (some (.range r es ks)) = true) ∧
      PathCounted σ st v path) :
    ∃ last, ActsTaken σ st
        [.formRange name len root path ty (.interval mode lo hi parent) (.sub (.name hi) (.name lo))] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform
          (.formRange name len root path ty (.interval mode lo hi parent) (.sub (.name hi) (.name lo)))))
        ((st.perform (.formRange name len root path ty (.interval mode lo hi parent)
          (.sub (.name hi) (.name lo)))).canon name) = some (.range r es ks) := by
  have new : st.fresh name = true := by
    have formed := formed
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.1.1.1.1.1
  obtain ⟨ver, t0, atVer, typeVer, pathType⟩ := versionType_spec type
  have here : ((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)) = some base := by
    rw [typeVer, Option.bind_some, pathTy_canonical]
    exact pathType
  refine act_named (fun x => x = some (.range r es ks)) fun v admitted covers => ?_
  obtain ⟨leads, selects, parentValid, within, indexed⟩ := each v admitted covers
  have given_ := fun (batch : List (String × Option Held)) (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none)
      (own : (v.supply batch).own name = some (.range r es ks)) =>
    formRange_taken (v := v.supply batch) laws well (coversUnder_supply batch fresh covers) formed cells refers elements
      type element holds at_ from_ (fun ver at_ => by rw [runBase_supply fresh]; exact leads ver at_)
      (by rw [evalAll_supply v st batch fresh]; exact selects) captured
      (by rw [evalAll_supply v st batch fresh]; exact parentValid)
      (fun none_ => by rw [leadsAlike_supply fresh, runInVersion_supply fresh]; exact within none_) counted own
      (counted_supply fresh indexed)
  refine ⟨⟨_, own_fresh new _, (given_ _ (own_fresh new _) (own_given v name _)).1⟩, fun batch fresh taken => ?_⟩
  refine (given_ batch fresh ?_).2
  obtain ⟨_, _, ranged, _⟩ := taken
  obtain ⟨tc', ver', base', p', source', b', g, cells', atVer', here', at', from', leads', selects', own⟩ :=
    rangeAt_parts ranged
  rw [cells] at cells'
  cases cells'
  rw [atVer] at atVer'
  cases atVer'
  rw [here] at here'
  cases here'
  rw [at_] at at'
  cases at'
  rw [from_] at from'
  cases from'
  rw [runBase_supply fresh, leads ver atVer] at leads'
  cases leads'
  rw [evalAll_supply v st batch fresh] at selects'
  have selected := selects'.symm.trans selects
  rw [own.1]
  exact selected

/-- A run taken of what another reference refers to is taken, and names the run the
endpoints select there (`slice_taken`). -/
theorem slice_named (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {prior : SValuation → Prop} {name len ref lo hi : String} {ty : σ.Ty} {mode : RangeMode}
    (formed : (Act.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) : Act σ).formedIn st = true)
    {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc) {target : σ.Ty} (refers : σ.referent ty = some target)
    {r : RunBase} {es ks : List Place}
    (captured : captureTyped σ target (some mode) a.store r (.range r es ks) = true)
    (counted : σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true)
    (each : ∀ v, prior v → CoversUnder σ st a v →
      (∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        ∀ p ps, contentIn (evalAll σ v st) (st.canon ref) = some (.ref p ps) →
          runInVersion σ st v a t.root (some (.range r es ks)) = true) ∧
      referenceValid st a v ref = true ∧
      runPartOf tc a.store ((st.tyOf (st.canon ref)).bind σ.referent) mode (contentIn (evalAll σ v st))
        (st.canon ref) (st.canon lo) (st.canon hi) = some (.range r es ks) ∧
      ∀ p ps, contentIn (evalAll σ v st) (st.canon ref) = some (.ref p ps) → ∃ base el,
        (st.tyOf (st.canon ref)).bind σ.referent = some base ∧ σ.element base = some el ∧ σ.element target = some el ∧
          ∃ w, σ.typed w base = true) :
    ∃ last, ActsTaken σ st [.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)))))
        ((st.perform (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)))).canon name) =
          some (.range r es ks) := by
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨new, _⟩, _⟩, reads⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := parts
  have has_ : st.has (st.canon ref) = true := StateProof.has_of_isVal reads
  have known : Known st ref := by
    cases alias_ : st.aliases.lookup ref with
    | some z => exact .inr (by rw [alias_]; rfl)
    | none =>
      refine .inl ?_
      rw [← canon_unaliased (st := st) (x := ref) alias_]
      exact has_
  refine act_named (fun x => x = some (.range r es ks)) fun v admitted covers => ?_
  obtain ⟨⟨t, one, within⟩, valid, selects, place⟩ := each v admitted covers
  have given_ := fun (batch : List (String × Option Held)) (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none)
      (own : (v.supply batch).own name = some (.range r es ks)) =>
    have later : Later st st v (v.supply batch) := .supply well fresh
    slice_taken (v := v.supply batch) laws well formed cells refers (t := t)
      (by rw [filter_later later known has_]; exact one) (valid_later later known has_ valid)
      (by rw [evalAll_supply v st batch fresh]; exact selects) captured
      (by rw [evalAll_supply v st batch fresh]; exact place)
      (by rw [evalAll_supply v st batch fresh, runInVersion_supply fresh]; exact within) counted own
  refine ⟨⟨_, own_fresh new _, (given_ _ (own_fresh new _) (own_given v name _)).1⟩, fun batch fresh taken => ?_⟩
  refine (given_ batch fresh ?_).2
  obtain ⟨_, _, sliced, _⟩ := taken
  unfold sliceAt at sliced
  dsimp only at sliced
  rw [cells, Option.bind_some, evalAll_supply v st batch fresh, selects, refers] at sliced
  dsimp only at sliced
  simp only [Bool.and_eq_true] at sliced
  exact sameHeld_eq sliced.1.2

/-- The length of a run a reference names is taken, and names the number of its elements. -/
theorem length_named (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {prior : SValuation → Prop} {name ref : String} (formed : (Act.lengthOf name ref : Act σ).formedIn st = true)
    {r : RunBase} {es ks : List Place}
    (counted : σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true)
    (each : ∀ v, prior v → CoversUnder σ st a v → referenceValid st a v ref = true ∧
      contentIn (evalAll σ v st) (st.canon ref) = some (.range r es ks)) :
    ∃ last, ActsTaken σ st [.lengthOf name ref] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform (.lengthOf name ref)))
        ((st.perform (.lengthOf name ref)).canon name) = some (.owned (.int 64 false (Int.ofNat es.length))) := by
  refine act_named_plain (fun x => x = some (.owned (.int 64 false (Int.ofNat es.length))))
    fun v holds covers batch fresh => ?_
  obtain ⟨valid, held⟩ := each v holds covers
  have later : Later st st v (v.supply batch) := .supply well fresh
  obtain ⟨n, mem, called⟩ := node_of_content held
  exact lengthOf_taken (v := v.supply batch) laws well formed
    (valid_later later (known_of_content held) (by rw [← called]; exact has_of_mem mem) valid)
    (by rw [evalAll_supply v st batch fresh]; exact held) counted

/-! ## After other acts that only read -/

/-- What an act takes of the state it is made in, it may take of the state a walk before
it left, brought over the acts between, which only read. -/
theorem found_then (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {mid : List (Act σ)} {act : Act σ}
    {a b : ArrivalAt σ} {held out : SValuation → Prop} (still : ∀ one ∈ mid, steady one = true)
    (taken : ActsTaken σ st mid a b held out) (formed : st.actsFormed (mid ++ [act]) = true) {Q : SValuation → Prop}
    (next : (st.applyAll mid).WellFormed = true → act.formedIn (st.applyAll mid) = true →
      (∀ w, out w → CoversUnder σ (st.applyAll mid) b w →
        ∃ v, held v ∧ CoversUnder σ st a v ∧ Later st (st.applyAll mid) v w) →
      ∃ last, ActsTaken σ (st.applyAll mid) [act] b b out last ∧ ∀ w, last w → Q w) :
    ∃ last, ActsTaken σ st (mid ++ [act]) a b held last ∧ ∀ w, last w → Q w := by
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨formedMid, formedAct⟩ := formed
  obtain ⟨last, acts, names⟩ := next (acts_wellFormed laws well formedMid)
    (by simpa only [State.actsFormed, Bool.and_true] using formedAct) (later_of_acts laws taken well formedMid still)
  exact ⟨last, taken.append acts, names⟩

end State

end FormsProof

end Kernel
