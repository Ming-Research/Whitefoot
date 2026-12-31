module

public import Whitefoot.DescribeProof.Forms.DestructureRead
public import Whitefoot.DescribeProof.Forms.Counted
public import Whitefoot.DescribeProof.Forms.Moving

/-!
# The parts of a value a statement takes (part L8, #2122)

A destructuring and a match take a place's value whole and write its parts to
their binders, where the acts read each part at the place, while the store still
has the value, and then declare the binders. So the acts of the reads are taken
before the row's access (`parts_taken`), a consumption of a whole binding is the
act that consumes it (`does_consumed`), and each write is the act that declares
its binder (`does_binds`).

That a read at a place the row has found is taken, and names what the store has
there, is a fact of the evaluation of places, the same for a part a source tree
names and for one a statement takes. `PlaceReads` states it, and
`FoundPlacesRead` (`Forms/PlacePremises.lean`) of every machine an execution
reaches.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

section Part

variable {σ : StateSetting}

/-- The step leads from the value `v` of the type `t` to its part `i`. -/
def StepsTo (σ : StateSetting) (t : σ.Ty) (v : Owned) : SStep → Nat → Prop
  | .field g, i => (σ.field t g).map (·.1) = some i
  | .payload variant g, i =>
    (σ.variants t).bind (indexIn variant) = v.tag? ∧ (σ.payloadField t variant g).map (·.1) = some i
  | .index _, _ => False

/-- The act that reads the part a step leads to below the place. -/
def _root_.Kernel.PlaceAt.partRead (q : PlaceAt) (name : String) (step : SStep) : Option (Act σ) :=
  ({ q with path := q.path ++ [step] } : PlaceAt).reading name

theorem partRead_rootless {q : PlaceAt} {name : String} {step : SStep} {act : Act σ}
    (h : q.partRead name step = some act) : rooting act = false :=
  Formed.reading_rootless _ _ _ h

/-- The acts give no root a new version and name nothing again, so that what a
place held before them it holds after them. -/
def Steady (acts : List (Act σ)) : Prop := ∀ act ∈ acts, (act.quiet && naming act) = true

theorem steady_nil : Steady ([] : List (Act σ)) := fun _ mem => nomatch mem

theorem steady_append {xs ys : List (Act σ)} (h : Steady xs) (h' : Steady ys) : Steady (xs ++ ys) :=
  fun act mem => (List.mem_append.1 mem).elim (h act) (h' act)

theorem steady_one {act : Act σ} (h : (act.quiet && naming act) = true) : Steady [act] := fun a mem => by
  rw [List.mem_singleton.1 mem]
  exact h

theorem reading_steady {q : PlaceAt} {name : String} {act : Act σ} (h : q.reading name = some act) :
    (act.quiet && naming act) = true := by
  unfold PlaceAt.reading at h
  split at h
  · cases h
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

/-- The read of the whole place is formed in the state and names a value of the
type `t`. The state says so, for a place the source writes as for a value a
part move holds, which no tree of the source names. -/
def _root_.Kernel.PlaceAt.ReadAs (q : PlaceAt) (st : State σ) (t : σ.Ty) : Prop :=
  ∃ name act, q.reading name = some act ∧ act.formedIn st = true ∧
    (st.perform act).tyOf ((st.perform act).canon name) = some t

theorem readAs_of {q : PlaceAt} {st : State σ} {acts : List (Act σ)} {name : String} {act : Act σ} {t : σ.Ty}
    (whole : q.reading name = some act) (formed : (st.applyAll acts).actsFormed [act] = true)
    (type : (st.applyAll (acts ++ [act])).tyOf ((st.applyAll (acts ++ [act])).canon name) = some t) :
    q.ReadAs (st.applyAll acts) t := by
  rw [State.applyAll_append] at type
  simp only [State.actsFormed, Bool.and_eq_true] at formed
  exact ⟨name, act, whole, formed.1, type⟩

end Part

section Parts

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a b : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {stmt : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {acc : List RowEvent}
  {done : List (Act (R.setting src))}

variable (R src m prior s f st0 inputs strand fn rd fuel written) in
/-- The row found the place `p` of its statement to be `place`, and `q` as the
acts reach it, and stands before what it does there, the acts `done` being
taken. The walk fixes the keys carried from every reference on the way. -/
structure Found (p : Tree) (tag : String) (acts : List (Act (R.setting src))) (q : PlaceAt) (place : KeyedPlace)
    (done : List (Act (R.setting src))) (b : ArrivalAt (R.setting src)) (held : SValuation → Prop)
    (acc : List RowEvent) : Prop where
  inside : Walked fn f.point.pos written p
  isPlace : p.prod = "place"
  gives : placeActs rd tag fuel p = some (acts, q)
  along : Along R src m prior s f st0 inputs done b held
  valid : ValidAs m s f.readAct acc (st0.applyAll done) b
  path : ∃ (k : KeyedPlace → Row SourcePt) (t : Store) (before : List RowEvent),
    RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) t before ∧
    RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (k place) b.store acc ∧
    ∃ events, Walks (Q := SourcePt) strand.reach t
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p) (.gives b.store events place)
  is : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) b w → q.Reads (st0.applyAll done) b w place

variable (R src m prior s f st0 inputs strand fn rd fuel written) in
/-- A read at a found place is taken, after other acts that place no root, give
none a new version and change no store, and names what the store has there: the whole value, or the
part a step leads to, which the value has, as a value of the name's type. -/
structure PlaceReads : Prop where
  whole : ∀ {p tag acts q place done b held acc},
    Found R src m prior s f st0 inputs strand fn rd fuel written p tag acts q place done b held acc →
    ∀ {mid out}, Steady mid → ActsTaken (R.setting src) (st0.applyAll done) mid b b held out →
    ∀ {v}, b.store.get? place.place = some (.owned v) → ∀ {name act}, q.reading name = some act →
    OnEdge R src f st0 (done ++ mid ++ [act]) →
    ∃ last, ActsTaken (R.setting src) (st0.applyAll (done ++ mid)) [act] b b out last ∧
      ∀ w, last w → CoversUnder (R.setting src) (st0.applyAll (done ++ mid ++ [act])) b w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ mid ++ [act])))
            ((st0.applyAll (done ++ mid ++ [act])).canon name) = some (.owned v) ∧
          ValueTyped (st0.applyAll (done ++ mid ++ [act])) w name
  part : ∀ {p tag acts q place done b held acc},
    Found R src m prior s f st0 inputs strand fn rd fuel written p tag acts q place done b held acc →
    ∀ {mid out}, Steady mid → ActsTaken (R.setting src) (st0.applyAll done) mid b b held out →
    ∀ {t}, q.ReadAs (st0.applyAll done) t → ∀ {v}, b.store.get? place.place = some (.owned v) →
    ∀ {step i}, StepsTo (R.setting src) t v step i → ∀ {name act}, q.partRead name step = some act →
    OnEdge R src f st0 (done ++ mid ++ [act]) →
    ∃ u, (partsOf v)[i]? = some (some u) ∧
      ∃ last, ActsTaken (R.setting src) (st0.applyAll (done ++ mid)) [act] b b out last ∧
        ∀ w, last w → CoversUnder (R.setting src) (st0.applyAll (done ++ mid ++ [act])) b w →
          contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ mid ++ [act])))
              ((st0.applyAll (done ++ mid ++ [act])).canon name) = some (.owned u) ∧
            ValueTyped (st0.applyAll (done ++ mid ++ [act])) w name

variable (R src f st0 rd fuel) in
/-- Where the acts of an edge walk the place `p` and read it whole under the name
`tag`, that name has the type `ty` in the state. It holds of the scrutinee of a
match at either row of the statement (`scrutinee_named`), and of a place the
source types (`place_named`). -/
def PlaceNamed (p : Tree) (tag : String) (ty : (R.setting src).Ty) : Prop :=
  ∀ near acts q value, near ≤ fuel → placeActs rd tag near p = some (acts, q) → q.reading tag = some value →
    OnEdge R src f st0 (acts ++ [value]) →
    (st0.applyAll (acts ++ [value])).tyOf ((st0.applyAll (acts ++ [value])).canon tag) = some ty

/-- The value at a found place has the type its read's name has. -/
theorem PlaceReads.typed (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {near : Nat}
    (reads : PlaceReads R src m prior s f st0 inputs strand fn rd near written) {p : Tree} {tag : String}
    {acts : List (Act (R.setting src))} {q : PlaceAt} {place : KeyedPlace}
    (found : Found R src m prior s f st0 inputs strand fn rd near written p tag acts q place done b held acc) {v : Owned}
    (got : b.store.get? place.place = some (.owned v)) {name : String} {act : Act (R.setting src)}
    (whole : q.reading name = some act) (edge : OnEdge R src f st0 (done ++ [act])) {t : (R.setting src).Ty}
    (type : (st0.applyAll (done ++ [act])).tyOf ((st0.applyAll (done ++ [act])).canon name) = some t) :
    (R.setting src).typed v t = true := by
  obtain ⟨last, taken, value⟩ := reads.whole found steady_nil (.nil _ _ _) got whole
    (by rw [List.append_nil]; exact edge)
  rw [List.append_nil] at taken value
  have along := found.along.step taken fun _ => rfl
  obtain ⟨after, listed⟩ := edge
  obtain ⟨_, w, holds, covers⟩ := acts_covered row.laws along.taken row.wellFormed (row.formed _ after listed)
    (Along.admits along)
  obtain ⟨content, typed⟩ := value w holds covers
  have held := typed _ _ content type
  unfold typedHeld at held
  exact (Bool.and_eq_true_iff.1 held).2

/-- A part a statement takes: the step to it, its index, the name its read
gives it, and the read. -/
structure PartTaken (σ : StateSetting) where
  step : SStep
  index : Nat
  name : String
  act : Act σ

/-- The reads of the parts are taken one after the other, and at the end each
names its part, as a value of the name's type. -/
theorem parts_taken (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {near : Nat} (reads : PlaceReads R src m prior s f st0 inputs strand fn rd near written) {p : Tree} {tag : String}
    {acts : List (Act (R.setting src))} {q : PlaceAt} {place : KeyedPlace}
    (found : Found R src m prior s f st0 inputs strand fn rd near written p tag acts q place done b held acc)
    {t : (R.setting src).Ty} (type : q.ReadAs (st0.applyAll done) t) {v : Owned}
    (got : b.store.get? place.place = some (.owned v)) :
    ∀ (xs : List (PartTaken (R.setting src))) (mid : List (Act (R.setting src))) {out : SValuation → Prop},
      Steady mid →
      ActsTaken (R.setting src) (st0.applyAll done) mid b b held out →
      (∀ y ∈ xs, StepsTo (R.setting src) t v y.step y.index ∧ q.partRead y.name y.step = some y.act) →
      OnEdge R src f st0 (done ++ mid ++ xs.map PartTaken.act) →
      ∃ last, ActsTaken (R.setting src) (st0.applyAll (done ++ mid)) (xs.map PartTaken.act) b b out last ∧
        ∀ y ∈ xs, ∃ u, (partsOf v)[y.index]? = some (some u) ∧
          ∀ w, last w → CoversUnder (R.setting src) (st0.applyAll (done ++ mid ++ xs.map PartTaken.act)) b w →
            contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ mid ++ xs.map PartTaken.act)))
                ((st0.applyAll (done ++ mid ++ xs.map PartTaken.act)).canon y.name) = some (.owned u) ∧
              ValueTyped (st0.applyAll (done ++ mid ++ xs.map PartTaken.act)) w y.name
  | [], _, out, _, _, _, _ => ⟨out, .nil _ _ _, fun _ mem => nomatch mem⟩
  | y :: xs, mid, out, steady, taken, each, edge => by
    obtain ⟨steps, reading⟩ := each y List.mem_cons_self
    have one_ : done ++ mid ++ [y.act] = done ++ (mid ++ [y.act]) := List.append_assoc _ _ _
    have all_ : done ++ mid ++ (y :: xs).map PartTaken.act = done ++ (mid ++ [y.act]) ++ xs.map PartTaken.act := by simp
    rw [all_] at edge
    have first := edge.before
    obtain ⟨u, at_, l1, one, value⟩ := reads.part found steady taken type got steps reading
      (by rw [one_]; exact first)
    have still : Steady (mid ++ [y.act]) := steady_append steady (steady_one (reading_steady reading))
    have after : ActsTaken (R.setting src) (st0.applyAll done) (mid ++ [y.act]) b b held l1 := by
      refine taken.append ?_
      rw [State.applyAll_append] at one
      exact one
    obtain ⟨last, rest, values⟩ := parts_taken row reads found type got xs (mid ++ [y.act]) still after
      (fun z mem => each z (List.mem_cons_of_mem _ mem)) edge
    have state : st0.applyAll (done ++ (mid ++ [y.act])) = (st0.applyAll (done ++ mid)).applyAll [y.act] := by
      rw [← List.append_assoc, State.applyAll_append]
    refine ⟨last, ?_, fun z mem => ?_⟩
    · refine one.append ?_
      rw [state] at rest
      exact rest
    · rw [all_]
      rcases List.mem_cons.1 mem with rfl | mem
      · obtain ⟨more, listed⟩ := edge
        have formed := row.formed _ more listed
        rw [actsFormed_append, Bool.and_eq_true] at formed
        rw [one_] at value
        refine ⟨u, at_, fun w holds covers => ?_⟩
        rw [State.applyAll_append] at covers ⊢
        exact valued_kept row.laws rest (acts_wellFormed row.laws row.wellFormed formed.1) formed.2
          (fun act mem => by
            obtain ⟨z, inside, eq⟩ := List.mem_map.1 mem
            rw [← eq]
            exact partRead_rootless (each z (List.mem_cons_of_mem _ inside)).2) value w holds covers
      · exact values z mem

/-- A consumption of a whole binding is taken by the act that consumes it. -/
theorem does_consumed (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {root ver : String}
    {p : Place} {k : Held → Row SourcePt} {Post : Store → List RowEvent → Control SourcePt → Prop}
    (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ [.write root [] .consumed ver])) (own : referentBinding root = none)
    (placed : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      placeUnder (R.setting src) (st0.applyAll done) w root [] = some p)
    (stood : Stood R src m s f st0 strand (.consume p k) acc done a)
    (rest : ∀ h b out acc, a.store.get? p = some h →
      Along R src m prior s f st0 inputs (done ++ [.write root [] .consumed ver]) b out →
      ActsTaken (R.setting src) (st0.applyAll done) [.write root [] .consumed ver] a b held out →
      Stood R src m s f st0 strand (k h) acc (done ++ [.write root [] .consumed ver]) b → b.place = a.place →
      Does strand.reach Post (R.SiteReached src) (k h) b.store acc) :
    Does strand.reach Post (R.SiteReached src) (.consume p k) a.store acc := by
  have same : p.redirectBy strand.reach.redirect = p := by
    rw [row.plain]
    rfl
  cases hd : ({ kind := .consume, place := p } : Access).defined a.store strand.reach.writeHolding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · rw [← RowResult.stuck.inj eq] at owner
      exact absurd owner consume_reason
  | true =>
    cases hg : a.store.get? p with
    | none =>
      refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [execRow, same, hd, hg] at eq
      · cases eq
      · rw [← RowResult.stuck.inj eq] at owner
        exact absurd owner consume_reason
    | some value =>
      cases hp : a.store.put p none with
      | none =>
        refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [execRow, same, hd, hg, hp] at eq
        · cases eq
        · rw [← RowResult.stuck.inj eq] at owner
          exact absurd owner consume_reason
      | some store =>
        have move : RowAdvance strand.reach (.consume p k) a.store { kind := .consume, place := p }
            [.access { kind := .consume, place := p } none] (k value) store := .consume (by rw [same]) hd hg hp
        obtain ⟨b, out, taken, eqs, places, left⟩ := row.writes.takes s f strand row.ready row.at_
          (.write root [] .consumed ver) (st0.applyAll done) a held acc (along.inRow stood.valid.validWith edge) trivial
          p none store (fun w holds covers => ⟨⟨placed w holds covers, rfl⟩, own, fun _ => rfl, fun _ no => nomatch no⟩)
          (fun _ => ⟨_, .inl ⟨_, _, _, _, stood.path, move⟩⟩) hp
        have valid := left _ (Or.inl ⟨_, _, _, _, stood.path, move⟩) (keepsReferences_refl _ _ _)
        have rest := rest value b out (acc ++ [.access { kind := .consume, place := p } none]) hg (along.step taken fun _ => places)
          taken
          ⟨by rw [eqs]; exact .step stood.path move, by rw [State.applyAll_append]; exact valid.2.1 stood.valid,
            by rw [State.applyAll_append]; exact valid.2.2 stood.entries⟩ places
        rw [eqs] at rest
        refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hg, hp] at eq
        · exact rest.1 t' events c eq
        · exact rest.2 why eq

/-- A binder written: the source's name and the binding's, the name its value
has, its version, and the value. -/
structure PartBinding where
  source : String
  root : String
  name : String
  ver : String
  value : Held

/-- The act that declares the binder. -/
def PartBinding.act {σ : StateSetting} (y : PartBinding) : Act σ := .declare y.source y.root y.name y.ver

/-- What the row writes to it. -/
def PartBinding.write (act : ActId) (y : PartBinding) : Place × Held := (Place.binding act y.root, y.value)

/-- The binders' writes, each by the act that declares its binding. -/
theorem does_binds (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {next : Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop} :
    ∀ (ys : List PartBinding) {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
      {acc : List RowEvent}, Along R src m prior s f st0 inputs done a held →
      OnEdge R src f st0 (done ++ ys.map PartBinding.act) → (∀ r, a.place r = (R.reading src m prior s f).place r) →
      (∀ y ∈ ys, referentBinding y.root = none) →
      (∀ y ∈ ys, ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon y.name) =
          some y.value ∧ ValueTyped (st0.applyAll done) w y.name) →
      Stood R src m s f st0 strand (writeAll (ys.map (PartBinding.write f.readAct)) next) acc done a →
      (∀ b out acc, Along R src m prior s f st0 inputs (done ++ ys.map PartBinding.act) b out →
        (∀ r, b.place r = (R.reading src m prior s f).place r) →
        Stood R src m s f st0 strand next acc (done ++ ys.map PartBinding.act) b →
        Does strand.reach Post (R.SiteReached src) next b.store acc) →
      Does strand.reach Post (R.SiteReached src) (writeAll (ys.map (PartBinding.write f.readAct)) next) a.store acc
  | [], done, a, held, acc, along, _, places, _, _, stood, rest => by
    have same : done ++ ([] : List PartBinding).map PartBinding.act = done := List.append_nil _
    rw [same] at rest
    exact rest a held acc along places stood
  | y :: ys, done, a, held, acc, along, edge, places, own, values, stood, rest => by
    have all_ : done ++ (y :: ys).map PartBinding.act = done ++ [y.act] ++ ys.map PartBinding.act := by simp
    rw [all_] at edge rest
    have one := edge.before
    refine does_write_taken row.writes row.ready row.at_ row.plain (act := y.act) along one trivial
      (fun _ => declares_after places (own y List.mem_cons_self) (values y List.mem_cons_self)) stood
      fun b out acc along' taken stood _ kept => ?_
    refine does_binds row ys along' edge (fun r => (congrFun kept r).trans (places r))
      (fun z mem => own z (List.mem_cons_of_mem _ mem)) (fun z mem w holds covers => ?_) stood rest
    obtain ⟨more, listed⟩ := one
    have formed := row.formed _ more listed
    rw [actsFormed_append, Bool.and_eq_true] at formed
    rw [State.applyAll_append] at covers ⊢
    exact named_valued_kept row.laws taken (acts_wellFormed row.laws row.wellFormed formed.1) formed.2
      (fun act mem => by rw [List.mem_singleton.1 mem]; rfl) (values z (List.mem_cons_of_mem _ mem)) w holds covers

end Parts

end FormsProof

end Kernel
