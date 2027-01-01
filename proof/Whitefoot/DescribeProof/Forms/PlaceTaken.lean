module

public import Whitefoot.DescribeProof.Forms.PartReads

/-!
# A value taken with its parts (part L8, #2122)

A destructuring and a match read a place, or move the binding it names, and go
on with the parts of the value they took. Their acts read the place whole and
then its parts, and consume the binding after that. `does_parts` takes both
together: from where the row has found the place to where it goes on with the
value, each name of a read having what the store held.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof.Extend StateProof.ValueActs

section Quiet

variable {σ : StateSetting}

/-- The root a formed write is made at is no constant's. -/
theorem formed_write_plain {st : State σ} {root ver : String} {path : SPath} {wk : WriteKind}
    (formed : (Act.write root path wk ver : Act σ).formedIn st = true) : constantOfRoot root = none := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨_, _, kept⟩, _⟩ := formed
  exact State.writtenKept_plain kept

/-- The read of a place adds a value and nothing else. -/
theorem reading_quiet {q : PlaceAt} {name : String} {act : Act σ} (h : q.reading name = some act) :
    act.quiet = true := by
  cases root : q.root with
  | some r =>
    simp only [PlaceAt.reading, root, Option.some.injEq] at h
    subst h
    rfl
  | none =>
    cases through : q.through with
    | none => simp [PlaceAt.reading, root, through] at h
    | some ref =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at h
      subst h
      rfl

/-- Acts that only add values and facts leave the state's roots. -/
theorem quiet_acts (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, st.WellFormed = true →
    st.actsFormed acts = true → (∀ act ∈ acts, act.quiet = true) → Quiet st (st.applyAll acts)
  | [], st, _, _, _ => .refl st
  | act :: acts, st, wf, formed, quiet => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have one := perform_quiet laws (wellFormed_iff.1 wf) act formed.1 (quiet act List.mem_cons_self)
    exact one.1.trans (quiet_acts laws one.2.wellFormed formed.2 fun x mem => quiet x (List.mem_cons_of_mem _ mem))

/-- The place of a whole root that is no formal is where the arrival has the
root. -/
theorem whole_at {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {root : String}
    {p : Place} (plain : st.formal? root = none) (is : placeUnder σ st v root [] = some p) : a.place root = some p := by
  have projection : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [plain]
    rfl
  have same : v.place root = a.place root := by rw [covers.2.1]
  rw [placeUnder_eq, projection, same] at is
  cases at_ : a.place root with
  | none => simp [at_] at is
  | some q =>
    cases ver : st.rootVer root with
    | none => simp [at_, ver] at is
    | some _ => simpa [at_, ver, SPath.canonical] using is

end Quiet

section Takes

variable {P : Type}

/-- A row that takes the value at a place, by a read or by a move. -/
def taking (moved : Bool) (p : Place) (k : Held → Row P) : Row P :=
  match moved with
  | true => .consume p k
  | false => .read p k

variable {r : StrandReach} {Post : Store → List RowEvent → Control P → Prop} {Site : Prop} {t : Store}
  {acc : List RowEvent}

/-- A row that takes the value at a place goes on only where the place exists
and holds one. -/
theorem does_taking_known (plain : r.redirect = []) {moved : Bool} {p : Place} {k : Held → Row P}
    (rest : ∀ h, t.get? p = some h → t.placeExists p = true → Does r Post Site (taking moved p k) t acc) :
    Does r Post Site (taking moved p k) t acc := by
  have same : p.redirectBy r.redirect = p := by rw [plain]; rfl
  have unread : ∀ why, "a read of a place that does not exist, holds no value or does not admit it" = why →
      stuckOwner why = some .operations → Site := by
    intro why eq owner
    rw [← eq, read_owned] at owner
    cases owner
  cases moved with
  | true =>
    cases hd : ({ kind := .consume, place := p } : Access).defined t r.writeHolding with
    | false =>
      refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [taking, execRow, same, hd] at eq
      · cases eq
      · rw [← RowResult.stuck.inj eq] at owner
        exact absurd owner consume_reason
    | true =>
      cases hg : t.get? p with
      | none =>
        refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [taking, execRow, same, hd, hg] at eq
        · cases eq
        · rw [← RowResult.stuck.inj eq] at owner
          exact absurd owner consume_reason
      | some h =>
        simp only [Access.defined, Bool.and_eq_true] at hd
        exact rest h hg hd.1.1
  | false =>
    cases hd : ({ kind := .read, place := p } : Access).defined t r.holding with
    | false =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [taking, execRow, same, hd] at eq
      · cases eq
      · exact unread why (RowResult.stuck.inj eq)
    | true =>
      cases hg : t.get? p with
      | none =>
        refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [taking, execRow, same, hd, hg] at eq
        · cases eq
        · exact unread why (RowResult.stuck.inj eq)
      | some h =>
        simp only [Access.defined, Bool.and_eq_true] at hd
        exact rest h hg hd.1.1

/-- A row that has no way on with the value it took. -/
theorem does_taking_outside (plain : r.redirect = []) {moved : Bool} {p : Place} {k : Held → Row P} {h : Held}
    (got : t.get? p = some h) {why : String} (outside : k h = .outside why)
    (other : stuckOwner why ≠ some .operations) : Does r Post Site (taking moved p k) t acc := by
  have same : p.redirectBy r.redirect = p := by rw [plain]; rfl
  cases moved with
  | true =>
    cases hd : ({ kind := .consume, place := p } : Access).defined t r.writeHolding with
    | false =>
      refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [taking, execRow, same, hd] at eq
      · cases eq
      · rw [← RowResult.stuck.inj eq] at owner
        exact absurd owner consume_reason
    | true =>
      cases hp : t.put p none with
      | none =>
        refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;>
          simp only [taking, execRow, same, hd, got, hp] at eq
        · cases eq
        · rw [← RowResult.stuck.inj eq] at owner
          exact absurd owner consume_reason
      | some u =>
        refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;>
          simp only [taking, execRow, same, hd, got, hp, outside] at eq
        · cases eq
        · rw [← RowResult.stuck.inj eq] at owner
          exact absurd owner other
  | false =>
    cases hd : ({ kind := .read, place := p } : Access).defined t r.holding with
    | false =>
      refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [taking, execRow, same, hd] at eq
      · cases eq
      · rw [← RowResult.stuck.inj eq, read_owned] at owner
        cases owner
    | true =>
      refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;>
        simp only [taking, execRow, same, hd, got, outside] at eq
      · cases eq
      · rw [← RowResult.stuck.inj eq] at owner
        exact absurd owner other

end Takes

/-- The acts that end the binding a statement moves: none where it reads the
place, and the consumption of the whole binding where it moves it. -/
def EndsWhole {σ : StateSetting} (moved : Bool) (q : PlaceAt) (ends : List (Act σ)) : Prop :=
  (moved = false ∧ ends = []) ∨
    (moved = true ∧ ∃ root ver, q.root = some root ∧ q.through = none ∧ q.path = [] ∧
      ends = [.write root [] .consumed ver])

section Parts

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {b : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {stmt : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {acc : List RowEvent}
  {done : List (Act (R.setting src))}

/-- The value at a found place is taken: the acts read it whole, add what `mid`
says of it, read its parts and end the binding that is moved. The row goes on
with the value, where each name has what it stands for. -/
theorem does_parts_between (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {near : Nat} (reads : PlaceReads R src m prior s f st0 inputs strand fn rd near written) {p : Tree} {tag : String}
    {acts : List (Act (R.setting src))} {q : PlaceAt} {place : KeyedPlace}
    (found : Found R src m prior s f st0 inputs strand fn rd near written p tag acts q place done b held acc)
    {v : Owned} (got : b.store.get? place.place = some (.owned v)) {name : String} {value : Act (R.setting src)}
    (whole : q.reading name = some value) {mid : List (Act (R.setting src))} (rootlessM : Rootless mid)
    (quietM : ∀ act ∈ mid, act.quiet = true)
    (between : ∀ first, Along R src m prior s f st0 inputs (done ++ [value]) b first →
      (∀ w, first w → CoversUnder (R.setting src) (st0.applyAll (done ++ [value])) b w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [value])))
          ((st0.applyAll (done ++ [value])).canon name) = some (.owned v)) →
      ∃ last, ActsTaken (R.setting src) (st0.applyAll (done ++ [value])) mid b b first last)
    {xs : List (PartTaken (R.setting src))}
    (each : ∀ y ∈ xs, q.partRead y.name y.step = some y.act)
    (type : xs ≠ [] → ∃ t, q.ReadAs (st0.applyAll done) t ∧ ∀ y ∈ xs, StepsTo (R.setting src) t v y.step y.index)
    {moved : Bool} {ends : List (Act (R.setting src))} (ended : EndsWhole moved q ends)
    (plain : moved = true → q.through = none → ∀ root, q.root = some root → (st0.applyAll done).formal? root = none)
    (edge : OnEdge R src f st0 (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends)) {k : Held → Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop}
    (stood : Stood R src m s f st0 strand (taking moved place.place k) acc done b)
    (rest : ∀ c out acc,
      Along R src m prior s f st0 inputs (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends) c out →
      Stood R src m s f st0 strand (k (.owned v)) acc (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends) c →
      c.place = b.place →
      (∀ w, out w →
        CoversUnder (R.setting src) (st0.applyAll (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends)) c w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends)))
          ((st0.applyAll (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends)).canon name) = some (.owned v)) →
      (∀ y ∈ xs, ∃ u, (partsOf v)[y.index]? = some (some u) ∧ ∀ w, out w →
        CoversUnder (R.setting src) (st0.applyAll (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends)) c w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends)))
            ((st0.applyAll (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends)).canon y.name) = some (.owned u) ∧
          ValueTyped (st0.applyAll (done ++ value :: (mid ++ xs.map PartTaken.act) ++ ends)) w y.name) →
      Does strand.reach Post (R.SiteReached src) (k (.owned v)) c.store acc) :
    Does strand.reach Post (R.SiteReached src) (taking moved place.place k) b.store acc := by
  have along_ : ∀ {xs ys : List (Act (R.setting src))}, OnEdge R src f st0 (xs ++ ys) →
      (st0.applyAll xs).WellFormed = true ∧ (st0.applyAll xs).actsFormed ys = true := by
    intro xs ys on
    obtain ⟨after, mem⟩ := on
    have formed := row.formed _ after mem
    rw [actsFormed_append, Bool.and_eq_true] at formed
    exact ⟨acts_wellFormed row.laws row.wellFormed formed.1, formed.2⟩
  have edgeR : OnEdge R src f st0 (done ++ value :: (mid ++ xs.map PartTaken.act)) := edge.before
  have split_ : done ++ value :: (mid ++ xs.map PartTaken.act) =
      done ++ (value :: mid) ++ xs.map PartTaken.act := by simp
  have first_ : done ++ value :: (mid ++ xs.map PartTaken.act) =
      done ++ [value] ++ (mid ++ xs.map PartTaken.act) := by simp
  have edgeX : OnEdge R src f st0 (done ++ (value :: mid) ++ xs.map PartTaken.act) := by
    rw [← split_]
    exact edgeR
  have edgeV : OnEdge R src f st0 (done ++ [value] ++ (mid ++ xs.map PartTaken.act)) := by
    rw [← first_]
    exact edgeR
  have steadyV : Steady (value :: mid) := by
    refine steady_append (xs := [value]) (steady_one (reading_steady whole)) fun act mem => ?_
    have rootless := rootlessM act mem
    rw [quietM act mem, Bool.true_and]
    revert rootless
    cases act <;> simp [DescribeProof.Formed.rooting, naming]
  have rootlessX : Rootless (xs.map PartTaken.act) := fun act mem => by
    obtain ⟨y, inside, eq⟩ := List.mem_map.1 mem
    rw [← eq]
    exact partRead_rootless (each y inside)
  -- The place is read whole.
  obtain ⟨first, taken0, value0⟩ := reads.whole found steady_nil (.nil _ _ _) got whole
    (by rw [List.append_nil]; exact edgeV.before)
  rw [List.append_nil] at taken0 value0
  have value0 := fun w holds covers => (value0 w holds covers).1
  obtain ⟨middle, takenM⟩ := between first (found.along.step taken0 fun _ => rfl) value0
  have takenV : ActsTaken (R.setting src) (st0.applyAll done) (value :: mid) b b held middle := by
    refine ActsTaken.append (xs := [value]) taken0 ?_
    rw [State.applyAll_append] at takenM
    exact takenM
  -- Then its parts.
  obtain ⟨last, taken1, values1⟩ : ∃ last,
      ActsTaken (R.setting src) (st0.applyAll (done ++ value :: mid)) (xs.map PartTaken.act) b b middle last ∧
      ∀ y ∈ xs, ∃ u, (partsOf v)[y.index]? = some (some u) ∧ ∀ w, last w →
        CoversUnder (R.setting src) (st0.applyAll (done ++ (value :: mid) ++ xs.map PartTaken.act)) b w →
          contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ (value :: mid) ++ xs.map PartTaken.act)))
              ((st0.applyAll (done ++ (value :: mid) ++ xs.map PartTaken.act)).canon y.name) = some (.owned u) ∧
            ValueTyped (st0.applyAll (done ++ (value :: mid) ++ xs.map PartTaken.act)) w y.name := by
    by_cases none_ : xs = []
    · subst none_
      exact ⟨middle, .nil _ _ _, fun _ mem => nomatch mem⟩
    · obtain ⟨t, typed, steps⟩ := type none_
      exact parts_taken row reads found typed got xs (value :: mid) steadyV takenV
        (fun y mem => ⟨steps y mem, each y mem⟩) edgeX
  have after0 : ActsTaken (R.setting src) (st0.applyAll (done ++ [value])) (mid ++ xs.map PartTaken.act) b b
      first last := by
    refine takenM.append ?_
    rw [← State.applyAll_append, List.append_assoc]
    exact taken1
  have value1 := rootless_kept row.laws after0 (along_ edgeV).1 (along_ edgeV).2
    (rootless_append rootlessM rootlessX) value0
  rw [← State.applyAll_append, ← first_] at value1
  rw [← split_] at values1
  have all_ : ActsTaken (R.setting src) (st0.applyAll done) (value :: (mid ++ xs.map PartTaken.act)) b b held last := by
    refine ActsTaken.append (xs := [value]) taken0 ?_
    rw [State.applyAll_append] at after0
    exact after0
  have along1 := found.along.step all_ fun _ => rfl
  -- The reads leave the roots.
  obtain ⟨well, formedR⟩ := along_ edgeR
  have quiet := quiet_acts row.laws well formedR fun act mem => by
    rcases List.mem_cons.1 mem with rfl | mem
    · exact reading_quiet whole
    · rcases List.mem_append.1 mem with mem | mem
      · exact quietM act mem
      · obtain ⟨y, inside, eq⟩ := List.mem_map.1 mem
        rw [← eq]
        exact reading_quiet (each y inside)
  rw [← State.applyAll_append] at quiet
  have stood1 : Stood R src m s f st0 strand (taking moved place.place k) acc
      (done ++ value :: (mid ++ xs.map PartTaken.act)) b :=
    ⟨stood.path, fun r mem => stood.valid r (by rw [← quiet.roots]; exact mem),
      fun r mem => stood.entries r (by rw [← quiet.roots]; exact mem)⟩
  rcases ended with ⟨rfl, rfl⟩ | ⟨rfl, root, ver, atRoot, direct, empty, rfl⟩
  · simp only [List.append_nil] at rest
    refine does_read row.plain stood1 fun h acc' got' stood' => ?_
    obtain rfl := Option.some.inj (got.symm.trans got')
    exact rest b last acc' along1 stood' rfl value1 values1
  · have known : ((st0.applyAll done).rootVer root).isSome = true := by
      simp only [State.actsFormed, Bool.and_eq_true] at formedR
      exact (reading_inUse_and_path whole formedR.1 []).1.1 direct root atRoot
    have plain0 := plain rfl direct root atRoot
    obtain ⟨_, w0, holds0, covers0⟩ := acts_covered row.laws found.along.taken row.wellFormed
      (by
        obtain ⟨after, mem⟩ := edgeR.before
        exact row.formed _ after mem) found.along.admits
    have at_ : b.place root = some place.place := by
      have is := (((found.is w0 holds0 covers0).at_root atRoot).1 root atRoot).1
      rw [empty] at is
      exact whole_at covers0 plain0 is
    have own : referentBinding root = none := by
      rcases (((found.is w0 holds0 covers0).at_root atRoot).1 root atRoot).2 direct with own | ⟨c, is_⟩
      · exact own
      · have one := (along_ edge).2
        simp only [State.actsFormed, Bool.and_eq_true] at one
        have off := formed_write_plain one.1
        rw [is_, constantOfRoot_name] at off
        cases off
    refine does_consumed row along1 edge own (fun w _ covers => whole_place covers ?_ ?_ at_) stood1
      fun h c out acc' got' along2 taken2 stood2 same => ?_
    · rw [quiet.formal?]
      exact plain0
    · rw [quiet.rootVer]
      exact known
    · obtain rfl := Option.some.inj (got.symm.trans got')
      have names : ∀ act ∈ [(.write root [] .consumed ver : Act (R.setting src))], naming act = true := by
        intro act mem
        rw [List.mem_singleton.1 mem]
        rfl
      refine rest c out acc' along2 stood2 same ?_ fun y mem => ?_
      · have kept := value_kept row.laws taken2 (along_ edge).1 (along_ edge).2 names value1
        rw [← State.applyAll_append] at kept
        exact kept
      · obtain ⟨u, part, says⟩ := values1 y mem
        have kept := named_valued_kept row.laws taken2 (along_ edge).1 (along_ edge).2 names says
        rw [← State.applyAll_append] at kept
        exact ⟨u, part, kept⟩

/-- The value at a found place is taken, and the acts read it and its parts and
end the binding that is moved. The row goes on with the value, where each name
has what it stands for. -/
theorem does_parts (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (reads : PlaceReads R src m prior s f st0 inputs strand fn rd fuel written) {p : Tree} {tag : String}
    {acts : List (Act (R.setting src))} {q : PlaceAt} {place : KeyedPlace}
    (found : Found R src m prior s f st0 inputs strand fn rd fuel written p tag acts q place done b held acc)
    {v : Owned} (got : b.store.get? place.place = some (.owned v)) {name : String} {value : Act (R.setting src)}
    (whole : q.reading name = some value) {xs : List (PartTaken (R.setting src))}
    (each : ∀ y ∈ xs, q.partRead y.name y.step = some y.act)
    (type : xs ≠ [] → ∃ t, q.ReadAs (st0.applyAll done) t ∧ ∀ y ∈ xs, StepsTo (R.setting src) t v y.step y.index)
    {moved : Bool} {ends : List (Act (R.setting src))} (ended : EndsWhole moved q ends)
    (plain : moved = true → q.through = none → ∀ root, q.root = some root → (st0.applyAll done).formal? root = none)
    (edge : OnEdge R src f st0 (done ++ value :: xs.map PartTaken.act ++ ends)) {k : Held → Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop}
    (stood : Stood R src m s f st0 strand (taking moved place.place k) acc done b)
    (rest : ∀ c out acc, Along R src m prior s f st0 inputs (done ++ value :: xs.map PartTaken.act ++ ends) c out →
      Stood R src m s f st0 strand (k (.owned v)) acc (done ++ value :: xs.map PartTaken.act ++ ends) c →
      c.place = b.place →
      (∀ w, out w →
        CoversUnder (R.setting src) (st0.applyAll (done ++ value :: xs.map PartTaken.act ++ ends)) c w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ value :: xs.map PartTaken.act ++ ends)))
          ((st0.applyAll (done ++ value :: xs.map PartTaken.act ++ ends)).canon name) = some (.owned v)) →
      (∀ y ∈ xs, ∃ u, (partsOf v)[y.index]? = some (some u) ∧ ∀ w, out w →
        CoversUnder (R.setting src) (st0.applyAll (done ++ value :: xs.map PartTaken.act ++ ends)) c w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ value :: xs.map PartTaken.act ++ ends)))
            ((st0.applyAll (done ++ value :: xs.map PartTaken.act ++ ends)).canon y.name) = some (.owned u) ∧
          ValueTyped (st0.applyAll (done ++ value :: xs.map PartTaken.act ++ ends)) w y.name) →
      Does strand.reach Post (R.SiteReached src) (k (.owned v)) c.store acc) :
    Does strand.reach Post (R.SiteReached src) (taking moved place.place k) b.store acc :=
  does_parts_between row reads found got whole (mid := []) rootless_nil (fun _ mem => nomatch mem)
    (fun first _ _ => ⟨first, .nil _ _ _⟩) each type ended plain edge stood rest

end Parts

end FormsProof

end Kernel
