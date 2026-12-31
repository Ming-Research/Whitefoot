module

public import Whitefoot.DescribeProof.Forms.BorrowTarget
public import Whitefoot.DescribeProof.Forms.Emptied
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.Forms.RootNames
public import Whitefoot.DescribeProof.Forms.Simple

/-!
# The forms of a statement that write a value (part L8, #2000)

An assignment evaluates its right side, finds its target and writes there, and
a delivery writes the binding of the initializer it is in. The act that writes
names the value the first walk gave, which the target's acts keep
(`valued_kept`). An assignment over a value first moves that into a temporary
(`does_displaced`), and a conditional goes on by the edge of its value.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof.Formed

section Place

variable {σ : StateSetting}

/-- The act that writes at a place names the place as its walk does. -/
theorem writing_place {q : PlaceAt} {v ver : String} {act : Act σ} (h : q.writing v ver = some act) :
    ∃ path, path ∈ q.paths ∧ act.place? = some path := by
  cases through : q.through with
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at h
    subst h
    exact ⟨⟨.through ref, q.path⟩, by simp [PlaceAt.paths, through], rfl⟩
  | none =>
    cases root : q.root with
    | none => simp [PlaceAt.writing, through, root] at h
    | some r =>
      simp only [PlaceAt.writing, through, root, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨⟨.root r, q.path⟩, by simp [PlaceAt.paths, root], rfl⟩

/-- What the walk of a place says gives the write there its place, and what else
it has. -/
theorem writing_written {q : PlaceAt} {x ver : String} {act : Act σ} (writes : q.writing x ver = some act)
    {st : State σ} {a : ArrivalAt σ} {v : SValuation} {p : Place} (is : q.Is st a v p) {h : Held}
    (value : contentIn (evalAll σ v st) (st.canon x) = some h ∧ ValueTyped st v x) :
    WrittenAt st v a p (some h) act ∧ WriteStands st v a act := by
  obtain ⟨value, typed⟩ := value
  have typed : ∀ y, WriteKind.value x = .value y → ValueTyped st v y := by
    rintro y ⟨⟩
    exact typed
  cases through : q.through with
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at writes
    subst writes
    obtain ⟨goes, valid, resolves⟩ := is.2 ref through
    exact ⟨⟨goes, by simp [WriteGives, value]⟩, by simp, valid, resolves, typed⟩
  | none =>
    cases root : q.root with
    | none => simp [PlaceAt.writing, through, root] at writes
    | some r =>
      simp only [PlaceAt.writing, through, root, Option.map_some, Option.some.injEq] at writes
      subst writes
      obtain ⟨goes, own⟩ := is.1 r root
      exact ⟨⟨goes, by simp [WriteGives, value]⟩, own through, by simp, typed⟩

/-- The act that writes at a place the value of an evaluated expression writes a
value of the place's type, where the reading gives the expression that type
[TYPE-2] and only acts of an evaluation came between, those that find the
place. So the type of what is written comes from the evaluation, before any
write is taken. -/
theorem writing_typed (laws : StateLaws σ) {rd : ActReads σ} {st : State σ} {acts more : List (Act σ)} {e : Tree}
    {x ver : String} (value : TypedAfter rd st acts e x) {t : σ.Ty} (reads : rd.exprTy e = some t)
    (wf : (st.applyAll acts).WellFormed = true) (formed : (st.applyAll acts).actsFormed more = true)
    (rootless : Rootless more) {q : PlaceAt} {act : Act σ} (writes : q.writing x ver = some act)
    (root : ∀ r ty, q.through = none → q.root = some r → (st.applyAll (acts ++ more)).versionType r q.path = some ty →
      ty = t)
    (through : ∀ ref ty, q.through = some ref →
      (((st.applyAll (acts ++ more)).tyOf ((st.applyAll (acts ++ more)).canon ref)).bind σ.referent).bind
        (pathTy σ · q.path) = some ty → ty = t) : act.WritesTyped (st.applyAll (acts ++ more)) := by
  have typed : (st.applyAll (acts ++ more)).tyOf ((st.applyAll (acts ++ more)).canon x) = some t := by
    rw [State.applyAll_append]
    exact type_kept laws wf formed rootless (value t reads)
  cases by_ : q.through with
  | some ref =>
    simp only [PlaceAt.writing, by_, Option.some.injEq] at writes
    subst writes
    exact fun ty there => (through ref ty by_ there).symm ▸ typed
  | none =>
    cases at_ : q.root with
    | none => simp [PlaceAt.writing, by_, at_] at writes
    | some r =>
      simp only [PlaceAt.writing, by_, at_, Option.map_some, Option.some.injEq] at writes
      subst writes
      exact fun ty there => (root r ty by_ at_ there).symm ▸ typed

/-- A place that the next act writes is in use: forming the act asks that its
root is in the state, or that the reference it goes through has a known place. -/
theorem writing_inUse {q : PlaceAt} {x ver : String} {act : Act σ} (writes : q.writing x ver = some act) {st : State σ}
    (formed : act.formedIn st = true) : q.InUse st [act] := by
  cases through : q.through with
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at writes
    subst writes
    refine ⟨fun own => absurd (through.symm.trans own) (by simp),
      .inr ⟨_, List.mem_singleton.2 rfl, ⟨.through ref, q.path⟩, by simp [PlaceAt.paths, through], [],
        by simp [Act.place?]⟩, fun _ ref' same => ?_⟩
    rw [through] at same
    cases same
    cases known : st.placesKnown ref with
    | true => rfl
    | false => simp [Act.formedIn, known] at formed
  | none =>
    cases root : q.root with
    | none => simp [PlaceAt.writing, through, root] at writes
    | some r =>
      simp only [PlaceAt.writing, through, root, Option.map_some, Option.some.injEq] at writes
      subst writes
      refine ⟨fun _ r' same => ?_, .inr ⟨_, List.mem_singleton.2 rfl, ⟨.root r, q.path⟩,
        by simp [PlaceAt.paths, root], [], by simp [Act.place?]⟩,
        fun none_ => absurd (root.symm.trans none_) (by simp)⟩
      rw [root] at same
      cases same
      have typed : st.capturePath r q.path = true := by
        cases there : st.capturePath r q.path with
        | true => rfl
        | false => simp [Act.formedIn, there] at formed
      cases now : st.rootVer r with
      | some _ => rfl
      | none => simp [State.capturePath, State.versionType, now] at typed

end Place

section Writing

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pt : SourcePt} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {name : String} {pos : SPos} {caller : Option SiteCaller}
  {acc : List RowEvent}

/-- The act that writes the found place writes there the value an earlier act
named, which the acts that find the place keep. -/
theorem target_written (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written) {p : Tree}
    {tag v : String}
    {as done : List (Act (R.setting src))} {q : PlaceAt} {act : Act (R.setting src)}
    (found : placeActs rd tag fuel p = some (as, q)) (writes : q.writing (σ := R.setting src) v tag = some act)
    (edge : OnEdge R src f st0 (done ++ as ++ [act])) {b : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (walked : ActsTaken (R.setting src) (st0.applyAll done) as a b held out) {h : Held}
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) = some h ∧
        ValueTyped (st0.applyAll done) w v) {place : KeyedPlace}
    (is : ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ as)) b w →
      b.store.placeExists place.place = true → q.InUse (st0.applyAll (done ++ as)) [act] →
        q.Reads (st0.applyAll (done ++ as)) b w place)
    (there : b.store.placeExists place.place = true) (w : SValuation) (holds : out w)
    (covers : CoversUnder (R.setting src) (st0.applyAll (done ++ as)) b w) :
    WrittenAt (st0.applyAll (done ++ as)) w b place.place (some h) act ∧
      WriteStands (st0.applyAll (done ++ as)) w b act := by
  have formed : st0.actsFormed (done ++ as) = true := by
    obtain ⟨after, mem⟩ := edge.before
    exact row.formed _ after mem
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have used : act.formedIn (st0.applyAll (done ++ as)) = true := by
    obtain ⟨after, mem⟩ := edge
    have all := row.formed _ after mem
    rw [actsFormed_append, Bool.and_eq_true] at all
    simpa only [State.actsFormed, Bool.and_true] using all.2
  refine writing_written writes ((is w holds covers there (writing_inUse writes used)).written writes used) ?_
  rw [State.applyAll_append] at covers ⊢
  exact valued_kept row.laws walked (acts_wellFormed row.laws row.wellFormed formed.1) formed.2
    (place_rootless found) value w holds covers

/-- A target found, to be written with a value an earlier act named: the row
goes on from the arrival after the target's acts, where one act of the edge is
left, the write. -/
theorem does_target {origin : Option (ArrivalAt (R.setting src))} {base : State (R.setting src)}
    (row : AtRow R src env entryStart m prior s f base strand fn pt pi rd fuel written) {p : Tree}
    (sourceOrigin : RowOrigin R src f fn rd f.point.pos written p)
    (inside : Walked fn f.point.pos written p) (place : p.prod = "place") {tag v : String} {ws done : List (Act (R.setting src))}
    (gives : targetActs rd fuel tag v p = some ws) (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (edge : OnEdge R src f st0 (done ++ ws)) (wf : st0.WellFormed = true)
    (formedAll : st0.actsFormed (done ++ ws) = true) {h : Held}
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) = some h ∧
        ValueTyped (st0.applyAll done) w v)
    {Post : Store → List RowEvent → Control SourcePt → Prop} {k : KeyedPlace → Row SourcePt}
    (stood : Stood R src m s f st0 strand (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) acc done a)
    (rest : ∀ q act before b out acc, AlongFrom R src m prior s f st0 inputs origin before b out →
      Stood R src m s f st0 strand (k q) acc before b → before ++ [act] = done ++ ws →
      (b.store.placeExists q.place = true → ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll before) b w →
        WrittenAt (st0.applyAll before) w b q.place (some h) act ∧ WriteStands (st0.applyAll before) w b act) →
      Does strand.reach Post (RowSite R src origin) (k q) b.store acc) :
    Does strand.reach Post (RowSite R src origin)
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) a.store acc := by
  cases found : placeActs rd tag fuel p with
  | none => simp [targetActs, found] at gives
  | some r =>
    obtain ⟨as, q⟩ := r
    cases writes : q.writing (σ := R.setting src) v tag with
    | none => simp [targetActs, found, writes] at gives
    | some act =>
      have eq : as ++ [act] = ws := by simpa [targetActs, found, writes] using gives
      subst eq
      have edge : OnEdge R src f st0 (done ++ as ++ [act]) := by
        rw [List.append_assoc]
        exact edge
      rw [← List.append_assoc, actsFormed_append, Bool.and_eq_true] at formedAll
      obtain ⟨formed, last⟩ := formedAll
      rw [actsFormed_append, Bool.and_eq_true] at formed
      refine does_place row.expressions row.ready row.at_ row.fn_ row.reads inside sourceOrigin place found along edge
        (fun _ => ?_) stood fun h' b out acc along' walked stood is => ?_
      · obtain ⟨path, mem, used⟩ := writing_place writes
        exact ⟨act, path, mem, used, edge⟩
      · refine rest h' act (done ++ as) b out acc along' stood (List.append_assoc _ _ _) fun there w holds covers => ?_
        have used : act.formedIn (st0.applyAll (done ++ as)) = true := by
          simpa only [State.actsFormed, Bool.and_true] using last
        refine writing_written writes
          ((is w holds covers there (writing_inUse writes used)).written writes used) ?_
        rw [State.applyAll_append] at covers ⊢
        exact valued_kept row.laws walked (acts_wellFormed row.laws wf formed.1) formed.2
          (place_rootless found) value w holds covers

variable (R src st0) in
/-- The last of the acts that give the place `p` the value of `e` writes one of
the place's type [TYPE-5]. -/
def AssignsTyped (rd : ActReads (R.setting src)) (fuel : Nat) (p e : Tree) : Prop :=
  ∀ tag tag' acts v ws,
    exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel tag e = some (acts, v) →
    targetActs rd fuel tag' v p = some ws → st0.actsFormed (acts ++ ws) = true →
    ∀ before act, before ++ [act] = acts ++ ws → act.WritesTyped (st0.applyAll before)

/-- Saving the old value changes just the temporary's root. The actual
reference record at the next write excludes that root from the target, so the
target is there, and its root holds an owned value, before the old value is saved. -/
theorem replace_borrow (bindings : BindingRows R src m f strand) (plain : strand.reach.redirect = [])
    (spare : Spare R src m f strand) {x : String} {p : Place} {keys : List Place}
    {next : Row SourcePt} {t : Store} {es : List RowEvent}
    {Post : Store → List RowEvent → Control SourcePt → Prop} {Site : Prop}
    (ending : BindingEnd next)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.read (Place.binding f.readAct x) fun o => .write (Place.binding f.readAct displacedName) o
        (.write (Place.binding f.readAct x) (.ref p keys) next)) t es) :
    t.borrowedThere p = true ∨ Does strand.reach Post Site
      (.read (Place.binding f.readAct x) fun o => .write (Place.binding f.readAct displacedName) o
        (.write (Place.binding f.readAct x) (.ref p keys) next)) t es := by
  let dst := Place.binding f.readAct x
  let old := Place.binding f.readAct displacedName
  let value := Held.ref p keys
  let last : Row SourcePt := .write dst value next
  let read : Row SourcePt := .read dst fun o => .write old o last
  obtain ⟨added, row, u, step⟩ : ∃ added row u, RowAdvance strand.reach read t
      { kind := .read, place := dst.redirectBy strand.reach.redirect } added row u := bindings.goes path
  have ran := step.runs es
  have cut := RowPrefix.step path step
  unfold read at step
  cases step with
  | read _access _defined _holds =>
    rename_i o
    obtain ⟨saved, row, u, move⟩ : ∃ saved row u, RowAdvance strand.reach (.write old o last) t
        { kind := .write, place := old.redirectBy strand.reach.redirect } saved row u := bindings.goes cut
    have ran' := move.runs (es ++ [.access { kind := .read, place := dst.redirectBy strand.reach.redirect } none])
    have atWrite := RowPrefix.step cut move
    cases move with
    | write _ _ put =>
      rcases bindings.written x p keys next u _ ending atWrite with bound | done
      · left
        obtain ⟨added, row, final, step⟩ : ∃ added row final, RowAdvance strand.reach last u
            { kind := .write, place := dst.redirectBy strand.reach.redirect } added row final :=
          bindings.goes atWrite
        have records := spare.records _ _ _ (RowPrefix.step atWrite step)
        unfold last at step
        cases step with
        | write =>
          rw [plain] at records put
          have away : p.root ≠ old.root := records dst.root [p] value.support
            (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) p (.inl List.mem_cons_self)
          obtain ⟨there, held⟩ := Bool.and_eq_true_iff.mp bound.present
          have same : u.root? p.root = t.root? p.root := by
            obtain ⟨_, eq, _⟩ := FrameStep.put_root put
            rw [eq]
            exact Store.root?_setRoot_other t _ away
          refine Bool.and_eq_true_iff.mpr ⟨(PlaceFrame.put_exists_of_not_above (q := p) put
            (fun covers => (away (ov_covers_iff.mp covers).1).elim)).symm.trans there, ?_⟩
          exact (PlaceFrame.owns_of_root same).symm.trans held
      · right
        change Does strand.reach Post Site read t es
        unfold Does
        rw [ran, ran']
        exact done Post Site

/-- An assignment's write over a value: the row reads the value, keeps it in
the temporary and writes. The edge has only the write. -/
theorem does_displaced {origin : Option (ArrivalAt (R.setting src))} {base : State (R.setting src)}
    (row : AtRow R src env entryStart m prior s f base strand fn pt pi rd fuel written)
    {done : List (Act (R.setting src))} {act : Act (R.setting src)} {p : Place} {h : Held} {next : Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop} (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (edge : OnEdge R src f st0 (done ++ [act])) (typed : act.WritesTyped (st0.applyAll done))
    (written : a.store.placeExists p = true → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      WrittenAt (st0.applyAll done) v a p (some h) act ∧ WriteStands (st0.applyAll done) v a act)
    (spare : Spare R src m f strand) (unnamed : ∀ r ∈ (st0.applyAll done).roots, r.1 ≠ displacedName)
    (unnamed' : ∀ r ∈ (st0.applyAll (done ++ [act])).roots, r.1 ≠ displacedName)
    (stood : Stood R src m s f st0 strand
      (.read p fun o => .write (Place.binding f.readAct displacedName) o (.write p h next)) acc done a)
    (rest : ∀ b out t acc, AlongFrom R src m prior s f st0 inputs origin (done ++ [act]) b out →
      (∀ walk, RowLeaves m s f.readAct acc t (st0.applyAll (done ++ [act])) b [] [displacedName]
        (owedConsumes strand.reach [] [(Place.binding f.readAct displacedName, walk)])) →
      Does strand.reach Post (RowSite R src origin) next t acc) :
    Does strand.reach Post (RowSite R src origin)
      (.read p fun o => .write (Place.binding f.readAct displacedName) o (.write p h next)) a.store acc := by
  have same : ∀ q : Place, q.redirectBy strand.reach.redirect = q := fun q => by rw [row.plain]; rfl
  have unread : ∀ why, "a read of a place that does not exist, holds no value or does not admit it" = why →
      stuckOwner why = some .operations → RowSite R src origin := by
    intro why eq owner
    rw [← eq, read_owned] at owner
    cases owner
  have unwritten : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → RowSite R src origin := by
    intro why eq owner
    rw [← eq, ownership_owns.2.2.2] at owner
    cases owner
  cases hd : ({ kind := .read, place := p } : Access).defined a.store strand.reach.holding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · exact unread why (RowResult.stuck.inj eq)
  | true =>
    have exists_ : a.store.placeExists p = true := by
      simp only [Access.defined, Bool.and_eq_true] at hd
      exact hd.1.1
    cases hg : a.store.get? p with
    | none =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hg] at eq
      · cases eq
      · exact unread why (RowResult.stuck.inj eq)
    | some o =>
      have apart : (Place.binding f.readAct displacedName).root ≠ p.root :=
        Ne.symm (spare.target _ _ _ _ _ stood.path)
      obtain ⟨t1, hp1⟩ : ∃ t1, a.store.put (Place.binding f.readAct displacedName) (some o) = some t1 := ⟨_, rfl⟩
      cases hd1 : ({ kind := .write, place := Place.binding f.readAct displacedName } : Access).defined a.store
          strand.reach.writeHolding with
      | false =>
        refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hg, hd1] at eq
        · cases eq
        · exact unwritten why (RowResult.stuck.inj eq)
      | true =>
        cases hd2 : ({ kind := .write, place := p } : Access).defined t1 strand.reach.writeHolding with
        | false =>
          refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;>
            simp only [execRow, same, hd, hg, hd1, hp1, hd2] at eq
          · cases eq
          · exact unwritten why (RowResult.stuck.inj eq)
        | true =>
          cases hp2 : t1.put p (some h) with
          | none =>
            refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;>
              simp only [execRow, same, hd, hg, hd1, hp1, hd2, hp2] at eq
            · cases eq
            · exact unwritten why (RowResult.stuck.inj eq)
          | some t2 =>
            obtain ⟨u1, u2, one, two, alike⟩ := put_comm (p := Place.binding f.readAct displacedName) (q := p) apart hp1 hp2
            have path := (stood.path.step
              (.read (a := { kind := .read, place := p }) (by rw [same]) hd hg)).step
              (.write (a := { kind := .write, place := Place.binding f.readAct displacedName }) (by rw [same]) hd1 hp1)
            have move : RowAdvance strand.reach (.write p h next) t1 { kind := .write, place := p }
                (RowEvent.ofWrite { kind := .write, place := p } p h) next t2 :=
              .write (by rw [same]) hd2 hp2
            have binds := spare.records _ _ _ path
            have kept : ValidAs m s f.readAct (acc ++ [.access { kind := .read, place := p } none] ++
                RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct displacedName }
                  (Place.binding f.readAct displacedName) o) (st0.applyAll done) a := by
              intro r mem
              rw [stood.valid r mem, List.append_assoc]
              rw [List.append_assoc] at binds
              refine (valid_records_apart _ (fun ev mem' => ?_) (unreferred_emit spare.trace (spare.records _ _ _ stood.path))
                fun q ts b mem' => binds q ts b (List.mem_append_right _ mem')).symm
              rcases List.mem_append.1 mem' with mem' | mem'
              · rw [List.mem_singleton.1 mem']
                exact .inl rfl
              · rcases ofWrite_mem mem' with rfl | ⟨ts, rfl⟩
                · exact .inr rfl
                · exact fun same => unnamed r mem (Root.binding.inj same).2.symm
            obtain ⟨b, out, taken, eqs, places, left⟩ := row.writes.takes s f strand row.ready row.at_ act
              (st0.applyAll done) a held _ (along.inRow kept.validWith edge) typed p (some h) u1 (written exists_)
              (fun _ => ⟨_, .inl ⟨_, _, _, _, path, move⟩⟩) one
            have two : some (u1.setRoot (.binding f.readAct displacedName) (some o)) = some u2 := two
            cases two
            have beside : StrandLocal.SameOn (fun r => r ≠ .binding f.readAct displacedName) b.store t2 := by
              rw [eqs]
              exact ⟨fun r ne => (alike.root r trivial).symm.trans (Store.root?_setRoot_other _ _ ne),
                fun c n _ => (alike.act c n trivial).symm⟩
            have after : (st0.applyAll done).perform act = st0.applyAll (done ++ [act]) := by
              rw [State.applyAll_append]
              rfl
            rw [after] at left
            have valid := left t2 (Or.inl ⟨_, _, _, _, path, move⟩) (by
              intro r mem h' there _
              have e := beside.root (.binding f.readAct r.1) fun same => unnamed' r mem (Root.binding.inj same).2
              rw [eqs] at e
              exact e.trans there)
            have valid := valid.2 kept
            have far := unreferred_emit (s := s) spare.trace (spare.records _ _ _ (path.step move))
            have rest := rest b out t2 _ (along.step taken fun _ => places) fun walk => by
              rw [owed_one row.plain]
              exact {
              valid := fun r mem => (valid r mem).trans (valid_records_apart _ (fun ev mem' => (by
                rw [List.mem_singleton.1 mem']
                exact .inr rfl)) far (fun q ts b mem' => by
                  cases List.mem_singleton.1 mem')).symm
              beside := by
                show Beside f.readAct [displacedName] b.store (t2.setRoot (.binding f.readAct displacedName) none)
                refine ⟨fun r ne => ?_, fun c n ne => beside.act c n (ne _ (List.mem_singleton.2 rfl))⟩
                have ne := ne _ (List.mem_singleton.2 rfl)
                exact (Store.root?_setRoot_other _ _ ne).trans (beside.root r ne)
              apart := fun x mem => .inr (by
                rw [List.mem_singleton.1 mem]
                exact ⟨displaced_reserved, unnamed'⟩)
              owned := fun _ _ mem => by cases mem }
            refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;>
              simp only [execRow, same, hd, hg, hd1, hp1, hd2, hp2] at eq
            · exact rest.1 t' events c eq
            · exact rest.2 why eq

/-! ## An assignment of an expression's value -/

/-- Acts that place no root give none the temporary's name. -/
theorem unnamed_after {σ : StateSetting} {st : State σ} {acts : List (Act σ)}
    (rootless : DescribeProof.Formed.Rootless acts) (unnamed : ∀ r ∈ st.roots, r.1 ≠ displacedName) :
    ∀ r ∈ (st.applyAll acts).roots, r.1 ≠ displacedName := by
  intro r mem
  obtain ⟨r', mem', same⟩ := rootless_roots rootless st r mem
  rw [← same]
  exact unnamed r' mem'

/-- The target has been located. An assignment may need to save the
old value before writing, regardless of where the new value came from. -/
def assignmentRow (old : Option TargetValue) (act : ActId) (p : Place) (h : Held)
    (go : List (Place × (Owned → List ObjId)) → Row SourcePt) : Row SourcePt :=
  match old with
  | none => .outside "whether an assignment's target holds a value waits for part L4"
  | some .vacant => .write p h (go [])
  | some (.held walk) =>
    let tmp := Place.binding act displacedName
    .read p fun o => .write tmp o (.write p h (go [(tmp, walk)]))

theorem does_assign {origin : Option (ArrivalAt (R.setting src))} {base : State (R.setting src)}
    (row : AtRow R src env entryStart m prior s f base strand fn pt pi rd fuel written)
    {done : List (Act (R.setting src))} {act : Act (R.setting src)} {p : Place} {h : Held}
    {Post : Store → List RowEvent → Control SourcePt → Prop}
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (onEdge : OnEdge R src f st0 (done ++ [act])) (typed : act.WritesTyped (st0.applyAll done))
    (writes : a.store.placeExists p = true → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      WrittenAt (st0.applyAll done) v a p (some h) act ∧ WriteStands (st0.applyAll done) v a act)
    (spare : Spare R src m f strand) (rootless : Rootless (done ++ [act]))
    (unnamed : ∀ r ∈ st0.roots, r.1 ≠ displacedName)
    (old : Option TargetValue) (go : List (Place × (Owned → List ObjId)) → Row SourcePt)
    (stood : Stood R src m s f st0 strand (assignmentRow old f.readAct p h go) acc done a)
    (vacant : ∀ b out es, AlongFrom R src m prior s f st0 inputs origin (done ++ [act]) b out →
      ValidAs m s f.readAct es (st0.applyAll (done ++ [act])) b →
      Does strand.reach Post (RowSite R src origin) (go []) b.store es)
    (occupied : ∀ walk b out t es, AlongFrom R src m prior s f st0 inputs origin (done ++ [act]) b out →
      RowLeaves m s f.readAct es t (st0.applyAll (done ++ [act])) b [] [displacedName]
        (owedConsumes strand.reach [] [(Place.binding f.readAct displacedName, walk)]) →
      Does strand.reach Post (RowSite R src origin) (go [(Place.binding f.readAct displacedName, walk)]) t es) :
    Does strand.reach Post (RowSite R src origin) (assignmentRow old f.readAct p h go) a.store acc := by
  unfold assignmentRow at stood ⊢
  revert stood
  split <;> intro stood
  · exact does_outside fun owner => absurd owner (by decide +kernel)
  · exact does_write row.writes row.ready row.at_ row.plain along onEdge typed writes stood
      fun b out es more next _ _ => vacant b out es more next.valid
  · exact does_displaced row along onEdge typed writes spare
      (unnamed_after (fun x mem => rootless x (List.mem_append_left _ mem)) unnamed)
      (unnamed_after rootless unnamed) stood fun b out t es more left => occupied _ b out t es more (left _)

theorem set_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "set_stmt") {p e : Tree} (target : pi.stmt.kids.find? (·.prod == "place") = some p)
    (within : Walked fn f.point.pos written p) (place : p.prod = "place") (expr : pi.stmt.kids.find? (·.prod == "expr") = some e)
    (inside : (f.point.pos, written e) ∈ typedExprs fn)
    (given : ∀ tag v ws, targetActs rd fuel tag v p = some ws → (rd.exprTy e).isSome = true)
    (update : updateOf (R.params src) (R.source src) pi.stmt = none)
    (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) name e = none)
    (object : objectOf (R.params src) (R.source src) e = none)
    (spare : Spare R src m f strand)
    (unnamed : ∀ r ∈ st0.roots, r.1 ≠ displacedName)
    (fits : AssignsTyped R src st0 rd fuel p e)
    (bindings : BindingRows R src m f strand)
    (borrowTy : borrowedOutright e ≠ none → ∀ ty, rd.exprTy e = some ty → ∃ t, (R.setting src).referent ty = some t)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  have here : fn.name = name := row.named.symm
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"value"}" e with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early0, test, kind, target, expr, here, declared, object, gives, Option.getD_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
  | some found =>
    obtain ⟨acts, v⟩ := found
    have library := no_instance gives name none
    cases writes : targetActs rd fuel s!"{pos}.{0} {"written"}" v p with
    | none =>
      refine absurd ?_ row.some_
      simp only [stmtEdges, early0, test, kind, target, expr, here, declared, object, gives, writes, Option.getD_none,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    | some ws =>
      have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd
          fuel = mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body pos) (acts ++ ws) none [] := by
        simp only [stmtEdges, early0, test, kind, target, expr, here, declared, object, gives, writes, Option.getD_none,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have rootless := rootless_append (expr_rootless gives) (target_rootless writes)
      have updated : targetUpdateOf? (R.params src) (R.source src) name pi.stmt = none := by
        simp only [targetUpdateOf?, expr, Option.bind_some, library]
      obtain ⟨⟨after, kept⟩, edge_⟩ :=
        kept_onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
          rootless.plain
      have formed_ : st0.actsFormed (acts ++ ws) = true := by
        obtain ⟨after, mem⟩ := edge_
        exact row.formed _ after mem
      unfold Takes
      have stood := begun.stood
      revert stood
      rw [edges]
      simp only [stmtRow, early0, kind, target, expr, update, updated, call, object, library, next, row.scope,
        row.fuels, BEq.rfl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      intro stood
      have valueOrigin := row.childOrigin rfl (by rw [kind]; decide) (List.mem_of_find?_eq_some expr) (.inl (DescribeProof.RootTypes.found_prod expr))
      refine does_borrow (rd := rd) stood.path ?_ fun present => ?_
      · intro direct t es place keys cut
        obtain ⟨ty, typed⟩ := Option.isSome_iff_exists.mp (given _ _ _ writes)
        obtain ⟨base, refers⟩ := borrowTy direct ty typed
        have typedAfter := (row.expressions.values s f strand row.ready row.at_ fn row.fn_ _ rd fuel _ written
          row.reads e inside valueOrigin _ acts v gives _ a held acc (begun.along.inRow (acts := acts) stood.valid.validWith edge_.before)).1
        obtain ⟨x, bare⟩ := borrow_target row.laws row.wellFormed writes formed_ kept (typedAfter ty typed) refers
          (R.params src) (R.source src) f.readAct
        simp only [bare] at cut ⊢
        by_cases short : fuel = 1
        · rw [ite_eq_left short]
          exact .inr (does_outside fun owner => absurd owner (by decide +kernel))
        rw [ite_eq_right short] at cut ⊢
        split at cut
        · exact .inr (does_outside fun owner => absurd owner (by decide +kernel))
        · exact (bindings.written x place keys _ t es binding_edge cut).imp
            DescribeProof.BoundBorrow.present (fun done => done _ _)
        · exact replace_borrow bindings row.plain spare binding_edge cut
      refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside valueOrigin gives begun.along
        edge_.before stood present ?_
      intro h b out acc along _ stood value
      refine does_target row (row.childOrigin rfl (by rw [kind]; decide)
        (List.mem_of_find?_eq_some target) (.inr (.inr place))) within place writes along edge_ row.wellFormed formed_
        (fun v holds covers => ⟨(value v holds covers).1, (value v holds covers).2 (given _ _ _ writes)⟩) stood
        fun q act before c last acc along' stood eq written => ?_
      have edge' : OnEdge R src f st0 (before ++ [act]) := by
        rw [eq]
        exact edge_
      have rootless' : DescribeProof.Formed.Rootless (before ++ [act]) := eq ▸ rootless
      refine does_assign (p := q.place) (h := h) row along' edge' (fits _ _ _ _ _ gives writes formed_ _ _ eq)
        written spare rootless' unnamed
        ((R.params src).displaced (R.source src) ⟨name, pos, 0, caller⟩ f.readAct)
        (fun rel => edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos 0 [] (followingWith fn.body pos) rel)
        stood ?_ ?_
      · intro d last' acc along'' valid
        rw [eq] at along'' valid
        exact row.goes rootless.within (row.places along'' edge_ rootless) along'' valid
      · intro walk d last' t acc along'' left
        rw [eq] at along'' left
        refine row.goesWith (fun x mem q ph n hn same => ?_) rootless.within (row.places along'' edge_ rootless) along''
          left
        rw [List.mem_singleton.1 mem] at same
        exact (row.bindings q ph n hn).2 (Root.binding.inj same).2.symm

/-! ## A delivery to an initializer -/

theorem give_after_takes {phase : Nat}
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "give_stmt") (at_ : phase = 1 ∨ phase = 13) {q : SPos} {x : String} {e : Tree}
    (init : enclosingInit fn.body pos = some (q, x)) (expr : pi.stmt.kids.find? (·.prod == "expr") = some e)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, phase, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, phase, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  refine jump_takes row.toAtPoint (hidden := []) (target := followingWith fn.body q) (fun _ h => by cases h) ?_ ?_ begun
  · rcases at_ with rfl | rfl <;>
      simp only [stmtEdges, early1, early13, test, kind, init, Option.getD_none, Option.bind_some, ↓reduceIte]
  · rcases at_ with rfl | rfl <;> simp [stmtRow, early1, early13, kind, init, expr]

theorem give_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "give_stmt") {q : SPos} {x : String} {e : Tree}
    (init : enclosingInit fn.body pos = some (q, x)) (expr : pi.stmt.kids.find? (·.prod == "expr") = some e)
    (inside : (f.point.pos, written e) ∈ typedExprs fn) (given : (rd.exprTy e).isSome = true)
    (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) name e = none)
    (object : objectOf (R.params src) (R.source src) e = none)
    (bindings : BindingRows R src m f strand)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  have here : fn.name = name := row.named.symm
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"value"}" e with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early0, test, kind, init, expr, here, declared, object, gives, Option.getD_none, ↓reduceIte]
  | some found =>
    obtain ⟨acts, v⟩ := found
    have library := no_instance gives name none
    have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd
        fuel = mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body q)
          (acts ++ [.declare x (binderName x q) v s!"{pos}.{0} {"version"}"]) none [] := by
      simp only [stmtEdges, early0, test, kind, init, expr, here, declared, object, gives, Option.getD_none, ↓reduceIte]
    have edge_ : OnEdge R src f st0 (acts ++ [.declare x (binderName x q) v s!"{pos}.{0} {"version"}"]) :=
      onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
        (plain_append (expr_rootless gives).plain (plain_cons rfl plain_nil))
    unfold Takes
    have stood := begun.stood
    revert stood
    rw [edges]
    simp only [stmtRow, early0, kind, init, expr, call, object, library, row.scope, row.fuels, Nat.reduceBEq,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    intro stood
    refine does_binding (rd := rd) bindings binding_edge stood.path fun present => ?_
    refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside (row.childOrigin rfl (by rw [kind]; decide) (List.mem_of_find?_eq_some expr) (.inl (DescribeProof.RootTypes.found_prod expr))) gives begun.along
      edge_.before stood present ?_
    intro h b out acc along _ stood value
    refine does_write row.writes row.ready row.at_ row.plain along edge_ trivial
      (fun _ => declares along (binder_own _ _) fun v holds covers =>
        ⟨(value v holds covers).1, (value v holds covers).2 given⟩) stood fun c last acc along' stood _ kept => ?_
    exact row.goes (within_append (expr_rootless gives).within (within_one rfl))
      (fun r => (congrFun kept r).trans (row.places along edge_.before (expr_rootless gives) r)) along' stood.valid

/-! ## A branch on a condition's value -/

/-- What a conditional's row does with its condition's value (`stmtRow`): it
goes on where the edge of the value goes. -/
def branchRow (P : SourcePt) (first other : Option Arrival) (h : Held) : Row SourcePt :=
  match h with
  | .owned (.agg false 1 .nil) => goOn P first
  | .owned (.agg false 0 .nil) => goOn P other
  | _ => .outside "a condition that is no Bool"

/-- A branch adds facts, and no root. -/
theorem valid_branch {acts : List (Act (R.setting src))} {v site : String} {truth : Bool}
    (valid : ValidAs m s f.readAct acc (st0.applyAll acts) a) :
    ValidAs m s f.readAct acc (st0.applyAll (acts ++ [.branch v truth site])) a := by
  intro r mem
  rw [State.applyAll_append] at mem
  have mem : r ∈ ((st0.applyAll acts).branch v truth site).roots := mem
  have same : ((st0.applyAll acts).branch v truth site).roots = (st0.applyAll acts).roots := by
    unfold State.branch State.addFact
    dsimp only
    split <;> rfl
  rw [same] at mem
  exact valid r mem

/-- A branch gives no root a place. -/
theorem branch_along {origin : Option (ArrivalAt (R.setting src))} {acts : List (Act (R.setting src))} {v site : String} {truth : Bool}
    {b : ArrivalAt (R.setting src)} {out : SValuation → Prop} (along : AlongFrom R src m prior s f st0 inputs origin acts a held)
    (taken : ActsTaken (R.setting src) (st0.applyAll acts) [.branch v truth site] a b held out) :
    AlongFrom R src m prior s f st0 inputs origin (acts ++ [.branch v truth site]) b out :=
  along.step taken (places_stay taken (rootless_one rfl))

/-- The two edges of a conditional, on the value `v` of its condition. -/
theorem does_branch {P : SourcePt} {stmt : Tree} {acts : List (Act (R.setting src))} {v yes no : String}
    {first other : Option Arrival} {es : List (SymEdge (R.setting src))}
    (stays : ∀ k, leavesAtomic fn.body P.pos P.pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn P.pos P.phase P.pos (leavePhase k) [] = [])
    (made : ∀ e ∈ mkEdge fn P [] 0 (testTarget posInfo fn P.pos P.phase [] stmt 0 first) (acts ++ [.branch v true yes])
          none [] ++
        mkEdge fn P [] 1 (testTarget posInfo fn P.pos P.phase [] stmt 1 other) (acts ++ [.branch v false no]) none [],
      e ∈ es)
    (typed : (st0.applyAll acts).tyOf ((st0.applyAll acts).canon v) = some (R.setting src).truth)
    (within : Within acts) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : Along R src m prior s f st0 inputs acts a held)
    (valid : ValidAs m s f.readAct acc (st0.applyAll acts) a) {h : Held}
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll acts) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll acts)) ((st0.applyAll acts).canon v) = some h) :
    Does strand.reach (Went R src m prior s f st0 inputs strand.reach es) (R.SiteReached src)
      (branchRow P (testTarget posInfo fn P.pos P.phase [] stmt 0 first)
        (testTarget posInfo fn P.pos P.phase [] stmt 1 other) h) a.store acc := by
  revert value
  unfold branchRow
  split <;> intro value
  · exact does_goOn (valid_branch valid) (stays 0) (quiet 0) (within_append within (within_one rfl))
      places (branch_along along (taken_branch (truth := true) typed value)) fun e mem =>
      made e (List.mem_append_left _ mem)
  · exact does_goOn (valid_branch valid) (stays 1) (quiet 1) (within_append within (within_one rfl))
      places (branch_along along (taken_branch (truth := false) typed value)) fun e mem =>
      made e (List.mem_append_right _ mem)
  · exact does_outside fun owner => absurd owner (by decide +kernel)

/-- A row that evaluates a condition and branches on it. -/
theorem condition_takes {P : SourcePt}
    (row : AtRow R src env entryStart m prior s f st0 strand fn P pi rd fuel written) {c : Tree}
    (origin : RowOrigin R src f fn rd f.point.pos written c) (inside : (f.point.pos, written c) ∈ typedExprs fn) {tag v yes no : String} {acts : List (Act (R.setting src))}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel tag c =
      some (acts, v)) {first other : Option Arrival}
    (stays : ∀ k, leavesAtomic fn.body P.pos P.pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn P.pos P.phase P.pos (leavePhase k) [] = [])
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn P pi.stmt rd fuel =
      mkEdge fn P [] 0 (testTarget posInfo fn P.pos P.phase [] pi.stmt 0 first) (acts ++ [.branch v true yes]) none [] ++
        mkEdge fn P [] 1 (testTarget posInfo fn P.pos P.phase [] pi.stmt 1 other) (acts ++ [.branch v false no]) none [])
    (steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo P f.readAct fn pi =
      withExpr (R.params src) (R.source src) f.readAct rd.names fuel c
        (branchRow P (testTarget posInfo fn P.pos P.phase [] pi.stmt 0 first)
          (testTarget posInfo fn P.pos P.phase [] pi.stmt 1 other)))
    (typed : rd.exprTy c = some (R.setting src).truth)
    (begun : Begun R src m prior s f st0 inputs strand fn P pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn P pi rd fuel a.store acc := by
  have edge_ : OnEdge R src f st0 acts := by
    cases left : mkEdge fn P [] 0 (testTarget posInfo fn P.pos P.phase [] pi.stmt 0 first) (acts ++ [.branch v true yes])
        none [] with
    | cons e es =>
      refine OnEdge.before (onEdge_of_made (fn := fn) (acts := acts ++ [.branch v true yes])
        (pt := P) (established := []) (k := 0) (target := testTarget posInfo fn P.pos P.phase [] pi.stmt 0 first)
        (owns := []) (fun e mem => row.listed e ?_) (by rw [left]; exact List.cons_ne_nil _ _)
        (plain_append (expr_rootless gives).plain (plain_cons rfl plain_nil)))
      rw [edges]
      exact List.mem_append_left _ mem
    | nil =>
      refine OnEdge.before (onEdge_of_made (fn := fn) (acts := acts ++ [.branch v false no])
        (pt := P) (established := []) (k := 1) (target := testTarget posInfo fn P.pos P.phase [] pi.stmt 1 other)
        (owns := []) (fun e mem => row.listed e ?_) (fun none_ => row.some_ ?_)
        (plain_append (expr_rootless gives).plain (plain_cons rfl plain_nil)))
      · rw [edges]
        exact List.mem_append_right _ mem
      · rw [edges, left, none_]
        rfl
  have typed : (st0.applyAll acts).tyOf ((st0.applyAll acts).canon v) = some (R.setting src).truth :=
    (row.expressions.values s f strand row.ready row.at_ fn row.fn_ pi.stmt rd fuel f.point.pos written row.reads c
      inside origin tag acts v gives _ a held acc (begun.along.inRow begun.stood.valid.validWith edge_)).1 _ typed
  unfold Takes
  have stood := begun.stood
  rw [steps] at stood
  rw [edges, steps]
  -- A reference does not choose a branch. No later operation can stop here.
  by_cases ref : ∃ t events p keys, Walks (Q := SourcePt) strand.reach a.store
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel c) (.gives t events (.ref p keys))
  · obtain ⟨_, _, _, _, walk⟩ := ref
    refine does_walk walk ?_ (fun _ eq => nomatch eq)
    intro _ _ _ eq
    cases eq
    exact does_outside (fun owner => absurd owner (by decide +kernel))
  refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside origin gives begun.along edge_ stood
    (fun _ t events p keys walk => (ref ⟨t, events, p, keys, walk⟩).elim) ?_
  intro h b out acc along _ stood value
  exact does_branch stays quiet (fun _ mem => mem) typed (expr_rootless gives).within
    (row.places along edge_ (expr_rootless gives)) along stood.valid fun v holds covers => (value v holds covers).1

theorem if_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "if_stmt" ∨ pi.stmt.prod = "value_if") {c : Tree} (expr : pi.stmt.kids.find? (·.prod == "expr") = some c)
    (inside : (f.point.pos, written c) ∈ typedExprs fn) (call : callOf (R.params src) (R.source src) c = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) name c = none)
    (object : objectOf (R.params src) (R.source src) c = none)
    (typed : rd.exprTy c = some (R.setting src).truth)
    (stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn pos 0 pos (leavePhase k) [] = [])
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  have here : fn.name = name := row.named.symm
  have form : valueForm? pi.stmt = none := by
    rcases kind with kind | kind <;> simp [valueForm?, kind]
  have test : testKind? pi.stmt = some "if_stmt" := by
    rcases kind with kind | kind <;> simp [testKind?, form, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"condition"}" c with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early0, test, form, expr, here, declared, gives, Option.getD_none, Option.getD_some, ↓reduceIte]
  | some found =>
    obtain ⟨acts, v⟩ := found
    have library := no_instance gives name none
    refine condition_takes row (row.childOrigin rfl (by rcases kind with h | h <;> rw [h] <;> decide)
      (List.mem_of_find?_eq_some expr) (.inl (DescribeProof.RootTypes.found_prod expr))) inside gives
      (first := testEdge fn.body pos pi.stmt (followingWith fn.body pos) 0)
      (other := testEdge fn.body pos pi.stmt (followingWith fn.body pos) 1)
      (yes := s!"{pos}.{0} {"true"}") (no := s!"{pos}.{0} {"false"}") stays quiet ?_ ?_ typed begun
    · simp only [stmtEdges, early0, test, form, expr, here, declared, gives, Option.getD_none, Option.getD_some,
        Nat.reduceBEq, Bool.false_eq_true, List.append_nil, ↓reduceIte]
    · rcases kind with kind | kind
      all_goals
        simp only [stmtRow, early0, kind, expr, call, object, library, next, row.scope, row.fuels, BEq.rfl,
          Nat.reduceBEq, Bool.false_eq_true, List.append_nil, ↓reduceIte] <;> rfl

/-- A binding whose initializer is a conditional. -/
theorem value_if_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "let_stmt") (bound : formOf pi.stmt = none) {w : Tree}
    (form : valueForm? pi.stmt = some w) (test : w.prod = "value_if") {c : Tree}
    (expr : w.kids.find? (·.prod == "expr") = some c)
    (inside : (f.point.pos, written c) ∈ typedExprs fn) (call : callOf (R.params src) (R.source src) c = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) name c = none)
    (object : objectOf (R.params src) (R.source src) c = none)
    (typed : rd.exprTy c = some (R.setting src).truth)
    (stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn pos 0 pos (leavePhase k) [] = [])
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  have here : fn.name = name := row.named.symm
  have test' : testKind? pi.stmt = some "if_stmt" := by simp [testKind?, form, test]
  have next : pi.next = followingWith fn.body pos := row.next
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"condition"}" c with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, early0, test', form, expr, here, declared, gives, Option.getD_some, ↓reduceIte]
  | some found =>
    obtain ⟨acts, v⟩ := found
    have library := no_instance gives name none
    refine condition_takes row (row.sideOrigin rfl kind (DescribeProof.EntryCalls.value_side form).1
      (.inr (.inr (.inl test))) expr) inside gives
      (first := testEdge fn.body pos pi.stmt (followingWith fn.body pos) 0)
      (other := testEdge fn.body pos pi.stmt (followingWith fn.body pos) 1)
      (yes := s!"{pos}.{0} {"true"}") (no := s!"{pos}.{0} {"false"}") stays quiet ?_ ?_ typed begun
    · simp only [stmtEdges, early0, test', form, expr, here, declared, gives, Option.getD_some,
        Nat.reduceBEq, Bool.false_eq_true, List.append_nil, ↓reduceIte]
    · simp only [stmtRow, early0, kind, bound, form, test, expr, call, object, library, next, row.scope, row.fuels,
        BEq.rfl, Nat.reduceBEq, Bool.false_eq_true, List.append_nil, ↓reduceIte] <;> rfl

end Writing

end FormsProof

end Kernel
