module

public import Whitefoot.DescribeProof.Forms.PartReads
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.DescribeProof.Forms.Simple
public import Whitefoot.DescribeProof.Forms.Returning.Aside

/-!
# Payloads read in a binding only the acts have (part L8, #2122)

A match whose scrutinee is no place holds the value in the row alone, while its
acts put it into a binding of their own (`aside_declared`), read the payloads
there (`aside_parts`) and declare the arm's binders. The row writes those from a
store that lacks the acts' binding (`does_binds_beside`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof StateProof.Growing StateProof.ValueActs

theorem partsList_get : ∀ (ps : Parts) (i : Nat), (partsOf.partsList ps)[i]? = ps.get? i
  | .nil, _ => rfl
  | .vacant _, 0 => rfl
  | .full _ _, 0 => rfl
  | .vacant r, i + 1 => by
    show (none :: partsOf.partsList r)[i + 1]? = r.get? i
    rw [List.getElem?_cons_succ]
    exact partsList_get r i
  | .full v r, i + 1 => by
    show (some v :: partsOf.partsList r)[i + 1]? = r.get? i
    rw [List.getElem?_cons_succ]
    exact partsList_get r i

section Aside

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {fn : SourceFn} {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {acc : List RowEvent}
  {origin : Option (ArrivalAt (R.setting src))}

/-- The acts of an edge up to where roots only they have leave are on an edge of
the point. -/
theorem onEdge_upto {pt : SourcePt} {established : List String} {k : Nat} {target : Option Arrival}
    {acts more : List (Act (R.setting src))} {owns : List (String × String)}
    (listed : ∀ e ∈ mkEdge fn pt established k target (acts ++ more) none owns, EdgeListed R src f st0 e)
    (some_ : mkEdge fn pt established k target (acts ++ more) none owns ≠ [])
    (plain : DescribeProof.Formed.Plain acts) : OnEdge R src f st0 acts := by
  unfold mkEdge at listed some_
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none =>
    rw [h] at some_
    exact absurd rfl some_
  | some q =>
    rw [h] at listed
    obtain ⟨acts', begins, _, mem⟩ := listed _ (List.mem_singleton.2 rfl)
    obtain ⟨after, eq⟩ := begins.1 acts _ (List.append_assoc _ _ _) plain
    exact ⟨after, eq ▸ mem⟩

variable (R src m s f st0) in
/-- The binding `o`, which only the acts have, holds the value `v` of the type
`ty` in the arrival, and the state has it at the version `ver`. -/
structure Aside (acc : List RowEvent) (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src))
    (o ver : String) (v : Owned) (ty : (R.setting src).Ty) : Prop where
  at_ : a.place o = some (Place.binding f.readAct o)
  root : a.store.root? (.binding f.readAct o) = some (.owned v)
  own : (st0.applyAll done).formal? o = none
  now : (st0.applyAll done).rootVer o = some ver
  typed : (st0.applyAll done).tyOf ver = some ty
  valid : ValidAs m s f.readAct acc (st0.applyAll done) a

/-- A payload of the value is read in such a binding. The arrival stays, and the
name of the read has the payload. -/
theorem aside_part_from (formedAt : ∀ acts, OnEdge R src f st0 acts → st0.actsFormed acts = true)
    (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true) {o ver : String}
    {v u : Owned} {ty : (R.setting src).Ty} {y : PartTaken (R.setting src)}
    (edge : OnEdge R src f st0 (done ++ [y.act])) (aside : Aside R src m s f st0 acc done a o ver v ty)
    {variant field : String} (step : y.step = .payload variant field)
    (reads : y.act = .read y.name o [y.step]) (steps : StepsTo (R.setting src) ty v y.step y.index)
    (part : (partsOf v)[y.index]? = some (some u)) :
    ∃ out, ActsTaken (R.setting src) (st0.applyAll done) [y.act] a a held out ∧
      Aside R src m s f st0 acc (done ++ [y.act]) a o ver v ty ∧
      ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ [y.act])) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [y.act])))
            ((st0.applyAll (done ++ [y.act])).canon y.name) = some (.owned u) ∧
          ValueTyped (st0.applyAll (done ++ [y.act])) w y.name := by
  obtain ⟨step', index, name, act⟩ := y
  dsimp only at *
  subst step
  subst reads
  obtain ⟨variants, payload⟩ := steps
  obtain ⟨heap, tag, parts, rfl⟩ : ∃ heap tag parts, v = .agg heap tag parts := by
    cases v with
    | agg heap tag parts => exact ⟨heap, tag, parts, rfl⟩
    | _ => simp [partsOf] at part
  have part : parts.get? index = some (some u) := by
    rw [← partsList_get]
    exact part
  have variants : ((R.setting src).variants ty).bind (indexIn variant) = some tag := variants
  obtain ⟨names, isVariants, isTag⟩ := Option.bind_eq_some_iff.1 variants
  obtain ⟨⟨index', el⟩, isPayload, eq⟩ := Option.map_eq_some_iff.1 payload
  dsimp only at eq
  subst eq
  have formed : st0.actsFormed (done ++ [.read name o [.payload variant field]]) = true := by
    exact formedAt _ edge
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have wf := acts_wellFormed laws wf0 formed.1
  have reads : (Act.read name o [.payload variant field] : Act (R.setting src)).formedIn (st0.applyAll done) =
      true := by
    have reads := formed.2
    unfold State.actsFormed at reads
    exact (Bool.and_eq_true_iff.1 reads).1
  have same : st0.applyAll (done ++ [.read name o [.payload variant field]]) =
      (st0.applyAll done).perform (.read name o [.payload variant field]) := by
    rw [State.applyAll_append]
    rfl
  obtain ⟨taken, _, content⟩ := outcome_payload_taken (out := held) laws wf reads
    aside.own aside.now aside.typed aside.at_ aside.root isVariants isTag isPayload part
  have quiet := (Extend.perform_quiet laws (Extend.wellFormed_iff.1 wf) _ reads rfl).1
  refine ⟨_, taken, ⟨aside.at_, aside.root, ?_, ?_, ?_, fun r mem => ?_⟩, fun w from_ _ => ?_⟩
  · rw [same, quiet.formal? o]
    exact aside.own
  · rw [same, quiet.rootVer o]
    exact aside.now
  · rw [same]
    obtain ⟨n, found, is⟩ := Extend.node?_of_tyOf aside.typed
    rw [← is]
    exact Extend.tyOf_of_node? (quiet.adds.kept _ n found)
  · rw [same, quiet.roots] at mem
    exact aside.valid r mem
  · rw [same]
    exact content w from_

/-- The payloads are read there one after the other, and at the end each names
its part. -/
theorem aside_parts_from (formedAt : ∀ acts, OnEdge R src f st0 acts → st0.actsFormed acts = true)
    (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true) {o ver : String}
    {v : Owned} {ty : (R.setting src).Ty}
    (full : ∀ step i, StepsTo (R.setting src) ty v step i → ∃ u, (partsOf v)[i]? = some (some u)) :
    ∀ (xs : List (PartTaken (R.setting src))) {done : List (Act (R.setting src))} {held : SValuation → Prop},
      AlongFrom R src m prior s f st0 inputs origin done a held → OnEdge R src f st0 (done ++ xs.map PartTaken.act) →
      Aside R src m s f st0 acc done a o ver v ty →
      (∀ y ∈ xs, (∃ variant field, y.step = .payload variant field) ∧ y.act = .read y.name o [y.step] ∧
        StepsTo (R.setting src) ty v y.step y.index) →
      ∃ last, ActsTaken (R.setting src) (st0.applyAll done) (xs.map PartTaken.act) a a held last ∧
        Aside R src m s f st0 acc (done ++ xs.map PartTaken.act) a o ver v ty ∧
        ∀ y ∈ xs, ∃ u, (partsOf v)[y.index]? = some (some u) ∧ ∀ w, last w →
          CoversUnder (R.setting src) (st0.applyAll (done ++ xs.map PartTaken.act)) a w →
            contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ xs.map PartTaken.act)))
                ((st0.applyAll (done ++ xs.map PartTaken.act)).canon y.name) = some (.owned u) ∧
              ValueTyped (st0.applyAll (done ++ xs.map PartTaken.act)) w y.name
  | [], done, held, _, _, aside, _ =>
    ⟨held, .nil _ _ _, by rw [List.map_nil, List.append_nil]; exact aside, fun _ mem => nomatch mem⟩
  | y :: xs, done, held, along, edge, aside, each => by
    have all_ : done ++ (y :: xs).map PartTaken.act = done ++ [y.act] ++ xs.map PartTaken.act := by simp
    rw [all_] at edge ⊢
    obtain ⟨⟨variant, field, step⟩, reads, steps⟩ := each y List.mem_cons_self
    obtain ⟨u, part⟩ := full _ _ steps
    obtain ⟨out, one, aside1, value⟩ := aside_part_from (held := held) formedAt laws wf0 edge.before aside step reads steps part
    obtain ⟨last, rest, aside2, values⟩ := aside_parts_from formedAt laws wf0 full xs (along.step one fun _ => rfl) edge aside1
      fun z mem => each z (List.mem_cons_of_mem _ mem)
    refine ⟨last, ?_, aside2, fun z mem => ?_⟩
    · refine one.append ?_
      rw [State.applyAll_append] at rest
      exact rest
    · rcases List.mem_cons.1 mem with rfl | mem
      · have formed := formedAt _ edge
        rw [actsFormed_append, Bool.and_eq_true] at formed
        refine ⟨u, part, fun w holds covers => ?_⟩
        rw [State.applyAll_append] at covers ⊢
        refine valued_kept laws rest (acts_wellFormed laws wf0 formed.1) formed.2
          (fun act mem => ?_) value w holds covers
        obtain ⟨x, inside, eq⟩ := List.mem_map.1 mem
        rw [← eq, (each x (List.mem_cons_of_mem _ inside)).2.1]
        rfl
      · exact values z mem

/-- Select the arm and read its fields in order. The hidden scrutinee is
retained until all the arm binders have been written. -/
theorem outcome_parts_from {origin : Option (ArrivalAt (R.setting src))} (formedAt : ∀ acts, OnEdge R src f st0 acts → st0.actsFormed acts = true)
    (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true)
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) (running : m.strand? s = some strand)
    (history : ReadsTrace (R.setting src) (R.history src)) {v o site ver variant : String}
    {pats : List ArmPattern} {k tag : Nat} {heap : Bool} {parts : Parts} {names : List String}
    {ty : (R.setting src).Ty}
    (xs : List (PartTaken (R.setting src)))
    (edge : OnEdge R src f st0 (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++ xs.map PartTaken.act))
    (along : AlongFrom R src m prior s f st0 inputs origin done a held) (pattern : pats[k]? = some (.variant variant))
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn variant names = some tag)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) =
        some (.owned (.agg heap tag parts)))
    (fits : typedHeld (R.setting src) (.owned (.agg heap tag parts)) ty = true) (own : referentBinding o = none)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (full : ∀ step i, StepsTo (R.setting src) ty (.agg heap tag parts) step i →
      ∃ u, (partsOf (.agg heap tag parts))[i]? = some (some u))
    (each : ∀ y ∈ xs, (∃ variant field, y.step = .payload variant field) ∧ y.act = .read y.name o [y.step] ∧
      StepsTo (R.setting src) ty (.agg heap tag parts) y.step y.index) :
    let acts := done ++ [.arm v pats k site] ++ [.declare o o v ver] ++ xs.map PartTaken.act
    ∃ b last, AlongFrom R src m prior s f st0 inputs origin acts b last ∧
      b.place = a.place ∧
      b.store = a.store.setRoot (.binding f.readAct o) (some (.owned (.agg heap tag parts))) ∧
      Aside R src m s f st0 acc acts b o ver (.agg heap tag parts) ty ∧
      ∀ y ∈ xs, ∃ u, (partsOf (.agg heap tag parts))[y.index]? = some (some u) ∧
        ∀ w, last w → CoversUnder (R.setting src) (st0.applyAll acts) b w →
          contentIn (evalAll (R.setting src) w (st0.applyAll acts)) ((st0.applyAll acts).canon y.name) =
            some (.owned u) ∧ ValueTyped (st0.applyAll acts) w y.name := by
  obtain ⟨b, out, heldAt, placed, store, past, _, plain, now, type⟩ :=
    outcome_held_from formedAt laws wf0 writes ready running history edge.before along pattern typed
      variants index value fits own at_ spares valid
  have aside : Aside R src m s f st0 acc (done ++ [.arm v pats k site] ++ [.declare o o v ver])
      b o ver (.agg heap tag parts) ty :=
    ⟨by rw [placed]; exact at_, by rw [store]; exact Store.root?_setRoot_self _ _ _, plain, now, type,
      (valid_of_trace history past f.readAct _).1⟩
  obtain ⟨last, taken, kept, values⟩ := aside_parts_from formedAt laws wf0 full xs heldAt edge aside each
  exact ⟨b, last, heldAt.step taken fun _ => rfl, placed, store, kept, values⟩

theorem aside_part (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {o ver : String}
    {v u : Owned} {ty : (R.setting src).Ty} {y : PartTaken (R.setting src)}
    (edge : OnEdge R src f st0 (done ++ [y.act])) (aside : Aside R src m s f st0 acc done a o ver v ty)
    {variant field : String} (step : y.step = .payload variant field)
    (reads : y.act = .read y.name o [y.step]) (steps : StepsTo (R.setting src) ty v y.step y.index)
    (part : (partsOf v)[y.index]? = some (some u)) :
    ∃ out, ActsTaken (R.setting src) (st0.applyAll done) [y.act] a a held out ∧
      Aside R src m s f st0 acc (done ++ [y.act]) a o ver v ty ∧
      ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ [y.act])) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [y.act])))
            ((st0.applyAll (done ++ [y.act])).canon y.name) = some (.owned u) ∧
          ValueTyped (st0.applyAll (done ++ [y.act])) w y.name :=
  aside_part_from (held := held) (fun _ on => by
    obtain ⟨after, there⟩ := on
    exact row.formed _ after there) row.laws row.wellFormed edge aside step reads steps part

theorem aside_parts (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {o ver : String}
    {v : Owned} {ty : (R.setting src).Ty}
    (full : ∀ step i, StepsTo (R.setting src) ty v step i → ∃ u, (partsOf v)[i]? = some (some u)) :
    ∀ (xs : List (PartTaken (R.setting src))) {done : List (Act (R.setting src))} {held : SValuation → Prop},
      AlongFrom R src m prior s f st0 inputs origin done a held → OnEdge R src f st0 (done ++ xs.map PartTaken.act) →
      Aside R src m s f st0 acc done a o ver v ty →
      (∀ y ∈ xs, (∃ variant field, y.step = .payload variant field) ∧ y.act = .read y.name o [y.step] ∧
        StepsTo (R.setting src) ty v y.step y.index) →
      ∃ last, ActsTaken (R.setting src) (st0.applyAll done) (xs.map PartTaken.act) a a held last ∧
        Aside R src m s f st0 acc (done ++ xs.map PartTaken.act) a o ver v ty ∧
        ∀ y ∈ xs, ∃ u, (partsOf v)[y.index]? = some (some u) ∧ ∀ w, last w →
          CoversUnder (R.setting src) (st0.applyAll (done ++ xs.map PartTaken.act)) a w →
            contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ xs.map PartTaken.act)))
                ((st0.applyAll (done ++ xs.map PartTaken.act)).canon y.name) = some (.owned u) ∧
              ValueTyped (st0.applyAll (done ++ xs.map PartTaken.act)) w y.name :=
  aside_parts_from (inputs := inputs) (origin := origin) (a := a) (acc := acc) (o := o) (ver := ver)
    (fun _ on => by
      obtain ⟨after, there⟩ := on
      exact row.formed _ after there) row.laws row.wellFormed full

/-- The write of a binding a declaration makes, where the row's store `t`
differs from the arrival's at the bindings `aside`, where a reference can
only be held outside the current roots. -/
theorem does_declare_from {origin : Option (ArrivalAt (R.setting src))}
    {Post : Store → List RowEvent → Control SourcePt → Prop}
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f)
    (running : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {x root v ver : String}
    {aside : List String} {t : Store} {w : Held} {next : Row SourcePt}
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (edge : OnEdge R src f st0 (done ++ [.declare x root v ver]))
    (own : referentBinding root = none)
    (value : ∀ u, held u → CoversUnder (R.setting src) (st0.applyAll done) a u →
      contentIn (evalAll (R.setting src) u (st0.applyAll done)) ((st0.applyAll done).canon v) = some w ∧
        ValueTyped (st0.applyAll done) u v)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.write (Place.binding f.readAct root) w next) t acc)
    (beside : Beside f.readAct aside a.store t)
    (vacant : ∀ y ∈ aside, (∀ r ∈ (st0.applyAll done).roots, r.1 ≠ y) ∨
      ∀ h, a.store.root? (.binding f.readAct y) = some h → h.targets.isNone = true)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (rest : ∀ b out t' acc', AlongFrom R src m prior s f st0 inputs origin (done ++ [.declare x root v ver]) b out →
      ActsTaken (R.setting src) (st0.applyAll done) [.declare x root v ver] a b held out →
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next t' acc' →
      Beside f.readAct aside b.store t' → b.place = a.place →
      b.store = a.store.setRoot (.binding f.readAct root) (some w) →
      ValidAs m s f.readAct acc' (st0.applyAll (done ++ [.declare x root v ver])) b →
      Does strand.reach Post (RowSite R src origin) next t' acc') :
    Does strand.reach Post (RowSite R src origin) (.write (Place.binding f.readAct root) w next) t acc := by
  have same : (Place.binding f.readAct root).redirectBy strand.reach.redirect = Place.binding f.readAct root := by
    rw [plain]
    rfl
  have unowned : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → RowSite R src origin := by
    intro why eq owner
    rw [← eq, ownership_owns.2.2.2] at owner
    cases owner
  cases hd : ({ kind := .write, place := Place.binding f.readAct root } : Access).defined t
      strand.reach.writeHolding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · exact unowned why (RowResult.stuck.inj eq)
  | true =>
    have hp : t.put (Place.binding f.readAct root) (some w) =
        some (t.setRoot (.binding f.readAct root) (some w)) := rfl
    have move : RowAdvance strand.reach (.write (Place.binding f.readAct root) w next) t
        { kind := .write, place := Place.binding f.readAct root }
        (RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct root } (Place.binding f.readAct root)
          w) next (t.setRoot (.binding f.readAct root) (some w)) := .write (by rw [same]) hd hp
    have quiet : (Act.declare x root v ver : Act (R.setting src)).writes = true → False := fun no => by cases no
    obtain ⟨b, out, taken, store, placed, left⟩ := writes.takes s f strand ready running
      (.declare x root v ver) (st0.applyAll done) a held acc (along.inRow valid.validWith edge) trivial
      (Place.binding f.readAct root) (some w) (a.store.setRoot (.binding f.readAct root) (some w))
      (declares (x := x) (ver := ver) along own value)
      (fun no => (quiet no).elim) rfl
    have beside' := sameOn_setRoot beside (.binding f.readAct root) (some w)
    have keeps : KeepsReferences ((st0.applyAll done).perform (.declare x root v ver)) f.readAct
        (t.setRoot (.binding f.readAct root) (some w))
        (a.store.setRoot (.binding f.readAct root) (some w)) := by
      intro r mem h got refers
      by_cases is : Root.binding f.readAct r.1 = .binding f.readAct root
      · rw [is, Store.root?_setRoot_self] at got ⊢
        exact got
      by_cases inside : r.1 ∈ aside
      · exfalso
        rcases vacant r.1 inside with off | whole
        · rcases declare_roots _ _ _ _ _ r mem with new | old
          · exact is (congrArg (Root.binding f.readAct) new)
          · exact off r old rfl
        · rw [Store.root?_setRoot_other _ _ is] at got
          rw [whole h got] at refers
          cases refers
      · refine (beside'.root (.binding f.readAct r.1) fun y mem is => ?_).trans got
        rw [(Root.binding.inj is).2] at inside
        exact inside mem
    have valid' := left _ (Or.inl ⟨_, _, _, _, path, move⟩) keeps
    have rest := rest b out _ (acc ++ RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct root }
      (Place.binding f.readAct root) w) (along.step taken fun _ => placed) taken (.step path move)
      (by rw [store]; exact beside') placed store
      (by rw [State.applyAll_append]; exact valid'.2.1 valid)
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp] at eq
    · exact rest.1 t' events c eq
    · exact rest.2 why eq

/-- The binders' writes, each by the act that declares its binding, where the
row's store `t` differs from the arrival's at the bindings `aside`, each of
which is no root of the state or holds no reference in the arrival. -/
theorem does_binds_beside_from (formedAt : ∀ acts, OnEdge R src f st0 acts → st0.actsFormed acts = true)
    (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true)
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f)
    (running : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {aside : List String} {next : Row SourcePt} {Post : Store → List RowEvent → Control SourcePt → Prop} :
    ∀ (ys : List PartBinding) {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
      {t : Store} {acc : List RowEvent}, AlongFrom R src m prior s f st0 inputs origin done a held →
      OnEdge R src f st0 (done ++ ys.map PartBinding.act) → (∀ r, a.place r = (R.reading src m prior s f).place r) →
      (∀ y ∈ ys, referentBinding y.root = none ∧ y.root ∉ aside) →
      (∀ y ∈ ys, ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon y.name) =
          some y.value ∧ ValueTyped (st0.applyAll done) w y.name) →
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (writeAll (ys.map (PartBinding.write f.readAct)) next) t acc →
      Beside f.readAct aside a.store t →
      (∀ z ∈ aside, (∀ r ∈ (st0.applyAll done).roots, r.1 ≠ z) ∨
        ∀ h, a.store.root? (.binding f.readAct z) = some h → h.targets.isNone = true) →
      ValidAs m s f.readAct acc (st0.applyAll done) a →
      (∀ b out t acc, AlongFrom R src m prior s f st0 inputs origin (done ++ ys.map PartBinding.act) b out →
        (∀ r, b.place r = (R.reading src m prior s f).place r) →
        RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next t acc →
        Beside f.readAct aside b.store t → ValidAs m s f.readAct acc (st0.applyAll (done ++ ys.map PartBinding.act)) b →
        (∀ z ∈ aside, b.store.root? (.binding f.readAct z) = a.store.root? (.binding f.readAct z)) →
        Does strand.reach Post (RowSite R src origin) next t acc) →
      Does strand.reach Post (RowSite R src origin) (writeAll (ys.map (PartBinding.write f.readAct)) next) t acc
  | [], done, a, held, t, acc, along, _, places, _, _, path, beside, _, valid, rest => by
    have same : done ++ ([] : List PartBinding).map PartBinding.act = done := List.append_nil _
    rw [same] at rest
    exact rest a held t acc along places path beside valid fun _ _ => rfl
  | y :: ys, done, a, held, t, acc, along, edge, places, own, values, path, beside, vacant, valid, rest => by
    have all_ : done ++ (y :: ys).map PartBinding.act = done ++ [y.act] ++ ys.map PartBinding.act := by simp
    rw [all_] at edge rest
    have one := edge.before
    have formed := formedAt _ one
    rw [actsFormed_append, Bool.and_eq_true] at formed
    refine does_declare_from (x := y.source) (ver := y.ver) (v := y.name) (root := y.root)
      (w := y.value) (next := writeAll (ys.map (PartBinding.write f.readAct)) next)
      writes ready running plain along one (own y List.mem_cons_self).1 (values y List.mem_cons_self)
      path beside vacant valid ?_
    intro b out t' es more taken path' beside' placed store valid'
    refine does_binds_beside_from formedAt laws wf0 writes ready running plain ys more edge
      (fun r => (congrFun placed r).trans (places r)) (fun z mem => own z (List.mem_cons_of_mem _ mem))
      ?_ path' beside' ?_ valid' ?_
    · intro z mem w holds covers
      rw [State.applyAll_append] at covers ⊢
      exact named_valued_kept laws taken (acts_wellFormed laws wf0 formed.1) formed.2
        (fun act mem => by rw [List.mem_singleton.1 mem]; rfl) (values z (List.mem_cons_of_mem _ mem)) w holds covers
    · intro z mem
      have ne : y.root ≠ z := fun is => (own y List.mem_cons_self).2 (is ▸ mem)
      rw [State.applyAll_append, store]
      refine (vacant z mem).imp (fun off r there => ?_) fun whole h got => ?_
      · rcases declare_roots _ _ _ _ _ r there with new | old
        · rw [new]
          exact ne
        · exact off r old
      · rw [Store.root?_setRoot_other _ _ fun is => ne (Root.binding.inj is).2.symm] at got
        exact whole h got
    · intro c last u events walk place pathLast same validLast kept
      refine rest c last u events walk place pathLast same validLast fun z mem => ?_
      rw [kept z mem, store]
      exact Store.root?_setRoot_other _ _ fun is =>
        (own y List.mem_cons_self).2 ((Root.binding.inj is).2 ▸ mem)

theorem does_binds_beside (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {aside : List String} {next : Row SourcePt} {Post : Store → List RowEvent → Control SourcePt → Prop} :
    ∀ (ys : List PartBinding) {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
      {t : Store} {acc : List RowEvent}, Along R src m prior s f st0 inputs done a held →
      OnEdge R src f st0 (done ++ ys.map PartBinding.act) → (∀ r, a.place r = (R.reading src m prior s f).place r) →
      (∀ y ∈ ys, referentBinding y.root = none ∧ y.root ∉ aside) →
      (∀ y ∈ ys, ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon y.name) =
          some y.value ∧ ValueTyped (st0.applyAll done) w y.name) →
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (writeAll (ys.map (PartBinding.write f.readAct)) next) t acc →
      Beside f.readAct aside a.store t →
      (∀ z ∈ aside, (∀ r ∈ (st0.applyAll done).roots, r.1 ≠ z) ∨
        ∀ h, a.store.root? (.binding f.readAct z) = some h → h.targets.isNone = true) →
      ValidAs m s f.readAct acc (st0.applyAll done) a →
      (∀ b out t acc, Along R src m prior s f st0 inputs (done ++ ys.map PartBinding.act) b out →
        (∀ r, b.place r = (R.reading src m prior s f).place r) →
        RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next t acc →
        Beside f.readAct aside b.store t → ValidAs m s f.readAct acc (st0.applyAll (done ++ ys.map PartBinding.act)) b →
        (∀ z ∈ aside, b.store.root? (.binding f.readAct z) = a.store.root? (.binding f.readAct z)) →
        Does strand.reach Post (R.SiteReached src) next t acc) →
      Does strand.reach Post (R.SiteReached src) (writeAll (ys.map (PartBinding.write f.readAct)) next) t acc :=
  does_binds_beside_from (origin := none) (fun acts on => by
    obtain ⟨after, there⟩ := on
    exact row.formed acts after there) row.laws row.wellFormed row.writes row.ready row.at_ row.plain

end Aside

end FormsProof

end Kernel
