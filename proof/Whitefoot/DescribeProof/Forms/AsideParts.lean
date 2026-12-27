import Whitefoot.DescribeProof.Forms.PartReads
import Whitefoot.DescribeProof.Forms.RowEnd
import Whitefoot.DescribeProof.Forms.Returning.Aside

/-!
# Payloads read in a binding only the acts have (part L8, #2122)

A match whose scrutinee is no place holds the value in the row alone, while its
acts put it into a binding of their own (`aside_declared`), read the payloads
there (`aside_parts`) and declare the arm's binders. The row writes those from a
store that lacks the acts' binding (`does_binds_beside`).
-/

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

section Written

variable {P : Type} {r : StrandReach} {Post : Store → List RowEvent → Control P → Prop} {Site : Prop} {z : Root}
  {next : Row P}

/-- Writes of other roots, and a row after them that changes no store, leave what
a root holds. -/
theorem writes_kept (quiet : ∀ t acc t' events c, execRow r next t acc = .ok t' events c → t' = t) :
    ∀ (ws : List (Place × Held)) {t t' : Store} {acc events : List RowEvent} {c : Control P},
      (∀ x ∈ ws, (x.1.redirectBy r.redirect).root ≠ z) → execRow r (writeAll ws next) t acc = .ok t' events c →
        t'.root? z = t.root? z
  | [], _, _, _, _, _, _, runs => by rw [quiet _ _ _ _ _ runs]
  | (p, v) :: ws, t, t', acc, events, c, apart, runs => by
    have runs : execRow r (.write p v (writeAll ws next)) t acc = .ok t' events c := runs
    cases hd : ({ kind := .write, place := p.redirectBy r.redirect } : Access).defined t r.writeHolding with
    | false =>
      simp only [execRow, hd] at runs
      cases runs
    | true =>
      cases hp : t.put (p.redirectBy r.redirect) (some v) with
      | none =>
        simp only [execRow, hd, hp] at runs
        cases runs
      | some t1 =>
        simp only [execRow, hd, hp] at runs
        refine (writes_kept quiet ws (fun x mem => apart x (List.mem_cons_of_mem _ mem)) runs).trans ?_
        exact get?_put_apart (q := ⟨z, []⟩) hp (overlaps_root (apart _ List.mem_cons_self))

/-- Such a row stops at none of the undefined operations a site has. -/
theorem writes_stop (stop : ∀ t acc why, execRow r next t acc = .stuck why → stuckOwner why ≠ some .operations) :
    ∀ (ws : List (Place × Held)) {t : Store} {acc : List RowEvent} {why : String},
      execRow r (writeAll ws next) t acc = .stuck why → stuckOwner why ≠ some .operations
  | [], _, _, _, runs => stop _ _ _ runs
  | (p, v) :: ws, t, acc, why, runs => by
    have runs : execRow r (.write p v (writeAll ws next)) t acc = .stuck why := runs
    have unowned : whyWriteUndefined = why → stuckOwner why ≠ some .operations := by
      intro eq owner
      rw [← eq, ownership_owns.2.2.2] at owner
      cases owner
    cases hd : ({ kind := .write, place := p.redirectBy r.redirect } : Access).defined t r.writeHolding with
    | false =>
      simp only [execRow, hd] at runs
      exact unowned (RowResult.stuck.inj runs)
    | true =>
      cases hp : t.put (p.redirectBy r.redirect) (some v) with
      | none =>
        simp only [execRow, hd, hp] at runs
        exact unowned (RowResult.stuck.inj runs)
      | some t1 =>
        simp only [execRow, hd, hp] at runs
        exact writes_stop stop ws runs

/-- What such a row does may be shown where it ends, with what the root `z` then
holds. -/
theorem does_writes_ended {ws : List (Place × Held)} {t : Store} {acc : List RowEvent}
    (apart : ∀ x ∈ ws, (x.1.redirectBy r.redirect).root ≠ z)
    (quiet : ∀ t acc t' events c, execRow r next t acc = .ok t' events c → t' = t)
    (stop : ∀ t acc why, execRow r next t acc = .stuck why → stuckOwner why ≠ some .operations)
    (rest : ∀ t' events c, execRow r (writeAll ws next) t acc = .ok t' events c → t'.root? z = t.root? z →
      Does r Post Site (writeAll ws next) t acc) : Does r Post Site (writeAll ws next) t acc :=
  ⟨fun t' events c runs => (rest _ _ _ runs (writes_kept quiet ws apart runs)).1 _ _ _ runs,
    fun _ runs owner => absurd owner (writes_stop stop ws runs)⟩

end Written

section Aside

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {fn : SourceFn} {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {acc : List RowEvent}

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
    obtain ⟨acts', begins, mem⟩ := listed _ (List.mem_singleton.2 rfl)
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
          ((st0.applyAll (done ++ [y.act])).canon y.name) = some (.owned u) := by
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
    obtain ⟨after, there⟩ := edge
    exact row.formed _ after there
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have wf := acts_wellFormed row.laws row.wellFormed formed.1
  have reads : (Act.read name o [.payload variant field] : Act (R.setting src)).formedIn (st0.applyAll done) =
      true := by
    have reads := formed.2
    unfold State.actsFormed at reads
    exact (Bool.and_eq_true_iff.1 reads).1
  have same : st0.applyAll (done ++ [.read name o [.payload variant field]]) =
      (st0.applyAll done).perform (.read name o [.payload variant field]) := by
    rw [State.applyAll_append]
    rfl
  have whole : a.store.get? (Place.binding f.readAct o) = some (.owned (.agg heap tag parts)) := aside.root
  have inner : (Owned.agg heap tag parts).at? [index'] = some u := by simp [Owned.at?, part]
  have got : a.store.get? ⟨.binding f.readAct o, [index']⟩ = some (.owned u) := by
    simp only [Store.get?, aside.root, inner, Option.map_some]
  have place : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      placeUnder (R.setting src) (st0.applyAll done) w o [.payload variant field] =
        some ⟨.binding f.readAct o, [index']⟩ := fun w _ covers =>
    payload_place covers aside.own aside.now aside.typed aside.at_ whole isVariants isTag isPayload part
  have taken := taken_one (σ := R.setting src) (st := st0.applyAll done)
    (act := .read name o [.payload variant field]) (a := a) (b := a) (prior := held) fun w holds covers =>
      ⟨[], fun _ _ => rfl, (read_taken row.laws wf reads covers aside.own (place w holds covers) got).1⟩
  have quiet := (Extend.perform_quiet row.laws (Extend.wellFormed_iff.1 wf) _ reads rfl).1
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
    exact read_value row.laws wf reads aside.own place got from_

/-- The payloads are read there one after the other, and at the end each names
its part. -/
theorem aside_parts (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {o ver : String}
    {v : Owned} {ty : (R.setting src).Ty}
    (full : ∀ step i, StepsTo (R.setting src) ty v step i → ∃ u, (partsOf v)[i]? = some (some u)) :
    ∀ (xs : List (PartTaken (R.setting src))) {done : List (Act (R.setting src))} {held : SValuation → Prop},
      Along R src m prior s f st0 inputs done a held → OnEdge R src f st0 (done ++ xs.map PartTaken.act) →
      Aside R src m s f st0 acc done a o ver v ty →
      (∀ y ∈ xs, (∃ variant field, y.step = .payload variant field) ∧ y.act = .read y.name o [y.step] ∧
        StepsTo (R.setting src) ty v y.step y.index) →
      ∃ last, ActsTaken (R.setting src) (st0.applyAll done) (xs.map PartTaken.act) a a held last ∧
        Aside R src m s f st0 acc (done ++ xs.map PartTaken.act) a o ver v ty ∧
        ∀ y ∈ xs, ∃ u, (partsOf v)[y.index]? = some (some u) ∧ ∀ w, last w →
          CoversUnder (R.setting src) (st0.applyAll (done ++ xs.map PartTaken.act)) a w →
            contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ xs.map PartTaken.act)))
              ((st0.applyAll (done ++ xs.map PartTaken.act)).canon y.name) = some (.owned u)
  | [], done, held, _, _, aside, _ =>
    ⟨held, .nil _ _ _, by rw [List.map_nil, List.append_nil]; exact aside, fun _ mem => nomatch mem⟩
  | y :: xs, done, held, along, edge, aside, each => by
    have all_ : done ++ (y :: xs).map PartTaken.act = done ++ [y.act] ++ xs.map PartTaken.act := by simp
    rw [all_] at edge ⊢
    obtain ⟨⟨variant, field, step⟩, reads, steps⟩ := each y List.mem_cons_self
    obtain ⟨u, part⟩ := full _ _ steps
    obtain ⟨out, one, aside1, value⟩ := aside_part row edge.before aside step reads steps part
    obtain ⟨last, rest, aside2, values⟩ := aside_parts row full xs (along.step one) edge aside1
      fun z mem => each z (List.mem_cons_of_mem _ mem)
    refine ⟨last, ?_, aside2, fun z mem => ?_⟩
    · refine one.append ?_
      rw [State.applyAll_append] at rest
      exact rest
    · rcases List.mem_cons.1 mem with rfl | mem
      · obtain ⟨more, listed⟩ := edge
        have formed := row.formed _ more listed
        rw [actsFormed_append, Bool.and_eq_true] at formed
        refine ⟨u, part, fun w holds covers => ?_⟩
        rw [State.applyAll_append] at covers ⊢
        refine rootless_kept row.laws rest (acts_wellFormed row.laws row.wellFormed formed.1) formed.2
          (fun act mem => ?_) value w holds covers
        obtain ⟨x, inside, eq⟩ := List.mem_map.1 mem
        rw [← eq, (each x (List.mem_cons_of_mem _ inside)).2.1]
        rfl
      · exact values z mem

/-- The binders' writes, each by the act that declares its binding, where the
row's store `t` differs from the arrival's at the bindings `aside`, none of
which holds a reference in it. -/
theorem does_binds_beside (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {aside : List String} {next : Row SourcePt} {Post : Store → List RowEvent → Control SourcePt → Prop} :
    ∀ (ys : List Binds) {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
      {t : Store} {acc : List RowEvent}, Along R src m prior s f st0 inputs done a held →
      OnEdge R src f st0 (done ++ ys.map Binds.act) → (∀ r, a.place r = (R.reading src m prior s f).place r) →
      (∀ y ∈ ys, referentBinding y.root = none ∧ y.root ∉ aside) →
      (∀ y ∈ ys, ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon y.name) =
          some y.value) →
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (writeAll (ys.map (Binds.write f.readAct)) next) t acc →
      Beside f.readAct aside a.store t →
      (∀ z ∈ aside, ∀ h, t.root? (.binding f.readAct z) = some h → h.targets.isNone = true) →
      ValidAs m s f.readAct acc (st0.applyAll done) a →
      (∀ b out t acc, Along R src m prior s f st0 inputs (done ++ ys.map Binds.act) b out →
        (∀ r, b.place r = (R.reading src m prior s f).place r) →
        RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next t acc →
        Beside f.readAct aside b.store t → ValidAs m s f.readAct acc (st0.applyAll (done ++ ys.map Binds.act)) b →
        (∀ z ∈ aside, b.store.root? (.binding f.readAct z) = a.store.root? (.binding f.readAct z)) →
        Does strand.reach Post (R.SiteReached src) next t acc) →
      Does strand.reach Post (R.SiteReached src) (writeAll (ys.map (Binds.write f.readAct)) next) t acc
  | [], done, a, held, t, acc, along, _, places, _, _, path, beside, _, valid, rest => by
    have same : done ++ ([] : List Binds).map Binds.act = done := List.append_nil _
    rw [same] at rest
    exact rest a held t acc along places path beside valid fun _ _ => rfl
  | y :: ys, done, a, held, t, acc, along, edge, places, own, values, path, beside, vacant, valid, rest => by
    have all_ : done ++ (y :: ys).map Binds.act = done ++ [y.act] ++ ys.map Binds.act := by simp
    rw [all_] at edge rest
    have one := edge.before
    have at_ : a.place y.root = some (Place.binding f.readAct y.root) :=
      (places y.root).trans (reading_place (own y List.mem_cons_self).1)
    have value := values y List.mem_cons_self
    have same : (Place.binding f.readAct y.root).redirectBy strand.reach.redirect = Place.binding f.readAct y.root := by
      rw [row.plain]
      rfl
    have unowned : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → R.SiteReached src := by
      intro why eq owner
      rw [← eq, ownership_owns.2.2.2] at owner
      cases owner
    have path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (.write (Place.binding f.readAct y.root) y.value (writeAll (ys.map (Binds.write f.readAct)) next)) t
        acc := path
    show Does strand.reach Post (R.SiteReached src)
      (.write (Place.binding f.readAct y.root) y.value (writeAll (ys.map (Binds.write f.readAct)) next)) t acc
    cases hd : ({ kind := .write, place := Place.binding f.readAct y.root } : Access).defined t
        strand.reach.writeHolding with
    | false =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
      · cases eq
      · exact unowned why (RowResult.stuck.inj eq)
    | true =>
      have hp : t.put (Place.binding f.readAct y.root) (some y.value) =
          some (t.setRoot (.binding f.readAct y.root) (some y.value)) := rfl
      have move : RowAdvance strand.reach (.write (Place.binding f.readAct y.root) y.value
            (writeAll (ys.map (Binds.write f.readAct)) next)) t
          { kind := .write, place := Place.binding f.readAct y.root }
          (RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct y.root }
            (Place.binding f.readAct y.root) y.value)
          (writeAll (ys.map (Binds.write f.readAct)) next)
          (t.setRoot (.binding f.readAct y.root) (some y.value)) := .write (by rw [same]) hd hp
      have quiet : (y.act : Act (R.setting src)).writes = true → False := fun no => by cases no
      obtain ⟨b, out, taken, store, placed, left⟩ := row.writes.takes s f strand row.ready row.at_
        y.act (st0.applyAll done) a held acc (along.inRow valid.validWith one) trivial
        (Place.binding f.readAct y.root) (some y.value)
        (a.store.setRoot (.binding f.readAct y.root) (some y.value))
        (fun u holds covers => ⟨at_, (value u holds covers).symm⟩) (fun no => (quiet no).elim) rfl
      have beside' := sameOn_setRoot beside (.binding f.readAct y.root) (some y.value)
      have vacant' : ∀ z ∈ aside, ∀ h, (t.setRoot (.binding f.readAct y.root) (some y.value)).root?
          (.binding f.readAct z) = some h → h.targets.isNone = true := by
        intro z mem h got
        have ne : Root.binding f.readAct z ≠ .binding f.readAct y.root := fun is =>
          (own y List.mem_cons_self).2 ((Root.binding.inj is).2 ▸ mem)
        rw [Store.root?_setRoot_other _ _ ne] at got
        exact vacant z mem h got
      have keeps : KeepsReferences ((st0.applyAll done).perform y.act) f.readAct
          (t.setRoot (.binding f.readAct y.root) (some y.value))
          (a.store.setRoot (.binding f.readAct y.root) (some y.value)) := by
        intro r _ h got refers
        by_cases inside : r.1 ∈ aside
        · rw [vacant' r.1 inside h got] at refers
          cases refers
        · refine (beside'.root (.binding f.readAct r.1) fun z mem is => ?_).symm.trans got
          rw [(Root.binding.inj is).2] at inside
          exact inside mem
      have valid' := left _ _ (Or.inl ⟨_, _, _, _, path, move, by simp, rfl⟩) keeps
      obtain ⟨more, listed⟩ := one
      have formed := row.formed _ more listed
      rw [actsFormed_append, Bool.and_eq_true] at formed
      have done_ := does_binds_beside row ys (along.step taken) edge
        (fun r => (congrFun placed r).trans (places r)) (fun z mem => own z (List.mem_cons_of_mem _ mem))
        (fun z mem w holds covers => by
          rw [State.applyAll_append] at covers ⊢
          exact value_kept row.laws taken (acts_wellFormed row.laws row.wellFormed formed.1) formed.2
            (fun act mem => by rw [List.mem_singleton.1 mem]; rfl) (values z (List.mem_cons_of_mem _ mem)) w holds
              covers)
        (.step path move) (by rw [store]; exact beside') vacant'
        (by rw [State.applyAll_append]; exact valid'.2 valid)
        fun c out t acc along places path beside valid kept => rest c out t acc along places path beside valid
          fun z mem => by
            rw [kept z mem, store]
            exact Store.root?_setRoot_other _ _ fun is =>
              (own y List.mem_cons_self).2 ((Root.binding.inj is).2 ▸ mem)
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp] at eq
      · exact done_.1 t' events c eq
      · exact done_.2 why eq

end Aside

end FormsProof

end Kernel
