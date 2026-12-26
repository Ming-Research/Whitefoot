import Whitefoot.DescribeProof.Forms.Returning.Quiet
import Whitefoot.OwnProofs.ReleasedOwners
import Whitefoot.RelSubstitution
import Whitefoot.StateProof.Header.Iterations

/-!
# The releases of a return (part L8, #2124)

A return's row leaves to its strand the releases of the owners in scope
[STOR-3], and its edge makes each by an act that consumes the binding.
`releases_taken` takes these acts one after another, in the order in which the
strand does the releases: each empties its binding, and leaves valid the
references that the consumption does. A binding that is released holds no
reference (`ReferenceNames.scope_owned`), so every reference the row left is
still where the state has it.

A row can release a slot of its own too, which the state has not as a root and
no act names. No reference selects a place of it, so its release changes no
reference's validity wherever it comes (`valid_between`).
-/

namespace Kernel

namespace FormsProof

/-! ## A release that no act names -/

section Between

variable {t t' : History} {r x : Root} {e e' : Event}

/-- A reference that an event left valid is spared by it. -/
theorem spares_of_valid {i : Nat} {ts : List Place} {base : RefSupport} (last : lastBind t r = some (i, ts, base))
    (same : lastBind (t.push e) r = lastBind t r) (valid : refValid (t.push e) r = true) :
    OtherSteps.Spares r ts base e := by
  have lt := OtherSteps.last_below last
  simp only [refValid, refValidWith, same, last, List.all_eq_true, List.mem_filter, List.mem_range,
    Array.size_push] at valid
  have new := valid t.size ⟨Nat.lt_succ_self _, decide_eq_true lt⟩
  rw [show (t.push e)[t.size]? = some e by simp] at new
  intro ev h
  simp only [h, Bool.and_eq_true, Bool.not_eq_true'] at new
  exact ⟨new.2.1.1, new.2.1.2, new.2.2⟩

/-- The root's last reference is the same after both traces, and valid after the
second where it is after the first. -/
def ValidAfter (r : Root) (t t' : History) : Prop :=
  (lastBind t r).map (·.2) = (lastBind t' r).map (·.2) ∧ (refValid t r = true → refValid t' r = true)

/-- An access after both traces keeps this. -/
theorem ValidAfter.push {a : Access} (h : ValidAfter r t t') (kind : e.kind = .access a) :
    ValidAfter r (t.push e) (t'.push e) := by
  have quiet : OtherSteps.Unbinding e := fun _ _ _ is => by
    rw [kind] at is
    cases is
  have one : lastBind (t.push e) r = lastBind t r := OtherSteps.last_unbinding quiet
  have two : lastBind (t'.push e) r = lastBind t' r := OtherSteps.last_unbinding quiet
  refine ⟨by rw [one, two]; exact h.1, fun valid => ?_⟩
  have before := DescribeProof.valid_before one valid
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid before
  have both := h.1
  rw [last] at both
  obtain ⟨⟨j, us, base'⟩, last', eq⟩ := Option.map_eq_some_iff.1 both.symm
  have eq : (us, base') = (ts, base) := eq
  cases eq
  refine Creation.valid_push last' (h.2 before) e two (spares_of_valid last one valid)
    (Creation.completes_none fun o ends => ?_)
  rw [kind] at ends
  cases ends

variable {P : Type} {m : Machine P} {s : StrandId}

/-- Accesses recorded after both keep it. -/
theorem valid_after_records : ∀ (more : List RowEvent), (∀ ev ∈ more, ∃ a v, ev = .access a v) →
    ∀ {acc acc' : List RowEvent}, ValidAfter r (m.emit s (acc.map RowEvent.toEvKind)).trace
      (m.emit s (acc'.map RowEvent.toEvKind)).trace →
    ValidAfter r (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace
      (m.emit s ((acc' ++ more).map RowEvent.toEvKind)).trace
  | [], _, acc, acc', h => by
    rw [List.append_nil, List.append_nil]
    exact h
  | ev :: more, accesses, acc, acc', h => by
    have one : ValidAfter r (m.emit s ((acc ++ [ev]).map RowEvent.toEvKind)).trace
        (m.emit s ((acc' ++ [ev]).map RowEvent.toEvKind)).trace := by
      cases records : m.record with
      | false =>
        have still : ∀ l : List RowEvent, (m.emit s (l.map RowEvent.toEvKind)).trace = m.trace := fun l => by
          simp [Machine.emit, records]
        rw [still, still]
        exact ⟨rfl, id⟩
      | true =>
        have more_ : ∀ l : List RowEvent, (m.emit s ((l ++ [ev]).map RowEvent.toEvKind)).trace =
            (m.emit s (l.map RowEvent.toEvKind)).trace.push
              { strand := s, kind := ev.toEvKind, origin := m.originOf s } := fun l => by
          apply Array.ext'
          simp [Machine.emit, records]
        rw [more_, more_]
        obtain ⟨a, v, rfl⟩ := accesses ev List.mem_cons_self
        exact h.push (a := a) rfl
    have rest := valid_after_records more (fun ev' mem => accesses ev' (List.mem_cons_of_mem _ mem)) one
    rw [List.append_assoc, List.append_assoc] at rest
    exact rest

/-- An access at a root no reference selects a place of changes the validity of
no reference, whatever accesses follow it. -/
theorem valid_between {acc more : List RowEvent} {a : Access} {v : Option Held} (root : a.place.root = x)
    (un : Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace x)
    (accesses : ∀ ev ∈ more, ∃ a v, ev = .access a v) :
    refValid (m.emit s ((acc ++ .access a v :: more).map RowEvent.toEvKind)).trace r =
      refValid (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace r := by
  have valid := valid_records_apart (r := r) (m := m) (s := s) [RowEvent.access a v]
    (fun ev mem => by
      rw [List.mem_singleton.1 mem]
      exact Or.inr root) un
    fun q ts b mem => by cases List.mem_singleton.1 mem
  have last : lastBind (m.emit s ((acc ++ [RowEvent.access a v]).map RowEvent.toEvKind)).trace r =
      lastBind (m.emit s (acc.map RowEvent.toEvKind)).trace r := by
    rcases trace_snoc m s acc (.access a v) with same | ⟨e, kind, eq⟩
    · rw [same]
    · rw [eq]
      refine OtherSteps.last_unbinding fun q ts b is => ?_
      rw [kind] at is
      cases is
  have to_ := valid_after_records (r := r) (m := m) (s := s) more accesses
    (acc := acc ++ [RowEvent.access a v]) (acc' := acc) ⟨by rw [last], fun h => by rw [← valid]; exact h⟩
  have from_ := valid_after_records (r := r) (m := m) (s := s) more accesses
    (acc := acc) (acc' := acc ++ [RowEvent.access a v]) ⟨by rw [last], fun h => by rw [valid]; exact h⟩
  rw [List.append_assoc] at to_ from_
  exact Bool.eq_iff_iff.2 ⟨to_.2, from_.2⟩

end Between

/-! ## The acts that release -/

/-- The record of the release of a binding. -/
abbrev consumed (act : ActId) (r : String) : RowEvent :=
  .access { kind := .consume, place := Place.binding act r } none

/-- What a strand owes of the releases an edge makes, where it follows no
redirected place. -/
theorem owed_each {prm : RowParams} {pt : SourcePt} {walk : String → Option (Owned → List ObjId)}
    (each : ∀ (act : ActId) (gone : List String),
      prm.release pt act gone = gone.filterMap fun b => (walk b).map fun w => (Place.binding act b, w))
    {r : StrandReach} (plain : r.redirect = []) (act : ActId) (gone : List String) :
    owedConsumes r [] (prm.release pt act gone) = (releasedRoots prm pt gone).map (consumed act) := by
  rw [releasedRoots_filter each, each]
  unfold owedConsumes
  induction gone with
  | nil => rfl
  | cons b gone ih =>
    cases w : walk b with
    | none =>
      simp only [List.filterMap_cons, w, Option.map_none, List.filter_cons, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      exact ih
    | some y =>
      have kept : (!([] : List Root).contains (Place.binding act b).root) = true := rfl
      simp only [List.filterMap_cons, w, Option.map_some, List.filter_cons, kept, Option.isSome_some, ↓reduceIte,
        List.map_cons]
      exact congr (congrArg List.cons (by rw [plain]; rfl)) ih

section Write

variable {σ : StateSetting}

/-- A write leaves the state the roots it had. -/
theorem write_names {st : State σ} {root ver : String} {path : SPath} {w : WriteKind} {y : String × String}
    (mem : y ∈ (st.write root path w ver).roots) : ∃ z ∈ st.roots, z.1 = y.1 := by
  unfold State.write at mem
  cases there : st.rootVer root with
  | none =>
    rw [there] at mem
    exact ⟨y, mem, rfl⟩
  | some old =>
    rw [there] at mem
    dsimp only at mem
    cases typed : st.tyOf old with
    | none =>
      rw [typed] at mem
      exact ⟨y, mem, rfl⟩
    | some ty =>
      rw [typed] at mem
      dsimp only at mem
      rcases StateProof.Iterations.setRoot_mem mem with rfl | ⟨old_, _⟩
      · exact ⟨(root, old), RelSubst.mem_of_lookup there, rfl⟩
      · rw [StateProof.addNode_roots] at old_
        exact ⟨y, old_, rfl⟩

/-- A formed consumption of a whole root consumes the root's place. -/
theorem consumes_place {st : State σ} {root ver : String} (formed : (Act.write root [] .consumed ver).formedIn st = true)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {p : Place} (place : a.place root = some p) :
    WrittenAt st v a p none (.write root [] .consumed ver) := by
  have formed : (st.fresh ver && st.capturePath root [] && st.writeReads .consumed && true &&
      ((st.projectionOf root).isNone || false) && st.formalsRooted) = true := formed
  simp only [Bool.and_true, Bool.or_false, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨_, captured⟩, _⟩, proj⟩, _⟩ := formed
  refine ⟨?_, rfl⟩
  have at_ : v.place root = some p := (congrFun covers.2.1 root).trans place
  have none_ : st.projectionOf root = none := Option.isNone_iff_eq_none.1 proj
  cases there : st.rootVer root with
  | none => simp [State.capturePath, State.versionType, there] at captured
  | some old =>
    show placeAtPath σ st v root [] = some p
    unfold placeAtPath
    simp [at_, there, none_]

end Write

section Taken

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {strand : Strand SourcePt} {t : Store} {events : List RowEvent} {gone : List String}
  {rel : List (Place × (Owned → List ObjId))} {next : SourcePt}

/-- The acts that release bindings, taken: the arrival's store has those
bindings empty, and the arrival counts as valid the references that the row and
all it owes leave valid. `pre` are the consumptions the strand owes before
these. -/
theorem releases_taken (writes : WritesTake R src env m prior) (ready : Ready m s f) (at_ : m.strand? s = some strand)
    (formed : ∀ acts after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok t events (.scopeExit gone rel next))
    (owned : ∀ x ∈ rel, ∀ h, t.root? x.1.root = some h → h.targets = none) (ver : String → String) :
    ∀ (rs : List String) {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}
      {held : SValuation → Prop} {pre : List RowEvent},
      Along R src m prior s f st0 inputs done a held →
      OnEdge R src f st0 (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) →
      ValidAs m s f.readAct (events ++ pre) (st0.applyAll done) a →
      KeepsReferences (st0.applyAll done) f.readAct t a.store →
      (∀ r ∈ rs, a.place r = some (Place.binding f.readAct r)) →
      (∀ r ∈ rs, ∃ w, (Place.binding f.readAct r, w) ∈ rel) →
      owedConsumes strand.reach [] rel = pre ++ rs.map (consumed f.readAct) →
      ∃ b out, Along R src m prior s f st0 inputs (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) b out ∧
        b.place = a.place ∧ b.store = a.store.emptied (rs.map (Place.binding f.readAct)) ∧
        ValidAs m s f.readAct (events ++ owedConsumes strand.reach [] rel)
          (st0.applyAll (done ++ rs.map fun r => Act.write r [] .consumed (ver r))) b
  | [], done, a, held, pre, along, _, valid, _, _, _, owes => by
    have owes : owedConsumes strand.reach [] rel = pre := by
      rw [owes]
      exact List.append_nil _
    refine ⟨a, held, ?_, rfl, rfl, ?_⟩
    · rw [List.map_nil, List.append_nil]
      exact along
    · rw [List.map_nil, List.append_nil, owes]
      exact valid
  | r :: rs, done, a, held, pre, along, edge, valid, keeps, places, mine, owes => by
    obtain ⟨act, is⟩ : ∃ act : Act (R.setting src), act = .write r [] .consumed (ver r) := ⟨_, rfl⟩
    have shape : (done ++ (r :: rs).map fun r => Act.write r [] .consumed (ver r)) =
        done ++ [act] ++ rs.map fun r => Act.write r [] .consumed (ver r) := by
      rw [is]
      exact (List.append_assoc done [_] _).symm
    rw [shape] at edge
    have here : OnEdge R src f st0 (done ++ [act]) := edge.before
    obtain ⟨after, listed⟩ := here
    have fits := formed _ after listed
    rw [actsFormed_append, Bool.and_eq_true] at fits
    have fits : act.formedIn (st0.applyAll done) = true := by
      simpa only [State.actsFormed, Bool.and_true] using fits.2
    have releases : RowReleases strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (events ++ pre)
        (Place.binding f.readAct r) := ⟨t, events, gone, rel, next, pre, rs.map (consumed f.readAct), ran, owes, rfl⟩
    obtain ⟨b, out, taken, store, placed, left⟩ := writes.takes s f strand ready at_ act (st0.applyAll done) a held
      (events ++ pre) (along.inRow valid.validWith ⟨after, listed⟩) (Place.binding f.readAct r) none
      (a.store.setRoot (.binding f.readAct r) none)
      (fun v _ covers => by
        rw [is] at fits ⊢
        exact consumes_place fits covers (places r List.mem_cons_self))
      (fun _ => .inr releases) rfl
    have kept : KeepsReferences ((st0.applyAll done).perform act) f.readAct t
        (a.store.setRoot (.binding f.readAct r) none) := by
      intro y mem h there refers
      rw [is] at mem
      obtain ⟨z, old, eq⟩ := write_names mem
      by_cases same : y.1 = r
      · exfalso
        obtain ⟨w, listed⟩ := mine r List.mem_cons_self
        rw [same] at there
        have none_ : h.targets = none := owned _ listed h there
        rw [none_] at refers
        cases refers
      · rw [Store.root?_setRoot_other _ _ fun is => same (Root.binding.inj is).2, ← eq]
        exact keeps z old h (by rw [eq]; exact there) refers
    have valid' := (left [consumed f.readAct r] t (.inr ⟨releases, rfl, events, _, ran⟩) kept).2 valid
    have state : (st0.applyAll done).perform act = st0.applyAll (done ++ [act]) := by
      rw [State.applyAll_append]
      rfl
    rw [state, List.append_assoc] at valid'
    rw [state, ← store] at kept
    obtain ⟨c, out', along', placed', store', valid''⟩ := releases_taken writes ready at_ formed ran owned ver rs
      (along.step taken) edge valid' kept (fun x mem => by rw [placed]; exact places x (List.mem_cons_of_mem _ mem))
      (fun x mem => mine x (List.mem_cons_of_mem _ mem)) 
      (owes.trans (List.append_assoc pre [consumed f.readAct r] (rs.map (consumed f.readAct))).symm)
    rw [shape]
    refine ⟨c, out', along', placed'.trans placed, ?_, valid''⟩
    rw [store', store]
    rfl

end Taken

end FormsProof

end Kernel
