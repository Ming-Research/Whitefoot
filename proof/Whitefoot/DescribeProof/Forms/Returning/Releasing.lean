module

public import Whitefoot.DescribeProof.Forms.Returning.Quiet
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.OwnProofs.ReleasedOwners
public import Whitefoot.OwnProofs.RowPart
public import Whitefoot.RelSubstitution
public import Whitefoot.StateProof.Header.Iterations

/-!
# The releases of a return (part L8, #2124)

A return's row leaves to its strand the releases of the owners in scope
[STOR-3], and its edge makes each by an act that consumes the binding.
`releases_taken` takes these acts one after another, in the order in which the
strand does the releases: each empties its binding, and leaves valid the
references that the consumption does. A reference still held in the
arrival's store must be at another binding, where the row left it.

A row can release a slot of its own too, which the state has not as a root and
no act names. No reference selects a place of it, so its release changes no
reference's validity wherever it comes (`valid_between`).
-/

@[expose] public section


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
  simp only [refValid, refValidWith, survivesWith, same, last, List.all_eq_true, List.mem_filter, List.mem_range,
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
      (((st.projectionOf root).isNone || false) && st.writtenKept root) && st.formalsRooted) = true := formed
  simp only [Bool.and_true, Bool.or_false, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨_, captured⟩, _⟩, proj, _⟩, _⟩ := formed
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

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {strand : Strand SourcePt} {t : Store} {events : List RowEvent} {gone : List String}
  {rel : List (Place × (Owned → List ObjId))} {next : SourcePt}

/-- The acts that release bindings, taken: the arrival's store has those
bindings empty, and the arrival counts as valid the references that the row and
all it owes leave valid. `pre` are the consumptions the strand owes before
these. -/
theorem releases_taken_from {origin : Option (ArrivalAt (R.setting src))}
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f)
    (at_ : m.strand? s = some strand)
    (formed : ∀ acts after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok t events (.scopeExit gone rel next))
    (ver : String → String) :
    ∀ (rs : List String) {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}
      {held : SValuation → Prop} {pre : List RowEvent},
      AlongFrom R src m prior s f st0 inputs origin done a held →
      OnEdge R src f st0 (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) →
      ValidAs m s f.readAct (events ++ pre) (st0.applyAll done) a →
      KeepsReferences (st0.applyAll done) f.readAct t a.store → (∀ r ∈ rs, referentBinding r = none) →
      (∀ r ∈ rs, a.place r = some (Place.binding f.readAct r)) →
      owedConsumes strand.reach [] rel = pre ++ rs.map (consumed f.readAct) →
      ∃ b out, AlongFrom R src m prior s f st0 inputs origin (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) b out ∧
        ActsTaken (R.setting src) (st0.applyAll done) (rs.map fun r => Act.write r [] .consumed (ver r)) a b held out ∧
        b.place = a.place ∧ b.store = a.store.emptied (rs.map (Place.binding f.readAct)) ∧
        ValidAs m s f.readAct (events ++ owedConsumes strand.reach [] rel)
          (st0.applyAll (done ++ rs.map fun r => Act.write r [] .consumed (ver r))) b
  | [], done, a, held, pre, along, _, valid, _, _, _, owes => by
    have owes : owedConsumes strand.reach [] rel = pre := by
      rw [owes]
      exact List.append_nil _
    refine ⟨a, held, ?_, .nil _ _ _, rfl, rfl, ?_⟩
    · rw [List.map_nil, List.append_nil]
      exact along
    · rw [List.map_nil, List.append_nil, owes]
      exact valid
  | r :: rs, done, a, held, pre, along, edge, valid, keeps, own, places, owes => by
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
      (events ++ pre) (along.inRow valid.validWith ⟨after, listed⟩)
      (by rw [is]; trivial) (Place.binding f.readAct r) none
      (a.store.setRoot (.binding f.readAct r) none)
      (fun v _ covers => by
        rw [is] at fits ⊢
        exact ⟨consumes_place fits covers (places r List.mem_cons_self), own r List.mem_cons_self, fun _ => rfl,
          fun _ no => nomatch no⟩)
      (fun _ => ⟨t, .inr ⟨releases, rfl, events, _, ran⟩⟩) rfl
    have kept : KeepsReferences ((st0.applyAll done).perform act) f.readAct t
        (a.store.setRoot (.binding f.readAct r) none) := by
      intro y mem h there refers
      rw [is] at mem
      obtain ⟨z, old, eq⟩ := write_names mem
      by_cases same : y.1 = r
      · rw [same, Store.root?_setRoot_self] at there
        cases there
      · rw [Store.root?_setRoot_other _ _ fun is => same (Root.binding.inj is).2] at there
        rw [← eq]
        exact keeps z old h (by rw [eq]; exact there) refers
    have valid' := (left t (.inr ⟨releases, rfl, events, _, ran⟩) kept).2.1 valid
    have state : (st0.applyAll done).perform act = st0.applyAll (done ++ [act]) := by
      rw [State.applyAll_append]
      rfl
    rw [state, List.append_assoc] at valid'
    rw [state, ← store] at kept
    obtain ⟨c, out', along', tail, placed', store', valid''⟩ := releases_taken_from writes ready at_ formed ran ver rs
      (along.step taken fun _ => placed) edge valid' kept (fun x mem => own x (List.mem_cons_of_mem _ mem))
      (fun x mem => by rw [placed]; exact places x (List.mem_cons_of_mem _ mem))
      (owes.trans (List.append_assoc pre [consumed f.readAct r] (rs.map (consumed f.readAct))).symm)
    rw [shape]
    refine ⟨c, out', along', ?_, placed'.trans placed, ?_, valid''⟩
    · rw [State.applyAll_append] at tail
      rw [List.map_cons, ← is]
      exact taken.append tail
    · rw [store', store]
      rfl

/-- The same from the start of the row. -/
theorem releases_taken (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f)
    (at_ : m.strand? s = some strand)
    (formed : ∀ acts after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok t events (.scopeExit gone rel next))
    (ver : String → String) :
    ∀ (rs : List String) {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}
      {held : SValuation → Prop} {pre : List RowEvent},
      Along R src m prior s f st0 inputs done a held →
      OnEdge R src f st0 (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) →
      ValidAs m s f.readAct (events ++ pre) (st0.applyAll done) a →
      KeepsReferences (st0.applyAll done) f.readAct t a.store → (∀ r ∈ rs, referentBinding r = none) →
      (∀ r ∈ rs, a.place r = some (Place.binding f.readAct r)) →
      owedConsumes strand.reach [] rel = pre ++ rs.map (consumed f.readAct) →
      ∃ b out, Along R src m prior s f st0 inputs (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) b out ∧
        ActsTaken (R.setting src) (st0.applyAll done) (rs.map fun r => Act.write r [] .consumed (ver r)) a b held out ∧
        b.place = a.place ∧ b.store = a.store.emptied (rs.map (Place.binding f.readAct)) ∧
        ValidAs m s f.readAct (events ++ owedConsumes strand.reach [] rel)
          (st0.applyAll (done ++ rs.map fun r => Act.write r [] .consumed (ver r))) b :=
  releases_taken_from (origin := none) writes ready at_ formed ran ver

end Taken

/-! ## The row that only releases -/

/-- The accesses of bindings that are read by no act change the validity of no
reference, whatever accesses follow them. -/
theorem valid_slots {P : Type} {m : Machine P} {s : StrandId} {act : ActId} {r : Root} {acc more : List RowEvent}
    (accesses : ∀ ev ∈ more, ∃ a v, ev = .access a v) : ∀ (slots : List String),
      (∀ x ∈ slots, Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding act x)) →
      refValid (m.emit s ((acc ++ (slots.map (consumed act) ++ more)).map RowEvent.toEvKind)).trace r =
        refValid (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace r
  | [], _ => rfl
  | x :: slots, un => by
    refine (valid_between (x := .binding act x) (more := slots.map (consumed act) ++ more) rfl
      (un x List.mem_cons_self) fun ev mem => ?_).trans
      (valid_slots accesses slots fun y mem => un y (List.mem_cons_of_mem _ mem))
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨y, _, rfl⟩ := List.mem_map.1 mem
      exact ⟨_, _, rfl⟩
    · exact accesses ev mem

/-- Where the first of a row's releases are of bindings the state has no more,
and the others of its roots, a strand owes the others. -/
theorem owed_later {σ : StateSetting} (r : StrandReach) {st : State σ} {act : ActId} {names : List String}
    {first rel : List (Place × (Owned → List ObjId))}
    (left : ∀ x ∈ first, ∃ n ∈ names, x.1.root = .binding act n ∧ ∀ y ∈ st.roots, y.1 ≠ n)
    (kept : ∀ x ∈ rel, ∃ n, x.1.root = .binding act n ∧ ∃ y ∈ st.roots, y.1 = n) :
    owedConsumes r (endedIn st act (names.map (Root.binding act))) (first ++ rel) = owedConsumes r [] rel := by
  unfold owedConsumes
  rw [List.filter_append]
  have none_ : (first.filter fun x => !(endedIn st act (names.map (Root.binding act))).contains x.1.root) = [] := by
    refine List.filter_eq_nil_iff.2 fun x mem => ?_
    obtain ⟨n, hn, root, gone⟩ := left x mem
    have there : (endedIn st act (names.map (Root.binding act))).contains x.1.root = true := by
      rw [root]
      exact List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.mem_map_of_mem hn, List.all_eq_true.2 fun y hy =>
        bne_iff_ne.2 fun e => gone y hy (Root.binding.inj e).2.symm⟩)
    intro kept
    have kept : (!(endedIn st act (names.map (Root.binding act))).contains x.1.root) = true := kept
    rw [there] at kept
    cases kept
  have all_ : (rel.filter fun x => !(endedIn st act (names.map (Root.binding act))).contains x.1.root) =
      rel.filter fun x => !([] : List Root).contains x.1.root := by
    refine List.filter_congr fun x mem => congrArg (!·) ?_
    show _ = false
    refine Bool.eq_false_iff.2 fun there => ?_
    obtain ⟨n, root, y, hy, eq⟩ := kept x mem
    have off := List.all_eq_true.1 (List.mem_filter.1 (List.contains_iff_mem.1 there)).2 y hy
    rw [root, eq] at off
    exact bne_iff_ne.1 off rfl
  rw [none_, all_, List.nil_append]

section Roots

variable {σ : StateSetting}

/-- The state has a root of this name. -/
def HasRoot (st : State σ) (x : String) : Prop := ∃ y ∈ st.roots, y.1 = x

/-- A write leaves the names of the roots as they are. -/
theorem write_root_iff (st : State σ) (root ver : String) (path : SPath) (w : WriteKind) (x : String) :
    HasRoot (st.write root path w ver) x ↔ HasRoot st x := by
  constructor
  · rintro ⟨y, mem, eq⟩
    obtain ⟨z, old, same⟩ := write_names mem
    exact ⟨z, old, same.trans eq⟩
  · rintro ⟨y, mem, eq⟩
    unfold State.write
    split
    · split
      · dsimp only
        by_cases same : x = root
        · exact ⟨(root, ver), List.mem_cons_self, same.symm⟩
        · refine ⟨y, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨?_, ?_⟩), eq⟩
          · rw [StateProof.addNode_roots]
            exact mem
          · exact bne_iff_ne.2 fun is => same (eq.symm.trans is)
      · exact ⟨y, mem, eq⟩
    · exact ⟨y, mem, eq⟩

theorem consumes_roots (ver : String → String) (x : String) : ∀ (rs : List String) (st : State σ),
    HasRoot (st.applyAll (rs.map fun r => Act.write r [] .consumed (ver r))) x ↔ HasRoot st x
  | [], _ => .rfl
  | r :: rs, st => (consumes_roots ver x rs (st.perform (.write r [] .consumed (ver r)))).trans
      (write_root_iff st r (ver r) _ _ x)

/-- What formed acts consume are roots of the state. -/
theorem consumed_rooted (ver : String → String) : ∀ (rs : List String) (st : State σ),
    st.actsFormed (rs.map fun r => Act.write r [] .consumed (ver r)) = true → ∀ r ∈ rs, HasRoot st r
  | [], _, _, _, mem => by cases mem
  | r :: rs, st, formed, x, mem => by
    have formed : ((Act.write r [] .consumed (ver r)).formedIn st &&
        (st.perform (.write r [] .consumed (ver r))).actsFormed
          (rs.map fun r => Act.write r [] .consumed (ver r))) = true := formed
    rw [Bool.and_eq_true] at formed
    rcases List.mem_cons.1 mem with is | mem
    · rw [is]
      have one : (st.fresh (ver r) && st.capturePath r [] && st.writeReads .consumed && true &&
          (((st.projectionOf r).isNone || false) && st.writtenKept r) && st.formalsRooted) = true := formed.1
      simp only [Bool.and_true, Bool.or_false, Bool.and_eq_true] at one
      obtain ⟨⟨⟨⟨_, captured⟩, _⟩, _⟩, _⟩ := one
      cases there : st.rootVer r with
      | none => simp [State.capturePath, State.versionType, there] at captured
      | some old => exact ⟨(r, old), RelSubst.mem_of_lookup there, rfl⟩
    · exact (write_root_iff st r (ver r) _ _ x).1 (consumed_rooted ver rs _ formed.2 x mem)

end Roots

/-- The places of these releases. -/
theorem consumed_places (act : ActId) : ∀ rs : List String,
    (RowEvent.accesses (rs.map (consumed act))).map (·.place) = rs.map (Place.binding act)
  | [] => rfl
  | r :: rs => congrArg (Place.binding act r :: ·) (consumed_places act rs)

/-- A row runs from its start as from any row it comes to stand before. -/
theorem runs_from {P : Type} {r : StrandReach} {start row : Row P} {initial s : Store} {acc : List RowEvent}
    (path : RowPrefix r start initial row s acc) : execRow r start initial [] = execRow r row s acc := by
  induction path with
  | entry => rfl
  | step _ move ih => exact ih.trans (move.runs _)

section Row

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {acc : List RowEvent}

/-- Whether anything is released is the same of every activation. -/
theorem owes_same {prm : RowParams} (each : ReleasesEach prm) (pt : SourcePt) (act act' : ActId) (names : List String) :
    (prm.release pt act names).isEmpty = (prm.release pt act' names).isEmpty := by
  have one := congrArg List.isEmpty (each.places pt act names)
  have two := congrArg List.isEmpty (each.places pt act' names)
  rw [List.isEmpty_map, List.isEmpty_map] at one two
  exact one.trans two.symm

/-- Stores that agree but at bindings agree so with the same places emptied. -/
theorem beside_ended {act : ActId} {aside : List String} : ∀ (ps : List Place) {t t1 : Store}, Beside act aside t t1 →
    Beside act aside (t.emptied ps) (t1.emptied ps)
  | [], _, _, h => h
  | p :: ps, _, _, h => beside_ended ps (sameOn_empty h p)

/-- A root that leaves before acts of which none lets one leave does so among
the acts before those. -/
theorem leave_before {σ : StateSetting} {xs ys pre post : List (Act σ)} {root : String}
    (none_ : ∀ act ∈ ys, ∀ root, act = .leave root → False) (eq : xs ++ ys = pre ++ .leave root :: post) :
    ∃ post', xs = pre ++ .leave root :: post' := by
  rcases List.append_eq_append_iff.1 eq with ⟨as, _, h⟩ | ⟨cs, h, h'⟩
  · exact (none_ (.leave root) (by rw [h]; exact List.mem_append_right _ List.mem_cons_self) root rfl).elim
  · cases cs with
    | nil => exact (none_ (.leave root) (by rw [← show Act.leave root :: post = ys from h']; exact List.mem_cons_self)
        root rfl).elim
    | cons c cs =>
      obtain ⟨rfl, _⟩ := List.cons.inj h'
      exact ⟨cs, h⟩

/-- Of acts of which one lets a root leave, that is the one. -/
theorem leave_only {σ : StateSetting} {xs zs pre post : List (Act σ)} {o root : String}
    (before : ∀ act ∈ xs, ∀ root, act = .leave root → False) (after : ∀ act ∈ zs, ∀ root, act = .leave root → False)
    (eq : xs ++ .leave o :: zs = pre ++ .leave root :: post) : pre = xs ∧ root = o := by
  rcases List.append_eq_append_iff.1 eq with ⟨as, h, h'⟩ | ⟨cs, h, h'⟩
  · cases as with
    | nil => exact ⟨h.trans (List.append_nil _), (Act.leave.inj (List.cons.inj h').1).symm⟩
    | cons c as =>
      have mem : Act.leave root ∈ zs := by
        rw [(List.cons.inj h').2]
        exact List.mem_append_right _ List.mem_cons_self
      exact (after _ mem root rfl).elim
  · cases cs with
    | nil => exact ⟨(h.trans (List.append_nil _)).symm, Act.leave.inj (List.cons.inj h').1⟩
    | cons c cs =>
      obtain ⟨rfl, _⟩ := List.cons.inj h'
      exact (before (.leave root) (by rw [h]; exact List.mem_append_right _ List.mem_cons_self) root rfl).elim

/-- A row that ends the scope of a return went on by its edge `e`, whose acts
are those taken before, `done`, and the releases. The scope is `slots`, the
binding a returned value came through, which the state has not (`gone`) and
nothing refers into (`apart`), and the bindings `scope`, of which the edge
releases `rs`.

- `beside`: the row may have filled bindings `aside` that no act names.
- `reserved`, `present`: `aside` and `slots` have names no reference is formed of,
  and each binding of the scope is a root of the state.
- `stays`: the state at the point where the row goes on has the bindings of
  the scope that the state here has. -/
theorem releases_go {pt next : SourcePt} {done : List (Act (R.setting src))} {slots scope rs aside : List String}
    {rel : List (Place × (Owned → List ObjId))} {ver : String → String} {t : Store} {e : SymEdge (R.setting src)}
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f)
    (at_ : m.strand? s = some strand)
    (plain : strand.reach.redirect = [])
    (formed : ∀ acts after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true)
    (each : ReleasesEach (R.params src)) (isRel : (R.params src).release pt f.readAct (slots ++ scope) = rel)
    (isRs : releasedRoots (R.params src) pt scope = rs)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok t acc (.scopeExit (slots ++ scope) rel next))
    (acts : e.acts = done ++ rs.map fun r => Act.write r [] .consumed (ver r)) (dst : e.dst = next)
    (edge : OnEdge R src f st0 (done ++ rs.map fun r => Act.write r [] .consumed (ver r)))
    (early : ∀ root, .leave root ∈ done → ∀ fn, (R.source src).fn? f.point.fn = some fn →
      ∀ pos, root ∉ rootsBefore fn pos)
    (leaves : ∀ pre root post, done = pre ++ .leave root :: post → (st0.applyAll pre).formal? root = none)
    (along : Along R src m prior s f st0 inputs done a held)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a) (beside : Beside f.readAct aside a.store t)
    (off : ∀ x ∈ aside, ¬ HasRoot (st0.applyAll done) x) (gone : ∀ x ∈ slots, ¬ HasRoot (st0.applyAll done) x)
    (reserved : ∀ x ∈ aside ++ slots, ¬ OpenName x) (present : ∀ x ∈ scope, HasRoot (st0.applyAll done) x)
    (apart : ∀ x ∈ slots, Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding f.readAct x))
    (names : ∀ x ∈ scope, referentBinding x = none)
    (stays : ∀ x ∈ scope, HasRoot (st0.applyAll done) x → ∀ st1,
      R.stateAt src (SPt.of next) = some st1 → (st1.rootVer x).isSome = true) :
    ∃ b out, ActsTaken (R.setting src) (st0.applyAll done)
      (rs.map fun r => Act.write r [] .consumed (ver r)) a b held out ∧
      Going R src m prior s f st0 inputs strand.reach e t acc (.scopeExit (slots ++ scope) rel next)
      (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) (slots ++ scope) [] [] aside b out := by
  have state : st0.applyAll (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) =
      (st0.applyAll done).applyAll (rs.map fun r => Act.write r [] .consumed (ver r)) := State.applyAll_append _ _ _
  obtain ⟨walk, walks⟩ := each pt
  have ofScope : owedConsumes strand.reach [] ((R.params src).release pt f.readAct scope) =
      rs.map (consumed f.readAct) := by
    rw [owed_each walks plain, isRs]
  have parts : rel = (R.params src).release pt f.readAct slots ++ (R.params src).release pt f.readAct scope := by
    rw [← isRel]
    exact each.append _ _ _ _
  obtain ⟨first, isFirst⟩ : ∃ first, releasedRoots (R.params src) pt slots = first := ⟨_, rfl⟩
  have all_ : owedConsumes strand.reach [] rel = first.map (consumed f.readAct) ++ rs.map (consumed f.readAct) := by
    rw [← isRel, owed_each walks plain, each.roots_append, isRs, isFirst, List.map_append]
  have firstSlots : ∀ x ∈ first, x ∈ slots := fun x mem => by
    rw [← isFirst, releasedRoots_filter walks] at mem
    exact (List.mem_filter.1 mem).1
  have inScope : ∀ x ∈ rs, x ∈ scope := fun x mem => by
    rw [← isRs, releasedRoots_filter walks] at mem
    exact (List.mem_filter.1 mem).1
  have rooted : ∀ x ∈ rs, HasRoot (st0.applyAll done) x := by
    obtain ⟨after, mem⟩ := edge
    have fits := formed _ after mem
    rw [actsFormed_append, Bool.and_eq_true] at fits
    exact consumed_rooted ver rs (st0.applyAll done) fits.2
  have accesses : ∀ ev ∈ rs.map (consumed f.readAct), ∃ a v, ev = RowEvent.access a v := fun ev mem => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨_, _, rfl⟩
  have away : ∀ x ∈ first, Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding f.readAct x) :=
    fun x mem => apart x (firstSlots x mem)
  have before : ValidAs m s f.readAct (acc ++ first.map (consumed f.readAct)) (st0.applyAll done) a := by
    intro r mem
    have same := valid_slots (r := .binding f.readAct r.1) (more := []) (fun _ h => by cases h) first away
    rw [List.append_nil, List.append_nil] at same
    exact (valid r mem).trans same.symm
  have keeps : KeepsReferences (st0.applyAll done) f.readAct t a.store := fun r mem h there _ =>
    (beside.root (.binding f.readAct r.1) fun x hx is => off x hx ⟨r, mem, (Root.binding.inj is).2⟩).trans there
  obtain ⟨b, out, along', tail, placed, store, valid'⟩ := releases_taken writes ready at_ formed ran ver rs along edge
    before keeps (fun r mem => names r (inScope r mem))
    (fun r mem => by
      rw [places]
      exact reading_place (names r (inScope r mem))) all_
  have owed : leftOwed strand.reach (st0.applyAll e.acts) f.readAct (.scopeExit (slots ++ scope) rel next) =
      rs.map (consumed f.readAct) := by
    rw [← ofScope, acts, state]
    show owedConsumes _ _ rel = _
    rw [parts]
    refine owed_later _ (fun x mem => ?_) fun x mem => ?_
    · obtain ⟨n, hn, eq⟩ := each.leaving _ _ _ mem
      refine ⟨n, List.mem_append_left _ hn, by rw [eq]; rfl, fun y hy is => ?_⟩
      exact gone n hn ((consumes_roots ver n rs (st0.applyAll done)).1 ⟨y, hy, is⟩)
    · have there : x.1 ∈ ((R.params src).release pt f.readAct scope).map (·.1) := List.mem_map_of_mem mem
      rw [each.places, isRs] at there
      obtain ⟨n, hn, eq⟩ := List.mem_map.1 there
      exact ⟨n, by rw [← eq]; rfl, (consumes_roots ver n rs (st0.applyAll done)).2 (rooted n hn)⟩
  refine ⟨b, out, tail, {
    acts := ⟨[], by rw [acts]; exact (List.append_nil _).symm, .refl _⟩
    early := fun root mem => ?_
    leaves := fun pre root post eq => ?_
    extras := fun _ h => by cases h
    bound := fun _ h => by cases h
    leads := .inr ⟨rel, by rw [dst, List.append_nil]⟩
    hidden := fun x mem => ?_
    along := along'
    places := fun r => by rw [placed, places]
    left := ?_ }⟩
  · rcases List.mem_append.1 mem with mem | mem
    · exact early root mem
    · obtain ⟨r, _, eq⟩ := List.mem_map.1 mem
      cases eq
  · obtain ⟨post', is⟩ := leave_before (fun act mem root is => by
      obtain ⟨r, _, eq⟩ := List.mem_map.1 mem
      rw [← eq] at is
      cases is) eq
    exact leaves pre root post' is
  · rw [acts, dst, state]
    by_cases there : HasRoot (st0.applyAll done) x
    · refine .inr ⟨(consumes_roots ver x rs (st0.applyAll done)).2 there, ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact absurd there (gone x mem)
      · exact stays x mem there
    · rcases List.mem_append.1 mem with mem | mem
      · exact .inl ⟨reserved x (List.mem_append_right _ mem), fun y hy is =>
          there ((consumes_roots ver x rs (st0.applyAll done)).1 ⟨y, hy, is⟩)⟩
      · exact absurd (present x mem) there
  · rw [owed]
    refine ⟨fun r mem => ?_, ?_, fun x mem => .inr ⟨reserved x (List.mem_append_left _ mem), fun y hy is => ?_⟩,
      fun _ _ no => by cases no⟩
    · have whole := valid' r mem
      rw [all_, valid_slots accesses first away] at whole
      exact whole
    · rw [consumed_places, store]
      exact beside_ended _ beside
    · rw [state] at hy
      exact off x mem ((consumes_roots ver x rs (st0.applyAll done)).1 ⟨y, hy, is⟩)

/-- The acts that release bindings are the first of the edge's. -/
theorem releases_listed {done : List (Act (R.setting src))} {rs : List String} {ver : String → String}
    {e : SymEdge (R.setting src)} (listed : EdgeListed R src f st0 e) (within : DescribeProof.Formed.Within done)
    (acts : e.acts = done ++ rs.map fun r => Act.write r [] .consumed (ver r)) :
    OnEdge R src f st0 (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) := by
  obtain ⟨acts', begins, _, mem⟩ := listed
  obtain ⟨after, eq⟩ := begins.1 (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) []
    (by rw [acts, List.append_nil]) (DescribeProof.Formed.plain_append within.plain fun x mem => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 mem
      rfl)
  exact ⟨after, eq ▸ mem⟩

/-- Neither what an evaluation's acts do nor a release opens an object's
state. -/
theorem releases_open {done : List (Act (R.setting src))} {rs : List String} {ver : String → String}
    {e : SymEdge (R.setting src)} (within : DescribeProof.Formed.Within done)
    (acts : e.acts = done ++ rs.map fun r => Act.write r [] .consumed (ver r)) : e.opens = [] := by
  refine DescribeProof.Formed.Within.opens (roots := []) (DescribeProof.Formed.within_append within fun x mem => ?_)
    (by rw [acts]; exact (List.append_nil _).symm)
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 mem
  rfl

/-- The row at phase 9 that releases what is in scope, and with it the binding
`slots` a returned value came through (`releases_go`). -/
theorem releasing_takes {s0 : Tree} {slots : List String}
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 9, none⟩ pi rd fuel written)
    (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod ≠ "give_stmt") (each : ReleasesEach (R.params src))
    (took : takenAt (R.params src) (R.source src) name fn.body pi.stmt pos 9 = slots)
    (owes : ((R.params src).release ⟨name, pos, 9, none⟩ f.readAct
      (returnScope posInfo fn pi.stmt pos 9 slots)).isEmpty = false)
    (gone : ∀ x ∈ slots, ¬ HasRoot st0 x) (reserved : ∀ x ∈ slots, ¬ OpenName x)
    (inScope : ∀ x ∈ returnScope posInfo fn pi.stmt pos 9 [], HasRoot st0 x)
    (apart : ∀ x ∈ slots, Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding f.readAct x))
    (names : ∀ x ∈ returnScope posInfo fn pi.stmt pos 9 [], referentBinding x = none)
    (stays : ∀ x ∈ returnScope posInfo fn pi.stmt pos 9 [], HasRoot st0 x → ∀ next,
      R.stateAt src (SPt.of { fn := name, pos, phase := 4 }) = some next → (next.rootVer x).isSome = true)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 9, none⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 9, none⟩ pi rd fuel a.store acc := by
  have named : name = fn.name := row.named
  obtain ⟨scope, isScope⟩ : ∃ scope, returnScope posInfo fn pi.stmt pos 9 [] = scope := ⟨_, rfl⟩
  have split_ : returnScope posInfo fn pi.stmt pos 9 slots = slots ++ scope := by
    rw [← isScope]
    rfl
  rw [split_] at owes
  rw [isScope] at names stays inScope
  obtain ⟨rel, isRel⟩ : ∃ rel, (R.params src).release ⟨name, pos, 9, none⟩ f.readAct (slots ++ scope) = rel := ⟨_, rfl⟩
  obtain ⟨rs, isRs⟩ : ∃ rs, releasedRoots (R.params src) ⟨name, pos, 9, none⟩ scope = rs := ⟨_, rfl⟩
  obtain ⟨ver, isVer⟩ : ∃ ver : String → String, ver = fun r => s!"{pos}.{9} {s!"{r} released"}" := ⟨_, rfl⟩
  have acts : (releasingActs (R.params src) fn ⟨name, pos, 9, none⟩ pi.stmt : List (Act (R.setting src))) =
      rs.map fun r => Act.write r [] .consumed (ver r) := by
    unfold releasingActs
    dsimp only
    rw [isScope, isRs, isVer]
  have steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 9, none⟩ f.readAct fn pi =
      .finish (.scopeExit (slots ++ scope) rel { fn := name, pos, phase := 4 }) := by
    rw [isRel] at owes
    simp only [stmtRow, early9, took, split_, isRel, owes, Bool.false_eq_true, ↓reduceIte]
  have owes' : ((R.params src).release ⟨name, pos, 9, none⟩ ([], 0) (returnScope posInfo fn pi.stmt pos 9
      (takenAt (R.params src) (R.source src) fn.name fn.body pi.stmt pos 9))).isEmpty = false := by
    rw [← named, took, split_, owes_same each ⟨name, pos, 9, none⟩ ([], 0) f.readAct]
    exact owes
  obtain ⟨e, isE⟩ : ∃ e : SymEdge (R.setting src), e = {
      src := ⟨name, pos, 9, none⟩
      k := 0
      dst := { fn := name, pos, phase := 4 }
      passed := []
      acts := rs.map fun r => Act.write r [] .consumed (ver r)
      owns := [] } := ⟨_, rfl⟩
  have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 9, none⟩ pi.stmt rd fuel =
      [e] := by
    rw [isE, releasing_edges owes', mkEdge_here stands (later_quiet stands kind (.inr rfl) (.inr rfl)), acts]
  have ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok a.store acc (.scopeExit (slots ++ scope) rel { fn := name, pos, phase := 4 }) := by
    rw [runs_from begun.stood.path, steps]
    rfl
  have made : e.acts = [] ++ rs.map fun r => Act.write r [] .consumed (ver r) := by
    rw [isE]
    rfl
  obtain ⟨b, out, _, going⟩ := releases_go (done := []) (aside := []) row.writes row.ready row.at_ row.plain row.formed each
    isRel isRs ran made (by rw [isE])
    (releases_listed (row.listed e (by rw [edges]; exact List.mem_singleton.2 rfl)) DescribeProof.Formed.within_nil made)
    (fun _ h => by cases h) (fun _ _ _ eq => by simp at eq) begun.along (fun r => by rw [begun.along.begins]) begun.stood.valid (.refl _)
    (fun _ h => by cases h) gone reserved inScope apart names stays
  unfold Takes
  rw [steps, edges]
  exact does_finish ⟨e, List.mem_singleton.2 rfl, by rw [isE], by rw [isE],
    releases_open DescribeProof.Formed.within_nil made, _, _, _, _, _, b, out, going⟩

end Row

end FormsProof

end Kernel
