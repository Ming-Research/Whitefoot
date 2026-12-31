module

public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.DescribeProof.Walks
public import Whitefoot.RelSubstitution
public import Whitefoot.StateProof.Header.Iterations

/-!
# Consuming the bindings owed by a successful return row (#2124, #2384)

The source of the transfer may be a point or the continuation of a call.
The prefix of owed events and the store used to judge each consumption
still come from the actual scope exit.
-/

@[expose] public section


namespace Kernel.FormsProof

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
      (((st.projectionOf root).isNone || false) && st.passedKept root) && st.formalsRooted) = true := formed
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
    have valid' := (left t (.inr ⟨releases, rfl, events, _, ran⟩) kept).2 valid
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

end Taken

theorem consumed_places (act : ActId) : ∀ rs : List String,
    (RowEvent.accesses (rs.map (consumed act))).map (·.place) = rs.map (Place.binding act)
  | [] => rfl
  | r :: rs => congrArg (Place.binding act r :: ·) (consumed_places act rs)

theorem beside_ended {act : ActId} {aside : List String} : ∀ (ps : List Place) {t t1 : Store}, Beside act aside t t1 →
    Beside act aside (t.emptied ps) (t1.emptied ps)
  | [], _, _, h => h
  | p :: ps, _, _, h => beside_ended ps (sameOn_empty h p)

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

end Roots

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

end Kernel.FormsProof
