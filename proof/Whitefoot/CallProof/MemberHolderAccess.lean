module

public import Whitefoot.CallProof.MemberHolderStates
public import Whitefoot.CallProof.MemberHolderLayers
public import Whitefoot.CallProof.MemberHandleSources
public import Whitefoot.CallProof.MemberRoutes

/-! # Accesses that can take or share a stored handle [EXEC-2] -/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y v s : StrandId} {k l : MemberKey} {a : Access} {x : ActId} {q : Place}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Only creation and cleanup can write or consume a frozen object.
Both are performed under the member that owns its id. -/
theorem MemberLaunch.frozen_write (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    (owed : OwedUnder (ms t) v) (made : MadeAt ms t n s x a)
    {o : ObjId} (root : a.place.root = .frozen o) (own : v <+: o.1)
    (write : a.writes = true) : v <+: s := by
  have reach := run.started (Nat.le_of_lt lt)
  obtain ⟨src, step⟩ := run.2 t lt
  have same := (cause reach step made.listed).1
  rw [← same]
  obtain ⟨_, _, turn, kind, _⟩ := turn_of_made made
  have uses := HandleOrder.access_uses (a := a) (.inl root)
  rw [← kind] at uses
  obtain ⟨w, z, _, rfl, look, here, prior, _⟩ :=
    HandleOrder.origin reach step turn.fresh turn.seen uses
  have mem := List.mem_of_find?_eq_some look
  have inside (due : CleanupDue (ms t) z o) : v <+: w := by
    have h := owed z mem o own due
    rw [Lineage.foundId look] at h
    exact h
  have from_ := here.src
  rw [kind] at from_ uses
  cases from_ with
  | idle h => rw [h o] at uses; cases uses
  | row late ran split _ =>
    have adm := ReplayMatch.rowAdmittedFrom z.reach _ ran.row (by simp [RowEvent.accesses]) { a with deferred := late }
      (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    have ok : Allowed a := .inr ⟨_, adm⟩
    cases write.symm.trans (ok.reads (.inr ⟨o, root⟩))
  | @made i _ _ _ _ _ _ _ _ _ after _ _ =>
    obtain ⟨_, _, low, _, seen, created⟩ := prior _ after
    have eq : i = o := (MemberWords.kind_of_root (.inl root)).2
    subst i
    obtain ⟨absent, there⟩ := HandleOrder.create_new reach step low seen created
    rw [MemberHolders.born reach step absent there] at own
    have present := (StrandTrace.growth (run.started V.begins.lt)
      (run.reaches jt (Nat.le_of_lt lt))).present v V.child
    exact (MemberBeside.ownerOf reach look).longest v present own
  | word => cases write
  | test _ _ _ tested split _ =>
    have read := HandleOrder.test_kind _ tested (fun _ h => by cases h) a
      (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    simp [Access.writes, read] at write
  | @release p walk rest pending =>
    rcases (MemberObjects.inv reach).owes z mem (.release p walk)
        (by rw [pending]; exact List.mem_cons_self) with ⟨_, _, _, _, _, eq⟩ | ⟨_, adm⟩
    · have path : p.path = [] := congrArg Place.path eq
      have top : p = ⟨.frozen o, []⟩ := by
        have r : p.root = .frozen o := root
        rw [← r, ← path]
      apply inside
      right
      exact ⟨walk, by rw [pending, top]; exact List.mem_cons_self⟩
    · have eq : p.root = .frozen o := root
      simp [Access.admitted, eq] at adm
  | emptied _ after =>
    obtain ⟨_, _, low, _, seen, life⟩ := prior _ after
    obtain ⟨_, rfl⟩ := MemberWords.kind_of_root (.inl root)
    obtain ⟨_, _, r, _, _, eq, found, pending, _⟩ := HandleOrder.life_new reach step low seen life
    cases eq
    cases Option.some.inj (look.symm.trans found)
    exact inside (.inl (.inl ⟨r, by rw [pending]; exact List.mem_cons_self⟩))

/-- Every access taking or sharing this handle from outside is a
program access to mutable storage in the same context. -/
theorem MemberInputs.holder_source (I : MemberInputs c env r J view ms p)
    (end_ : MemberEndpoint c env J view (ms p)) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (jt : j < t) (later : t + 1 < p) {z} (look : (ms t).strand? y = some z) (busy : z.completed = false)
    (holders : HoldersUnder ms j t v) (owed : OwedUnder (ms t) v)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (free : ¬ Race (ms j).trace) (made : MadeAt ms t n s x a)
    (use : a.writes = true ∨ a.place.root.immutableB = false)
    (plain : ∀ w, a.place.root ≠ .word w) (over : a.place.covers q = true)
    (stored : StoredBy ms j t v q) (out : ¬ v <+: s) :
    a.place.root.immutableB = false ∧ ¬ OwnRelease (ms t) s a ∧
      ∀ d, IsContext (ms t) d → (d <+: v ↔ d <+: s) := by
  have same := (ov_covers_iff.mp over).1
  have lt : t < p := by omega
  cases root : a.place.root with
  | word o => exact absurd root (plain o)
  | constant name =>
    have own := stored.immutable history V free (by rw [same, root]; rfl)
    rw [same, root] at own
    cases own
  | frozen o =>
    have own := stored.frozen history V free (same.trans root)
    have write := use.resolve_right (by rw [root]; intro h; cases h)
    exact absurd (V.frozen_write run jt lt owed made root own write) out
  | state o =>
    exact ⟨rfl, I.state_side end_ run L V jt lt look busy holders owed made root over stored out⟩
  | binding act name =>
    refine ⟨rfl, ?_, fun _ ctx => stored.binding_side I end_ run jt later V made over ctx root⟩
    rintro ⟨_, ⟨obj, _, eq, _⟩, _⟩
    rw [eq] at root
    cases obj <;> cases root

/-- Reconstruct only reads of mutable holders. The induction
hypothesis at the enclosing access still supplies writes alone. -/
def HolderReads (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ u m s x a, u < p → MadeAt ms u m s x a → ¬ OwnRelease (ms u) s a →
    a.place.root.immutableB = false → a.writes = false →
    EarlierWrites prog c r env ms p u m (Layers c env view ms p) →
    CallStepAt prog c env r view ms p u m s x a ∧ CopyStepAt prog c env r view ms p u m s x a ∧
      LayerStepAt false prog c env r view ms p u m s x a

theorem MemberInputs.sibling_holders (I : MemberInputs c env r J view ms p)
    (routes : RoutesOnPath c env view.views (physical c view.views (launchDenotes view)) ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (reads : HolderReads prog c env r view ms p)
    (lt : t < p) (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (jt : j < t) (free : ¬ Race (ms j).trace)
    (busy : ∃ z, (ms t).strand? y = some z ∧ z.completed = false) : HoldersUnder ms j t v := by
  have run := R.run
  refine (V.holders run jt lt I.counted ?_).1
  intro u ju ut holders owed src step o own live gain
  have up := Nat.lt_trans ut lt
  have past (m : Nat) : EarlierWrites prog c r env ms p u m (Layers c env view ms p) := by
    intro i h pre
    exact history i h (.inl (by unfold Precedes at pre; omega))
  obtain ⟨D, reading, borrowed⟩ := routes
  rcases gain.source ju I.counted run up step I.rows borrowed (past 0) V free holders live own with
    inside | ⟨e, mem, w, kind, result | ⟨q, name, root, stored⟩⟩ |
    ⟨e, mem, a, kind, use, plain, q, over, stored⟩ | ⟨⟨i, route, below⟩, acts, x, here⟩
  · exact inside
  · exact L.join_below V run ju ut lt busy step mem kind result
  · exact stored.join_inside I end_ run ju ut lt (past 0) L V free busy step mem kind root
  case inr.inr.inr =>
    apply Classical.byContradiction
    intro out
    have beside := L.beside_call V run ju ut lt busy step out
    obtain ⟨z, look, _⟩ := L.record_at run ju up
    obtain ⟨_, later, _, back⟩ := (keeps_to_turn run (Nat.le_of_lt ut) lt).records _ _ look
    obtain ⟨_, now, active⟩ := busy
    cases Option.some.inj (later.symm.trans now)
    exact I.route_apart run cut end_ ju up acts (past 0) L V free ⟨z, look, back active⟩ holders here out
      beside reading route below
  obtain ⟨i, low, seen⟩ := HandleOrder.step_index mem
  have turn : AtTurn ms u i e := ⟨low, seen⟩
  obtain ⟨m, x, _, made, _⟩ := turn.made run up kind
  have same := (cause (run.started (Nat.le_of_lt up)) step made.listed).1
  apply Classical.byContradiction
  intro out
  have beside := L.beside_call V run ju ut lt busy step out
  rw [same] at out beside
  obtain ⟨z, look, _⟩ := L.record_at run ju up
  obtain ⟨_, later, _, back⟩ := (keeps_to_turn run (Nat.le_of_lt ut) lt).records _ _ look
  obtain ⟨_, here, active⟩ := busy
  cases Option.some.inj (later.symm.trans here)
  obtain ⟨mutable, named, context⟩ := I.holder_source end_ run L V ju (by omega) look
    (back active) holders owed (past m) free made use plain over stored out
  rcases beside with ⟨d, _, ctx, apart⟩ | ⟨b, w, pair, bv, ws⟩
  · exact apart (context d ctx)
  have listed : Layers c env view ms p u m e.strand x a := by
    cases write : a.writes with
    | true => exact (history u m (.inl ut) _ _ _ made write named).2
    | false =>
      exact I.read_before R cut lt history (.inl ut) made named
        (reads _ _ _ _ _ up made named mutable write)
  exact I.stored_away run cut up made (past m) listed V free pair bv ws over stored

#print axioms MemberInputs.sibling_holders

end Kernel.CallProof
