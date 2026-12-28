import Whitefoot.ConcurrencyProof.FrameReach
import Whitefoot.ConcurrencyProof.StepActs
import Whitefoot.OwnProofs.HostWaits
import Whitefoot.OwnProofs.ReadOnlyStrands
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.ReturnWrites
import Whitefoot.OwnProofs.RowFormedStep
import Whitefoot.OwnProofs.SharesReached
import Whitefoot.OwnProofs.RunStops

/-!
# A value the host gives is written where it goes (#1876)

`HostWrites.lean` says what a write leaves of the frames of a stack; this file
says that the write is defined. A place that takes a value (`Lands`) is a part
of the value above it, so it exists where its root does. The root fits its type
but at places beside the one written (`root_fits`), so the place stores each
value of its type, a map's entry too (`takes_at`). And it admits the
write: a binding does, and a state does where the strand holds its object under
a handle that is not read-only (`Enters`). A binding of the entry's caller fits
its type as `CallerShaped.lean` has it, and only the entry's strand writes one.

The last comes from the program. A place a host call names in a state is one
the calling row may write, so a frame of the strand has a statement open on it
whose handle is not read-only (`row_writable`, as `WritableStates.lean` has it
of a call), and no frame of a read-only strand has one
(`WritableStates.readOnly_closed`) [SHARE-2, HOST-2].
-/

namespace Kernel
namespace HostLands

open HostPlaces HostWrites HostSites RowKept WaitingWrites WaitingKept WritableStates
open SeqRun (OpenAs StackStatesFit)
open ExitFacts (labelAt)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {T : Frames P Ty} {N m m₀ : Machine P}
  {s : StrandId} {hs : List ObjId} {q dest : Place} {ty : Ty} {v : Owned} {L writes : List Place}

/-! ## The root of a place that takes a value -/

omit [Code C P] in
/-- A frame below the first of a stack agrees but at the holes the stack leaves
it: the first frame's, and the places the frames between them saved. -/
theorem low_holes {frames : List (Frame P)} : ∀ (gs : List (Frame P)) (L : List Place) (top : Frame P),
    R.SuspendedAgree m frames L top gs → ∀ g ∈ gs, ∃ holes, R.FrameAgreesAt m frames g holes [] ∧
      ∀ p ∈ holes, p ∈ L ∨ ∃ above g' rest, (above :: g' :: rest) <:+ (top :: gs) ∧ p ∈ above.dests
  | [], _, _, _, g, mem => by cases mem
  | y :: ys, L, top, agree, g, mem => by
    simp only [SeqRun.SuspendedAgree] at agree
    have split : ∀ p ∈ L ++ top.dests,
        p ∈ L ∨ ∃ above g' rest, (above :: g' :: rest) <:+ (top :: y :: ys) ∧ p ∈ above.dests := by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact .inl h
      · exact .inr ⟨top, y, ys, List.suffix_refl _, h⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, agree.1, split⟩
    · obtain ⟨holes, here, off⟩ := low_holes ys _ y agree.2.2.2 g mem
      refine ⟨holes, here, fun p hp => ?_⟩
      rcases off p hp with h | ⟨above, g', rest, suf, h⟩
      · exact split p h
      · exact .inr ⟨above, g', rest, suf.trans (List.suffix_cons _ _), h⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame above another has one just below it. -/
theorem next_below {above g : Frame P} : ∀ {younger older : List (Frame P)}, above ∈ younger →
    ∃ g' rest, (above :: g' :: rest) <:+ (younger ++ g :: older) := by
  intro younger older mem
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  cases after with
  | nil => exact ⟨g, older, before, by simp⟩
  | cons y ys => exact ⟨y, ys ++ g :: older, before, by simp⟩

/-- What a write outside every frame needs of the strand. For a state, it holds
the object under a handle that is not read-only, and a frame has a statement
open on it; for a binding of the entry's caller, it is the entry's. -/
def Enters (R : SeqRun C P Ty) (T : Frames P Ty) (hs : List ObjId) (q : Place) : Prop :=
  (∀ o, q.root = .state o → o ∈ hs ∧ o ∈ T.objects ∧ ∃ g ∈ T.all, ∃ t, OpenAs R g t) ∧
    ∀ x, q.root = callerRoot x → T.top

/-- The activations whose bindings the frames may write exist: their own, and
the entry's caller's where it lent storage. -/
def Alive (R : SeqRun C P Ty) (T : Frames P Ty) (u : Store) : Prop :=
  (∀ g ∈ T.all, g.act ∈ u.acts) ∧ ∀ x t, R.nodeOf.callerTy (callerRoot x) = some t → ([], 0) ∈ u.acts

omit [Code C P] [DecidableEq Ty] in
theorem Alive.same {u u' : Store} (h : Alive R T u) (acts : u'.acts = u.acts) : Alive R T u' := by
  unfold Alive
  rw [acts]
  exact h

omit [Code C P] in
/-- A live binding of a frame that agrees but at some holes fits so. -/
theorem live_fits {tc : TypeCells Ty} {val : Valuation} {u : Store} {tr : History} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty} {x : String} {t : Ty}
    (agree : frameAgrees tc val u tr rt b act holes releasing a = true) (live : x ∈ a.live)
    (decl : b.decl? x = some (t, .own)) : holdsFitExcept tc u t (Place.binding act x) holes = true := by
  simp only [frameAgrees, fitsIn, liveFit, Bool.and_eq_true, List.all_eq_true] at agree
  have fits := agree.1.1.1.1 x live
  rw [decl] at fits
  exact fits

omit [Code C P] in
/-- The root of a place that takes a value fits its type but at places the
write leaves alone, and exists. -/
theorem root_fits (at' : Level R T N L) (place : Lands R T N.store q ty)
    (acts : Alive R T N.store) (enters : Enters R T hs q) :
    ∃ u holes, walk R.tc N.store ⟨q.root, []⟩ u q.path = some ty ∧
      holdsFitExcept R.tc N.store u ⟨q.root, []⟩ holes = true ∧
      (∀ p ∈ holes, p ∈ L ∨ UpdateReturn.Aside R.tc ty q p) ∧ N.store.rootExists q.root = true ∧
      ({ kind := .write, place := q } : Access).admitted hs = true := by
  obtain ⟨u, declared, walk⟩ := typed_walk (Bool.and_eq_true_iff.mp place.position).1 place.fixed
  cases root : q.root with
  | constant c => exact (place.fixed c root).elim
  | word o =>
    rw [root] at declared
    cases declared
  | frozen o =>
    rw [root] at declared
    cases declared
  | state o =>
    obtain ⟨held, inside, g, hg, t, opened⟩ := enters.1 o root
    have typed := at'.rests.opened g hg t opened o inside
    rw [root, typed] at declared
    obtain rfl := Option.some.inj declared
    obtain ⟨younger, older, split⟩ := List.append_of_mem hg
    refine ⟨t, _, by rw [← root]; exact walk, at'.fits younger g older split t opened o inside, fun p hp => ?_, rfl, ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact .inl h
      · obtain ⟨above, ha, h⟩ := List.mem_flatMap.mp h
        obtain ⟨g', rest, suf⟩ := next_below (g := g) (older := older) ha
        exact .inr (place.aside above g' rest (by rw [split]; exact suf) p h)
    · simp [Access.admitted, root, held]
  | binding act x =>
    rw [root] at declared
    have admits : ({ kind := .write, place := q } : Access).admitted hs = true := by simp [Access.admitted, root]
    by_cases own : ∃ g ∈ T.all, g.act = act
    case neg =>
      have none_ : T.all.find? (·.act == act) = none := by
        rw [List.find?_eq_none]
        intro g hg same
        exact own ⟨g, hg, beq_iff_eq.mp same⟩
      simp only [SeqRun.rootTy, stackRootTy, none_] at declared
      have lent : act = ([], 0) := by
        simp only [NodeMap.callerTy] at declared
        split at declared
        · assumption
        · cases declared
      subst lent
      refine ⟨u, _, by rw [← root]; exact walk, at'.lent (enters.2 x root) x u declared, fun p hp => ?_, ?_, admits⟩
      · rcases List.mem_append.mp hp with h | h
        · exact .inl h
        · obtain ⟨above, ha, h⟩ := List.mem_flatMap.mp h
          obtain ⟨younger, older, split⟩ := List.append_of_mem ha
          cases older with
          | nil =>
            rw [at'.rests.bottom above (by rw [split]; simp)] at h
            cases h
          | cons g rest => exact .inr (place.aside above g rest ⟨younger, split.symm⟩ p h)
      · simpa [Store.rootExists] using acts.2 x u declared
    obtain ⟨g, hg, same⟩ := own
    subst same
    have alive : N.store.rootExists (.binding g.act x) = true := by
      simpa [Store.rootExists] using acts.1 g hg
    have use : ∀ b a holes tr val, T.At R g b a →
        frameAgrees R.tc val N.store tr (R.rootTy T.all N.store) b g.act holes [] a = true →
        holdsFitExcept R.tc N.store u ⟨.binding g.act x, []⟩ holes = true := by
      intro b a holes tr val here agree
      have live : x ∈ a.live := by
        by_cases mem : x ∈ a.live
        · exact mem
        · exact ((place.site g b a here).dead x mem root).elim
      have facts := at'.rests.facts g b a here
      obtain ⟨t, decl⟩ := facts.own x live
      obtain rfl : t = u := Option.some.inj ((facts.declared x t decl).symm.trans declared)
      exact live_fits agree live decl
    rcases List.mem_cons.mp hg with rfl | low
    · exact ⟨u, L, by rw [← root]; exact walk, use T.b T.a L _ _ (.inl ⟨rfl, rfl, rfl⟩) at'.top,
        fun p hp => .inl hp, alive, admits⟩
    · obtain ⟨holes, ⟨fn, r, b, a, point, body, state, agree⟩, off⟩ :=
        low_holes (R := T.held R) T.callers L T.f at'.low g low
      refine ⟨u, holes, by rw [← root]; exact walk, use b a holes _ _ (.inr ⟨low, fn, r, point, body, state⟩) agree,
        fun p hp => ?_, alive, admits⟩
      rcases off p hp with h | ⟨above, g', rest, suf, h⟩
      · exact .inl h
      · exact .inr (place.aside above g' rest suf p h)

/-! ## A write -/

omit [DecidableEq Ty] in
/-- A place whose root fits its type but at places that do not cover it takes
each value of the place's type, a map's entry too [PRE-1, MAP-1]. -/
theorem takes_at {tc : TypeCells Ty} {st : Store} {u : Ty} {holes : List Place}
    (type : walk tc st ⟨q.root, []⟩ u q.path = some ty)
    (fits : holdsFitExcept tc st u ⟨q.root, []⟩ holes = true) (off : ∀ p ∈ holes, p.covers q = true → p = q)
    (fit : fitsTy tc ty v = true) : st.takesAt q v = true := by
  obtain ⟨r, path⟩ := q
  rcases rel_nil_or_snoc path with rfl | ⟨l, j, rfl⟩
  · simp [Store.takesAt, Store.selectsEntry]
  by_cases keyed : ∃ m, st.get? ⟨r, l⟩ = some (.owned (.keyed m))
  case neg =>
    have away : keyedRead (st.get? ⟨r, l⟩) = none := by
      unfold keyedRead
      split
      · rename_i m eq
        exact (keyed ⟨m, eq⟩).elim
      · rfl
    simp [Store.takesAt, Store.selectsEntry, away]
  obtain ⟨m, parent⟩ := keyed
  obtain ⟨w, root, read⟩ := rel_get?_owned parent
  have whole : st.get? ⟨r, []⟩ = some (.owned w) := rel_get?_of_root root (by simp [Owned.at?])
  have free : ∀ p ∈ exemptUnder ⟨r, []⟩ holes, ¬ p <+: l := by
    intro p mem pre
    obtain ⟨h, hh, cover⟩ := EntryOccupancy.exempt_covers mem pre
    have cover : h.covers ⟨r, l⟩ = true := cover
    have same := off h hh (ov_covers_trans cover (ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩))
    rw [same] at cover
    have len := (ov_covers_iff.mp cover).2.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    omega
  simp only [holdsFitExcept, whole] at fits
  rcases Bool.or_eq_true_iff.mp fits with top | fits
  · exact (free [] (List.contains_iff_mem.mp top) List.nil_prefix).elim
  · unfold fitsTyExcept at fits
    obtain ⟨numbers, entry, _, absent⟩ :=
      ReturnWrites.entry_of_slot l fits free ((RowKept.walk_owned whole tc u _).symm.trans type) read
    obtain ⟨qs, packed⟩ := ReturnWrites.pack_of_fits (i := j) entry absent fit
    simp [Store.takesAt, Store.selectsEntry, keyedRead, parent, numbers, packed]

omit [Code C P] in
/-- A write to a place that exists, admits it and stores the value. -/
theorem write_defined (live : N.store.placeExists q = true)
    (admits : ({ kind := .write, place := q } : Access).admitted hs = true)
    (takes : N.store.takesAt q v = true) :
    ∃ N', lifecycleWrite N s hs q (.owned v) = .ok N' ∧ N'.store.acts = N.store.acts := by
  obtain ⟨t, put⟩ := StorePut.putDefined (x := some v) live fun w eq => by
    cases eq
    exact takes
  have put : N.store.put q (some (.owned v)) = some t := put
  have defined : ({ kind := .write, place := q } : Access).defined N.store hs = true := by
    simp [Access.defined, live, admits]
  refine ⟨({ N with store := t } : Machine P).emit s (EvKind.ofWrite { kind := .write, place := q } q (.owned v)),
    ?_, ?_⟩
  · simp only [lifecycleWrite, defined, put]
  · rw [Machine.emit_store]
    exact FrameStep.put_acts put

omit [Code C P] in
/-- A write to a whole binding of an activation that exists. -/
theorem write_binding {act : ActId} {x : String} (alive : act ∈ N.store.acts) :
    ∃ N', lifecycleWrite N s hs (Place.binding act x) (.owned v) = .ok N' := by
  obtain ⟨N', ok, _⟩ := write_defined (N := N) (s := s) (hs := hs) (v := v) (q := Place.binding act x)
    (CallFill.exists_of_last (by simpa [Place.binding, Store.rootExists] using alive) rfl)
    (by simp [Access.admitted, Place.binding]) (by simp [Store.takesAt, Store.selectsEntry, Place.binding])
  exact ⟨N', ok⟩

omit [Code C P] in
theorem write_lands (at' : Level R T N L) (place : Lands R T N.store q ty) (fit : fitsTy R.tc ty v = true)
    (off : ∀ p ∈ L, p = q ∨ UpdateReturn.Aside R.tc ty q p) (acts : Alive R T N.store)
    (enters : Enters R T hs q) :
    ∃ N', lifecycleWrite N s hs q (.owned v) = .ok N' ∧ N'.store.acts = N.store.acts := by
  obtain ⟨u, holes, type, fits, beside, root, admits⟩ := root_fits at' place acts enters
  have last := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp place.position).2).2
  refine write_defined (CallFill.exists_of_last root last) admits (takes_at type fits (fun p hp cover => ?_) fit)
  have apart : UpdateReturn.Aside R.tc ty q p → p = q := by
    rintro (no | ⟨same, _⟩)
    · simp [Place.overlaps, cover] at no
    · exact same
  rcases beside p hp with h | h
  · exact (off p h).elim id apart
  · exact apart h

/-! ## The writes of a call -/

theorem pairs_land (reach : R.Reached m₀) (S : T.Static R) {td : Ty} :
    ∀ (ps : List (Place × Ty)) (xs : List (Place × Held)) {N : Machine P}, Gives R.tc ps xs →
      Level R T N [dest] → (∀ p ∈ ps, Lands R T N.store p.1 p.2) →
      ps.Pairwise (fun p p' => UpdateReturn.Aside R.tc p.2 p.1 p'.1) →
      (∀ p ∈ ps, UpdateReturn.Aside R.tc p.2 p.1 dest) → Lands R T N.store dest td →
      (∀ p ∈ ps, Enters R T hs p.1) → Alive R T N.store →
      ∃ N', writePairs N s hs xs = .ok N' ∧ N'.store.acts = N.store.acts
  | _, [], N, _, _, _, _, _, _, _, _ => ⟨N, rfl, rfl⟩
  | [], _ :: _, _, given, _, _, _, _, _, _, _ => given.elim
  | (q, t) :: ps, (q', x) :: xs, N, given, at', lands, apart, aside, place, enters, acts => by
    obtain ⟨rfl, ⟨v, rfl, fit⟩, given⟩ := given
    obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
    have away := aside _ List.mem_cons_self
    obtain ⟨N₁, one, same⟩ := write_lands (s := s) (hs := hs) at' (lands _ List.mem_cons_self) fit
      (fun p hp => by rw [List.mem_singleton.mp hp]; exact .inr away) acts (enters _ List.mem_cons_self)
    obtain ⟨at₁, next⟩ := write_one (L := [dest]) reach S at' (lands _ List.mem_cons_self) fit one
      (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
      (fun p hp => by rw [List.mem_singleton.mp hp]; exact away)
    obtain ⟨N₂, rest, same'⟩ := pairs_land reach S ps xs given at₁
      (fun p hp => next p.1 p.2 (lands p (List.mem_cons_of_mem _ hp)) (first p hp)) apart
      (fun p hp => aside p (List.mem_cons_of_mem _ hp)) (next dest td place away)
      (fun p hp => enters p (List.mem_cons_of_mem _ hp)) (acts.same same)
    exact ⟨N₂, by simp only [writePairs, one]; exact rest, same'.trans same⟩

/-- What a call left ready is written: each value the host gives, then the
outcome. -/
theorem ready_lands {u : Store} {gives : List Held} {outcome : Held} (ready : HostSites.Ready R T u dest writes gives outcome)
    (reach : R.Reached m₀) (S : T.Static R) (store : N.store = u) (at' : Level R T N [dest])
    (enters : ∀ q ∈ dest :: writes, Enters R T hs q) (acts : Alive R T N.store) :
    ∃ N₁, writePairs N s hs (writes.zip gives) = .ok N₁ ∧ ∃ N₂, lifecycleWrite N₁ s hs dest outcome = .ok N₂ := by
  subst store
  obtain ⟨td, v, out, fit, lands, ps, eq, given, each, apart, aside⟩ := ready.last
  obtain ⟨N₁, wrote, same⟩ := pairs_land (s := s) (hs := hs) reach S ps _ given at' each apart aside lands
    (fun p hp => enters _ (List.mem_cons_of_mem _ (by rw [eq]; exact List.mem_map_of_mem hp))) acts
  obtain ⟨at₁, place⟩ := write_pairs reach S ps _ given at' each apart aside lands wrote
  obtain ⟨N₂, last, _⟩ := write_lands (s := s) (hs := hs) at₁ place fit
    (fun p hp => .inl (List.mem_singleton.mp hp)) (acts.same same) (enters _ List.mem_cons_self)
  exact ⟨N₁, wrote, N₂, by rw [out]; exact last⟩

/-! ## A place in a state is a writable statement's -/

section Row
variable {d : RowDone C P Ty} {callers : List (Frame P)}

/-- A place a host call names in a state is one that the row's own entries
write, or lies in the state of the statement open at the call, whose handle is
not read-only. -/
theorem host_source (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (stack : d.st.frames = d.f :: callers) (h : HostCall d dest writes) {S : Prop}
    (input : Records S d.m.store d.m.trace d.f.act d.b) (mem : q ∈ dest :: writes) {o : ObjId}
    (root : q.root = .state o) : S ∨ ∃ x, labelAt d.b d.j = some (some x) ∧ d.b.readsOnly d.R.tc x = false := by
  have same : CallScope.EntriesFrom d.m.store d.store d.f.act := fun x w ts saved _ =>
    (KeySetCalls.entries_same d x).symm.trans saved
  have plain : ∀ y p g, Ev.atomicBegin y p g ∉ d.node.evs := fun y p g begins => by
    have no := HostSites.quiet h
    unfold Node.beginsAtomic at no
    exact Bool.false_ne_true (no.symm.trans (List.any_eq_true.mpr ⟨_, begins, rfl⟩))
  rcases List.mem_cons.mp mem with rfl | written
  · refine pending_source d.toRowWhole readOnly stack same plain input
      (by rw [HostSites.pending h]; exact List.mem_singleton_self _) (fun p fa actual ws last => ?_) root
    have ev := h.last.symm.trans last
    rcases h.kind with ⟨_, _, call, _⟩ | ⟨_, _, _, update, res, _⟩
    · rw [call] at ev
      cases ev
    · rw [update] at ev
      cases ev
      exact res
  · rw [h.written] at written
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp written
    obtain ⟨r, i, p, w, _, inRow, cat, actual, place, param, _⟩ := h.entry hy
    obtain ⟨ts, l, targets, hl, holds⟩ := actual.selection.location
    have sub := actual.substituted inRow
    rw [cat] at sub
    have arg : p ∈ h.e.refArgs := by
      have given := List.mem_of_getElem? actual.actual
      rcases h.kind with ⟨_, _, ev, _⟩ | ⟨_, _, _, ev, _⟩ <;>
        · rw [ev] at given ⊢
          exact List.mem_filterMap.mpr ⟨_, given, rfl⟩
    have chosen : y.1 ∈ ovPlaces (rowSels r.path.steps w.sel?) := by
      cases sel : rowSels r.path.steps w.sel? with
      | none => simp [heldRowPlaces, sel] at place
      | some z => simpa [heldRowPlaces, ovPlaces, sel] using place
    cases sel : w.sel? with
    | none =>
      rw [sel, rowSels_none] at chosen
      exact absurd chosen ov_mem_none
    | some z =>
      have here : l ∈ resolve (d.captures d.node.evs.dropLast).input p := by
        rw [(d.capturePositions _).2.2.1]
        exact hl
      exact argument_source d.toRowWhole readOnly stack same plain input (StructuralRow.split_last h.last)
        (.of_callee h.callee) (call_quiet h.callee) h.called sub arg targets here holds (d.passedStorage h.last h.callee h.body actual.actual param
          (List.any_eq_true.mpr ⟨r, inRow, by simp [cat]⟩) hl) sel (actual.selection.formed.trans sel) _ chosen o root

/-- So a frame of the strand has a statement open whose handle is not
read-only. -/
theorem row_writable (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (stack : d.st.frames = d.f :: callers) (h : HostCall d dest writes) (mem : q ∈ dest :: writes) {o : ObjId}
    (root : q.root = .state o) : Writable d.R d.f ∨ ∃ g ∈ callers, Writable d.R g := by
  have ready := FrameSteps.ready (writableTracking d.R readOnly) d.reached d.running.2.1
    (List.mem_of_find?_eq_some d.running.2.2.1)
  have all := ready.running d.running.2.2.2.2.1
  rw [stack] at all
  simp only [FrameSteps.Stack] at all
  have kept : Kept d.R d.m.store d.m.trace d.f callers := all.1.2.2
  rcases host_source readOnly stack h (kept.1 _ _ _ d.point d.body) mem root with below | ⟨x, label, write⟩
  · exact .inr below
  · exact .inl ⟨d.fn, d.j, d.b, x, d.point, d.body, label, write⟩

/-- The calling frame is inside the same statement where the call goes on. -/
theorem onward_writable (stack : d.st.frames = d.f :: callers) {name : String} {args : List Owned} {waits : Bool}
    {n : P} (ctl : d.ctl = .host name args waits dest writes n) (write : Writable d.R d.f) :
    Writable d.R { d.f with point := n } := by
  obtain ⟨fn, j, b, node, facts⟩ := Hold.row_facts d.reached d.running d.ran
  have goes := facts.edge
  rw [ctl] at goes
  obtain ⟨plain, k, next, edge⟩ := goes
  exact writable_back (f := { d.f with point := n }) (f' := d.f) next facts.point facts.body
    (fun atomic => (Hold.lab_edge (Hold.hold_inv d.reached) (HostSites.strand d) stack facts plain edge atomic).symm)
    write

end Row

omit [Code C P] in
/-- A strand that holds one object and is not read-only writes under it. -/
theorem writes_held {x : Strand P} {o : ObjId} (alone : x.holding = [] ∨ ∃ o, x.holding = [o])
    (held : o ∈ x.holding) (open_ : x.readOnly = false) : o ∈ x.writes := by
  have some_ : x.holding.isEmpty = false := by
    cases eq : x.holding with
    | nil =>
      rw [eq] at held
      cases held
    | cons => rfl
  have first : x.holding.take 1 = x.holding := by
    rcases alone with none_ | ⟨_, one⟩
    · rw [none_]
      rfl
    · rw [one]
      rfl
  simp only [Strand.writes, Strand.reach, StrandReach.writeHolding, some_, open_, Bool.false_eq_true, ↓reduceIte, first]
  exact held

/-- A frame inside a statement on a writable handle lets its strand write each
state the strand holds. -/
theorem enters_state (headers : R.HeadersMatchTheirStatements) (reach : R.Reached m) {x : Strand P}
    (mem : x ∈ m.strands) {o : ObjId} (held : o ∈ x.holding) {g : Frame P} (hg : g ∈ x.frames) (write : Writable R g) :
    o ∈ x.writes ∧ ∃ t, OpenAs R g t := by
  have open_ : x.readOnly = false := by
    cases read : x.readOnly with
    | false => rfl
    | true => exact (readOnly_closed headers reach x mem read g hg write).elim
  obtain ⟨fn, j, b, y, point, body, label, _⟩ := write
  obtain ⟨t, decl⟩ := Guards.binder_ref reach.1.2.2.2.1 body
    (BinderSet.label_binder j (Pr.label_lt label) y label)
  exact ⟨writes_held ((reached_strands reach.1 reach.2.2.1).2.2 x mem).holding held open_, t, fn, j, b, y, point, body, atomic_of_label label, label, decl⟩

/-- The activation of each frame of a strand's stack exists. -/
theorem frames_live (reach : R.Reached m) {x : Strand P} (mem : x ∈ m.strands) : ∀ g ∈ x.frames, g.act ∈ m.store.acts :=
  fun _ hg => reach.2.2.1.frameLive (OtherRoots.strand_of reach mem) hg

theorem row_live (d : RowDone C P Ty) {callers : List (Frame P)} (stack : d.st.frames = d.f :: callers) :
    ∀ g ∈ d.f :: callers, g.act ∈ d.store.acts := fun g hg => by
  rw [RowFormedStep.acts_boundary d.toRowRun d.finalBoundary]
  exact frames_live d.reached (HostSites.strand d) g (by rw [stack]; exact hg)

/-- So does the activation of the entry's caller where it lent storage. -/
theorem lent_live (reach : R.Reached m) (run : R.AgreedRun m) (x : String) (t : Ty) (typed : R.nodeOf.callerTy (callerRoot x) = some t) :
    (([], 0) : ActId) ∈ m.store.acts :=
  ReturnPlaces.caller_live reach run (StackOrder.callerAct_of_typed reach typed)

/-! ## The steps -/

/-- A host call that does not wait writes the host's values and its outcome. -/
theorem now_lands {d : RowDone C P Ty} {callers : List (Frame P)} (headers : d.R.HeadersMatchTheirStatements)
    (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true) (stack : d.st.frames = d.f :: callers)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (live : d.st.completed = false) {name : String}
    {args : List Owned} {waits : Bool} {n : P} (ctl : d.ctl = .host name args waits dest writes n) {k : EvKind}
    (inert : ConsumeKeeps.InertKind k) {x : Machine P} (store : x.store = d.store) (record : x.record = true)
    (trace : x.trace = (RowControl.rowMachine d).trace) :
    ∃ N₁, writePairs (x.emit s [k]) s d.st.writes
        (writes.zip (d.R.env.inputs.hostWrites d.f.origin (d.m.counts d.f.origin).hostCalls)) = .ok N₁ ∧
      ∃ N₂, lifecycleWrite N₁ s d.st.writes dest
        (d.R.env.inputs.hostOutcome d.f.origin (d.m.counts d.f.origin).hostCalls) = .ok N₂ := by
  obtain ⟨h⟩ := host_call d ctl
  have ready := ready_row stack below h live
  have level : Level d.R (rowFrames d callers) x [dest] :=
    (level_row stack below h).still (store.trans (Machine.afterRow_store d.m d.strand d.store d.events).symm) record
      (fun r => by rw [trace]) fun r ok => by rw [trace]; exact ok
  have res := d.ran
  rw [ctl] at res
  have held := StateHeld.host_held atomicStackHolds d.reached d.running stack res
  refine ready_lands ready d.reached (static_row stack) ((Machine.emit_store _ _ _).trans store) (level.emit s inert)
    (fun q mem => ⟨fun o root => ?_, fun x root => ?_⟩) ⟨fun g hg => ?_, fun x t typed => ?_⟩
  · have inside : o ∈ d.st.holding := by
      have := held q mem
      rw [root] at this
      exact this
    obtain ⟨g, hg, write⟩ : ∃ g ∈ d.f :: callers, Writable d.R g := by
      rcases row_writable readOnly stack h mem root with here | ⟨g, hg, write⟩
      · exact ⟨_, List.mem_cons_self, here⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, write⟩
    obtain ⟨admits, t, opened⟩ := enters_state headers d.reached (HostSites.strand d) inside
      (by rw [stack]; exact hg) write
    exact ⟨admits, inside, g, hg, t, opened⟩
  · have near := StackOrder.hostPlaces d.reached d.running res q mem
    rw [root] at near
    exact (ExitHistory.frame_ids d.reached d.running.2.1 (HostSites.strand d) d.f
      (by rw [stack]; exact List.mem_cons_self)).symm.trans (near.1.symm.trans d.reached.2.2.1.root)
  · rw [Machine.emit_store, store]
    exact row_live d stack g hg
  · rw [Machine.emit_store, store, RowFormedStep.acts_boundary d.toRowRun d.finalBoundary]
    exact lent_live d.reached d.history x t typed

/-- A strand that waits for the host may write each place its call names. -/
theorem waiting_enters (headers : R.HeadersMatchTheirStatements) (readOnly : readOnlyStatesKept R.tc R.pr R.prog = true)
    (reach : R.Reached m) {x : Strand P} (mem : x ∈ m.strands) {k : Nat} {next : P} {produced : Option Held}
    (mode : x.mode = .host k dest writes next produced) {f : Frame P} {callers : List (Frame P)} {b : Body Ty}
    {a : AState Ty} (frames : x.frames = f :: callers) :
    ∀ q ∈ dest :: writes, Enters R (framesAt R m x f callers b a) x.writes q := by
  intro q hq
  refine ⟨fun o root => ?_, fun y root => ?_⟩
  rotate_left
  · have read := OtherRoots.host_readable reach mem mode q hq
    rw [root] at read
    exact (show R.order.home [] = x.id from read).symm.trans reach.2.2.1.root
  have held : o ∈ x.holding := by
    have := StateHeld.waiting_held atomicStackHolds reach mem mode q hq
    rw [root] at this
    exact this
  obtain ⟨g, hg, write⟩ : ∃ g ∈ x.frames, Writable R g := by
    obtain ⟨m₀, _, _, st, f₀, below, store, evs, name, args, d', ws, n, out, made, step, path, eq, _⟩ :=
      HostCalls.hostCall_made reach.1 reach.2.2.1 mem ⟨_, _, _, _, _, mode⟩
    subst eq
    have same : (Mode.host (m₀.counts f₀.origin).hostCalls d' ws n out : Mode P) = .host k dest writes next produced :=
      mode
    cases same
    have before : R.Reached m₀ := reach.earlier made.running.1.1 (.step _ _ _ (.strand _) step path)
    have res : R.result m₀ st f₀ = .ok store evs (.host name args true dest writes next) := made.row
    exact with_control (Q := fun R _ f _ _ => readOnlyStatesKept R.tc R.pr R.prog = true →
        ∃ g ∈ ({ f with point := next } :: below : List (Frame P)), Writable R g)
      (fun d stack ctl readOnly => by
        obtain ⟨h⟩ := host_call d ctl
        rcases row_writable readOnly stack h hq root with here | ⟨g, hg, write⟩
        · exact ⟨_, List.mem_cons_self, onward_writable stack ctl here⟩
        · exact ⟨g, List.mem_cons_of_mem _ hg, write⟩)
      before (allAgree_of_agreeing returnAgrees R m₀ before) made.running made.frames res readOnly
  obtain ⟨admits, t, opened⟩ := enters_state headers reach mem held hg write
  exact ⟨admits, held, g, by rw [frames] at hg; exact hg, t, opened⟩

/-- The writes of the host's production for a strand that waits are defined. -/
theorem produce_lands (headers : R.HeadersMatchTheirStatements)
    (readOnly : readOnlyStatesKept R.tc R.pr R.prog = true) (reach : R.Reached m) (live : m.ended = none)
    {x : Strand P} (mem : x ∈ m.strands) {k : Nat} {next : P} (mode : x.mode = .host k dest writes next none) :
    ∃ m', produce m s x.writes k (R.env.inputs.hostOutcome x.origin k)
      ((writes.map x.reached).zip (R.env.inputs.hostWrites x.origin k)) = .ok m' := by
  have run := allAgree_of_agreeing returnAgrees R m reach
  obtain ⟨f, callers, b, a, stands, _⟩ := stands_waiting reach run live mem mode
  obtain ⟨_, ready⟩ := awaits_waiting reach run mem mode f callers b a stands
  have level := level_waiting reach run live mem mode stands
  have red : x.redirect = [] := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 x mem).redirect
  have all : writes.map x.reached = writes :=
    (List.map_congr_left fun p _ => Strand.reached_nil red p).trans (List.map_id _)
  rw [all]
  obtain ⟨N₁, wrote, _⟩ := ready_lands (s := s) (hs := x.writes) (ready rfl) reach (stands.static reach mem)
    (Machine.emit_store m s [.hostProduce k (R.env.inputs.hostOutcome x.origin k)
      ((writes.zip (R.env.inputs.hostWrites x.origin k)).map Prod.snd)])
    (level.emit s trivial) (waiting_enters headers readOnly reach mem mode stands.frames) ⟨fun g hg => by
      rw [Machine.emit_store]
      exact frames_live reach mem g (by rw [stands.frames]; exact hg), by
      rw [Machine.emit_store]
      exact lent_live reach run⟩
  exact ⟨N₁.markHost m.trace.size, by simp only [produce, wrote, Except.map]⟩

/-- The outcome a strand takes at its resume is written to its place. -/
theorem resume_lands (headers : R.HeadersMatchTheirStatements)
    (readOnly : readOnlyStatesKept R.tc R.pr R.prog = true) (reach : R.Reached m) (live : m.ended = none)
    {x : Strand P} (mem : x ∈ m.strands) {k : Nat} {next : P} {w : Held}
    (mode : x.mode = .host k dest writes next (some w)) :
    ∃ m', lifecycleWrite (m.emit s [.hostResume k]) s x.writes (x.reached dest) w = .ok m' := by
  have run := allAgree_of_agreeing returnAgrees R m reach
  obtain ⟨f, callers, b, a, stands, _⟩ := stands_waiting reach run live mem mode
  obtain ⟨⟨td, v, out, fit, lands⟩, _⟩ := awaits_waiting reach run mem mode f callers b a stands
  have level := level_waiting reach run live mem mode stands
  have red : x.redirect = [] := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 x mem).redirect
  have value : w = .owned v := by
    rcases (HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode).2 with none' | some'
    · cases none'
    · exact (Option.some.inj some').trans out
  rw [Strand.reached_nil red, value]
  obtain ⟨N, ok, _⟩ := write_lands (s := s) (hs := x.writes) (level.emit s (k := .hostResume k) trivial)
    (by rw [Machine.emit_store]; exact lands) fit (fun p hp => .inl (List.mem_singleton.mp hp))
    ⟨fun g hg => by
      rw [Machine.emit_store]
      exact frames_live reach mem g (by rw [stands.frames]; exact hg), by
      rw [Machine.emit_store]
      exact lent_live reach run⟩
    (waiting_enters headers readOnly reach mem mode stands.frames dest List.mem_cons_self)
  exact ⟨N, ok⟩

end HostLands
end Kernel
