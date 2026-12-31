import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.MemberPending
import Whitefoot.OpStatements
import Fixtures.Concurrency

/-!
# The last handle and an unused reference (#1033)

X and Y receive references to the starter's A. X releases A, Y releases
its own H without reading through the reference. The handle order fixes
which member ends the object's life. The host order keeps the continuations
out of turn, while the isolated executions reach their returns.
-/

namespace Probe.MemberTransfer

open Kernel Probe.Concurrency

def X : StrandId := [0]
def Y : StrandId := [1]
def obj : ObjId := ([], 0)
def frozen : Place := ⟨.frozen obj, []⟩
def A := v ([], 0) "A"
def B := v ([], 0) "B"
def H := v (Y, 0) "H"
def R (s : StrandId) := v (s, 0) "R"
def handle : Held := .owned (.handle obj)

inductive Point where
  | create | share | launch | releaseA | releaseH | host | done

inductive Program where
  | readers

def entries (h : Held) : List (Point × List (String × Held)) :=
  [(.releaseA, [("R", .ref A)]), (.releaseH, [("R", .ref A), ("H", h)])]

instance : Code Program Point where
  entry _ := .create
  rowAt _ pt act := match pt with
    | .create => .finish (.create .frozen Owned.handles .unit A .share)
    | .share => .read A fun
      | .owned (.handle o) => .finish (.share o B .launch)
      | _ => .outside "expected a handle"
    | .launch => .consume B fun h => .finish (.overlap (entries h) [] .done)
    | .releaseA => .finish (.scopeExit [] [(A, Owned.handles)] .host)
    | .releaseH => .finish (.scopeExit [] [(H, Owned.handles)] .host)
    | .host => .finish (.host "write" [] false (v act "R") [] .done)
    | .done => .finish (.ret [])

def code := Program.readers
def env : Env :=
  { overlap := fun _ _ => true
    inputs := { handleEndOrder := fun _ => [X, Y], hostOrder := [[2]] } }

abbrev M := Machine Point
abbrev S := Strand Point
def frame (s : StrandId) (pt : Point) : Frame Point :=
  { point := pt, act := (s, 0), origin := s }
def parent (pt : Point) (n : Nat) : S :=
  { id := [], frames := [frame [] pt], steps := n }
def child (s : StrandId) (pt : Point) (n : Nat) (ps : List Pending := []) : S :=
  { id := s, frames := [frame s pt], steps := n, pending := ps, member := true }
def xKey : MemberKey := ⟨[], 0, 0, true⟩
def yKey : MemberKey := ⟨[], 0, 1, true⟩
def members := [(X, xKey), (Y, yKey)]
def waiting : S := { parent .launch 3 with mode := .joining [X, Y] [] .done }
def xStart := child X .releaseA 0
def yStart := child Y .releaseH 0
def xQueued := child X .host 1 [.release A Owned.handles]
def yQueued := child Y .host 1 [.release H Owned.handles]
def xReleased := child X .host 2
def yReleased := child Y .host 2
def yLast := child Y .host 2 [.endOfLife obj none]
def yDead := child Y .host 3 [.release frozen Owned.handles]
def yClean := child Y .host 4

/-! ## Snapshots checked against the interpreter -/

def access (s : StrandId) (kind : AccessKind) (p : Place) : Event :=
  ⟨s, .access { kind, place := p }, s, false⟩
def ends (s : StrandId) (p : Place) : Array Event :=
  #[access s .consume p, ⟨s, .handleEnd obj, s, false⟩]

def initial : M := Machine.start code
def made : M :=
  { store := { acts := [([], 0)], roots := [(A.root, handle), (frozen.root, .owned .unit)] }
    objects := [(obj, { kind := .frozen, handles := 1 })]
    walks := [(obj, Owned.handles)]
    origins := [([], { creations := 1 })]
    strands := [parent .share 1]
    trace := #[⟨[], .create obj, [], false⟩, access [] .write frozen, access [] .write A] }
def shared : M :=
  { made with
    store := { made.store with roots := (B.root, handle) :: made.store.roots }
    objects := [(obj, { kind := .frozen, handles := 2 })]
    strands := [parent .launch 2]
    trace := made.trace ++ #[access [] .read A, ⟨[], .share obj, [], false⟩, access [] .write B] }
def refs : List (Root × Held) := [((R Y).root, .ref A), ((R X).root, .ref A)]
def payload : Root × Held := (frozen.root, .owned .unit)
def launched : M :=
  { shared with
    store := { acts := [(Y, 0), (X, 0), ([], 0)]
               roots := (H.root, handle) :: refs ++ [(A.root, handle), payload] }
    origins := [([], { creations := 1, started := 2, sites := 1 })]
    strands := [waiting, xStart, yStart]
    launches := [(([], 0), .launch)]
    members
    trace := shared.trace ++ #[access [] .consume B,
      ⟨[], .start X, [], false⟩, ⟨[], .refBind (R X).root [A] ⟨none, []⟩, [], false⟩,
      ⟨[], .start Y, [], false⟩, ⟨[], .refBind (R Y).root [A] ⟨none, []⟩, [], false⟩] }
def queuedA : M := { launched with strands := [waiting, xQueued, yStart] }
def queuedH : M := { launched with strands := [waiting, xStart, yQueued] }
def queuedBoth : M := { launched with strands := [waiting, xQueued, yQueued] }
def releasedA : M :=
  { launched with
    store := { launched.store with roots := (H.root, handle) :: refs ++ [payload] }
    objects := [(obj, { kind := .frozen, handles := 1, ended := 1 })]
    strands := [waiting, xReleased, yStart]
    trace := launched.trace ++ ends X A }
def remainingH : M := { releasedA with strands := [waiting, xReleased, yQueued] }
def lastEnd : M :=
  { remainingH with
    store := { launched.store with roots := refs ++ [payload] }
    objects := [(obj, { kind := .frozen, handles := 0, ended := 2 })]
    strands := [waiting, xReleased, yLast]
    trace := remainingH.trace ++ ends Y H }
def dead : M :=
  { lastEnd with
    objects := [(obj, { kind := .frozen, handles := 0, ended := 2, live := false })]
    strands := [waiting, xReleased, yDead]
    trace := lastEnd.trace.push ⟨Y, .endOfLife obj false, Y, false⟩ }
def consumed : M :=
  { dead with
    store := { launched.store with roots := refs }
    strands := [waiting, xReleased, yClean]
    trace := dead.trace.push (access Y .consume frozen) }

/-- In isolation Y leaves the handle in A. -/
def releasedH : M :=
  { launched with
    store := { launched.store with roots := refs ++ [(A.root, handle), payload] }
    objects := [(obj, { kind := .frozen, handles := 1, ended := 1 })]
    strands := [waiting, xStart, yReleased]
    trace := launched.trace ++ ends Y H }

/-- The host call that does not wait completes in its own step, its outcome
the inputs' default. -/
def nowEvent (s : StrandId) : Event := ⟨s, .hostNow "write" [] 0 (.owned .unit) [] [], s, false⟩

def outcome (m : M) (s : StrandId) : M :=
  { (m.setCounts s { hostCalls := 1 }).setStrand (child s .done 3) with
    store := m.store.setRoot (R s).root (some (.owned .unit))
    hostDone := 1
    trace := m.trace ++ #[nowEvent s, access s .write (R s)] }
def returned (m : M) (s : StrandId) : M :=
  (outcome m s).setStrand { id := s, frames := [], member := true, completed := true, steps := 4 }

def readA : Access := { kind := .read, place := A }
def takeB : Access := { kind := .consume, place := B }

theorem share_row :
    execRow {} (Code.rowAt code .share ([], 0)) made.store [] =
      .ok made.store [.access readA none] (.share obj B .launch) := by
  change execRow {} (.read A (fun
    | .owned (.handle o) => .finish (.share o B Point.launch)
    | _ => .outside "expected a handle")) made.store [] = _
  rw [execRow]
  rfl

theorem launch_row :
    execRow {} (Code.rowAt code .launch ([], 0)) shared.store [] =
      .ok made.store [.access takeB none] (.overlap (entries handle) [] .done) := by
  change execRow {} (.consume B fun h => .finish (.overlap (entries h) [] .done)) shared.store [] = _
  rw [execRow]
  rfl

theorem share_step : stepBy code env made [] = some shared := by
  have raw : stepStrand code env made [] = .next shared [] := by
    change rowStep code env made (parent .share 2) = _
    simp only [rowStep, parent, frame, Strand.reach, List.isEmpty, ↓reduceIte, share_row]
    rfl
  unfold stepBy
  rw [raw]
  rfl

theorem launch_step : stepBy code env shared [] = some launched := by
  have raw : stepStrand code env shared [] = .next launched [] := by
    change rowStep code env shared (parent .launch 3) = _
    simp only [rowStep, parent, frame, Strand.reach, List.isEmpty, ↓reduceIte, launch_row]
    rfl
  unfold stepBy
  rw [raw]
  rfl

/-! ## The complete actual graph -/

inductive Phase where
  | initial | made | shared | launched | queuedA | queuedH | queuedBoth
  | releasedA | remainingH | lastEnd | dead | consumed

def snapshot : Phase → M
  | .initial => initial
  | .made => made
  | .shared => shared
  | .launched => launched
  | .queuedA => queuedA
  | .queuedH => queuedH
  | .queuedBoth => queuedBoth
  | .releasedA => releasedA
  | .remainingH => remainingH
  | .lastEnd => lastEnd
  | .dead => dead
  | .consumed => consumed

def edge : Phase → StrandId → Option Phase
  | .initial, [] => some .made
  | .made, [] => some .shared
  | .shared, [] => some .launched
  | .launched, [0] => some .queuedA
  | .launched, [1] => some .queuedH
  | .queuedA, [0] => some .releasedA
  | .queuedA, [1] => some .queuedBoth
  | .queuedH, [0] => some .queuedBoth
  | .queuedBoth, [0] => some .remainingH
  | .releasedA, [1] => some .remainingH
  | .remainingH, [1] => some .lastEnd
  | .lastEnd, [1] => some .dead
  | .dead, [1] => some .consumed
  | _, _ => none

theorem step_graph {i : Phase} {s : StrandId} {m : M}
    (h : stepBy code env (snapshot i) s = some m) :
    (s = [] ∨ s = X ∨ s = Y) ∧ ∃ j, edge i s = some j ∧ m = snapshot j := by
  obtain ⟨_, _, raw⟩ := stepBy_next h
  obtain ⟨st, present, _⟩ := (stepStrand_next_shape raw).2.1
  unfold Machine.strand? at present
  have id : st.id = s := by simpa using List.find?_some present
  have mem : s ∈ (snapshot i).strands.map Strand.id :=
    List.mem_map.mpr ⟨st, List.mem_of_find?_eq_some present, id⟩
  have ids : (snapshot i).strands.map Strand.id = [[]] ∨
      (snapshot i).strands.map Strand.id = [[], X, Y] := by
    cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
  have listed : s = [] ∨ s = X ∨ s = Y := by
    rcases ids with e | e <;> rw [e] at mem <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    · exact Or.inl mem
    · exact mem
  have check : stepBy code env (snapshot i) s = (edge i s).map snapshot := by
    rcases listed with rfl | rfl | rfl <;> cases i <;>
      first | exact share_step | exact launch_step | rfl
  refine ⟨listed, ?_⟩
  rw [check] at h
  cases e : edge i s with
  | none => rw [e] at h; contradiction
  | some j =>
    rw [e] at h
    exact ⟨j, rfl, Option.some.inj h.symm⟩

/-- The modes of the graph's strands: each runs rows, or is the starter
waiting at its join. -/
theorem graph_modes (i : Phase) (st : S) (mem : st ∈ (snapshot i).strands) :
    st.mode = .run ∨ st = waiting := by
  cases i
  all_goals
    simp only [snapshot, initial, Machine.start, Machine.startAt, made, shared, launched, queuedA, queuedH,
      queuedBoth, releasedA, remainingH, lastEnd, dead, consumed, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    first | subst st | rcases mem with rfl | rfl | rfl
  all_goals first | exact .inr rfl | exact .inl rfl

/-- No strand of the graph waits on the host, so the host produces no
outcome, and the inputs name no termination. -/
theorem host_takes_none (i : Phase) (s : StrandId) :
    stepAt code env (snapshot i) (.host s) = none ∧ stepAt code env (snapshot i) .terminate = none := by
  constructor
  · simp only [stepAt]
    split
    · unfold produceStep
      cases h : (snapshot i).strand? s with
      | none => rfl
      | some st =>
        rcases graph_modes i st (mem_of_strand? h) with run | rfl
        · simp [run]
        · rfl
    · rfl
  · simp only [stepAt]
    split <;> rfl

/-- Every step of the graph is a strand's. -/
theorem strand_step {i : Phase} {src : StepSource} {m : M}
    (h : stepAt code env (snapshot i) src = some m) :
    ∃ s, src = .strand s ∧ stepBy code env (snapshot i) s = some m := by
  cases src with
  | strand s => exact ⟨s, rfl, h⟩
  | host s => rw [(host_takes_none i s).1] at h; cases h
  | terminate => rw [(host_takes_none i []).2] at h; cases h

theorem on_graph {m n : M} (path : Reaches code env m n) :
    ∀ i, m = snapshot i → ∃ j, n = snapshot j := by
  induction path with
  | refl => exact fun i e => ⟨i, e⟩
  | step _ _ _ _ h _ ih =>
    rintro i rfl
    obtain ⟨s, rfl, h⟩ := strand_step h
    obtain ⟨j, _, e⟩ := (step_graph h).2
    exact ih j e

theorem committed : stepBy code env dead Y = some consumed := by rfl

/-! ## Isolated executions, with both effect orders open -/

def Alone (s : StrandId) := StepsAlone code env.solo s (fun _ => True)

theorem solo_cases {s : StrandId} {queued released : M}
    (first : stepBy code env.solo launched s = some queued)
    (second : stepBy code env.solo queued s = some released)
    (third : stepBy code env.solo released s = some (outcome released s))
    (fourth : stepBy code env.solo (outcome released s) s = some (returned released s))
    (stop : stepBy code env.solo (returned released s) s = none)
    {m n : M} (path : Alone s m n) :
    m ∈ [launched, queued, released, outcome released s, returned released s] →
    n ∈ [launched, queued, released, outcome released s, returned released s] := by
  unfold Alone at path
  induction path with
  | refl => exact id
  | step _ _ _ _ h _ ih =>
    intro mem
    apply ih
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (Option.some.inj (h.symm.trans first)))
    · exact Or.inr (Or.inr (Or.inl (Option.some.inj (h.symm.trans second))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Option.some.inj (h.symm.trans third)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Option.some.inj (h.symm.trans fourth)))))
    · rw [stop] at h; contradiction

theorem soloX {n : M} (path : Alone X launched n) :
    n ∈ [launched, queuedA, releasedA, outcome releasedA X, returned releasedA X] :=
  solo_cases (s := X) (queued := queuedA) (released := releasedA)
    rfl rfl rfl rfl rfl path List.mem_cons_self

theorem soloY {n : M} (path : Alone Y launched n) :
    n ∈ [launched, queuedH, releasedH, outcome releasedH Y, returned releasedH Y] :=
  solo_cases (s := Y) (queued := queuedH) (released := releasedH)
    rfl rfl rfl rfl rfl path List.mem_cons_self

#print axioms on_graph
#print axioms soloX
#print axioms soloY

/-! ## Launch and comparison candidates -/

theorem toShare : Reaches code env initial shared :=
  .step _ made _ (.strand []) rfl (.step _ shared _ (.strand []) share_step (.refl _))

theorem fromRelease : Reaches code env releasedA dead :=
  .step _ remainingH _ (.strand Y) rfl
    (.step _ lastEnd _ (.strand Y) rfl (.step _ dead _ (.strand Y) rfl (.refl _)))

theorem toDead : Reaches code env launched dead :=
  .step _ queuedA _ (.strand X) rfl (.step _ releasedA _ (.strand X) rfl fromRelease)

theorem birth {m : M} (path : Reaches code env launched m) :
    MemberStart code env m Y yKey launched :=
  ⟨shared, [], toShare, launch_step, path, by change (Y, yKey) ∉ ([] : List (StrandId × MemberKey)); simp,
    List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

theorem soloRelease : Alone Y launched releasedH :=
  StepsAlone.step _ queuedH _ trivial rfl
    (.step _ releasedH _ trivial rfl (.refl _))

theorem only_launch {m start : M} {s : StrandId} {k : MemberKey}
    (h : MemberStart code env m s k start) :
    start = launched ∧ (s, k) ∈ members := by
  obtain ⟨before, u, reach, step, _, fresh, mem, _⟩ := h
  obtain ⟨i, rfl⟩ := on_graph reach .initial rfl
  obtain ⟨ids, j, e, rfl⟩ := step_graph step
  rcases ids with rfl | rfl | rfl <;> cases i <;> cases e
  all_goals first
    | exact ⟨rfl, mem⟩
    | exact False.elim (fresh mem)
    | exact False.elim (List.not_mem_nil mem)

/-- The actual and isolated Y have the same control even when just the
actual queue starts with an object release. -/
theorem beforeControl : MemberControl dead releasedH yDead yReleased :=
  ⟨rfl, rfl, rfl, rfl, (by simp [yReleased, child]), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem afterControl : MemberControl consumed releasedH yClean yReleased :=
  ⟨rfl, rfl, rfl, rfl, (by simp [yReleased, child]), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem candidate :
    MemberStart code env consumed Y yKey launched ∧ Alone Y launched releasedH ∧
    consumed.strand? Y = some yClean ∧ yClean.id = Y ∧
    (∀ o, Y <+: o → consumed.counts o = releasedH.counts o) ∧
    releasedH.strand? Y = some yReleased ∧ MemberControl consumed releasedH yClean yReleased :=
  ⟨birth (toDead.tail (s := .strand Y) committed), soloRelease, rfl, rfl, fun _ _ => rfl, rfl,
    afterControl⟩

theorem no_wait {st : S} {b : MemberSite Point} {ids : List StrandId} {n : M}
    (h : MemberWaiting code env consumed Y yKey st b ids n) : False := by
  have same : st = yClean := Option.some.inj (h.current.symm.trans (by rfl))
  have mode := h.waiting
  rw [same] at mode
  cases mode

theorem only_solo {start n : M} {st t : S} (launch : MemberStart code env consumed Y yKey start)
    (path : Alone Y start n) (actual : consumed.strand? Y = some st)
    (solo : n.strand? Y = some t) (ctl : MemberControl consumed n st t) :
    n = releasedH ∧ t = yReleased := by
  obtain ⟨rfl, _⟩ := only_launch launch
  have stEq : st = yClean := Option.some.inj (actual.symm.trans (by rfl))
  subst st
  have frames := ctl.1
  have queue := ctl.2.2.2.1
  have states := soloY path
  simp only [List.mem_cons, List.not_mem_nil, or_false] at states
  rcases states with rfl | rfl | rfl | rfl | rfl
  · have eq : t = yStart := Option.some.inj (solo.symm.trans (by rfl))
    rw [eq] at frames
    have pts : [Point.host] = [Point.releaseH] := congrArg (List.map Frame.point) frames
    cases pts
  · have eq : t = yQueued := Option.some.inj (solo.symm.trans (by rfl))
    rw [eq] at queue
    change ([] : List Pending) = [.release H Owned.handles] at queue
    cases queue
  · exact ⟨rfl, Option.some.inj (solo.symm.trans (by rfl))⟩
  · have eq : t = child Y .done 3 := Option.some.inj (solo.symm.trans (by rfl))
    rw [eq] at frames
    have pts : [Point.host] = [Point.done] := congrArg (List.map Frame.point) frames
    cases pts
  · have eq : t.frames = [] := by
      have e : t = { id := Y, frames := [], member := true, completed := true, steps := 4 } :=
        Option.some.inj (solo.symm.trans (by rfl))
      rw [e]
    rw [eq] at frames
    cases frames

/-! ## Which places are protected -/

theorem same_root {a b : Store} {p : Place} (acts : a.acts = b.acts)
    (same : a.root? p.root = b.root? p.root) : PlaceAgrees a b p := by
  constructor
  · simp only [Store.placeExists, Store.rootExists, Store.holds, Store.get?, acts, same]
  · intro q covers
    have eq : q.root = p.root := eq_of_beq (Bool.and_eq_true_iff.mp covers).1
    unfold Store.get?
    rw [eq, same]

theorem after_launch {m n : M} (path : Reaches code env m n) :
    ∀ i, m = snapshot i → m.members = members → ∃ j, n = snapshot j ∧ n.members = members := by
  induction path with
  | refl => exact fun i e mem => ⟨i, e, mem⟩
  | step _ _ _ _ h _ ih =>
    rintro i rfl mem
    obtain ⟨s, rfl, h⟩ := strand_step h
    obtain ⟨ids, j, e, rfl⟩ := step_graph h
    apply ih j rfl
    rcases ids with rfl | rfl | rfl <;> cases i <;> cases e <;>
      first | rfl | cases mem

theorem frozen_protected : OutsidePreserves code env launched consumed Y frozen := by
  intro u w src path step _ outside
  obtain ⟨i, rfl, mem⟩ := after_launch path .launched rfl rfl
  obtain ⟨s, rfl, step⟩ := strand_step step
  obtain ⟨ids, j, e, rfl⟩ := step_graph step
  rcases ids with rfl | rfl | rfl <;> cases i <;> cases e
  all_goals first
    | exact same_root rfl rfl
    | exact False.elim (outside ⟨[], by rfl⟩)
    | cases mem

theorem a_unprotected : ¬ OutsidePreserves code env launched dead Y A := by
  intro outside
  have eq := outside queuedA releasedA (.strand X) (.step _ queuedA _ (.strand X) rfl (.refl _)) rfl
    fromRelease (by change ¬ Y <+: X; decide)
  have value : some handle = (none : Option Held) := eq.2 A rfl
  cases value

/-- A strict subpath of A is absent on both sides. A handle has no fields. -/
theorem below_handle (a b : Store) (r : Root) (ha : a.root? r = none)
    (hb : b.root? r = some handle) (i : Nat) (is : Path) : PlaceAgrees a b ⟨r, i :: is⟩ := by
  constructor
  · have absent (s : Store) (h : s.root? r = none ∨ s.root? r = some handle) :
        s.placeExists ⟨r, i :: is⟩ = false := by
      unfold Store.placeExists
      obtain ⟨j, someLast⟩ : ∃ j, (i :: is).getLast? = some j := by
        cases e : (i :: is).getLast? with
        | none => simp at e
        | some j => exact ⟨j, rfl⟩
      simp only [someLast]
      cases hd : (i :: is).dropLast with
      | nil => rcases h with e | e <;> simp [Store.get?, e, handle]
      | cons x xs => rcases h with e | e <;> simp [Store.get?, e, handle, Owned.at?]
    exact (absent a (.inl ha)).trans (absent b (.inr hb)).symm
  · intro q covers
    obtain ⟨root, path⟩ := Bool.and_eq_true_iff.mp covers
    have eq : q.root = r := eq_of_beq root
    have pref : i :: is <+: q.path := List.isPrefixOf_iff_prefix.mp path
    obtain ⟨tail, ht⟩ := pref
    simp [Store.get?, eq, ← ht, ha, hb, handle, Owned.at?]

theorem beforeAgreement (p : Place) (outside : OutsidePreserves code env launched dead Y p) :
    PlaceAgrees dead.store releasedH.store p := by
  by_cases e : p.root = A.root
  · obtain ⟨r, path⟩ := p
    change r = A.root at e
    subst r
    cases path with
    | nil => exact False.elim (a_unprotected outside)
    | cons i is => exact below_handle _ _ _ rfl rfl i is
  · exact same_root rfl (Store.root?_setRoot_ne releasedH.store A.root p.root none e)

theorem selectedBefore (p : Place) (_ : MemberStorage releasedH yReleased p)
    (outside : OutsidePreserves code env launched dead Y p) :
    PlaceAgrees dead.store releasedH.store p := beforeAgreement p outside

theorem beforePosition : MemberPosition code env dead Y yKey yDead launched releasedH :=
  ⟨birth toDead, soloRelease, rfl, rfl, fun _ _ => rfl,
    yReleased, rfl, beforeControl, fun p _ => beforeAgreement p⟩

theorem prospective (p : Place) (need : MemberNeeds code env releasedH Y p) :
    PlaceAgrees dead.store releasedH.store p := by
  have localPlace : ∀ name, PlaceAgrees dead.store releasedH.store (v (Y, 0) name) :=
    fun name => same_root rfl
      (Store.root?_setRoot_ne releasedH.store A.root (v (Y, 0) name).root none
        (by simp [v, Place.binding, A, Y]))
  obtain ⟨t, hs, _, need⟩ := need
  have eq : t = yReleased := Option.some.inj (hs.symm.trans (by rfl))
  subst t
  rcases need with ⟨f, fs, name, frames, rfl⟩ | ⟨next, step, rest⟩
  · change [frame Y .host] = f :: fs at frames
    cases frames
    exact localPlace name
  · have eq : next = outcome releasedH Y := Option.some.inj (step.symm.trans (by rfl))
    subst next
    rcases rest with ⟨e, mem, a, kind, rfl⟩ | ⟨act, name, _, changed⟩
    · change e ∈ [nowEvent Y, access Y .write (R Y)] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · cases kind
      · change EvKind.access { kind := .write, place := R Y } = .access a at kind
        cases kind
        exact localPlace "R"
    · exact False.elim (changed Iff.rfl)

/-- The isolated execution still stores the object's handle in A. -/
theorem stillStored : MemberStorage releasedH yReleased frozen :=
  ⟨A, handle, rfl, List.mem_cons_self⟩

theorem missing : ¬ PlaceAgrees consumed.store releasedH.store frozen := by
  intro same
  have value : (none : Option Held) = some (.owned .unit) := same.2 frozen rfl
  cases value

/-- Quantify over the matching data independently of the storage invariant. -/
theorem mismatch {start n : M} {st t : S}
    (launch : MemberStart code env consumed Y yKey start) (path : Alone Y start n)
    (actual : consumed.strand? Y = some st) (_ : st.id = Y)
    (_ : ∀ o, Y <+: o → consumed.counts o = n.counts o)
    (solo : n.strand? Y = some t) (ctl : MemberControl consumed n st t) :
    ∃ p, MemberStorage n t p ∧ OutsidePreserves code env start consumed Y p ∧
      ¬ PlaceAgrees consumed.store n.store p := by
  obtain ⟨rfl, _⟩ := only_launch launch
  obtain ⟨rfl, rfl⟩ := only_solo launch path actual solo ctl
  exact ⟨frozen, stillStored, frozen_protected, missing⟩

#print axioms candidate
#print axioms mismatch
#print axioms beforePosition
#print axioms prospective

/-! ## Access cover and handle accounting -/

def view : Views Path' := fun _ _ => .run
  [{ accesses := [{ use := .write, place := none }] }, { accesses := [] }]
def den : Denotes Path' := fun _ _ =>
  { place := fun _ _ _ => False, words := fun _ _ _ => False, found := fun _ _ _ _ => False }
def types : CellDomain := fun _ _ => True

/-- The only non-private program access by a member is X consuming A.
Check the trace by index so the final object release needs its actual
preceding end of life. -/
def traceShape (m : M) : Bool :=
  (List.range m.trace.size).all fun i =>
    match m.trace[i]? with
    | none => false
    | some e => match e.kind with
      | .access a => m.objectReleaseAt i || m.members.all fun z =>
          !z.1.isPrefixOf e.origin || ownRootB z.1 a.place.root ||
            (z == (X, xKey) && a.place == A)
      | _ => true

theorem covered {m : M} (mem : m.members = members) (shape : traceShape m = true) :
    CoveredIn view den m := by
  intro i e a s k recorded kind program listed _ pre
  have atIndex := List.all_eq_true.mp shape i
    (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp recorded).1)
  simp only [recorded, kind, program, Bool.false_or] at atIndex
  have atMember := List.all_eq_true.mp atIndex (s, k) listed
  have pref : s.isPrefixOf e.origin = true := List.isPrefixOf_iff_prefix.mpr pre
  simp only [pref, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at atMember
  rcases atMember with own | ⟨pair, place⟩
  · exact .inl own
  · cases pair
    refine .inr ⟨?_, ?_⟩
    · intro z l entry _ _
      rw [mem] at entry
      simp only [members, List.mem_cons, List.not_mem_nil, or_false] at entry
      rw [place]
      rcases entry with eq | eq <;> cases eq <;> intro own <;> cases own
    · have binding : a.place.root.immutableB = false := by rw [place]; rfl
      simp only [binding, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨.write, none, false, false⟩, List.mem_cons_self, rfl, fun _ => rfl, .inl rfl⟩

theorem soloCover {m : M} {s : StrandId} (cover : CoveredIn view den m)
    (i : Nat) (e : Event) (a : Access) (seen : m.trace[i]? = some e)
    (origin : s <+: e.origin) (kind : e.kind = .access a) (program : m.objectReleaseAt i = false) :
    EnclosingCover view den m s a := by
  intro z k mem chosen parent
  apply cover i e a z k seen kind program mem chosen
  obtain ⟨a, rfl⟩ := parent
  obtain ⟨b, eq⟩ := origin
  exact ⟨a ++ b, (List.append_assoc _ _ _).symm.trans eq⟩

theorem sole_object {m : M} {o : ObjId} {ob record : Obj}
    (one : m.objects = [(obj, record)]) (lookup : m.obj? o = some ob) :
    o = obj ∧ ob = record := by
  unfold Machine.obj? at lookup
  obtain ⟨⟨q, v⟩, found, rfl⟩ := Option.map_eq_some_iff.mp lookup
  have id : q = o := by simpa using List.find?_some found
  have member := List.mem_of_find?_eq_some found
  rw [one, List.mem_singleton] at member
  cases member
  exact ⟨id.symm, rfl⟩

theorem counted_one {m : M} {record : Obj} (one : m.objects = [(obj, record)])
    (eq : record.handles = handlesHeld m obj) : HandlesCountedIn m := by
  intro o ob found _
  obtain ⟨rfl, rfl⟩ := sole_object one found
  exact eq

theorem counted (i : Phase) : HandlesCountedIn (snapshot i) := by
  cases i with
  | initial => intro o ob h; cases h
  | made => exact counted_one (record := ⟨.frozen, 1, 0, true, 0⟩) rfl rfl
  | shared | launched | queuedA | queuedH | queuedBoth =>
    exact counted_one (record := ⟨.frozen, 2, 0, true, 0⟩) rfl rfl
  | releasedA | remainingH =>
    exact counted_one (record := ⟨.frozen, 1, 1, true, 0⟩) rfl rfl
  | lastEnd => exact counted_one (record := ⟨.frozen, 0, 2, true, 0⟩) rfl rfl
  | dead | consumed => exact counted_one (record := ⟨.frozen, 0, 2, false, 0⟩) rfl rfl

def storedLive (m : M) : Bool :=
  m.store.roots.all fun h => h.2.handleList.all fun o => (m.obj? o).any Obj.live

theorem live (i : Phase) : ∀ h ∈ (snapshot i).store.roots, ∀ o ∈ h.2.handleList,
    ∃ ob, (snapshot i).obj? o = some ob ∧ ob.live = true := by
  have checked : storedLive (snapshot i) = true := by cases i <;> rfl
  intro h mem o present
  have found := List.all_eq_true.mp (List.all_eq_true.mp checked h mem) o present
  cases e : (snapshot i).obj? o with
  | none => rw [e] at found; contradiction
  | some ob =>
    rw [e] at found
    exact ⟨ob, rfl, found⟩

theorem release_resources {m : M} {p : Place} {record : Obj}
    (one : m.objects = [(obj, record)])
    (root : record.live = true ∨ m.store.root? p.root ≠ none) :
    (∀ w, m.store.get? p = some (.owned w) → (Owned.handles w).Perm w.handles) ∧
    (∀ o ob, m.obj? o = some ob → ob.live = false → p.root = ob.kind.root o →
      m.store.root? p.root ≠ none) := by
  refine ⟨fun _ _ => List.Perm.refl _, ?_⟩
  intro o ob found ended _
  obtain ⟨rfl, rfl⟩ := sole_object one found
  exact root.resolve_left (by simp [ended])

theorem resources (i : Phase) (st : S) (mem : st ∈ (snapshot i).strands)
    (member : st.member = true) : MemberResources (snapshot i) st := by
  refine ⟨live i, ?_⟩
  cases i
  all_goals
    simp only [snapshot, initial, Machine.start, Machine.startAt, made, shared, launched, queuedA, queuedH,
      queuedBoth, releasedA, remainingH, lastEnd, dead, consumed, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    first | subst st; cases member | rcases mem with rfl | rfl | rfl
  all_goals first
    | (change false = true at member; contradiction)
    | exact True.intro
    | exact ⟨rfl, ⟨.frozen, 0, 2, true, 0⟩, Owned.handles, rfl, rfl, rfl, rfl, by
        change some (Held.owned .unit) ≠ none
        simp⟩
    | exact release_resources (p := A) (record := ⟨.frozen, 2, 0, true, 0⟩) rfl (.inl rfl)
    | exact release_resources (p := H) (record := ⟨.frozen, 2, 0, true, 0⟩) rfl (.inl rfl)
    | exact release_resources (p := H) (record := ⟨.frozen, 1, 1, true, 0⟩) rfl (.inl rfl)
    | exact release_resources (p := frozen) (record := ⟨.frozen, 0, 2, false, 0⟩)
        rfl (.inr (by change some (Held.owned .unit) ≠ none; simp))

theorem coverage_before : CoveredIn view den dead := covered rfl rfl
theorem coverage_after : CoveredIn view den consumed := covered rfl rfl

#print axioms coverage_after
#print axioms resources

/-! ## Rows on the actual and isolated paths -/

/-- The scope exit through R is possible only with that reference in
the pre-row store. Keep the lookup for the locality proof. -/
inductive Ready : M → S → Frame Point → Prop where
  | create : Ready initial (parent .create 0) (frame [] .create)
  | share : Ready made (parent .share 1) (frame [] .share)
  | launch : Ready shared (parent .launch 2) (frame [] .launch)
  | x {m : M} : m.store.root? (R X).root = some (.ref A) →
      Ready m xStart (frame X .releaseA)
  | y {m : M} : Ready m yStart (frame Y .releaseH)
  | host {m : M} {s : StrandId} {n : Nat} :
      Ready m (child s .host n) (frame s .host)
  | done {m : M} {s : StrandId} :
      Ready m (child s .done 3) (frame s .done)

def ReadyAt (m : M) (st : S) : Prop :=
  st.mode = .run → st.pending = [] → ∀ f fs, st.frames = f :: fs → Ready m st f

theorem actual_rows (i : Phase) (st : S) (mem : st ∈ (snapshot i).strands) :
    (st.mode = .run ∨ st = waiting) ∧ ReadyAt (snapshot i) st := by
  cases i
  all_goals
    simp only [snapshot, initial, Machine.start, Machine.startAt, made, shared, launched, queuedA, queuedH,
      queuedBoth, releasedA, remainingH, lastEnd, dead, consumed, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    first | subst st | rcases mem with rfl | rfl | rfl
  all_goals
    first
    | exact ⟨.inr rfl, fun mode => nomatch mode⟩
    | refine ⟨.inl rfl, ?_⟩
  all_goals
    intro _ empty f fs frames
    first
    | solve | cases empty
    | cases frames
  all_goals first
    | exact Ready.create
    | exact Ready.share
    | exact Ready.launch
    | exact Ready.x rfl
    | exact Ready.y
    | exact Ready.host
    | exact Ready.done

def RowFacts (m : M) (st : S) (f : Frame Point) (evs : List RowEvent) (ctl : Control Point) :=
  ctl.waits = false ∧ RowSources env m st f evs ctl ∧
  (∀ a ∈ RowEvent.accesses evs, a.shared = true → m.privateWord st.id a.place.root = true) ∧
  (∀ next, ctl ≠ .atomicEnd next) ∧
  ∀ es cells next, ctl = .overlap es cells next →
    m = shared ∧ st = parent .launch 2 ∧ es = entries handle ∧ cells = []

theorem own_local (s : Store) (act : ActId) (name : String) :
    LocalTo [s] act [] (v act name) := by
  intro a n eq
  cases eq
  exact .inl rfl

theorem no_handles {kept : ObjId → Prop} (m : M) (st : S) (f : Frame Point) :
    HandleSources kept m st f [] [] := by
  constructor
  · intro prior a rest h
    simp at h
  · simp

theorem binding_source {kept : ObjId → Prop} (m : M) (st : S) (f : Frame Point) (a : Access)
    (act : ActId) (name : String) (eq : a.place = v act name) :
    HandleSources kept m st f [a] [] := by
  constructor
  · intro prior b rest h
    have mem : b ∈ [a] := by rw [h]; simp
    have same : b = a := List.mem_singleton.mp mem
    rw [same, eq]
    exact True.intro
  · simp

theorem no_word (m : M) (st : S) (a : Access) (clear : a.shared = false) :
    ∀ b ∈ [a], b.shared = true → m.privateWord st.id b.place.root = true := by
  intro b mem yes
  rw [List.mem_singleton.mp mem, clear] at yes
  contradiction

theorem Ready.facts {m : M} {st : S} {f : Frame Point} (ready : Ready m st f)
    {store : Store} {evs : List RowEvent} {ctl : Control Point}
    (h : execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs ctl) :
    RowFacts m st f evs ctl := by
  cases ready with
  | create =>
    change RowResult.ok initial.store [] (.create .frozen Owned.handles .unit A Point.share) =
      .ok store evs ctl at h
    cases h
    refine ⟨rfl, ⟨rfl, rfl, no_handles _ _ _, trivial, ?_⟩, ?_, ?_, ?_⟩
    · intro p hp
      change p ∈ [A] at hp
      rw [List.mem_singleton.mp hp]
      exact own_local _ _ _
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  | share =>
    change execRow {} (Code.rowAt code .share ([], 0)) made.store [] = _ at h
    rw [share_row] at h
    cases h
    refine ⟨rfl, ⟨rfl, rfl, binding_source _ _ _ readA ([], 0) "A" rfl, ?_, ?_⟩,
      no_word _ _ readA rfl, ?_, ?_⟩
    · exact SelectsHandle.selected (p := A) (h := handle) List.mem_cons_self
        (own_local _ _ _) rfl List.mem_cons_self (.inl ⟨([], 0), "A", rfl⟩)
    · intro p hp
      change p ∈ [A, B] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact own_local _ _ _
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  | launch =>
    change execRow {} (Code.rowAt code .launch ([], 0)) shared.store [] = _ at h
    rw [launch_row] at h
    cases h
    refine ⟨rfl, ⟨rfl, rfl, binding_source _ _ _ takeB ([], 0) "B" rfl, trivial, ?_⟩,
      no_word _ _ takeB rfl, ?_, ?_⟩
    · intro p hp
      change p ∈ [B, A, A] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
      rcases hp with rfl | rfl <;> exact own_local _ _ _
    · intro _ h; cases h
    · intro _ _ _ eq; cases eq
      exact ⟨rfl, rfl, rfl, rfl⟩
  | x ref =>
    change RowResult.ok _ [] (.scopeExit [] [(A, Owned.handles)] Point.host) =
      .ok store evs ctl at h
    cases h
    refine ⟨rfl, ⟨rfl, rfl, no_handles _ _ _, trivial, ?_⟩, ?_, ?_, ?_⟩
    · intro p hp
      change p ∈ [A] at hp
      rw [List.mem_singleton.mp hp]
      intro a n _
      exact .inr (.inr ⟨_, List.mem_cons_self, "R", .ref A, ref, A, List.mem_cons_self, rfl⟩)
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  | y =>
    change RowResult.ok _ [] (.scopeExit [] [(H, Owned.handles)] Point.host) =
      .ok store evs ctl at h
    cases h
    refine ⟨rfl, ⟨rfl, rfl, no_handles _ _ _, trivial, ?_⟩, ?_, ?_, ?_⟩
    · intro p hp
      change p ∈ [H] at hp
      rw [List.mem_singleton.mp hp]
      exact own_local _ _ _
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  | @host m s n =>
    change RowResult.ok m.store [] (.host "write" [] false (R s) [] Point.done) = .ok store evs ctl at h
    cases h
    refine ⟨rfl, ⟨rfl, rfl, no_handles _ _ _, trivial, ?_⟩, ?_, ?_, ?_⟩
    · intro p hp
      change p ∈ [R s] at hp
      rw [List.mem_singleton.mp hp]
      exact own_local _ _ _
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  | @done m s =>
    change RowResult.ok m.store [] (.ret [] : Control Point) = .ok store evs ctl at h
    cases h
    refine ⟨rfl, ⟨rfl, rfl, no_handles _ _ _, trivial, ?_⟩, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ _ _ h; cases h

/-- Each row reads the handle it shares, so nothing depends on what a route
keeps. -/
theorem Ready.handles (kept : ObjId → Prop) {m : M} {st : S} {f : Frame Point} (ready : Ready m st f)
    {store : Store} {evs : List RowEvent} {ctl : Control Point}
    (h : execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs ctl) :
    RowHandles kept m st f evs ctl := by
  cases ready with
  | create =>
    change RowResult.ok initial.store [] (.create .frozen Owned.handles .unit A Point.share) =
      .ok store evs ctl at h
    cases h
    exact ⟨no_handles _ _ _, trivial⟩
  | share =>
    change execRow {} (Code.rowAt code .share ([], 0)) made.store [] = _ at h
    rw [share_row] at h
    cases h
    exact ⟨binding_source _ _ _ readA ([], 0) "A" rfl,
      SelectsHandle.selected (p := A) (h := handle) List.mem_cons_self
        (own_local _ _ _) rfl List.mem_cons_self (.inl ⟨([], 0), "A", rfl⟩)⟩
  | launch =>
    change execRow {} (Code.rowAt code .launch ([], 0)) shared.store [] = _ at h
    rw [launch_row] at h
    cases h
    exact ⟨binding_source _ _ _ takeB ([], 0) "B" rfl, trivial⟩
  | x _ =>
    change RowResult.ok _ [] (.scopeExit [] [(A, Owned.handles)] Point.host) =
      .ok store evs ctl at h
    cases h
    exact ⟨no_handles _ _ _, trivial⟩
  | y =>
    change RowResult.ok _ [] (.scopeExit [] [(H, Owned.handles)] Point.host) =
      .ok store evs ctl at h
    cases h
    exact ⟨no_handles _ _ _, trivial⟩
  | @host m s n =>
    change RowResult.ok m.store [] (.host "write" [] false (R s) [] Point.done) = .ok store evs ctl at h
    cases h
    exact ⟨no_handles _ _ _, trivial⟩
  | @done m s =>
    change RowResult.ok m.store [] (.ret [] : Control Point) = .ok store evs ctl at h
    cases h
    exact ⟨no_handles _ _ _, trivial⟩

theorem Ready.names {m : M} {st : S} {f : Frame Point} (ready : Ready m st f)
    {store : Store} {evs : List RowEvent} {ctl : Control Point}
    (h : execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs ctl) :
    execRow st.reach (Code.rowAt code f.point f.act).checkCopyNames m.store [] =
      .ok store evs ctl := by
  rw [← h]
  cases ready with
  | create | x | y | host | done => rfl
  | share =>
    change execRow {} (.read A (fun h => (match h with
      | .owned (.handle o) => Row.finish (.share o B Point.launch)
      | _ => .outside "expected a handle").checkCopyNames)) made.store [] =
        execRow {} (Code.rowAt code .share ([], 0)) made.store []
    rw [share_row, execRow]
    rfl
  | launch =>
    change execRow {} (.consume B (fun h =>
      (Row.finish (.overlap (entries h) [] Point.done)).checkCopyNames)) shared.store [] =
        execRow {} (Code.rowAt code .launch ([], 0)) shared.store []
    rw [launch_row, execRow]
    rfl

theorem no_starts : StartArgsAreValues code := by
  intro pt act r s s' acc entry args dest next walk h
  cases pt with
  | share =>
    change execRow r (.read A (fun
      | .owned (.handle o) => .finish (.share o B Point.launch)
      | _ => .outside "expected a handle")) s [] = _ at h
    rw [execRow] at h
    split at h
    · rename_i value _ _
      split at h <;> cases h
    · cases h
  | launch =>
    change execRow r (.consume B fun h => .finish (.overlap (entries h) [] .done)) s [] = _ at h
    rw [execRow] at h
    split at h <;> cases h
  | create | releaseA | releaseH | host | done => cases h

theorem reachable_row {m : M} {st : S} {f : Frame Point} {fs : List (Frame Point)}
    (reach : Reaches code env initial m) (mem : st ∈ m.strands)
    (run : st.mode = .run) (pending : st.pending = []) (frames : st.frames = f :: fs) :
    Ready m st f := by
  obtain ⟨i, rfl⟩ := on_graph reach .initial rfl
  exact (actual_rows i _ mem).2 run pending f fs frames

theorem modes {m : M} {st : S} (reach : Reaches code env initial m) (mem : st ∈ m.strands) :
    st.mode = .run ∨ st = waiting := by
  obtain ⟨i, rfl⟩ := on_graph reach .initial rfl
  exact (actual_rows i _ mem).1

theorem locality (m : M) : RowsStayLocalIn code env m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n st f fs store evs ctl took mem run pending frames row
    exact ((reachable_row took.1 mem run pending frames).facts row).2.1
  · intro n _ st k dest writes next reach _ _ current mode
    rcases modes reach (mem_of_strand? current) with r | rfl
    · rw [r] at mode; cases mode
    · cases mode
  · intro n st f fs o h seen next p took mem mode
    rcases modes took.1 mem with r | rfl
    · rw [r] at mode; cases mode
    · cases mode
  · intro n st f fs o h seen next b reads pass mem mode
    rcases modes pass.1 mem with r | rfl
    · rw [r] at mode; cases mode
    · cases mode

theorem rowsKept (kept : M → StrandId → ObjId → Prop) (m : M) : RowsKeptBy kept code env m := by
  refine ⟨?_, ?_⟩
  · intro n st f fs store evs ctl took mem run pending frames row
    exact (reachable_row took.1 mem run pending frames).handles _ row
  · intro n st f fs o h seen next b reads took mem mode
    rcases modes took.1 mem with r | rfl
    · rw [r] at mode; cases mode
    · cases mode

theorem sitesFaithful (m : M) : SitesFaithfulIn code pathJudges view den env m := by
  refine ⟨?_, ?_, ?_⟩
  · intro n st f fs store evs es cells next pass mem run pending frames row
    have fact := (reachable_row pass.1 mem run pending frames).facts row
    obtain ⟨_, _, rfl, rfl⟩ := fact.2.2.2.2 es cells next rfl
    refine ⟨rfl, fun i => ?_, ?_⟩
    · change false = decide (i < 0)
      simp
    · intro i cl lookup
      simp at lookup
  · intro n st f fs store evs ctl s k pass mem run pending frames row waits
    have fact := (reachable_row pass.1 mem run pending frames).facts row
    rw [fact.1] at waits
    contradiction
  · intro n pass
    obtain ⟨i, rfl⟩ := on_graph pass.1 .initial rfl
    cases i <;> rfl

theorem cellsLawful (m : M) : CellsLawfulIn code types env m := by
  intro n st f fs store evs es cells next cl pass mem run pending frames row
  have fact := (reachable_row pass.1 mem run pending frames).facts row
  obtain ⟨_, _, _, rfl⟩ := fact.2.2.2.2 es cells next rfl
  simp

/-! ## Obligations on every isolated prefix -/

def SoloFacts (s : StrandId) (m : M) : Prop :=
  (∀ why, stepStrand code env.solo m s ≠ .stop (.stuck why)) ∧
  SoloRow code env m s ∧ CopyNamesApart code m s ∧ CoveredIn view den m ∧
  ∀ (kept : S → ObjId → Prop) st f fs store evs ctl, m.strand? s = some st → st.mode = .run →
    st.pending = [] → st.frames = f :: fs →
    execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs ctl →
    RowHandles (kept st) m st f evs ctl

theorem soloFactsOf {s : StrandId} {m : M} {st : S}
    (current : m.strand? s = some st) (ready : ReadyAt m st)
    (safe : ∀ why, stepStrand code env.solo m s ≠ .stop (.stuck why))
    (cover : CoveredIn view den m) : SoloFacts s m := by
  have id : st.id = s := by
    unfold Machine.strand? at current
    simpa using List.find?_some current
  refine ⟨safe, ?_, ?_, cover, ?_⟩
  · intro t f fs store evs ctl lookup run pending frames row
    have same := Option.some.inj (lookup.symm.trans current)
    subst t
    have facts := (ready run pending f fs frames).facts row
    exact ⟨facts.1, facts.2.1, id ▸ facts.2.2.1, facts.2.2.2.1⟩
  · intro t f fs store evs ctl lookup run pending frames row
    have same := Option.some.inj (lookup.symm.trans current)
    subst t
    exact (ready run pending f fs frames).names row
  · intro kept t f fs store evs ctl lookup run pending frames row
    have same := Option.some.inj (lookup.symm.trans current)
    subst t
    exact (ready run pending f fs frames).handles _ row

theorem defined_of_step {s : StrandId} {m n : M} (step : stepBy code env.solo m s = some n)
    (why : String) : stepStrand code env.solo m s ≠ .stop (.stuck why) := by
  obtain ⟨_, _, raw⟩ := stepBy_next step
  rw [raw]
  simp

theorem finished (s : StrandId) (m : M) (st : S) (current : m.strand? s = some st)
    (done : st.completed = true) (empty : st.frames = []) (running : m.ended = none)
    (cover : CoveredIn view den m) : SoloFacts s m := by
  refine soloFactsOf current ?_ ?_ cover
  · intro _ _ f fs frames
    rw [empty] at frames
    cases frames
  · intro why
    simp [stepStrand, running, current, done]

theorem all_solo {s : StrandId} {k : MemberKey} {n : M} (member : (s, k) ∈ members)
    (path : Alone s launched n) : SoloFacts s n := by
  simp only [members, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with pair | pair
  · cases pair
    have states := soloX path
    simp only [List.mem_cons, List.not_mem_nil, or_false] at states
    rcases states with rfl | rfl | rfl | rfl | rfl
    · exact soloFactsOf (st := xStart) rfl (actual_rows .launched xStart
        (List.mem_cons_of_mem _ List.mem_cons_self)).2 (defined_of_step (n := queuedA) rfl)
        (covered rfl rfl)
    · exact soloFactsOf (st := xQueued) rfl (fun _ h => nomatch h)
        (defined_of_step (n := releasedA) rfl) (covered rfl rfl)
    · exact soloFactsOf (st := xReleased) rfl (fun _ _ _ _ eq => by cases eq; exact Ready.host)
        (defined_of_step (n := outcome releasedA X) rfl) (covered rfl rfl)
    · exact soloFactsOf (st := child X .done 3) rfl (fun _ _ _ _ eq => by cases eq; exact Ready.done)
        (defined_of_step (n := returned releasedA X) rfl) (covered rfl rfl)
    · exact finished X _ { id := X, frames := [], completed := true, member := true, steps := 4 }
        rfl rfl rfl rfl (covered rfl rfl)
  · cases pair
    have states := soloY path
    simp only [List.mem_cons, List.not_mem_nil, or_false] at states
    rcases states with rfl | rfl | rfl | rfl | rfl
    · exact soloFactsOf (st := yStart) rfl (fun _ _ _ _ eq => by cases eq; exact Ready.y)
        (defined_of_step (n := queuedH) rfl) (covered rfl rfl)
    · exact soloFactsOf (st := yQueued) rfl (fun _ h => nomatch h)
        (defined_of_step (n := releasedH) rfl) (covered rfl rfl)
    · exact soloFactsOf (st := yReleased) rfl (fun _ _ _ _ eq => by cases eq; exact Ready.host)
        (defined_of_step (n := outcome releasedH Y) rfl) (covered rfl rfl)
    · exact soloFactsOf (st := child Y .done 3) rfl (fun _ _ _ _ eq => by cases eq; exact Ready.done)
        (defined_of_step (n := returned releasedH Y) rfl) (covered rfl rfl)
    · exact finished Y _ { id := Y, frames := [], completed := true, member := true, steps := 4 }
        rfl rfl rfl rfl (covered rfl rfl)

theorem obligations (m : M) : ObligationsSound code pathJudges view den env m := by
  intro s k start launch _ n path
  obtain ⟨rfl, member⟩ := only_launch launch
  obtain ⟨safe, rows, names, cover, handles⟩ := all_solo member path
  exact ⟨safe, rows, names, soloCover cover, handles _⟩

theorem stored_of {m : M} (checked : storedLive m = true) : StoredHandlesLive m := by
  intro h mem o present
  have found := List.all_eq_true.mp (List.all_eq_true.mp checked h mem) o present
  cases e : m.obj? o with
  | none => rw [e] at found; contradiction
  | some ob =>
    rw [e] at found
    exact ⟨ob, rfl, found⟩

/-- Each isolated machine, through X's release of A and Y's release of
H, keeps the remaining handle in the store and counts it. -/
theorem solo_handles {s : StrandId} {k : MemberKey} {n : M} (member : (s, k) ∈ members)
    (path : Alone s launched n) : StoredHandlesLive n ∧ HandlesCountedIn n := by
  simp only [members, List.mem_cons, List.not_mem_nil, or_false] at member
  have states : n ∈ [launched, queuedA, releasedA, outcome releasedA X, returned releasedA X] ∨
      n ∈ [launched, queuedH, releasedH, outcome releasedH Y, returned releasedH Y] := by
    rcases member with pair | pair <;> cases pair
    · exact .inl (soloX path)
    · exact .inr (soloY path)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at states
  rcases states with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
  all_goals first
    | exact ⟨stored_of rfl, counted_one (record := ⟨.frozen, 2, 0, true, 0⟩) rfl rfl⟩
    | exact ⟨stored_of rfl, counted_one (record := ⟨.frozen, 1, 1, true, 0⟩) rfl rfl⟩

/-! ## The single taken site and the two endpoints -/

theorem site_shape {m : M} {b : MemberSite Point} (launch : b.Occurs code env m) :
    b.cells = [] ∧ b.start = launched := by
  obtain ⟨reach, here, run, pending, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, _⟩ := launch
  have mem := List.mem_of_find?_eq_some here
  have fact := (reachable_row reach mem run pending frames).facts row
  obtain ⟨machine, strand, _, cells⟩ := fact.2.2.2.2 _ _ _ rfl
  rw [machine, strand] at step
  exact ⟨cells, Option.some.inj (step.symm.trans launch_step)⟩

theorem copy_start {b : MemberSite Point} {s : StrandId} {store : Store}
    (cells : b.cells = []) (start : b.CopyStarts types s store) : store = b.start.store := by
  rcases start.1 with eq | ⟨init, eq⟩
  · exact eq
  · rw [cells] at eq
    exact eq

theorem site_facts {m : M} (b : MemberSite Point) (launch : b.Occurs code env m) :
    b.Targets code env view den types ∧ b.Contributions code env types := by
  obtain ⟨cells, start⟩ := site_shape launch
  constructor
  · exact MemberSite.targets_none cells
  · intro s k mem _
    rw [start] at mem
    refine ⟨?_, ⟨.inl rfl, ?_⟩, ?_⟩
    · simp [cells]
    · simp [cells]
    intro a t ca ct u path
    have sa := copy_start cells ca
    have st := copy_start cells ct
    subst a t
    have alone : Alone s launched u := by
      rw [start] at path
      exact path
    have facts := all_solo mem alone
    exact ⟨⟨facts.2.2.1, facts.2.1.endsNoStatement⟩, u, path, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, fun _ _ => rfl,
      by simp [cells], by simp [cells]⟩

/-- No row of the code ends with a self-tail transfer. -/
theorem rows_noTail (pt : Point) (act : ActId) : (Code.rowAt code pt act).NoTail := by
  cases pt <;> first
    | exact rfl
    | trivial
    | (intro h; first | exact rfl | trivial | (dsimp only; split <;> first | exact rfl | trivial))

theorem facts {m : M} (path : Reaches code env launched m) (cover : CoveredIn view den m) :
    MemberFacts code env pathJudges view den types m := by
  refine {
    separation := ?_
    obligations := obligations m
    permitted := fun _ _ _ => rfl
    values := no_starts
    inexhaustible := fun _ _ => rfl
    reached := .step _ made _ (.strand []) rfl (.step _ shared _ (.strand []) share_step
      (.step _ launched _ (.strand []) launch_step path))
    faithful := ⟨cover, ⟨fun _ _ _ _ _ _ _ _ _ word => word.elim, fun _ _ _ _ _ _ word => word.elim⟩,
      sitesFaithful m, locality m, rowsKept _ m, ?_, FirstFrameTailsIn.of_noTail rows_noTail, ?_⟩
    lawful := cellsLawful m
    sites := site_facts
    resources := ?_
    soloHandles := fun _ _ _ launch n path => by
      obtain ⟨rfl, member⟩ := only_launch launch
      exact solo_handles member path
  }
  · intro _ _ _ _ _ _ _ _ _ empty
    cases empty
  · intro n pass
    obtain ⟨i, rfl⟩ := on_graph pass.1 .initial rfl
    exact counted i
  · intro n s took st f fs store evs ctl here run pending frames row
    exact (reachable_row took.1 (List.mem_of_find?_eq_some here) run pending frames).names row
  · intro n pass
    obtain ⟨i, rfl⟩ := on_graph pass.1 .initial rfl
    exact resources i

theorem beforeFacts : MemberFacts code env pathJudges view den types dead :=
  facts toDead coverage_before

theorem afterFacts : MemberFacts code env pathJudges view den types consumed :=
  facts (toDead.tail (s := .strand Y) committed) coverage_after

#print axioms beforeFacts
#print axioms afterFacts
#print axioms selectedBefore
#print axioms no_wait

/-- At the same isolated point the actual consumption has changed only
the root of the object whose life has ended. -/
theorem afterPosition : MemberPosition code env consumed Y yKey yClean launched releasedH := by
  refine ⟨candidate.1, soloRelease, rfl, rfl, fun _ _ => rfl, yReleased, rfl, afterControl, ?_⟩
  intro p kept outside
  have before := beforeAgreement p (fun u w src path step rest =>
    outside u w src path step (rest.tail (s := .strand Y) committed))
  have other : p.root ≠ frozen.root := by
    intro eq
    obtain ⟨r, path⟩ := p
    change r = frozen.root at eq
    subst r
    have stillLive : (consumed.obj? obj).all Obj.live = true := kept.1
    cases stillLive
  have same : PlaceAgrees consumed.store dead.store p :=
    same_root rfl (Store.root?_setRoot_ne dead.store frozen.root p.root none other)
  exact ⟨same.1.trans before.1, fun q h => (same.2 q h).trans (before.2 q h)⟩

#print axioms afterPosition

/-- Only the actual queue starts with a step here: the release of the
frozen root, which the isolated execution never owes. The pending transfer
gives that step and the position after it. -/
theorem deadStep : MemberStepResult code env dead Y
    (MemberAdvance code env dead Y yKey yDead launched releasedH) :=
  memberPendingTransfers Program Point Path' code env pathJudges view den types dead beforeFacts
    Y yKey yDead (List.cons_ne_nil _ _) launched releasedH
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl beforePosition rfl prospective

#print axioms deadStep

/-- Even when the frame has no current selection, a live frozen value
protected throughout the prefix cannot disagree at a position. -/
theorem protectedLive {P C : Type} [Code C P] {c : C} {e : Env}
    {m start n : Machine P} {s : StrandId} {key : MemberKey} {st : Strand P}
    {o : ObjId} {a b : Obj} {path : Path}
    (position : MemberPosition c e m s key st start n)
    (left : m.obj? o = some a) (right : n.obj? o = some b)
    (ha : a.live = true) (hb : b.live = true)
    (outside : OutsidePreserves c e start m s ⟨.frozen o, path⟩)
    (different : ¬ PlaceAgrees m.store n.store ⟨.frozen o, path⟩) : False := by
  obtain ⟨t, _, _, agree⟩ := position.control
  apply different
  refine agree _ ?_ outside
  simp only [MemberRetained, ObjectRetained, left, right]
  exact ⟨ha, hb⟩

#print axioms protectedLive

end Probe.MemberTransfer
