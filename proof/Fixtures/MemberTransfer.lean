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
    | .share => .read A (handleOf fun o => .finish (.share o B .launch))
    | .launch => .consume B fun h => .finish (.overlap (entries h) [] .done)
    | .releaseA => .finish (.scopeExit [] [(A, Owned.handles)] .host)
    | .releaseH => .finish (.scopeExit [] [(H, Owned.handles)] .host)
    | .host => .finish (.hostNow (v act "R") .done)
    | .done => .finish (.ret none)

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
  ⟨s, .access { kind, place := p }, s⟩
def ends (s : StrandId) (p : Place) : Array Event :=
  #[access s .consume p, ⟨s, .handleEnd obj, s⟩]

def initial : M := Machine.start code
def made : M :=
  { store := { acts := [([], 0)], roots := [(A.root, handle), (frozen.root, .owned .unit)] }
    objects := [(obj, { kind := .frozen, handles := 1 })]
    walks := [(obj, Owned.handles)]
    origins := [([], { creations := 1 })]
    strands := [parent .share 1]
    trace := #[⟨[], .create obj, []⟩, access [] .write frozen, access [] .write A] }
def shared : M :=
  { made with
    store := { made.store with roots := (B.root, handle) :: made.store.roots }
    objects := [(obj, { kind := .frozen, handles := 2 })]
    strands := [parent .launch 2]
    trace := made.trace ++ #[access [] .read A, ⟨[], .share obj, []⟩, access [] .write B] }
def refs : List (Root × Held) := [((R Y).root, .ref A), ((R X).root, .ref A)]
def payload : Root × Held := (frozen.root, .owned .unit)
def launched : M :=
  { shared with
    store := { acts := [(Y, 0), (X, 0), ([], 0)]
               roots := (H.root, handle) :: refs ++ [(A.root, handle), payload] }
    origins := [([], { creations := 1, started := 2, sites := 1 })]
    strands := [waiting, xStart, yStart]
    members
    trace := shared.trace ++ #[access [] .consume B,
      ⟨[], .start X, []⟩, ⟨[], .refBind (R X).root [A] none, []⟩,
      ⟨[], .start Y, []⟩, ⟨[], .refBind (R Y).root [A] none, []⟩] }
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
    trace := lastEnd.trace.push ⟨Y, .endOfLife obj false, Y⟩ }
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

def outcome (m : M) (s : StrandId) : M :=
  { (m.setCounts s { hostCalls := 1 }).setStrand (child s .done 3) with
    store := m.store.setRoot (R s).root (some (.owned .unit))
    hostDone := 1
    trace := m.trace ++ #[⟨s, .hostNow [], s⟩, access s .write (R s)] }
def returned (m : M) (s : StrandId) : M :=
  (outcome m s).setStrand { id := s, frames := [], member := true, completed := true, steps := 4 }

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
  have id : st.id = s := eq_of_beq (List.find?_some present)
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
    rcases listed with rfl | rfl | rfl <;> cases i <;> rfl
  refine ⟨listed, ?_⟩
  rw [check] at h
  cases e : edge i s with
  | none => rw [e] at h; contradiction
  | some j =>
    rw [e] at h
    exact ⟨j, rfl, Option.some.inj h.symm⟩

theorem on_graph {m n : M} (path : Reaches code env m n) :
    ∀ i, m = snapshot i → ∃ j, n = snapshot j := by
  induction path with
  | refl => exact fun i e => ⟨i, e⟩
  | step _ _ _ _ h _ ih =>
    rintro i rfl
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

end Probe.MemberTransfer
