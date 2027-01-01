import Fixtures.PathChecks
import Fixtures.SecondCaseLowered
import Fixtures.SecondCaseRules

/-!
# The edges one execution of the second program takes

A `Trail` is where one activation of the lowered program stands in the source's
symbolic code. `moveTrails` takes the edges between two machines: the lowered
row may pass several source points, and the calls and the returns come from the
machines. Each edge is checked by itself (`Fixtures/PathChecks.lean`), against
the store of the machine it reaches; nothing here asks whether a state covers
an arrival or whether an answer is true. `moveTrails_good` says that each trail
is then a path of such edges.

A returning row stands after the exit of its scopes, and `secondCasePointOf`
gives it the point before the exit. A trail waits there.
-/

namespace SecondCaseRuns.LoweredWalk

open Kernel OwnFixture StateProof PathInstances

abbrev T := secondCaseStateSetting

/-- An activation's place in the source, with the store and the history it was
entered at. -/
structure Trail where
  fn : Nat
  body : Body String
  act : ActId
  store : Store
  history : ValidityDigest
  stand : Stand T
  wit : Wit

/-- The trail is a path of edges from the activation's entry. -/
structure Trail.Good (t : Trail) : Prop where
  body : secondCaseProg[t.fn]? = some t.body
  stands : Stands secondCaseSym secondCaseDerives t.body.row t.act (entryArrival t.act t.store t.history) t.stand

/-- The points of the code from one point to another, a loop's back edge taken
where the first is its source. -/
def route (from_ : SPt) : Nat → SPt → List SPt
  | 0, _ => []
  | n + 1, q =>
    if q = from_ then [] else
      match SymCode.into secondCaseSym q with
      | .step p _ | .continuation p .. => route from_ n p ++ [q]
      | .header e .. =>
        if (SymCode.nextInputs secondCaseSym q).any fun x => decide (x.1 = from_) then [q] else route from_ n e ++ [q]
      | _ => [q]

/-- What the consumption of a place leaves valid [REF-2]. -/
def consumedAt (p : Place) (d : ValidityDigest) : ValidityDigest :=
  d.filterMap (ValidityDigest.leave (ValidityDigest.ends (.consume p)))

/-- The acts of an edge leave the history the machine it reaches has. A release
of several roots consumes one after another, and each leaves what it does not
end. -/
def historyAt {P : Type} (m : Machine P) : StatementInstances.HistoryOf T := fun act p _ before =>
  match act, p with
  | .write _ _ .consumed _, some p => consumedAt p before
  | _, _ => ValidityDigest.ofTrace m.trace

/-- The result of a call its row makes in place, which the edge's values hold. -/
def inPlaceResult (later : SValuation) (info : CallInfo T) : Option Owned :=
  match later.own info.result with
  | some (.owned w) => some w
  | _ => none

/-- One edge, at the machine `m` it reaches, with what a call there returned. -/
def edgeTo {P : Type} (later : SValuation) (body : Body String) (act : ActId) (m : Machine P) (result : Option Owned) (z : Stand T)
    (q : SPt) : Option (Stand T) :=
  match SymCode.into secondCaseSym q with
  | .step .. => stepTo (historyAt m) later secondCaseSym secondCaseDerives body act z q
  | .header .. =>
    if z.visit.any fun x => decide (x.1 = q) then
      repeatTo (historyAt m) later secondCaseSym secondCaseDerives body act z q
    else enterTo (historyAt m) later secondCaseSym secondCaseDerives body act z q
  | .continuation _ _ info _ => (result.orElse fun _ => inPlaceResult later info).bind fun w =>
    returnTo (historyAt m) later secondCaseSym secondCaseDerives body act z q m.store w
  | _ => none

def edgesTo {P : Type} (later : SValuation) (body : Body String) (act : ActId) (m : Machine P) (result : Option Owned) :
    List SPt → Stand T → Option (Stand T)
  | [], z => some z
  | q :: qs, z => (edgeTo later body act m result z q).bind (edgesTo later body act m result qs)

/-- The edges to each of the source's points in turn, each with the values of
the versions it makes. -/
def pointsTo {P : Type} (m : Machine P) (a : A) (body : Body String) (act : ActId) (result : Option Owned) :
    List SourcePt → Stand T × Wit → Option (Stand T × Wit)
  | [], x => some x
  | q :: qs, x =>
    (edgeWitness a act result x.2 q).bind fun w =>
      (edgesTo (witnessValuation secondCaseSource a act q w) body act m result
        (route x.1.point 8 (SPt.of q)) x.1).bind fun z => pointsTo m a body act result qs (z, w)

/-- A function's entry in the source's symbolic code. -/
def entryOf (fn : String) : SPt := { fn, pos := [], tag := "entry" }

/-- The trail of an activation `act` of the body `fn` that has just been entered. -/
def newTrail {P : Type} (m : Machine P) (a : A) (act : ActId) (fn : Nat) (pt : SourcePt) : Option Trail :=
  let later := witnessValuation secondCaseSource a act pt { last := pt }
  let history := ValidityDigest.ofTrace m.trace
  (secondCaseProg[fn]?).bind fun body =>
    (entryTo later secondCaseSym secondCaseDerives act (entryOf pt.fn) m.store history).bind fun z =>
      (edgesTo later body act m none (route z.point 8 (SPt.of pt)) z).bind fun z =>
        (readsTo secondCaseSym secondCaseDerives z m.store history).map fun z =>
          { fn, body, act, store := m.store, history, stand := z, wit := { last := pt } }

/-- The trail of an activation at the next machine it runs in, with what a call
on the way there returned. -/
def moveTrail {P : Type} (m : Machine P) (a : A) (result : Option Owned) (pt : SourcePt) (t : Trail) : Option Trail :=
  (pointsTo m a t.body t.act result (if t.wit.last == pt then [] else sourcePath t.wit.last pt)
    (t.stand, t.wit)).bind fun x =>
      (readsTo secondCaseSym secondCaseDerives x.1 m.store (ValidityDigest.ofTrace m.trace)).map fun z =>
        { t with stand := z, wit := x.2 }

/-- Whether the node returns: its scopes have ended. -/
def returns (p : Pt) : Bool :=
  ((secondCaseProg[p.1]?).bind (·.nodes[p.2]?)).any fun n =>
    match n.evs with
    | [.ret ..] => true
    | _ => false

/-- The trail of the running frame `f` at `m`, from the trails before it. -/
def trailOf (prev m : M) (records : ArrivalState Pt) (old : List Trail) (id : StrandId) (f : F) : Option Trail :=
  (reading.readAt records id f m).bind fun a => (secondCasePointOf f.point).bind fun pt =>
    match old.find? fun t => decide (t.act = f.act) with
    | none => newTrail m a f.act f.point.1 (sourcePoint pt)
    | some t => moveTrail m a (resultAt prev id) (sourcePoint pt) t

/-- The trails at `m`, from those at the machine before it. -/
def moveTrails (prev m : M) (records : ArrivalState Pt) :
    List (StrandId × F) → List Trail → Option (List Trail)
  | [], ts => some ts
  | (id, f) :: fs, ts =>
    if returns f.point then moveTrails prev m records fs ts else
      (trailOf prev m records ts id f).bind fun t =>
        moveTrails prev m records fs (t :: ts.filter fun t' => !decide (t'.act = f.act))

/-! ## The trails are paths of edges -/

section Sound
variable {P : Type} {later : SValuation} {body : Body String} {act : ActId} {m : Machine P} {result : Option Owned}
  {base : ArrivalAt T}

theorem edgeTo_sound {z y : Stand T} {q : SPt} (at_ : Stands secondCaseSym secondCaseDerives body.row act base z)
    (h : edgeTo later body act m result z q = some y) :
    Stands secondCaseSym secondCaseDerives body.row act base y := by
  unfold edgeTo at h
  split at h
  · exact stepTo_sound (fun _ => rfl) secondCaseRules secondCaseCounters at_ h
  · split at h
    · exact repeatTo_sound (fun _ => rfl) secondCaseRules secondCaseCounters at_ h
    · exact enterTo_sound (fun _ => rfl) secondCaseRules secondCaseCounters at_ h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    exact returnTo_sound (fun _ => rfl) secondCaseRules at_ h
  · cases h

theorem edgesTo_sound : ∀ {qs : List SPt} {z y : Stand T},
    Stands secondCaseSym secondCaseDerives body.row act base z → edgesTo later body act m result qs z = some y →
      Stands secondCaseSym secondCaseDerives body.row act base y
  | [], _, _, at_, h => by
    cases h
    exact at_
  | _ :: _, _, _, at_, h => by
    obtain ⟨_, one, rest⟩ := Option.bind_eq_some_iff.1 h
    exact edgesTo_sound (edgeTo_sound at_ one) rest

theorem pointsTo_sound {a : A} : ∀ {qs : List SourcePt} {x y : Stand T × Wit},
    Stands secondCaseSym secondCaseDerives body.row act base x.1 → pointsTo m a body act result qs x = some y →
      Stands secondCaseSym secondCaseDerives body.row act base y.1
  | [], _, _, at_, h => by
    cases h
    exact at_
  | _ :: _, _, _, at_, h => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, one, rest⟩ := Option.bind_eq_some_iff.1 h
    exact pointsTo_sound (edgesTo_sound at_ one) rest

theorem newTrail_good {a : A} {fn : Nat} {pt : SourcePt} {t : Trail} (h : newTrail m a act fn pt = some t) : t.Good := by
  unfold newTrail at h
  dsimp only at h
  obtain ⟨body, found, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z, entered, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, edges, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, read, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨found, readsTo_sound (fun _ => rfl) secondCaseRules
    (edgesTo_sound (entryTo_sound (fun _ => rfl) secondCaseRules entered) edges) read⟩

theorem moveTrail_good {a : A} {pt : SourcePt} {t u : Trail} (good : t.Good)
    (h : moveTrail m a result pt t = some u) : u.Good := by
  obtain ⟨x, points, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, read, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨good.body, readsTo_sound (fun _ => rfl) secondCaseRules
    (pointsTo_sound good.stands points) read⟩

theorem trailOf_good {prev m : M} {records : ArrivalState Pt} {old : List Trail} {id : StrandId} {f : F} {t : Trail}
    (good : ∀ t ∈ old, t.Good) (h : trailOf prev m records old id f = some t) : t.Good := by
  obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨pt, _, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · exact newTrail_good h
  · rename_i t' found
    exact moveTrail_good (good t' (List.mem_of_find?_eq_some found)) h

theorem moveTrails_good {prev m : M} {records : ArrivalState Pt} : ∀ {fs : List (StrandId × F)} {old new : List Trail},
    (∀ t ∈ old, t.Good) → moveTrails prev m records fs old = some new → ∀ t ∈ new, t.Good
  | [], _, _, good, h => by
    cases h
    exact good
  | (id, f) :: fs, old, new, good, h => by
    rw [moveTrails] at h
    split at h
    · exact moveTrails_good good h
    · obtain ⟨t, one, rest⟩ := Option.bind_eq_some_iff.1 h
      refine moveTrails_good (fun u mem => ?_) rest
      rcases List.mem_cons.1 mem with rfl | mem
      · exact trailOf_good good one
      · exact good u (List.mem_filter.1 mem).1

end Sound
end SecondCaseRuns.LoweredWalk
