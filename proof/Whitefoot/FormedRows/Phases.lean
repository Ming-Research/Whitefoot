module

public import Whitefoot.FormedRows.Listed
public import Whitefoot.DescribeProof.Formed.Targets

/-! # What the phase of an arriving point promises

At phase 3 the statement can be either the update of a counted loop or
the release of results of a call. Phase 15 releases a single result.
Both releases look up the call in the statement after any part move.
-/

@[expose] public section


namespace Kernel.FormedRows

open DescribeProof.Formed (resume_step prodAt)

def effective (pi : PosInfo) : Tree :=
  ((partMove? pi.scope pi.stmt).map (·.stmt)).getD pi.stmt

def firstExpr (s : Tree) : Option Tree := s.kids.head?.map fun c => .node "expr" [c]

structure Phase (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (ph : Nat) : Prop where
  bound : ∀ pi, posInfo f pos = some pi → InBounds pi.stmt ph
  discard : ph = 3 → ∀ pi, posInfo f pos = some pi → pi.stmt.prod = "expr_stmt" →
    ((firstExpr (effective pi)).bind (callOf prm src)).isSome = true
  release : ph = 15 → ∀ pi, posInfo f pos = some pi → pi.stmt.prod = "expr_stmt" →
    ((firstExpr (effective pi)).bind (objectOf prm src)).isSome = true ∨
    ((firstExpr (effective pi)).bind (instanceOf? prm src f.name none)).isSome = true
  guard : ph = guardCallPhase ∨ ph = guardTestPhase → ∀ pi, posInfo f pos = some pi → pi.stmt.prod = "atomic_stmt" →
    (guardCall? prm src f.name pi.stmt).isSome = true

def Next (prm : RowParams) (src : Source) (f : SourceFn) (q : SourcePt) :=
  q.fn = f.name ∧ q.caller = none ∧ Phase prm src f q.pos q.phase

variable {prm : RowParams} {src : Source} {f : SourceFn} {p : SPos} {ph : Nat}
  {a : Arrival} {target : Option Arrival} {act : ActId} {tail : Prop}

theorem Phase.low (small : ph < 20 := by exact of_decide_eq_true rfl) (three : ph ≠ 3 := by exact of_decide_eq_true rfl)
    (fifteen : ph ≠ 15 := by exact of_decide_eq_true rfl) (two : ph ≠ 2 := by exact of_decide_eq_true rfl) :
    Phase prm src f p ph :=
  ⟨fun _ _ _ ge => (Nat.not_le_of_lt small ge).elim, fun eq => (three eq).elim,
    fun eq => (fifteen eq).elim, fun eq => (eq.elim two three).elim⟩

theorem prod_info {pi : PosInfo} (info : posInfo f p = some pi) :
    prodAt f.body p = some pi.stmt.prod := by
  obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.mp info
  unfold prodAt
  rw [found]
  rfl

/-- The header and the update of a counted loop. -/
theorem Phase.counting (kind : prodAt f.body p = some "for_stmt") (at_ : ph = 2 ∨ ph = 3) :
    Phase prm src f p ph := by
  refine ⟨fun _ _ _ (ge : 20 ≤ ph) => by omega, fun _ _ info expr => ?_, fun eq => by omega,
    fun _ _ info atomic => ?_⟩
  · rw [prod_info info, expr] at kind
    contradiction
  · rw [prod_info info, atomic] at kind
    contradiction

theorem Phase.counted (kind : prodAt f.body p = some "for_stmt") : Phase prm src f p 3 :=
  Phase.counting kind (.inr rfl)

/-- The call of an atomic statement's guard and its test. -/
theorem Phase.guarded {pi : PosInfo} (info : posInfo f p = some pi) (atomic : pi.stmt.prod = "atomic_stmt")
    (call : (guardCall? prm src f.name pi.stmt).isSome = true) (at_ : ph = 2 ∨ ph = 3) : Phase prm src f p ph := by
  refine ⟨fun _ _ _ (ge : 20 ≤ ph) => by omega, fun _ _ found expr => ?_, fun eq => by omega,
    fun _ _ found _ => ?_⟩
  · rw [info] at found
    cases found
    rw [atomic] at expr
    exact absurd expr (by decide)
  · rw [info] at found
    cases found
    exact call

theorem Phase.leaving {k : Nat} (kind : prodAt f.body p ≠ some "return_stmt") :
    Phase prm src f p (leavePhase k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pi info ret
    exact (kind ((prod_info info).trans (congrArg some ret))).elim
  · unfold leavePhase
    intro eq
    omega
  · unfold leavePhase
    intro eq
    omega
  · intro eq
    have eq : 20 + k = 2 ∨ 20 + k = 3 := eq
    omega

theorem Phase.listed (lo : 17 ≤ ph) {pi : PosInfo} (info : posInfo f p = some pi)
    (bound : InBounds pi.stmt ph) : Phase prm src f p ph := by
  refine ⟨?_, fun eq => by omega, fun eq => by omega, fun (eq : ph = 2 ∨ ph = 3) => by omega⟩
  intro other found
  rw [info] at found
  cases found
  exact bound

def Arrivals (prm : RowParams) (src : Source) (f : SourceFn) (target : Option Arrival) :=
  ∀ a, target = some a → Phase prm src f a.1.1 a.1.2

theorem resumed {fuel : Nat} {here : Bool} {b : SPos} {i : Nat} :
    Arrivals prm src f (resumeCore f.body fuel here b i) := by
  induction fuel generalizing here b i with
  | zero => intro a h; cases h
  | succ fuel ih =>
    intro a h
    cases block : blockAt f.body b with
    | none => rw [resumeCore] at h; simp [block] at h
    | some ss =>
      rcases resume_step block h with ⟨_, _, ph⟩ | ⟨_, _, _, rest⟩
      · rcases ph with eq | eq <;> rw [eq] <;> exact Phase.low
      rcases rest with ⟨_, eq⟩ | ⟨_, _, r, inner, eq⟩ | ⟨kind, eq⟩ | ⟨_, eq⟩ | ⟨_, r, inner, eq⟩
      · rw [eq]; exact Phase.low
      · rw [← eq]; exact ih r inner
      · rw [eq]; exact Phase.counted kind
      · rw [eq]; exact Phase.low
      · rw [← eq]; exact ih r inner

theorem following_ok : Arrivals prm src f (followingWith f.body p) := resumed

theorem enter_ok {k : Nat} : Arrivals prm src f (enterWith f.body p k) := resumed

theorem join_ok {ss : List Tree} {key : Option Nat} :
    Arrivals prm src f (joinTarget f.body p ss key) := resumed

theorem Arrivals.test {s : Tree} {k : Nat} (h : Arrivals prm src f target) :
    Arrivals prm src f (testEdge f.body p s target k) := by
  unfold testEdge
  split
  · exact enter_ok
  · exact h

theorem Arrivals.continuation {info : PosLookup} (h : Arrivals prm src f target) :
    Arrivals prm src f (target.map (stmtContinuation info f p)) := by
  intro q found
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp found
  unfold stmtContinuation
  split
  · exact h _ hr
  · exact Phase.low

theorem Phase.completion (h : Phase prm src f a.1.1 a.1.2) :
    Phase prm src f (throughCompletion f.body p ph a).1.1 (throughCompletion f.body p ph a).1.2 := by
  unfold throughCompletion
  split
  · exact Phase.low
  · exact h

theorem Arrivals.choose {info : PosLookup} {established : List String} {s : Tree} {k : Nat}
    (h : Arrivals prm src f target) (kind : prodAt f.body p ≠ some "return_stmt") :
    Arrivals prm src f (testTarget info f p ph established s k target) := by
  intro q found
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp found
  dsimp only
  split
  · exact Phase.completion (a := r) (h _ hr)
  · exact Phase.leaving kind

theorem edge_ends {info : PosLookup} {established own : List String}
    {first : List (Place × (Owned → List ObjId))} (h : Arrivals prm src f target) :
    Flows src tail (Next prm src f)
      (edge (fun q _ => q) prm info f act p ph established target first own) := by
  unfold edge
  split
  · exact .outside _ (by decide +kernel)
  · next q phase passed found =>
    obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp found
    have step := Phase.completion (p := p) (ph := ph) (a := r) (h _ hr)
    rw [eq] at step
    dsimp only
    split <;> exact .finish _ ⟨rfl, rfl, step⟩

end Kernel.FormedRows

namespace Kernel.FormedRows

open DescribeProof.Formed (prodAt)

variable {prm : RowParams} {src : Source} {act : ActId} {f : SourceFn} {pos : SPos} {ph : Nat}
  {pi : PosInfo} {tail : Prop} {info : PosLookup} {target : Option Arrival}

abbrev StatementFlows (prm : RowParams) (src : Source) (f : SourceFn) (tail : Prop)
    (info : PosLookup) (pos : SPos) (ph : Nat) (act : ActId) (pi : PosInfo) :=
  Flows src tail (Next prm src f)
    (stmtRow (fun q _ => q) prm src info {fn := f.name, pos := pos, phase := ph} act f pi)

theorem choose_ends {s : Tree} {k : Nat} {established : List String} {q : Arrival}
    (arrival : Arrivals prm src f target) (kind : prodAt f.body pos ≠ some "return_stmt")
    (found : testTarget info f pos ph established s k (testEdge f.body pos s target k) = some q) :
    Flows src tail (Next prm src f)
      (.finish (.goto { fn := f.name, pos := q.1.1, phase := q.1.2 })) :=
  .finish _ ⟨rfl, rfl, arrival.test.choose kind q found⟩

end Kernel.FormedRows
