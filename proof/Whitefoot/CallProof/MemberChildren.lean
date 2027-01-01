module

public import Whitefoot.CallProof.MemberWrites

/-! # The first call below an overlapped member [PAR-1, EFF-2] -/

@[expose] public section


namespace Kernel.CallProof

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

open Joins RowComparison StrandLocal

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j q : Nat} {st z : Strand SourcePt} {g fr : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s s' : StrandId} {k : MemberKey} {a : Access} {x child : ActId}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem first_child {A : ActId} (from_ : BegunFrom c env ms p A x) :
    x = A ∨ ∃ q s z, ∃ fr : Frame SourcePt, ∃ child, fr.act = A ∧
      BeginsAt c env (ms q) s z fr (ms (q + 1)) child ∧
      q < p ∧ BegunFrom c env ms p child x := by
  induction from_ with
  | self => exact .inl rfl
  | step _ begins lt ih =>
    right
    rcases ih with eq | ⟨q, s, z, fr, child, eq, start, early, under⟩
    · exact ⟨_, _, _, _, _, eq, begins, lt, .self⟩
    · exact ⟨q, s, z, fr, child, eq, start, early, .step under begins lt⟩

/-- Restrict the reading of call nodes to this one initial activation.
Its callees may themselves launch iterations or other statements. -/
def CallNodes (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (ms : Nat → Machine SourcePt) (p : Nat) (y : StrandId) : Prop :=
  ∀ q s z fr child fn i f b, q < p → BeginsAt c env (ms q) s z fr (ms (q + 1)) child →
    fr.act = (y, 0) → AtNode prog r fr.point fn i f b → (b.node i).callSite? ≠ none

/-- Recover the mode only through the first child on the actor's
ancestry. Direct operands have no such child. -/
def FrameContributions (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p j : Nat)
    (g : Frame SourcePt) (y : StrandId) (index t : Nat) (x : ActId) (a : Access) : Prop :=
  x ≠ (y, 0) → ∀ q s z fr child fn i f b, j < q → q < t →
    BeginsAt c env (ms q) s z fr (ms (q + 1)) child → BegunFrom c env ms p child x →
    fr.act = (y, 0) → AtNode prog r fr.point fn i f b →
    FullNode prog r (ms q) fr (ms (j + 1)).store fn i b a.writes a.place →
    InitialReadings prog r view ms j q g fr index fn i b a

/-- Regardless of the depth of the actor or whether any callee is still
live, the initial call gives the mode of this physical access. -/
theorem MemberInputs.listed_child (I : MemberInputs c env r J view ms p)
    (F : Reading prog c r env ms p t n s x a)
    (ordinary : (¬ PassedHandBack c r env ms t n s x a) ∧
      ¬ InstalledLayer c r env ms j st g (y, 0) t n s x a)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (calls : CallNodes prog c env r ms p y)
    (readings : FrameContributions prog c env r view ms p j g y k.index t x a)
    (from_ : BegunFrom c env ms p (y, 0) x) (other : x ≠ (y, 0))
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (fresh : FreshIn ms j t n y a) (jt : j < t) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a := by
  obtain ⟨q, s', z, fr, child, first, begins, lt, below⟩ := (first_child from_).resolve_left other
  have R := F.all
  obtain ⟨fn, i, f, b, at_, _⟩ := beginner R.run R.laid R.paths begins lt
  obtain ⟨site, node⟩ := Option.ne_none_iff_exists'.mp (calls q s' z fr child fn i f b lt begins first at_)
  obtain ⟨gn, h, gf, gb, at', full⟩ := F.child_node ordinary L passed fresh first begins lt below at_ node
  have qp := Nat.le_of_lt lt
  have jq : j < q := begun_later R.run L.begins.begins L.begins.lt .self qp
    (first ▸ running_allocated begins.running)
  obtain ⟨_, look, act⟩ := F.made.actor
  have qt : q < t := begun_later R.run begins lt below (Nat.le_of_lt F.lt)
    (actor_allocated (R.run.started (Nat.le_of_lt F.lt)) (List.mem_of_find?_eq_some look) act)
  exact I.listed_initial R L passed (F.member_clean ordinary L from_ passed fresh jt).1 qp begins.running first
    at' full (readings other q s' z fr child gn h gf gb jq qt begins below first at' full)

omit [TypeSys T] [ContractReads K] in
theorem FullNode.recalled {m : Machine SourcePt} {fn : String} {i : Nat} {b : BodyView T}
    {w : Bool} {d : Place} (full : FullNode prog r m fr m.store fn i b w d) :
    FullNode prog r m fr (m.store.recall m.store fr.act) fn i b w d := by
  obtain ⟨bound, X, mem, root, mode, cuts, l, hl, sel, selected, hits⟩ := full
  exact ⟨bound, X, mem, root, mode, covers_same (fun R => (recall_self R).symm) cuts,
    l, hl, sel, (select_same (fun R => recall_self R) fr.act _ l.duringCall).trans selected, hits⟩

end Kernel.CallProof
