import Whitefoot.CallProof.MemberWrites

/-! # The first call below an overlapped member [PAR-1, EFF-2] -/

namespace Kernel.CallProof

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

/-- A resolved contribution at the initial frame of this member. -/
def FrameContributions (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p j : Nat)
    (g : Frame SourcePt) (y : StrandId) (index : Nat) : Prop :=
  ∀ q s z fr fn i f b, j < q → q < p → RunningFrame c env (ms q) s z fr →
    fr.act = (y, 0) → AtNode prog r fr.point fn i f b →
    ∀ X ∈ nodeContributes prog b i, ∀ arg, X.path.root = .refParam arg →
      ∀ whole, (r.states fn i).resolve X.path = some whole →
        ContributionAt prog r view ms j q g fr index fn i b X arg whole

/-- Regardless of the depth of the actor or whether any callee is still
live, the initial call gives the mode of this physical access. -/
theorem MemberInputs.listed_child (I : MemberInputs c env r J view ms p)
    (F : Reading prog c r env ms p t n s x a)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (calls : CallNodes prog c env r ms p y)
    (readings : FrameContributions prog c env r view ms p j g y k.index)
    (from_ : BegunFrom c env ms p (y, 0) x) (other : x ≠ (y, 0))
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (fresh : FreshIn ms j t n y a) (jt : j < t) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a := by
  obtain ⟨q, s', z, fr, child, first, begins, lt, below⟩ := (first_child from_).resolve_left other
  have R := F.all
  obtain ⟨fn, i, f, b, at_, _⟩ := beginner R.run R.laid R.paths begins lt
  obtain ⟨site, node⟩ := Option.ne_none_iff_exists'.mp (calls q s' z fr child fn i f b lt begins first at_)
  obtain ⟨gn, h, gf, gb, at', full⟩ := F.child_node L passed fresh first begins lt below at_ node
  have qp := Nat.le_of_lt lt
  have jq : j < q := begun_later R.run L.begins.begins L.begins.lt .self qp
    (first ▸ running_allocated begins.running)
  exact I.listed_initial R L passed (F.member_clean L from_ passed fresh jt).1 qp begins.running first
    at' full (readings q s' z fr gn h gf gb jq lt begins.running first at')

omit [TypeSys T] [ContractReads K] in
theorem FullNode.recalled {m : Machine SourcePt} {fn : String} {i : Nat} {b : BodyView T}
    {w : Bool} {d : Place} (full : FullNode prog r m fr m.store fn i b w d) :
    FullNode prog r m fr (m.store.recall m.store fr.act) fn i b w d := by
  obtain ⟨bound, X, mem, root, mode, cuts, l, hl, sel, selected, hits⟩ := full
  exact ⟨bound, X, mem, root, mode, covers_same (fun R => (recall_self R).symm) cuts,
    l, hl, sel, (select_same (fun R => recall_self R) fr.act _ l.duringCall).trans selected, hits⟩

/-- A result can be located at the turn of the call, without an
outside-write hypothesis or a surviving child frame. -/
theorem RowPremises.child_destination (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (first : fr.act = (y, 0))
    (begins : BeginsAt c env (ms q) s' z fr (ms (q + 1)) child) (lt : q < p)
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r fr.point fn i f b) (qt : q ≤ t)
    {d : Place} (passed : PassedTo c env r ms p (y, 0) t d)
    (result : InResult (ms (q + 1)) child d) (w : Bool) :
    FullNode prog r (ms q) fr ((ms q).store.recall (ms q).store fr.act) fn i b w d := by
  obtain ⟨_, res, cov⟩ := result
  rcases result_named R.run lt begins res with ⟨ctl, row, dest, mem, rfl⟩ | ⟨dest, mem, rfl⟩
  · refine (R.node_written_at lt qt row at_ mem cov (first.symm ▸ passed) w
      (Nat.le_refl q) (running_has row.1) ?_).recalled
    rintro ⟨u, m, _, _, _, after, pre, _⟩
    unfold Precedes at pre
    omega
  · have qp := Nat.le_of_lt lt
    have jq : j < q := begun_later R.run L.begins.begins L.begins.lt .self qp
      (first ▸ running_allocated begins.running)
    obtain ⟨hy, hh⟩ := running_mem begins.running
    have start : BeginsAt c env (ms j) st.id st g (ms (j + 1)) fr.act :=
      first.symm ▸ L.begins.begins
    have named := (kept R.run q qp z hy).dests fr hh dest mem j st.id st g jq start
    rw [first] at named
    exact (L.noResult R.run ⟨_, named, cov⟩).elim

end Kernel.CallProof
