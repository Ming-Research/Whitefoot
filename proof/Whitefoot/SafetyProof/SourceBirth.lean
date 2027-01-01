module

public import Whitefoot.SafetyProof.MemberLaunch
public import Whitefoot.SafetyProof.LaunchBatch
public import Whitefoot.SafetyProof.Contexts
public import Whitefoot.CallProof.MemberInherited

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {m b u : Machine SourcePt} {y s : StrandId} {k : MemberKey}
  {code : Started SiteCode} {Q : Type}

/-- The time identifies the store. The endpoint view need only identify
the source point, not choose this history's store on another path. -/
def Layers (code : Started SiteCode) (env : Env) (J : Judges Q) (views : SourcePt → SiteView Q)
    (ms : Nat → Machine SourcePt) (p j : Nat) (y : StrandId) : Prop :=
  ∀ z l, (z, l) ∈ (ms (j+1)).members → l.taken = true → z <+: y →
    ∃ i t f entries cells next, i ≤ j ∧ MemberLaunch code env ms p i t f entries cells next z l ∧
      ¬ Race (ms i).trace ∧ (views f.point).permits J = true ∧
      viewsAt code views (ms p) l.origin l.site = views f.point ∧
      starterRedirect (ms i) f = t.redirect ∧
      ∀ child : Strand SourcePt, child.id = y → (ms (j+1)).strand? child.id = some child →
        (∀ e ∈ child.redirect, OwnRoot z e.2.root) ∨ JoinProtection.Inherits z cells t.redirect child.redirect

theorem layersAt {J : Judges Q} {views : SourcePt → SiteView Q}
    (choice : PermittedLaunches code env J views (Machine.start code))
    {ms : Nat → Machine SourcePt} {p j : Nat} (run : RunTo code env ms p) (lt : j < p)
    (past : PrefixInduction.Before code env (fun v => ¬ Race v.trace ∧ Prior v) (ms p)) :
    Layers code env J views ms p j y := by
  intro z l mem tk below
  obtain ⟨i, t, f, es, cs, q, B⟩ := member_launched (run.before (show j+1 ≤ p from lt)) mem tk
  have ij := B.begins.lt
  have ip : i < p := by omega
  have reach := run.started (Nat.le_of_lt ip)
  have step := B.begins.begins.step
  have free := (past _ _ (.strand t.id) reach step (run.reaches ip (Nat.le_refl _))).1
  refine ⟨i, t, f, es, cs, q, by omega, B.within ip, free,
    choice _ _ _ _ _ _ reach B.site B.choice, ?_, starterRedirect_at reach B.site, ?_⟩
  · rw [B.origin, B.count]
    exact launch_view run B.site step ip
  · intro child eq look
    exact (B.within ip).inherits run ij lt child look (eq.symm ▸ below)

/-- The resource and name projections need only the arguments available
inside fromPast.transfer. Choose the cut with an empty suffix here. -/
theorem transferBatch (names : ReaderNames code.code.base.params code.code.base.source)
    (reach : Reaches code env (Machine.start code) u) (prior : Prior u)
    (step : stepBy code env u s = some b) (fresh : (y,k) ∉ u.members) (e : Entry b y k) :
    StoredHandlesLive b ∧ HandlesCountedIn b ∧ CopyNamesApart code b y := by
  obtain ⟨ms, p, j, run, _, lt, rfl, rfl⟩ :=
    path_through (src := .strand s) reach step (.refl b)
  obtain ⟨_, _, _, _, _, L, _⟩ := atCut run lt step fresh e.listed e.chosen
  have h := sourceBatch L names prior
  exact ⟨h.batch.resources.live, h.batch.resources.counted, h.names y⟩

structure Edge (code : Started SiteCode) (env : Env) (J : Judges Q) (views : SourcePt → SiteView Q)
    (m u b : Machine SourcePt) (s y : StrandId) (k : MemberKey) : Prop where
  reached : Reaches code env (Machine.start code) u
  free : ¬ Race u.trace
  step : stepBy code env u s = some b
  suffix : Reaches code env b m
  fresh : (y, k) ∉ u.members
  strict : u.taken < m.taken
  entry : Entry b y k
  history : ∃ ms p j, RunTo code env ms p ∧ ms p = m ∧ j < p ∧ ms j = u ∧ ms (j+1) = b
  indexed : ∀ ms p j, RunTo code env ms p → ms p = m → j < p → ms j = u → ms (j+1) = b →
    Layers code env J views ms p j y ∧
      ∃ t f es cs q, t.id = s ∧ MemberLaunch code env ms p j t f es cs q y k ∧
        SourceBatch code u b t f es cs q

theorem sourceEdge {J : Judges Q} {views : SourcePt → SiteView Q}
    (choice : PermittedLaunches code env J views (Machine.start code))
    (names : ReaderNames code.code.base.params code.code.base.source)
    (past : PrefixInduction.Before code env (fun v => ¬ Race v.trace ∧ Prior v) m)
    (reach : Reaches code env (Machine.start code) u) (step : stepBy code env u s = some b)
    (rest : Reaches code env b m) (fresh : (y,k) ∉ u.members) (e : Entry b y k) :
    Edge code env J views m u b s y k := by
  have h : stepAt code env u (.strand s) = some b := step
  have before := past u b _ reach h rest
  refine ⟨reach, before.1, step, rest, fresh,
    Nat.lt_of_lt_of_le (StrandSteps.taken_lt reach h) (StrandSteps.taken_le (reach.tail h) rest),
    e, path_through reach h rest, ?_⟩
  intro ms p j run last lt atU atB
  subst m u b
  obtain ⟨t, f, es, cs, q, L, id⟩ := atCut run lt step fresh e.listed e.chosen
  exact ⟨layersAt choice run lt past, t, f, es, cs, q, id, L, sourceBatch L names before.2⟩

/-- Use the launch on the supplied history. The frame facts X come
from that history at the starter, before the child has taken a step. -/
theorem launchFromCompleted {J : Judges Q} {views : SourcePt → SiteView Q}
    {X : (Nat → Machine SourcePt) → Nat → Prop} {K : Machine SourcePt → Prop}
    (choice : PermittedLaunches code env J views (Machine.start code))
    (names : ReaderNames code.code.base.params code.code.base.source)
    (past : PrefixInduction.Before code env (Completed code env K X) m)
    (prior : ∀ v, K v → ¬ Race v.trace ∧ Prior v)
    {ms : Nat → Machine SourcePt} {p j : Nat} (run : RunTo code env ms p)
    (last : ms p = m) (lt : j < p) (step : stepBy code env (ms j) s = some (ms (j+1)))
    (fresh : (y,k) ∉ (ms j).members) (e : Entry (ms (j+1)) y k) :
    X ms j ∧ Layers code env J views ms p j y ∧
      ∃ t f es cs q, t.id = s ∧ MemberLaunch code env ms p j t f es cs q y k ∧
        SourceBatch code (ms j) (ms (j+1)) t f es cs q := by
  subst m
  have reach := run.started (Nat.le_of_lt lt)
  have rest := run.reaches lt (Nat.le_refl _)
  have done := past _ _ (.strand s) reach step rest
  have edge := sourceEdge choice names
    (fun a b r h move tail => prior a (past a b r h move tail).1) reach step rest fresh e
  exact ⟨done.2 ms j (run.before (Nat.le_of_lt lt)) rfl, edge.indexed ms p j run rfl lt rfl rfl⟩

structure BirthFacts (code : Started SiteCode) (env : Env) (J : Judges Q) (V : SourcePt → SiteView Q)
    (den : Denotes Q) (m : Machine SourcePt) (y : StrandId) (k : MemberKey) (b : Machine SourcePt) : Prop where
  launch : ∃ u s, Edge code env J V m u b s y k
  resources : ∃ st, b.strand? y = some st ∧ MemberResources b st
  live : StoredHandlesLive b
  counted : HandlesCountedIn b
  names : CopyNamesApart code b y
  cover : ∀ (i : Nat) (e : Event) (a : Access), b.trace[i]? = some e → y <+: e.origin →
    e.kind = .access a → b.objectReleaseAt i = false → EnclosingCover (viewsAt code V m) den b y a

/-- Resource and history projections of the initial case. The member's
first row and its control are separate obligations. -/
theorem sourceBirth (w : Witness R) (accepted : R.Accepts src)
    (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun v => ¬ Race v.trace ∧ Prior v) m)
    (birth : MemberStart (R.started src start received) env m y k b) :
    sourceRejections (R.code src).base.params (R.code src).base.source (R.typing src) = [] ∧
    BirthFacts (R.started src start received) env (R.judges src) (R.views src)
      (denotesAt (R.started src start received) env
        (physical (R.started src start received) (R.views src) (launchDenotes (w.launchReading src))) m) m y k b := by
  have e := entry birth
  have no := birthHistory birth
  obtain ⟨u, s, reach, step, rest, fresh, _, _⟩ := birth
  have edge := sourceEdge (permittedLaunches_started (received := received) base.choice) names past
    reach step rest fresh e
  obtain ⟨ms, p, j, run, last, lt, cut, post⟩ := edge.history
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := edge.indexed ms p j run last lt cut post
  have res := h.batch.resources
  exact ⟨sourceJudged accepted, ⟨u, s, edge⟩, entryResources e res.live, res.live, res.counted, h.names y,
    fun i ev a found below kind _ => (no i ev a found below kind).elim⟩

#print axioms Launch.takenCommit
#print axioms LaunchAccesses.noAccessAtLaunch
#print axioms batchStore
#print axioms batchHands
#print axioms transferBatch
#print axioms atCut
#print axioms birthHistory
#print axioms batchOfRow
#print axioms sourceBatch
#print axioms layersAt
#print axioms sourceEdge
#print axioms sourceBirth

end Kernel.MemberEntry
