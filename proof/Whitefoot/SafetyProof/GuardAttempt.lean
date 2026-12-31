module

public import Whitefoot.ConcurrencyProof.AttemptReplay
public import Whitefoot.DescribeProof.Expressions.GuardWalks

/-! Recover the source expression of an attempted guard, including a
guard evaluated in a member's relocated frame. -/

@[expose] public section

namespace Kernel.AttemptReplay

/-- Relocate just what rowTest evaluates. It stops at any effect. -/
def guardRow (w : MemberAt) (a : ActId) : Row Bool → Row Bool
  | .read p k => .read (w.place a p) fun h => guardRow w a (k h)
  | row => row

theorem memberTest (w : MemberAt) (a : ActId) (row : Row Bool) :
    w.test a (rowTest row) = rowTest (guardRow w a row) := by
  induction row with
  | read p k ih =>
    simp only [rowTest, MemberAt.test, guardRow]
    exact congrArg (Test.read _) (funext ih)
  | finish ctl => cases ctl <;> rfl
  | consume | write | claim | outside => rfl

/-- A failed expression came from a guard that was actually present.
Retain the position and the chosen target, including read-only status. -/
def WrittenGuard (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (row : Row Bool) : Prop :=
  ∃ fn pi k ro g, src.fn? pt.fn = some fn ∧ posInfo fn pt.pos = some pi ∧
    atomicChoice prm src pt (atomicTargets pi.stmt).length = .ok (k, ro) ∧
    atomicGuard? pi.stmt = some g ∧
    row = withExpr prm src act (boundIn pi.stmt 0 (pt.pos ++ [0]) ++ pi.scope) pi.fuel g
      DescribeProof.guardResult

private theorem written (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (vs : List Held) :
    (atomicHeaderAt prm src pt act).test vs = .result true ∨
    ∃ row, WrittenGuard prm src pt act row ∧ (atomicHeaderAt prm src pt act).test vs = rowTest row := by
  unfold atomicHeaderAt atomicHeaderBy
  cases fn : src.fn? pt.fn with
  | none => exact .inl rfl
  | some f =>
    dsimp only
    cases info : posInfo f pt.pos with
    | none => exact .inl rfl
    | some pi =>
      dsimp only
      cases ch : atomicChoice prm src pt (atomicTargets pi.stmt).length with
      | error => exact .inl rfl
      | ok pair =>
        obtain ⟨k, ro⟩ := pair
        cases test : atomicGuard? pi.stmt with
        | none => exact .inl (by simp only [atomicHeader, test])
        | some g =>
          refine .inr ⟨_, ⟨f, pi, k, ro, g, fn, info, ch, test, rfl⟩, ?_⟩
          simp only [atomicHeader, test] <;> rfl

def AtHeader (c : SiteCode) (f : Frame SourcePt) (row : Row Bool) : Prop :=
  (∀ w, f.point.caller ≠ some (.member w)) ∧ WrittenGuard c.base.params c.base.source f.point f.act row ∨
  ∃ w original, f.point.caller = some (.member w) ∧
    WrittenGuard c.marking.base.params c.marking.base.source { f.point with caller := none } f.act original ∧
    row = guardRow w f.act original

private theorem header (c : SiteCode) (f : Frame SourcePt) (vs : List Held) :
    (c.headerAt f.point f.act).test vs = .result true ∨
      ∃ row, AtHeader c f row ∧ (c.headerAt f.point f.act).test vs = rowTest row := by
  by_cases member : ∃ w, f.point.caller = some (.member w)
  · obtain ⟨w, role⟩ := member
    simp only [SiteCode.headerAt, role, MemberAt.atomic]
    rcases written c.marking.base.params c.marking.base.source { f.point with caller := none } f.act vs
      with plain | ⟨r, site, test⟩
    · rw [plain]
      exact .inl rfl
    · exact .inr ⟨_, .inr ⟨w, r, role, site, rfl⟩, (congrArg (w.test f.act) test).trans (memberTest w f.act r)⟩
  · have none_ : ∀ w, f.point.caller ≠ some (.member w) := fun w eq => member ⟨w, eq⟩
    rw [c.headerAt_source none_]
    rcases written c.base.params c.base.source f.point f.act vs with plain | ⟨r, site, test⟩
    · exact .inl plain
    · exact .inr ⟨r, .inl ⟨none_, site⟩, test⟩

theorem waiting {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {s : StrandId} {st : Strand SourcePt} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)}
    {next : SourcePt} {why : String} {reads : List (Place × Held)}
    (reach : Reaches c env (Machine.start c) m) (look : m.strand? s = some st)
    (mode : st.mode = .atomic o hd seen next) (owner : stuckOwner why = some .operations)
    (path : Guard (hd.held o) m.store why (hd.test (seen.map (·.1))) reads) :
    ∃ f rest row, st.frames = f :: rest ∧ AtHeader c.code f row ∧
      RowPrefix { holding := hd.held o } row m.store (.outside why) m.store (reads.map guardEvent) := by
  obtain ⟨f, rest, frames, eq⟩ := waitingHeader_of_rows (c := c)
    c.code.givesHeaders reach (List.mem_of_find?_eq_some look) mode
  have test : hd.test = (c.code.headerAt f.point f.act).test := by
    have same := congrArg Atomic.test eq
    exact same
  rw [test] at path
  rcases header c.code f (seen.map (·.1)) with plain | ⟨row, site, which⟩
  · rw [plain] at path
    cases path
  · rw [which] at path
    exact ⟨f, rest, row, frames, site, Guard.toRow owner path⟩

#print axioms waiting

end Kernel.AttemptReplay
