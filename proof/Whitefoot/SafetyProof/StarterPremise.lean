module

public import Whitefoot.SafetyProof.LaunchTurn
public import Whitefoot.SafetyProof.SourceFirst

/-! # What the first row takes of the starter

`StarterPremise` asks `StarterFacts` of each launch that makes a member's first
machine. Three things follow from it: the history a launch takes of its starter
(`beforeLaunch`), the starter's right to each access the first row makes past
the member's copies (`missAuthority`), and the word of each handle it claims
(`claimHandles`). Each also takes what the program's reading gives of the
member's own entry or row, and says nothing of a run, a value or a judgment.

A launch with none before it, taken right after the row that saves its
references, meets the facts by chapter 7 (`firstStarterFacts`). After an
earlier launch they are owed by the induction over the run (#2118). -/

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

/-- The starter of each launch from `m` that makes the member `y` at `b` had
`StarterFacts` when it launched. -/
def StarterPremise (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ (ms : Nat → Machine SourcePt) p j, RunTo (R.started src start received) env ms p → ms p = m → ms (j+1) = b → ∀ st g es cs q,
    MemberLaunch (R.started src start received) env ms p j st g es cs q y k →
    Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y →
    StarterFacts w src start received env ms j st g

/-- A reference the member's node may go through on entry is valid at the
launch too: the edge into a member ends no reference. The program's code alone
gives it (`entryCarries` in `EntryPaths.lean`). -/
def EntryCarries (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ (ms : Nat → Machine SourcePt) p j, ms p = m → ms (j+1) = b → ∀ st g es cs q,
    ∀ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
    ∀ x c a place, x ∈ g.point.refs.map Prod.fst → Uses w src (es[k.index]'L.index).1 c a place x →
      ValidAt w src g.point x

/-- The history each launch takes of its starter. -/
theorem beforeLaunch (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) (reads : R.Reads src)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (starter : StarterPremise w src start received env m b y k)
    (carries : EntryCarries w src start received env m b y k) : BeforeLaunch w src start received env m b y k := by
  intro ms p j run last post st g es cs q L _ layers _
  have facts := starter ms p j run last post st g es cs q L layers
  refine starterHistory w (CalleeRows.inputs rows accepted.contexts formed) run L reads names rows.typed facts.rows ?_
  intro x v prior rest saved _ c a place use ts targets
  have mem : (x, v) ∈ g.point.refs := by rw [saved]; simp
  exact facts.saved x v ts mem
    (carries ms p j last post st g es cs q L x c a place (List.mem_map.mpr ⟨_, mem, rfl⟩) use) targets

/-- The facts at the launch of a cut. -/
theorem FirstCut.starter {row : Row SourcePt} (c : FirstCut w src start received env m b y k row)
    (starter : StarterPremise w src start received env m b y k) :
    StarterFacts w src start received env c.ms c.j c.st c.g :=
  starter c.ms c.p c.j c.run c.last c.post c.st c.g c.es c.cs c.q c.launch c.layers

/-- Where the state an access past the member's copies is made in comes from. A
state is reached through a reference the starter saved. A write of one is by a
statement open in a frame of the starter. No other access writes a place that
is no binding. This is what the member's evaluation gives of its operands; it
says nothing of what the starter holds. -/
def MissSources (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ row, ∀ c : FirstCut w src start received env m b y k row, ∀ a value,
    row.attempt {} = .access a value → a.claim = false →
    (newCopies c.cs (y,0)).find? (fun (cell, _) => cell.covers a.place) = none →
    match (c.st.reached a.place).root with
    | .binding .. => True
    | .state o =>
      (∃ x v ts, (x, v) ∈ c.g.point.refs ∧ ValidAt w src c.g.point x ∧ v.targets = some ts ∧
        ExitFacts.UsesState ts v.support o) ∧
      ((a.kind == .read) = false → ∃ f ∈ readFrames w.nodeOf c.st.frames,
        WritableStates.WritableAt (w.realized src env start received).run (c.ms c.j).trace f o)
    | .constant .. | .frozen .. | .word .. => a.kind = .read

theorem missAuthority (starter : StarterPremise w src start received env m b y k)
    (sources : MissSources w src start received env m b y k) : MissAuthority w src start received env m b y k := by
  intro row c a value attempt plain miss
  have facts := c.starter starter
  have source := sources row c a value attempt plain miss
  unfold StarterRight
  cases root : (c.st.reached a.place).root <;> rw [root] at source <;> simp only at source ⊢
  case state o =>
    obtain ⟨⟨x, v, ts, mem, valid, targets, uses⟩, writes⟩ := source
    split
    · exact facts.held x v ts o mem valid targets uses
    · rename_i other
      obtain ⟨f, here, open_⟩ := writes (Bool.eq_false_iff.mpr other)
      exact facts.writable f here o open_
  all_goals first | trivial | exact source

/-- The cell whose word the member's claim names has a handle where the member
begins, of a type that names a word. The member's evaluation gives it. -/
def ClaimSources (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ p update next, ∀ c : FirstCut w src start received env m b y k (.claim p update next),
    let u := c.ms c.j
    ∃ o place ty, p = ⟨.word o, []⟩ ∧ u.store.get? place = some (.owned (.handle o)) ∧
      RowEdit.addressTy (R.cells src) u.store
        (stackRootTy (R.bodies src) w.nodeOf (readFrames w.nodeOf c.st.frames) u.store) place = some ty ∧
      (R.cells src).namesWord ty = true

theorem claimHandles (starter : StarterPremise w src start received env m b y k)
    (sources : ClaimSources w src start received env m b y k) : ClaimHandles w src start received env m b y k :=
  fun p update next c => ⟨(c.starter starter).words, sources p update next c⟩

#print axioms beforeLaunch
#print axioms missAuthority
#print axioms claimHandles

end Kernel.MemberEntry
