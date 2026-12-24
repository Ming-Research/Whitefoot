import Whitefoot.FirstCaseSchedules
import Whitefoot.OverlapCase
import Whitefoot.WalkClosure
import Whitefoot.WalkTests

/-!
# A member of the first overlap case never returns

Replace the first call with a loop writing the same binding. The second
call can still return if the site is taken. Under either choice at the
site the starter cannot run the statement after it [WAIT-2], every prefix
the host has not terminated has empty external history, and the execution
always has a next step.

The host may terminate the execution at any step [HOST-2]: the variant
takes no host effect, so a termination after none is always due. A
terminated prefix ends with the host's status and its one termination
event; the statement of the external history speaks of it as of every
prefix, and the statement that the execution runs on says nothing of it.

The two finite sets checked below cover arbitrary prefixes by
`closes_reaches`. They keep host events and forget other events, so the
comparison makes no assertion about races on the variant's traces.
-/

namespace Kernel

/-- The lines of the compiler's
`the_first_overlap_case_variant_whose_first_call_never_returns_is_permitted`.
Only the first call changes in `main`. -/
def overlapStallLines : List String := [
  "fn spin(slot: &u64, value: u64) -> result: unit writes(slot) {",
  "  loop {",
  "    set slot^ = value;",
  "  }",
  "}",
  ""] ++ (overlapCaseLines.map fun l =>
    if l == "  store(slot: &left, value: 3_u64);" then "  spin(slot: &left, value: 3_u64);" else l)

def overlapStallItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes overlapStallLines))

def overlapStallSource : Source := readSource (.node "program" (CTree.toTreeList overlapStallItems))

def overlapStallPlainCode : SourceCodeK :=
  { source := overlapStallSource, params := overlapCaseParams }

/-- The two calls are at the same positions as in the returning case. -/
def overlapStallSites : List SourceSite := overlapCaseSites

def overlapStallCode : SiteCode := ⟨overlapStallPlainCode, overlapStallSites⟩

/-! ## Statements -/

/-- The judgment of [PAR-1] derives exactly the site used for these runs. -/
def OverlapStallSites : Prop :=
  sitesOf overlapCaseParams overlapStallSource = overlapStallSites

/-- The two declarations and the point of the run of calls in `main`. -/
def overlapStallEntryPoints : List SourcePt :=
  [0, 1, 2].map fun i => { fn := "main", pos := [i] }

/-- The root is live. When running its own entry activation it has reached
at most the site. In order the member frames sit above the saved resume
point of `main`. With the site taken the root waits in `joining`. -/
def StarterHeld (m : Machine SourcePt) : Prop :=
  ∃ st f fs, m.strand? [] = some st ∧ st.completed = false ∧ st.frames = f :: fs ∧
    (st.mode = .run → f.act = ([], 0) → f.point ∈ overlapStallEntryPoints)

/-- At every prefix under either choice that the host has not terminated
there is no end [EXEC-8], no host event [EXEC-7] and no stuck strand. Some
strand can step and the starter has not passed the join. It says nothing of
a prefix the host has terminated [HOST-2], which has ended with the host's
status. -/
def OverlapStallRunsOn : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches overlapStallCode env.unordered (Machine.start overlapStallCode) m →
      m.endedByHost = false →
      m.ended = none ∧ history m.trace = [] ∧
      (∀ s why, stepStrand overlapStallCode env.unordered m s ≠ .stop (.stuck why)) ∧
      ¬ Final overlapStallCode env.unordered m ∧ StarterHeld m

/-- The external history at every prefix agrees with a prefix of the
source executed in order, as in `OverlapCaseHostHistory`. -/
def OverlapStallHostHistory : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches overlapStallCode env.unordered (Machine.start overlapStallCode) m →
      ∃ m₀, Reaches overlapStallPlainCode env.unordered (Machine.start overlapStallPlainCode) m₀ ∧
        m₀.ended = m.ended ∧ (history m₀.trace).map Event.proj = (history m.trace).map Event.proj

/-- Some execution taking the site completes the later member and has 5
in `right`. No execution of the same code declining the site has that value. -/
def OverlapStallLaterMemberRuns : Prop :=
  (∃ m, Reaches overlapStallCode overlapTaken.unordered (Machine.start overlapStallCode) m ∧
    CompletedIn m [1] ∧ m.store.get? overlapCaseRight = some (.owned (.int 64 false 5))) ∧
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches overlapStallCode env.inOrder.unordered (Machine.start overlapStallCode) m →
      m.store.get? overlapCaseRight ≠ some (.owned (.int 64 false 5))

partial def stallAll (e : Env) (seen todo : List (Machine SourcePt)) (n : Nat) : Nat :=
  match todo with
  | [] => n
  | m :: rest =>
    if n > 3000 then n else
    let new := (nextMachines overlapStallCode e.unordered m).foldl (fun (acc : List (Machine SourcePt)) x =>
      let x := x.forget; if (seen ++ acc).any (Machine.sameB x) then acc else acc ++ [x]) []
    stallAll e (seen ++ new) (rest ++ new) (n + 1)
#eval IO.println s!"COUNT stall in order {stallAll {} [(Machine.start overlapStallCode).forget] [(Machine.start overlapStallCode).forget] 0}"
#eval IO.println s!"COUNT stall taken {stallAll overlapTaken [(Machine.start overlapStallCode).forget] [(Machine.start overlapStallCode).forget] 0}"
end Kernel
