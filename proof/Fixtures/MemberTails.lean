import Fixtures.RowPrograms
import Whitefoot.SyntaxProof.LiteralRecord

/-!
# A site whose member makes a self-tail call

`FormedRowsEnd` asks nothing of a code's sites. This source is formed
(`SourceFormed`), and its one site, written by hand, is a run of a conditional
and a declaration. The conditional's branch holds a self-tail call, which has
no row in a member (`MemberAt.whyTail`), so a run is stuck there for a reason
of the form. The judgment refuses the site: a member that leaves its statement
is in none [PAR-1].
-/

namespace Probe.MemberTails

open Kernel RowPoints Probe.TypedRows

def tailLines : List String := [
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let x = 0_u64;",
  "  if x == 0_u64 {",
  "    return musttail main();",
  "  }",
  "  let z = 1_u64;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- Its bytes, as a literal. -/
def tailBytes : Bytes := nats% linesBytes tailLines

/-- The items of its derivation tree, as a literal. -/
def tailItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes tailLines))

def tailTree : Tree := .node "program" (CTree.toTreeList tailItems)

def tailSource : Source := readSource tailTree

theorem tailFacts : LitFacts tailBytes tailItems fnWords [0, tailBytes.length] [(0, 1)] (fun _ => [0, 1]) where
  nonempty := rfl
  wordsOwn := fnWords_own
  linesKnown := by decide +kernel
  tokensGood := by decide +kernel
  itemsDerive := by decide +kernel
  rangesForm := by decide +kernel
  cutsHold := by decide +kernel

theorem tail_formed : SourceFormed prm tailSource :=
  formed_of (literal_derives recognitionExact grammarUnambiguous tailFacts) (by decide +kernel) (by decide +kernel)

/-- The run of the conditional and the declaration after it. -/
def tailSite : SourceSite := { fn := "main", first := [1], count := 2 }

def tailCode : SiteCode := ⟨{ source := tailSource, params := prm }, [tailSite]⟩

/-- The self-tail call, run by the member the conditional is. -/
def tailPt : SourcePt :=
  { fn := "main", pos := [1, 0, 0],
    caller := do
      let f ← tailSource.fn? "main"
      let pi ← posInfo f [1]
      return .member (runMember "main" f none ([], 0) [1] pi []) }

theorem tail_reached : Reached tailCode ({} : Env).unordered tailPt :=
  reached_of_within (n := 20) (by decide +kernel)

theorem tail_row (act : ActId) : tailCode.rowAt tailPt act = .outside MemberAt.whyTail := by
  kernel_rfl

/-- `FormedRowsEnd` does not hold of a code whose sites are any. -/
theorem formedRowsEnd_false : ¬ FormedRowsEnd := by
  intro h
  have ends := (h tailCode tailPt ([], 0) tail_formed tail_reached.arrives).1
  rw [tail_row] at ends
  cases ends with
  | outside _ other => exact other (by decide +kernel)

-- The judgment refuses the site.
#guard !sitePermitted prm tailSource tailSite

end Probe.MemberTails
