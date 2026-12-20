import Whitefoot.OwnProofs.ExitTrace
import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E (#1070): the history of references and pending work

`ExitStackOrigins`, `ScopeExitRecords`, `TransferRecords` and
`PendingHeadOrigin` concern the execution from `Machine.start`. The induction
over `Reaches` needs the source of pending work for every nonempty suffix.
Only the head is exposed to the step proofs.
-/
