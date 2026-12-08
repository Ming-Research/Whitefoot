import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F (#819): calls, returns and other steps keep the frame invariant

The proofs of `SuspendedFramesAgree`, `CallEntryAgrees`, `ReturnAgrees`,
`OtherStepsAgree`, `HostStepsAgree`, `EffectCover` and `CallAliasing`, each a
theorem of namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. `CallEntryAgrees` and `ReturnAgrees`
may take block D's `RowEventsAgree` and block E's `EdgeKeepsAgreement` as
premises, and `SuspendedFramesAgree` may take `EffectCover`. `EffectCover`
and `CallAliasing` read the program's rows through `RealizesProgram`, whose
premises `rowsCover` and `writesFromRows` part L6 discharges (#494). A
realized run has one strand (`controlMatches` admits only `goto`,
`scopeExit`, `call`, `ret` and the creation of a shared object), so
`OtherStepsAgree` is about steps a realized run does not take or that give no
machine, and `HostStepsAgree` about a step of the host, which produces no
outcome in a realized run and otherwise terminates the execution.
`research/investigations/spec-redesign/LEAN-L4.md` gives the blocks and what
each may take as a premise.
-/
