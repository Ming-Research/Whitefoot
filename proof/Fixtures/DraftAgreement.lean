import Fixtures.Chapter6Testing
import Fixtures.RootValuesProbe
import Fixtures.VerdictInputs
import Whitefoot.Boundary

/-! # What the type model reports beside what the draft states (#1307)

A trial of this item's research: each `#eval` fails with the report the
model gives, so that the check's error list shows it. -/

namespace Kernel.Modules.Fixtures.DraftAgreement

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

private def showRej (r : Rejection) : String := s!"{r.rule} {r.site.start}..{r.site.stop} {r.payload}"

private def verdict (p : Program) : String :=
  match runProbe p with
  | .accept => "accept"
  | .reject r => "reject " ++ showRej r
  | .input w => "input " ++ w
  | .unfinished => "unfinished"

private def everything (p : Program) (m : ModId := bundleModule) : String :=
  toString ((tagged (chapter5Judgments fixtureParams ++ Kernel.chapter6Judgments fixtureParams l3Fixture)
    (p.typed fixtureParams l3Fixture) m).map fun x => showRej x.2)

private def say (name got : String) : IO Unit := throw (IO.userError s!"PROBE {name}: {got}")

/-! ## A selection through a reference [OWN-13, GRAM-12] -/

private def selecting (scrut : AtomW) (variant : String) (use : ExprW) : Program :=
  constructed
    [.decl { kind := .enum, name := "E", variants := ["A", "B"], site := cat 10 15,
             fields := [{ name := "a", ty := tyP "u8", variant := some "A", site := cat 16 18 },
                        { name := "b", ty := tyP "u16", variant := some "B", site := cat 19 21 }] },
     mainWith
       [stmt (.letE "e" (.call (callW (here "E") (cat 800 815) [("b", lit "1" "u16" (cat 805 810))]
           (member := some "B")))) (cat 800 816),
        stmt (.letE "r" (.atom (.borrow (place "e" (cat 818 819))))) (cat 817 820),
        stmt (.matchS (.atom scrut) [
          { head := .variant "A" [("a", "v")] false, inner := 0, site := cat 830 835 },
          { head := .variant variant [("b", "w")] false, inner := 1, site := cat 836 840 }]) (cat 821 841),
        stmt (.letE "y" use) (cat 850 861) [1]]]
private def whole : ExprW := .atom (rd "w" (cat 855 856))
private def through : ExprW := .atom (rd "w" (cat 855 857) [.referent])
private def summed (steps : List PStep) : ExprW :=
  .infix "+" (rd "w" (cat 852 853) steps) (lit "1" "u16" (cat 855 858)) (cat 851 859)
private def scrutinees : List (String × AtomW) :=
  [("e", rd "e" (cat 823 824)), ("r^", rd "r" (cat 823 825) [.referent]), ("r", rd "r" (cat 823 824)),
   ("&e", .borrow (place "e" (cat 823 824))), ("&r^", .borrow (place "r" (cat 823 825) [.referent]))]
#eval say "match, w" (toString (scrutinees.map fun x => (x.1, verdict (selecting x.2 "B" whole))))
#eval say "match, w^" (toString (scrutinees.map fun x => (x.1, verdict (selecting x.2 "B" through))))
#eval say "match, w + 1" (toString (scrutinees.map fun x => (x.1, verdict (selecting x.2 "B" (summed [])))))
#eval say "match, w^ + 1" (toString (scrutinees.map fun x => (x.1, verdict (selecting x.2 "B" (summed [.referent])))))
#eval say "match, unknown variant" (toString (scrutinees.map fun x => (x.1, verdict (selecting x.2 "C" (.atom (lit "1" "u8" (cat 855 856)))))))

/-! ## The other positions that need an owned value [TYPE-5, TYPE-7] -/

private def refTo (more : List StmtW) : Program :=
  constructed [mainWith ([stmt (.letE "a" (.atom (lit "1" "u8" (cat 802 805)))) (cat 800 806),
    stmt (.letE "n" (.atom (lit "1" "u64" (cat 808 809)))) (cat 807 810),
    stmt (.letE "r" (.atom (.borrow (place "a" (cat 812 813))))) (cat 811 814)] ++ more)]
private def integerMatch (a : AtomW) : StmtW :=
  stmt (.matchS (.atom a) [{ head := .lit "0" [.prim "u8"], inner := 0, site := cat 830 835 },
    { head := .otherwise, inner := 1, site := cat 836 840 }]) (cat 821 841)
#eval say "integer match r" (verdict (refTo [integerMatch (rd "r" (cat 823 824))]))
#eval say "integer match &a" (verdict (refTo [integerMatch (.borrow (place "a" (cat 823 824)))]))
#eval say "integer match r^" (verdict (refTo [integerMatch (rd "r" (cat 823 825) [.referent])]))
#eval say "assign &a" (verdict (refTo [stmt (.assign (place "a" (cat 822 823)) (.atom (.borrow (place "a" (cat 826 827)))) true) (cat 821 828)]))
#eval say "assign r" (verdict (refTo [stmt (.assign (place "a" (cat 822 823)) (.atom (rd "r" (cat 826 827))) true) (cat 821 828)]))
#eval say "assign u16" (verdict (refTo [stmt (.assign (place "a" (cat 822 823)) (.atom (lit "1" "u16" (cat 826 827))) true) (cat 821 828)]))
#eval say "endpoint &n" (verdict (refTo [stmt (.forLoop none "i" (lit "0" "u64" (cat 823 824)) (.borrow (place "n" (cat 826 827))) 0) (cat 821 828)]))

end Kernel.Modules.Fixtures.DraftAgreement
