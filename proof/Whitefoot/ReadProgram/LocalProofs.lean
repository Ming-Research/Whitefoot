import Whitefoot.ReadProgram.Calls
import Whitefoot.LocalRanges

namespace Kernel.ReadProgram

private def sameUse : ProofUse → ProofUse → Bool
  | .cmp o x y, .cmp p u v => o == p && x == u && y == v
  | .named n xs, .named m ys => n == m && xs == ys
  | .scaled n o x y, .scaled m p u v => n == m && o == p && x == u && y == v
  | _, _ => false

private def localBase (b : Built) (I : ChapterInput) :
    CertSetting I.chapterSetting.toRelSetting (stateDerivation I.chapterSetting ObligationProblem.derives) where
  basis := fun (st : State I.chapterSetting) => basisDecides st
  outcome := fun _ _ => (.unproved, "")
  products := fun _ => []
  same := fun (st : State I.chapterSetting) => sameValue st
  declared := fun t : MT => (t.ownedTy?.map b.carrying.declared).getD []
  held := fun _ _ _ => none

/-- Resolve the certificate's source offset before looking up any saved
facts. Also check that the target and uses are the ones at that point. -/
def localDerives (b : Built) (o : Outer) (prm : RowParams) (I : ChapterInput)
    (st : State I.chapterSetting) (ob : Obligation) : Bool :=
  match ob with
  | .holds .localInvariant offset target (some steps) =>
    let sp := stateParams b o prm I
    let checks := b.source.fns.flatMap fun f => (statementsOf f).filterMap fun (pos,_) => do
      let inv ← sp.localInvariant f pos
      guard (inv.proofOffset == offset)
      let uses ← inv.certificate
      guard (target.same (.rel inv.rel) && uses.length == steps.length &&
        (uses.zip steps).all fun (x,y) => sameUse x y)
      let l := LocalScope.atPoint sp f pos
      let sc := l.scope (rs := I.chapterSetting.toRelSetting)
        { ctx := st.placeCtx target }
      return (certified (l.setting (localBase b I)) fun _ => sc).derives (l.bindReads st) ob
    !checks.isEmpty && checks.all id
  | _ => ObligationProblem.derives st ob

end Kernel.ReadProgram
