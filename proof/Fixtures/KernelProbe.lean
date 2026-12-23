import Fixtures.Derivation
namespace DerProbe
open Kernel.Der

/-! Fuel twins of the four functions of `Derivation.lean` that recurse on a
measure, to see whether the kernel evaluates the derivation with them. -/
def openF (p : Problem) : Nat → St → St
  | 0, st => st
  | n + 1, st =>
    let st' := openPass p st
    if st'.atomCount ≤ 4096 then (if st'.room < st.room then openF p n st' else st') else st'
def probeEachF (c : Ctx) (near : Atom → Bool) : Nat → Branch → List Choice → Branch
  | 0, b, _ => b
  | n + 1, b, todo =>
    match takeAt todo (c.strat.probe todo % todo.length) with
    | none => b
    | some (ch, r) => probeEachF c near n (c.probeOne near b ch) r.1
def settleF (c : Ctx) : Nat → Branch → Branch
  | 0, b => b
  | n + 1, b =>
    let b' := c.assertPass (probeEachF c (fun a => (c.nearAtoms b).contains a) b.choices.length { b with choices := [] } b.choices)
    if b'.measure < b.measure then settleF c n b' else b'
def decideF (c : Ctx) : Nat → List Item → Branch → Bool
  | 0, _, _ => false
  | n + 1, items, b0 =>
    let b := settleF c (b0.measure + 1) b0
    if c.closed b then true
    else match solve c.strat.theory c.reads (c.bounds ++ b.lits) with
      | none => true
      | some sol =>
        let opens := items.filter (c.isOpen b sol)
        if opens.isEmpty then false
        else match takeNthWhere (c.isOpen b sol) (c.strat.split opens % opens.length) items with
          | none => false
          | some (it, r) => (c.itemCases sol it).all fun cs => decideF c n r.1 { b with lits := b.lits ++ cs }
def elabF (p : Problem) (u : Use) : Elab :=
  let (st0, schemas) := St.init p u
  let st1 := openF p 8194 st0
  let (st2, inst1) := instRound schemas st1 st1.reads st1.allLits
  let st3 := openF p 8194 st2
  let named1 := implAtoms inst1
  let reads1 := st3.reads.filter (fun r => named1.contains r.atom)
  let (st4, _) := instRound schemas st3 reads1 (implLits inst1)
  let st5 := openF p 8194 st4
  let most := (List.range schemas.length).foldl (fun m i =>
    Nat.max m (st5.formed.filter (fun f => f.1 == i)).length) 0
  ⟨st5, st5.atomCount, most⟩
def provedF (p : Problem) : Bool :=
  let e := elabF p .negated
  e.ceiling.isNone && decideF (e.ctx Strategy.canon) ((itemUniverse e.st).length + 1) (itemUniverse e.st) e.root

def divisor : Problem :=
  { facts := [([], .ne (v 0)), ([], .le (0 - v 0))], reads := [⟨0, 0, []⟩], ranges := [(0, 0, u64), (1, 0, u64)],
    goal := .rel (.ne (v 0)), next := 2 }
#guard provedF divisor && provedF fn8 && provedF twoX && !provedF { divisor with facts := [] }
set_option profiler true
theorem p1 : provedF twoX = true := by decide +kernel
theorem p2 : provedF divisor = true := by decide +kernel
theorem p3 : provedF fn8 = true := by decide +kernel
theorem p5 : provedF { divisor with facts := [] } = false := by decide +kernel
theorem p6 : divisor.WellFormed := by decide +kernel
theorem q1 : deriveCanon twoX = .proved := by decide +kernel
theorem q2 : deriveCanon divisor = .proved := by decide +kernel
theorem q3 : deriveCanon fn8 = .proved := by decide +kernel
#print axioms p2
end DerProbe
