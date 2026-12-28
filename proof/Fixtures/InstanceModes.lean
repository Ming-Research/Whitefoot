import Fixtures.UnreachedReads
import Whitefoot.SuppliedConditions

/-!
# Parameter modes of a library or host instance (#2154)

Compare the two local readings of a single parameter. No acceptance
or reachability of an inconsistent declaration is assumed.
-/

namespace InstanceModes

open Kernel UnreachedReads

private def library : TargetKind := .supplied default
private def host : TargetKind := .host "f" [] false

/-- Check name, mode, range and context agreement before comparing the
reference flag with the type. Run the actual entry and call description. -/
private def compareMode (kind : TargetKind) (mode : PassMode) (ty : RelProbe.T)
    (ranged : Bool) : Option (Bool × Bool) := do
  let t : CallTarget := { name := "f", copy := true, kind, params := [("x", mode)] }
  let signature : EntrySig nested := {
    fn := "f", params := [("x", ty, mode != .owned)], ctx := {}
    ranges := if ranged then [("x", .contiguous)] else []
    contract := { params := ["x"], result := "result", requires := [], ensures := [] } }
  let d : DeclaredFn nested := {
    params := ["x"], resultTy := RelProbe.u64, contract := signature.contract
    ctx := { params := [("x", ty)] } }
  guard (signature.params.map (·.1) == t.params.map (·.1) && d.params == t.params.map (·.1))
  guard (signature.params.map (·.2.2) == t.params.map (·.2 != .owned))
  guard (t.params.all fun p => (signature.ranges.lookup p.1).isSome == (p.2 == .rangeRef))
  guard (decide (d.ctx.params = signature.params.map fun (x, a, _) => (x, a)))
  let p := Place.binding RelProbe.act0 "c"
  let h : Held := match mode with
    | .owned => .owned (.int 64 false 0)
    | .ref => .ref p
    | .rangeRef => .range ⟨p, false⟩ [p]
  let row := enterTarget (fun pt _ => pt) t [h] p (some default)
  let .finish ctl := row | none
  guard (match kind, ctl with
    | .supplied _, .call .. | .host .., .host .. => true
    | _, _ => false)
  let dc : DeclaredCall nested := {
    callee := t.name, decl := d, args := [("x", .node "atom" [])], way := .target t }
  let (_, info) ← callInfoBy (fun name _ => some ([], name)) dc id "result" "site"
  return (h.targets.isSome, (info.refs.lookup "x").isSome)

-- Passing retains a reference, but the type makes callInfoBy record a value.
#guard compareMode library .ref RelProbe.u64 false == some (true, false)
#guard compareMode host .ref RelProbe.u64 false == some (true, false)

end InstanceModes
