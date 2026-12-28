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
  let called : Bool := match kind, ctl with
    | .supplied _, .call .. | .host .., .host .. => true
    | _, _ => false
  guard called
  let dc : DeclaredCall nested := {
    callee := t.name, decl := d, args := [("x", .node "atom" [])], way := .target t }
  let (_, info) ← callInfoBy (fun name _ => some ([], name)) dc id "result" "site"
  return (h.targets.isSome, (info.refs.lookup "x").isSome)

-- Passing retains a reference, but the type makes callInfoBy record a value.
#guard compareMode library .ref RelProbe.u64 false == some (true, false)
#guard compareMode host .ref RelProbe.u64 false == some (true, false)

private def reference : RelProbe.T := .ref RelProbe.u64
private def rangeType : RelProbe.T := .ref (.projection RelProbe.u64)

#guard compareMode library .owned RelProbe.u64 false == some (false, false)
#guard compareMode host .owned RelProbe.u64 false == some (false, false)
#guard compareMode library .ref reference false == some (true, true)
#guard compareMode host .ref reference false == some (true, true)
#guard compareMode library .rangeRef rangeType true == some (true, true)
#guard compareMode host .rangeRef rangeType true == some (true, true)
#guard compareMode library .rangeRef rangeType false == none
#guard compareMode host .ref reference true == none

/-- The instance declaration itself now supplies the mode used for a
parameter of the caller's context, including range references. -/
example {R : Reader} {src : SourceProgram} {t : CallTarget} {sig : EntrySig (R.setting src)}
    {ty written d} (agree : DeclarationAgrees R src t sig ty written d) :
    d.ctx.params.map (fun p => ((R.setting src).referent p.2).isSome) = t.params.map (·.2 != .owned) := by
  rw [agree.types, List.map_map, ← agree.modes]
  exact List.map_congr_left fun p hp => agree.referents p hp

end InstanceModes
