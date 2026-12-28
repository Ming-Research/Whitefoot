import Fixtures.SecondCaseWalk

namespace SecondCaseRuns.LoweredWalk
open Kernel OwnFixture SecondCaseBody

private abbrev T := secondCaseStateSetting

private def step : SStep → String
  | .index x => s!"[{x}]"
  | s => s!".{s.key}"

private def path (p : SPath) : String := String.join (p.map step)

private def wk : WriteKind → String
  | .value x => s!"={x}"
  | .effect => "effect"
  | .consumed => "consumed"

private def act : Act T → String
  | .lit n _ _ => s!"lit {n}"
  | .read n r p => s!"read {n} := {r}{path p}"
  | .readThrough n r p => s!"readThrough {n} := {r}{path p}"
  | .row n r xs _ => s!"row {n} := {r} {xs}"
  | .construct n .. => s!"construct {n}"
  | .measureThrough n r p m => s!"measureThrough {n} := {r}{path p} {m}"
  | .measureAt n r p m => s!"measureAt {n} := {r}{path p} {m}"
  | .lengthOf n r => s!"lengthOf {n} {r}"
  | .constant n c => s!"constant {n} {c}"
  | .own n _ => s!"own {n}"
  | .form n r p _ e => s!"form {n} := {r}{path p} extent {e.isSome}"
  | .formRange n .. => s!"formRange {n}"
  | .refPart n r p _ => s!"refPart {n} := {r}{path p}"
  | .slice n .. => s!"slice {n}"
  | .declare x r v ver => s!"declare {x} root {r} := {v} ver {ver}"
  | .write r p w ver => s!"write {r}{path p} {wk w} ver {ver}"
  | .through r p w ver => s!"through {r}{path p} {wk w} ver {ver}"
  | .branch c t s => s!"branch {c} {t} @{s}"
  | .arm s _ k _ => s!"arm {s} {k}"
  | .atomic r .. => s!"atomic {r}"
  | .binder x u i s => s!"binder {x} {u} {i} @{s}"
  | .leave r => s!"leave {r}"

private def pt (p : SPt) : String := s!"{p.fn}{p.pos}/{p.phase}"

private def acts (as : List (Act T)) : String := String.join (as.map fun a => "\n    " ++ act a)

private def header (h : HeaderInfo) : String :=
  s!"{h.name} writes {h.writes.map (·.1)} overlay {h.overlayRoots} summaries {h.summaries.map (·.1)} invariants {h.invariants.length} counted {h.counted.map fun b => [b.name, b.root, b.value, b.ver, b.lower, b.upper, b.next]} endpoints {h.endpoints}"

private def intoText : Into T SPt → String
  | .entry sig => s!"entry {sig.fn}"
  | .step p as => s!"step {pt p}{acts as}"
  | .join j f is => s!"join {j} fork {pt f}{String.join (is.map fun x => "\n  from " ++ pt x.1 ++ acts x.2)}"
  | .header p as h => s!"header from {pt p} {header h}{acts as}"
  | .continuation p before info after =>
    s!"call {info.callee} from {pt p} values {info.values} refs {info.refs} result {info.result} site {info.site}{acts before}\n   after{acts after}"
  | .invariant p as _ s => s!"invariant {pt p} {s}{acts as}"

private def sval : SVal → String
  | .own => "own"
  | .lit _ => "lit"
  | .row r xs => s!"row {r} {xs}"
  | .construct .. => "construct"
  | .read v p => s!"read {v}{path p}"
  | .refRead .. => "refRead"
  | .slot .. => "slot"
  | .projection .. => "projection"
  | .extent r => s!"extent {r}"
  | .measure x m => s!"measure {x} {m}"
  | .ref ts => s!"ref {ts.map fun t => t.root ++ path t.path ++ " ver " ++ t.ver}"
  | .handed _ => "handed"
  | .summary _ => "summary"
  | .guarded .. => "guarded"

private def kind : NodeKind → String
  | .val s => "val " ++ sval s
  | .ver .base => "ver base"
  | .ver (.value x) => s!"ver value {x}"
  | .ver (.write old p w) => s!"ver write {old}{path p} {wk w}"
  | .ver (.slots ..) => "ver slots"
  | .ver (.region old before _ _) => s!"ver region {old} {before}"
  | .ver (.stored ..) => "ver stored"
  | .ver (.cond ..) => "ver cond"
  | .ver (.joined ..) => "ver joined"
  | .ver (.header e _ p) => s!"ver header {e} {p}"

private def stateText (s : S) : String :=
  s!"roots {s.roots}\n  names {s.names}\n  aliases {s.aliases}\n  formals {s.known.map fun k => (k.1, k.2.parameter, k.2.capture)}\n  facts {s.facts.map (·.id)}" ++
    String.join (s.nodes.map fun n => s!"\n    {n.name} : {kind n.kind}")

#eval IO.println (String.join (secondCaseSym.table.map fun x => s!"\nINTO {pt x.1} <- {intoText x.2}"))
#eval IO.println (String.join (secondCaseSym.nexts.map fun x => s!"\nNEXT {pt x.1}{String.join (x.2.map fun y => "\n  from " ++ pt y.1 ++ acts y.2)}"))
#eval IO.println (String.join (secondCaseStates.map fun x => s!"\nSTATE {pt x.1}\n  {stateText x.2}"))

private partial def run (k : Snapshot) (n : Nat) : String :=
  let m := k.current
  let frames := m.strands.map fun s => s.frames.map fun f =>
    s!"{f.point} act {repr f.act} source {(secondCasePointOf f.point).map pt} last {(k.wits.lookup f.act).map fun w => s!"{w.last.fn}{w.last.pos}/{w.last.phase}"}"
  s!"\nMACHINE {n} {frames}" ++
    match nextMachines secondCaseLowered inputs m with
    | x :: _ => run (advance k x) (n + 1)
    | [] => " END"

#eval IO.println (run initial 0)

end SecondCaseRuns.LoweredWalk
