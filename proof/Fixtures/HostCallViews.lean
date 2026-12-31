import Fixtures.ProgramStates
import Whitefoot.ReadBodies.Exprs
import Whitefoot.ViewsProof.Arguments

namespace Probe.HostCallViews
open Kernel

variable {T K : Type} {bodies : OwnProgram T} {prog : Prog T K} {vm : ViewMap}

/-- Data for one ordinary call or update in the current two views.
The two occurrences below need not have the same caller or phase. -/
def IndexedCall (inp : ReadBodies.Inputs T) (name : String) (bodies : OwnProgram T)
    (prog : Prog T K) (vm : ViewMap) (site : CallSite) : Prop :=
  ∃ (i fn j : Nat) (b : Body T) (node : Node T) (e : Ev T)
    (states : String → Nat → OverlapAt T) (f : Fn T K) (v : BodyView T) (n : Nat)
    (o : OverlapAt T) (d : Nat),
    inp.index name = some i ∧ bodies[fn]? = some b ∧ b.nodes[j]? = some node ∧
    e ∈ node.evs ∧ viewAt prog states vm fn j = some (f, v, n, o) ∧ v.node n = .call site d ∧
    ((∃ args writes ds, e = .call i args writes ds false) ∨
     (∃ p args writes, e = .update p i args writes))

private theorem indexedName {inp : ReadBodies.Inputs T} {name : String} {site : CallSite}
    (agree : nodesAgree bodies prog vm = true)
    (atSite : IndexedCall inp name bodies prog vm site) :
    (inp.index name).map vm.name = some site.callee := by
  obtain ⟨i, fn, j, b, node, e, states, f, v, n, o, d, idx, hb, hn, he, hv, call, shape⟩ := atSite
  have same := ViewsProof.same_node agree hb hn he hv
  rw [call] at same
  rw [idx, Option.map_some]
  rcases shape with ⟨args, writes, ds, rfl⟩ | ⟨p, args, writes, rfl⟩
  · simp only [sameNode, Bool.and_eq_true, beq_iff_eq] at same
    exact congrArg some same.1.1.2.symm
  · simp only [sameNode, Bool.and_eq_true, beq_iff_eq] at same
    exact congrArg some same.1.symm

/-- Looking up the same execution name at both sites forces a single
boundary name even when the formal would have another name. -/
theorem oneName {inp : ReadBodies.Inputs T} {name : String} {direct bound : CallSite}
    (agree : nodesAgree bodies prog vm = true)
    (a : IndexedCall inp name bodies prog vm direct)
    (b : IndexedCall inp name bodies prog vm bound) : direct.callee = bound.callee :=
  Option.some.inj ((indexedName agree a).symm.trans (indexedName agree b))

/-- A formal write with no write at its ordinal in the substituted row
already fails the reverse comparison, independently of path resolution. -/
theorem extraWrite [DecidableEq T] (o : OverlapAt T) (st : AState T) (off : Nat)
    (effects : List CallEffect) (sub : List (Nat × RowCat × RPlace T))
    (e : CallEffect) (mem : e ∈ effects) (write : e.access.write = true)
    (missing : ∀ i k p, (i, k, p) ∈ sub → e.arg = i + off → k ≠ .writes) :
    o.sameEffects st off effects sub ≠ true := by
  intro h
  obtain ⟨⟨i, k, p⟩, entry, matchAt⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e mem)
  have pair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp matchAt).1)
  have mode : e.access.write = (k == .writes) := beq_iff_eq.mp pair.2
  exact missing i k p entry (beq_iff_eq.mp pair.1) (beq_iff_eq.mp (mode.symm.trans write))

#print axioms oneName
#print axioms extraWrite

end Probe.HostCallViews

namespace Kernel.ReadProgram.Fixtures

/-- The direct call and the application of the generic caller use the
same declaration without a body. Only the formal names its input slot. -/
private def hostTwice (member : Bool) : SourceProgram :=
  let (decl, formal, call, actual) := if member then
    ("interface Stage {\n  fn op(slot: &u64) -> result: u64 writes(slot);\n}\n" ++
     "binding Acting : Stage {\n  op = pkg::a::probe;\n}\n",
     "interface Stage", "Stage::op", "Acting")
    else ("", "fn op(slot: &u64) -> result: u64 writes(slot)", "op", "fn pkg::a::probe")
  modules (decl ++
    "fn apply<" ++ formal ++ ">(x: &u64) -> result: u64 writes(x) {\n" ++
    "  let y = " ++ call ++ "(slot: x);\n  return y;\n}\n" ++
    "fn run() -> result: unit pure {\n  let x = 1_u64;\n" ++
    "  let a = pkg::a::probe(p: &x);\n  let b = apply::<" ++ actual ++
    ">(x: &x);\n  return unit;\n}\n")
    "public fn probe(p: &u64) -> result: u64 writes(p) doc \"Asks.\";\n" "" "" ""

/-- Check the caller's actual instance before inspecting the missing
boundary. A failure to instantiate the generic is a different failure. -/
private def checkHostSites (member : Bool) : IO Unit := do
  let src := hostTwice member
  let b := builtOf given src
  let o := outerOf b
  let key : Modules.Inst := ⟨.decl moduleA "probe", [], []⟩
  let applied : Modules.Inst := ⟨.decl ⟨[], []⟩ "apply", [], [key]⟩
  let [c] := o.calls | throw (IO.userError s!"outer calls: {o.calls.length}, instances: {repr b.parts.instances}")
  let some t := (rowInputs b o (selectedOf b)).target c.caller c.offset
    | throw (IO.userError "missing direct target")
  let direct := lineAt src c.site
  let gaps := o.unread.map fun u => (u.form, lineAt src u.site)
  let call := if member then "Stage::op" else "op"
  let [gap] := o.unread | throw (IO.userError s!"unexpected gaps {repr gaps}")
  let entry : Modules.Inst := ⟨.decl ⟨[], []⟩ "run", [], []⟩
  let selected := ReadRecords.calledInstance given.modules b.parts.typed
  unless selected entry c.site == some key && selected applied gap.site == some key &&
      selected entry gap.site == none && selected applied c.site == none do
    throw (IO.userError s!"direct {repr (selected entry c.site)}, bound {repr (selected applied gap.site)}")
  unless b.parts.instances.contains applied && direct == "pkg::a::probe(p: &x);" &&
      c.caller == "main" && t.name == b.parts.name key && !t.waits &&
      (t.kind matches .host _ ["p"] false) &&
      gaps == [(.boundCall, call ++ "(slot: x);")] && (typingRefusals src).isEmpty do
    throw (IO.userError s!"instances {repr b.parts.instances}, direct {direct} {c.caller} {t.name}, gaps {repr gaps}, typing {typingRefusals src}")

#eval checkHostSites false
#eval checkHostSites true

end Kernel.ReadProgram.Fixtures
