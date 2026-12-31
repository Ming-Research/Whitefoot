import Fixtures.Review2401Programs
import Fixtures.Review2401
import Fixtures.SuppliedSites

-- Positive control for an existing program with ordinary linked host declarations.
#guard SuppliedSites.hostExecution true == some true

namespace Probe.Review2401Variants
open Kernel Kernel.MemberEntry Kernel.SafetyControls
private def a := Place.binding ([],0) "logical"
private def b := Place.binding ([0],0) "physical"
private def extra := Place.binding ([0],0) "other"
private def z := a.below (Layout.slotPath 1)
private def x := a.below (Layout.slotPath 0)
private def ch : Strand SourcePt := {id := [0], frames := [], member := true, redirect := [({toPlace := a},b)]}
private def byte := MT.owned (.int 8 false)
private def v := Owned.int 8 false 7
private def s : Store := {acts := [([],0),([0],0)], roots := [(b.root,.owned (.fullArray [v,v]))]}
private def missing : Store := {s with roots := [(a.root,.owned (.fullArray [v,v])),(b.root,.owned (.fullArray [v]))]}
private theorem ok : typedHeld rangeSetting (.owned v) byte = true := by decide +kernel

#guard missing.placeExists z && !missing.placeExists (ch.reached z)
example : ¬ HostSlots rangeSetting ch (ch.reached z) byte [] missing := by
  intro h
  have bad : false = true := (h v ok).1
  cases bad

-- The first put leaves the destination intact. The second destroys it.
example : ¬ HostSlots rangeSetting ch (ch.reached z) byte [(extra,byte),(a,byte)] s := by
  intro h
  let u := s.setRoot extra.root (some (.owned v))
  have more := (h.2 v ok).2 u rfl
  have last := (more.2 v ok).2 (u.setRoot b.root (some (.owned v))) rfl
  have bad : false = true := (last v ok).1
  cases bad

example : HostSlots rangeSetting ch (ch.reached z) byte [(x,byte),(x,byte),(x,byte)] s := by
  apply HostSlots.ofOrdered
  · exact fun _ _ => ⟨rfl,rfl,rfl⟩
  · intro y hy
    simp at hy
    subst y
    exact fun _ _ => ⟨rfl,rfl,rfl⟩
  · intro y hy
    simp at hy
    subst y
    exact fun _ => Nat.le_refl _
  · simp [List.pairwise_cons]
end Probe.Review2401Variants
namespace Kernel.ReadProgram.Fixtures

/-- The direct call and the application of the generic caller use the
same declaration without a body. Only the formal names its input lane. -/
private def hostTwice (member : Bool) : SourceProgram :=
  let (decl, formal, call, actual) := if member then
    ("interface Gate {\n  fn op(lane: &u64) -> result: u64 writes(lane);\n}\n" ++
     "binding Chosen : Gate {\n  op = pkg::a::query;\n}\n",
     "interface Gate", "Gate::op", "Chosen")
    else ("", "fn op(lane: &u64) -> result: u64 writes(lane)", "op", "fn pkg::a::query")
  modules (decl ++
    "fn apply<" ++ formal ++ ">(x: &u64) -> result: u64 writes(x) {\n" ++
    "  let y = " ++ call ++ "(lane: x);\n  return y;\n}\n" ++
    "fn run() -> result: unit pure {\n  let x = 1_u64;\n" ++
    "  let a = pkg::a::query(p: &x);\n  let b = apply::<" ++ actual ++
    ">(x: &x);\n  return unit;\n}\n")
    "public fn query(p: &u64) -> result: u64 writes(p) doc \"Asks.\";\n" "" "" ""

/-- Check the caller's actual instance before inspecting the missing
boundary. A failure to instantiate the generic is a different failure. -/
private def checkHostSites (member : Bool) : IO Unit := do
  let src := hostTwice member
  let b := builtOf given src
  let o := outerOf b
  let key : Modules.Inst := ⟨.decl moduleA "query", [], []⟩
  let applied : Modules.Inst := ⟨.decl ⟨[], []⟩ "apply", [], [key]⟩
  let [c] := o.calls | throw (IO.userError s!"outer calls: {o.calls.length}, instances: {repr b.parts.instances}")
  let some t := (rowInputs b o (selectedOf b)).target c.caller c.offset
    | throw (IO.userError "missing direct target")
  let direct := lineAt src c.site
  let gaps := o.unread.map fun u => (u.form, lineAt src u.site)
  let call := if member then "Gate::op" else "op"
  let [gap] := o.unread | throw (IO.userError s!"unexpected gaps {repr gaps}")
  let entry : Modules.Inst := ⟨.decl ⟨[], []⟩ "run", [], []⟩
  let selected := ReadRecords.calledInstance given.modules b.parts.typed
  unless selected entry c.site == some key && selected applied gap.site == some key &&
      selected entry gap.site == none && selected applied c.site == none do
    throw (IO.userError s!"direct {repr (selected entry c.site)}, bound {repr (selected applied gap.site)}")
  unless b.parts.instances.contains applied && direct == "pkg::a::query(p: &x);" &&
      c.caller == "main" && t.name == b.parts.name key && !t.waits &&
      (t.kind matches .host _ ["p"] false) &&
      gaps == [(.boundCall, call ++ "(lane: x);")] && (typingRefusals src).isEmpty do
    throw (IO.userError s!"instances {repr b.parts.instances}, direct {direct} {c.caller} {t.name}, gaps {repr gaps}, typing {typingRefusals src}")

#eval checkHostSites false
#eval checkHostSites true

end Kernel.ReadProgram.Fixtures

namespace Probe.Review2401Variants
open Kernel ReadProgram

theorem linkedAccessBarred {R : Reader} {src given r} (ctx : MemberCtx)
    (read : readParallel given src = .ok r) (same : R.code src = r.code)
    (source : ctx.src = R.source src) (pos : SPos) (entry : Bool) (call : Tree)
    (m : Member SitePlace) (listed : ctx.linkedRow pos entry call ⊆ m.accesses) :
    m.barred r.judges = true := by
  rw [Probe.Review2401Again.noLinkedRow ctx read same source pos entry call] at listed
  have barred : r.judges.writesHandle m = true :=
    List.any_eq_true.mpr ⟨unresolvedWrite,listed List.mem_cons_self,rfl⟩
  simp [Member.barred,barred]

#print axioms linkedAccessBarred
end Probe.Review2401Variants
