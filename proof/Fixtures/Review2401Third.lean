import Whitefoot.SyntaxProof.RenderInverseLayout
import Fixtures.Review2401Variants

namespace Probe.Review2401Third
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures Probe.Review2401Programs

theorem laid (acc : String) (prev : Option Kernel.Piece) (ps : List Kernel.Piece) :
    bytesOf (layoutText acc prev ps) ≠ [] := by
  induction ps generalizing acc prev with
  | nil => rw [layoutText, bytesOf, String.toList_append]; simp
  | cons a rest ih => rw [RenderInv.layoutText_cons]; exact ih _ _

theorem rejectEmpty {src : SourceProgram} {f : Modules.FileId} {k : RecordKind}
    (empty : (f,k,[]) ∈ src.records) (R : Reader) : ¬ R.Accepts src := by
  intro accepted
  obtain ⟨tree,_,_,can,_⟩ := accepted.records _ empty
  exact laid "" none (renderItems none (forest tree)) (beq_iff_eq.mp can)

theorem pairImpossible (R : Reader) : ¬ R.Accepts pair := by
  apply rejectEmpty (f := (["a"], "a.wf")) (k := .source)
  exact List.mem_of_getElem? (i := 4) rfl

#print axioms pairImpossible

def badRecords (p : SourceProgram) := p.records.filterMap fun (file,kind,bytes) =>
  match judgeRecord kind bytes with
  | .derived tr _ => if canonical tr bytes && (giveFailures tr).isEmpty then none else some file
  | _ => some file

def moduleVerdict (p : SourceProgram) : String :=
  match Modules.Fixtures.runProbeAt given.fuel (ReadRecords.readProgram p) with
  | .accept => "accept"
  | .reject r => r.rule
  | _ => "other"

def canonicalEmpty (src : SourceProgram) : SourceProgram :=
  {src with records := src.records.map fun (f,k,bs) => (f,k,if bs.isEmpty then [10] else bs)}

#guard badRecords pair == [(["a"], "a.wf"), (["b"], "module.wfm"), (["b"], "b.wf")]
#guard moduleVerdict pair == "MOD-8"
#guard (badRecords (canonicalEmpty pair)).isEmpty && moduleVerdict (canonicalEmpty pair) == "MOD-8"
open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)

#eval inspect (ranges "4_u64") [] 0 [3] (arr := true)
#eval inspect (ranges "2_u64") [] 0 [1] (arr := true)
#eval inspect (canonicalEmpty pair) [[0]] 2 [1,1]

open Kernel.MemberEntry
section
variable {R : Reader} {src start received env m b y k fn args dest ps q}
    {w : Witness R} (c : HostCut w src start received env m b y k fn args dest ps q)

theorem emptyRange {roots holes base keys u ty} (own : R.ownType src u = some ty) :
    BirthSelection c roots holes (.range base [] keys) u := by
  letI := R.bodyTypes src
  refine ⟨.elems base [],ty,rfl,own,?_,?_⟩
  · rintro ⟨z,h,_⟩
    cases h
  · intro z h
    cases h

theorem repeated {roots holes base keys u p z} (miss : c.child.reached z = z) :
    ¬ BirthSelection c roots holes (.range base [p,z,p] keys) u := by
  intro born
  have good := Review2401Again.rangeInput c born ⟨z, by simp, miss⟩
  simp [rangeHeldOk,distinctPlaces] at good

-- With every member redirected the storage hypothesis alone cannot pin
-- the logical base. The executing expression is still fixed by the cut.
theorem allRedirected {roots holes base es keys u}
    (born : BirthSelection c roots holes (.range base es keys) u)
    (hit : ∀ z ∈ es, c.child.reached z ≠ z) (other : RunBase) :
    BirthSelection c roots holes (.range other es keys) u := by
  letI := R.bodyTypes src
  obtain ⟨sel,ty,eq,own,_,stored⟩ := born
  cases eq
  refine ⟨.elems other es,ty,rfl,own,?_,stored⟩
  rintro ⟨z,h,same⟩
  exact (hit z h same).elim

end

def statuses : SourceProgram :=
  let std := Modules.Reader.stdDir
  inputOf (.bundle [mainFile]) [[],std,std ++ ["process"]]
    [(mainFile,"fn main() -> result: unit pure {
  let a = std::process::exit_status(code: 2_u8);
  let b = std::process::exit_status(code: 4_u8);
  return unit;
}
"), ((std,"modules.wfg"),"pkg::process: [];\n"),
     (libFile "process" "module.wfm","public opaque nocopy struct ExitStatus {\n}\n\npublic fn exit_status(code: u8) -> result: ExitStatus pure doc \"Returns the status that reports code when the entry returns it or exit_now ends the execution with it.\";\n")]


#guard statuses.binds && (badRecords statuses).isEmpty && moduleVerdict statuses == "accept"
#eval inspect statuses [] 0 [0,0]

-- Implementing the pending function changes the kind of the two calls.
def implemented : SourceProgram :=
  let p := canonicalEmpty pair
  {p with records := p.records.map fun (f,k,bs) => (f,k,
    if f == (["a"],"a.wf") then bytesOf "fn probe(p: &u64) -> result: u64 writes(p) {\n  return 0_u64;\n}\n"
    else bs)}

def hostCount (src : SourceProgram) : Option Nat := do
  let r ← (readParallel given src).toOption
  return (r.outer.calls.filter fun c =>
    (r.code.base.params.target c.caller c.offset).any fun t => t.kind matches .host ..).length

#guard (badRecords implemented).isEmpty && moduleVerdict implemented == "accept" &&
  (typingRefusals implemented).isEmpty && hostCount implemented == some 0 &&
  hostCount (canonicalEmpty pair) == some 2

def meters : SourceProgram :=
  let std := Modules.Reader.stdDir
  inputOf (.bundle [mainFile]) [[],std,std ++ ["process"]]
    [(mainFile,"fn main(c: &std::process::MemoryMeter, d: &std::process::MemoryMeter) -> result: unit writes(c), writes(d) {
  let a = std::process::heap_in_use(meter: c);
  let b = std::process::heap_in_use(meter: d);
  return unit;
}
"), ((std,"modules.wfg"),"pkg::process: [];\n"),
     (libFile "process" "module.wfm","public opaque nocopy struct MemoryMeter {\n}\n\npublic fn heap_in_use(meter: &MemoryMeter) -> bytes: u64 writes(meter) doc \"Returns the program heap bytes counted as specified by PRE-2.\";\n")]

#guard meters.binds && (badRecords meters).isEmpty && moduleVerdict meters == "accept" &&
  (typingRefusals meters).isEmpty && hostCount meters == some 2
-- A successful call reading alone does not demonstrate a permitted launch.
#eval (readParallel given meters).toOption.map fun r =>
  (r.unread.length, (hostLinks r).length, (linkedCode r).sites.map (·.first))

-- The linked application needs only the function list to be unchanged.
theorem anyHost {src : SourceProgram} {g : ReadProgram.Given} {R : Reader} {r : ReadProgram.Parallel}
    (read : readParallel g src = .ok r) (linked : (R.source src).fns = r.code.base.source.fns)
    {entry : EntryStart} {received : entry.Formed} {env : Env} {m b : Machine SourcePt}
    {y : StrandId} {k : MemberKey}
    (w : Witness R) (accepted : R.Accepts src)
    (checks : WaitPoints.Checks (R.code src) (R.typing src)) (tells : ViewsTellWaits (R.code src) (R.views src))
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src entry received) env (fun v => ¬ Race v.trace ∧ Prior v) m)
    (launch : LaunchPreparation w src entry received env m b y k)
    (typed : ∀ a u, R.ownType src a = some u → ∀ v, (R.setting src).typed v a = fitsTy (R.cells src) u v)
    (history : HostHistory w src entry received env m b y k) :
    HostAtFinish w src entry received env m b y k := by
  refine sourceHostOperandsOfSingleLet w accepted checks tells names past ?_ launch typed history
  let raw : Reader := { R with
    source := fun _ => r.code.base.source
    params := fun _ => r.code.base.params
    sites := fun _ => r.code.sites }
  intro name fn pos pi h
  unfold Source.fn? at h
  rw [linked] at h
  exact SingleLet.ofParallel (R := raw) read rfl name fn pos pi h

#print axioms anyHost
end Probe.Review2401Third
