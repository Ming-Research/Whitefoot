import Fixtures.Review2173Probes

namespace ProgramReader.ReferenceStart
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def source := bundle "fn main(a: &u64) -> result: unit pure {
  return unit;
}
"

def start : EntryStart where
  caller := [("x",.int 64 false 7)]
  args := boundArgs ["a"] [("a",.ref (.binding ([],0) "x"))]

theorem formed : start.Formed := OwnFixture.EntryArguments.formed_of_check (by decide +kernel)
#guard checksPass (R source) source && SafetyControls.entryChecked (R source) source start

local instance entryTyEq : DecidableEq Ty := Ty.decEq

def argument : CodePath := ⟨.binding "x",[]⟩

def outsideCall (tc : TypeCells Ty) : EntryCall Ty where
  site := { callee := "main", args := [.ref [argument]] }
  state := { tc, pr := fun _ => false, opened := []
             resolve := fun a => if a.steps.isEmpty then some (.path ⟨a.root,[]⟩) else none }
  val := fun _ => 0
  act := ([],0)
  passed := fun _ => argument

section
variable [TypeSys Ty]

def check (r : Realization Ty SourcePt) (c : Started SiteCode) (prog : Prog Ty RelClause) : Bool :=
  let e := outsideCall (r.states "main" 0).tc
  r.site (Code.entry c) == some ("main",0) &&
    (prog.fn? "main").any fun f => f.body.isSome &&
      (comparedCovers f.boundary).isEmpty &&
      heldWellFormed ((Machine.start c : Machine SourcePt).store.recall (Machine.start c).store e.act) e.act &&
      (eff5Check (e.state.withRow (Boundary.outside : Boundary Ty RelClause)) f.boundary e.site).isNone

theorem witness {r : Realization Ty SourcePt} {c : Started SiteCode} {prog : Prog Ty RelClause}
    (pass : check r c prog = true) :
    EntryCallMade c prog r (outsideCall (r.states "main" 0).tc) := by
  obtain ⟨site,rest⟩ := Bool.and_eq_true_iff.mp pass
  intro fn f b j node
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (node.site.symm.trans (eq_of_beq site)))
  rw [node.fn] at rest
  simp only [Option.any_some,Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at rest
  obtain ⟨⟨⟨_,empty⟩,held⟩,judged⟩ := rest
  refine ⟨judged,fun _ h => by contradiction,?_,⟨held,?_⟩,
    fun _ => .inl ⟨"x",rfl⟩,rfl,?_,rfl,?_,?_⟩
  · intro y paths found
    unfold Boundary.argument at found
    obtain ⟨i,_,get⟩ := Option.bind_eq_some_iff.mp found
    change [CallArg.ref [argument]][i]? = _ at get
    cases i with
    | zero => cases get; exact List.mem_singleton_self _
    | succ i => simp at get
  · intro w cv x u mem
    rw [empty] at mem
    contradiction
  · intro y l hit
    change some (Loc.path (⟨.binding "x",[]⟩ : RPlace Ty)) = some l at hit
    cases hit
    simp [PlainSteps, Loc.allSteps]
  · intro a l hit
    simp only [outsideCall] at hit
    split at hit <;> cases hit
    rfl
  · intro w cv q x ts l' _ mem
    rw [empty] at mem
    contradiction
end

def view (p : SourceProgram) : Realization Ty SourcePt where
  site := ((R p).layout p).site
  entry := ((R p).layout p).entry
  states := (R p).nodeStates p
  val := fun _ _ _ => 0
  variantOf := L3.variantOf (project (inputs p none 64) p).built.inv
  okTag := L3.okTag
  errTag := L3.errTag

#guard let a := R source
       letI := a.bodyTypes source
       check (view source) (a.started source start formed) (a.functions source)

end ProgramReader.ReferenceStart
