import Fixtures.EntryArguments
import Fixtures.Review2173ReadingDefs

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
local instance : DecidableEq Ty := Ty.decEq

def formal : List Modules.STok := [.lit "reads",.binder "#0",.lit "writes",.binder "#1"]

def reverseEffects : List Modules.STok := [.lit "reads",.binder "#1",.lit "writes",.binder "#0"]

def moved (moveIt : Bool) := bundle ("fn main(a: Array<Box<u64>, 2>, b: Array<u64, 2>) -> result: u64 pure {
" ++ (if moveIt then "  let c = move a;
" else "") ++ "  let i = 0_u64;
  return b[i];
}
")

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
local instance : DecidableEq Ty := Ty.decEq

def argStart : EntryStart :=
  let x : Owned := .int 64 false 7
  let y : Owned := .agg true 0 (.full x .nil)
  { args := [("a",.owned (.fullArray [y,y])),("b",.owned (.fullArray [x,x]))] }

def atReturn (moves : Bool) := Id.run do
  let p := moved moves
  let r := project (inputs p none 64) p
  let some b := r.calls.points.bodies.prog[0]? | return none
  let mut m := (R p).startOf p argStart
  for _ in [:(if moves then 2 else 1)] do
    let some next := stepBy r.code {} m [] | return none
    m := next
  let some st := m.strand? [] | return none
  let some f := st.frames.head? | return none
  let some (i,j) := r.code.nodeOf r.calls.points.bodies f.point | return none
  let q : Query Ty := .ltLen (.at 0) ⟨.binding "a",[]⟩
  let ready := st.pending.isEmpty && m.ended.isNone && (match st.mode with | .run => true | _ => false)
  let typed := b.params.all fun (n,t,_) => (argStart.args.lookup n).any fun h =>
    match h with
    | .owned x => startValue r.calls.cells [] (fun _ => Ty.unit) t x
    | _ => false
  return some (typed,SafetyControls.entryChecked (R p) p argStart,ready,i,j,r.proves i j q,
    ArrivalValues.generated r.calls.cells (r.proves i) b j q, wordAt m.store (.binding f.act "a") Layout.len,
    q.holds r.calls.cells (fun _ => 0) m.store f.act)

end Review2173

namespace Review2173
open Kernel
local instance : DecidableEq Ty := Ty.decEq

theorem noAnswers {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {node : P → Option (Nat × Nat)}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {i j : Nat}
    (ready : RunningFrame c env m s st f) (mapped : node f.point = some (i,j))
    (yes : pr i j (.ltLen (.at 0) ⟨.binding "a",[]⟩) = true)
    (gone : wordAt m.store (.binding f.act "a") Layout.len = none)
    (val : Machine P → Frame P → Valuation) :
    ¬ StateAnswersAt c env tc pr node val m := by
  intro law
  have h := law s st f i j ready mapped _ (KeyVals.refl _) _ rfl yes
  simp [Query.holds, lenOf, concretize, rootSel, gone] at h

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram ProgramReader
local instance : DecidableEq Ty := Ty.decEq

theorem argFormed : argStart.Formed :=
  OwnFixture.EntryArguments.formed_of_check (by decide +kernel)

def badAtFrame (c : Started SiteCode) (pr : Nat → Nat → Query Ty → Bool)
    (node : SourcePt → Option (Nat × Nat)) : Bool :=
  match stepBy c {} (Machine.start c) [] with
  | none => false
  | some u =>
    match stepBy c {} u [] with
    | none => false
    | some m =>
      match m.ended, m.strand? [] with
      | none, some st =>
        match st.mode, st.pending, st.frames with
        | .run, [], f :: _ =>
          node f.point == some (0,2) &&
          pr 0 2 (.ltLen (.at 0) ⟨.binding "a",[]⟩) &&
          (wordAt m.store (.binding f.act "a") Layout.len).isNone
        | _, _, _ => false
      | _, _ => false

theorem obstruction (c : Started SiteCode) (pr : Nat → Nat → Query Ty → Bool)
    (node : SourcePt → Option (Nat × Nat)) (tc : TypeCells Ty)
    (bad : badAtFrame c pr node = true) :
    ∃ m, Reaches c {} (Machine.start c) m ∧ ∀ val, ¬ StateAnswersAt c {} tc pr node val m := by
  unfold badAtFrame at bad
  split at bad
  · contradiction
  rename_i u first
  split at bad
  · contradiction
  rename_i m second
  split at bad
  · rename_i st alive strand
    split at bad
    · rename_i f rest mode pending frames
      obtain ⟨⟨site,yes⟩,gone⟩ := Bool.and_eq_true_iff.mp bad |>.imp_left Bool.and_eq_true_iff.mp
      have reach : Reaches c {} (Machine.start c) m :=
        .step _ u _ (.strand []) first (.step _ m _ (.strand []) second (.refl _))
      have run : RunningFrame c {} m [] st f := ⟨reach,alive,strand,pending,mode,rest,frames⟩
      exact ⟨m,reach,noAnswers run (eq_of_beq site) yes (Option.isNone_iff_eq_none.mp gone)⟩
    · contradiction
  · contradiction

end Review2173
