import Whitefoot.RowPrefix
import Whitefoot.SourceRowsProof

namespace Kernel.MemberEntry

/-- Replace the continuation by a control naming the actual operands.
Before reaching it the two rows take the same reads and consumptions. -/
inductive Arguments (k : List Held → Row SourcePt) : Row SourcePt → Row (List Held) → Prop where
  | done (hs) : Arguments k (k hs) (.finish (.goto hs))
  | outside (why) : Arguments k (.outside why) (.outside why)
  | read (p) {f : Held → Row SourcePt} {g : Held → Row (List Held)} (rest : ∀ h, Arguments k (f h) (g h)) :
      Arguments k (.read p f) (.read p g)
  | consume (p) {f : Held → Row SourcePt} {g : Held → Row (List Held)} (mark : Bool) (rest : ∀ h, Arguments k (f h) (g h)) :
      Arguments k (.consume p f mark) (.consume p g mark)

variable {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {args : List Tree}
  {k : List Held → Row SourcePt} {s t : Store} {events : List RowEvent} {why : String}
  {start row : Row SourcePt} {marked : Row (List Held)}

theorem arguments :
    Arguments k (withAtoms prm src act scope fuel args k)
      (withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs))) := by
  have rel : OperandRelation (Arguments k) :=
    ⟨Arguments.outside, Arguments.read, Arguments.consume⟩
  exact rel.atoms prm src act scope fuel args _ _ Arguments.done

/-- At any cut retain the matching operand instruction, or the complete
list together with the exact suffix already taken in the continuation. -/
theorem Arguments.cut (same : Arguments k start marked) (path : RowPrefix r start s row t events) :
    (∃ rest, RowPrefix r marked s rest t events ∧ Arguments k row rest) ∨
      ∃ hs u pre suffix, events = pre ++ suffix ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧ RowPrefix r (k hs) u row t suffix := by
  induction path with
  | entry => exact .inl ⟨_, .entry, same⟩
  | @step cur now acc access added next after_ _ move ih =>
    rcases ih with ⟨rest,before,matchRow⟩ | ⟨hs,u,pre,suffix,rfl,before,afterCut⟩
    · cases matchRow with
      | done hs =>
        exact .inr ⟨hs,now,acc,added,rfl,before,by
          simpa only [List.nil_append] using (RowPrefix.step .entry move)⟩
      | outside => cases move
      | @read p f g tail =>
        cases move with
        | read ha hd hg => exact .inl ⟨_, before.step (.read (k := g) ha hd hg), tail _⟩
      | @consume p f g mark tail =>
        cases move with
        | consume ha hd hg hp => exact .inl ⟨_, before.step (.consume (k := g) ha hd hg hp), tail _⟩
    · exact .inr ⟨hs,u,pre,suffix ++ added,List.append_assoc _ _ _,before,afterCut.step move⟩

theorem Arguments.outsideCut (same : Arguments k start marked)
    (path : RowPrefix r start s (.outside why) t events) :
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        RowPrefix r (k hs) u (.outside why) t rest := by
  rcases same.cut path with ⟨rest,atRest,rel⟩ | complete
  · generalize eq : Row.outside (P := SourcePt) why = stopped at rel
    cases rel with
    | done hs => exact .inr ⟨hs,t,events,[],(List.append_nil _).symm,atRest,by rw [← eq]; exact .entry⟩
    | outside => cases eq; exact .inl atRest
    | read | consume => contradiction
  · exact .inr complete

theorem argumentsOutside
    (path : RowPrefix r (withAtoms prm src act scope fuel args k) s (.outside why) t events) :
    let marked := withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs))
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        RowPrefix r (k hs) u (.outside why) t rest :=
  arguments.outsideCut path

/-- Relocate only the operand accesses. The marker records the values
passed to the original continuation before the member relocates its row. -/
def argumentHomes (w : MemberAt) (own : ActId) : Row (List Held) → Row (List Held)
  | .read p k => .read (w.place own p) fun h => argumentHomes w own (k h)
  | .consume p k mark => .consume (w.place own p) (fun h => argumentHomes w own (k h)) mark
  | row => row

theorem Arguments.member (same : Arguments k start marked) (w : MemberAt) (own : ActId) :
    Arguments (fun hs => w.row own (k hs)) (w.row own start) (argumentHomes w own marked) := by
  induction same with
  | done hs => exact .done hs
  | outside why => exact .outside why
  | read p _ ih => exact .read (w.place own p) ih
  | consume p mark _ ih => exact .consume (w.place own p) mark ih

#print axioms Arguments.cut
#print axioms argumentsOutside
#print axioms Arguments.member

end Kernel.MemberEntry
