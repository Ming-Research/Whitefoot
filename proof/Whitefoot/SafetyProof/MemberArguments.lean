import Whitefoot.DescribeProof.Expressions.Operations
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

namespace Kernel.MemberEntry
open DescribeProof

/-- Use the operation decomposition shared by infix, truth and call
expressions. Relocating accesses does not change the operation key or
the order in which its argument values reach the continuation. -/
theorem operationOutside {r : StrandReach} {prm : RowParams} {src : Source} {act own : ActId}
    {scope : List (String × String)} {fuel : Nat} {args : List Tree} {w : MemberAt}
    {name : String} {targs : List String} {k : Held → Row SourcePt}
    {s t : Store} {events : List RowEvent} {why : String}
    (path : RowPrefix r (w.row own (withAtoms prm src act scope fuel args
      (fun hs => operated prm name targs hs k))) s (.outside why) t events) :
    let marked := argumentHomes w own
      (withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs)))
    (∀ hs u pre, RowPrefix r marked s (.finish (.goto hs)) u pre →
      ∃ vs v, ownedAll hs = some vs ∧ prm.operation name targs vs = .ok v) →
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest vs v, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        ownedAll hs = some vs ∧ prm.operation name targs vs = .ok v ∧
        RowPrefix r (w.row own (k (.owned v))) u (.outside why) t rest := by
  intro marked domain
  rcases (arguments.member w own).outsideCut path with before | ⟨hs,u,pre,rest,eq,cut,after⟩
  · exact .inl before
  obtain ⟨vs,v,owned,computed⟩ := domain hs u pre cut
  have result : operated prm name targs hs k = k (.owned v) := by
    simp only [operated, owned, computed, fromResult]
  rw [result] at after
  exact .inr ⟨hs,u,pre,rest,vs,v,eq,cut,owned,computed,after⟩

/-- Domain evidence is requested only at the actual cut and in source
operand order. A later failure must belong to the continuation. -/
theorem infixOutside {r : StrandReach} {prm : RowParams} {src : Source} {act own : ActId}
    {scope : List (String × String)} {fuel : Nat} {e a op b : Tree} {w : MemberAt}
    {k : Held → Row SourcePt} {s t : Store} {events : List RowEvent} {why : String}
    (kids : e.kids = [a, .node "infix_tail" [op,b]])
    (path : RowPrefix r (w.row own (withExpr prm src act scope fuel e k)) s (.outside why) t events) :
    let marked := argumentHomes w own
      (withAtoms prm src act scope fuel [a,b] (fun hs => Row.finish (.goto hs)))
    let name := String.join (op.tokens.map (·.text))
    (∀ hs u pre, RowPrefix r marked s (.finish (.goto hs)) u pre →
      ∃ vs v, ownedAll hs = some vs ∧ prm.operation name [] vs = .ok v) →
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest vs v, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        ownedAll hs = some vs ∧ prm.operation name [] vs = .ok v ∧
        RowPrefix r (w.row own (k (.owned v))) u (.outside why) t rest := by
  have shape : withExpr prm src act scope fuel e k = withAtoms prm src act scope fuel [a,b]
      (fun hs => operated prm (String.join (op.tokens.map (·.text))) [] hs k) := by
    unfold withExpr
    rw [kids] <;> rfl
  rw [shape] at path
  exact operationOutside path

/-- Literal operands may expose an operation failure at entry. -/
theorem literalOutside {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {e a op b : Tree} {x y : Tok}
    {k : Held → Row SourcePt} {s : Store} {why : String} {l h : Owned}
    (kids : e.kids = [a, .node "infix_tail" [op,b]])
    (left : a.kids = [.leaf x]) (right : b.kids = [.leaf y])
    (lv : literalValue x = .ok l) (rv : literalValue y = .ok h)
    (outside : prm.operation (String.join (op.tokens.map (·.text))) [] [l,h] = .error why) :
    RowPrefix r (withExpr prm src act scope (fuel+1) e k) s (.outside why) s [] := by
  simp only [withExpr, kids, withAtoms, withAtom, left, right, lv, rv, ownedAll,
    Option.map_some, outside, fromResult]
  exact .entry

#print axioms operationOutside
#print axioms infixOutside
#print axioms literalOutside

end Kernel.MemberEntry
