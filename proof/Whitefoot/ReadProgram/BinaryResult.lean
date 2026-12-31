module

public import Whitefoot.ReadProgram.RowFit
public import Whitefoot.ReadProgram.Admission
public import Whitefoot.ReadProgram.Calls

/-! # Integer infix results do not require a successful closed lookup

An instance may violate a bound on an integer type parameter. A successful
evaluation itself puts both operands at the same concrete integer type.
-/

@[expose] public section


namespace Kernel.ReadProgram.Laws
open L3

def integerResult : Op → Option (Ty → Ty)
  | .add | .sub | .mul | .div | .rem | .addWrap | .subWrap | .mulWrap
  | .addSat | .subSat | .mulSat => some id
  | .lt | .le | .gt | .ge | .addDefined | .subDefined | .mulDefined | .divDefined
  | .remDefined => some fun _ => Ty.bool
  | .addChecked | .subChecked | .mulChecked => some fun t => Ty.result t Ty.overflow
  | .divChecked | .remChecked => some fun t => Ty.result t Ty.divError
  | _ => none

set_option maxHeartbeats 1200000 in
theorem binary {op : Op} {res : Ty → Ty} (h : integerResult op = some res) :
    ∃ row, op.rows = [row] ∧ row.admits = admitsInt2 res ∧
      ∀ vs, (row.decode op [] vs).isSome = (int2? vs).isSome := by
  cases op <;> cases h <;> exact ⟨_,rfl,rfl,fun _ => rfl⟩

private theorem intTypes {I : ChapterInput} {ts : List Ty} {vs : List Owned}
    (fit : allFit I.cells ts vs = true) (read : (int2? vs).isSome = true) :
    ∃ t, ts = [t,t] ∧ isIntegerTy [] t = true := by
  obtain ⟨⟨t,x,y⟩,decoded⟩ := Option.isSome_iff_exists.mp read
  obtain ⟨rfl,_,_⟩ := int2?_some decoded
  rcases ts with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> simp only [allFit,Bool.and_eq_true] at fit
  · contradiction
  · exact (Bool.false_ne_true fit.2).elim
  · have left := ChapterInput.int_type (I := I) (ty := .owned a)
      (b := t.bits) (s := t.signed) (z := x) fit.1
    have right := ChapterInput.int_type (I := I) (ty := .owned b)
      (b := t.bits) (s := t.signed) (z := y) fit.2.1
    cases left; cases right
    exact ⟨_,rfl,by simp [isIntegerTy,IntTy.ofShape?_self]⟩
  · exact (Bool.false_ne_true fit.2.2).elim

def arithmeticLookup (I : ChapterInput) : Lookup := fun name args ts =>
  match OpFamily.ofSpelling? name, args with
  | some (.op o), [] =>
    match integerResult o with
    | some res => ts.head?.map res
    | none => scalarLookup I name [] ts
  | _, _ => scalarLookup I name args ts

private theorem arithmeticFits {I : ChapterInput} (inv : ProgramInventory I.inv) :
    ResultsFit (arithmeticLookup I) I := by
  intro name args ts t vs w answer fit value
  apply scalarResults inv name args ts t vs w _ fit value
  unfold arithmeticLookup at answer
  split at answer
  · rename_i op family
    split at answer
    · rename_i res result
      obtain ⟨row,rows,admits,decode⟩ := binary result
      have success : (row.decode op [] vs).isSome = true := by
        apply Decidable.byContradiction
        intro bad
        have empty : (row.decode op [] vs).isSome = false := by simpa using bad
        have no : op.apply [] vs = none := by
          simp [Op.apply,rows,empty]
        have domain : op.domainAt [] vs = none := by
          simp [Op.domainAt,rows,empty]
        simp [tableOperation,family,no,domain,List.mapM_nil] at value
      obtain ⟨a,rfl,integer⟩ := intTypes (I := I) fit ((decode vs).symm.trans success)
      unfold scalarLookup
      simp [family,Op.select?,rows,admits,admitsInt2,selfArg,integer] at answer ⊢
      exact ⟨(Ty.beq_iff a a).mpr rfl,answer⟩
    · exact answer
  · exact answer

/-- Equality produces a truth value even if the written type argument
fails its bound. Neither the operation table nor its typing is changed. -/
def resultLookup (I : ChapterInput) : Lookup := fun name args ts =>
  match OpFamily.ofSpelling? name with
  | some (.op o) =>
    if o = .eq ∨ o = .ne then some Ty.bool else arithmeticLookup I name args ts
  | _ => arithmeticLookup I name args ts

theorem resultFits {I : ChapterInput} (inv : ProgramInventory I.inv) :
    ResultsFit (resultLookup I) I := by
  intro name args ts t vs w answer fit value
  unfold resultLookup at answer
  split at answer
  · rename_i op family
    split at answer
    · rename_i eq
      cases answer
      have rows : op.rows = [rowEq] := by rcases eq with rfl | rfl <;> rfl
      unfold tableOperation at value
      simp only [family] at value
      split at value <;> try contradiction
      rename_i tys types
      cases h : op.apply tys vs with
      | none =>
        cases d : op.domainAt tys vs <;> simp [h,d] at value
        split at value <;> contradiction
      | some v =>
        simp [h] at value
        subst v
        unfold Op.apply at h
        rw [rows,List.find?_cons] at h
        cases decode : (rowEq.decode op tys vs).isSome <;> rw [decode] at h
        · cases h
        obtain ⟨data,_,_,rfl⟩ := ScalarRow.eval_some (row := rowEq) (o := op) (targs := tys) (vs := vs) h
        simp only [rowEq]
        split <;> exact truthFits inv _
    · exact arithmeticFits inv name args ts t vs w answer fit value
  · exact arithmeticFits inv name args ts t vs w answer fit value

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws
open Modules

private theorem resultSubst {op : Op} {res : Ty → Ty} (shape : integerResult op = some res)
    (ts : List Ty) (cs : List CArg) (fs : List FnTy) (a : Ty) :
    (res a).subst ts cs fs = res (a.subst ts cs fs) ∧ ¬ (op = .eq ∨ op = .ne) := by
  cases op <;> cases shape <;> exact ⟨rfl,by simp⟩

private theorem runBind {α β : Type} (x : TM α) (k : α → TM β) (s : TState) :
    (Id.run ((x >>= k).run s)).1 = (Id.run ((k (Id.run (x.run s)).1).run (Id.run (x.run s)).2)).1 := rfl

/-- The integer infix result from the actual record, including a generic
record. Only the original left atom must be identified after expansion. -/
theorem recordedResult {cx : TCtx} {pt : Point} {l r : AtomW} {site : Site} {name : String}
    {op : Op} {res : Ty → Ty} {m : MT} (family : OpFamily.ofSpelling? name = some (.op op))
    (shape : integerResult op = some res)
    (written : exprMT cx pt (.infix name l r site) = some m)
    (ts : List Ty) (cs : List CArg) (fs : List FnTy) :
    ∃ a, exprMT cx pt (.atom l) = some (.owned a) ∧
      m.subst ts cs fs = .owned (res (a.subst ts cs fs)) := by
  unfold exprMT at written ⊢
  rw [exprTy,runBind,runBind] at written
  rw [exprTy]
  split at written <;> try contradiction
  rename_i a b left right
  split at written
  · cases written
  · obtain ⟨out,lookup,rfl⟩ := Option.map_eq_some_iff.mp written
    obtain ⟨row,rows,admits,_⟩ := binary shape
    simp [opRowType,family,Op.select?,rows,admits,admitsInt2] at lookup
    exact ⟨a,left,by rw [← lookup.2]; exact congrArg MT.owned (resultSubst shape ts cs fs a).1⟩

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws
open Modules ReadBodies
local instance recordDecEq : DecidableEq Ty := Ty.decEq
variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I

/-- The expression at the record position, its substitution and the
left operand read back at the same position. The result of the scalar
table on closed types is not an input. -/
def InfixOrigin (f : SourceFn) (x : SPos × Tree) : Prop :=
  ∃ body i stmt l r site name op res ts cs fs m a u,
    recordBody b f = some body ∧ body.statement x.1 = some (i,stmt) ∧
    ExprW.infix name l r site ∈ stmt.exprs ∧
    OpFamily.ofSpelling? name = some (.op op) ∧ integerResult op = some res ∧
    instanceArgs b.inv (typeBinders body.scope.d.header.generics).length body.caller.inst.tys = some (ts,cs) ∧
    instanceFns b.inv body.caller.inst.fns = some fs ∧
    rowApplied p b.source x.2 = some (rowKeyOf name [],[a,u]) ∧
    let cx := (typeDecl body.scope b.inv).2
    exprMT cx (some i) (.infix name l r site) = some m ∧
    (sp).exprTy f x.1 x.2 = some (m.subst ts cs fs) ∧
    operandTy sp f x.1 a = (exprMT cx (some i) (.atom l)).map (MT.subst ts cs fs)

theorem InfixOrigin.agreement {f : SourceFn} {x : SPos × Tree}
    (origin : InfixOrigin b o p I f x) : agrees b o p I (resultLookup I) f x = true := by
  obtain ⟨body,i,stmt,l,r,site,name,op,res,ts,cs,fs,m,a,u,_,_,_,family,shape,_,_,row,read,expr,left⟩ := origin
  obtain ⟨ty,atom,answer⟩ := recordedResult family shape read ts cs fs
  rw [atom] at left
  rw [answer] at expr
  have key := numericKey (args := []) family (by simp)
  have other := (resultSubst shape ts cs fs ty).2
  unfold agrees
  rw [row,expr]
  simp only [List.map_cons,List.map_nil,left,Option.map_some,MT.subst,
    key,resultLookup,family,ite_eq_right other,arithmeticLookup,shape]
  cases h : operandTy sp f x.1 u with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    change ((some (MT.owned (res (ty.subst ts cs fs)))) == some (MT.owned (res (ty.subst ts cs fs)))) = true
    simp

def RowOrigins : Prop :=
  ∀ f ∈ b.source.fns, ∀ x ∈ typedExprs f,
    InfixOrigin b o p I f x ∨ agrees b o p I (resultLookup I) f x = true

theorem RowOrigins.comparison (h : RowOrigins b o p I) :
    (b.source.fns.all fun f => (typedExprs f).all (agrees b o p I (resultLookup I) f)) = true := by
  refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => ?_
  exact (h f hf x hx).elim (InfixOrigin.agreement b o p I) id

end Kernel.ReadProgram.Laws
