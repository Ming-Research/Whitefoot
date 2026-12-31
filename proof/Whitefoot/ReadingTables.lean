module

public import Whitefoot.RowTypeTables
public import Whitefoot.ReadProgram.RowInputs

/-! # Construction types at the reader

The machine gets the tag from the callee, independently of the type
lookup. For a struct the name is a single name, distinct from a prelude
variant. For an enum the type chapter supplies the tagged declaration.
The walk itself checks the index and the types of all the fields. -/

@[expose] public section


namespace Kernel.RowTypeTables

open ReadProgram

private theorem structTag {hosts : List String} {src : Source} {name : String}
    {tag fields} (ordinary : Prelude.constructor? name = none)
    (resolved : calleeAt hosts src [name] = .construction tag fields) : tag = 0 := by
  simp only [calleeAt,ordinary] at resolved
  repeat' first | contradiction | split at resolved | cases resolved
  all_goals rfl

/-- The two declaration lookups a construction in the source can come
from. The struct case compares the callee's rewritten name.
Neither case identifies a particular occurrence or instance. -/
def FromDeclaration (I : ChapterInput) (ck : List Tree) (t : Ty) : Prop :=
  (I.tagged (.owned t)).isSome = true ∨
  ∃ id ts cs fs d c name,
    t = .named id ts cs fs ∧ I.inv.find? id = some d ∧ d.kind = .struct ∧
    d.isOpaque = false ∧ namedRow id cs = none ∧
    ck.find? (·.prod == "callee") = some c ∧ calleePath (c.tokens.length * 4 + 8) c = [name] ∧
    Prelude.constructor? name = none

private theorem flags (I : ChapterInput) (params : RowParams) (src : Source)
    (hosts : List String) (callee : params.callee = calleeAt hosts)
    {ck tag fields t ts}
    (resolved : resolveCall params src (.node "call" ck) = .construction tag fields)
    (read : FromDeclaration I ck t) (shape : fieldTypes I.cells t tag = some ts) :
    flagsFit I.cells t false tag = true := by
  have np : I.cells.primitive t = false := by
    unfold fieldTypes at shape
    split at shape
    · cases shape
    · rename_i h; simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at h; exact h.1.1.1
  rcases read with tagged | ⟨id,args,cs,fs,d,c,name,rfl,found,kind,visible,unnamed,node,path,ordinary⟩
  · obtain ⟨vs,h⟩ := Option.isSome_iff_exists.mp tagged
    obtain ⟨parts,id,args,cs,fs,d,rfl,_,_⟩ := ChapterInput.tagged_spec h
    have noKey : I.cells.keySet (.named id args cs fs) = false := by
      apply Bool.eq_false_iff.mpr
      intro key
      have eq := (keyRow I.inv (.named id args cs fs) key).1
      rw [parts] at eq
      cases eq
    have elem := ChapterInput.elem_none (I := I) (t := .named id args cs fs) (by rw [parts]; rfl)
    have cell : I.cells.cell (.named id args cs fs) = false := by
      change isCell I.inv _ = false
      rw [isCell,parts]; rfl
    change L3.rowPrimitive I.inv (.named id args cs fs) = false at np
    simp only [L3.rowPrimitive,parts,beq_self_eq_true,Bool.true_and] at np
    have nonempty : (I.cells.variants (.named id args cs fs)).isEmpty = false := np
    have value : I.cells.noValue (.named id args cs fs) = false := by
      change L3.rowNoValue I.inv (.named id args cs fs) = false
      simp only [L3.rowNoValue,parts,beq_self_eq_true,Bool.true_and,np]
    simp [flagsFit,elem,cell,noKey,nonempty,value]
  · simp only [resolveCall,Tree.kids,node,callee,path] at resolved
    have zero := structTag ordinary resolved
    have row : rowOf I.inv (.named id args cs fs) = Rows.struct_ := by
      simp only [rowOf,unnamed,found,classRow,kind,visible]; rfl
    simp only [flagsFit,ChapterInput.cells,L3.actualCells,L3.rowNoValue,isCell,L3.slotType,
      elementType,row,zero]
    rfl

theorem ofReader (I : ChapterInput) (types : SourceTypes Ty) (params : RowParams) (src : Source)
    (hosts : List String) (callee : params.callee = calleeAt hosts)
    (read : ∀ ck t, types.construction (.node "call" ck) = some t → FromDeclaration I ck t) :
    RowTypeTables types I.cells params src where
  primitive := (actualCells_lawful I.inv L3.segmentOps.lengths).2.2.2.2.2.1
  keys := actualKeys I.order I.inv L3.segmentOps.lengths
  construction := fun ck _ _ t _ resolved found shape =>
    construct shape (flags I params src hosts callee resolved (read ck t found) shape)

theorem rowInputs_tables (b : Built) (o : Outer) (sel : Selected) (types : SourceTypes Ty)
    (read : ∀ ck t, types.construction (.node "call" ck) = some t → FromDeclaration b.relationInput ck t) :
    RowTypeTables types b.relationInput.cells (rowInputs b o sel) b.source :=
  ofReader b.relationInput types _ _ ((b.callables.filter (!·.bodied)).map (·.name)) rfl read

end Kernel.RowTypeTables
