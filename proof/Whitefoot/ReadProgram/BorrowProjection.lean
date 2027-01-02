module

public import Whitefoot.ReadProgram.Written

/-! # What an owned operand and a borrowed place contribute to the state -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
open ReadBodies

private theorem noBorrow {a : At Ty} {atom : Tree} {fuel : Nat} {v : Leaf Ty} {before after : Made Ty}
    (owned : (atomOf a fuel atom).run before = .ok (.val v,after)) :
    borrowedOutright (atomExpr atom) = none := by
  unfold borrowedOutright atomExpr
  simp only [Tree.kids]
  split <;> try rfl
  rename_i marker q eq
  cases fuel with
  | zero => cases owned
  | succ fuel =>
    cases eq
    simp only [atomOf,Tree.kids] at owned
    rw [StateT.run_bind] at owned
    cases e : (placeOf a fuel q).run before <;> rw [e] at owned
    · cases owned
    · rename_i out
      rcases out with ⟨_,_⟩
      cases owned

variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I
local notation "src" => b.source

/-- The operand evaluation judgment is stronger than the syntactic
absence of an outright borrow. -/
theorem StateReading.borrows
    (owned : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ atom ∈ valueOperands p src x.2,
      ∃ (a : At Ty), ∃ before after v, a.f = f ∧ a.pos = x.1 ∧
        (atomOf a (fuelOf atom) atom).run before = .ok (.val v,after))
    (f : SourceFn) (hf : f ∈ (src).fns) (x : SPos × Tree) (hx : x ∈ typedExprs f)
    (atom : Tree) (mem : atom ∈ valueOperands p src x.2) :
    borrowedOutright (atomExpr atom) = none := by
  obtain ⟨_,_,_,_,_,_,read⟩ := owned f hf x hx atom mem
  exact noBorrow read

/-- The type before the synthetic storage projection. -/
def storageType (bt : BodyTypes Ty) (f : SourceFn) (pos : SPos) (q : Tree) : Option MT :=
  ((bt.atom pos (.node "atom" [q])).map modeOf).orElse fun _ => placeType bt f.body pos q

def bodyAt (b : Built) (f : SourceFn) : Option (BodyTypes Ty) :=
  (((b.source.fns.map fun g => (g.name, Thunk.mk fun _ => b.types g.name)).lookup f.name).bind (·.get))

private theorem stored {bt : BodyTypes Ty} {f : SourceFn} {pos : SPos} {q : Tree} {t : Ty}
    (body : bodyAt b f = some bt) (place : q.prod = "place")
    (owned : storageType bt f pos q = some (.owned t)) :
    (sp).exprTy f pos (placeExpr q) = some (match descriptorBorrow? (p.storage src) q, t with
      | some d, .run false el => match d.selector with
        | .page _ => MT.owned t
        | _ => MT.owned el
      | _, _ => MT.owned t) := by
  let declared (fn : String) : Option MT :=
    match b.callable? fn with
    | some c => some (c.result b.parts).2
    | none => (o.app? fn).bind fun (_, s) => s.fn.boundary.results.head?.map .owned
  have eq : (sp).exprTy f pos (placeExpr q) =
      (bodyAt b f).bind fun types => expressionType p declared
        (fun call => ((sp).formalAt f.name call).map (·.2.resultTy)) src types f pos (placeExpr q) := rfl
  rw [eq,body,Option.bind_some]
  cases q with
  | leaf => exact absurd (show "" = "place" from place) (by decide)
  | node name kids =>
    change name = "place" at place
    subst name
    unfold storageType at owned
    simp only [expressionType,placeExpr,Tree.kids,owned]
    cases e : descriptorBorrow? (p.storage src) (.node "place" kids) with
    | none => rfl
    | some d =>
      cases t <;> try rfl
      rename_i paged el
      rcases d with ⟨base,idx,sel,sub⟩
      cases paged <;> cases sel <;> rfl

/-- An outright borrow and the storage projection refer to one owned
place. A descriptor selects a contiguous run with a storable element. -/
def BorrowedStorage (f : SourceFn) (pos : SPos) (q : Tree) (ty : MT) : Prop :=
  ∃ bt t, bodyAt b f = some bt ∧ q.prod = "place" ∧ storageType bt f pos q = some (.owned t) ∧
    ty = .ref (RefKind.ofReferent t) ∧
    ((descriptorBorrow? (p.storage src) q).isSome = true →
      ∃ el, t = .run false el ∧ partMode el = some (.owned el))

theorem TypesRead.borrows
    (owned : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ q ty,
      borrowedOutright x.2 = some q → (sp).exprTy f x.1 x.2 = some ty → BorrowedStorage b p f x.1 q ty)
    (f : SourceFn) (hf : f ∈ (src).fns) (x : SPos × Tree) (hx : x ∈ typedExprs f)
    (q : Tree) (ty : MT) (form : borrowedOutright x.2 = some q) (read : (sp).exprTy f x.1 x.2 = some ty) :
    ∃ t, I.chapterSetting.referent ty = some t ∧ BorrowTarget p sp src f x.1 q t := by
  obtain ⟨bt,t,body,place,storage,rfl,descriptor⟩ := owned f hf x hx q ty form read
  have h := stored b o p I body place storage
  refine ⟨.owned t, by cases t <;> rfl, ?_⟩
  unfold BorrowTarget
  cases e : descriptorBorrow? (p.storage src) q with
  | none => rw [e] at h; exact h
  | some d =>
    rw [e] at h descriptor
    obtain ⟨el,rfl,mode⟩ := descriptor rfl
    refine ⟨rfl,.owned el,mode,?_⟩
    cases hd : d.selector <;> simp [hd] at h ⊢ <;> exact h

/-- Range formation preserves the element type of a non-keyed storage.
TYPE-8 excludes runs as elements. -/
def RangeSource (f : SourceFn) (pos : SPos) (run : RunBorrow) (ty : MT) : Prop :=
  ∃ paged el t, ty = .ref (.run paged el) ∧ (sp).exprTy f pos (placeExpr run.base) = some (MT.owned t) ∧
    I.cells.keyed t = false ∧ I.cells.elem t = some el ∧ (partMode el).isSome = true

theorem TypesRead.runs
    (ranges : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ run ty,
      borrowedRun x.2 = some run → (sp).exprTy f x.1 x.2 = some ty → RangeSource b o p I f x.1 run ty)
    (f : SourceFn) (hf : f ∈ (src).fns) (x : SPos × Tree) (hx : x ∈ typedExprs f)
    (run : RunBorrow) (ty : MT) (form : borrowedRun x.2 = some run) (read : (sp).exprTy f x.1 x.2 = some ty) :
    ∃ target base, I.chapterSetting.referent ty = some target ∧ (sp).exprTy f x.1 (placeExpr run.base) = some base ∧
      (I.chapterSetting.element target).isSome = true ∧ I.chapterSetting.element target = I.chapterSetting.element base ∧
        I.chapterSetting.entryElement target = none := by
  obtain ⟨paged,el,t,rfl,base,keys,elem,mode⟩ := ranges f hf x hx run ty form read
  refine ⟨.owned (.run paged el),.owned t,rfl,base,?_,?_,?_⟩
  · cases paged <;> exact mode
  · change I.element (.owned (.run paged el)) = I.element (.owned t)
    have right : I.element (.owned t) = partMode el := by simp [ChapterInput.element,keys,elem]
    rw [right]
    cases paged <;> rfl
  · cases paged <;> rfl

end Kernel.ReadProgram.Laws
