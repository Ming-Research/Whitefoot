module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadProgram.Unread
public import Whitefoot.ReadRecords.GraphsProof
public import Whitefoot.ChapterSettingProof.Parts

@[expose] public section


namespace Kernel.ReadProgram.Declarations

/-- Caching does not change the set computed for a type. -/
theorem carries (b : Built) (o : Outer) (prm : RowParams) (t : MT) :
    (chapterInput b o prm).chapterSetting.carries t = b.carrying.carries t := by
  let kept := (b.callables.flatMap Callable.types).eraseDups.map fun u =>
    (MT.owned u, Thunk.mk fun _ => b.carrying.carries (.owned u))
  change (match kept.find? (·.1.same t) with
    | some (_, cs) => cs.get
    | none => b.carrying.carries t) = _
  split
  · rename_i a cs h
    have sat := List.find?_some h
    have eq := (MT.same_iff a t).mp sat
    obtain ⟨u, _, he⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    cases he
    subst t
    rfl
  · rfl

open CarryLimit in
private theorem noGraph {σ : RelSetting} (inp : CarryInputs σ) (t : σ.Ty)
    (steps : inp.steps t = []) (none_ : inp.declares t = []) :
    (carriedC (carryGraph inp t)).val = [] := by
  unfold carryGraph carryGraphC
  cases inp.instances.length with
  | zero => rfl
  | succ n =>
    rw [nodesC]
    simp only [List.getElem?_cons_zero, steps, none_, stepsC]
    let g : CarryGraph σ.Ty := { nodes := #[{ty := t, steps := [], decls := []}] }
    have empty : (carriedC g).val = [] := by
      change (liftC (levelsC g 1 (startC g).val).val).val = []
      generalize (startC g).val = ps
      have nil : (flatMapC .pathCells (fun q : Nat × Prefix σ.Ty => hitsC g q.2) ps).val = [] := by
        induction ps with
        | nil => rfl
        | cons a ps ih =>
          have ah : (hitsC g a.2).val = [] := by
            unfold hitsC hitsOf CarryGraph.declsAt
            cases a.2.last <;> rfl
          change (hitsC g a.2).val ++ _ = []
          rw [ah, ih]; rfl
      rw [levelsC]
      change (liftC ((flatMapC .pathCells (fun q : Nat × Prefix σ.Ty => hitsC g q.2) ps).val ++ [])).val = []
      rw [nil]; rfl
    cases n <;> exact empty

private theorem noCarry (c : Carrying) (t : Ty) (steps : stepsOf c.input.inv t = [])
    (none_ : c.table.at t = []) : c.carries (.owned t) = [] := by
  have st : (c.inputs t).steps (.owned t) = [] := by
    change (stepsOf c.input.inv t).map _ = []
    rw [steps]; rfl
  have de : (c.inputs t).declares (.owned t) = [] := by
    change ((c.table.at t).map _).filter _ = []
    rw [none_]; rfl
  unfold Carrying.carries Carrying.judged
  simp only [MT.ownedTy?]
  split
  · rfl
  split
  · rfl
  · exact noGraph _ _ st de

private theorem preludeNone (b : Built) (n : String) : b.carrying.table.lookup (.prelude n) = none := by
  cases found : b.carrying.table.lookup (.prelude n) with
  | none => rfl
  | some z =>
    have mem := ReadRecords.mem_of_lookup found
    obtain ⟨⟨s,id,d⟩, hd, he⟩ := List.mem_filterMap.mp mem
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp he
    have eq : id = .prelude n := (Prod.mk.inj e).1
    unfold Built.structInvariants at hd
    split at hd
    · obtain ⟨m, _, h⟩ := List.mem_flatMap.mp hd
      obtain ⟨⟨file,decl⟩, _, h⟩ := List.mem_filterMap.mp h
      dsimp only at h
      split at h
      · cases h
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
      have bad := (Prod.mk.inj (Prod.mk.inj e).2).1.trans eq
      change DeclId.ofRef _ (.decl m decl.name) = .prelude n at bad
      unfold DeclId.ofRef at bad
      dsimp only at bad
      split at bad <;> cases bad
    · cases hd

private theorem handle {inv : Inventory} {t : Ty} (h : L3.rowHandle inv t = true) :
    stepsOf inv t = [] ∧ ∃ n ts cs fs, t = .named (.prelude n) ts cs fs := by
  unfold L3.rowHandle at h
  cases t with
  | named d ts cs fs =>
    have row : (rowOf inv (.named d ts cs fs)).parts.hasFields = false ∧
        (rowOf inv (.named d ts cs fs)).parts.hasElements = false := by
      have x := rowOf_all (P := fun r => !(r.release == .handle) || (!r.parts.hasFields && !r.parts.hasElements))
        (by decide +kernel) inv (.named d ts cs fs)
      simpa [h] using x
    constructor
    · unfold stepsOf
      generalize (rowOf inv (.named d ts cs fs)).parts = a at row ⊢
      cases a <;> first | rfl | exact absurd row (by decide)
    · rw [rowOf] at h
      cases e : namedRow d cs with
      | some r =>
        rw [e] at h
        cases d with
        | prelude n => exact ⟨n, _, _, _, rfl⟩
        | host path =>
          simp only [namedRow] at e
          split at e <;> cases e
          cases h
        | program => cases e
      | none =>
        rw [e] at h
        cases e' : inv.find? d with
        | none => rw [e'] at h; cases h
        | some v =>
          rw [e'] at h
          change ((classRow v).release == .handle) = true at h
          unfold classRow at h
          repeat' split at h
          all_goals cases h
  | int bits s =>
    unfold rowOf at h; split at h <;> try contradiction
    all_goals cases h
  | float bits =>
    unfold rowOf at h; split at h <;> try contradiction
    all_goals cases h
  | run p e => cases p <;> cases h
  | unit | param => cases h

private theorem scalar {b : Built} (t : Ty) (w : Owned) (h : L3.scalarOf t w = true) :
    b.carrying.carries (.owned t) = [] := by
  unfold L3.scalarOf at h
  split at h <;> first | exact noCarry _ _ rfl rfl | contradiction

theorem carriersOf (b : Built) (o : Outer) (prm : RowParams) :
    StructCarriers (chapterInput b o prm).chapterSetting := by
  intro t ht
  change MT at t
  have ht := fun eq => ht ((carries b o prm t).trans eq)
  cases t with
  | ref | unread => exact absurd rfl ht
  | owned u =>
    refine ⟨rfl, ?_⟩
    intro w hw
    change fitsTy (chapterInput b o prm).cells u w = true at hw
    unfold fitsTy at hw
    rw [fitsF.eq_def] at hw
    dsimp only at hw
    cases w with
    | agg => exact ⟨_,_,_,rfl⟩
    | keyed => cases hw
    | handle =>
      obtain ⟨st,n,ts,cs,fs,rfl⟩ := handle (inv := b.carrying.input.inv) (t := u) hw
      exact absurd (noCarry _ _ st (by simp [InvariantTable.at, preludeNone])) ht
    | _ => exact absurd (scalar _ _ (Bool.and_eq_true_iff.mp hw).2) ht

theorem carriers (g : Given) (p : SourceProgram) :
    let b := builtOf g p
    let o := outerOf b
    StructCarriers (chapterInput b o (rowInputs b o (selectedOf b))).chapterSetting :=
  carriersOf _ _ _

end Kernel.ReadProgram.Declarations
