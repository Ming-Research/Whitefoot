module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadingTables
public import Whitefoot.TypeProof.Rows
public import Whitefoot.TypeProof.TypingState

/-! # Reading a construction at its instance

The type of a construction is a nominal type, even when a type parameter
occurs in one of its fields. The identity survives substitution. The only
connection needed to the rewritten tree is the name of a program struct.
An enum keeps its representation at every variant. -/

@[expose] public section


namespace Kernel.RowTypeTables
open ReadProgram TypingState

private theorem nominal (cx : TCtx) (pt : Point) (c : Modules.CallW) (id : DeclId) (v : Option String) :
    Returns (constructionTy cx pt c id v) (fun result =>
      ∀ t, result = some (.owned t) → ∃ ts cs fs d, t = .named id ts cs fs ∧
        cx.inv.find? id = some d ∧ d.isOpaque = false) := by
  unfold constructionTy
  apply returnsBind (P := fun result => ∀ t, result = some (.owned t) →
    ∃ ts cs fs d, t = .named id ts cs fs ∧ cx.inv.find? id = some d ∧ d.isOpaque = false)
  · unfold constructedTy
    split
    · exact returnsAfter fun _ => returnsPure (by intros; contradiction)
    rename_i d found
    split
    · refine returnsAfter fun _ => returnsAfter fun _ => ?_
      dsimp only
      split
      · exact returnsAfter fun _ => returnsPure (by intros; contradiction)
      · exact returnsPure (by intros; contradiction)
    rename_i visible
    refine returnsAfter fun _ => ?_
    repeat' first
      | exact returnsPure (by intros; contradiction)
      | exact returnsPure (by
          intro t eq
          cases eq
          exact ⟨_,_,_,d,rfl,found,Bool.eq_false_iff.mpr visible⟩)
      | with_reducible refine returnsAfter (fun _ => ?_)
      | split
      | dsimp only
  · intro result ok
    repeat' first
      | exact returnsPure ok
      | with_reducible refine returnsAfter (fun _ => ?_)
      | split
      | dsimp only

private theorem ordinaryName (m : Modules.ModId) (n : String) :
    Prelude.constructor? (nominalName (.program m n)) = none := by
  have names : Prelude.constructors.all (fun c => c.variant.name.toList.head? != some '@') = true := by
    decide +kernel
  unfold Prelude.constructor?
  apply List.find?_eq_none.mpr
  intro c mem
  have ne := List.all_eq_true.mp names c mem
  simp only [bne_iff_ne] at ne
  intro eq
  rw [eq_of_beq eq] at ne
  exact ne (by simp [nominalName])

private theorem declared {g : ReadProgram.Given} {src : SourceProgram} {id : DeclId} {d : Decl}
    (found : (builtOf g src).inv.find? id = some d) (visible : d.isOpaque = false) :
    (∀ cs, namedRow id cs = none) ∧ (d.kind = .struct → ∃ m n, id = .program m n) := by
  have program : ∀ m n, id = .program m n →
      (∀ cs, namedRow id cs = none) ∧ (d.kind = .struct → ∃ m n, id = .program m n) := by
    rintro m n rfl
    exact ⟨fun cs => by cases cs <;> rfl,fun _ => ⟨_,_,rfl⟩⟩
  obtain ⟨⟨i,a⟩,get,rfl⟩ := Option.map_eq_some_iff.mp found
  have same : i = id := by
    have test := List.find?_some get
    exact eq_of_beq test
  subst i
  have mem := List.mem_of_find?_eq_some get
  rcases List.mem_append.mp mem with base | tuples
  · change (id,a) ∈ (Inventory.ofProgram g.modules g.types (ReadRecords.readProgram src)).decls at base
    unfold Inventory.ofProgram Inventory.ofNominals at base
    rcases List.mem_append.mp base with fixed | source
    · have test : (Prelude.decls ++ Host.decls).all (fun x =>
          x.2.isOpaque || (x.2.kind == .enum && match x.1 with
            | .prelude n => !Prelude.opaqueNames.contains n
            | _ => false)) = true := by decide +kernel
      have ok := List.all_eq_true.mp test _ fixed
      change a.isOpaque = false at visible
      simp only [visible,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at ok
      refine ⟨?_,fun h => by cases h.symm.trans ok.1⟩
      intro cs
      apply Classical.byContradiction
      intro bad
      rcases (everyTypeOneRow.1 id cs).mp (Option.isSome_iff_ne_none.mpr bad) with
        ⟨n,rfl,hn⟩ | ⟨p,rfl,_⟩
      · have no : n ∉ Prelude.opaqueNames := by simpa using ok.2
        exact False.elim (no hn)
      · cases ok.2
    · obtain ⟨⟨m,f,x⟩,_,eq⟩ := List.mem_filterMap.mp source
      repeat' split at eq
      all_goals cases eq
      exact program _ _ rfl
  · obtain ⟨c,_,eq⟩ := List.mem_filterMap.mp tuples
    split at eq <;> cases eq
    exact program _ _ rfl

/-- Some chapter 6 construction and substitution give this type. For a
program struct the rewritten callee must also name its declaration.
This suffices for representation agreement. The occurrence and the
instance may differ from those of the call being checked. -/
def ReadCall (b : Built) (ck : List Tree) (t : Ty) : Prop :=
  ∃ (cx : TCtx), ∃ pt c id v st u σ ρ φ,
    cx.inv = b.inv ∧ ((constructionTy cx pt c id v).run st).1 = some (.owned u) ∧
    t = u.subst σ ρ φ ∧
    ∀ m n d, id = .program m n → b.inv.find? id = some d → d.kind = .struct →
      ∃ callee, ck.find? (·.prod == "callee") = some callee ∧
        calleePath (callee.tokens.length * 4 + 8) callee = [nominalName id]

theorem readCall_declared {g : ReadProgram.Given} {src : SourceProgram} {ck t}
    (h : ReadCall (builtOf g src) ck t) :
    FromDeclaration (builtOf g src).relationInput ck t := by
  obtain ⟨cx,pt,c,id,v,st,u,σ,ρ,φ,inv,typed,rfl,name⟩ := h
  obtain ⟨ts,cs,fs,d,rfl,found,visible⟩ := (nominal cx pt c id v).run st u typed
  rw [inv] at found
  obtain ⟨regular,own⟩ := declared found visible
  rw [Ty.subst]
  cases kind : d.kind with
  | struct =>
    obtain ⟨m,n,rfl⟩ := own kind
    obtain ⟨q,node,path⟩ := name m n d rfl found kind
    exact .inr ⟨_,_,_,_,d,q,_,rfl,found,kind,visible,regular _,node,path,ordinaryName m n⟩
  | enum =>
    left
    simp only [ChapterInput.tagged, Built.relationInput, rowOf,regular,found,classRow,kind]
    rfl

theorem actualReading (g : ReadProgram.Given) (src : SourceProgram) (o : Outer) (sel : Selected)
    (types : SourceTypes Ty)
    (read : ∀ ck t, types.construction (.node "call" ck) = some t → ReadCall (builtOf g src) ck t) :
    let b := builtOf g src
    RowTypeTables types b.relationInput.cells (rowInputs b o sel) b.source :=
  rowInputs_tables _ _ _ types fun ck t h => readCall_declared (read ck t h)

end Kernel.RowTypeTables
