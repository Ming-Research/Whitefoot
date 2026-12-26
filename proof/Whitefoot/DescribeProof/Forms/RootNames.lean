import Whitefoot.DescribeProof.Forms.NamesKept
import Whitefoot.StateProof.Bounds.Places

/-!
# The roots the acts of an evaluation leave (part L8, #2123)

An act that places no root (`Rootless`) gives a state no root of a new name but
that of a named constant, which its first read makes: a value leaves the roots as
they were, and a write gives a root the state has another version
(`rootless_roots`). So what is known of where the roots of a point's state are
placed holds of the state after the acts of an expression, a place or a write's
target too.
-/

namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.Bounds

variable {σ : StateSetting}

/-- Each root of `T` is a named constant's or has the name of a root of `st`. -/
def RootsFrom (st T : State σ) : Prop :=
  ∀ r ∈ T.roots, (∃ r' ∈ st.roots, r'.1 = r.1) ∨ ∃ c, r.1 = State.constRootName c

theorem RootsFrom.same {st T : State σ} (h : T.roots = st.roots) : RootsFrom st T :=
  fun r mem => .inl ⟨r, h ▸ mem, rfl⟩

theorem RootsFrom.grown {st T : State σ} (h : Grown st T) : RootsFrom st T := .same h.roots

theorem RootsFrom.trans {st T U : State σ} (h : RootsFrom st T) (h' : RootsFrom T U) : RootsFrom st U := by
  intro r mem
  rcases h' r mem with ⟨r', mem', eq⟩ | const
  · rcases h r' mem' with ⟨r'', mem'', eq'⟩ | ⟨c, eq'⟩
    · exact .inl ⟨r'', mem'', eq'.trans eq⟩
    · exact .inr ⟨c, eq.symm.trans eq'⟩
  · exact .inr const

theorem rootsFrom_foldl {α : Type} {g : State σ → α → State σ} (each : ∀ s x, RootsFrom s (g s x)) :
    ∀ (l : List α) (s : State σ), RootsFrom s (l.foldl g s)
  | [], _ => .same rfl
  | x :: l, s => (each s x).trans (rootsFrom_foldl each l (g s x))

theorem set_roots {st : State σ} {root ver : String} {r : String × String} (mem : r ∈ (st.setRoot root ver).roots) :
    r = (root, ver) ∨ r ∈ st.roots := by
  have mem : r ∈ (root, ver) :: st.roots.filter (·.1 != root) := mem
  rcases List.mem_cons.1 mem with eq | mem
  · exact .inl eq
  · exact .inr (List.mem_filter.1 mem).1

/-- Another version of a root the state has. -/
theorem rootsFrom_set {st T : State σ} (same : T.roots = st.roots) {root ver : String}
    (has : (st.rootVer root).isSome = true) : RootsFrom st (T.setRoot root ver) := by
  intro r mem
  rcases set_roots mem with rfl | mem
  · obtain ⟨old, found⟩ := Option.isSome_iff_exists.1 has
    exact .inl ⟨(root, old), mem_of_lookup _ found, rfl⟩
  · rw [same] at mem
    exact .inl ⟨r, mem, rfl⟩

private theorem grown_addSame (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) :
    Grown st (st.addSame name sv ty) := by
  unfold State.addSame
  split
  · exact (grown_alias _ _ _).trans (grown_addTypeFacts _ _ _ _)
  · exact grown_addValue _ _ _ _

private theorem grown_measureOf (st : State σ) (name x m : String) : Grown st (st.measureOf name x m) := by
  unfold State.measureOf
  dsimp only
  split
  · refine (grown_addSame _ _ _ _).trans (grown_foldl ?_ _ _)
    rintro _ ⟨_, _⟩
    exact grown_addFact _ _ _ _ (by decide)
  · exact .refl _

private theorem grown_readPlace (st : State σ) (name root : String) (path : SPath) :
    Grown st (st.readPlace name root path) := by
  unfold State.readPlace
  repeat' split
  all_goals first
    | exact grown_readInto _ _ _ _
    | exact grown_addValue _ _ _ _
    | exact .refl _

private theorem grown_readMeasured (st : State σ) (name root : String) (path : SPath) (m : String) :
    Grown st (st.readMeasured name root path m) := by
  unfold State.readMeasured
  split
  · exact grown_readPlace _ _ _ _
  · cases st.rootVer root with
    | none => exact .refl _
    | some ver =>
      dsimp only
      cases (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
      | none => exact .refl _
      | some ty =>
        dsimp only
        split
        · exact grown_alias _ _ _
        · exact grown_addNode _ _ _ _

private theorem grown_readThrough (st : State σ) (name ref : String) (path : SPath) :
    Grown st (st.readThrough name ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact .refl _
    | exact grown_readVer _ _ _ _
    | exact grown_addValue _ _ _ _
    | exact (grown_alias _ _ _).trans (grown_addTypeFacts _ _ _ _)

private theorem grown_readMeasuredThrough (st : State σ) (name ref : String) (path : SPath) (m : String) :
    Grown st (st.readMeasuredThrough name ref path m) := by
  unfold State.readMeasuredThrough
  split
  · exact grown_readThrough _ _ _ _
  · split
    · exact .refl _
    · split
      · exact grown_alias _ _ _
      · exact grown_addNode _ _ _ _

private theorem grown_applyRow (st : State σ) (name r : String) (args : List String) (ty : σ.Ty) :
    Grown st (st.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  split
  · exact grown_alias _ _ _
  · refine (grown_addValue _ _ _ _).trans (grown_foldl ?_ _ _)
    rintro _ ⟨_, _⟩
    exact grown_addFact _ _ _ _ (by decide)

private theorem grown_formRef (st : State σ) (name root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term) :
    Grown st (st.formRef name root path ty extent) := by
  unfold State.formRef
  split
  · dsimp only
    split
    · exact (((grown_addValue _ _ _ _).trans (grown_readPlace _ _ _ _)).trans (grown_measureRead _ _ _ _)).trans
        (grown_addFact _ _ _ _ (by decide))
    · exact grown_addValue _ _ _ _
  · exact .refl _

private theorem grown_formRange (st : State σ) (name len root : String) (path : SPath) (ty : σ.Ty) (sel : Capture)
    (e : Term) : Grown st (st.formRange name len root path ty sel e) := by
  unfold State.formRange
  split
  · exact .refl _
  · exact ((grown_addValue _ _ _ _).trans (grown_addValue _ _ _ _)).trans (grown_addFact _ _ _ _ (by decide))

private theorem grown_arm (st : State σ) (s : String) (arms : List ArmPattern) (k : Nat) (site : String) :
    Grown st (st.arm s arms k site) := by
  unfold State.arm
  dsimp only
  split
  · exact grown_addFact _ _ _ _ (by decide)
  · exact grown_addFact _ _ _ _ (by decide)
  · refine grown_foldl ?_ _ _
    rintro T ⟨p, i⟩
    dsimp only
    split
    · exact grown_addFact _ _ _ _ (by decide)
    · exact grown_addFact _ _ _ _ (by decide)
    · exact .refl _
  · exact .refl _

private theorem roots_constRead (st : State σ) (name c : String) : RootsFrom st (st.constRead name c) := by
  have root : RootsFrom st (st.constRoot c) := by
    unfold State.constRoot
    dsimp only
    split
    · intro r mem
      rcases set_roots mem with rfl | mem
      · exact .inr ⟨c, rfl⟩
      · rw [addNode_roots] at mem
        exact .inl ⟨r, mem, rfl⟩
    · exact .same rfl
  have read := root.trans (.grown (grown_readInto (st.constRoot c) name (State.constRootName c) []))
  unfold State.constRead
  dsimp only
  split
  · exact read.trans (.grown ((grown_addFact _ _ _ _ (by decide)).trans (grown_addFact _ _ _ _ (by decide))))
  · exact read

private theorem roots_write (st : State σ) (root : String) (place : SPath) (w : WriteKind) (ver : String) :
    RootsFrom st (st.write root place w ver) := by
  unfold State.write
  split
  · rename_i old found
    split
    · show RootsFrom st (State.setRoot _ root ver)
      exact rootsFrom_set (addNode_roots _ _ _ _) (by rw [found]; rfl)
    · exact .same rfl
  · exact .same rfl

private theorem roots_writeThrough (st : State σ) (ref : String) (targets : List RefTarget) (place : SPath)
    (w : WriteKind) (ver : String) : RootsFrom st (st.writeThrough ref targets place w ver) := by
  unfold State.writeThrough
  refine rootsFrom_foldl ?_ _ _
  rintro T ⟨t, i⟩
  dsimp only
  split
  · rename_i old found
    split
    · exact rootsFrom_set ((addNode_roots _ _ _ _).trans (addNode_roots _ _ _ _)) (by rw [found]; rfl)
    · exact .same rfl
  · exact .same rfl

theorem act_roots {act : Act σ} (rootless : DescribeProof.Formed.rooting act = false) (st : State σ) :
    RootsFrom st (st.perform act) := by
  cases act with
  | lit name v ty => exact .grown (grown_addValue _ _ _ _)
  | read name root path => exact .grown (grown_readPlace _ _ _ _)
  | readThrough name ref path => exact .grown (grown_readThrough _ _ _ _)
  | row name r args ty => exact .grown (grown_applyRow _ _ _ _ _)
  | construct name tag fields ty => exact .grown (grown_addValue _ _ _ _)
  | measureThrough name ref path m =>
    exact .grown ((grown_readMeasuredThrough _ _ _ _ _).trans (grown_measureOf _ _ _ _))
  | measureAt name root path m => exact .grown ((grown_readMeasured _ _ _ _ _).trans (grown_measureOf _ _ _ _))
  | lengthOf name ref => exact .grown (grown_addSame _ _ _ _)
  | constant name c => exact roots_constRead _ _ _
  | own name ty => exact .grown (grown_addValue _ _ _ _)
  | form name root path ty extent => exact .grown (grown_formRef _ _ _ _ _ _)
  | formRange name len root path ty sel e => exact .grown (grown_formRange _ _ _ _ _ _ _ _)
  | refPart name ref path ty => exact .grown (grown_addValue _ _ _ _)
  | slice name len ref mode lo hi ty e =>
    exact .grown (((grown_addValue _ _ _ _).trans (grown_addValue _ _ _ _)).trans
      (grown_addFact _ _ _ _ (by decide)))
  | write root place w ver => exact roots_write _ _ _ _ _
  | through ref place w ver => exact roots_writeThrough _ _ _ _ _ _
  | branch c truth site => exact .grown (grown_addFact _ _ _ _ (by decide))
  | arm s arms k site => exact .grown (grown_arm _ _ _ _ _)
  | declare => cases rootless
  | atomic => cases rootless
  | binder => cases rootless
  | leave => cases rootless

/-- The roots after acts that place none are the state's and those of named
constants. -/
theorem rootless_roots : ∀ {acts : List (Act σ)}, DescribeProof.Formed.Rootless acts → ∀ st : State σ,
    RootsFrom st (st.applyAll acts)
  | [], _, _ => .same rfl
  | act :: rest, h, st =>
    (act_roots (h act List.mem_cons_self) st).trans
      (rootless_roots (fun x mem => h x (List.mem_cons_of_mem act mem)) (st.perform act))

/-- After a binding is declared, the state has its root and the others. -/
theorem declare_roots (st : State σ) (x root v ver : String) :
    ∀ r ∈ (st.perform (.declare x root v ver)).roots, r.1 = root ∨ r ∈ st.roots := by
  intro r mem
  have mem : r ∈ (st.declare x root v ver).roots := mem
  unfold State.declare at mem
  dsimp only at mem
  split at mem
  · dsimp only at mem
    rcases set_roots mem with rfl | mem
    · exact .inl rfl
    · rw [addNode_roots] at mem
      exact .inr mem
  · exact .inr mem

end FormsProof

end Kernel
