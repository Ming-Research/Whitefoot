module

public import Whitefoot.ChapterSettingProof.OwnSteps
public import Whitefoot.ChapterSettingProof.OwnTypes
public import Whitefoot.OwnProofs.CreationTrail

/-! # The stored types of a program

The source reading supplies the types at roots. Closure over the cells'
parts takes those types down every physical path. A run is a possible
referent under `ownType`, but never the type of a stored root [TYPE-8].
-/

@[expose] public section


namespace Kernel.ChapterInput

variable {I : ChapterInput} {P : Type}

theorem placeable_of_runFree (fields : FieldsRunFree I.inv) {t : Ty} (free : runFree t = true) :
    Placeable I t := by
  intro u part
  induction part with
  | here => exact (part_free free).1
  | part child _ ih => exact ih (runFree_child fields free child)

/-- Use the ordinary place map for every frozen content declaration.
An unused handle type requires no object declaration. -/
theorem frozenImages {C : Type} [Code C P] (fields : FieldsRunFree I.inv) (run : SeqRun C P Ty)
    (initial : ∀ o t, StartedWith run.code run.nodeOf o (.frozen, t) → runFree t = true)
    (created : ∀ m s o t, HandleTypes.Creates run m s o (.frozen, t) → runFree t = true) :
    HandleTypes.FrozenImages run I.placeTy :=
  ⟨fun o t atStart => ⟨_, placeTy_owned (placeable_of_runFree fields (initial o t atStart))⟩,
    fun m s o t made => ⟨_, placeTy_owned (placeable_of_runFree fields (created m s o t made))⟩⟩

/-- Only bindings that hold values and references opened as atomic roots
need stored types. Ordinary reference parameters may name runs. -/
structure BodiesRunFree (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) : Prop where
  bindings : ∀ b ∈ prog, ∀ x t, b.decl? x = some (t, .own) → runFree t = true
  atomics : ∀ b ∈ prog, ∀ x ∈ b.atomicBinders, ∀ t, b.decl? x = some (t, .ref) → runFree t = true
  constants : ∀ b ∈ prog, ∀ c ∈ b.consts, runFree c.2 = true
  caller : ∀ x t, nodeOf.caller x = some t → runFree t = true

theorem placeTypes (L : I.Lawful) (fields : FieldsRunFree I.inv)
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} (roots : BodiesRunFree prog nodeOf) :
    PlaceTypes I.chapterSetting I.cells ownType I.placeTy prog nodeOf := by
  have stored : ∀ t, runFree t = true → ∃ u, I.placeTy u = some t :=
    fun _ h => ⟨_, placeTy_owned (placeable_of_runFree fields h)⟩
  exact {
    steps := stepsCover L
    within := stepsWithin L.plain
    windows := windowSteps I
    apart := words_apart I
    word := placeTy_word I
    one := placeTy_one (I := I) (own := ownType) (fun _ _ h _ => (ownType_some h).1)
    bindings := fun b hb x t h => stored t (roots.bindings b hb x t h)
    atomics := fun b hb x hx t h => stored t (roots.atomics b hb x hx t h)
    constants := fun b hb c hc => stored _ (roots.constants b hb c hc)
    caller := fun x t h => stored t (roots.caller x t h) }

/-- The witness for the reader's place typing premise. -/
theorem places (L : I.Lawful) (fields : FieldsRunFree I.inv)
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} (roots : BodiesRunFree prog nodeOf) :
    ∃ placeTy, PlaceTypes I.chapterSetting I.cells ownType placeTy prog nodeOf :=
  ⟨I.placeTy, placeTypes L fields roots⟩

end Kernel.ChapterInput
