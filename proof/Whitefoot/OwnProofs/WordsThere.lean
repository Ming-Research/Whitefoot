module

public import Whitefoot.ConcurrencyProof.BesideObjects
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.OwnProofs.CountSteps
public import Whitefoot.StampedRow

/-!
# The word of a cell whose handle the machine holds is there

A handle stored at a place of a cell's handle type names an object the machine
keeps a word for (`words_there`). The list of the creations on a path to the
machine has that object as a cell (`Typed`), an object keeps the kind it was
created with (`listed_kind`), and an object a stored handle names has a handle
that has not ended, so it lives (`Count`).

`words_tested` is the same from a test of one machine (`wordsThereB`), for a walk
of a program that names a cell.
-/

@[expose] public section


namespace Kernel
namespace HandleTypes

open StrandCount
open RootChanges (KindIs)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {H : List (ObjId × ObjKind × Ty)}

omit [DecidableEq Ty] in
/-- The object a step creates has the kind its row names. -/
theorem created_kind {st : Strand P} {f : Frame P} {store : Store} {es : List RowEvent} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {d : Place} {n : P} (run : R.Running m s st f)
    (res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store es (.create k w v d n))
    (step : stepAt R.code R.env m (.strand s) = some m') :
    KindIs m' (f.origin, (m.counts f.origin).creations) k := by
  have step : stepBy R.code R.env m s = some m' := step
  obtain ⟨u, e, taken⟩ := stepBy_next step
  have eq : m' = commit u e := by
    unfold stepBy at step
    simp only [taken] at step
    split at step
    · exact (Option.some.inj step).symm
    · cases step
  suffices made : KindIs u (f.origin, (m.counts f.origin).creations) k by
    rw [eq]
    exact made
  obtain ⟨live, ⟨st', found, open_⟩, room⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (run.2.2.1.symm.trans found)
  obtain ⟨callers, frames⟩ := run.2.2.2.2.2
  rw [stepStrand_row live found open_ room run.2.2.2.1 run.2.2.2.2.1] at taken
  have same : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  unfold rowStep at taken
  rw [same] at taken
  simp only [frames, res, rowStamp_create, WindowStamp.kinds_none, applyControl] at taken
  have fresh : (m.afterRow st.id store es).obj? (f.origin, (m.counts f.origin).creations) = none := by
    cases look : (m.afterRow st.id store es).obj? (f.origin, (m.counts f.origin).creations) with
    | none => rfl
    | some ob =>
      obtain ⟨⟨q, x⟩, first, _⟩ := Option.map_eq_some_iff.mp look
      have key : q = (f.origin, (m.counts f.origin).creations) := by simpa using List.find?_some first
      obtain ⟨x', mem⟩ := CountSteps.claims_objects _ _ (List.mem_of_find?_eq_some first)
      have objects : (Machine.emit ({ m with store := store } : Machine P) st.id (es.map RowEvent.toEvKind)).objects =
          m.objects := by
        unfold Machine.emit
        split <;> rfl
      rw [objects, key] at mem
      exact absurd (run.1.1.wellFormed.2.2.2.2.1 _ _ mem) (Nat.lt_irrefl _)
  split at taken
  · rename_i M made
    have made : Kernel.create (m.afterRow st.id store es) st.id
        ({ st with frames := f :: callers, steps := st.steps + 1 } : Strand P).writes
        (f.origin, ((m.afterRow st.id store es).counts f.origin).creations) k w v
        (({ st with frames := f :: callers, steps := st.steps + 1 } : Strand P).reached d) = .ok M := made
    rw [Machine.afterRow_counts] at made
    cases taken
    exact (RootChanges.create_after (o := (f.origin, (m.counts f.origin).creations)) made).kinds _ k
      (RootChanges.added_self fresh)
  · cases taken

/-- Each object of the list is recorded with its kind. -/
theorem listed_kind {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (real : R.RealizesOn on over) (trail : Trail R m H) :
    ∀ o t, (o, t) ∈ H → KindIs m o t.1 := by
  have goes : ∀ {u v : Machine P} {src : StepSource}, R.At u → R.Goes u src v → ∀ {o k}, KindIs u o k → KindIs v o k := by
    intro u v src here goes o k kind
    cases here.steps goes with
    | honest step => exact BesideObjects.kinds_kept here.owes step kind
    | shift sh =>
      obtain ⟨ob, found, is⟩ := kind
      refine ⟨ob, ?_, is⟩
      unfold Machine.obj? at found ⊢
      rw [sh.same.1]
      exact found
  induction trail with
  | start _ =>
    intro o t mem
    obtain ⟨kind, i, x, rfl, get, _⟩ := mem_startCreations.mp mem
    rw [kind]
    exact ⟨_, Machine.start_obj?_of_get get, ((StartState.realized real).objects i x get).1⟩
  | made before made step ih =>
    intro o t mem
    rcases List.mem_cons.mp mem with eq | mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, run, res, _, _, _, _, key⟩ := made
      rw [key]
      exact created_kind run res (SeqRun.At.ran run step)
    · exact goes before.reaches step (ih o t mem)
  | kept before _ step ih => exact fun o t mem => goes before.reaches step (ih o t mem)

/-- The store has the word of each cell a stored handle names. It asks nothing
of the machine's own row. -/
theorem words_there {now : Prop} (bare : R.ReachedOver now (fun _ => True) m) (trail : Trail R m H)
    (count : Count R (fun _ => 0) m (some H)) : WordsThereOn R.tc R.prog R.nodeOf (·.frames) m := by
  intro _ st mem q o t get address names
  obtain ⟨handle, names⟩ := Bool.and_eq_true_iff.mp names
  obtain ⟨u, object⟩ : ∃ u, R.tc.object t = some (.word, u) := by
    cases object : R.tc.object t with
    | none => simp [object] at names
    | some p =>
      obtain ⟨k, u⟩ := p
      obtain rfl : k = .word := by simpa [object] using names
      exact ⟨u, rfl⟩
  have typed := count.typed H rfl
  have there := (rel_placeExists_of_get (fun r some_ => by
    obtain ⟨h, root⟩ := Option.isSome_iff_exists.mp some_
    exact bare.2.2.1.placed.2.1 r h (StrandLocal.mem_of_root? root)) get).1
  obtain ⟨T, root, walk⟩ := address_walk address there
  have held : (o, .word, u) ∈ typedHandles R.tc t (.handle o) :=
    mem_typed.mpr ⟨[], t, by simp [Owned.at?], by simp [typeAtPath], handle, object⟩
  have listed : (o, .word, u) ∈ H := by
    rcases root_known mem typed root with known | constant
    · exact (typed.roots _ T known).read walk get o _ held
    · exact (List.not_mem_nil ((constant_bare (H := []) count.registry constant).read walk get o _ held)).elim
  obtain ⟨ob, found, kind⟩ := listed_kind bare.1 trail o _ listed
  have kind : ob.kind = .word := kind
  -- the object has a handle, so it lives, and its root is in the store
  obtain ⟨w, stored, has⟩ := Store.handleAtRoot get
    (show o ∈ Held.handleList (.owned (.handle o)) from List.mem_singleton.mpr rfl)
  have positive : 0 < (storeHandles m.store).count o :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_, stored, has⟩)
  have balance := count.balance o
  have alive : ob.live = true := by
    cases life : ob.live with
    | true => rfl
    | false =>
      have zero := bare.2.2.1.owes.dead o ob found life
      have none_ : m.outstanding o = 0 := by simp [Machine.outstanding, found, zero]
      omega
  obtain ⟨k, there⟩ := count.live o (by simp [HandleCount.life, found, alive]) fun y hy holds => by
    obtain ⟨ob', found', shared⟩ := count.shared y hy o holds
    obtain rfl := Option.some.inj (found.symm.trans found')
    rw [kind] at shared
    cases shared
  obtain ⟨v, here⟩ := Option.isSome_iff_exists.mp there
  obtain ⟨ob', found', is⟩ := count.registry.state k o v here
  obtain rfl := Option.some.inj (found.symm.trans found')
  obtain rfl : k = .word := is.symm.trans kind
  exact there

/-- Whether the store has the word of each cell that a handle under a root
names whose type a strand's stack gives. -/
def wordsThereB [PointReading P] (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (m : Machine P) : Bool :=
  m.strands.all fun st => m.store.roots.all fun (r, h) =>
    (stackRootTy prog nodeOf (readFrames nodeOf st.frames) m.store r).all fun T =>
      (h.typedHandles tc T).all fun (o, k, _) => k != .word || (m.store.root? (.word o)).isSome

/-- The test gives that each such word is there, at a machine an execution
reaches. -/
theorem words_tested [PointReading P] {c : C} {env : Env} {tc : TypeCells Ty} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    (reach : Reaches c env (Machine.start c) m) (test : wordsThereB tc prog nodeOf m = true) :
    WordsThere tc prog nodeOf m := by
  intro _ st mem q o t get address names
  obtain ⟨handle, names⟩ := Bool.and_eq_true_iff.mp names
  obtain ⟨u, object⟩ : ∃ u, tc.object t = some (.word, u) := by
    cases object : tc.object t with
    | none => simp [object] at names
    | some p =>
      obtain ⟨k, u⟩ := p
      obtain rfl : k = .word := by simpa [object] using names
      exact ⟨u, rfl⟩
  have there := (rel_placeExists_of_get (fun r some_ => by
    obtain ⟨h, root⟩ := Option.isSome_iff_exists.mp some_
    exact (PlaceFrame.reached reach).2.1 r h (StrandLocal.mem_of_root? root)) get).1
  obtain ⟨T, root, walk⟩ := address_walk address there
  have held : (o, .word, u) ∈ Held.typedHandles tc t (.owned (.handle o)) :=
    mem_typed.mpr ⟨[], t, by simp [Owned.at?], by simp [typeAtPath], handle, object⟩
  have good : Good tc (((m.store.root? q.root).map (Held.typedHandles tc T)).getD []) m.store q.root T :=
    good_root fun v here o u mem => by
      rw [here]
      exact mem
  have listed := good.read walk get o _ held
  cases here : m.store.root? q.root with
  | none =>
    rw [here] at listed
    exact (List.not_mem_nil listed).elim
  | some v =>
    rw [here] at listed
    have all := List.all_eq_true.mp (List.all_eq_true.mp test st mem) _ (StrandLocal.mem_of_root? here)
    simp only [root, Option.all_some] at all
    simpa using List.all_eq_true.mp all _ listed

end HandleTypes
end Kernel
