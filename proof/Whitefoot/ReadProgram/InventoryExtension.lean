import Whitefoot.ReadProgram.Reader

namespace Kernel.ReadProgram
open Modules

private def Keeps {A : Type} (x y : Option A) := ∀ a, x = some a → y = some a

private theorem Keeps.same {A : Type} (x : Option A) : Keeps x x := fun _ h => h
private theorem Keeps.map {A B : Type} {x y : Option A} (h : Keeps x y) (f : A → B) :
    Keeps (x.map f) (y.map f) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [h a ha]
  rfl

private theorem Keeps.bind {A B : Type} {x y : Option A} {f g : A → Option B}
    (h : Keeps x y) (k : ∀ a, Keeps (f a) (g a)) : Keeps (x.bind f) (y.bind g) := by
  intro b hb
  obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp hb
  rw [h a ha]
  exact k a _ hb

private theorem Keeps.fold {A : Type} {f g : Option A → Nat → Option A}
    (k : ∀ a b j, Keeps a b → Keeps (f a j) (g b j)) (js : List Nat) {x y : Option A}
    (h : Keeps x y) : Keeps (js.foldl f x) (js.foldl g y) := by
  induction js generalizing x y with
  | nil => exact h
  | cons j js ih => exact ih (k x y j h)

private theorem Keeps.whole {A : Type} {x y : Option (A × TyRef)} (h : Keeps x y) :
    Keeps (readWhole x) (readWhole y) := by
  intro a read
  cases x with
  | none => cases read
  | some p => rw [h p rfl]; exact read

private theorem Keeps.each {A B : Type} {f g : A → Option B}
    (h : ∀ x, Keeps (f x) (g x)) (xs : List A) : Keeps (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact .same _
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact (h a).bind fun b => ih.bind fun _ => .same _

private theorem tokens (b : Built) (n : Nat) :
    (∀ r, Keeps (Ty.ofTyRef b.parts.inv 0 n r) (Ty.ofTyRef b.inv 0 n r)) ∧
    (∀ r, Keeps (FnTy.ofTyRef b.parts.inv 0 n r) (FnTy.ofTyRef b.inv 0 n r)) := by
  induction n with
  | zero => exact ⟨fun _ => .same _, fun _ => .same _⟩
  | succ n ih =>
    constructor
    · intro r
      cases r with
      | nil => exact .same _
      | cons t rest =>
        cases t <;> try exact .same _
        rename_i h a
        rw [Ty.ofTyRef, Ty.ofTyRef]
        split
        · exact .same _
        split
        · exact (ih.1 rest).map _
        cases found : b.parts.inv.decls.find? (·.1.text == h) with
        | none => intro _ read; cases read
        | some pair =>
          have atEnd : b.inv.decls.find? (·.1.text == h) = some pair := by
            simp [Built.inv,List.find?_append,found]
          rw [atEnd]
          rcases pair with ⟨id,d⟩
          dsimp only
          apply Keeps.map
          refine Keeps.fold ?_ _ (.same _)
          intro x y j prev
          unfold Ty.readArg
          apply prev.bind
          rintro ⟨ts,cs,fs,r⟩
          dsimp only
          split
          · exact (ih.1 r).map _
          split
          · exact .same _
          · exact (ih.2 r).map _
    · intro r
      cases r with
      | nil => exact .same _
      | cons t rest =>
        cases t <;> try exact .same _
        rw [FnTy.ofTyRef,FnTy.ofTyRef]
        apply Keeps.bind
        · refine Keeps.fold ?_ _ (.same _)
          intro x y j prev
          unfold FnTy.readArg
          apply prev.bind
          rintro ⟨ts,cs,r⟩
          dsimp only
          split
          · exact .same _
          · exact (ih.1 r).map _
        · rintro ⟨ts,cs,r⟩
          dsimp only
          apply Keeps.map
          refine Keeps.fold ?_ _ (.same _)
          intro x y j prev
          unfold FnTy.readNext
          apply prev.bind
          rintro ⟨fs,r⟩
          exact (ih.2 r).map _

theorem args_extended (b : Built) {nt : Nat} {tys : List TyRef} {args}
    (read : instanceArgs b.parts.inv nt tys = some args) :
    instanceArgs b.inv nt tys = some args := by
  unfold instanceArgs at read ⊢
  obtain ⟨ts, h, rest⟩ := Option.bind_eq_some_iff.mp read
  have good : Keeps ((tys.take nt).mapM fun r => readWhole (Ty.ofTyRef b.parts.inv 0 (r.length + 1) r))
      ((tys.take nt).mapM fun r => readWhole (Ty.ofTyRef b.inv 0 (r.length + 1) r)) :=
    Keeps.each (fun r => ((tokens b _).1 r).whole) _
  rw [good ts h]
  exact rest

theorem fns_extended (b : Built) {fns : List Inst} {args}
    (read : instanceFns b.parts.inv fns = some args) :
    instanceFns b.inv fns = some args := by
  have good : Keeps (instanceFns b.parts.inv fns) (instanceFns b.inv fns) :=
    Keeps.each (fun (i : Inst) => ((tokens b (i.toTyRef.length + 1)).2 i.toTyRef).whole) fns
  exact good args read

end Kernel.ReadProgram
