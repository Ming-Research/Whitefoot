module

public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.ConcurrencyProof.ReplayEdits

/-! # The same edit in the actual and the isolated run (#1124)

A member's step makes the same edits in the actual run and in its isolated
run, from two stores that need not be equal. `Edited a b a' b'` says that
going from `a` and `b` to `a'` and `b'` keeps the agreement of every place,
and also the agreement about its parent that a later write needs
(`StorePut.Agrees`). The lemmas give it for a write, for a root set as a
whole, for an activation begun or ended, and for one edit after another.

`outsideBack`, `retainedBack` and `agreesAfter` carry a member's comparison
over such a step: what is protected and alive after the step was so before
it. `admittedRelease` says that a release a control admits is owed by the
program, so that both runs count it alike (`MemberControl`).

The proofs about rows (`MemberRows.lean`) and about releases
(`MemberPending.lean`) use these lemmas. They are stated for a place or a
queue, so that they serve both.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's store and machine for part L12's comparison.
-/

@[expose] public section


namespace Kernel
namespace MemberEdits

open StorePut (Agrees)
open ReplayEdits (agrees_left agrees_right agrees_of_root get?_of_root)

/-! ## Two stores under the same edit -/

/-- What `a` and `b` agree on, `a'` and `b'` agree on. -/
structure Edited (a b a' b' : Store) : Prop where
  place : ∀ p, PlaceAgrees a b p → PlaceAgrees a' b' p
  entry : ∀ p, Agrees a b p → Agrees a' b' p

theorem Edited.refl (a b : Store) : Edited a b a b := ⟨fun _ h => h, fun _ h => h⟩

theorem Edited.trans {a b a' b' a'' b'' : Store} (h : Edited a b a' b') (g : Edited a' b' a'' b'') :
    Edited a b a'' b'' :=
  ⟨fun p k => g.place p (h.place p k), fun p k => g.entry p (h.entry p k)⟩

theorem Edited.put {a b a' b' : Store} {x : Place} {h : Option Held}
    (left : a.put x h = some a') (right : b.put x h = some b')
    (la : a.placeExists x = true) (lb : b.placeExists x = true) : Edited a b a' b' :=
  ⟨fun _ same => StorePut.agreesPut same left right la lb,
    fun _ same => Agrees.put same left right la lb⟩

theorem entry_of_root {s t : Store} {p : Place} (h : s.root? p.root = t.root? p.root) :
    s.selectsEntry p = t.selectsEntry p := by
  simp only [Store.selectsEntry, get?_of_root (p := ⟨p.root, p.path.dropLast⟩) h]

/-- An edit of whole roots: each root is kept on both sides, or is the same
on both sides afterwards. -/
theorem Edited.roots {a b a' b' : Store}
    (each : ∀ r, (a'.root? r = a.root? r ∧ a'.rootExists r = a.rootExists r ∧
        b'.root? r = b.root? r ∧ b'.rootExists r = b.rootExists r) ∨
      (a'.root? r = b'.root? r ∧ a'.rootExists r = b'.rootExists r)) : Edited a b a' b' := by
  have place : ∀ p, PlaceAgrees a b p → PlaceAgrees a' b' p := by
    intro p same
    rcases each p.root with ⟨ra, ea, rb, eb⟩ | ⟨r, e⟩
    · exact agrees_left ra ea (agrees_right rb eb same)
    · exact agrees_of_root r e
  refine ⟨place, fun p same => ⟨place p same.1, ?_⟩⟩
  rcases each p.root with ⟨ra, _, rb, _⟩ | ⟨r, _⟩
  · exact (entry_of_root ra).trans (same.2.trans (entry_of_root rb).symm)
  · exact entry_of_root r

theorem Edited.setRoot (a b : Store) (r : Root) (h : Option Held)
    (live : a.rootExists r = b.rootExists r) : Edited a b (a.setRoot r h) (b.setRoot r h) := by
  refine .roots fun x => ?_
  by_cases e : x = r
  · subst e
    refine .inr ⟨?_, ?_⟩
    · rw [Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [FrameStep.rootExists_setRoot, FrameStep.rootExists_setRoot, live]
  · exact .inl ⟨Store.root?_setRoot_other _ _ e, FrameStep.rootExists_setRoot _ _ _ _,
      Store.root?_setRoot_other _ _ e, FrameStep.rootExists_setRoot _ _ _ _⟩

/-- Whether a root is a binding of an activation. -/
theorem bindingOf (r : Root) (act : ActId) : (∃ n, r = .binding act n) ∨ ∀ n, r ≠ .binding act n := by
  by_cases h : ∃ n, r = .binding act n
  · exact .inl h
  · exact .inr fun n e => h ⟨n, e⟩

theorem Edited.drop (a b : Store) (act : ActId) :
    Edited a b (a.dropActivation act) (b.dropActivation act) := by
  refine .roots fun r => ?_
  rcases bindingOf r act with ⟨n, rfl⟩ | other
  · refine .inr ⟨?_, ?_⟩
    · rw [FrameStep.root?_drop_self, FrameStep.root?_drop_self]
    · rw [ReplayEdits.rootExists_dropped, ReplayEdits.rootExists_dropped]
  · exact .inl ⟨FrameStep.root?_drop_other _ _ other, ReplayEdits.rootExists_drop _ _ other,
      FrameStep.root?_drop_other _ _ other, ReplayEdits.rootExists_drop _ _ other⟩

/-- Binding the same arguments gives a root the same value on both sides
where it held the same. -/
theorem bindArgs_root {a b : Store} {act : ActId} {args : List (String × Held)} {r : Root}
    (same : a.root? r = b.root? r) : (bindArgs a act args).root? r = (bindArgs b act args).root? r := by
  suffices ∀ (args : List (String × Held)) (x y : Store), x.root? r = y.root? r →
      (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) x).root? r =
        (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) y).root? r from
    this args _ _ same
  intro args
  induction args with
  | nil => exact fun _ _ h => h
  | cons hd tl ih =>
    intro x y h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    by_cases e : r = .binding act hd.1
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e, h]

theorem bindArgs_exists_self (s : Store) (act : ActId) (args : List (String × Held)) (n : String) :
    (bindArgs s act args).rootExists (.binding act n) = true := by
  show (bindArgs s act args).acts.contains act = true
  rw [(FrameStep.bindArgs_roots s act args).1]
  simp

theorem bindArgs_exists_other (s : Store) (act : ActId) (args : List (String × Held)) {r : Root}
    (other : ∀ n, r ≠ .binding act n) : (bindArgs s act args).rootExists r = s.rootExists r := by
  cases r with
  | binding x n =>
    have ne : x ≠ act := fun e => other n (by rw [e])
    show (bindArgs s act args).acts.contains x = s.acts.contains x
    rw [(FrameStep.bindArgs_roots s act args).1, List.contains_cons]
    simp [ne]
  | _ => rfl

/-- An activation begun on both sides, none of whose names holds a value. -/
theorem Edited.bind {a b : Store} {act : ActId} (args : List (String × Held))
    (left : ∀ n, a.root? (.binding act n) = none) (right : ∀ n, b.root? (.binding act n) = none) :
    Edited a b (bindArgs a act args) (bindArgs b act args) := by
  refine .roots fun r => ?_
  rcases bindingOf r act with ⟨n, rfl⟩ | other
  · exact .inr ⟨bindArgs_root ((left n).trans (right n).symm),
      by rw [bindArgs_exists_self, bindArgs_exists_self]⟩
  · exact .inl ⟨(FrameStep.bindArgs_roots a act args).2 r other, bindArgs_exists_other a act args other,
      (FrameStep.bindArgs_roots b act args).2 r other, bindArgs_exists_other b act args other⟩

/-! ## The comparison after a step -/

section
variable {C P : Type} [Code C P] {c : C} {env env' : Env} {m m' n n' start : Machine P}
  {y : StrandId} {t t' : Strand P} {p : Place}

/-- What no outside step up to the successor touches, none up to here
touches. -/
theorem outsideBack (step : Reaches c env m m') (h : OutsidePreserves c env start m' y p) :
    OutsidePreserves c env start m y p :=
  fun u v src before move after outside =>
    h u v src before move (Lineage.append after step) outside

/-- What is retained after both steps was retained before them: an object's
life only ends, and the strand reaches the same state. -/
theorem retainedBack (lm : OtherStep.Inv m) (ln : OtherStep.Inv n) (left : Reaches c env m m')
    (right : Reaches c env' n n')
    (holding : t'.reach.holding = t.reach.holding) (h : MemberRetained m' n' t' p) :
    MemberRetained m n t p := by
  unfold MemberRetained at h ⊢
  cases root : p.root with
  | frozen o | word o =>
    rw [root] at h
    exact ⟨ReplaySides.aliveBack left lm h.1, ReplaySides.aliveBack right ln h.2⟩
  | state o =>
    simp only [root, MemberStorage] at h ⊢
    rw [← holding]
    exact h
  | _ => simp only [root, MemberStorage]

/-- The storage part of a position, after both runs made the same edits. -/
theorem agreesAfter (lm : OtherStep.Inv m) (ln : OtherStep.Inv n) (left : Reaches c env m m')
    (right : Reaches c env' n n')
    (holding : t'.reach.holding = t.reach.holding) (edited : Edited m.store n.store m'.store n'.store)
    (before : ∀ p, MemberRetained m n t p → OutsidePreserves c env start m y p →
      PlaceAgrees m.store n.store p) :
    ∀ p, MemberRetained m' n' t' p → OutsidePreserves c env start m' y p →
      PlaceAgrees m'.store n'.store p :=
  fun p kept outside =>
    edited.place p (before p (retainedBack lm ln left right holding kept) (outsideBack left outside))

end

/-! ## Releases a control admits -/

/-- A release whose place admits its consumption is owed by the program and
not by the end of an object's life. -/
theorem admittedRelease {P : Type} {m : Machine P} {p : Place} {walk : Owned → List ObjId}
    {holding : List ObjId}
    (admits : ({ kind := .consume, place := p } : Access).admitted holding = true)
    (live : ∀ o ∈ holding, ∃ ob, m.obj? o = some ob ∧ ob.live = true) :
    (Pending.release p walk).programPlace m = true := by
  show (m.cleanupObject? p).isNone = true
  unfold Machine.cleanupObject?
  cases root : p.root with
  | binding | constant => rfl
  | frozen o | word o => simp [Access.admitted, root] at admits
  | state o =>
    obtain ⟨ob, look, alive⟩ := live o (by simpa [Access.admitted, root] using admits)
    simp [look, alive]

end MemberEdits
end Kernel
