module

public import Whitefoot.OwnProofs.ExitScopeOwn
public import Whitefoot.OwnProofs.ReferenceNames
public import Whitefoot.OwnProofs.WaitingAbove

/-!
# What a scope exit releases holds no reference (part L4, #2124)

`wholeBindingReleaseHoldsNoRef` says this of the machine in which the release
is the next step. `scope_owned` says it of the store the row leaves, before any
release is done: the bindings a scope exit queues are no reference variables of
the function and no entry copies (`ExitHistory.Due`),
and only under such names does an activation hold a reference
(`ReferenceNames.Names`).
-/

@[expose] public section


namespace Kernel
namespace ReferenceNames

open ExitHistory

variable {C P Ty : Type} [DecidableEq Ty] [Code C P] {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}

/-- The binding of a release a scope exit queues holds no reference in the
store the row leaves. -/
theorem scope_owned {ends : List String} {rs : List (Place × (Owned → List ObjId))} {n : P}
    {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es (.scopeExit ends rs n)) :
    ∀ x ∈ rs, ∀ h, u.root? x.1.root = some h → h.targets = none := by
  intro x mem h held
  obtain ⟨callers, frames⟩ := run.2.2.2.2.2
  obtain ⟨i, lt, at_⟩ := List.mem_iff_getElem.1 mem
  have cut : (queued rs).drop i = Pending.release x.1 x.2 :: queued (rs.drop (i + 1)) := by
    unfold queued
    rw [← List.map_drop, List.drop_eq_getElem_cons lt, at_]
    rfl
  have due := scope_due reach run res callers i _ _ cut
  obtain ⟨y, whose⟩ := ScopeOwn.exit_places reach run res rfl x mem
  rcases due with ⟨k, o, eq⟩ | ⟨g, cs, eq, z, root, entry, _, ⟨fn, j, b, pt, hb, own⟩, _⟩ | ⟨_, none_, _⟩ | replacedDue
  · rw [eq] at whose
    cases k <;> cases whose
  · have same := (List.cons.inj eq).1
    subst same
    have before : NamesAt R m.store f := WaitingAbove.at_top (nameTracking R) reach run frames
    rcases row_names reach run res before with ⟨fn', b', node, hb', names, k, point⟩ | library
    rotate_left
    · have off := (library.stays _ _ _ res n (by simp [Control.continuations])).1
      exact absurd (off.symm.trans pt) (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pt.symm.trans point))
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    cases ht : h.targets with
    | none => rfl
    | some ts =>
      exfalso
      rw [root] at held
      obtain ⟨r, sel⟩ := selects_some ht
      rcases names z r ⟨h, ts, held, ht, .inl sel⟩ with ⟨t, decl⟩ | ⟨y, _, eq⟩
      · exact own t decl
      · exact entry y.1 eq
  · cases none_
  · obtain ⟨a, _, replaced, _, root, _⟩ := replacedDue
    have same : f.act = a := (Root.binding.inj (whose.symm.trans root)).1
    exact (replaced.ne { f with point := n } List.mem_cons_self same).elim

end ReferenceNames
end Kernel
