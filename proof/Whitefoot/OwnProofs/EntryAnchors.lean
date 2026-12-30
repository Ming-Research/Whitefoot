import Whitefoot.StartTyped
import Whitefoot.OwnProofs.Anchors

/-!
# Frozen references supplied by the external caller [PROG-3, REF-2]

An external caller can keep a handle in its own binding without passing
that place as a selector. The start supplies a source even for an unused
argument. Only a parameter reached by the row needs protection against the
entry's writes. Forwarding preserves the original caller place and identity.
-/

namespace Kernel.EntryAnchors

variable {Ty : Type} {b : Body Ty} {start : EntryStart} {s t : Store}
  {p q r : Place} {k o : ObjId} {written : List Place}

/-- The same handle at the caller place still leads to the named value. -/
structure Live (s : Store) (q : Place) (k : ObjId) (p : Place) : Prop where
  handle : s.get? q = some (.owned (.handle k))
  reaches : EnteredFrom s q p

theorem Live.moved (h : Live s q k p) (kept : Anchors.ValuesKept s t)
    (same : t.get? q = s.get? q) : Live t q k p :=
  ⟨same.trans h.handle, Anchors.entered_moved kept
    (fun _ ⟨v, get, mem⟩ => ⟨v, same.trans get, mem⟩) h.reaches⟩

theorem Live.forward (h : Live s q k p) (path : p.covers r = true ∨ EnteredFrom s p r) :
    Live s q k r :=
  ⟨h.handle, path.elim h.reaches.under h.reaches.trans⟩

theorem Live.held (h : Live s q k p) (root : p.root = .frozen o) : ∃ a, HandleIn s a o := by
  obtain ⟨_, _, eq, chain⟩ := h.reaches
  obtain rfl := Root.frozen.inj (eq.symm.trans root)
  exact chain.held

/-- The outer handle comes from a particular path of a caller binding.
Only the writes supplied here have been shown to spare it. -/
structure Source (start : EntryStart) (written : List Place) (q : Place) (k : ObjId) : Prop where
  caller : ∃ x v, (x, v) ∈ start.caller ∧ q.root = .binding ([], 0) x ∧ v.at? q.path = some (.handle k)
  free : ∀ w ∈ written, w.covers q = false

theorem source (roots : ∀ a h, start.Holds a h → s.root? a = some h)
    (kept : HandleKept start written o) :
    ∃ q k, Source start written q k ∧ Live s q k ⟨.frozen o, []⟩ := by
  induction kept with
  | @caller x v path o mem atPath free =>
    let q : Place := ⟨.binding ([], 0) x, path⟩
    have get : s.get? q = some (.owned (.handle o)) := by
      have held := roots _ _ (.caller mem)
      cases path with
      | nil =>
        change some v = some (.handle o) at atPath
        rw [Option.some.inj atPath] at held
        exact held
      | cons i rest => simp only [q, Store.get?, held, atPath, Option.map_some]
    exact ⟨q, o, ⟨⟨x, v, mem, rfl, atPath⟩, free⟩, get, [], o, rfl, .last (Anchors.handle_in get)⟩
  | @frozen i z o _ obj kind mem ih =>
    obtain ⟨q, k, origin, live⟩ := ih
    have held := roots _ _ (.object obj)
    rw [kind] at held
    have inner : HandleIn s ⟨.frozen ([], i), []⟩ o := ⟨z.value, held, mem⟩
    exact ⟨q, k, origin, live.forward (.inr ⟨[], o, rfl, .last inner⟩)⟩

/-- Interface for the original argument and its entry copy. The same
parameter determines both the write set and the source. -/
def Origin (b : Body Ty) (start : EntryStart) (x : String) (h : Held) (o : ObjId) : Prop :=
  ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) ∧ (y, h) ∈ start.args ∧
    HandleKept start (if b.inRow y then startWrites b start else []) o

/-- An unused copy has a source at entry. Only the used case gives
clearance against the row, which is needed to carry liveness forward. -/
theorem of_origin {x : String} {h : Held}
    (roots : ∀ a v, start.Holds a v → s.root? a = some v)
    (origin : Origin b start x h o) (root : p.root = .frozen o) :
    ∃ y t q k, (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) ∧ (y, h) ∈ start.args ∧
      Source start (if b.inRow y then startWrites b start else []) q k ∧ Live s q k p := by
  obtain ⟨y, t, param, name, arg, kept⟩ := origin
  obtain ⟨q, k, src, get, xs, j, eq, chain⟩ := source roots kept
  exact ⟨y, t, q, k, param, name, arg, src, get, xs, j, root.trans eq, chain⟩

/-- Project only a used argument. The proof includes a range's base and
its selectors even when the range has no elements. -/
theorem used {x : String} {ty : Ty} {h : Held}
    (kept : FrozenKept b start) (roots : ∀ a v, start.Holds a v → s.root? a = some v)
    (param : (x, ty, BindMode.ref) ∈ b.params) (arg : (x, h) ∈ start.args)
    (read : b.row.any (·.path.param == x) = true) (named : p ∈ h.named) (root : p.root = .frozen o) :
    ∃ q k, Source start (startWrites b start) q k ∧ Live s q k p := by
  have part : p ∈ h.targets.getD [] ∨ p ∈ h.support.places := by
    cases hb : h.base <;>
      simpa [Held.named, Held.support, RefSupport.places, Held.basePlace, hb, or_assoc] using named
  have path := kept x ty h param arg p part o root
  rw [ite_eq_left read] at path
  obtain ⟨q, k, origin, get, xs, j, eq, chain⟩ := source roots path
  exact ⟨q, k, origin, get, xs, j, root.trans eq, chain⟩

end Kernel.EntryAnchors
