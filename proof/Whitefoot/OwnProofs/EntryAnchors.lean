module

public import Whitefoot.StartTyped
public import Whitefoot.OwnProofs.Anchors

/-!
# Frozen references supplied by the external caller [PROG-3, REF-2]

An external caller can keep a handle in its own binding without passing
that place as a selector. The start supplies a source even for an unused
argument. Only a parameter reached by the row needs protection against the
entry's writes. Forwarding preserves the original caller place and identity.
-/

@[expose] public section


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

theorem Live.leads (h : Live s q k ⟨.frozen o, []⟩) : ∃ ys, Leads s q ys o := by
  obtain ⟨ys, j, eq, chain⟩ := h.reaches
  obtain rfl := Root.frozen.inj eq
  exact ⟨ys, chain⟩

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

/-- A source and its current handle travel together. The original
parameter and the caller's handle remain fixed when passing a descendant. -/
structure ProtectedBy (b : Body Ty) (start : EntryStart) (x : String) (s : Store)
    (q : Place) (k : ObjId) (p : Place) : Prop where
  used : b.inRow x = true
  source : Source start (startWrites b start) q k
  live : Live s q k p

theorem ProtectedBy.forward {x : String} (h : ProtectedBy b start x s q k p)
    (path : p.covers r = true ∨ EnteredFrom s p r) : ProtectedBy b start x s q k r :=
  ⟨h.used, h.source, h.live.forward path⟩

theorem ProtectedBy.moved {x : String} (h : ProtectedBy b start x s q k p)
    (kept : Anchors.ValuesKept s t)
    (spared : ∀ a i, Source start (startWrites b start) a i →
      s.get? a = some (.owned (.handle i)) → t.get? a = some (.owned (.handle i))) :
    ProtectedBy b start x t q k p :=
  ⟨h.used, h.source, h.live.moved kept ((spared q k h.source h.live.handle).trans h.live.handle.symm)⟩

/-- External sources protect just the entry parameters actually used.
Selector backing is still checked independently, including key sets. -/
def Supports (b : Body Ty) (start : EntryStart) (s : Store) (x : String) (h : Held) : Prop :=
  (∀ a ∈ h.selectors, selectorBacked (s.get? a) = true) ∧
  ∀ z ∈ h.named, ∀ i, z.root = .frozen i →
    ∃ q k, Source start (if b.inRow x then startWrites b start else []) q k ∧ Live s q k z

private theorem named_part {h : Held} {z : Place} (named : z ∈ h.named) :
    z ∈ h.targets.getD [] ∨ z ∈ h.support.places := by
  cases hb : h.base <;>
    simpa [Held.named, Held.support, RefSupport.places, Held.basePlace, hb, or_assoc] using named

theorem supports {x : String} {ty : Ty} {h : Held}
    (kept : FrozenKept b start) (roots : ∀ a v, start.Holds a v → s.root? a = some v)
    (param : (x, ty, BindMode.ref) ∈ b.params) (arg : (x, h) ∈ start.args)
    (backed : ∀ a ∈ h.selectors, selectorBacked (s.get? a) = true) : Supports b start s x h := by
  refine ⟨backed, fun z named i root => ?_⟩
  have part := named_part named
  obtain ⟨q, k, origin, get, xs, j, eq, chain⟩ := source roots (kept x ty h param arg z part i root)
  exact ⟨q, k, origin, get, xs, j, root.trans eq, chain⟩

/-- A parameter reached by the row can use the same live-object test as
an ordinary call. An unused parameter has only its initial source. -/
theorem live_of_used {x : String} {ty : Ty} {h : Held}
    (kept : FrozenKept b start) (param : (x, ty, BindMode.ref) ∈ b.params)
    (arg : (x, h) ∈ start.args) (read : b.inRow x = true)
    (backed : ∀ a ∈ h.selectors, selectorBacked (s.get? a) = true) :
    LiveSupport (lentObjects (some b) start) s x h := by
  refine Anchors.live_iff.mpr ⟨backed, Anchors.anchored_iff.mpr ?_⟩
  intro z named frozen
  have part := named_part named
  cases root : z.root with
  | frozen o =>
    have src := kept x ty h param arg z part o root
    unfold Body.inRow at read
    rw [ite_eq_left read] at src
    refine .inl ⟨o, root, ?_⟩
    unfold lentObjects
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨b, rfl, src⟩
  | _ => simp [root, Root.isFrozen] at frozen

/-- A caller place lies outside the entry activation, including when
the caller lends another reference into that same binding. -/
theorem Source.outside (source : Source start written q k) (y : String) :
    q.root ≠ .binding start.act y := by
  obtain ⟨x, v, mem, eq, _⟩ := source.caller
  rw [eq, EntryStart.act_of_caller (x := x) (List.mem_map_of_mem mem)]
  simp

/-- Transfer every selected source while binding or removing the entry's
arguments. The original parameter still determines the protected writes. -/
theorem Supports.moved {x : String} {h : Held} (support : Supports b start s x h)
    (selectors : ∀ a ∈ h.selectors, t.get? a = s.get? a)
    (caller : ∀ a : Place, (∀ y, a.root ≠ .binding start.act y) → t.get? a = s.get? a)
    (values : Anchors.ValuesKept s t) : Supports b start t x h := by
  refine ⟨fun a mem => ?_, fun z mem i root => ?_⟩
  · rw [selectors a mem]
    exact support.1 a mem
  · obtain ⟨a, j, src, live⟩ := support.2 z mem i root
    exact ⟨a, j, src, live.moved values (caller a src.outside)⟩

theorem Supports.protect {x : String} {h : Held} (support : Supports b start s x h)
    (read : b.inRow x = true) (named : p ∈ h.named) (root : p.root = .frozen o) :
    ∃ q k, ProtectedBy b start x s q k p := by
  obtain ⟨q, k, src, live⟩ := support.2 p named o root
  rw [ite_eq_left read] at src
  exact ⟨q, k, read, src, live⟩

/-- The actual caller supplies selector backing. The entry's original
frozen-reference check supplies the remaining part of the argument proof. -/
theorem arguments [DecidableEq Ty] {tc : TypeCells Ty} {rt : Root → Option Ty}
    (values : ArgumentValues tc s rt b start.args
      (fun _ h => ∀ a ∈ h.selectors, selectorBacked (s.get? a) = true))
    (kept : FrozenKept b start) (roots : ∀ a v, start.Holds a v → s.root? a = some v) :
    ArgumentValues tc s rt b start.args (Supports b start s) :=
  ⟨values.owned, values.reference,
    fun x ty par h mem => supports kept roots par mem (values.selectors x ty par h mem), values.parts⟩

/-- Only the used parameters need the source to remain live after entry. -/
def Uses (b : Body Ty) (start : EntryStart) (s : Store) (x : String) (h : Held) : Prop :=
  b.inRow x = true → ∀ z ∈ h.named, ∀ i, z.root = .frozen i →
    ∃ q k, ProtectedBy b start x s q k z

theorem Supports.uses {x : String} {h : Held} (support : Supports b start s x h) :
    Uses b start s x h :=
  fun read _ named _ root => support.protect read named root

theorem Uses.moved {x : String} {h : Held} (uses : Uses b start s x h)
    (kept : Anchors.ValuesKept s t)
    (spared : ∀ a i, Source start (startWrites b start) a i →
      s.get? a = some (.owned (.handle i)) → t.get? a = some (.owned (.handle i))) :
    Uses b start t x h := by
  intro read z named i root
  obtain ⟨a, j, protectedAt⟩ := uses read z named i root
  exact ⟨a, j, protectedAt.moved kept spared⟩

end Kernel.EntryAnchors
