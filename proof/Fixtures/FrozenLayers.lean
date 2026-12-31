import Fixtures.MemberTransfer
import Whitefoot.ConcurrencyProof.BorrowDependencies

/-! # The layers of a route come from the views, and from its own handles [PAR-1, SHARE-1]

The run of `Fixtures/MemberTransfer.lean` launches two members that both hold a
reference to the starter's `A`, a handle of a frozen object. The object's other
handle was in the starter's `B` until the launch moved it into the second
member. The views here say something else than the run does: the second
member's view declares a write to `A`, which that member never makes.

- The first member keeps the object by `A`, and by no other handle.
- `A` has no layer at the launch, because a view declares a write to it. No
  machine of the run has such a write of the second member, so a condition on
  the events would let it pass.
- `B` has its layer, since no view writes it. It names the same object, but a
  layer of `B` protects no route by `A`: the pair is refused.
-/

namespace Probe.MemberTransfer.RouteLayers

open Kernel Kernel.FrozenBorrow Kernel.FrozenBorrow.Order Probe.Concurrency Probe.MemberTransfer

def writeA : FootAccess Place := { use := .write, place := some A }

/-- The first member's view has no access, the second's one write to `A`. -/
def views : Views Place := fun _ _ => .run [{ accesses := [] }, { accesses := [writeA] }]

/-- Each place of a view stands for itself. -/
def reading : Denotes Place := fun _ _ =>
  { place := fun _ q x => x = q, words := fun _ _ _ => False, found := fun _ _ _ _ => False }

def linkA : Link := ⟨A, obj⟩
def linkB : Link := ⟨B, obj⟩

/-- The one launch of the run, with both members. -/
def site : MemberSite Point where
  before := shared
  starter := parent .launch 2
  frame := frame [] .launch
  entries := entries handle
  cells := []
  next := .done
  store := made.store
  start := launched

theorem site_occurs : site.Occurs code env launched :=
  ⟨toShare, rfl, rfl, rfl, ⟨[], rfl⟩, ⟨_, launch_row⟩, rfl, launch_step, .refl _⟩

theorem starts_x : site.Starts X xKey :=
  ⟨rfl, rfl, rfl, by decide, rfl, List.not_mem_nil, List.mem_cons_self⟩

theorem starts_y : site.Starts Y yKey :=
  ⟨rfl, rfl, rfl, by decide, rfl, List.not_mem_nil, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- `A` keeps the object for the first member, which reads no handle. -/
theorem route_a : Retaining launched X [linkA] obj where
  path := ⟨.first linkA (.inl ⟨_, _, rfl⟩), fun l mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl, rfl⟩⟩
  holding := fun l mem u root => by
    obtain rfl := List.mem_singleton.mp mem
    have root : Root.binding ([], 0) "A" = .state u := root
    cases root
  origin := fun l mem => by
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨fun act name root => ?_, fun act name root => ?_⟩
    · have root : Root.binding ([], 0) "A" = .binding act name := root
      obtain ⟨rfl, _⟩ := Root.binding.inj root
      rintro x ⟨st, look, plain⟩
      have look : [waiting, xStart, yStart].find? (·.id == x) = some st := look
      have mem : st ∈ [waiting, xStart, yStart] := List.mem_of_find?_eq_some look
      have id : st.id = x := by simpa using List.find?_some look
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · subst id
        exact ⟨fun _ => List.nil_prefix, fun _ => List.nil_prefix⟩
      · exact (Bool.false_ne_true plain.symm).elim
      · exact (Bool.false_ne_true plain.symm).elim
    · have root : Root.binding ([], 0) "A" = .binding act name := root
      obtain ⟨rfl, _⟩ := Root.binding.inj root
      exact List.nil_prefix

/-- No member's own storage, and no view's write, is `B`. -/
theorem layers_b : Layers code env views reading launched (launched.originOf X) B := by
  intro b y z k l _ _ _ ne memY memZ pre
  have origin : launched.originOf X = X := rfl
  rw [origin] at pre
  have memY : (y, k) ∈ [(X, xKey), (Y, yKey)] := memY
  have memZ : (z, l) ∈ [(X, xKey), (Y, yKey)] := memZ
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at memY memZ
  rcases memY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases memZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl ne
    · refine .inr (.inr ⟨fun own => Bool.false_ne_true own, fun u mem _ _ => ?_⟩)
      have mem : u ∈ [writeA] := mem
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨A, rfl, fun x is => ?_⟩
      obtain rfl : x = A := is
      decide +kernel
  · exact absurd (List.isPrefixOf_iff_prefix.mpr pre) (by decide)

/-- The second member's view declares a write to `A`, so `A` has no layer. -/
theorem no_layers_a {p : Place} (root : p.root = A.root) :
    ¬ Layers code env views reading launched (launched.originOf X) p := by
  intro layers
  have covers : A.covers p = true := ov_covers_iff.mpr ⟨root.symm, List.nil_prefix⟩
  rcases layers site X Y xKey yKey site_occurs starts_x starts_y (by decide) List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self) (List.prefix_refl _) with ⟨a, own | ⟨_, listed⟩, cover⟩ | own | caller
  · rw [(ov_covers_iff.mp cover).1, root] at own
    exact Bool.false_ne_true own
  · rw [(ov_covers_iff.mp cover).1, root] at listed
    simp only [show A.root.immutableB = false from rfl, Bool.false_eq_true, ↓reduceIte] at listed
    obtain ⟨u, mem, _⟩ := listed
    exact List.not_mem_nil (show u ∈ ([] : List (FootAccess Place)) from mem)
  · rw [root] at own
    exact Bool.false_ne_true own
  · obtain ⟨q, place, away⟩ := caller.apart writeA (show writeA ∈ [writeA] from List.mem_cons_self) rfl rfl
    have place : some A = some q := place
    cases place
    have apart := away A rfl
    unfold Place.overlaps at apart
    rw [covers, Bool.true_or] at apart
    cases apart

/-- Every way the first member keeps the object starts at `A`. -/
theorem only_a {ls : List Link} (held : Retaining launched X ls obj) :
    ∃ l ∈ ls, l.place.root = A.root ∧ ∃ act x, l.place.root = .binding act x := by
  have base : ∀ {ls : List Link} {o : ObjId}, Chain ls o →
      ∃ l ∈ ls, (∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u := by
    intro ls o chain
    induction chain with
    | first l root => exact ⟨l, List.mem_cons_self, root⟩
    | inner _ _ _ ih => exact ih.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  obtain ⟨l, mem, root⟩ := base held.path.chain
  obtain ⟨w, stored, has⟩ := Store.handleAtRoot (held.path.links l mem).1
    (show l.obj ∈ (Held.owned (.handle l.obj)).handleList from List.mem_cons_self)
  have stored : (l.place.root, w) ∈ (H.root, handle) :: refs ++ [(A.root, handle), payload] := stored
  simp only [refs, payload, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at stored
  have no_handle : ∀ v : Held, v.handleList = [] → l.obj ∉ v.handleList :=
    fun v none_ has => List.not_mem_nil (none_ ▸ has)
  rcases stored with ⟨at_, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨at_, _⟩ | ⟨_, rfl⟩
  · have near := (held.origin l mem).near (Y, 0) "H" at_
    exact absurd (List.isPrefixOf_iff_prefix.mpr near) (by decide +kernel)
  · exact absurd has (no_handle _ rfl)
  · exact absurd has (no_handle _ rfl)
  · exact ⟨l, mem, at_, _, _, at_⟩
  · exact absurd has (no_handle _ (by decide +kernel))

/-- The route is by `A` and the layer is of `B`. Each of the two is there, and
no single route has both. -/
theorem split_refused :
    (∃ ls, Retaining launched X ls obj) ∧
    (∃ ls, Chain ls obj ∧ ∀ l ∈ ls, Layers code env views reading launched (launched.originOf X) l.place) ∧
    ¬ Supported code env views reading launched launched X obj := by
  refine ⟨⟨_, route_a⟩, ⟨[linkB], .first linkB (.inl ⟨_, _, rfl⟩), fun l mem => ?_⟩, ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact layers_b
  · rintro ⟨ls, held, layers⟩
    obtain ⟨l, mem, root, bound⟩ := only_a held
    exact no_layers_a root (layers l mem (.inl bound))

private def spares (e : Event) : Bool :=
  !(Y.isPrefixOf e.origin && match e.kind with
    | .access w => w.writes && w.place.overlaps A
    | _ => false)

/-- The second member makes no write that meets `A` at any machine of the run,
although its view declares one. -/
theorem never_written {m : M} (path : Reaches code env launched m) {e : Event} (mem : e ∈ m.trace.toList)
    (under : Y <+: e.origin) {w : Access} (kind : e.kind = .access w) (writes : w.writes = true) :
    w.place.overlaps A = false := by
  obtain ⟨j, rfl, same⟩ := after_launch path .launched rfl rfl
  have all : (snapshot j).trace.toList.all spares = true := by
    cases j <;> first | decide +kernel | cases same
  have ok := List.all_eq_true.mp all e mem
  have here : Y.isPrefixOf e.origin = true := List.isPrefixOf_iff_prefix.mpr under
  simpa [spares, here, kind, writes] using ok

end Probe.MemberTransfer.RouteLayers
