module

public import Whitefoot.DescribeProof.Returns.SelectedOperands
public import Whitefoot.DescribeProof.SavedPlaces.StoreView
public import Whitefoot.StateProof.Edges

/-! # The root supporting a selected argument across a whole move [REF-2] -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof SavedPlaces HeldReferences

variable {σ : StateSetting} {S T : State σ} {v : SValuation} {a b : ArrivalAt σ}
  {x : String} {t : RefTarget} {g : Held} {p : Place}

/-- A projected map lies below one of the places in the original capture.
Its root is determined even when the new selection takes no entries. -/
private theorem map_root {map base : Place} {q : Path} {ev : String}
    (cover : CoversUnder σ S a v) (ver : S.rootVer t.root = some ev)
    (atBase : a.place t.root = some base) (proj : S.projectionOf t.root = t.projection)
    (lands : LandsFrom t.projection (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v S))) map q) :
    map.root = base.root := by
  cases h : t.projection with
  | none =>
    rw [h, cover.2.1, atBase] at lands
    obtain ⟨z, hz, eq⟩ := lands
    cases hz
    exact congrArg Place.root eq
  | some c =>
    obtain ⟨d, formal, _, rfl⟩ := projection_formal (proj.trans h)
    obtain ⟨z, held, ty, pos, read, _, typed⟩ := formal_captured cover (mem_of_lookup _ ver) formal
    have same : z = base := Option.some.inj (pos.symm.trans atBase)
    subst z
    rw [h, Option.bind_some, read] at lands
    obtain ⟨run, es, ks, i, e, tail, value, lookup, _, eq⟩ := lands
    cases value
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    have anchor : base = run.toPlace := typed.1.1.1.2
    obtain ⟨el, _, all⟩ := (Option.any_eq_true _ _).mp typed.2
    have below := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 all e (List.mem_of_getElem? lookup))).1
    rw [eq, anchor]
    exact (covers_iff.1 below).1

theorem selection_move_store (cover : CoversUnder σ S a v) (caps : Captured S v a)
    (loc : LocatedSelection S v a x t g) (whole : p.path = [])
    (safe : g.endedBy (.consume p) = false) (put : a.store.put p none = some b.store)
    (same : a.sameBut b) (formal : T.formal? t.root = S.formal? t.root) :
    a.place t.root ≠ some p ∧ rootContent T b t.root = rootContent S a t.root := by
  obtain ⟨_, map, keys, selectors, _, _, rfl, _, _, _, proj, ev, ver, _, _, _, q, _, _, path, _⟩ := loc
  have mem := mem_of_lookup S.roots ver
  obtain ⟨base, pos, _⟩ := cover.2.2.2.1 (t.root, ev) mem
  change a.place t.root = some base at pos
  have root := map_root (t := t) cover ver pos proj (q := q) (map := map) (versionPath_lands path)
  have support : map ∈ ((Sel.entries map keys).capture selectors).support.places :=
    List.mem_append_left _ List.mem_cons_self
  have distinct : base.root ≠ p.root := fun eq =>
    List.any_eq_false.mp (Bool.or_eq_false_iff.mp safe).2 map support
      (covers_iff.2 ⟨root.trans eq, by rw [whole]; exact List.nil_prefix⟩)
  have off : base.overlaps p = false := by
    simp [Place.overlaps, Place.covers, distinct, Ne.symm distinct]
  refine ⟨fun eq => distinct (congrArg Place.root (Option.some.inj (pos.symm.trans eq))), ?_⟩
  unfold rootContent
  rw [formal, same.2.1]
  cases hf : S.formal? t.root with
  | none =>
    rw [pos]
    exact get?_put_apart put ((overlaps_comm p base).trans off)
  | some d =>
    obtain ⟨z, h, ty, atZ, read, _, typed⟩ := formal_captured cover mem hf
    have eq : z = base := Option.some.inj (atZ.symm.trans pos)
    subst z
    have actual := (caps _ _ _ mem hf).symm.trans read
    have kept := captureContents_same (fun z cov => get?_put_apart put (apart_of_covers off cov)) typed
    have cap : b.capture d = a.capture d := by unfold ArrivalAt.capture; rw [same.1, same.2.1]
    simp only [cap, actual, Option.bind_some, kept]

end Kernel.DescribeProof.Returns
