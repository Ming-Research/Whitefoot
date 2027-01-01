module

public import Whitefoot.DescribeProof.KnownReferents.Holds

/-! # The value of a fixed declaration (#2272)

Retain the whole target list before any selection. A projection can
alter each path, but cannot drop a joined alternative. The extent
node following a range binding must leave the reference node intact.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting} {st : State σ} {name len ref : String} {ty : σ.Ty}
  {ts : List RefTarget} {path : SPath} {e : Term}

structure FixedSource (st : State σ) (name : String) (ty : σ.Ty) (ts : List RefTarget) : Prop where
  canon : st.canon name = name
  node : st.node? name = some ⟨name, .val (.ref ts), ty⟩
  nonempty : ts ≠ []

namespace FixedSource

theorem bind (h : FixedSource st name ty ts) (binder root ver : String) (fresh : st.has ver = false) :
    let next := st.declare binder root name ver
    next.rootVer root = some ver ∧ FixedValue next ver name ty ts := by
  obtain ⟨bound, version, node⟩ := declare_holds (x := binder) (r := root) h.canon h.node fresh
  exact ⟨bound, version, node, h.nonempty⟩

private theorem added (fresh : st.fresh name = true) (nonempty : ts ≠ []) :
    FixedSource (st.addValue name (.ref ts) ty) name ty ts := by
  have free := fresh_name fresh
  refine ⟨?_, ?_, nonempty⟩
  · rw [addValue_canon]
    exact canon_of_free free.free
  · unfold State.node?
    rw [addValue_nodes]
    exact addNode_node?_self st name _ ty free.new

private theorem extent (fresh : st.fresh name = true) (apart : name ≠ len) (nonempty : ts ≠ [])
    (id : String) (fact : Stated) :
    FixedSource (((st.addValue name (.ref ts) ty).addValue len (.extent name) (σ.int 64 false)).addFact
      id [] fact .formation) name ty ts := by
  have h := added (ty := ty) fresh nonempty
  refine ⟨?_, ?_, nonempty⟩
  · rw [addFact_canon, addValue_canon]
    exact h.canon
  · rw [addFact_node?, addValue_node?_ne _ _ _ _ apart]
    exact h.node

theorem direct {root : String} (formed : (Act.form name root path ty none).formedIn st = true) :
    ∃ t, FixedSource (st.perform (.form name root path ty none)) name ty [t] ∧
      t.root = root ∧ t.path = path.canonical st.canon ∧ t.capture = .plain := by
  obtain ⟨t, canon, node, same, steps, _, _, plain⟩ := formed_ref formed
  exact ⟨t, ⟨canon, node, by simp⟩, same, steps, plain⟩

theorem part (formed : (Act.refPart name ref path ty).formedIn st = true) :
    let targets := (st.targetsOf st.nodes.length ref).filterMap
      (st.partTarget (st.canon ref) (path.canonical st.canon))
    FixedSource (st.perform (.refPart name ref path ty)) name ty targets ∧
      ∀ t ∈ targets, t.capture.isRun = false := by
  have kept := part_roots formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  refine ⟨added formed.1.1.1.1.1 kept.nonempty, ?_⟩
  intro t mem
  obtain ⟨parent, _, made⟩ := List.mem_filterMap.1 mem
  unfold State.partTarget at made
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
  cases parent.capture <;> rfl

theorem slice {mode : RangeMode} {lo hi : String}
    (formed : (Act.slice name len ref mode lo hi ty e).formedIn st = true) :
    FixedSource (st.perform (.slice name len ref mode lo hi ty e)) name ty
      ((st.targetsOf st.nodes.length ref).filterMap
        (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi))) := by
  have kept := slice_roots formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  exact extent fresh (bne_iff_ne.1 ne) kept.nonempty _ _

theorem entries {map set : String}
    (formed : (Act.entries name len map set ty e).formedIn st = true) :
    FixedSource (st.perform (.entries name len map set ty e)) name ty
      ((st.targetsOf st.nodes.length map).filterMap (st.entriesTarget (st.canon map) (st.canon set))) := by
  have kept := entries_roots formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  exact extent fresh (bne_iff_ne.1 ne) kept.nonempty _ _

theorem interval {root : String} {sel : Capture}
    (formed : (Act.formRange name len root path ty sel e).formedIn st = true) :
    ∃ ver, st.rootVer root = some ver ∧
      FixedSource (st.perform (.formRange name len root path ty sel e)) name ty
        [{ cond := [], root, ver, path := path.canonical st.canon,
           capture := sel.canonical st.canon, projection := st.projectionOf root, ownedRoot := (st.formal? root).isNone }] := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, range⟩, _⟩, _⟩, _⟩ := formed
  unfold State.referenceRange at range
  rw [Bool.and_eq_true] at range
  cases hv : st.rootVer root with
  | none =>
    have bad := range.2
    simp [State.versionType, hv] at bad
  | some ver =>
    refine ⟨ver, rfl, ?_⟩
    change FixedSource (st.formRange name len root path ty sel (st.canonTerm e)) _ _ _
    unfold State.formRange
    rw [hv]
    exact extent fresh (bne_iff_ne.1 ne) (List.cons_ne_nil _ _) _ _

end FixedSource

end Kernel.DescribeProof.KnownReferents
