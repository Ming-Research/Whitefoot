module

public import Whitefoot.DescribeProof.Expressions.RunForms
public import Whitefoot.DescribeProof.Expressions.StepWalks
public import Whitefoot.DescribeProof.SavedPlaces.Slots
public import Whitefoot.StateProof.Beside

/-!
# Checking a storage run against the selected root's version (#2272)

Use the path relative to the formal capture for a projected root.
The slot check uses the parent aggregate even if the element itself
is absent from an older version. No through access is required.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.ValueActs StateProof.NamedPlaces StateProof.SavedInput SavedPlaces

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
  {root ver : String} {b : RunBase} {es keys : List Place} {ty : σ.Ty}

theorem ordinary_run_version (own : st.formal? root = none) (path : SPath) (run : Held) :
    leadsAlike σ st v a root path = true ∧ runInVersion σ st v a root (some run) = true := by
  simp [leadsAlike, runInVersion, tagsAlike, own]

theorem empty_run_version :
    runInVersion σ st v a root (some (.range b [] keys)) = true := by
  simp [runInVersion, tagsAlike, heldPlaces]

private theorem slot_in_version {w : Owned} {q : Path} (stood : Stands (some w) q) (ne : q ≠ []) :
    (w.unmapped q && (w.at? q.dropLast).any fun s => q.getLast?.any fun k => decide (k < s.partCount)) = true := by
  refine Bool.and_eq_true_iff.2 ⟨unmapped_iff.2 ?_, ?_⟩
  · intro p rest split nonempty m keyed
    cases rest with
    | nil => exact nonempty rfl
    | cons i s =>
      obtain ⟨_, _, _, agg, _⟩ := stood p i s split
      rw [Option.bind_some, keyed] at agg
      cases agg
  · obtain ⟨p, i, rfl⟩ := snoc_of_ne ne
    obtain ⟨_, _, _, agg, inside⟩ := stood p i [] rfl
    rw [Option.bind_some] at agg
    rw [List.dropLast_concat, agg, List.getLast?_append]
    exact decide_eq_true inside

private theorem prefix_kinds {x y : Option Owned} {q : Path} (kinds : KindsKept x y q) :
    (List.range q.length).all (fun i =>
      decide ((y.bind (·.at? (q.take i))).bind Owned.kind? = (x.bind (·.at? (q.take i))).bind Owned.kind?)) = true := by
  refine List.all_eq_true.2 fun i mem => ?_
  have lt := List.mem_range.1 mem
  have split : q = q.take i ++ q[i] :: q.drop (i + 1) :=
    (List.take_append_drop i q).symm.trans (congrArg (q.take i ++ ·) (List.drop_eq_getElem_cons lt))
  exact decide_eq_true (kinds _ _ _ split)

/-- Apply the length bound to the version itself. This needs no
equality between its elements and those in the current store. -/
theorem version_slots (laws : StateLaws σ) {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc)
    {el : σ.Ty} {w : Owned} (kind : tc.rangeKind ty ≠ none)
    (element : σ.element ty = some el) (typed : σ.typed w ty = true)
    {l u : Nat} (within : ∀ n, σ.measure ty "len" w = some n → (u : Int) ≤ n)
    {j : Nat} (mem : j ∈ offsets l u) :
    Stands (some w) (σ.toRelSetting.slotPath ty j) := by
  obtain ⟨_, n, _, _, _, _, _, len⟩ := laws.range_words tc ty el w cells kind element typed
  have most := within n len
  have lt := (Kernel.mem_offsets.1 mem).2
  obtain ⟨x, at_, _⟩ := slot_value laws cells kind element typed len (j := j) (by omega)
  refine stands_of_present ?_ (Option.isSome_iff_exists.2 ⟨x, at_⟩)
  intro y eq
  cases eq
  exact (laws.parts_unmapped ty w typed).2 el j element

/-- For every actual element use the same landing of the base and the
same version. A bare slice need not read through its source again. -/
theorem storage_run_version (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (current : st.rootVer root = some ver) {w : Owned} (value : contentValue (evalAll σ v st) ver = some w)
    {q : Path} (lands : LandsFrom (st.projectionOf root) (v.place root)
      ((st.projectionOf root).bind (contentIn (evalAll σ v st))) b.toPlace q)
    (base : Stands (some w) q)
    (slots : ∀ p ∈ es, ∃ k, p = b.below (σ.toRelSetting.slotPath ty k) ∧
      Stands (w.at? q) (σ.toRelSetting.slotPath ty k) ∧
      KindsKept (ownedOf (rootContent st a root)) (some w) (q ++ σ.toRelSetting.slotPath ty k)) :
    runInVersion σ st v a root (some (.range b es keys)) = true := by
  let src : RangeSource := ⟨root, "", st.projectionOf root, []⟩
  have path : ∀ k, src.versionPath (v.place root) (src.projection.bind (contentIn (evalAll σ v st)))
      (b.below (σ.toRelSetting.slotPath ty k)) = some (q ++ σ.toRelSetting.slotPath ty k) :=
    fun k => path_of_lands (src := src) (capture_apart laws cover current) (lands.append _)
  unfold runInVersion tagsAlike
  dsimp only
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, heldPlaces,
    current, Option.bind_some, value]
  refine Bool.and_eq_true_iff.2 ⟨Bool.or_eq_true_iff.2 (.inr ?_), Bool.or_eq_true_iff.2 (.inr ?_)⟩
  · refine List.all_eq_true.2 fun p mem => ?_
    obtain ⟨k, rfl, below, _⟩ := slots p mem
    rw [Option.any_some, path k, Option.any_some]
    exact slot_in_version (base.join below) (by
      intro eq
      exact Writes.slotPath_ne_nil ty k (List.append_eq_nil_iff.1 eq).2)
  · refine List.all_eq_true.2 fun p mem => ?_
    obtain ⟨k, rfl, _, same⟩ := slots p mem
    rw [path k, Option.all_some]
    exact prefix_kinds same

/-- The offsets come from this execution. Only the storage reached
in the version needs a second length comparison. -/
theorem made_run_version (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc) {el : σ.Ty}
    (kind : tc.rangeKind ty ≠ none) (element : σ.element ty = some el)
    {z u : Int} {p : Place} {run : Held}
    (made : RunMade (some (tc.subscript ty)) a.store z u (.ref p keys) run)
    (current : st.rootVer root = some ver) {w : Owned} (value : contentValue (evalAll σ v st) ver = some w)
    {q : Path} (lands : LandsFrom (st.projectionOf root) (v.place root)
      ((st.projectionOf root).bind (contentIn (evalAll σ v st))) p q)
    (base : Stands (some w) q) {y : Owned} (found : w.at? q = some y)
    (typed : σ.typed y ty = true)
    (within : ∀ n, σ.measure ty "len" y = some n → (u.toNat : Int) ≤ n)
    (tags : ∀ j ∈ offsets z.toNat u.toNat,
      KindsKept (ownedOf (rootContent st a root)) (some w) (q ++ σ.toRelSetting.slotPath ty j)) :
    runInVersion σ st v a root (some run) = true := by
  rw [made_slots laws cells kind made]
  refine storage_run_version (ty := ty) laws cover current value lands base ?_
  intro e mem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 mem
  refine ⟨j, ?_, ?_, tags j hj⟩
  · unfold RelSetting.slotPath
    rw [show σ.slotsPath ty = [Layout.slots] from (laws.run_slots tc ty cells).1 (.inl kind) ⟨y, typed⟩]
    rfl
  · rw [found]
    exact version_slots laws cells kind element typed within hj

/-- The walk types every evaluated offset. Convert the integer to the
count type using its actual value, preserving any canonical alias. -/
theorem counted_offsets (laws : StateLaws σ)
    (lengths : ∀ (n : Nat) (z : Int) (t : σ.Ty), σ.typed (.int 64 false z) t = true → (n : Int) ≤ z →
      typedHeld σ (.owned (.int 64 false n)) (σ.int 64 false) = true)
    {path : SPath} (offsets : ∀ x ∈ path.subscripts, OffsetTyped st v x) :
    PathCounted σ st v path := by
  intro y mem
  rw [subscripts_canonical] at mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
  obtain ⟨z, content, typed⟩ := offsets x hx
  obtain ⟨node, member, eq⟩ := node_of_content content
  have has_ := has_of_mem member
  rw [eq] at has_
  obtain ⟨t, type⟩ := tyOf_of_has has_
  have fits : σ.typed (.int 64 false z) t = true := (Bool.and_eq_true_iff.1 (typed _ _ content type)).2
  have nonneg := laws.count_words.counts z t fits
  refine ⟨z, content, ?_⟩
  have counted := lengths z.toNat z t fits (by omega)
  rw [show (z.toNat : Int) = z by omega] at counted
  exact counted

/-- A fixed prefix has only wildcard indices, and runSource excludes
those. Only the evaluated suffix contributes actual integer names. -/
theorem counted_fixed_prefix {front tail : SPath}
    (wild : ∀ x ∈ front.subscripts, x = "*") (fixed : front.contains (.index "*") = false)
    (suffix : PathCounted σ st v tail) : PathCounted σ st v (front ++ tail) := by
  intro y mem
  rw [subscripts_canonical, StateProof.Extend.subscripts_append, List.map_append] at mem
  rcases List.mem_append.1 mem with first | later
  · obtain ⟨x, hx, _⟩ := List.mem_map.1 first
    have name := wild x hx
    subst x
    unfold SPath.subscripts at hx
    obtain ⟨step, there, given⟩ := List.mem_filterMap.1 hx
    cases step with
    | field | payload => cases given
    | index i =>
      have eq : some i = some "*" := given
      rw [Option.some.inj eq] at there
      have yes : front.contains (.index "*") = true := List.contains_iff_mem.2 there
      rw [fixed] at yes
      cases yes
  · exact suffix y (by rw [subscripts_canonical]; exact later)

end Kernel.DescribeProof
