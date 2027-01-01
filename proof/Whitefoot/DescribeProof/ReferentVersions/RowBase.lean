module

public import Whitefoot.StateProof.Follows

public import Whitefoot.DescribeProof.ReferentVersions.CaptureBase

/-! # Presence along the path of a parameter write [STATE-5] -/

@[expose] public section

namespace Kernel.ReferentVersions

open StateProof

variable {s : Store} {e : RowEntry} {h : Held} {v : Option Owned}
  {cut : Path} {z : Place}

theorem agrees_entry (s : Store) (e : RowEntry) (h : Held) :
    AgreesAt s e h (captureContents s h) := by
  intro r z path
  cases h with
  | owned => exact False.elim path
  | ref base =>
    obtain ⟨_, rfl⟩ := path
    exact (ownedAt_suffix s base r).symm
  | range base es ks =>
    obtain ⟨_, i, rfl, slot⟩ := path
    change (projectRange s es).at? [i] = _
    rw [projectRange_get, slot]
    rfl

/-- The same suffix in the version and in the physical capture. -/
theorem AgreesAt.below (agree : AgreesAt s e h v) (path : CutPath e h cut z)
    {q : Path} (under : cut <+: q) :
    v.bind (·.at? q) = (captureContents s h).bind (·.at? q) := by
  obtain ⟨tail, rfl⟩ := under
  rw [HeaderPlaces.bind_at_append, HeaderPlaces.bind_at_append (captureContents s h), agree _ _ path, agrees_entry s e h _ _ path]

open StateProof.FollowsProof

/-- The part at each cut agrees, and the paths to it have the same
nodes, including the defaults of sparse tables. Sibling values may differ. -/
structure ComparedAt (s : Store) (e : RowEntry) (h : Held) (v : Option Owned) : Prop where
  values : AgreesAt s e h v
  nodes : ∀ r p, CutPath e h r p → ∀ y : Path, y <+: r → y ≠ r →
    nodeAt v y = nodeAt (captureContents s h) y

theorem shape_of_node_map {a b : Option Owned} (same : a.map Owned.node = b.map Owned.node) :
    a.map Owned.shape = b.map Owned.shape := by
  have project (w : Owned) : w.node.shape = w.shape := by
    cases w <;> simp [Owned.node, Owned.shape, ofList_length]
  simpa only [Option.map_map, Function.comp_def, project] using congrArg (Option.map Owned.shape) same

theorem shape_of_nodes {a b : Option Owned} {q : Path} (same : nodeAt a q = nodeAt b q) :
    shapeAt a q = shapeAt b q := shape_of_node_map same

theorem ComparedAt.above (before : ComparedAt s e h v) (r : Path) (p : Place) (path : CutPath e h r p)
    (y : Path) (pre : y <+: r) (ne : y ≠ r) :
    shapeAt v y = shapeAt (captureContents s h) y :=
  shape_of_nodes (before.nodes r p path y pre ne)

theorem ComparedAt.layouts (cmp : ComparedAt s e h v) (path : CutPath e h cut z)
    {q : Path} (under : cut <+: q) :
    ∀ y : Path, y <+: q → writeShapeAt v y = writeShapeAt (captureContents s h) y := by
  intro y pre
  by_cases below : cut <+: y
  · exact congrArg (Option.map Owned.writeShape) (cmp.values.below path below)
  have same := cmp.nodes cut z path y ((List.prefix_or_prefix_of_prefix pre under).resolve_right below)
    (fun eq => below (eq ▸ List.prefix_refl _))
  have project (w : Owned) : w.node.writeShape = w.writeShape := by
    cases w <;> simp [Owned.node, Owned.writeShape, ofList_length, Sparse.numbers]
  simpa only [nodeAt, writeShapeAt, Option.map_map, Function.comp_def, project] using
    congrArg (Option.map Owned.writeShape) same

/-- A strict ancestor need only agree in shape. The outer option
of the shape records whether the node itself is present. -/
theorem ComparedAt.present {q : Path} (cmp : ComparedAt s e h v) (path : CutPath e h cut z)
    (along : q <+: cut ∨ cut <+: q)
    (actual : ((captureContents s h).bind (·.at? q)).isSome = true) :
    (v.bind (·.at? q)).isSome = true := by
  by_cases below : cut <+: q
  · rw [cmp.values.below path below]
    exact actual
  have ne : q ≠ cut := by
    intro eq
    subst q
    exact below (List.prefix_refl _)
  have same := congrArg Option.isSome (cmp.above cut z path q (along.resolve_right below) ne)
  simp only [shapeAt, Option.isSome_map] at same
  exact same.trans actual

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
  {d : FormalReads} {ty : σ.Ty} {x : Option Owned} {root : String}

/-- A selection needs presence even when only a descendant is written. -/
def AlongCut (row : List RowEntry) (d : FormalReads) (h : Held) (q : Path) : Prop :=
  ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧
    ∃ cut z, CutPath e h cut z ∧ (q <+: cut ∨ cut <+: q)

theorem BelowCut.along {p : Place} {q : Path} (below : BelowCut row d h p q) :
    AlongCut row d h q := by
  obtain ⟨e, mem, cat, param, cut, z, tail, path, rfl, _⟩ := below
  exact ⟨e, mem, cat, param, cut, z, path, .inr ⟨tail, rfl⟩⟩

/-- The parameters whose referent keeps a content for as long as the activation
runs: those the row writes, which no other write can end, and those of `alive`,
which a later use finds valid. A parameter the row does not name can end by a
write through another one, and the store then holds nothing at its place, or
something of another type. Its version keeps the entry contents
(`EntryContent`). -/
def Tracked (row : List RowEntry) (alive : String → Prop) (r : String) (d : FormalReads) : Prop :=
  alive r ∨ ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter

theorem tracked_row {e : RowEntry} (mem : e ∈ row) (cat : e.cat = .writes) (param : e.path.param = d.parameter) :
    Tracked row alive root d :=
  .inr ⟨e, mem, cat, param⟩

/-- The row names a write of the parameter, of its elements or of a length alone. -/
def WrittenByRow (row : List RowEntry) (d : FormalReads) : Prop :=
  ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter

/-- The type of the complete version and the comparisons needed when a
later update uses the contents of a window. All is said of the parameters that are
`Tracked`. `EntryContent` says of the others what they had at the entry. -/
structure ValueAt (σ : StateSetting) (row : List RowEntry) (alive : String → Prop) (s : Store) (r : String)
    (d : FormalReads) (ty : σ.Ty) (h : Held) (x : Option Owned) : Prop where
  base : Tracked row alive r d → ReadBase σ ty x d.mode.isSome
  present : Tracked row alive r d → x.isSome = true
  counted : d.mode.isSome = true → x.isSome = true
  filled : Tracked row alive r d → FilledSlots h x
  compared : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → ComparedAt s e h x

theorem ValueAt.agrees {s : Store} (value : ValueAt σ row alive s root d ty h x)
    (e : RowEntry) (mem : e ∈ row) (cat : e.cat = .writes) (param : e.path.param = d.parameter) :
    AgreesAt s e h x := (value.compared e mem cat param).values

/-- Express a property in terms of the actual capture and the type fixed
at entry, so it is independent of which name a version has at a join. -/
def AtFormals (st : State σ) (v : SValuation)
    (P : String → FormalReads → σ.Ty → Held → Option Owned → Prop) : Prop :=
  ∀ r d, st.formal? r = some d → ∃ ver ty h,
    st.rootVer r = some ver ∧ st.tyOf (entryVerName r) = some ty ∧
    contentIn (evalAll σ v st) d.capture = some h ∧ P r d ty h (contentValue (evalAll σ v st) ver)

end Kernel.ReferentVersions
