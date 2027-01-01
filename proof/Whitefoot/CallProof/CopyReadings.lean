module

public import Whitefoot.CallProof.CopyDeclarations
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.SafetyProof.FirstCopies

/-! # Declaration and selection of a member's inherited binding [PAR-4, WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof
open MemberEntry

variable {Q T : Type} {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {pc : SourcePt} {y : StrandId} {k : MemberKey}

/-- The type lookup uses the home of the original, including for an inner site. -/
def cellHome (g : Frame SourcePt) (x : SiteCell) : Root :=
  .binding ((g.point.inside.map fun w => w.home g.act x.root).getD g.act) x.root

/-- A failed lookup occupies its position. It cannot shift the rest of the batch. -/
def cellLayout (read : Root → Option T) (g : Frame SourcePt) (xs : List SiteCell) :
    List (Option T) := xs.map fun x => read (cellHome g x)

/-- Current storage facts below the root, independent of the source and the
type table. Only strict prefixes must be occupied, so a whole binding asks
nothing here. -/
structure SelectionPath (s : Store) (q : Place) : Prop where
  parents : ∀ i, i < q.path.length → s.holds ⟨q.root, q.path.take i⟩ = true
  last : ∀ i, q.path.getLast? = some i →
    (∃ flag tag ps, s.get? ⟨q.root, q.path.dropLast⟩ = some (.owned (.agg flag tag ps)) ∧ i < ps.length) ∨
    ∃ entries, s.get? ⟨q.root, q.path.dropLast⟩ = some (.owned (.keyed entries))
  owned : q.path ≠ [] → ∃ v, s.root? q.root = some (.owned v)

/-- The selection together with the live activation of its root. -/
structure SelectionStorage (s : Store) (q : Place) : Prop extends SelectionPath s q where
  live : s.rootExists q.root = true

theorem SelectionStorage.existsAt {s : Store} {q : Place} (h : SelectionStorage s q) :
    s.placeExists q = true := by
  have all : (List.range q.path.length).all (fun i => s.holds ⟨q.root, q.path.take i⟩) = true :=
    List.all_eq_true.mpr fun i hi => h.parents i (List.mem_range.mp hi)
  unfold Store.placeExists
  rw [h.live, all]
  cases last : q.path.getLast? with
  | none => rfl
  | some i =>
    rcases h.last i last with ⟨flag, tag, ps, atParent, bound⟩ | ⟨entries, atParent⟩
    · simp [atParent, bound]
    · simp [atParent]

variable [DecidableEq T] {view : LaunchReading SourcePt Q T}
  {rootTy : Machine SourcePt → Root → Option T}
  {declared : Machine SourcePt → Root → T → Prop}
  {typeOf : Q → Option T} {listed : Machine SourcePt → Q → Place → Prop}

/-- Independent readings of source declarations, installed frames and current
selections. A frame can have several indexed groups of bindings. The layout
judgment concerns declarations even when an argument has no initial value. -/
structure CopyReadings (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (p : Nat) (view : LaunchReading SourcePt Q T)
    (rootTy : Machine SourcePt → Root → Option T)
    (declared : Machine SourcePt → Root → T → Prop) (typeOf : Q → Option T)
    (listed : Machine SourcePt → Q → Place → Prop) where
  source : Root → Option T
  group : Machine SourcePt → ActId → (Nat → String) → List (Option T) → Prop
  binding : ∀ m a name layout, group m a name layout → ∀ n ty,
    layout[n]? = some (some ty) → declared m (.binding a (name n)) ty
  installed : ∀ i parent frame entries cells next child member,
    MemberLaunch c env ms p i parent frame entries cells next child member →
    ¬ Race (ms i).trace → ∀ site, c.code.siteAt frame.point = some site →
    group (ms (i+1)) (child,0) copyName
      (cellLayout source frame (site.cells c.code.base.params c.code.base.source))
  original : ∀ i parent frame entries cells next child member,
    MemberLaunch c env ms p i parent frame entries cells next child member →
    ¬ Race (ms i).trace → ∀ site, c.code.siteAt frame.point = some site →
    ∀ x ∈ site.cells c.code.base.params c.code.base.source, ∃ ty,
      source (cellHome frame x) = some ty ∧ rootTy (ms i) (cellHome frame x) = some ty
  route : Machine SourcePt → Q → Place → Prop
  selection : ∀ i parent frame entries cells next child member,
    MemberLaunch c env ms p i parent frame entries cells next child member →
    ¬ Race (ms i).trace → ∀ u ∈ ((view.views frame.point).member member.index).accesses,
    u.own = false → u.use.writes = true → ∀ key original, u.place = some key →
    launchDenotes view (ms i) frame member.index key original →
    route (ms i) key original ∧ ∃ ty, typeOf key = some ty ∧
      (original.path = [] → source original.root = some ty)
  storage : ∀ i parent frame entries cells next child member,
    MemberLaunch c env ms p i parent frame entries cells next child member →
    ¬ Race (ms i).trace → ∀ key original, route (ms i) key original →
    launchDenotes view (ms i) frame member.index key original →
    CopyRoot (parent.reached original).root →
    SelectionPath (ms i).store (parent.reached original)
  introduce : ∀ i parent frame entries cells next child member,
    MemberLaunch c env ms p i parent frame entries cells next child member →
    ¬ Race (ms i).trace → ∀ key original q ty, route (ms i) key original →
    launchDenotes view (ms i) frame member.index key original →
    parent.reached original = q → source original.root = some ty →
    rootTy (ms i) q.root = some ty → q.path = original.path →
    SelectionStorage (ms i).store q → listed (ms i) key q

/-- The common declaration is read at the creation step, before considering
any value that the reduction operation may have written since then. -/
theorem MemberLaunch.copyTypes (L : MemberLaunch c env ms p j st g es cs pc y k)
    (run : RunTo c env ms p) (live : LiveRootTypes c env rootTy declared)
    (inputs : CopyReadings c env ms p view rootTy declared typeOf listed)
    (free : ¬ Race (ms j).trace) {n : Nat} {cl : Cell} (atCell : cs[n]? = some cl) :
    ∃ ty, inputs.source cl.cell.root = some ty ∧ rootTy (ms j) cl.cell.root = some ty ∧
      rootTy (ms (j+1)) (copyPlace (y,0) n).root = some ty ∧
      declared (ms (j+1)) (copyPlace (y,0) n).root ty := by
  obtain ⟨site, x, found, pos, eq⟩ := L.sourceCopyCell atCell
  obtain ⟨ty, read, old⟩ := inputs.original _ _ _ _ _ _ _ _ L free site found x (List.mem_of_getElem? pos)
  have group := inputs.installed _ _ _ _ _ _ _ _ L free site found
  have birth := inputs.binding _ _ _ _ group n ty (by rw [cellLayout, List.getElem?_map, pos]; exact congrArg some read)
  have fresh := L.keepBindingType run live (Nat.lt_succ_self _) L.begins.lt (by
    rw [L.id]
    exact (L.installed.entry k.index _ (List.getElem?_eq_getElem L.index)).2.2.1) birth
  rw [eq]
  exact ⟨ty, read, old, fresh, birth⟩

private theorem reached_of_image {original q : Place}
    (path : q.path = original.path) (cl : Cell) (dst : Place)
    (whole : cl.cell.path = []) (single : cl.elements = none) (base : original.root = cl.cell.root)
    (dest : q.root = dst.root) (nil : dst.path = [])
    (first : st.redirect.find? (fun e => e.1.covers original) = some (cl.places, dst)) :
    st.reached original = q := by
  have cover : cl.cell.covers original = true := by simp [Place.covers, base, whole]
  have below : cl.places.below original = some original.path := by
    simp [Cell.places, CellPlaces.below, cover, single, whole]
  rw [Strand.reached, Lineage.reachRedirect, Place.redirectBy]
  change (match st.redirect.find? (fun e => e.1.covers original) with
    | some (cell, d) => (⟨d.root, d.path ++ (cell.below original).getD []⟩ : Place)
    | none => original) = q
  rw [first]
  simp only [nil, below, Option.getD_some, List.nil_append, ← dest, ← path]

theorem MemberLaunch.copyDeclaration {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {tc : TypeCells T} {outside : T → Prop} {external : Machine SourcePt → Root → Prop}
    {u : FootAccess Q} {key : Q} {original q : Place} {allow : Prop}
    (L : MemberLaunch c env ms p j st g es cs pc y k)
    (run : RunTo c env ms p) (rows : RowsStayLocalIn c env (ms p))
    (fit : LaunchesFitIn c J V den env (ms p)) (waits : WaitingRowsIn c V env (ms p))
    (permission : PermittedChoice J V env) (names : CopiesUnnamedIn c env (ms p))
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (inputs : CopyReadings c env ms p view rootTy declared typeOf listed)
    (free : ¬ Race (ms j).trace)
    (mem : u ∈ ((view.views g.point).member k.index).accesses)
    (own : u.own = false) (write : u.use.writes = true) (keyAt : u.place = some key)
    (selection : launchDenotes view (ms j) g k.index key original)
    (image : Physical.Image st.redirect allow original q)
    (copy : CopyRoot q.root) (path : q.path = original.path) :
    listed (ms j) key q ∧ CopySelection tc (ms j).store q (rootTy (ms j) q.root) (typeOf key) := by
  have jp := Nat.le_of_lt L.begins.lt
  have suffix := run.reaches jp (Nat.le_refl p)
  obtain ⟨_, _, _, ready⟩ := L.running
  have steps := copyLineage (MemberRestriction.localRows suffix rows) ready.live
    (J := J) (V := V) (den := den)
    (fun m z f fs store evs xs cells next h =>
      fit m z f fs store evs xs cells next ⟨h.1, Lineage.append h.2 suffix⟩)
    (fun m z f fs store evs ctl w l h =>
      waits m z f fs store evs ctl w l ⟨h.1, Lineage.append h.2 suffix⟩) permission
  have before : CopiesUnnamedIn c env (ms j) := by
    rintro m s ⟨reach, b, step, rest⟩
    exact names m s ⟨reach, b, step, Lineage.append rest suffix⟩
  obtain ⟨i, parent, f, xs, cells, next, w, l, n, cl, ij, made, pos, base, dest, hit⟩ :=
    physicalCopyOrigin (run.before jp) steps (Nat.le_refl j) ready.lookup image copy path before
  have launch := made.within (Nat.lt_of_lt_of_le ij jp)
  have clean : ¬ Race (ms i).trace := fun race => free (race_of_prefix race
    (prefix_of_reaches (run.started (Nat.le_of_lt launch.begins.lt)) (run.reaches (Nat.le_of_lt ij) jp)))
  obtain ⟨ty, src, _, _, born⟩ := launch.copyTypes run live inputs clean pos
  obtain ⟨_, _, _, _, eq⟩ := launch.sourceCopyCell pos
  have reached := reached_of_image (st := st) path cl (copyPlace (w,0) n)
    (by rw [eq]; rfl) (by rw [eq]) base dest rfl hit
  obtain ⟨route, v, known, whole⟩ :=
    inputs.selection _ _ _ _ _ _ _ _ L free u mem own write key original keyAt selection
  have parts := inputs.storage _ _ _ _ _ _ _ _ L free key original route selection
    (by rw [reached]; exact copy)
  rw [reached] at parts
  have active : (w, 0) ∈ (ms j).store.acts :=
    liveRedirects L.begins.begins.running.1 ready.lookup ready.active _
      (List.mem_of_find?_eq_some hit) (w, 0) (copyName n) rfl
  have root : (ms j).store.rootExists q.root = true := by
    rw [dest, copyPlace, Place.binding, Store.rootExists, List.contains_iff_mem]
    exact active
  have storage : SelectionStorage (ms j).store q := { toSelectionPath := parts, live := root }
  have read : rootTy (ms j) q.root = some ty := by
    rw [dest]
    exact launch.keepBindingType run live ij jp active born
  rw [← base] at src
  have entry := inputs.introduce _ _ _ _ _ _ _ _ L free key original q ty route selection
    reached src read path storage
  refine ⟨entry, storage.existsAt, ty, v, read, known, ?_⟩
  by_cases nil : q.path = []
  · exact .inl ⟨nil, Option.some.inj ((whole (path.symm.trans nil)).symm.trans src)⟩
  obtain ⟨value, held⟩ := storage.owned nil
  have typed := types.places _ _ _ entry ty value read held
  rw [known] at typed
  exact .inr ⟨value, held, typed.imp_right fun h => ⟨Option.some.inj h.1, h.2⟩⟩

#print axioms SelectionStorage.existsAt
#print axioms MemberLaunch.copyTypes
#print axioms MemberLaunch.copyDeclaration

end Kernel.CallProof
