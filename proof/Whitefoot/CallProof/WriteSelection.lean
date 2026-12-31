module

public import Whitefoot.CallProof.MemberInitial
public import Whitefoot.CallProof.WriteCopies
public import Whitefoot.CallProof.WriteCover

/-! # A launch selection in the predecessor of a member write [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

section
variable {c : Started SiteCode} {env : Env}

/-- The listed ancestor and its image in the copy a redirect selects. -/
theorem selected_ancestor {Q : Type} {m : Machine SourcePt} {views : SourcePt → SiteView Q}
    {den : Machine SourcePt → Frame SourcePt → PlaceReading Q}
    {st : Strand SourcePt} {g : Frame SourcePt} {members cells next} {i : Nat} {key : Q}
    (reach : Reaches c env (Machine.start c) m) (site : AtSite c m st g members cells next)
    (selected : physical c views den m g i key p) (cover : p.covers d = true) :
    ∃ original q, den m g i key original ∧ physical c views den m g i key q ∧
      q.covers d = true ∧ q.path = original.path ∧
      Physical.Image st.redirect (Physical.Ordinary (views g.point) cells.length i key) original q := by
  unfold physical Physical.atLaunch at selected ⊢
  rw [starterRedirect_at reach site, cellCount_at site] at selected ⊢
  obtain ⟨original, at_, image⟩ := selected
  have whole := whole_redirects reach st (List.mem_of_find?_eq_some site.1)
  obtain ⟨q, actual, above, path⟩ := listed_image whole image
  exact ⟨original, q, at_, ⟨original, at_, actual⟩, ov_covers_trans above cover, path, actual⟩

theorem LayerRecord.write_selection {Q T : Type} {m : Machine SourcePt} [DecidableEq T]
    {view : LaunchReading SourcePt Q T} {end_ now : Machine SourcePt}
    {st : Strand SourcePt} {g : Frame SourcePt} {members cells next}
    {y s : StrandId} {k : MemberKey} {a : Access}
    (record : LayerRecord c env view end_ m now g y s k a)
    (reach : Reaches c env (Machine.start c) m) (site : AtSite c m st g members cells next)
    (write : a.writes = true) (out : ¬ OwnRoot y a.place.root) :
    ∃ u ∈ ((view.views g.point).member k.index).accesses, u.own = false ∧ u.use.writes = true ∧
      (u.place = none ∨ ∃ key original q, u.place = some key ∧
        launchDenotes view m g k.index key original ∧
        physical c view.views (launchDenotes view) m g k.index key q ∧ q.covers a.place = true ∧
        q.path = original.path ∧
        Physical.Image st.redirect (Physical.Ordinary (view.views g.point) cells.length k.index key) original q) := by
  obtain ⟨_, u, mem, own, writes, hit⟩ := (record.actual.ofWrite write).resolve_left out
  refine ⟨u, mem, own, writes write, ?_⟩
  rcases hit with unknown | ⟨key, p, place, selected, cover⟩
  · exact .inl unknown
  obtain ⟨original, q, data⟩ := selected_ancestor (views := view.views) (den := launchDenotes view)
    reach site selected cover
  exact .inr ⟨key, original, q, place, data⟩

end

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j t n : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {a : Access} {x : ActId}

theorem MemberLaunch.write_edits (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p) {r : Root}
    (active : ∀ i, j ≤ i → i ≤ t → r.inLifetime (ms i)) :
    FrameStep.Edits (PriorPut ms j t) r (ms j).store (ms t).store := by
  have acts (act name) (eq : r = .binding act name) (i) (lo : j ≤ i) (hi : i ≤ t) :
      act ∈ (ms i).store.acts := by
    have alive := active i lo hi
    rw [eq] at alive
    exact alive
  have old := FrameStep.inv_reaches (run.started (Nat.le_of_lt L.begins.lt)) (FrameStep.inv_start c)
  have install := L.initial (R := r) fun act name eq =>
    old.acts act (acts act name eq j (Nat.le_refl _) (Nat.le_of_lt jt))
  have first : FrameStep.Edits (PriorPut ms j t) r (ms j).store (ms (j + 1)).store :=
    .same .refl install.symm
  exact first.trans (prior_edits run jt lt fun act name eq =>
    ⟨acts act name eq _ (Nat.le_succ _) jt, acts act name eq _ (Nat.le_of_lt jt) (Nat.le_refl _)⟩)

variable {Q T : Type} {tc : TypeCells T} {typeOf : Q → Option T}
  {outside : T → Prop} {rootTy : Machine SourcePt → Root → Option T}
  {declared : Machine SourcePt → Root → T → Prop} {external : Machine SourcePt → Root → Prop}
  {listed : Machine SourcePt → Q → Place → Prop}

/-- The reader supplies the physical declaration and occupancy at
launch. A selection of a whole binding needs no value there. -/
def LaunchPlace (rootTy : Machine SourcePt → Root → Option T) (typeOf : Q → Option T)
    (listed : Machine SourcePt → Q → Place → Prop) (m : Machine SourcePt) (key : Q) (q : Place) : Prop :=
  listed m key q ∧ ∃ ty, rootTy m q.root = some ty ∧ (∃ u, typeOf key = some u) ∧
    ((q.path = [] ∧ typeOf key = some ty) ∨ ∃ v, m.store.root? q.root = some (.owned v))

theorem selected_type (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p) {q : Place} {key : Q} {ty : T}
    (start : LaunchPlace rootTy typeOf listed (ms j) key q)
    (active : ∀ i, j ≤ i → i ≤ t → q.root.inLifetime (ms i))
    (read : rootTy (ms t) q.root = some ty)
    (edits : FrameStep.Edits (PriorPut ms j t) q.root (ms j).store (ms t).store)
    (safe : ∀ b w, PriorPut ms j t b w → RowKept.Protected b q)
    (v : Owned) (held : (ms t).store.root? q.root = some (.owned v)) :
    ConcretePath tc ty v q.path (typeOf key) := by
  obtain ⟨mem, decl, root, ⟨u, known⟩, value⟩ := start
  have eq := live_type_along live run (Nat.le_of_lt jt) (Nat.le_of_lt lt) active root
  have same := Option.some.inj (eq.trans read.symm)
  subst decl
  rcases value with ⟨nil, whole⟩ | ⟨old, had⟩
  · exact ⟨ty, whole, .inl (by rw [nil, typeAtPath])⟩
  have kept := protected_type edits (fun b w h _ => safe b w h) had held
    (types.places _ _ _ mem _ _ root had)
  refine ⟨u, known, ?_⟩
  rw [known] at kept
  exact kept.imp_right fun h => ⟨Option.some.inj h.1, h.2⟩

/-- The definition is a single source turn. More than one access
of that turn may contribute to it. -/
def DefinesAt (ms : Nat → Machine SourcePt) (j p : Nat) (y : StrandId) (r : Root) : Prop :=
  (ms j).store.root? r = none ∧
  ∃ turn, ∀ i h v b e, j < i → i < p → MadeAt ms i h v b e → e.writes = true →
    ¬ OwnRelease (ms i) v e → y <+: v → e.place.root = r → i = turn

variable [DecidableEq T] {view : LaunchReading SourcePt Q T}

theorem write_at_launch
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (made : MadeAt ms t n s x a) (write : a.writes = true)
    (program : ¬ OwnRelease (ms t) s a) (below : y <+: s) (out : ¬ OwnRoot y a.place.root)
    (active : ∀ i, j ≤ i → i ≤ t → a.place.root.inLifetime (ms i))
    (member : ∀ i h v b e, j < i → i < t → MadeAt ms i h v b e → e.writes = true →
      e.place.covers a.place = true → ¬ OwnRelease (ms i) v e ∧ y <+: v)
    (records : ∀ i h v b e, CoveringWrite ms j t n y a i h v b e →
      LayerRecord c env view (ms p) (ms j) (ms i) g y v k e)
    (defines : ∀ u ∈ ((view.views g.point).member k.index).accesses, u.own = false →
      u.use.writes = true → u.defines = true →
      (u.place = none ∨ ∃ key q, u.place = some key ∧
        physical c view.views (launchDenotes view) (ms j) g k.index key q ∧ q.covers a.place = true) →
      DefinesAt ms j p y a.place.root)
    (reader : ∀ u ∈ ((view.views g.point).member k.index).accesses, u.own = false →
      u.use.writes = true → ∀ key original q, u.place = some key →
      launchDenotes view (ms j) g k.index key original →
      Physical.Image st.redirect (Physical.Ordinary (view.views g.point) cells.length k.index key) original q →
      q.path = original.path → q.root = a.place.root → LaunchPlace rootTy typeOf listed (ms j) key q)
    (ty : T) (read : rootTy (ms t) a.place.root = some ty) :
    WriteAtLaunch view.views (physical c view.views (launchDenotes view)) tc typeOf (ms j) (ms t) g k a ty := by
  obtain ⟨i, h, v, b, e, hit, _, shortest⟩ := shortest_write jt made write program below
  have far : ¬ OwnRoot y e.place.root := by rw [← (ov_covers_iff.mp hit.cover).1]; exact out
  have record := records i h v b e hit
  obtain ⟨u, mem, own, writes, sel⟩ := record.write_selection
    (run.started (Nat.le_of_lt L.begins.lt)) L.site hit.write far
  have edits := L.write_edits run jt lt active
  refine ⟨u, mem, own, writes, ?_, ?_⟩
  · intro defn
    have source := defines u mem own writes defn (by
      rcases sel with unknown | ⟨key, _, q, place, _, physicalAt, cover, _⟩
      · exact .inl unknown
      exact .inr ⟨key, q, place, physicalAt, ov_covers_trans cover hit.cover⟩)
    obtain ⟨empty, turn, unique⟩ := source
    have atTurn := unique t n s x a jt lt made write program below rfl
    apply empty_before_definition edits empty
    intro l m z w d after earlier prior written root nil
    have cover : d.place.covers a.place = true :=
      ov_covers_iff.mpr ⟨root.symm, by rw [nil]; exact ⟨_, rfl⟩⟩
    obtain ⟨named, under⟩ := member l m z w d after earlier prior written cover
    exact (Nat.ne_of_lt earlier) ((unique l m z w d after (Nat.lt_trans earlier lt) prior written named under root).trans atTurn.symm)
  rcases sel with unknown | ⟨key, original, q, place, logical, located, cover, path, image⟩
  · exact .inl unknown
  have over := ov_covers_trans cover hit.cover
  have root := (ov_covers_iff.mp over).1.symm
  have start := reader u mem own writes key original q place logical image path root
  obtain ⟨_, _, _, known, _⟩ := start
  refine .inr ⟨key, q, place, located, over, known, ?_⟩
  intro value held
  exact selected_type live types run jt lt start (by rw [root]; exact active)
    (by rw [root]; exact read) (by rw [root]; exact edits)
    (fun _ _ put => shortest_protects shortest cover hit.cover member put) value (by rw [root]; exact held)

#print axioms LayerRecord.write_selection
#print axioms selected_ancestor
#print axioms write_at_launch

end Kernel.CallProof
