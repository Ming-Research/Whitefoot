module

public import Whitefoot.CallProof.WriteDefinitions
public import Whitefoot.CallProof.WriteCalls
public import Whitefoot.CallProof.WriteTransport
public import Whitefoot.CallProof.WriteVisits

/-! # Apply ordinary and defining contributions to a physical write [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

/-- A missed visit excludes the physical application only if all
external writing candidates are resolved and lack a valuation at this
launch. Copy redirection cannot supply the missing source visit. -/
theorem skipped_member_excludes_write
    {c : Started SiteCode} {env : Env} {start now : Machine SourcePt}
    {g : Frame SourcePt} {k : MemberKey} {a : Access} {typeOf : SitePlace → Option String}
    {ty : String}
    (skip : ∀ u ∈ ((c.code.launchView g.point).member k.index).accesses,
      u.own = false → u.use.writes = true →
      ∃ q, u.place = some q ∧ ∀ v, ¬ SiteValue c env start g k.index q v) :
    ¬ WriteAtLaunch c.code.launchView
      (physical c c.code.launchView (launchDenotes (siteReading c env))) siteCells typeOf
      start now g k a ty := by
  rintro ⟨u, mem, owner, write, _, selected⟩
  obtain ⟨q, key, missed⟩ := skip u mem owner write
  rcases selected with absent | ⟨r, _, listed, den, _⟩
  · rw [key] at absent
    contradiction
  · cases Option.some.inj (key.symm.trans listed)
    obtain ⟨_, original, _⟩ := den
    obtain ⟨_, _, v, _, value, _⟩ := original
    exact missed v value

#print axioms skipped_member_excludes_write

variable {T : Type} {tc : TypeCells T} {ty : T}

theorem PositionTyped.owned_path {S : Store} {q : Place} {want : Option T} {v : Owned}
    (position : PositionTyped tc S q (some ty) want)
    (occupied : S.root? q.root = some (.owned v)) :
    ConcretePath tc ty v q.path want := by
  obtain ⟨_, root, u, eq, wantEq, how⟩ := position
  have same := Option.some.inj eq
  subst root
  rcases how with ⟨whole, rfl⟩ | ⟨w, held, path⟩
  · exact ⟨_, wantEq, .inl (by rw [whole]; rfl)⟩
  · cases held.symm.trans occupied
    exact path

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j d t n : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey} {a b : Access} {typeOf : SitePlace → Option T}
  {view : LaunchReading SourcePt SitePlace T}

/-- An actual whole-binding installation on the original launch. Keep
the launch selection and declared type even though there is no value
from which to start an owned path walk in the predecessor. -/
theorem MemberLaunch.let_installation [DecidableEq T]
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (lt : t < p)
    {h : Nat} {who : StrandId} {actor : ActId}
    (hit : CoveringWrite ms j t n y a t h who actor b)
    (writers : CoverWriters ms j t n y a) (fresh : FreshIn ms j t h y b)
    (live : ∀ u, j ≤ u → u ≤ t → b.place.root.inLifetime (ms u))
    (empty : (ms j).store.root? b.place.root = none)
    {ctx : MemberCtx} {pos : SPos} {name : String} {i : Nat}
    {before after : List SPos} {x y z : Tok} {kids : List Tree}
    (positions : ctx.member.positions ctx.f = before ++ pos :: after)
    (stmt : ctx.stmt? pos = some (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]))
    (simple : formOf (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]) = none)
    (kind : ownKinds .function (.node "ordinary_let_rhs" kids) = some [.write])
    (bound : (declaredBy ctx.f pos)[i]? = some name) (outer : ctx.inner.contains name = false)
    (member : (view.views g.point).member k.index = ctx.view)
    (owner : b.place = Place.binding g.act name)
    (plain : ¬ CopyRoot b.place.root)
    (typed : typeOf (declaredKey ctx pos name) = some ty)
    (selects : ∃ loc v sel base,
      view.loc g.point (declaredKey ctx pos name) = some loc ∧
      view.value (ms j) g k.index (declaredKey ctx pos name) v ∧
      view.Stands (ms j) g v loc.duringCall ∧
      loc.duringCall.select (view.cells g.point) v (view.store (ms j) g) g.act
        (view.targets (ms j) g) = some sel ∧ base ∈ sel.reach ∧
      view.place g.point g.act base = Place.binding g.act name) :
    WriteAtLaunch view.views (physical c view.views (launchDenotes view)) tc typeOf
      (ms j) (ms t) g k a ty := by
  obtain ⟨u, at_, own, _, writes, place⟩ := let_key_at positions stmt simple kind bound outer
  have mem : u ∈ ((view.views g.point).member k.index).accesses := by
    rw [member]
    exact List.mem_of_getElem? at_
  have vacant := L.empty_at_installation run lt hit writers fresh live empty
  obtain ⟨loc, v, sel, base, lookup, value, stands, selected, reached, eq⟩ := selects
  have denotes : launchDenotes view (ms j) g k.index (declaredKey ctx pos name) b.place :=
    ⟨⟨u, mem, place⟩, loc, v, lookup, value, stands, sel, selected, base, reached,
      owner.trans eq.symm⟩
  refine ⟨u, mem, own, writes, fun _ => vacant, .inr ⟨_, b.place, place,
    ⟨b.place, denotes, .plain plain⟩, hit.cover, ⟨ty, typed⟩, ?_⟩⟩
  intro v' occupied
  rw [vacant] at occupied
  cases occupied

#print axioms MemberLaunch.let_installation

variable {rootTy : Machine SourcePt → Root → Option T}
  {declared : Machine SourcePt → Root → T → Prop}
  {outside : T → Prop} {ext : Machine SourcePt → Root → Prop}
  {corresponds : Machine SourcePt → SitePlace → Place → Prop}

/-- The independent declaration and store observations at the start
of the walk. The correspondence relation is the declaration reader's,
not membership in the parallel view. -/
def PositionBasis (rootTy : Machine SourcePt → Root → Option T) (typeOf : SitePlace → Option T)
    (corresponds : Machine SourcePt → SitePlace → Place → Prop)
    (m : Machine SourcePt) (key : SitePlace) (q : Place) : Prop :=
  (∀ i, i < q.path.length → m.store.holds ⟨q.root, q.path.take i⟩ = true) ∧
  lastPart m.store q = true ∧
  ∃ t, rootTy m q.root = some t ∧ ((q.path = [] ∧ typeOf key = some t) ∨
    (corresponds m key q ∧ ∃ v u, m.store.root? q.root = some (.owned v) ∧ typeOf key = some u))

theorem MemberLaunch.walk_start (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (later : d < t) (lt : t < p)
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy ext corresponds)
    {q : Place} {key : SitePlace}
    (read : rootTy (ms t) q.root = some ty)
    (active : ∀ i, d < i → i ≤ t → q.root.inLifetime (ms i))
    (basis : if d = j then q.root.inLifetime (ms j) ∧ PositionBasis rootTy typeOf corresponds (ms j) key q
             else PositionBasis rootTy typeOf corresponds (ms (d+1)) key q) :
    PositionTyped tc (ms (d+1)).store q (some ty) (typeOf key) := by
  have atStart (l : Nat) (le : l ≤ t)
      (alive : ∀ i, l ≤ i → i ≤ t → q.root.inLifetime (ms i))
      (data : PositionBasis rootTy typeOf corresponds (ms l) key q) :
      PositionTyped tc (ms l).store q (some ty) (typeOf key) := by
    obtain ⟨parents, bound, old, decl, source⟩ := data
    have now := live_type_along live run le (Nat.le_of_lt lt) alive decl
    have same := Option.some.inj (now.symm.trans read)
    subst old
    exact position_of_declaration types (alive l (Nat.le_refl _) le) decl parents bound source
  split at basis
  · rename_i eq
    subst d
    apply L.keeps_position run basis.1 (active _ (Nat.lt_succ_self _) later)
    apply atStart j (Nat.le_of_lt later) _ basis.2
    intro i lo hi
    rcases Nat.eq_or_lt_of_le lo with rfl | strict
    · exact basis.1
    · exact active i strict hi
  · exact atStart (d+1) later active basis

#print axioms MemberLaunch.walk_start

/-- The selected write may be earlier than the access being typed.
The physical ancestor has the actual root and the original path, so
the type inputs apply to just that position. -/
theorem MemberLaunch.ordinary_after [DecidableEq T]
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (start : j ≤ d) (lt : t < p)
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy ext corresponds)
    (read : rootTy (ms t) a.place.root = some ty)
    {turn ordinal : Nat} {actor : ActId} {who : StrandId}
    (hit : CoveringWrite ms d t n y a turn ordinal who actor b)
    (writers : CoverWriters ms j t n y a)
    (shortest : ∀ i h z x e, CoveringWrite ms d t n y a i h z x e →
      b.place.path.length ≤ e.place.path.length)
    {ctx : MemberCtx} {pos : SPos} {before after : List SPos}
    {stmt : Tree} {q : Option ResolvedPlace}
    (member : (view.views g.point).member k.index = ctx.view)
    (positions : ctx.member.positions ctx.f = before ++ pos :: after)
    (lookup : ctx.stmt? pos = some stmt)
    (source : WriteSyntax ctx pos stmt q)
    (external : ∀ r name, q = some r → r.place.root = .binding name → ctx.inner.contains name = false)
    (names : CellsAtLaunch c env view) (clear : ¬ Race (ms j).trace)
    (resolved : ∀ key, (regionAccess ctx pos .write q).place = some key →
      ∃ loc v sel base suffix,
        view.loc g.point key = some loc ∧ view.value (ms j) g k.index key v ∧
        view.Stands (ms j) g v loc.duringCall ∧
        loc.duringCall.select (view.cells g.point) v (view.store (ms j) g) g.act
          (view.targets (ms j) g) = some sel ∧ base ∈ sel.reach ∧
        let original := view.place g.point g.act base
        let logical := original.below suffix
        let physicalPlace : Place := ⟨b.place.root, original.path⟩
        ((b.place = logical ∧ ¬ CopyRoot b.place.root) ∨
          (CopyRoot b.place.root ∧ logical.outsideCopies = true ∧ b.place = logical.redirectBy st.redirect ∧
            ∀ cell ∈ cells, cell.places.covers logical ≠ true)) ∧
        (∀ i, d < i → i ≤ t → b.place.root.inLifetime (ms i)) ∧
        (if d = j then b.place.root.inLifetime (ms j) ∧
          PositionBasis rootTy typeOf corresponds (ms j) key physicalPlace
         else PositionBasis rootTy typeOf corresponds (ms (d+1)) key physicalPlace)) :
    WriteAtLaunch view.views (physical c view.views (launchDenotes view)) tc typeOf
      (ms j) (ms t) g k a ty := by
  obtain ⟨_, u, atIndex, place, own, flag, mode⟩ := source.in_view positions lookup
  have mem : u ∈ ((view.views g.point).member k.index).accesses := by
    rw [member]
    exact List.mem_of_getElem? atIndex
  refine ⟨u, mem, ?_, mode, fun h => (Bool.false_ne_true (flag.symm.trans h)).elim, ?_⟩
  · rw [own]
    cases q with
    | none => rfl
    | some r =>
      simp only [regionAccess, MemberCtx.access]
      split
      · exact external r _ rfl (by assumption)
      · rfl
  cases keyAt : (regionAccess ctx pos .write q).place with
  | none => exact .inl (place.trans keyAt)
  | some key =>
    have listed := place.trans keyAt
    obtain ⟨loc, v, sel, base, suffix, lookup, value, stands, selected, reached, route, active, old⟩ :=
      resolved key keyAt
    let original := view.place g.point g.act base
    have denotes : launchDenotes view (ms j) g k.index key original :=
      ⟨⟨u, mem, listed⟩, loc, v, lookup, value, stands, sel, selected, base, reached, rfl⟩
    have over : original.covers (original.below suffix) = true :=
      ov_covers_iff.mpr ⟨rfl, ⟨suffix, rfl⟩⟩
    obtain ⟨dest, _, covers, path, den⟩ := L.selected_write names clear denotes over route
    have root := (ov_covers_iff.mp covers).1
    have eq : (⟨b.place.root, original.path⟩ : Place) = dest := by
      rw [root, ← path]
    have bound := hit.within
    have lo := hit.after
    have prior : PositionTyped tc (ms (d+1)).store dest (some ty) (typeOf key) := by
      rw [← eq]
      exact L.walk_start (q := ⟨b.place.root, original.path⟩) (d := d) (t := t) run (by omega) lt live types
        (by rw [(ov_covers_iff.mp hit.cover).1] at read; exact read) active old
    have now := after_installation (q := dest) run start (by omega) lt
      (fun i low high => by rw [← root]; exact active i low high)
      writers shortest covers hit.cover prior
    refine .inr ⟨key, dest, listed, den, ov_covers_trans covers hit.cover, ?_, ?_⟩
    · obtain ⟨_, _, u', _, found, _⟩ := now
      exact ⟨u', found⟩
    · intro v' owned
      apply now.owned_path
      rwa [← root, ← (ov_covers_iff.mp hit.cover).1]

#print axioms PositionTyped.owned_path
#print axioms MemberLaunch.ordinary_after

end Kernel.CallProof
