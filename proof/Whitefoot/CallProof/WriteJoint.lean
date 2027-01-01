module

public import Whitefoot.CallProof.WriteApplication
public import Whitefoot.CallProof.WriteCompletion
public import Whitefoot.CallProof.WriteOrigins

/-! # The source of a member's write at its launch [PAR-1, PAR-2]

One conditional theorem from an indexed write of a launched member to
`WriteAtLaunch`. For each occurrence that can be selected as the shortest
covering write the caller supplies its source. No source is asked for a
longer write: a member may move a binding out and set it whole before it
sets a field, and that field had no parent value in between. A source
names the turn, the ordinal and the strand of that occurrence and holds
the execution of the statement which made it (WriteOrigins.lean). The
write of a callee is thus no source for an assignment to the same root
that ran in another turn. A source also says what the statement's operand
selects at the launch. None states that the member's view covers the write. -/

@[expose] public section


namespace Kernel.CallProof

variable {T : Type} {tc : TypeCells T} {ty : T}
  {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j t n : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey} {a : Access} {typeOf : SitePlace → Option T}
  {view : LaunchReading SourcePt SitePlace T}
  {rootTy : Machine SourcePt → Root → Option T}
  {declared : Machine SourcePt → Root → T → Prop}
  {outside : T → Prop} {ext : Machine SourcePt → Root → Prop}
  {corresponds : Machine SourcePt → SitePlace → Place → Prop}

/-- Access `m` of turn `u`, made by strand `z`, installed a whole external
binding for the statement that declares it, with the place its name selects
at the launch. -/
def LetSource [DecidableEq T] (c : Started SiteCode) (view : LaunchReading SourcePt SitePlace T)
    (typeOf : SitePlace → Option T) (ty : T) (ms : Nat → Machine SourcePt) (j u m : Nat) (z : StrandId)
    (g : Frame SourcePt) (k : MemberKey) (b : Access) : Prop :=
  ∃ (ctx : MemberCtx) (pos : SPos) (stmt : Tree) (name : String) (before after : List SPos),
    ctx.member.positions ctx.f = before ++ pos :: after ∧ ctx.stmt? pos = some stmt ∧
    DeclarationSyntax ctx pos stmt name ∧ InstalledAt c ms g ctx pos u m z b ∧
    (view.views g.point).member k.index = ctx.view ∧
    b.place = Place.binding g.act name ∧ ¬ CopyRoot b.place.root ∧
    typeOf (declaredKey ctx pos name) = some ty ∧
    ∃ loc v sel base,
      view.loc g.point (declaredKey ctx pos name) = some loc ∧
      view.value (ms j) g k.index (declaredKey ctx pos name) v ∧
      view.Stands (ms j) g v loc.duringCall ∧
      loc.duringCall.select (view.cells g.point) v (view.store (ms j) g) g.act
        (view.targets (ms j) g) = some sel ∧
      base ∈ sel.reach ∧ view.place g.point g.act base = Place.binding g.act name

/-- The statement whose run made access `m` of turn `u` on strand `z`, in the
way the footprint lists that write, with the place its operand selects at
the launch and the type read at the start of the walk. The walk starts
after turn `d`, or at the launch where `d` is its turn. -/
def OrdinarySource [DecidableEq T] (c : Started SiteCode) (view : LaunchReading SourcePt SitePlace T)
    (typeOf : SitePlace → Option T) (rootTy : Machine SourcePt → Root → Option T)
    (corresponds : Machine SourcePt → SitePlace → Place → Prop)
    (ms : Nat → Machine SourcePt) (j d u m : Nat) (z : StrandId) (st : Strand SourcePt) (cells : List Cell)
    (g : Frame SourcePt) (k : MemberKey) (b : Access) : Prop :=
  ∃ (ctx : MemberCtx) (pos : SPos) (before after : List SPos) (stmt : Tree) (how : WriteManner)
    (q : Option ResolvedPlace),
    (view.views g.point).member k.index = ctx.view ∧
    ctx.member.positions ctx.f = before ++ pos :: after ∧ ctx.stmt? pos = some stmt ∧
    WriteSyntax ctx pos stmt how q ∧ WroteAt c ms g ctx pos u m z b how q ∧
    (∀ r name, q = some r → r.place.root = .binding name → ctx.inner.contains name = false) ∧
    ∀ key, (regionAccess ctx pos .write q).place = some key →
      ∃ loc v sel base suffix,
        view.loc g.point key = some loc ∧ view.value (ms j) g k.index key v ∧
        view.Stands (ms j) g v loc.duringCall ∧
        loc.duringCall.select (view.cells g.point) v (view.store (ms j) g) g.act
          (view.targets (ms j) g) = some sel ∧ base ∈ sel.reach ∧
        let original := view.place g.point g.act base
        let logical := original.below suffix
        let physicalPlace : Place := ⟨b.place.root, original.path⟩
        ((b.place = logical ∧ ¬ CopyRoot b.place.root) ∨
          (CopyRoot b.place.root ∧ logical.outsideCopies = true ∧ logical.root.isFrozen = false ∧
            b.place = logical.redirectBy st.redirect ∧
            ∀ cell ∈ cells, cell.places.covers logical ≠ true)) ∧
        (if d = j then PositionBasis rootTy typeOf corresponds (ms j) key physicalPlace
         else PositionBasis rootTy typeOf corresponds (ms (d + 1)) key physicalPlace)

/-- A whole-binding installation in the disputed turn is the first one:
an earlier one would have completed the member. Any other shortest write
is typed from the last completed installation, or from the launch. -/
theorem MemberLaunch.write_at_launch [DecidableEq T]
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (after : j < t) (lt : t < p) {s : StrandId} {x : ActId}
    (made : MadeAt ms t n s x a) (write : a.writes = true) (program : ¬ OwnRelease (ms t) s a)
    (below : y <+: s) (writers : CoverWriters ms j t n y a)
    (first : SourcePt)
    (names : CellsAtLaunch c env view) (clear : ¬ Race (ms j).trace)
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy ext corresponds)
    (read : rootTy (ms t) a.place.root = some ty)
    (active : ∀ i, j ≤ i → i ≤ t → a.place.root.inLifetime (ms i))
    (sources : ∀ d u m z v b,
      LastCompleted (RootInstallation ms y a.place.root fun i _ _ _ _ => MemberCompletes c ms first y i) j t d →
      CoveringWrite ms d t n y a u m z v b →
      (∀ i h x e' b', CoveringWrite ms d t n y a i h x e' b' → b.place.path.length ≤ b'.place.path.length) →
      (b.place.path = [] ∧ MemberCompletes c ms first y u ∧ LetSource c view typeOf ty ms j u m z g k b ∧
        (ms j).store.root? b.place.root = none) ∨
      OrdinarySource c view typeOf rootTy corresponds ms j d u m z st cells g k b) :
    WriteAtLaunch view.views (physical c view.views (launchDenotes view)) tc typeOf
      (ms j) (ms t) g k a ty := by
  let installs : Nat → Nat → StrandId → ActId → Access → Prop :=
    fun i _ _ _ _ => MemberCompletes c ms first y i
  obtain ⟨d, u, m, z, v, b, last, hit, _, shortest, whole, same⟩ :=
    interval_write installs after made write program below
  have root := (ov_covers_iff.mp hit.cover).1
  have alive : ∀ i, j ≤ i → i ≤ t → b.place.root.inLifetime (ms i) := by
    rw [← root]
    exact active
  rcases sources d u m z v b last hit shortest with
    ⟨path, completes, source, vacant⟩ | source
  · have now : u = t := same completes path
    subst now
    have start : d = j := by
      rcases last.source with eq | ⟨_, _, _, _, _, _, _, _, _, earlier⟩
      · exact eq
      · exact (earlier.once run last.before (Nat.le_of_lt lt) completes).elim
    subst start
    obtain ⟨ctx, pos, stmt, name, before, rest, positions, lookup, declares, _, member, owner, plain, typed,
      selects⟩ := source
    exact L.let_installation run lt hit writers (whole.mpr rfl) alive vacant positions lookup declares
      member owner plain typed selects
  · obtain ⟨ctx, pos, before, rest, stmt, how, q, member, positions, lookup, source, _, external, resolved⟩ :=
      source
    refine L.ordinary_after run last.start lt live types read hit writers shortest member positions lookup
      source external names clear ?_
    intro key at_
    obtain ⟨loc, v', sel, base, suffix, found, value, stands, selected, reached, route, basis⟩ := resolved key at_
    refine ⟨loc, v', sel, base, suffix, found, value, stands, selected, reached, route, ?_, ?_⟩
    · intro i lo hi
      exact alive i (Nat.le_trans last.start (Nat.le_of_lt lo)) hi
    · split at basis
      · rename_i eq
        rw [ite_eq_left eq]
        exact ⟨alive j (Nat.le_refl _) (Nat.le_of_lt after), basis⟩
      · rename_i ne
        rw [ite_eq_right ne]
        exact basis

#print axioms MemberLaunch.write_at_launch

end Kernel.CallProof
