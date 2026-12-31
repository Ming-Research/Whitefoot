module

public import Whitefoot.CallProof.CopyReadings
public import Whitefoot.CallProof.MemberFrozen
public import Whitefoot.CallProof.WriteJoint

/-! # Inputs to member write typing, for each occurrence [PAR-1, PAR-4]

None of these says that a listed entry covers a write, that an entry is
nondefining, or how many turns write a root. The type of a copy is derived
from the declaration read where it was created. -/

@[expose] public section


namespace Kernel.CallProof

variable {T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {ms : Nat → Machine SourcePt} {p j d u m : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y z : StrandId} {k : MemberKey} {b : Access} {tc : TypeCells T} {typeOf : SitePlace → Option T}
  {view : LaunchReading SourcePt SitePlace T} {outside : T → Prop}
  {rootTy : Machine SourcePt → Root → Option T} {declared : Machine SourcePt → Root → T → Prop}
  {external : Machine SourcePt → Root → Prop} {listed : Machine SourcePt → SitePlace → Place → Prop}

/-- `OrdinarySource` without the type at the launch of a place in an
inherited copy. `OrdinaryRun.source` derives that from the creation of the
copy. -/
def OrdinaryRun (c : Started SiteCode) (view : LaunchReading SourcePt SitePlace T)
    (typeOf : SitePlace → Option T) (rootTy : Machine SourcePt → Root → Option T)
    (listed : Machine SourcePt → SitePlace → Place → Prop)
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
          (CopyRoot b.place.root ∧ logical.outsideCopies = true ∧ b.place = logical.redirectBy st.redirect ∧
            ∀ cell ∈ cells, cell.places.covers logical ≠ true)) ∧
        (¬ (d = j ∧ CopyRoot b.place.root) →
          if d = j then PositionBasis rootTy typeOf listed (ms j) key physicalPlace
          else PositionBasis rootTy typeOf listed (ms (d + 1)) key physicalPlace)

theorem OrdinaryRun.source {J : Judges SitePlace}
    (h : OrdinaryRun c view typeOf rootTy listed ms j d u m z st cells g k b)
    (L : MemberLaunch c env ms p j st g members cells next y k) (run : RunTo c env ms p)
    (rows : RowsStayLocalIn c env (ms p)) (end_ : MemberRows c env J view (ms p))
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (copies : CopyReadings c env ms p view rootTy declared typeOf listed)
    (names : CellsAtLaunch c env view) (clear : ¬ Race (ms j).trace) :
    OrdinarySource c view typeOf rootTy listed ms j d u m z st cells g k b := by
  obtain ⟨ctx, pos, before, after, stmt, how, q, member, positions, lookup, syntax_, wrote, foreign,
    resolved⟩ := h
  refine ⟨ctx, pos, before, after, stmt, how, q, member, positions, lookup, syntax_, wrote, foreign, ?_⟩
  intro key at_
  obtain ⟨loc, v, sel, base, suffix, found, value, stands, selected, reached, route, basis⟩ := resolved key at_
  refine ⟨loc, v, sel, base, suffix, found, value, stands, selected, reached, route, ?_⟩
  by_cases inherited : d = j ∧ CopyRoot b.place.root
  rotate_left
  · exact basis inherited
  obtain ⟨eq, copy⟩ := inherited
  rw [ite_eq_left eq]
  obtain ⟨_, w, atIndex, place, own, _, mode⟩ := syntax_.in_view positions lookup
  have mem : w ∈ ((view.views g.point).member k.index).accesses := by
    rw [member]
    exact List.mem_of_getElem? atIndex
  have notOwn : w.own = false := by
    rw [own]
    cases q with
    | none => rfl
    | some r =>
      simp only [regionAccess, MemberCtx.access]
      split
      · exact foreign r _ rfl (by assumption)
      · rfl
  have keyed := place.trans at_
  have denotes : launchDenotes view (ms j) g k.index key (view.place g.point g.act base) :=
    ⟨⟨w, mem, keyed⟩, loc, v, found, value, stands, sel, selected, base, reached, rfl⟩
  have over : (view.place g.point g.act base).covers ((view.place g.point g.act base).below suffix) = true :=
    ov_covers_iff.mpr ⟨rfl, ⟨suffix, rfl⟩⟩
  obtain ⟨dest, image, covers, path, _⟩ := L.selected_write names clear denotes over route
  have root := (ov_covers_iff.mp covers).1
  have here : (⟨b.place.root, (view.place g.point g.act base).path⟩ : Place) = dest := by
    rw [root, ← path]
  obtain ⟨entry, exists_, ty, _, read, known, typed⟩ :=
    L.copyDeclaration run rows end_.1.1 end_.1.2 end_.2.2 end_.2.1 live types copies clear
      mem notOwn mode keyed denotes image (by rw [← root]; exact copy) path
  have parts : ((ms j).store.rootExists dest.root &&
      ((List.range dest.path.length).all fun i => (ms j).store.holds ⟨dest.root, dest.path.take i⟩) &&
      lastPart (ms j).store dest) = true := exists_
  simp only [Bool.and_eq_true] at parts
  rw [here]
  refine ⟨fun i lt => List.all_eq_true.mp parts.1.2 i (List.mem_range.mpr lt), parts.2, ty, read, ?_⟩
  rcases typed with ⟨nil, same⟩ | ⟨held, stored, _⟩
  · exact .inl ⟨nil, by rw [known, same]⟩
  · exact .inr ⟨entry, held, _, stored, known⟩

/-- An outside write of a launched member that no cleanup made, at a root
that can change. -/
structure OutsideWrite (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (p j t n : Nat)
    (s y : StrandId) (x : ActId) (a : Access) : Prop where
  after : j < t
  before : t < p
  made : MadeAt ms t n s x a
  write : a.writes = true
  program : ¬ OwnRelease (ms t) s a
  below : y <+: s
  far : ¬ OwnRoot y a.place.root
  root : (∃ act name, a.place.root = .binding act name ∧ ¬ BegunFrom c env ms p (y, 0) act) ∨
    ∃ o, a.place.root = .state o

/-- What the readers of declarations and of source statements supply on one
execution.

* `words`: the origin of a one-word cell a program write uses.
* `roots`: the root is one the declaration reader calls external at the
  write, and the activation of a binding stood at the launch (#2169, #2118).
* `sources`: the statement that made a shortest covering write from the last
  completed installation (#2173, #2345, #2379, #2410).
* `copies`: the declarations read where copies are created (#2173, #2118). -/
structure WriteSources (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt SitePlace T)
    (typeOf : SitePlace → Option T) (rootTy : Machine SourcePt → Root → Option T)
    (declared : Machine SourcePt → Root → T → Prop) (external : Machine SourcePt → Root → Prop)
    (listed : Machine SourcePt → SitePlace → Place → Prop) (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  words : ∀ t n s x a, t < p → MadeAt ms t n s x a → a.writes = true →
    ¬ OwnRelease (ms t) s a → WordOriginAt c env ms p t s a
  roots : ∀ j st g xs cs pc y k, MemberLaunch c env ms p j st g xs cs pc y k → ¬ Race (ms j).trace →
    ∀ t n s x a, OutsideWrite c env ms p j t n s y x a →
      external (ms t) a.place.root ∧ ∀ act name, a.place.root = .binding act name → act ∈ (ms j).store.acts
  sources : ∀ j st g xs cs pc y k, MemberLaunch c env ms p j st g xs cs pc y k → ¬ Race (ms j).trace →
    ∀ t n s x a, OutsideWrite c env ms p j t n s y x a → ∀ ty, rootTy (ms t) a.place.root = some ty →
    ∀ entry, xs[k.index]? = some entry → ∀ d u m z v b,
      LastCompleted (RootInstallation ms y a.place.root
        fun i _ _ _ _ => MemberCompletes c ms entry.1 y i) j t d →
      CoveringWrite ms d t n y a u m z v b →
      (∀ i h x' e b', CoveringWrite ms d t n y a i h x' e b' → b.place.path.length ≤ b'.place.path.length) →
      (b.place.path = [] ∧ MemberCompletes c ms entry.1 y u ∧ LetSource c view typeOf ty ms j u m z g k b ∧
        (ms j).store.root? b.place.root = none) ∨
      OrdinaryRun c view typeOf rootTy listed ms j d u m z st cs g k b
  copies : Nonempty (CopyReadings c env ms p view rootTy declared typeOf listed)

#print axioms OrdinaryRun.source

end Kernel.CallProof
