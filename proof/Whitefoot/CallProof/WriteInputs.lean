module

public import Whitefoot.CallProof.CopyReadings
public import Whitefoot.CallProof.MemberFrozen
public import Whitefoot.CallProof.WriteDerivation

/-! # Inputs to member write typing, for each occurrence [PAR-1, PAR-4]

None of these says that a listed entry covers a write, that an entry is
nondefining, or how many turns write a root. The type of a copy is derived
from the declaration read where it was created, and the statement that made
a write from the cause of its access (`StatementReadings.source`). -/

@[expose] public section


namespace Kernel.CallProof

variable {T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {ms : Nat → Machine SourcePt} {p j d u m : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y z : StrandId} {k : MemberKey} {b : Access} {tc : TypeCells T} {typeOf : SitePlace → Option T}
  {view : LaunchReading SourcePt SitePlace T} {outside : T → Prop}
  {rootTy : Machine SourcePt → Root → Option T} {declared : Machine SourcePt → Root → T → Prop}
  {external : Machine SourcePt → Root → Prop} {listed : Machine SourcePt → SitePlace → Place → Prop}

/-- What the operand of the statement at `pos` selects at the launch, the
way from there to the written place, and the type of that place where the
walk starts. The type in an inherited copy is not asked for. -/
def SelectedAtLaunch (view : LaunchReading SourcePt SitePlace T)
    (typeOf : SitePlace → Option T) (rootTy : Machine SourcePt → Root → Option T)
    (listed : Machine SourcePt → SitePlace → Place → Prop) (ms : Nat → Machine SourcePt) (j d : Nat)
    (st : Strand SourcePt) (cells : List Cell) (g : Frame SourcePt) (k : MemberKey) (b : Access)
    (ctx : MemberCtx) (pos : SPos) (q : Option ResolvedPlace) : Prop :=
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
    SelectedAtLaunch view typeOf rootTy listed ms j d st cells g k b ctx pos q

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

/-- The statement at `pos` is `stmt`, one of the member's. -/
def Sited (ctx : MemberCtx) (pos : SPos) (stmt : Tree) : Prop :=
  (∃ before after, ctx.member.positions ctx.f = before ++ pos :: after) ∧ ctx.stmt? pos = some stmt

/-- The row or the return in turn `u` leaves the member's own frame where
nothing but the exit of member `w` is left. -/
inductive LastTurn (c : Started SiteCode) (ms : Nat → Machine SourcePt) (w : MemberAt) (y : StrandId) (u : Nat) : Prop
  | row {x : Strand SourcePt} {f : Frame SourcePt} {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
      {n : SourcePt} (look : (ms u).strand? y = some x) (ran : StepUses.Ran c (ms u) x f [] store evs ctl)
      (goes : GoesOn ctl n) (inside : f.point ≠ memberEndPoint w) (acts : evs ≠ [] ∨ ¬ Leaving w ctl)
      (leaves : AtExit c w { f with point := n })
  | returned {x : Strand SourcePt} {h f : Frame SourcePt} {store : Store} {evs : List RowEvent} {vs : List Owned}
      (look : (ms u).strand? y = some x) (ran : StepUses.Ran c (ms u) x h [f] store evs (.ret vs))
      (resumes : AtExit c w f)

theorem LastTurn.completes {w : MemberAt} {i h : Nat} {v : ActId} (last : LastTurn c ms w y i) (run : RunTo c env ms p)
    (lt : i < p) (made : MadeAt ms i h y v b) : Completes c ms w y i := by
  have reach := run.started (Nat.le_of_lt lt)
  obtain ⟨src, step⟩ := run.2 i lt
  obtain ⟨who, live, _⟩ := cause reach step made.listed
  cases last with
  | row look ran goes inside acts leaves =>
    exact row_completes (own_step step live who look ran.mode) look ran goes inside acts leaves
  | returned look ran resumes => exact return_completes (own_step step live who look ran.mode) look ran resumes

/-- What an own write of the statement at `pos` is in the source: the write
of its target or of an operand it consumes, or the installation of the
binding that it or the statement around its delivery declares. The second
is made by the member's own strand in the turn that ends the member. -/
inductive OwnReading (c : Started SiteCode) (ms : Nat → Machine SourcePt) (g : Frame SourcePt) (ctx : MemberCtx)
    (first : SourcePt) (y : StrandId) (pos : SPos) (u m : Nat) (z : StrandId) (b : Access) : Prop
  | written {stmt : Tree} {how : WriteManner} {q : Option ResolvedPlace} (sited : Sited ctx pos stmt)
      (syntax_ : WriteSyntax ctx pos stmt how q)
      (form : how = .own ∨ (how = .consumed ∧ b.kind = .consume ∧ ∃ x f rest evs ctl,
        Issues c ms g ctx.f.name pos u z x f rest evs ctl ∧ (RowEvent.accesses evs)[m]? = some b))
  | declared {home : SPos} {stmt : Tree} {name : String} {w : MemberAt} (sited : Sited ctx home stmt)
      (declares : DeclarationSyntax ctx home stmt name)
      (delivers : home = pos ∨ ∃ x, enclosingInit ctx.f.body pos = some (home, x))
      (place : b.place = Place.binding g.act name) (strand : z = y) (at_ : first.inside = some w)
      (has : c.code.hasMember w = true) (last : LastTurn c ms w y u)

/-- What the reader of the source supplies for the statements of one
member, whose context is `ctx`.

* `own`: the syntax of a statement whose own row, control or return writes
  outside the member (#2173, and #2448 for the turn that ends the member).
* `calls`: the write of a callee passes a parameter the call's row names,
  through the reference the call passed, or an effect the row leaves
  unresolved (#2173 for the syntax, #2448 for the execution).
* `hosts`: the declared writing part of a library operation (#2379).
* `accumulations`: each cell of a nested site has an accumulating statement
  in a member of that site (#2173).
* `definitions`: a binding a member declares outside itself is empty at the
  launch and named there with its declared type (#2173, #2118).
* `selects`: the place the operand selects at the launch, for a write that
  the walk of a type can start from (#2173, and #2410 for the offsets of a
  visit that arrives at the statement). -/
structure StatementReadings (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt SitePlace T)
    (typeOf : SitePlace → Option T) (rootTy : Machine SourcePt → Root → Option T)
    (listed : Machine SourcePt → SitePlace → Place → Prop) (ms : Nat → Machine SourcePt) (p j : Nat)
    (st : Strand SourcePt) (g : Frame SourcePt) (cells : List Cell) (first : SourcePt) (y : StrandId)
    (k : MemberKey) (ctx : MemberCtx) : Prop where
  own : ∀ pos u m z v b, MemberWrite ms p j y u m z v b → MadeOwn c ms g ctx.f.name pos u m z b →
    OwnReading c ms g ctx first y pos u m z b
  calls : ∀ pos args u m z v b, MemberWrite ms p j y u m z v b → MadeInside c ms g ctx.f.name pos u m z args →
    ∃ stmt how q, Sited ctx pos stmt ∧ WriteSyntax ctx pos stmt how q ∧
      (how = .inside ∨ ∃ param, how = .passed param ∧ Through ms u z b param args)
  hosts : ∀ pos u z x f rest evs hostFn vs dest targets next,
    Issues c ms g ctx.f.name pos u z x f rest evs (.host hostFn vs false dest targets next) → targets ≠ [] →
    ∃ stmt param q, Sited ctx pos stmt ∧ WriteSyntax ctx pos stmt (.passed param) q
  accumulations : ∀ start (i : Nat) z x f rest evs ctl (site : SourceSite) (h : SourceFn) (n : Nat) cell,
    Issues c ms g ctx.f.name start i z x f rest evs ctl → c.code.siteAt f.point = some site →
    c.code.base.source.fn? site.fn = some h →
    (site.cells c.code.base.params c.code.base.source)[n]? = some cell →
    ∃ pos stmt how r, (∃ solo ∈ site.solo, pos ∈ solo.positions h) ∧ Sited ctx pos stmt ∧
      WriteSyntax ctx pos stmt how (some r) ∧ (how = .own ∨ ∃ param, how = .passed param) ∧
      r.place.root = .binding cell.root
  definitions : ∀ home stmt name, Sited ctx home stmt → DeclarationSyntax ctx home stmt name →
    ¬ CopyRoot (Place.binding g.act name).root ∧
    (ms j).store.root? (Place.binding g.act name).root = none ∧
    (∀ t ty, j < t → t < p → rootTy (ms t) (Place.binding g.act name).root = some ty →
      typeOf (declaredKey ctx home name) = some ty) ∧
    ∃ loc v sel base,
      view.loc g.point (declaredKey ctx home name) = some loc ∧
      view.value (ms j) g k.index (declaredKey ctx home name) v ∧
      view.Stands (ms j) g v loc.duringCall ∧
      loc.duringCall.select (view.cells g.point) v (view.store (ms j) g) g.act
        (view.targets (ms j) g) = some sel ∧
      base ∈ sel.reach ∧ view.place g.point g.act base = Place.binding g.act name
  selects : ∀ t n s x a, OutsideWrite c env ms p j t n s y x a → ∀ d u m z v b,
    LastCompleted (RootInstallation ms y a.place.root fun i _ _ _ _ => MemberCompletes c ms first y i) j t d →
    CoveringWrite ms d t n y a u m z v b →
    (∀ i h x' e b', CoveringWrite ms d t n y a i h x' e b' → b.place.path.length ≤ b'.place.path.length) →
    ∀ pos stmt how q, Sited ctx pos stmt → WriteSyntax ctx pos stmt how q → WroteAt c ms g ctx pos u m z b how q →
      (∀ r name, q = some r → r.place.root = .binding name → ctx.inner.contains name = false) ∧
      SelectedAtLaunch view typeOf rootTy listed ms j d st cells g k b ctx pos q

/-- The source of a shortest covering write, from the cause of its access. -/
theorem StatementReadings.source {J : Judges SitePlace} {t n : Nat} {s : StrandId} {x v : ActId} {a : Access}
    {first : SourcePt} {ctx : MemberCtx} {ty : T}
    (R : StatementReadings c env view typeOf rootTy listed ms p j st g cells first y k ctx)
    (F : MemberFrames c ms g ctx.f.name p j y) (member : (view.views g.point).member k.index = ctx.view)
    (L : MemberLaunch c env ms p j st g members cells next y k) (run : RunTo c env ms p)
    (end_ : MemberRows c env J view (ms p)) (far : OutsideWrite c env ms p j t n s y x a)
    (read : rootTy (ms t) a.place.root = some ty)
    (last : LastCompleted (RootInstallation ms y a.place.root fun i _ _ _ _ => MemberCompletes c ms first y i) j t d)
    (hit : CoveringWrite ms d t n y a u m z v b)
    (shortest : ∀ i h x' e b', CoveringWrite ms d t n y a i h x' e b' →
      b.place.path.length ≤ b'.place.path.length) :
    (b.place.path = [] ∧ MemberCompletes c ms first y u ∧ LetSource c view typeOf ty ms j u m z g k b ∧
      (ms j).store.root? b.place.root = none) ∨
    OrdinaryRun c view typeOf rootTy listed ms j d u m z st cells g k b := by
  have root := (ov_covers_iff.mp hit.cover).1
  have within := hit.within
  have before := far.before
  have w : MemberWrite ms p j y u m z v b :=
    ⟨Nat.lt_of_le_of_lt last.start hit.after, by omega, hit.made, hit.write, hit.program, hit.below,
      by rw [← root]; exact far.far⟩
  have ordinary : ∀ {pos stmt how q}, Sited ctx pos stmt → WriteSyntax ctx pos stmt how q →
      WroteAt c ms g ctx pos u m z b how q →
      OrdinaryRun c view typeOf rootTy listed ms j d u m z st cells g k b := by
    intro pos stmt how q sited syntax_ wrote
    obtain ⟨foreign, selected⟩ := R.selects t n s x a far d u m z v b last hit shortest pos stmt how q sited syntax_ wrote
    obtain ⟨⟨earlier, later, positions⟩, lookup⟩ := sited
    exact ⟨ctx, pos, earlier, later, stmt, how, q, member, positions, lookup, syntax_, wrote, foreign, selected⟩
  cases L.produced run end_ F w with
  | @own pos made =>
    cases R.own pos u m z v b w made with
    | written sited syntax_ form =>
      refine .inr (ordinary sited syntax_ (Or.inl ?_))
      rcases form with rfl | ⟨rfl, kind, listed_⟩
      · exact made
      · exact ⟨kind, listed_⟩
    | @declared home stmt name w' sited declares delivers place strand at_ has ends =>
      obtain ⟨plain, vacant, typed, selects⟩ := R.definitions home stmt name sited declares
      subst strand
      refine .inl ⟨by rw [place]; rfl, ⟨w', at_, has, ends.completes run w.before w.made⟩, ?_, by rw [place]; exact vacant⟩
      obtain ⟨⟨earlier, later, positions⟩, lookup⟩ := sited
      have installed : InstalledAt c ms g ctx home u m z b := by
        rcases delivers with rfl | ⟨x', eq⟩
        · exact .inl made
        · exact .inr ⟨pos, x', eq, made⟩
      exact ⟨ctx, home, stmt, name, earlier, later, positions, lookup, declares, installed, member, place,
        by rw [place]; exact plain,
        typed t ty far.after far.before (by rw [← place, ← root]; exact read), selects⟩
  | inside made =>
    obtain ⟨stmt, how, q, sited, syntax_, form⟩ := R.calls _ _ u m z v b w made
    refine .inr (ordinary sited syntax_ (Or.inl ?_))
    rcases form with rfl | ⟨param, rfl, through⟩
    · exact ⟨_, made⟩
    · exact Or.inl ⟨_, made, through⟩
  | host issued late mem place =>
    obtain ⟨stmt, param, q, sited, syntax_⟩ :=
      R.hosts _ _ _ _ _ _ _ _ _ _ _ _ issued (List.ne_nil_of_mem mem)
    exact .inr (ordinary sited syntax_
      (Or.inl (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, issued, late, mem, place⟩)))
  | @reduced X ids now next' part look owes mode joined mem place =>
    obtain ⟨i, start, x', f, rest, evs, entries, cells', site, h, lt, issued, here, fn, waits, each⟩ := joined
    obtain ⟨cell, found⟩ := each part mem
    obtain ⟨pos, stmt, how, r, inside, sited, syntax_, form, target⟩ :=
      R.accumulations start i z x' f rest evs _ site h part.index cell issued here fn found
    exact .inr (ordinary sited syntax_ (Or.inr ⟨r, cell.root, form, rfl, target,
      ⟨⟨i, start, x', X, f, rest, evs, entries, cells', now, next', ids, site, h, part, cell, lt, issued, here, fn,
        inside, waits, look, owes, mode, mem, place, found, rfl⟩⟩⟩))

/-- What the readers of declarations and of source statements supply on one
execution.

* `words`: the origin of a one-word cell a program write uses.
* `roots`: the root is one the declaration reader calls external at the
  write, and the activation of a binding stood at the launch (#2448, and
  #2118 after a taken launch).
* `statements`: the frames of each launched member (`MemberFrames`) and the
  source of its statements (`StatementReadings`).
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
  statements : ∀ j st g xs cs pc y k, MemberLaunch c env ms p j st g xs cs pc y k → ¬ Race (ms j).trace →
    ∀ entry, xs[k.index]? = some entry → ∃ ctx : MemberCtx,
      (view.views g.point).member k.index = ctx.view ∧ MemberFrames c ms g ctx.f.name p j y ∧
      StatementReadings c env view typeOf rootTy listed ms p j st g cs entry.1 y k ctx
  copies : Nonempty (CopyReadings c env ms p view rootTy declared typeOf listed)

#print axioms OrdinaryRun.source
#print axioms StatementReadings.source

end Kernel.CallProof
