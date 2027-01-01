module

public import Whitefoot.AtomTold
public import Whitefoot.OperandNames
public import Whitefoot.StatementTells
public import Whitefoot.OperandForms
public import Whitefoot.ConcurrencyProof.MemberAccumulates

/-!
# A statement's accesses at the chosen launch (PAR-1, PAR-2)

`ToldBy` says which entry of a list tells an access of a statement's row.
`told_at_launch` concludes that the entry covers the place accessed, where the
launch's reading has the member's values (`values`) and each place begins as it
stood at the launch (`StartHeld`). An entry of an accumulated cell stands for the
whole cell. A row selects a place before it consumes or writes, or after it has
consumed: what a reference or an offset holds is the same in the store that the
row started with (`Later`).
-/

@[expose] public section


namespace Kernel.RowRuns

open PlaceWalk

/-! ## The stores of a row that has consumed values -/

/-- A held value with no part: a reference or a number. -/
def Scalar : Held → Prop
  | .owned (.int ..) => True
  | .owned _ => False
  | _ => True

/-- The references and numbers that the store `t` holds were there in `u`. -/
def Later (u t : Store) : Prop := ∀ r h, Scalar h → t.root? r = some h → u.root? r = some h

theorem Later.refl (u : Store) : Later u u := fun _ _ _ got => got

theorem set_parts {v v' : Owned} {path : Path} {w : Option Owned} (is : v.setAt path w = some v') :
    ¬ Scalar (.owned v') := by
  cases v' with
  | int b g n =>
    exfalso
    have keyed : ∀ (s : Sparse) (i : Nat) (w : Option Owned), s.set? i w ≠ some (.int b g n) := by
      intro s i w is
      obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.mp (show (Sparse.pack s.numbers i w).map _ = _ from is)
      cases no
    have agg : ∀ (h : Bool) (t : Nat) (o : Option Parts), o.map (Owned.agg h t) ≠ some (.int b g n) := by
      intro h t o is
      obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.mp is
      cases no
    unfold Owned.setAt at is
    repeat' split at is
    all_goals first
      | cases is
      | exact agg _ _ _ is
      | exact keyed _ _ _ is
  | _ => exact fun no => no

/-- A consumption leaves no reference or number that was not there. -/
theorem Later.consume {u s t : Store} {d : Place} (h : Later u s) (put : s.put d none = some t) : Later u t := by
  intro r w scalar got
  have at_ : ∀ z : Option Held, (∀ w, z = some w → ¬ Scalar w) → t = s.setRoot d.root z → s.root? r = some w := by
    intro z none_ is
    subst is
    by_cases same : r = d.root
    · subst same
      rw [Store.root?_setRoot_self] at got
      exact (none_ w got scalar).elim
    · rwa [Store.root?_setRoot_other _ _ same] at got
  refine h r w scalar ?_
  unfold Store.put at put
  split at put
  · exact at_ none (fun _ no => by cases no) (Option.some.inj put).symm
  · split at put
    · obtain ⟨v, is, eq⟩ := Option.map_eq_some_iff.mp put
      refine at_ (some (.owned v)) (fun w eq => ?_) eq.symm
      cases eq
      exact set_parts is
    · rename_i no
      cases no
    · cases put

theorem get_whole {s : Store} {p : Place} (whole : p.path = []) : s.get? p = s.root? p.root := by
  unfold Store.get?
  rw [whole]

/-! ## A place selected from a later store -/

section Earlier

variable {get get' : Place → Option Held} {c : FnReads} {p : SPos} {act : ActId} {t : Tree}
  {target : Option TargetPlace} {r : ResolvedPlace} {d : Place}

theorem begins_earlier (same : ∀ b h, Scalar h → get (Place.binding act b) = some h → get' (Place.binding act b) = some h)
    {start : ResolvedPlace} {y : Sel} {first : List Place} (begins : Begins get c p act t target start y first) :
    Begins get' c p act t target start y first := by
  cases begins with
  | direct b ty no found => exact .direct b ty no found
  | referent b q ty h y by_ is got held =>
    refine .referent b q ty h y by_ is (same b h ?_ got) held
    cases h with
    | owned v => exact held.elim
    | ref => trivial
    | range => trivial

theorem valued_earlier (same : ∀ b h, Scalar h → get (Place.binding act b) = some h → get' (Place.binding act b) = some h)
    {o : SiteOffset} {k : Nat} (valued : Valued get act o k) : Valued get' act o k := by
  cases o with
  | value b here =>
    obtain ⟨z, got, is⟩ := valued
    exact ⟨z, same b _ trivial got, is⟩
  | _ => exact valued

/-- The place is selected from the earlier store too. -/
def Selected.earlier (S : Selected get c p act t target r d)
    (same : ∀ b h, Scalar h → get (Place.binding act b) = some h → get' (Place.binding act b) = some h) :
    Selected get' c p act t target r d where
  start := S.start
  from_ := S.from_
  first := S.first
  added := S.added
  os := S.os
  ks := S.ks
  ds := S.ds
  begins := begins_earlier same S.begins
  adds := S.adds
  count := S.count
  values := fun i o n at_ num => valued_earlier same (S.values i o n at_ num)
  walk := S.walk

end Earlier

/-! ## The entries of a statement as its view has them -/

/-- The view has the entry, perhaps with another use of the same cell that still
writes where the entry does. -/
def Retold (L T : List (FootAccess SitePlace)) : Prop :=
  ∀ u ∈ L, ∃ u' ∈ T, u'.place = u.place ∧ u'.own = u.own ∧ (u.use.writes = true → u'.use.writes = true) ∧
    u'.use.cell? = u.use.cell?

theorem tell_same (y : MemberCtx.Accumulation) (a : FootAccess SitePlace) :
    (y.tell a).place = a.place ∧ (y.tell a).own = a.own ∧ (a.use.writes = true → (y.tell a).use.writes = true) ∧
      (y.tell a).use.cell? = a.use.cell? := by
  refine ⟨(CellsTold.tell_kept y a).2, ?_, ?_, (CellsTold.tell_kept y a).1⟩
  · unfold MemberCtx.Accumulation.tell
    repeat' split
    all_goals rfl
  · intro writes
    unfold MemberCtx.Accumulation.tell
    repeat' split
    all_goals first
      | exact writes
      | rfl
      | (rename_i use _ _
         rw [use] at writes
         cases writes)
      | (rename_i use _
         rw [use] at writes
         cases writes)

theorem retold_all (ys : List MemberCtx.Accumulation) : ∀ (xs : List (FootAccess SitePlace)) (u : FootAccess SitePlace),
    u ∈ xs → ∃ u' ∈ ys.foldl (fun l y => l.map y.tell) xs, u'.place = u.place ∧ u'.own = u.own ∧
      (u.use.writes = true → u'.use.writes = true) ∧ u'.use.cell? = u.use.cell? := by
  induction ys with
  | nil => exact fun _ u h => ⟨u, h, rfl, rfl, id, rfl⟩
  | cons y ys ih =>
    intro xs u h
    have one := tell_same y u
    obtain ⟨u', at_, place, own, writes, cell⟩ := ih _ (y.tell u) (List.mem_map_of_mem h)
    exact ⟨u', at_, place.trans one.1, own.trans one.2.1, writes ∘ one.2.2.1, cell.trans one.2.2.2⟩

/-- What the footprint lists of a statement is among what the reading tells of it. -/
theorem statement_retold {x : MemberCtx} {p : SPos} {s : Tree} (stmt : x.stmt? p = some s) :
    Retold (x.plainAccesses p s) (x.statementAccesses p) := by
  intro u mem
  unfold MemberCtx.statementAccesses
  rw [stmt]
  obtain ⟨u', at_, same⟩ := retold_all (x.accumulates p s) _ u mem
  exact ⟨u', List.mem_append_left _ at_, same⟩

/-- Away from a launch, the list also retains the initializer's write
that a delivery performs. -/
theorem tells_retold {c : SiteCode} {x : MemberCtx} {q : SourcePt} {s : Tree}
    (stmt : x.stmt? q.pos = some s) (ordinary : c.launching? q = none)
    (inside : (x.member.positions x.f).contains q.pos = true) :
    Retold (x.plainAccesses q.pos s ++ x.delivers q.pos) (c.tells x q) := by
  unfold SiteCode.tells
  rw [ordinary]
  simp only [inside, ite_true]
  intro u mem
  rcases List.mem_append.mp mem with plain | delivery
  · obtain ⟨v, found, same⟩ := statement_retold stmt u plain
    exact ⟨v, List.mem_append_left _ found, same⟩
  · exact ⟨u, List.mem_append_right _ delivery, rfl, rfl, id, rfl⟩

/-! ## The cover -/

section Launch

variable {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger} {m₀ n : Machine SourcePt}
  {f g : Frame SourcePt} {x : MemberCtx} {q : SourcePt} {st : Strand SourcePt}
  {now : String → Option TargetPlace} {i : Nat} {own : Root → Prop} {O : Place → Prop}
  {values : Machine SourcePt → Frame SourcePt → Nat → SitePlace → Valuation → Prop}
  {saved : SitePlace → Nat → SiteOffset → Nat → Prop} {L T : List (FootAccess SitePlace)} {act : ActId}

/-- An entry with no step stands for its whole binding, in the activation the
launch finds it in. -/
theorem whole_denotes {u : FootAccess SitePlace} {q' : SitePlace} {b : String} {v : Valuation}
    (mem : u ∈ ((c.code.launchView f.point).member i).accesses) (external : u.own = false) (place : u.place = some q')
    (is : q'.toTargetPlace = { place := ⟨.binding b, []⟩ }) (value : values m₀ f i q' v) :
    launchDenotes (readingWith c env history values) m₀ f i q' (Place.binding (ReferenceSelection.owner f b) b) := by
  obtain ⟨t, fn, path, depth, here, mayHold, withheld⟩ := q'
  cases (is : t = _)
  refine selected_denotes (v := v) mem external place value ⟨rfl, rfl⟩ ?_
  exact path_selected (src := c.code.base.source) (x := .one (Place.binding (ReferenceSelection.owner f b) b))
    (y := .one (Place.binding (ReferenceSelection.owner f b) b)) (ds := []) rfl (.localRoot b) (.nil _)
    (fun _ no => by cases no) (fun _ no => by cases no)

/-- What the launch and the member's run so far owe of the entries of the
statement that frame `g` runs. `visit` gives the member's values at the launch,
`names` the activation of each name that the launching frame also has, and
`start` what each place begins with. -/
structure EntriesHeld (c : Started SiteCode) (env : Env) (history : Machine SourcePt → Ledger) (m₀ n : Machine SourcePt)
    (f g : Frame SourcePt) (x : MemberCtx) (q : SourcePt) (st : Strand SourcePt) (i : Nat) (own : Root → Prop)
    (values : Machine SourcePt → Frame SourcePt → Nat → SitePlace → Valuation → Prop)
    (saved : SitePlace → Nat → SiteOffset → Nat → Prop) (T : List (FootAccess SitePlace)) (g' : Root → Root) : Prop where
  at_ : g.point = q
  ordinary : ∀ a, q.caller ≠ some (.call a)
  viewed : ∀ u ∈ T, u ∈ ((c.code.launchView f.point).member i).accesses
  visit : ∀ u ∈ T, ∀ q' v, u.place = some q' → FixedBefore c env history m₀ f q' v →
    ReadHere n g q' v (saved q') → values m₀ f i q' v
  names : ∀ b, ¬ own (g' (.binding g.act b)) → g' (.binding g.act b) = .binding (ReferenceSelection.owner f b) b
  inner : ∀ b, x.inner.contains b = true → own (g' (.binding g.act b))
  flat : ∀ b, (st.reached (IndependentOperand.home q g.act (Place.binding g.act b))).path = []
  /-- A place under a binding of the member's is the member's own. -/
  external : ∀ t target r d, Nonempty (Selected (seenBy st n.store q g.act) x.toFnReads q.pos g.act t target r d) →
    (x.access q.pos .read r).own = true → own (d.renamed g').root
  /-- A place of an accumulated cell lies in the cell. -/
  cell : ∀ t target r d, Nonempty (Selected (seenBy st n.store q g.act) x.toFnReads q.pos g.act t target r d) →
    (x.cellOf r).isSome = true → ∃ b, r.place.root = .binding b ∧
      (d.renamed g').root = .binding (ReferenceSelection.owner f b) b
  shared : ∀ t target r d, Nonempty (Selected (seenBy st n.store q g.act) x.toFnReads q.pos g.act t target r d) →
    ∀ b, SiteOffset.value b q.pos ∈ r.offsets → st.reached (memberBinding g b) = memberBinding g b
  start : ∀ t target r d (S : Selected (seenBy st n.store q g.act) x.toFnReads q.pos g.act t target r d) entry,
    x.readFrom q.pos t target entry = some r → x.cellOf r = none → ¬ own (d.renamed g').root →
    ∃ v, StartHeld c env history m₀ f values saved g' S v

/-- **The entry that tells an access of the row covers it at the launch.** -/
theorem told_at_launch {g' : Root → Root} (H : EntriesHeld c env history m₀ n f g x q st i own values saved T g')
    (retold : Retold L T) {a : Act}
    (told : ToldBy (Later n.store) (fun d => st.reached (IndependentOperand.home q g.act d)) O x q.pos g.act now L a) :
    O a.place ∨ own (a.place.renamed g').root ∨ ∃ u ∈ T, u.own = false ∧ (a.writes = true → u.use.writes = true) ∧
      (u.place = none ∨ ∃ q' z, u.place = some q' ∧
        launchDenotes (readingWith c env history values) m₀ f i q' z ∧ z.covers (a.place.renamed g') = true) := by
  refine (Classical.em (O a.place)).imp id fun foreign => (Classical.em (own (a.place.renamed g').root)).imp id fun outside => ?_
  have root : ∀ b, a.place = Place.binding g.act b → a.place.renamed g' =
      Place.binding (ReferenceSelection.owner f b) b := by
    intro b is
    rw [is] at outside ⊢
    show (⟨g' (.binding g.act b), []⟩ : Place) = _
    rw [H.names b outside]
    rfl
  -- A binding that is listed whole, at whatever statement.
  have binding : ∀ (b : String) (u : FootAccess SitePlace) (p : SPos) (ty : Option MT), u ∈ L →
      a.place = Place.binding g.act b → (a.writes = true → u.use.writes = true) → u.own = x.inner.contains b →
      u.place = some (x.name p { place := ⟨.binding b, []⟩, ty := ty }) →
      ∃ u ∈ T, u.own = false ∧ (a.writes = true → u.use.writes = true) ∧
        (u.place = none ∨ ∃ q' z, u.place = some q' ∧
          launchDenotes (readingWith c env history values) m₀ f i q' z ∧ z.covers (a.place.renamed g') = true) := by
    intro b u p ty mem is kind own_ place
    obtain ⟨u', mem', place', own', writes, _⟩ := retold u mem
    have external : u'.own = false := by
      rw [own', own_]
      cases mine : x.inner.contains b with
      | false => rfl
      | true => exact (outside (by rw [is]; exact H.inner b mine)).elim
    refine ⟨u', mem', external, writes ∘ kind,
      .inr ⟨_, Place.binding (ReferenceSelection.owner f b) b, place'.trans place, ?_, ?_⟩⟩
    · refine whole_denotes (b := b) (v := fun _ => 0) (H.viewed _ mem') external (place'.trans place) rfl
        (H.visit _ mem' _ _ (place'.trans place) ?_ ?_)
      · intro _ _ no
        simp [MemberCtx.name] at no
      · intro _ _ no
        simp [MemberCtx.name] at no
    · rw [root b is]
      exact ov_covers_refl _
  -- What an entry of a whole binding tells, be it of a cell or not.
  have listed : ∀ (b : String) (use : Use) (p : SPos), x.access p use (whole x.toFnReads b) ∈ L →
      a.place = Place.binding g.act b → (a.writes = true → (x.access p use (whole x.toFnReads b)).use.writes = true) →
      ∃ u ∈ T, u.own = false ∧ (a.writes = true → u.use.writes = true) ∧
        (u.place = none ∨ ∃ q' z, u.place = some q' ∧
          launchDenotes (readingWith c env history values) m₀ f i q' z ∧ z.covers (a.place.renamed g') = true) := by
    intro b use p mem is kind
    refine binding b _ p (x.tys.lookup b) mem is kind rfl ?_
    unfold MemberCtx.access whole
    dsimp only
    split <;> rfl
  have kept : ∀ (p : SPos) (use : Use) (r : ResolvedPlace), use.writes = true → (x.access p use r).use.writes = true := by
    intro p use r writes
    unfold MemberCtx.access
    cases x.cellOf r with
    | none => exact writes
    | some j =>
      change (MemberCtx.otherUse j use).writes = true
      unfold MemberCtx.otherUse
      rw [ite_eq_left writes]
      rfl
  cases told with
  | own is => exact (foreign is).elim
  | any u mem no out kind =>
    obtain ⟨u', mem', place, own', writes, _⟩ := retold u mem
    exact ⟨u', mem', own'.trans out, writes ∘ kind, .inl (place.trans no)⟩
  | binding b _ _ use kind mem is => exact listed b use q.pos mem is fun w => kept _ _ _ (kind w)
  | declared b p mem is =>
    refine binding b _ p (x.tys.lookup b) mem is (fun _ => kept p .write (whole x.toFnReads b) rfl) rfl ?_
    unfold MemberCtx.access whole
    dsimp only
    split <;> rfl
  | selected t target r entry use kind _ read from_ earlier selected mem =>
    obtain ⟨S₀⟩ := selected
    have S : Selected (seenBy st n.store q g.act) x.toFnReads q.pos g.act t target r a.place := by
      refine Selected.earlier S₀ fun b h scalar got => ?_
      rw [get_whole (H.flat b)] at got
      unfold seenBy
      rw [get_whole (H.flat b)]
      exact earlier _ _ scalar got
    obtain ⟨u', mem', place, own', writes, _⟩ := retold _ mem
    have external : u'.own = false := by
      rw [own']
      cases mine : (x.access q.pos use r).own with
      | false => rfl
      | true => exact (outside (H.external t target r _ ⟨S⟩ mine)).elim
    refine ⟨u', mem', external, fun w => writes (kept _ _ _ (kind w)), .inr ?_⟩
    cases clean : x.cellOf r with
    | none =>
      have name : u'.place = some (x.name q.pos r) := by
        rw [place]
        simp [MemberCtx.access, clean]
      obtain ⟨v, K⟩ := H.start t target r _ S entry read clean outside
      refine ⟨_, _, name, ?_, ov_covers_refl _⟩
      exact selected_denotes (H.viewed _ mem') external name
        (H.visit _ mem' _ _ name (S.fixed read K.fixed)
          (S.reads read H.at_ H.ordinary (H.shared t target r _ ⟨S⟩) K.saved))
        K.stands (S.at_launch g' K.origin (extended_numbers _ _ _) K.reads K.plain)
    | some j =>
      obtain ⟨b, base, under⟩ := H.cell t target r _ ⟨S⟩ (by rw [clean]; rfl)
      have name : u'.place = some (x.name q.pos
          { r with place := ⟨r.place.root, []⟩, offsets := [], current := none }) := by
        rw [place]
        simp [MemberCtx.access, clean]
      refine ⟨_, Place.binding (ReferenceSelection.owner f b) b, name, ?_, ?_⟩
      · refine whole_denotes (v := fun _ => 0) (H.viewed _ mem') external name (by simp [MemberCtx.name, base])
          (H.visit _ mem' _ _ name ?_ ?_)
        · intro _ _ no
          simp [MemberCtx.name] at no
        · intro _ _ no
          simp [MemberCtx.name] at no
      · simp [Place.covers, Place.binding, under]

/-- Marking changes the disposition of an assignment's old value. Its
operands, places and call targets are still those of the source. -/
theorem StmtTells.marked {code : SiteCode} {Q : Type} {I : Store → Prop} {N : Place → Place}
    {V : Held → Held} {P : Act → Prop} {body : List Tree} {caller : String} {pos : SPos}
    {sc : List (String × String)} {fuel : Nat} {s : Tree}
    (h : StmtTells Q I N V P code.base.params code.base.source act body caller pos sc fuel s) :
    StmtTells Q I N V P code.marking.base.params code.base.source act body caller pos sc fuel s := by
  have atom : ∀ a, AtomTells Q I N V P code.base.params code.base.source act sc fuel a →
      AtomTells Q I N V P code.marking.base.params code.base.source act sc fuel a := by
    intro a told k u rest
    rw [(RowProgress.marked (Q := Q) code act sc fuel).1]
    exact told k u rest
  have place : ∀ w t, PlaceTells Q I N V P code.base.params code.base.source act sc fuel w t →
      PlaceTells Q I N V P code.marking.base.params code.base.source act sc fuel w t := by
    intro w t told k u rest
    rw [(RowProgress.marked (Q := Q) code act sc fuel).2.2.1]
    exact told k u rest
  have expr : ∀ e, ExprTells Q I N V P code.base.params code.base.source act sc fuel e →
      ExprTells Q I N V P code.marking.base.params code.base.source act sc fuel e := by
    intro e told
    refine ⟨?_, fun a mem => atom a (told.args a mem), told.object⟩
    intro k u rest
    rw [RowProgress.markedExpr]
    exact told.value k u rest
  refine { keep := h.keep
           own := h.own
           exprs := fun e hit => expr _ (h.exprs e hit)
           through := ?_
           target := fun set t hit => place _ _ (h.target set t hit)
           update := fun set u hit => place _ _ (h.update set u hit)
           external := fun set u hit => place _ _ (h.external set u hit)
           parts := fun let_ form t hit => place _ _ (h.parts let_ form t hit)
           bounds := fun for_ b hit a mem => atom _ (h.bounds for_ b hit a mem)
           handles := fun atomic t mem => place _ _ (h.handles atomic t mem) }
  intro e t dispatched is
  have told := h.through e t dispatched is
  have same : measured? code.marking.base.params code.base.source t = measured? code.base.params code.base.source t := rfl
  rw [same]
  split at told <;> rename_i test
  · rw [ite_eq_left test]
    exact expr _ told
  · rw [ite_eq_right test]
    exact place _ _ told

theorem context_params {code : SiteCode} {y : StrandId} (ctx : code.ctxOf? n y = some x) :
    x.prm = code.base.params ∧ x.src = code.base.source := by
  have fromSite : ∀ fn region, code.memberCtx? fn region = some x →
      x.prm = code.base.params ∧ x.src = code.base.source := by
    intro fn region read
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ctx_site read
    exact ⟨rfl, rfl⟩
  unfold SiteCode.ctxOf? at ctx
  obtain ⟨f, _, read⟩ := Option.bind_eq_some_iff.mp ctx
  split at read <;> exact fromSite _ _ read

theorem point_info {pi : PosInfo} (info : posInfo x.f q.pos = some pi) :
    x.stmt? q.pos = some pi.stmt ∧ pi.scope = scopeAt x.f q.pos := by
  unfold posInfo at info
  obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.mp info
  unfold MemberCtx.stmt?
  rw [at_]
  exact ⟨rfl, rfl⟩

/-- A completed statement row supplies the actual list of accesses, including
consumptions. The store used to select each place can be later than the
initial one. The access is compared at its original cell, leaving the
physical access in the trace unchanged. -/
theorem statement_at_launch {y : StrandId} {Q : Type} {mk : SourcePt → List Passed → Q} {info : PosLookup}
    {pi : PosInfo} {V : Held → Held} {g' : Root → Root} {acts : List Act} {ctl : Control Q} {out : Store}
    (H : EntriesHeld c env history m₀ n f g x q st i own values saved (c.code.tells x q) g')
    (ctx : c.code.ctxOf? n y = some x) (ordinary : c.code.launching? q = none)
    (inside : (x.member.positions x.f).contains q.pos = true)
    (infoAt : posInfo x.f q.pos = some pi)
    (formed : StatementFormed x q.pos pi.fuel pi.stmt)
    (more : StatementGiven Q (Later n.store) (fun d => st.reached (IndependentOperand.home q g.act d)) O V
      x q.pos g.act now (x.plainAccesses q.pos pi.stmt ++ x.delivers q.pos) pi.fuel q.fn pi.stmt)
    (run : Runs (fun d => st.reached (IndependentOperand.home q g.act d)) V
      (stmtRow mk c.code.marking.base.params c.code.base.source info { q with caller := none } g.act x.f pi) n.store acts (.finish ctl) out)
    (a : Act) (mem : a ∈ acts) (e : Access) (mode : e.writes = a.writes)
    (original : n.standsFor e.place = a.place.renamed g') :
    O a.place ∨ own (n.standsFor e.place).root ∨
      ∃ u ∈ c.code.tells x q, u.Covers (launchDenotes (readingWith c env history values) m₀ f) i (n.asCell e) := by
  have ⟨stmt, scope⟩ := point_info infoAt
  have ⟨params, src⟩ := context_params ctx
  have retold := tells_retold stmt ordinary inside
  have all : ListsAll x q.pos true (x.plainAccesses q.pos pi.stmt ++ x.delivers q.pos) pi.stmt :=
    .inr ⟨(pi.stmt.tokens.length + 1) * 128, fun _ h => List.mem_append_left _ h⟩
  have tells := stmt_tells formed more all
  rw [← scope, params, src] at tells
  have follows := StmtTells.row (mk := mk) (info := info) (pt := { q with caller := none }) (pi := pi) (f := x.f)
    (s := n.store) (tells.marked (code := c.code)) formed.kind
  rcases told_at_launch H retold (follows.all (Later.refl _) run a mem) with local_ | mine |
    ⟨u, entry, external, writes, place⟩
  · exact .inl local_
  · exact .inr (.inl (by rw [original]; exact mine))
  · refine .inr (.inr ⟨u, entry, external, fun w => writes (mode.symm.trans w), ?_⟩)
    rcases place with no | ⟨p, z, named, denotes, covers⟩
    · exact .inl no
    · refine .inr (.inl ⟨p, z, named, denotes, ?_⟩)
      change z.covers (n.standsFor e.place) = true
      rwa [original]

/-- A row names no copy even when it uses temporaries. Each read gets a
plain value from the store left by the preceding accesses. -/
theorem Runs.outside {Q : Type} {N : Place → Place} {row next : Row Q} {s t : Store} {acts : List Act}
    (run : Runs N id row s acts next t) (plain : RowPlain row) (store : StorePlain s) :
    ∀ a ∈ acts, a.place.outsideCopies = true := by
  induction run with
  | refl => simp
  | read got _ ih =>
    cases plain with
    | read first rest =>
      exact List.forall_mem_cons.mpr ⟨first, ih (rest _ (store.get got)) store⟩
  | consume got put _ ih =>
    cases plain with
    | consume first rest =>
      exact List.forall_mem_cons.mpr ⟨first, ih (rest _ (store.get got))
        (store.put put fun _ no => by cases no)⟩
  | write put _ ih =>
    cases plain with
    | write first value _ rest =>
      exact List.forall_mem_cons.mpr ⟨first, ih rest (store.put put fun _ eq => by cases eq; exact value)⟩
  | claim got put _ ih =>
    cases plain with
    | claim first update rest =>
      have old := store.get got
      refine List.forall_mem_cons.mpr ⟨first, ih (rest _ old) ?_⟩
      split at put
      · cases put
        exact store
      · rename_i changed
        exact store.put put fun _ eq => by cases eq; exact update _ _ old changed

/-- Recover an occurrence at the same index in the unrenamed row. Even
equal accesses can have different stores. The physical place includes
the redirect of the strand that actually ran the row. -/
theorem member_occurrence {w : MemberAt} {row : Row SourcePt} {s out : Store}
    {events : List RowEvent} {ctl : Control SourcePt} {j : Nat} {e : Access}
    (plain : RowPlain (w.row act row)) (store : StorePlain s)
    (ran : execRow st.reach (w.row act row) s [] = .ok out events ctl)
    (at_ : (RowEvent.accesses events)[j]? = some e) :
    ∃ acts d a, Runs (fun p => st.reached (w.place act p)) (w.held act) row s acts (.finish d) out ∧
      acts[j]? = some a ∧ e.writes = a.writes ∧ e.place = st.reached (w.place act a.place) ∧
      (w.place act a.place).outsideCopies = true := by
  obtain ⟨l, run, recorded_eq⟩ := exec_runs ran
  obtain ⟨acts, d, source, _, same⟩ := run.member
  have eq : recorded events = acts.map (Act.seen fun p => st.reached (w.place act p)) :=
    recorded_eq.trans (same st.reached)
  have hit := congrArg (fun xs => xs[j]?) eq
  dsimp only [recorded] at hit
  rw [List.getElem?_map, at_, List.getElem?_map] at hit
  cases found : acts[j]? with
  | none => rw [found] at hit; cases hit
  | some a =>
    rw [found] at hit
    obtain ⟨mode, physical⟩ := Prod.mk.inj (Option.some.inj hit)
    refine ⟨acts, d, a, source, found, mode, physical, ?_⟩
    have before := congrArg (fun xs => xs[j]?) (same id)
    rw [List.getElem?_map, List.getElem?_map, found] at before
    cases seen : l[j]? with
    | none => rw [seen] at before; cases before
    | some b =>
      rw [seen] at before
      have is : b.place = w.place act a.place := (Prod.mk.inj (Option.some.inj before)).2
      rw [← is]
      exact run.outside plain store b (List.mem_of_getElem? seen)

/-- Apply statement coverage to an indexed event of the member's execution.
Keep both the physical access and the original cell of that occurrence. -/
theorem member_statement_at_launch {y : StrandId} {w : MemberAt} {pi : PosInfo}
    {events : List RowEvent} {ctl : Control SourcePt} {out : Store} {j : Nat} {e : Access}
    (H : EntriesHeld c env history m₀ n f g x q st i own values saved (c.code.tells x q) (PlaceWalk.operandNames q g.act))
    (caller : q.caller = some (.member w))
    (reach : Reaches c env (Machine.start c) n) (mem : st ∈ n.strands)
    (names : ReaderNames c.code.base.params c.code.base.source) (store : StorePlain n.store)
    (member : c.code.hasMember w = true) (first : q.phase = 0)
    (fn : c.code.base.source.fn? q.fn = some x.f)
    (stays : (pi.stmt.prod == "return_stmt") = false) (unmoved : partMove? pi.scope pi.stmt = none)
    (ctx : c.code.ctxOf? n y = some x) (ordinary : c.code.launching? q = none)
    (inside : (x.member.positions x.f).contains q.pos = true)
    (infoAt : posInfo x.f q.pos = some pi)
    (formed : StatementFormed x q.pos pi.fuel pi.stmt)
    (more : StatementGiven SourcePt (Later n.store) (fun d => st.reached (IndependentOperand.home q g.act d))
      (fun p => own (w.place g.act p).root) (w.held g.act) x q.pos g.act now
      (x.plainAccesses q.pos pi.stmt ++ x.delivers q.pos) pi.fuel q.fn pi.stmt)
    (ran : execRow st.reach (Code.rowAt c.code q g.act) n.store [] = .ok out events ctl)
    (at_ : (RowEvent.accesses events)[j]? = some e) :
    ∃ acts d a, Runs (fun p => st.reached (w.place g.act p)) (w.held g.act)
      (stmtRow (fun p _ => p) c.code.marking.base.params c.code.base.source posInfo { q with caller := none } g.act x.f pi)
      n.store acts (.finish d) out ∧ acts[j]? = some a ∧
      e.writes = a.writes ∧ e.place = st.reached (w.place g.act a.place) ∧
      n.standsFor e.place = w.place g.act a.place ∧
      (own (n.standsFor e.place).root ∨
        ∃ u ∈ c.code.tells x q, u.Covers (launchDenotes (readingWith c env history values) m₀ f) i (n.asCell e)) := by
  have site : c.code.siteAt q = none := by
    unfold SiteCode.launching? at ordinary
    cases h : c.code.siteAt q with
    | none => rfl
    | some σ => rw [h] at ordinary; cases ordinary
  have row := Varied.member_row (act := g.act) site caller member first fn infoAt stays unmoved
  have plain := SiteCode.rowAt_plain (c := c.code) names q g.act
  rw [row] at plain ran
  obtain ⟨acts, d, a, run, hit, mode, physical, outside⟩ := member_occurrence plain store ran at_
  have original : n.standsFor e.place = w.place g.act a.place := by
    rw [physical]
    exact stands_for_kept reach mem outside
  have renamed := operand_renamed q g.act a.place
  simp only [IndependentOperand.home, caller] at renamed
  refine ⟨acts, d, a, run, hit, mode, physical, original, ?_⟩
  have covered := statement_at_launch (mk := fun p _ => p) (info := posInfo)
    (acts := acts) (ctl := d) (out := out) H ctx ordinary inside infoAt formed more
    (by simp only [IndependentOperand.home, caller]; exact run)
    a (List.mem_of_getElem? hit) e mode (original.trans renamed)
  exact covered.elim (fun mine => .inl (by rw [original]; exact mine)) id

/-- At phase zero a cell entry is usable at the member's own row. The
separation of private roots and the read-only rule for immutable storage
are independent of the entry's coverage. -/
theorem covered_first {y s : StrandId} {k : MemberKey} {den : Denotes SitePlace} {e : Access}
    (ctx : c.code.ctxOf? n y = some x) (row : n.ownRow? y s = some q)
    (ordinary : c.code.launching? q = none) (first : q.phase = 0)
    (chosen : den k.origin k.site = launchDenotes (readingWith c env history values) m₀ f)
    (apart : ¬ OwnRoot y (n.standsFor e.place).root →
      ∀ y' k', (y', k') ∈ n.members → k'.origin = k.origin → k'.site = k.site →
        ¬ OwnRoot y' (n.standsFor e.place).root)
    (immutable : (n.standsFor e.place).root.immutableB = true → e.writes = false)
    (covered : OwnRoot y (n.standsFor e.place).root ∨ ∃ u ∈ c.code.tells x q,
      u.Covers (launchDenotes (readingWith c env history values) m₀ f) k.index (n.asCell e)) :
    StatementAccessCovered c.code den n y s k (some q) e := by
  by_cases mine : OwnRoot y (n.standsFor e.place).root
  · exact .inl mine
  refine .inr ⟨apart mine, ?_⟩
  unfold ExternalAccess
  split
  · exact immutable (by assumption)
  obtain ⟨u, mem, cover⟩ := covered.resolve_left mine
  refine ⟨x, q, ctx, rfl, u, mem, .inr (.inr ⟨?_, ?_⟩), ?_⟩
  · simp [Machine.atStatement, row]
  · simp [SiteCode.touches, ordinary, first]
  · rwa [chosen]

end Launch

#print axioms Later.consume
#print axioms statement_retold
#print axioms told_at_launch
#print axioms statement_at_launch
#print axioms member_occurrence
#print axioms member_statement_at_launch
#print axioms covered_first

end Kernel.RowRuns
