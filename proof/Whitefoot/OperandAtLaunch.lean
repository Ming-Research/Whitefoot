module

public import Whitefoot.ReadAtLaunch
public import Whitefoot.CellStatements
public import Whitefoot.OwnProofs.Overlap

/-!
# The operand of an accumulating statement at the chosen launch (PAR-1, PAR-4)

`operand_reads` says which entries of the statement an evaluation of its operand
reads through. `operand_told_at_launch` concludes that each such entry covers the
place read, where the launch's reading has the member's values (`values`) and the
reference each place goes through is the one its resolved place begins with
(`StartHeld`). The facts about the references held at a launch and in a member's
run are of #2395, and a place that goes through no reference has it at once
(`StartHeld.direct`).
-/

@[expose] public section


namespace Kernel.PlaceWalk

open ReferenceSelection (Readable Ordinary homesOf names)

/-! ## The statement's entries in the view -/

/-- What the reading tells of a statement of a member is in the view of the site. -/
theorem statement_viewed {base : SourceCodeK} {pt : SourcePt} {s : SourceSite} {f : SourceFn} {m : SoloMember}
    {i : Nat} (here : (siteCodeOf base).siteAt pt = some s) (fn : base.source.fn? s.fn = some f)
    (at_ : s.solo[if s.form = .run then i else 0]? = some m) {p : SPos} {u : FootAccess SitePlace}
    (inside : p ∈ (SourceSite.ctx base.params base.source s f m).member.positions
      (SourceSite.ctx base.params base.source s f m).f)
    (told : u ∈ (SourceSite.ctx base.params base.source s f m).statementAccesses p) :
    u ∈ (((siteCodeOf base).launchView pt).member i).accesses := by
  obtain ⟨y, made, same⟩ := launchView_memberOf here fn at_
  rw [same, memberOf_view made]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, inside, told⟩)

/-! ## What a read begins with -/

section Start

variable {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger} {m₀ : Machine SourcePt}
  {f : Frame SourcePt} {x : MemberCtx} {get : Place → Option Held} {p : SPos} {act : ActId} {t : Tree}
  {target : Option TargetPlace} {r : ResolvedPlace} {d : Place}
  {values : Machine SourcePt → Frame SourcePt → Nat → SitePlace → Valuation → Prop}

theorem Begins.binding {start : ResolvedPlace} {y : Sel} {first : List Place}
    (begins : Begins get x.toFnReads p act t target start y first) (no : through? x.f p t = none) :
    ∃ b ty, start = { place := ⟨.binding b, []⟩, ty } ∧ y = .one (Place.binding act b) := by
  cases begins with
  | direct b ty => exact ⟨b, ty, rfl, rfl⟩
  | referent _ _ _ _ _ by_ => rw [no] at by_; cases by_

/-- The place read begins at the launch where its row found it, and its steps
stand there: `v` numbers the offsets the place begins with, each fixed before the
launch or when the member formed the reference (`saved`). -/
structure StartHeld (c : Started SiteCode) (env : Env) (history : Machine SourcePt → Ledger) (m₀ : Machine SourcePt)
    (f : Frame SourcePt) (values : Machine SourcePt → Frame SourcePt → Nat → SitePlace → Valuation → Prop)
    (saved : SitePlace → Nat → SiteOffset → Nat → Prop) (g' : Root → Root)
    (S : Selected get x.toFnReads p act t target r d) (v : Valuation) : Prop where
  fixed : ∀ j o, S.start.offsets[j]? = some o → (x.name p r).localOffset o = false →
    launchOffset (launchLedger c env m₀ f history) f.act o = some (v (.at j))
  saved : ∀ j o, S.start.offsets[j]? = some o → (x.name p r).localOffset o = true →
    saved (x.name p r) j o (v (.at j))
  origin : Origin c.code.base.source (launchLedger c env m₀ f history) m₀ f (x.name p r)
    (extended v S.start.offsets.length S.ks) S.start.toTargetPlace (ReferenceSelection.rename g' S.from_)
  stands : (readingWith c env history values).Stands m₀ f (extended v S.start.offsets.length S.ks)
    (x.name p r).loc.duringCall
  reads : Readable m₀.store (S.ds.map (Place.renamed g'))
  plain : Ordinary f (S.ds.map (Place.renamed g'))

/-- A place that goes through no reference begins at its binding. -/
theorem StartHeld.direct {saved : SitePlace → Nat → SiteOffset → Nat → Prop} {g' : Root → Root}
    (S : Selected get x.toFnReads p act t target r d) (v : Valuation) (no : through? x.f p t = none)
    (homes : ∀ b, r.place.root = .binding b → g' (.binding act b) = .binding (ReferenceSelection.owner f b) b)
    (stands : (readingWith c env history values).Stands m₀ f (extended v S.start.offsets.length S.ks)
      (x.name p r).loc.duringCall)
    (reads : Readable m₀.store (S.ds.map (Place.renamed g'))) (plain : Ordinary f (S.ds.map (Place.renamed g'))) :
    StartHeld c env history m₀ f values saved g' S v := by
  have none_ : S.start.offsets = [] := by
    obtain ⟨_, _, hs, _⟩ := S.begins.binding no
    rw [hs]
  refine ⟨fun j o hit => ?_, fun j o hit => ?_, ?_, stands, reads, plain⟩
  · rw [none_] at hit
    cases hit
  · rw [none_] at hit
    cases hit
  · obtain ⟨b, ty, hs, hf⟩ := S.begins.binding no
    have root : r.place.root = .binding b := by rw [S.adds.place, hs]; rfl
    have name : ReferenceSelection.rename g' (.one (Place.binding act b)) =
        .one (Place.binding (ReferenceSelection.owner f b) b) := by
      show Sel.one ⟨g' (.binding act b), []⟩ = _
      rw [homes b root]
      rfl
    rw [hs, hf, name]
    exact Origin.direct b

end Start

/-! ## The operand -/

section Operand

variable {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger} {m₀ n : Machine SourcePt}
  {f g : Frame SourcePt} {x : MemberCtx} {q : SourcePt} {st : Strand SourcePt} {t : Tree} {ks : List Tree}
  {now : String → Option TargetPlace} {i : Nat} {own : Root → Prop} {events : List RowEvent}
  {values : Machine SourcePt → Frame SourcePt → Nat → SitePlace → Valuation → Prop}
  {saved : SitePlace → Nat → SiteOffset → Nat → Prop}

/-- **The operand is told at the chosen launch.** `visit` gives the member's
values there, `names` the activation of each name that the launching frame also
has, and `start` what each place read begins with. -/
theorem operand_told_at_launch (stmt : x.stmt? q.pos = some t) (at_ : g.point = q)
    (ordinary : ∀ a, q.caller ≠ some (.call a))
    (viewed : ∀ u ∈ x.statementAccesses q.pos, u ∈ ((c.code.launchView f.point).member i).accesses)
    (visit : ∀ r v, x.access q.pos .read r ∈ x.plainAccesses q.pos t →
      FixedBefore c env history m₀ f (x.name q.pos r) v →
      ReadHere n g (x.name q.pos r) v (saved (x.name q.pos r)) → values m₀ f i (x.name q.pos r) v)
    (g' : Root → Root) (renames : ∀ d, IndependentOperand.home q g.act d = d.renamed g')
    (names : ∀ b, ¬ own (g' (.binding g.act b)) →
      g' (.binding g.act b) = .binding (ReferenceSelection.owner f b) b)
    (external : ∀ r d, x.access q.pos .read r ∈ x.plainAccesses q.pos t →
      Reads (seenBy st n.store q g.act) x q.pos g.act now (.node "place" ks) d r →
      (x.access q.pos .read r).own = true → own (d.renamed g').root)
    (original : ∀ r d, x.access q.pos .read r ∈ x.plainAccesses q.pos t →
      Reads (seenBy st n.store q g.act) x q.pos g.act now (.node "place" ks) d r →
      n.standsFor (st.reached (IndependentOperand.home q g.act d)) = IndependentOperand.home q g.act d)
    (shared : ∀ r b, x.access q.pos .read r ∈ x.plainAccesses q.pos t → .value b q.pos ∈ r.offsets →
      st.reached (memberBinding g b) = memberBinding g b)
    (start : ∀ target r d (S : Selected (seenBy st n.store q g.act) x.toFnReads q.pos g.act (.node "place" ks) target r d),
      x.access q.pos .read r ∈ x.plainAccesses q.pos t → ¬ own (d.renamed g').root →
      ∃ v, StartHeld c env history m₀ f values saved g' S v)
    (reads : ∃ ds : List Place, RowEvent.accesses events = ds.map (IndependentOperand.readAt st q g.act) ∧
      ∀ d ∈ ds, ∃ r, x.access q.pos .read r ∈ x.plainAccesses q.pos t ∧ x.cellOf r = none ∧
        Reads (seenBy st n.store q g.act) x q.pos g.act now (.node "place" ks) d r) :
    OperandTold x (launchDenotes (readingWith c env history values) m₀ f) i n own q.pos (RowEvent.accesses events) := by
  refine operand_covered stmt reads fun d r listed clean told => ?_
  have place : n.standsFor (IndependentOperand.readAt st q g.act d).place = d.renamed g' :=
    (original r d listed told).trans (renames d)
  dsimp only
  rw [place]
  intro outside _
  have foreign : (x.access q.pos .read r).own = false := by
    cases mine : (x.access q.pos .read r).own with
    | false => rfl
    | true => exact absurd (external r d listed told mine) outside
  have plain : (x.access q.pos .read r).use.cell? = none := by simp [MemberCtx.access, clean, Use.cell?]
  have mem := viewed _ (IndependentOperand.noncell_kept stmt listed plain)
  refine ⟨foreign, d.renamed g', ?_, ov_covers_refl _⟩
  cases told with
  | binding b _ is =>
    subst is
    have name : (Place.binding g.act b).renamed g' = Place.binding (ReferenceSelection.owner f b) b := by
      show (⟨g' (.binding g.act b), []⟩ : Place) = _
      rw [names b outside]
      rfl
    rw [name]
    exact binding_denotes (v := fun _ => 0) mem clean foreign (visit _ _ listed binding_fixed binding_reads)
  | selected target r _ read selected =>
    obtain ⟨S⟩ := selected
    obtain ⟨v, K⟩ := start target r d S listed outside
    exact S.denotes g' mem clean foreign
      (visit r _ listed (S.fixed read K.fixed) (S.reads read at_ ordinary (fun b hit => shared r b listed hit) K.saved))
      K.stands K.origin K.reads K.plain

end Operand

#print axioms statement_viewed
#print axioms StartHeld.direct
#print axioms operand_told_at_launch

end Kernel.PlaceWalk
