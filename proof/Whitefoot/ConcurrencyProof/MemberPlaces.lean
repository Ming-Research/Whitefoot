module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.MemberLineage
public import Whitefoot.ConcurrencyProof.MemberObjectPlaces
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.ConcurrencyProof.MemberPlaceSources

/-! # Protection of prospective accesses and pending reduction targets (#1032)

The actual history protects the frame before the isolated row is
inspected. At a nested launch the starter already has its targets.
-/

@[expose] public section


namespace Kernel

variable {C P : Type} [Code C P] {c : C} {env : Env}

private theorem appendPath {a b d : Machine P} (ab : Reaches c env a b)
    (bd : Reaches c env b d) : Reaches c env a d := by
  induction ab with
  | refl => exact bd
  | step u v w s step _ ih => exact .step u v d s step (ih bd)

/-- The frame applies on the actual path from entry, including when
the interval starts at a nested launch. -/
private theorem preserves (frame : MemberPlaceFrame) {start m : Machine P} {y : StrandId}
    {p : Place} (reached : Reaches c env (Machine.start c) start)
    (apart : OutsideFootprint c env start m y p) : OutsidePreserves c env start m y p := by
  intro u v s before step after outside
  exact frame C P c env u v s p (appendPath reached before) step
    (apart u v s before step after outside)

/-- Agreement on a retained holder does not require a read of it. -/
theorem Ordinary.HolderLayers.agrees {Q : Type} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : CellDomain} {start m n : Machine P} {y : StrandId}
    {k : MemberKey} {st : Strand P} {p : Place}
    {bounds : MemberSite P → Frame P → List Place → Prop}
    (h : Ordinary.HolderLayers c env V den bounds start m n y st p)
    (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) : PlaceAgrees m.store n.store p := by
  obtain ⟨_, starter, path, step, _⟩ := hist.birth
  have through := Ordinary.onPath facts (Ordinary.advances facts hist.running)
  have outside := preserves memberPlaceFrame (path.tail (s := .strand starter) step)
    (h.protect facts through hist)
  obtain ⟨t, _, ctrl, agree⟩ := pos.control
  refine agree p ?_ outside
  have ordinary := h.ordinary
  cases root : p.root with
  | state o =>
    have held := h.held o root
    rw [ctrl.2.2.1] at held
    simpa only [MemberRetained, MemberStorage, root] using held
  | frozen _ | word _ => rw [root] at ordinary; exact False.elim ordinary
  | _ => simp [MemberRetained, MemberStorage, root]

/-- No outside step changes a binding of an activation below the member. -/
theorem MemberHistory.bindingOutside {start m : Machine P} {y : StrandId} {k : MemberKey}
    {st : Strand P} (hist : MemberHistory c env start m y k st) (frame : MemberPlaceFrame)
    {a : ActId} (own : y <+: a.1) (name : String) :
    OutsidePreserves c env start m y (Place.binding a name) := by
  obtain ⟨_, starter, path, step, _⟩ := hist.birth
  apply preserves frame (path.tail (s := .strand starter) step)
  intro u v s before move after outside
  obtain ⟨same, apart⟩ := (hist.outside u v s before move after outside).2 a own
  rintro (⟨e, he, b, hb, _, overlap⟩ | ⟨act, label, root, changed⟩)
  · rw [apart e he b hb name] at overlap
    cases overlap
  · change Root.binding a name = Root.binding act label at root
    cases root
    exact changed same

/-- The member's own frame is protected before we know which of its
references the next row uses. -/
private theorem bindingsAgree (frame : MemberPlaceFrame) {start m n : Machine P}
    {y : StrandId} {k : MemberKey} {st : Strand P} (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) : MemberBindingsAgree m n st := by
  intro f fs frames name
  obtain ⟨_, _, _, _, rest, _⟩ := pos.birth
  obtain ⟨t, ht, _, _, acts, _⟩ := hist.live m rest (.refl m)
  have eq : t = st := Option.some.inj (ht.symm.trans pos.strand)
  subst t
  have own := (acts f (by rw [frames]; exact List.mem_cons_self)).1
  obtain ⟨solo, _, _, agree⟩ := pos.control
  exact agree (Place.binding f.act name) (by trivial) (hist.bindingOutside frame own name)

/-- The need and the conditional store comparison refer to the same
isolated strand, even if the need has no access event. -/
private theorem agrees {start m n : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
    (pos : MemberPosition c env m y k st start n) {p : Place} (need : MemberNeeds c env n y p)
    (kept : OutsidePreserves c env start m y p ∧
      ∀ o, (p.root = .frozen o ∨ p.root = .word o) → ObjectRetained m n o) : PlaceAgrees m.store n.store p := by
  obtain ⟨t, ht, _, agree⟩ := pos.control
  obtain ⟨r, hr, storage, _⟩ := need
  have eq : r = t := Option.some.inj (hr.symm.trans ht)
  subst r
  refine agree p ?_ kept.1
  unfold MemberRetained
  cases root : p.root with
  | frozen o => exact kept.2 o (.inl root)
  | word o => exact kept.2 o (.inr root)
  | _ => exact storage

/-- A mark can write and an operation also reads, even with no
contributions. Both use the target selected by the starter. -/
private theorem reductionPlace (st : Strand P) (cl : CellPart) (a : Access)
    (h : a ∈ cl.reductionAccesses st.reach) : a.place = st.reached cl.cell := by
  cases family : cl.family <;> simp [CellPart.reductionAccesses, family] at h
  · rcases h with rfl | rfl <;> rfl
  · subst a
    rfl

theorem memberPlacesStable_of (frame : MemberPlaceFrame) (lineage : MemberLineage)
    (sources : MemberPlaceSources) (ordinary : MemberOrdinaryPlaces)
    (objects : MemberObjectPlaces) : MemberPlacesStable := by
  intro C P Q _ c env J V den T m facts y k st member taken running unfinished
  constructor
  · intro start n pos
    have hist := lineage C P Q c env J V den T m facts y k st start member taken running
      pos.strand unfinished pos.birth
    have src := sources C P Q c env J V den T m facts y k st start n hist pos
      (bindingsAgree frame hist pos)
    have apart := (ordinary C P Q c env J V den T m facts y k st start hist).1 n pos src
    obtain ⟨_, starter, path, step, _⟩ := pos.birth
    have base : OrdinaryNeedsAgree c env m n y := by
      intro p need kind
      refine agrees pos need ⟨preserves frame (path.tail (s := .strand starter) step) (apart p need kind), ?_⟩
      intro o root
      rcases root with root | root <;> (rw [root] at kind; exact False.elim kind)
    have kept := objects C P Q c env J V den T m facts y k st start n hist pos src base
    intro p need
    cases root : p.root with
    | binding | constant | state => exact base p need (by rw [root]; trivial)
    | frozen o => exact agrees pos need (kept p need ⟨o, .inl root⟩)
    | word o => exact agrees pos need (kept p need ⟨o, .inr root⟩)
  · intro b ids n wait
    obtain ⟨start, paused⟩ := wait.paused
    obtain ⟨before, s, path, first, through, fresh, born, _⟩ := paused.birth
    obtain ⟨entry, _, _, _, _, _, _, launch, rest⟩ := wait.launch
    have birth : MemberStart c env m y k start :=
      ⟨before, s, path, first, appendPath through (.step _ _ _ (.strand b.starter.id) launch rest),
        fresh, born, taken⟩
    have hist := lineage C P Q c env J V den T m facts y k st start member taken running
      wait.current unfinished birth
    have apart := (ordinary C P Q c env J V den T m facts y k st start hist).2 b ids n wait
      through (facts.sites b wait.launch).1
    intro cl listed a access
    rw [reductionPlace b.starter cl a access]
    exact preserves frame (entry.tail (s := .strand b.starter.id) launch) (apart cl listed)

theorem memberPlacesStable : MemberPlacesStable :=
  memberPlacesStable_of memberPlaceFrame memberLineage memberPlaceSources memberOrdinaryPlaces
    memberObjectPlaces

end Kernel
