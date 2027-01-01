module

public import Whitefoot.CallProof.MemberStart
public import Whitefoot.CallProof.MemberTrace
public import Whitefoot.ConcurrencyProof.LaunchAccesses
public import Whitefoot.ConcurrencyProof.JoinSiblingsApart
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces

/-! # Where an earlier member write went [PAR-4, WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {r : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {z : StrandId} {l : MemberKey} {d : Access}

/-- Reader correspondence (#762) at one launching machine: a listed cell
stands for the cell the launch names. -/
def CellsNamedAt (c : Started SiteCode) (env : Env) (r : LaunchReading SourcePt Q T)
    (m : Machine SourcePt) : Prop :=
  ∀ st g members cells next,
    AtSite c m st g members cells next → env.overlap g.origin (m.counts g.origin).sites = true →
    ∀ (i : Nat) (cl : Cell), cells[i]? = some cl → ∀ k u, u ∈ ((r.views g.point).member k).accesses →
      u.use.cell? = some i → ∀ q, u.place = some q → ∀ x, launchDenotes r m g k q x → x = cl.cell

/-- `CellsNamedAt` for the actual launch on this path.
The endpoint's choice of a launch need not give this store. -/
def CellsAtLaunch (c : Started SiteCode) (env : Env) (r : LaunchReading SourcePt Q T) : Prop :=
  ∀ m, Reaches c env (Machine.start c) m → ¬ Race m.trace → CellsNamedAt c env r m

structure RedirectInputs (c : Started SiteCode) (env : Env) (J : Judges Q)
    (r : LaunchReading SourcePt Q T) : Prop where
  fits : LaunchesFitTheirViews c env J r.views (launchDenotes r)
  waits : WaitsAreInTheView c env J r.views
  copies : CopiesAreUnnamed c env
  permitted : PermittedLaunches c env J r.views (Machine.start c)
  cells : CellsAtLaunch c env r

structure RedirectRows (c : Started SiteCode) (env : Env) (J : Judges Q)
    (r : LaunchReading SourcePt Q T) : Prop where
  fits : LaunchesFitTheirViews c env J r.views (launchDenotes r)
  waits : MembersWaitAsTold c env r.views
  copies : CopiesAreUnnamed c env
  permitted : PermittedLaunches c env J r.views (Machine.start c)
  cells : CellsAtLaunch c env r

theorem RedirectInputs.rows (D : RedirectInputs c env J r) : RedirectRows c env J r :=
  ⟨D.fits, fun m n src path free step => (D.waits m n src path free step).1,
    D.copies, D.permitted, D.cells⟩

/-- Both comparisons use the same facts of the right-hand access.
The left-hand location need not yet have been accessed. -/
structure WriterFacts (J : Judges Q) (r : LaunchReading SourcePt Q T) (m : Machine SourcePt)
    (g : Frame SourcePt) (count : Nat) (cells : List Cell) (z : StrandId) (l : MemberKey) (d : Access) : Prop where
  fits : (r.views g.point).fitsLaunch true count = true
  permits : (r.views g.point).permits J = true
  active : ∀ i, ((r.views g.point).acc J i).isSome = decide (i < cells.length)
  resolved : ∀ (i : Nat) (cl : Cell), cells[i]? = some cl → ∀ u, u ∈ ((r.views g.point).member l.index).accesses →
    u.use.cell? = some i → ∃ q, u.place = some q ∧
      ∀ x, launchDenotes r m g l.index q x → cl.places.Part x []
  far : OwnRoot z d.place.root ∨ ∀ cl ∈ cells, cl.places.covers d.place ≠ true

theorem MemberLaunch.binding_cell (L : MemberLaunch c env ms p j st g members cells next z l)
    {cl : Cell} (mem : cl ∈ cells) :
    (∃ act name, cl.cell.root = .binding act name) ∧ cl.elements = none :=
  SiteCode.binding_cell (c := c.code) L.site mem

omit [DecidableEq T] in
theorem MemberLaunch.occurs (L : MemberLaunch c env ms p j st g members cells next z l)
    (run : RunTo c env ms p) {n : Nat} (earlier : j < n) (lt : n ≤ p) :
    ∃ b : MemberSite SourcePt, b.Occurs c env (ms n) ∧ b.Starts z l ∧
      b.start = ms (j + 1) ∧ b.before = ms j ∧ b.entries = members ∧ b.cells = cells := by
  have start := L.begins.begins.running.1
  obtain ⟨look, pending, mode, frames, store, evs, row⟩ := L.site
  let b : MemberSite SourcePt := ⟨ms j, st, g, members, cells, next, store, ms (j + 1)⟩
  have occurs : b.Occurs c env (ms n) :=
    ⟨start, look, mode, pending, frames, ⟨evs, row⟩, L.choice, L.begins.begins.step,
      run.reaches earlier lt⟩
  have starts : b.Starts z l := by
    refine ⟨L.origin, ?_, L.begins.taken, L.index, ?_, ?_, L.begins.listed⟩
    · rw [L.origin]; exact L.count
    · rw [L.origin]; exact L.id
    · intro old
      obtain ⟨_, _, _, _, _, _, was⟩ := member_launched (run.before (Nat.le_of_lt L.begins.lt)) old L.begins.taken
      have eq := (L.same run (was.within (Nat.lt_trans was.begins.lt L.begins.lt))).1
      exact Nat.ne_of_lt was.begins.lt eq
  exact ⟨b, occurs, starts, rfl, rfl, rfl, rfl⟩

/-- Use the facts at the original endpoint even when its chosen path has
several turns in the suffix of the trace. -/
def MemberEndpoint (c : Started SiteCode) (env : Env) (J : Judges Q)
    (view : LaunchReading SourcePt Q T) (m : Machine SourcePt) : Prop :=
  SitesFaithfulIn c J (viewsAt c view.views m) (denotesAt c env (launchDenotes view) m) env m ∧
    CopiesUnnamedIn c env m ∧ PermittedChoice J (viewsAt c view.views m) env

/-- Launch and waiting facts independent of decision-cell confinement. -/
def MemberRows (c : Started SiteCode) (env : Env) (J : Judges Q)
    (view : LaunchReading SourcePt Q T) (m : Machine SourcePt) : Prop :=
  (LaunchesFitIn c J (viewsAt c view.views m) (denotesAt c env (launchDenotes view) m) env m ∧
    WaitingRowsIn c (viewsAt c view.views m) env m) ∧
    CopiesUnnamedIn c env m ∧ PermittedChoice J (viewsAt c view.views m) env

theorem MemberEndpoint.rows {m : Machine SourcePt} (h : MemberEndpoint c env J r m) :
    MemberRows c env J r m :=
  ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

/-- Use the endpoint's site and copy facts even when this occurrence
is in the single-strand suffix of the trace cut. -/
theorem MemberRows.writer (end_ : MemberRows c env J r (ms p))
    (atLaunch : CellsNamedAt c env r (ms j)) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next z l)
    {i : Nat} {e : Event}
    (seen : (ms p).trace[i]? = some e) (kind : e.kind = .access d) (below : z <+: e.strand) :
    WriterFacts J r (ms j) g members.length cells z l d := by
  obtain ⟨sites, names, permitted⟩ := end_
  obtain ⟨b, occurs, starts, _, _, entries, targets⟩ :=
    L.occurs run L.begins.lt (Nat.le_refl _)
  obtain ⟨fits, ok, active, named⟩ := JoinSiblingsApart.siteFactsOfFit sites.1 permitted occurs starts
  have atView := launch_view (views := r.views) run L.site L.begins.begins.step L.begins.lt
  rw [L.origin, L.count, atView] at fits ok active named
  rw [entries] at fits
  rw [targets] at active named
  refine ⟨fits, ok, active, ?_, ?_⟩
  · intro index cl found v mem use
    obtain ⟨q, place, _⟩ := named index cl found l.index v mem use
    refine ⟨q, place, fun x selected => ?_⟩
    have whole := (L.binding_cell (List.mem_of_getElem? found)).2
    have same := atLaunch _ _ _ _ _ L.site L.choice index cl found l.index v mem use q place x selected
    simp [CellPlaces.Part, Cell.places, whole, same]
  · by_cases own : OwnRoot z d.place.root
    · exact .inl own
    right
    intro cl mem covered
    obtain ⟨q, sub, part, over⟩ := (CellPlaces.covers_iff _ _).mp covered
    obtain ⟨act, name, eq⟩ := (L.binding_cell mem).1
    have root : d.place.root = .binding act name := (ov_covers_iff.mp over).1.trans (part.root.trans eq)
    have program := Ordinary.notCleanup seen kind (by rw [root]; trivial)
      (fun _ state => by rw [root] at state; cases state)
    have owner := (StrandTrace.logged (run.started (Nat.le_refl _))).homes i e seen
      (fun _ h => by rw [kind] at h; cases h)
    have far := LaunchAccesses.accessFarOfRows sites permitted names occurs starts seen kind
      (ov_prefix_trans below owner.under) program
    exact (far.resolve_left own) cl (targets.symm ▸ mem) covered

theorem MemberEndpoint.writer (end_ : MemberEndpoint c env J r (ms p))
    (atLaunch : CellsNamedAt c env r (ms j)) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next z l)
    {i : Nat} {e : Event}
    (seen : (ms p).trace[i]? = some e) (kind : e.kind = .access d) (below : z <+: e.strand) :
    WriterFacts J r (ms j) g members.length cells z l d :=
  end_.rows.writer atLaunch run L seen kind below

theorem RedirectRows.writer (D : RedirectRows c env J r) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next z l)
    {u i : Nat} {e : Event} (earlier : j < u) (lt : u < p) (free : ¬ Race (ms u).trace)
    (event : AtTurn ms u i e) (kind : e.kind = .access d) (below : z <+: e.strand) :
    WriterFacts J r (ms j) g members.length cells z l d := by
  obtain ⟨src, step⟩ := run.2 u lt
  have reach := run.started (Nat.le_of_lt lt)
  have path := run.before (show u + 1 ≤ p from lt)
  have sites : LaunchesFitIn c J (viewsAt c r.views (ms (u + 1)))
      (denotesAt c env (launchDenotes r) (ms (u + 1))) env (ms (u + 1)) :=
    D.fits _ _ src reach free step
  have permitted := LaunchViews.permittedChoice_viewsAt D.permitted (reach.tail step)
  have names := D.copies _ _ src reach free step
  have start := L.begins.begins.running.1
  have clear : ¬ Race (ms j).trace :=
    fun h => free (race_of_prefix h (prefix_of_reaches start (run.reaches (Nat.le_of_lt earlier) (Nat.le_of_lt lt))))
  have end_ : MemberRows c env J r (ms (u + 1)) :=
    ⟨⟨sites, D.waits _ _ src reach free step⟩, names, permitted⟩
  exact end_.writer (D.cells _ start clear) path (L.within (Nat.lt_succ_of_lt earlier)) event.seen kind below

theorem RedirectInputs.writer (D : RedirectInputs c env J r) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next z l)
    {u i : Nat} {e : Event} (earlier : j < u) (lt : u < p) (free : ¬ Race (ms u).trace)
    (event : AtTurn ms u i e) (kind : e.kind = .access d) (below : z <+: e.strand) :
    WriterFacts J r (ms j) g members.length cells z l d :=
  D.rows.writer run L earlier lt free event kind below

theorem WriterFacts.ordinary {D : PlaceReading Q} {m : Machine SourcePt} {count : Nat}
    (W : WriterFacts J r m g count cells z l d) (outside : ¬ OwnRoot z d.place.root)
    {v : FootAccess Q} (mem : v ∈ ((r.views g.point).member l.index).accesses)
    (vc : v.place = none ∨ ∃ q x, v.place = some q ∧ D l.index q x ∧ x.covers d.place = true)
    (active : ∀ i, i < cells.length → v.use.cell? = some i →
      ∀ q x, v.place = some q → D l.index q x → launchDenotes r m g l.index q x)
    (use : Use) : accumulatingPair ((r.views g.point).acc J) use v.use = false := by
  cases left : use.cell? with
  | none => simp [accumulatingPair, left]
  | some i =>
    cases right : v.use.cell? with
    | none => simp [accumulatingPair, left, right]
    | some h =>
      simp only [accumulatingPair, left, right]
      apply Bool.eq_false_iff.mpr
      intro both
      obtain ⟨eq, on⟩ := Bool.and_eq_true_iff.mp both
      obtain rfl := beq_iff_eq.mp eq
      rw [W.active] at on
      have bound := of_decide_eq_true on
      have found := List.getElem?_eq_getElem bound
      obtain ⟨q, place, selects⟩ := W.resolved _ _ found v mem right
      obtain ⟨q', x, named, selected, over⟩ := vc.resolve_left (by simp [place])
      cases Option.some.inj (named.symm.trans place)
      exact (W.far.resolve_left outside) _ (List.mem_of_getElem? found)
        ((CellPlaces.covers_iff _ _).mpr ⟨x, [], selects x (active _ bound right _ _ place selected), over⟩)

end Kernel.CallProof
