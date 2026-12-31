module

public import Whitefoot.LaunchFrames
public import Whitefoot.LaunchHistory
public import Whitefoot.MemberSteps
public import Whitefoot.OwnProofs.TargetIdentities
public import Whitefoot.OwnProofs.FormedFit
public import Whitefoot.OwnProofs.SlotOfFit
public import Whitefoot.OwnProofs.RowBoundary

/-! # Saved selections in the names of a launching frame [REF-1] -/

@[expose] public section


namespace Kernel.LaunchTarget

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {src : Nat → StepSource} {n : Nat} {history : Machine SourcePt → Ledger}

theorem targetAt (path : Ledger.OnPrefix c env ms src n history)
    (f : Frame SourcePt) (t : Nat × String) :
    (siteReading c env history).targets (ms n) f t =
      let L := (Ledger.along c ms src n).atLaunch c.code.base.params c.code.base.source f
      headerTarget L (siteStore c.code.base.source L (ms n) f) f.act t.2 := by
  rw [← path.recorded n (Nat.le_refl _)]
  rfl

/-- Executable selection uses the same opened objects and recorded
targets as the launch judgment, including after a handle rebind. -/
theorem selectionAt (path : Ledger.OnPrefix c env ms src n history)
    (f : Frame SourcePt) (v : Valuation) (q : SitePlace) (x : Place) :
    let L := (Ledger.along c ms src n).atLaunch c.code.base.params c.code.base.source f
    x ∈ (memberSelection c.code.base.source L (ms n) f v q).getD [] ↔
      (siteReading c env history).Selects (ms n) f v q.loc x := by
  rw [← path.recorded n (Nat.le_refl _)]
  exact memberSelection_iff c env (ms n) f v q x history

/-- Relate the new records to the original assignment, even when the
extension chooses a different ledger at unvisited machines. -/
theorem childRecords (path : Ledger.OnPrefix c env ms src n history)
    (next : stepAt c env (ms n) (src n) = some (ms (n + 1)))
    {f : Frame SourcePt} (row : rowFrame? (ms n) (src n) = some f)
    {w : RefFlow} (flow : flowOf c.code.base.params c.code.base.source f.point = some w)
    (child : ActId) (fresh : child ∉ (ms n).store.acts)
    (born : firstAmong ((ms (n + 1)).members.drop (ms n).members.length) child = true) :
    ∃ later, Ledger.OnPrefix c env ms src (n + 1) later ∧
      (∀ i ≤ n, later (ms i) = history (ms i)) ∧
      (later (ms (n + 1))).refs child = (launchLedger c env (ms n) f history).refs f.act ∧
      (later (ms (n + 1))).headers child = (launchLedger c env (ms n) f history).headers f.act ∧
      (later (ms (n + 1))).opened child = (launchLedger c env (ms n) f history).opened f.act := by
  obtain ⟨later, ext, kept⟩ := path.extend next
  obtain ⟨_, g, _, _, _, _, _, actual, receive⟩ := ext.handoff child fresh born
  have same : g = f := Option.some.inj (actual.symm.trans row)
  subst g
  have saved := receive w flow
  rw [kept n (Nat.le_refl _)] at saved
  exact ⟨later, ext, kept, saved⟩

#print axioms childRecords

/-- Both captured indices and saved header endpoints use the inherited
records. This says nothing about the child's later local arrivals. -/
theorem inheritedOffsets {L B : Ledger} {parent child : ActId}
    (refs : B.refs child = L.refs parent) (headers : B.headers child = L.headers parent)
    (o : SiteOffset) : launchOffset B child o = launchOffset L parent o := by
  cases o <;> simp only [launchOffset, refs, headers]

/-- Only the suffix is evaluated in the source store. The initial
numbers belong to the reference through which this row forms the path.
For a direct formation the initial list is empty, for a copy the suffix
is empty. -/
theorem formationNumbers {w : RefFlow} {n : FlowNode} {st : Store} {f : Frame SourcePt}
    {now : String → LastBound} {r : String} {t : Formation} {q : ResolvedPlace}
    {prior suffix : List Nat}
    (forms : (w.reads.stepAt w.names n).forms.lookup r = some t)
    (old : (((t.base?.bind (through? w.reads.f n.1)).map (w.leaves n now)).map (·.values)).getD [] =
      prior.map some)
    (read : w.reads.selection n.1 r t
      (((t.base?.bind (through? w.reads.f n.1)).map (w.leaves n now)).bind (·.target.place)) = some q)
    (fresh : (q.offsets.drop prior.length).map (fun
      | .lit i => some i
      | .value root _ => countIn st f root
      | _ => none) = suffix.map some) :
    (w.binds n st f now r).values = (prior ++ suffix).map some := by
  simp only [RefFlow.binds, forms, old, read,
    Option.map_some, Option.getD_some, List.length_map, List.map_append]
  exact congrArg (fun tail => prior.map some ++ tail) fresh

/-- Renaming a captured offset for the new holder changes no selector.
The visible path may have already been shortened at an earlier header. -/
theorem formationPlace {w : RefFlow} {n : FlowNode} {st : Store} {f : Frame SourcePt}
    {now : String → LastBound} {r : String} {t : Formation} {q : ResolvedPlace}
    (forms : (w.reads.stepAt w.names n).forms.lookup r = some t)
    (read : w.reads.selection n.1 r t
      (((t.base?.bind (through? w.reads.f n.1)).map (w.leaves n now)).bind (·.target.place)) = some q) :
    (w.binds n st f now r).target.place.map (·.place) = some q.place := by
  simp only [RefFlow.binds, forms, FnReads.formed, read, Option.map_some]
  split <;> rfl

/-- A header can shorten a description again. Retain any initial segment
of the formation numbers that still fits in the new description. -/
theorem leavesNumbers {w : RefFlow} {n : FlowNode} {now : String → LastBound} {r : String}
    {ns : List Nat} {q : TargetPlace}
    (numbers : ns.map some <+: (now r).values)
    (visible : (w.leaves n now r).target.place = some q)
    (fits : ns.length ≤ q.offsets.length) :
    ns.map some <+: (w.leaves n now r).values := by
  dsimp only [RefFlow.leaves] at visible ⊢
  rw [visible, Option.map_some, Option.getD_some]
  have le : (ns.map some).length ≤ q.offsets.length := by simpa using fits
  apply List.prefix_iff_eq_take.mpr
  rw [List.take_take, Nat.min_eq_left le]
  exact List.prefix_iff_eq_take.mp numbers

/-- The order used by the site's numbered offsets agrees with the
path-based names of the header. A field consumes no number, a range two. -/
theorem headerNumbers {T : Type} {w old : Valuation} {j : Nat} {g : String} {r : SRoot}
    {pre : List StepTag} {ss : List (StepR T)} (agree : Joins.HeaderAgree w old j g r pre ss) :
    ((headerSteps j g r pre ss).flatMap StepR.syms).map w = (ss.flatMap StepR.syms).map old := by
  induction ss generalizing pre with
  | nil => rfl
  | cons s ss ih =>
    rw [Joins.HeaderAgree] at agree
    rw [headerSteps, List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, ih agree.2]
    have one := agree.1
    have pair {a b x y : Nat} (ha : a = x) (hb : b = y) : [a, b] = [x, y] := by rw [ha, hb]
    apply congrArg (· ++ (ss.flatMap StepR.syms).map old)
    cases s <;> first
      | rfl
      | exact congrArg (fun n => [n]) (one 0 _ rfl)
      | exact pair (one 0 _ rfl) (one 1 _ rfl)

/-- Only the offsets of the retained prefix come from the header.
The incoming numbers are evidence about the chosen path before renewal. -/
theorem headerOffset {T : Type} {L : Ledger} {act : ActId} {loop : SPos} {g : String}
    {e : LastBound} {r : SRoot} {j i : Nat} {ss : List (StepR T)} {w old : Valuation} {sym : Sym}
    (entry : L.headers act (targetName loop g) = some e)
    (root : e.target.place.map (·.place.root) = some r)
    (numbers : ((ss.flatMap StepR.syms).map old).map some <+: e.values)
    (agree : Joins.HeaderAgree w old j g r [] ss)
    (pos : ((headerSteps j g r [] ss).flatMap StepR.syms)[i]? = some sym) :
    launchOffset L act (.header loop g r i) = some (w sym) := by
  rw [← headerNumbers agree] at numbers
  obtain ⟨tail, eq⟩ := numbers
  have lt := (List.getElem?_eq_some_iff.mp pos).1
  simp only [launchOffset, entry, Option.bind_some, root, ite_true, ← eq]
  rw [List.getElem?_append_left (by simpa only [List.length_map] using lt),
    List.getElem?_map, List.getElem?_map, pos]
  rfl

/-- The length of the retained path counts steps, not selector values. -/
theorem retainedOffset {T : Type} {L : Ledger} {act : ActId} {loop : SPos} {g : String}
    {e : LastBound} {p : RPlace T} {j i n : Nat} {w old : Valuation} {sym : Sym}
    (entry : L.headers act (targetName loop g) = some e)
    (root : e.target.place.map (·.place.root) = some p.root)
    (numbers : ((p.steps.flatMap StepR.syms).map old).map some <+: e.values)
    (agree : Joins.HeaderAgree w old j g p.root [] p.steps)
    (pos : (((p.atHeader j g).take n).steps.flatMap StepR.syms)[i]? = some sym) :
    launchOffset L act (.header loop g p.root i) = some (w sym) := by
  rw [Joins.take_atHeader] at pos
  refine headerOffset entry root ?_ (Joins.HeaderAgree.take [] p.steps n agree) pos
  apply List.IsPrefix.trans _ numbers
  refine ⟨(((p.steps.drop n).flatMap StepR.syms).map old).map some, ?_⟩
  rw [← List.map_append, ← List.map_append, ← List.flatMap_append, List.take_append_drop]

/-- Keep the witness of selection and typing when attaching the numbers.
In particular, a different alternative at the same root cannot supply the
position of a selector. -/
theorem retained {T : Type} [DecidableEq T] {L : Ledger} {act : ActId} {loop : SPos}
    {e : LastBound} {j : Nat} {w old : Valuation} {x : Holder T} {l : Loc T}
    {tc : TypeCells T} {s : Store} {ts : List Place} {held : Held} {rt : Root → Option T}
    (entry : L.headers act (targetName loop x.name) = some e)
    (root : e.target.place.map (·.place.root) = some l.known.root)
    (numbers : ((l.known.steps.flatMap StepR.syms).map old).map some <+: e.values)
    (agree : Joins.HeaderAgree w old j x.name l.known.root [] l.known.steps)
    (candidate : ∃ u ∈ x.targets, Joins.Resolved u ∧ u.known.root = l.known.root ∧
      u.known.steps <+: (l.known.atHeader j x.name).steps ∧
      locHolds tc w s act u ts held.base = true ∧ u.knownTyped tc w s rt act = true ∧
      holderSelected tc w s act x = true ∧ holderLocated tc w s rt act x = true) :
    ∃ u ∈ x.targets, Joins.Resolved u ∧ u.known.root = l.known.root ∧
      u.known.steps <+: (l.known.atHeader j x.name).steps ∧
      locHolds tc w s act u ts held.base = true ∧ u.knownTyped tc w s rt act = true ∧
      ∀ i sym, (u.known.steps.flatMap StepR.syms)[i]? = some sym →
        launchOffset L act (.header loop x.name u.known.root i) = some (w sym) := by
  obtain ⟨u, mem, resolved, same, pre, selected, typed, _⟩ := candidate
  refine ⟨u, mem, resolved, same, pre, selected, typed, ?_⟩
  intro i sym atPos
  rw [same]
  apply retainedOffset (p := l.known) (n := u.known.steps.length) entry root numbers agree
  change (((l.known.atHeader j x.name).steps.take u.known.steps.length).flatMap StepR.syms)[i]? = some sym
  rwa [← List.prefix_iff_eq_take.mp pre]

/-- Put a selection saved in machine names into the launching frame's names. -/
def named (g : Root → Root) : Sel → Sel
  | .one p => .one (p.renamed g)
  | .elems b es => .elems ⟨b.toPlace.renamed g, b.keyed⟩ (es.map (·.renamed g))

/-- Reading the actual owner's binding and renaming the selection commutes
with renewal in the renamed store, even when the reference has no elements. -/
theorem arrival (m : Machine SourcePt) (f : Frame SourcePt) (r : String) (k : Nat) (G : TargetMap) :
    ((m.store.root? (.binding (homeIn f.point.inside f.act r) r)).bind Held.sel?).map
      (named (LaunchFrame.rename f)) =
    TargetIdentities.renew k (launchStore m f) f.act G (k, r) := by
  let g := LaunchFrame.rename f
  have key : g (.binding (homeIn f.point.inside f.act r) r) = .binding f.act r := by
    have flip : g (.binding f.act r) = .binding (homeIn f.point.inside f.act r) r := by
      simp [g, LaunchFrame.rename, swapOwner]
    exact (congrArg g flip.symm).trans (LaunchFrame.inverse f _)
  have h := Store.root?_renamed (g := g) (fun _ _ => swapOwner_injective _ _) m.store
    (.binding (homeIn f.point.inside f.act r) r)
  rw [key] at h
  simp only [TargetIdentities.renew, ite_true]
  change _ = ((m.store.renamed g).root? (.binding f.act r)).bind Held.sel?
  rw [h]
  cases m.store.root? (.binding (homeIn f.point.inside f.act r) r) with
  | none => rfl
  | some x => cases x <;> rfl

theorem back (f : Frame SourcePt) (x : Sel) :
    named (LaunchFrame.rename f) (named (LaunchFrame.rename f) x) = x := by
  cases x with
  | one p => exact congrArg Sel.one (LaunchFrame.twice f p)
  | elems b es =>
    cases b
    simp only [named, LaunchFrame.twice, List.map_map, Function.comp_def, List.map_id']

/-- A range has a storage ancestor even when no element witnesses it. -/
theorem storageAncestor {v : Valuation} {s : Store} {act : ActId} {p : RPlace String}
    {n : Nat} {q : Place} {x : Sel} (kept : p.steps.all isKept = true)
    (selected : concretize siteCells v s act p = some x)
    (part : concretize siteCells v s act (p.take n) = some (.one q)) :
    q.covers x.storage = true := by
  have tail : (p.steps.drop n).foldl (ovStep siteCells v s) (some (.one q)) = some x := by
    rw [← part]
    change (p.steps.drop n).foldl (ovStep siteCells v s)
      ((p.steps.take n).foldl (ovStep siteCells v s) (rootSel s act p.root)) = _
    rw [← List.foldl_append, List.take_append_drop]
    exact selected
  have nd : ∀ a ∈ p.steps.drop n, a ≠ .deref := by
    rintro _ mem rfl
    exact Bool.noConfusion (show false = true from
      List.all_eq_true.mp kept _ (List.mem_of_mem_drop mem))
  have enclosed : Joins.Encloses (some (.one q)) x.places x.base? := by
    apply Joins.enclose_prefix (tc := siteCells) (v := v) (st := s) _ _ nd
    rw [tail]
    exact ⟨fun y hy => .of_mem hy (ov_covers_refl y), fun b hb => by
      cases x with
      | one => cases hb
      | elems a es => cases hb; exact .inr ⟨es, rfl⟩⟩
  have under : Joins.Under (some (.one q)) x.storage := by
    cases x with
    | one y => exact enclosed.1 y (List.mem_singleton_self _)
    | elems b es =>
      rcases enclosed.2 b rfl with h | ⟨_, eq⟩
      · exact h
      · cases eq
  obtain ⟨y, cell, cover⟩ := under
  obtain rfl := ov_cell_one.mp cell
  exact cover

/-- The declared type distinguishes an array from a record with integer
fields in the same positions. Fit supplies its descriptor and length bound. -/
theorem storageShape {T : Type} {tc : TypeCells T} {rt : Root → Option T} {t : T}
    {s : Store} {q : Place} {holes : List Place}
    (base : RowEdit.storageAt tc s rt q = some t) (direct : tc.segmented t = false)
    (plain : tc.keyed t = false) (fit : holdsFitExcept tc s t q holes = true)
    (clear : (exemptUnder q holes).contains [] = false) :
    ∃ n h c, descriptor s q = some (n, h, c) ∧ n ≤ c := by
  obtain ⟨_, np, e, el⟩ := RowEdit.storage_facts base
  obtain ⟨v, read, fits⟩ := holdsFit_get fit clear
  cases v with
  | agg heap tag parts =>
    have hw := (storage_fit_except fits clear el).1.resolve_left (by simp [plain])
    obtain ⟨_, _, _, _, len, _, _, cap, _, _, head, _, _, _, _, eq⟩ := window_form hw
    cases eq
    refine ⟨len.toNat, head.toNat, cap.toNat, ?_, ?_⟩
    · simp [descriptor, wordAt, ov_get_path read, Owned.at?, Parts.get?, Layout.len, Layout.head, Layout.cap]
    · simpa [filledEnd, direct] using (window_iff.mp hw).1.2.1
  | _ =>
    simp only [Bool.or_eq_false_iff] at np
    simp only [fitsF, clear, Bool.false_eq_true, ↓reduceIte, np.1, np.2, Bool.false_and] at fits

private theorem step {v : Valuation} {before after : Store} {x y : Sel} {a : StepR String}
    (kept : isKept a = true) (shape : x.stepShaped siteCells v after a = true)
    (first : selStep siteCells v before x a = some y) :
    selStep siteCells v after x a = some y := by
  cases x with
  | elems =>
    cases a <;> first | exact first | exact absurd kept (by simp [isKept, isPlain])
  | one p =>
    cases a with
    | field | payload => exact first
    | index t _ | range t _ _ =>
      have direct := direct_of_range (t := t) kept
      cases old : descriptor before p with
      | none => simp [selStep, old] at first
      | some d =>
        cases now : descriptor after p with
        | none => simp [Sel.stepShaped, Sel.lenShaped, now] at shape
        | some d' =>
          rw [selStep, old, direct] at first
          rw [selStep, now, direct]
          exact first
    | _ => exact absurd kept (by simp [isKept, isPlain])

private theorem prefixes {v : Valuation} {before after : Store} {act : ActId} {p : RPlace String}
    (kept : p.steps.all isKept = true)
    (roots : rootSel before act p.root = rootSel after act p.root)
    (shape : ∀ i, i < p.steps.length → ∀ a, p.steps[i]? = some a → ∀ z,
      concretize siteCells v before act (p.take i) = some z →
      concretize siteCells v after act (p.take i) = some z → z.stepShaped siteCells v after a = true) :
    ∀ n ≤ p.steps.length, ∀ z, concretize siteCells v before act (p.take n) = some z →
      concretize siteCells v after act (p.take n) = some z := by
    intro n
    induction n with
    | zero => simp [concretize, RPlace.take, roots]
    | succ n ih =>
      intro le z endAt
      have lt : n < p.steps.length := le
      have at_ := List.getElem?_eq_getElem lt
      have next (s : Store) : concretize siteCells v s act (p.take (n + 1)) =
          (concretize siteCells v s act (p.take n)).bind fun u => selStep siteCells v s u p.steps[n] := by
        simp only [concretize, RPlace.take, List.take_add_one, at_, Option.toList_some, List.foldl_append]
        rfl
      rw [next] at endAt ⊢
      obtain ⟨u, prev, got⟩ := Option.bind_eq_some_iff.mp endAt
      have there := ih (Nat.le_of_lt lt) u prev
      have ok := shape n lt _ at_ u prev there
      rw [there, Option.bind_some]
      exact step (List.all_eq_true.mp kept _ (List.getElem_mem lt)) ok got

theorem replay {v : Valuation} {before after : Store} {act : ActId} {p : RPlace String}
    (kept : p.steps.all isKept = true)
    (roots : rootSel before act p.root = rootSel after act p.root)
    (shape : shapedAlong siteCells v after act p = true) {x : Sel}
    (first : concretize siteCells v before act p = some x) :
    concretize siteCells v after act p = some x := by
  have walk := prefixes (v := v) kept roots (by
    intro i lt a at_ z _ there
    have ok := List.all_eq_true.mp shape i (List.mem_range.mpr lt)
    rw [at_] at ok
    simpa only [there, Option.all_some] using ok)
  have full : p.take p.steps.length = p := by simp [RPlace.take]
  rw [← full] at first ⊢
  exact walk _ (Nat.le_refl _) _ first

/-- The root and declared types needed to replay a saved selection.
An edit may change elements and descriptor values. -/
structure Preserved {T : Type} (tc : TypeCells T) (rt : Root → Option T)
    (before now : Store) (act : ActId) (r : SRoot) (x : Sel) : Prop where
  root : rootSel before act r = rootSel now act r
  bases : ∀ q, q.covers x.storage = true →
    RowEdit.storageAt tc now rt q = RowEdit.storageAt tc before rt q

theorem Preserved.advance {T P : Type} {tc : TypeCells T} {rt : Root → Option T}
    {before now after : Store} {act : ActId} {r : SRoot} {x : Sel}
    {reach : StrandReach} {row next : Row P} {a : Access} {added : List RowEvent}
    (h : Preserved tc rt before now act r x) (step : RowAdvance reach row now a added next after)
    (binding : a.kind = .read ∨ ∀ y, (r = .refParam y → a.place.root ≠ .binding act (entryName y)) ∧
      (r = .state y → a.place.root ≠ .binding act y))
    (safe : a.kind ≠ .read → a.place.covers x.storage = true →
      x.storage.path.length ≤ a.place.path.length) :
    Preserved tc rt before after act r x := by
  refine ⟨h.root.trans (RowEdit.root_kept step binding), ?_⟩
  intro q covers
  rw [← h.bases q covers]
  rcases step.storeEffect with ⟨same, _⟩ | ⟨_, put, wr, _⟩
  · rw [same]
  · exact RowEdit.storageAt_put put fun above =>
      Nat.le_trans (ov_covers_iff.mp covers).2.length_le (safe wr (ov_covers_trans above covers))

/-- The row's REF-2 tests protect a single target from strict ancestor
writes and a range base from all covering writes, even for an empty list. -/
theorem Preserved.keeps {C P T : Type} [Code C P] [DecidableEq T]
    {d : RowRun C P T} {event : RowAccess d} {h : Holder T} {w : RowSelection T}
    {x : Sel} {before : Store} {tc : TypeCells T} {rt : Root → Option T}
    (saved : Preserved tc rt before event.before d.f.act w.loc.root x)
    (held : w.held.sel? = some x) (targets : w.held.targets = some w.targets)
    (keep : event.Keeps h w)
    (binding : RowEdit.bindingsKept d.f.act h.name w.loc.root event.access) :
    Preserved tc rt before event.after d.f.act w.loc.root x := by
  apply saved.advance event.advance
  · rcases binding with read | ⟨_, roots⟩
    · exact .inl read
    right
    intro y
    constructor <;> intro eq <;> rw [eq] at roots <;> exact roots
  · intro wr above
    have tests := keepsPathTests_of_keepsTests (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp keep).1).1
    obtain ⟨points, bases⟩ := RowEdit.kept_positions tests wr
    cases value : w.held with
    | owned => rw [value] at held; cases held
    | ref q keys =>
      rw [value] at held targets
      cases held
      apply points q _ above
      rw [← Option.some.inj targets]
      exact List.mem_singleton_self _
    | range b es keys =>
      rw [value] at held
      cases held
      have clear := bases b (by rw [value]; rfl)
      exact absurd above (by rw [Sel.storage, clear]; decide)

/-- Follow the live selection between two event boundaries of the same
executed row. Earlier and later accesses need not keep this selection. -/
theorem preservedBetween {C P T : Type} [Code C P] [DecidableEq T] (d : RowRun C P T)
    {p q : List (Ev T)} {s u : Store} {left right : List RowEvent}
    (start : d.boundary p s left) (finish : d.boundary q u right)
    (ordered : (RowEvent.accesses left).length ≤ (RowEvent.accesses right).length)
    {r : SRoot} {x : Sel} {tc : TypeCells T} {rt : Root → Option T}
    (between : ∀ e : RowAccess d, (RowEvent.accesses left).length ≤ (RowEvent.accesses e.prior).length →
      (RowEvent.accesses e.prior).length < (RowEvent.accesses right).length →
      ∃ (h : Holder T) (w : RowSelection T), w.loc.root = r ∧ w.held.sel? = some x ∧
        w.held.targets = some w.targets ∧ e.Keeps h w ∧ RowEdit.bindingsKept d.f.act h.name r e.access) :
    Preserved tc rt s u d.f.act r x := by
  obtain ⟨_, _, _, first, _⟩ := start
  obtain ⟨⟨tail, eq⟩, count, _, last, _⟩ := finish
  refine RowBoundary.segment d (Q := fun store _ => Preserved tc rt s store d.f.act r x)
    first ⟨rfl, fun _ _ => rfl⟩ last ?_ ordered ?_
  · intro event lo hi saved
    obtain ⟨h, w, root, held, targets, keep, binding⟩ := between event lo hi
    rw [← root] at saved binding ⊢
    exact saved.keeps held targets keep binding
  · rw [count, d.access_count, ← eq, (d.capturePositions q).2.2.2 tail, List.length_append]
    exact Nat.le_add_right _ _

/-- The physical storage bases on the original walk keep their declared
types. Only ancestors of the live result need fit in the new store. -/
structure Live {T : Type} (tc : TypeCells T) (rt : Root → Option T) (holes : List Place)
    (v : Valuation) (before after : Store) (act : ActId) (p : RPlace String) (x : Sel) : Prop where
  typed : ∀ i a q, p.steps[i]? = some a → a.isSlot = true →
    concretize siteCells v before act (p.take i) = some (.one q) →
    ∃ t, RowEdit.storageAt tc before rt q = some t ∧ tc.segmented t = false ∧ tc.keyed t = false
  fit : ∀ q, q.covers x.storage = true → FormedFit.Good tc after rt holes q
  restart : FormedFit.Restart tc after rt (fun q => q.covers x.storage = true) holes

theorem liveShape {T : Type} {tc : TypeCells T} {rt : Root → Option T} {holes : List Place}
    {v : Valuation} {before after : Store} {act : ActId} {p : RPlace String} {x : Sel}
    (live : Live tc rt holes v before after act p x) (kept : p.steps.all isKept = true)
    (saved : Preserved tc rt before after act p.root x)
    (formed : shapedAlong siteCells v before act p = true)
    (first : concretize siteCells v before act p = some x) :
    shapedAlong siteCells v after act p = true := by
  have ok : ∀ i, i < p.steps.length → ∀ a, p.steps[i]? = some a → ∀ z,
      concretize siteCells v before act (p.take i) = some z → z.stepShaped siteCells v after a = true := by
    intro i lt a at_ z prev
    have old := List.all_eq_true.mp formed i (List.mem_range.mpr lt)
    rw [at_] at old
    simp only [prev, Option.all_some] at old
    have keep := List.all_eq_true.mp kept _ (List.mem_of_getElem? at_)
    cases z with
    | elems => cases a <;> first | exact old | exact absurd keep (by simp [isKept, isPlain])
    | one q =>
      have len (slot : a.isSlot = true) (tag : String) : (Sel.one q).lenShaped siteCells after tag = true := by
        have cover := storageAncestor kept first prev
        obtain ⟨t, base, direct, plain⟩ := live.typed i a q at_ slot prev
        rw [← saved.bases q cover] at base
        have good := live.fit q cover
        have ty := (RowEdit.storage_facts base).1
        obtain ⟨exists_, fit⟩ := good.part t ty
        obtain ⟨_, _, clear, fits⟩ := FormedFit.clear live.restart cover exists_ good.occ ty fit
        obtain ⟨n, h, c, desc, bound⟩ := storageShape base direct plain fits clear
        simp [Sel.lenShaped, desc, bound, siteCells]
      cases a with
      | index t _ => exact len rfl t
      | range t _ _ => exact Bool.and_eq_true_iff.mpr ⟨len rfl t, (Bool.and_eq_true_iff.mp old).2⟩
      | field | payload => rfl
      | _ => exact absurd keep (by simp [isKept, isPlain])
  have walk := prefixes (v := v) kept saved.root (fun i lt a at_ z prev _ => ok i lt a at_ z prev)
  apply List.all_eq_true.mpr
  intro i mem
  have lt := List.mem_range.mp mem
  have at_ := List.getElem?_eq_getElem lt
  rw [at_]
  have rest : (p.steps.drop i).foldl (ovStep siteCells v before)
      (concretize siteCells v before act (p.take i)) = some x := by
    change (p.steps.drop i).foldl (ovStep siteCells v before)
      ((p.steps.take i).foldl (ovStep siteCells v before) (rootSel before act p.root)) = _
    rw [← List.foldl_append, List.take_append_drop]
    exact first
  cases prev : concretize siteCells v before act (p.take i) with
  | none =>
    have failed (ss : List (StepR String)) : ss.foldl (ovStep siteCells v before) none = none := by
      induction ss with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [prev, failed] at rest
    cases rest
  | some z =>
    simp only [walk i (Nat.le_of_lt lt) z prev, Option.all_some]
    exact ok i lt _ at_ z prev

theorem reread {L : Ledger} {act : ActId} {loop : SPos} {r : String} {e : LastBound}
    {q : TargetPlace} {v : Valuation} {before after : Store} {base x : Sel}
    (entry : L.headers act (targetName loop r) = some e) (path : e.whole = some q)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (kept : q.place.steps.all isKept = true)
    (root : rootSel before act q.place.root = some base)
    (root' : rootSel after act q.place.root = some base)
    (held : (before.root? (.binding act r)).bind Held.sel? = some x)
    (first : concretize siteCells v before act q.place = some x)
    (shape : shapedAlong siteCells v after act q.place = true)
    (k : Nat) (G : TargetMap) :
    headerTarget L after act (targetName loop r) =
      TargetIdentities.renew k before act G (k, r) := by
  have last := replay kept (root.trans root'.symm) shape first
  simp only [headerTarget, entry, Option.bind_some, path, numbers, last,
    TargetIdentities.renew, ite_true, held]

def Complete (q : TargetPlace) : Prop :=
  q.current = none ∧ q.place.steps.all isKept = true

private theorem completeStep {q : ResolvedPlace} {a : StepR String} {os : List SiteOffset} {ty : Option MT}
    (old : Complete q.toTargetPlace) (step : isKept a = true) :
    Complete (q.step a os ty).toTargetPlace := by
  simp [Complete, ResolvedPlace.step, old.1, old.2, step]

private theorem cellKept (ty : Option MT) : (siteRangeKind (sequenceCell ty)).isSome = true := by
  unfold sequenceCell
  split <;> rfl

private theorem completeSteps {d : FnReads} {p : SPos} {entry : Bool} {start result : ResolvedPlace}
    {steps : List Tree} (read : d.selectSteps p entry start steps = some result)
    (old : Complete start.toTargetPlace) : Complete result.toTargetPlace := by
  induction steps generalizing start with
  | nil =>
    rw [FnReads.selectSteps] at read
    cases read
    exact old
  | cons s rest ih =>
    rw [FnReads.selectSteps] at read
    split at read
    · obtain ⟨⟨i, ty⟩, _, more⟩ := Option.bind_eq_some_iff.mp read
      exact ih more (completeStep old rfl)
    · split at read
      · exact ih read (completeStep old (cellKept _))
      · contradiction
    · split at read
      · split at read
        · exact ih read (completeStep old (cellKept _))
        · contradiction
      · contradiction

private theorem completeRead {d : FnReads} {p : SPos} {t : Tree} {entry : Bool}
    {target : Option TargetPlace} {result : ResolvedPlace}
    (read : d.readFrom p t target entry = some result)
    (old : ∀ q, target = some q → Complete q) : Complete result.toTargetPlace := by
  unfold FnReads.readFrom at read
  split at read
  · obtain ⟨r, _, steps⟩ := Option.bind_eq_some_iff.mp read
    split at steps
    · cases steps
      exact ⟨rfl, rfl⟩
    · split at steps
      · obtain ⟨q, base, more⟩ := Option.bind_eq_some_iff.mp steps
        exact completeSteps more (old q base)
      · split at steps <;> first | contradiction | exact completeSteps steps ⟨rfl, rfl⟩
  · contradiction

private theorem completeSelection {d : FnReads} {p : SPos} {r : String} {t : Formation}
    {target : Option TargetPlace} {result : ResolvedPlace}
    (read : d.selection p r t target = some result)
    (old : ∀ q, target = some q → Complete q) : Complete result.toTargetPlace := by
  cases t with
  | ordinary place =>
    cases place with
    | none => simp [FnReads.selection] at read
    | some tree =>
      change d.readFrom p tree target = some result at read
      exact completeRead read old
  | payload base v j =>
    unfold FnReads.selection at read
    obtain ⟨q, path, rfl⟩ := Option.map_eq_some_iff.mp read
    exact completeStep (completeRead path old) rfl
  | state =>
    simp only [FnReads.selection, Option.some.injEq] at read
    subst result
    exact ⟨rfl, rfl⟩

/-- A whole path never uses a shortened header anchor. Follow each
projection's input back to its own defining turn on the same execution. -/
theorem _root_.Kernel.Ledger.OnPrefix.wholePath
    {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    {d : FnReads} {a : ActId} {r : String} {q : TargetPlace}
    (path : ((history (ms n)).now d a r).whole = some q) :
    q.current = none ∧ q.place.steps.all isKept = true := by
  induction n using Nat.strongRecOn generalizing d a r q with
  | ind n ih =>
    rcases (h.wholeOrigin path).2 with param | ⟨i, lt, f, w, tree, _, _, forms, bound⟩
    · subst q
      exact ⟨rfl, rfl⟩
    dsimp only [RefFlow.binds] at bound
    simp only [forms] at bound
    obtain ⟨resolved, read, counted⟩ := Option.bind_eq_some_iff.mp bound
    unfold TargetPlace.counted at counted
    obtain ⟨ns, _, eq⟩ := Option.map_eq_some_iff.mp counted
    subst q
    change Complete resolved.toTargetPlace
    apply completeSelection read
    intro base found
    obtain ⟨e, fromName, whole⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨name, _, eq⟩ := Option.map_eq_some_iff.mp fromName
    subst e
    change ((history (ms i)).now w.reads f.act name).whole = some base at whole
    exact ih i lt (h.cut (Nat.le_of_lt lt)) whole

/-- Compare a site lookup with the native renewal in the owning activation.
Both stores for the walk use the launch frame's names. The ledger at the
incoming turn suffices to interpret the offsets, even after a transfer. -/
theorem liveTarget {T : Type} {tc : TypeCells T} {rt : Root → Option T} {holes : List Place}
    {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n i : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    (le : i ≤ n) (g f : Frame SourcePt) (w : RefFlow) (loop : SPos) (r : String)
    (e : LastBound) (q : TargetPlace) (v : Valuation) (x : Sel)
    (incoming : (history (ms i)).now w.reads g.act r = e)
    (owner : homeIn f.point.inside f.act r = g.act)
    (entry : (launchLedger c env (ms n) f history).headers f.act (targetName loop r) = some e)
    (path : e.whole = some q)
    (numbers : offsetValues (q.offsets.map (launchOffset (history (ms i)) g.act)) = some v)
    (held : ((ms i).store.root? (.binding g.act r)).bind Held.sel? = some x)
    (formed : shapedAlong siteCells v (launchStore (ms i) f) f.act q.place = true)
    (first : concretize siteCells v (launchStore (ms i) f) f.act q.place =
      some (named (LaunchFrame.rename f) x))
    (live : Live tc rt holes v (launchStore (ms i) f) (siteLaunchStore c env (ms n) f history)
      f.act q.place (named (LaunchFrame.rename f) x))
    (saved : Preserved tc rt (launchStore (ms i) f) (siteLaunchStore c env (ms n) f history)
      f.act q.place.root (named (LaunchFrame.rename f) x))
    (k : Nat) (G : TargetMap) :
    (siteReading c env history).targets (ms n) f (0, targetName loop r) =
      (TargetIdentities.renew k (ms i).store g.act G (k, r)).map (named (LaunchFrame.rename f)) := by
  have whole := path
  rw [← incoming] at whole
  obtain ⟨⟨ns, literals⟩, _⟩ := (h.cut le).wholeOrigin whole
  let L := launchLedger c env (ms n) f history
  change L.headers f.act (targetName loop r) = some e at entry
  have read : offsetValues (q.offsets.map (launchOffset L f.act)) = some v := by
    rw [literals, List.map_map] at numbers ⊢
    exact numbers
  have kept := ((h.cut le).wholePath whole).2
  have shape := liveShape live kept saved formed first
  have last := replay kept saved.root shape first
  have renewed := arrival (ms i) f r k G
  rw [owner, held] at renewed
  change headerTarget L (siteLaunchStore c env (ms n) f history) f.act (targetName loop r) = _
  calc
    _ = TargetIdentities.renew k (launchStore (ms i) f) f.act G (k, r) := by
      rw [← renewed]
      simp only [headerTarget, entry, Option.bind_some, path, read, last, Option.map_some]
    _ = _ := by
      rw [← renewed]
      simp only [TargetIdentities.renew, ite_true, held]

#print axioms liveTarget

end Kernel.LaunchTarget
