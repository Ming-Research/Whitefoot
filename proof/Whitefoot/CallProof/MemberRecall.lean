module

public import Whitefoot.CallProof.KeptPaths
public import Whitefoot.MemberSelections
public import Whitefoot.MemberRowsProof
public import Whitefoot.RowStops

/-!
# A call's reference bindings during an in-order run

Keep the names at the call for both stores. An exchange can put the
source binding in a waiting member, so test the activation after naming
the root, but look up the binding in the original stores.
-/

@[expose] public section


namespace Kernel.CallProof

private theorem referenceNamed {g : Root → Root} (inj : ∀ a b, g a = g b → a = b)
    (s : Store) (r : Root) : (s.renamed g).holdsReference (g r) = s.holdsReference r := by
  unfold Store.holdsReference
  rw [Store.root?_renamed inj]
  cases s.root? r with
  | none => rfl
  | some h => cases h <;> rfl

/-- Read a source binding through its physical name at the call. This
includes ranges with no elements and references carrying selectors. -/
theorem recallBinding (m : Machine SourcePt) (now : Store) (act : ActId) (r : Root) (x : String)
    (named : viewNames m.running r = .binding act x) :
    ((m.store.renamed (viewNames m.running)).recall (now.renamed (viewNames m.running)) act).root?
      (.binding act x) =
    (if m.store.holdsReference r || now.holdsReference r then m.store.root? r else now.root? r).map
      (Held.renamed (viewNames m.running)) := by
  have inj := viewNames_injective m.running
  rw [recall_root, Store.recalls, beq_self_eq_true, Bool.true_and, ← named,
    referenceNamed inj, referenceNamed inj, Store.root?_renamed inj, Store.root?_renamed inj]
  split <;> rfl

/-- Roots outside the calling activation keep their current contents. -/
theorem recallCurrent (m : Machine SourcePt) (now : Store) (act : ActId) (r : Root)
    (other : ∀ x, viewNames m.running r ≠ .binding act x) :
    ((m.store.renamed (viewNames m.running)).recall (now.renamed (viewNames m.running)) act).root?
      (viewNames m.running r) = (now.root? r).map (Held.renamed (viewNames m.running)) := by
  rw [recall_root, ite_eq_right, Store.root?_renamed (viewNames_injective m.running)]
  cases h : viewNames m.running r with
  | binding a x =>
    have ne : a ≠ act := fun e => other x (by rw [h, e])
    simp [Store.recalls, ne]
  | _ => simp [Store.recalls]

#print axioms recallBinding
#print axioms recallCurrent

/-- The saved parameter belongs to the function activation. A member
copy of the current variable may already hold another reference. -/
theorem recallParameter (m : Machine SourcePt) (act : ActId) (x : String)
    (named : viewNames m.running (.binding act (entryName x)) = .binding act (entryName x))
    {u : Sel} (selected : rootSel m.store act (.refParam x) = some u) :
    ∃ viewed : Sel, viewed.capture [] = (u.capture []).renamed (viewNames m.running) ∧
      ∀ now : Store, rootSel ((m.store.renamed (viewNames m.running)).recall
        (now.renamed (viewNames m.running)) act) act (.refParam x) = some viewed := by
  refine ⟨MemberSelections.renamed (viewNames m.running) u, MemberSelections.capture u, ?_⟩
  intro now
  rw [rootSel_recall]
  have read := Store.root?_renamed (viewNames_injective m.running) m.store
    (.binding act (entryName x))
  rw [named] at read
  simp only [rootSel, read]
  simp only [rootSel] at selected
  cases h : m.store.root? (.binding act (entryName x)) with
  | none => simp [h] at selected
  | some v =>
    cases v <;> simp [h] at selected
    all_goals subst u; rfl

#print axioms recallParameter

theorem callerFixed (xs : List (ActId × MemberAt)) (a : ActId) (x : String)
    (away : ∀ y ∈ xs, a ≠ y.2.base ∧ a ≠ y.2.home y.1 x) :
    viewNames xs (.binding a x) = .binding a x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨base, other⟩ := away y List.mem_cons_self
    have same : y.2.exchange y.1 (.binding a x) = .binding a x := by
      simp [MemberAt.exchange, swapOwner, base, other]
    change viewNames ys (y.2.exchange y.1 _) = _
    rw [same]
    exact ih fun z hz => away z (List.mem_cons_of_mem _ hz)

#print axioms callerFixed

/-- In a direct call whose saved parameter is outside the exchanges,
the actual entry supplies both the selection and its keys. A suffix
still has to walk the later store, even when its root is fixed. -/
theorem directParameterPath {T : Type} [DecidableEq T] (tc : TypeCells T) (val : Valuation)
    (m : Machine SourcePt) (g : Frame SourcePt) (a : ActId) (x : String)
    (direct : g.point.callAct? = some a)
    (away : ∀ y ∈ m.running, a ≠ y.2.base ∧ a ≠ y.2.home y.1 (entryName x))
    (u : Sel) (keys : List Place)
    (entry : m.store.root? (.binding a (entryName x)) = some (u.capture keys)) :
    ∃ viewed : Sel, viewed.capture [] = (u.capture []).renamed (viewNames m.running) ∧
      ∀ now : Store,
        let names := viewNames m.running
        let s := (m.store.renamed names).recall (now.renamed names) g.readAct
        s.root? (.binding g.readAct (entryName x)) = some ((u.capture keys).renamed names) ∧
        ∀ (ts : List (StepR T)) (z : Sel),
          (⟨.refParam x, ts⟩ : RPlace T).Stands tc val s g.readAct z ↔
            .deref ∉ ts ∧ stepsFrom tc val s viewed ts = some z := by
  have read : g.readAct = a := by
    change g.point.callAct?.getD ((g.point.inside.map (·.base)).getD g.act) = a
    simp [direct]
  rw [read]
  have named := callerFixed m.running a (entryName x) away
  have sel : rootSel m.store a (.refParam x) = some u := by
    simp only [rootSel, entry]
    cases u <;> rfl
  obtain ⟨viewed, capture, root⟩ := recallParameter m a x named sel
  refine ⟨viewed, capture, fun now => ⟨?_, ?_⟩⟩
  · have ref : m.store.holdsReference (.binding a (entryName x)) = true := by
      unfold Store.holdsReference
      rw [entry]
      cases u <;> rfl
    rw [recallBinding m now a _ _ named]
    simp [ref, entry]
  · intro ts z
    constructor
    · intro stands
      obtain ⟨nd, start, found, walk⟩ := steps_of_stands stands
      obtain rfl := Option.some.inj (found.symm.trans (root now))
      exact ⟨nd, walk⟩
    · exact fun h => stands_of_steps h.1 (root now) h.2

#print axioms directParameterPath

/-- The exact roots in the call probes need no later storage premise.
A parameter root denotes the saved entry even after a rebind. -/
theorem memberRootKept {T : Type} [DecidableEq T] (o : OverlapAt T)
    (val : Valuation) (targets : Nat × String → Option Sel)
    (m : Machine SourcePt) (g : Frame SourcePt) (a : CodePath) (r : SRoot)
    (resolved : o.resolve a = some (.path ⟨r, []⟩))
    {viewed initial : Sel}
    (selected : o.selected val (m.store.renamed (viewNames m.running)) g.readAct targets a =
      some initial) (pre : viewed.IsPrefix initial) (now : Store) :
    let names := viewNames m.running
    let s := (m.store.renamed names).recall (now.renamed names) g.readAct
    ∃ l later, o.resolve a = some l ∧
      l.heldAt o.tc val s g.readAct targets = true ∧
      l.targetHeld o.tc val s g.readAct targets = true ∧
      l.select o.tc val s g.readAct targets = some later ∧ viewed.IsPrefix later := by
  unfold OverlapAt.selected at selected
  rw [resolved] at selected
  change rootSel (m.store.renamed (viewNames m.running)) g.readAct r = some initial at selected
  refine ⟨_, initial, resolved, rfl, rfl, ?_, pre⟩
  exact (rootSel_recall (m.store.renamed (viewNames m.running))
    (now.renamed (viewNames m.running)) g.readAct r).trans selected

#print axioms memberRootKept

/-- Read the saved argument and the current reference at the same call.
Only the current name can be supplied by a waiting member. The two
captures need not agree in target, range base or selectors. -/
theorem memberEntryKept {T : Type} [DecidableEq T] (o : OverlapAt T)
    (val : Valuation) (targets : Nat × String → Option Sel)
    (m : Machine SourcePt) (g : Frame SourcePt) (a : CodePath) (x : String)
    (resolved : o.resolve a = some (.path ⟨.refParam x, []⟩))
    (fixed : viewNames m.running (.binding g.readAct (entryName x)) =
      .binding g.readAct (entryName x))
    (owner : ActId) (named : viewNames m.running (.binding owner x) = .binding g.readAct x)
    (original current : Sel) (ks cs : List Place)
    (saved : m.store.root? (.binding g.readAct (entryName x)) = some (original.capture ks))
    (live : m.store.root? (.binding owner x) = some (current.capture cs)) (now : Store) :
    let names := viewNames m.running
    let s := (m.store.renamed names).recall (now.renamed names) g.readAct
    s.root? (.binding g.readAct x) = some ((current.capture cs).renamed names) ∧
    s.root? (.binding g.readAct (entryName x)) = some ((original.capture ks).renamed names) ∧
    ∃ l later, o.resolve a = some l ∧
      l.heldAt o.tc val s g.readAct targets = true ∧
      l.targetHeld o.tc val s g.readAct targets = true ∧
      l.select o.tc val s g.readAct targets = some later ∧
      (MemberSelections.renamed names original).IsPrefix later := by
  have ref (r : Root) (u : Sel) (keys : List Place)
      (h : m.store.root? r = some (u.capture keys)) : m.store.holdsReference r = true := by
    unfold Store.holdsReference
    rw [h]
    cases u <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [recallBinding m now _ _ _ named]
    simp [ref _ current cs live, live]
  · rw [recallBinding m now _ _ _ fixed]
    simp [ref _ original ks saved, saved]
  · have read := Store.root?_renamed (viewNames_injective m.running) m.store
      (.binding g.readAct (entryName x))
    rw [fixed, saved] at read
    refine memberRootKept o val targets m g a (.refParam x) resolved ?_
      (Sel.IsPrefix.refl (MemberSelections.renamed (viewNames m.running) original)) now
    unfold OverlapAt.selected
    rw [resolved]
    change rootSel (m.store.renamed (viewNames m.running)) g.readAct (.refParam x) = _
    simp only [rootSel, read]
    cases original <;> rfl

#print axioms memberEntryKept

/-- Advance the later-selection part of MemberCalls. Both sides use the
exchange at the call, including after another member has returned. -/
theorem memberPathStep {T : Type} [DecidableEq T] (o : OverlapAt T)
    (val : Valuation) (targets : Nat × String → Option Sel)
    (m : Machine SourcePt) (g : Frame SourcePt) (a : CodePath) (now next : Store)
    (viewed : Sel) :
    let names := viewNames m.running
    let recalledStore := fun s : Store => (m.store.renamed names).recall (s.renamed names) g.readAct
    let stands := fun s : Store => ∃ l later, o.resolve a = some l ∧
      l.heldAt o.tc val (recalledStore s) g.readAct targets = true ∧
      l.targetHeld o.tc val (recalledStore s) g.readAct targets = true ∧
      l.select o.tc val (recalledStore s) g.readAct targets = some later ∧ viewed.IsPrefix later
    (∀ l, o.resolve a = some l → PlainSteps l.allSteps) →
    (∀ l, o.resolve a = some l → ∀ (p : Loc T) (step : StepR T) (ts : List (StepR T)) (w : Place),
      ((p.extend [step]).extend ts = l ∨ (p.extend [step]).extend ts = .path l.known) →
      step.readsStorage = true →
      p.select o.tc val (recalledStore now) g.readAct targets = some (.one w) →
      Store.KeepsStorage o.tc (recalledStore now) (recalledStore next) w) →
    stands now → stands next := by
  intro names recalledStore stands plain kept current
  obtain ⟨l, x, res, held, target, sel, pre⟩ := current
  obtain ⟨h, t, y, hy, grows⟩ := recalled_keeps (before := m.store.renamed names)
    (s := now.renamed names) (u := next.renamed names) (act := g.readAct)
    (plain l res) (kept l res) held target sel pre
  exact ⟨l, y, res, h, t, hy, grows⟩

#print axioms memberPathStep

/-- Start at the actual successor. Reuse the calling frame's reading
through the interval, including steps where the caller is waiting. -/
theorem memberPathAlong {T : Type} [DecidableEq T] (o : OverlapAt T)
    (val : Valuation) (targets : Nat × String → Option Sel)
    (ms : Nat → Machine SourcePt) (j n : Nat) (g : Frame SourcePt)
    (a : CodePath) (viewed : Sel) :
    let names := viewNames (ms j).running
    let recalledStore := fun t : Nat =>
      ((ms j).store.renamed names).recall ((ms t).store.renamed names) g.readAct
    let stands := fun t : Nat => ∃ l later, o.resolve a = some l ∧
      l.heldAt o.tc val (recalledStore t) g.readAct targets = true ∧
      l.targetHeld o.tc val (recalledStore t) g.readAct targets = true ∧
      l.select o.tc val (recalledStore t) g.readAct targets = some later ∧ viewed.IsPrefix later
    (∀ l, o.resolve a = some l → PlainSteps l.allSteps) →
    stands (j + 1) →
    (∀ t, j < t → t < n → stands t → ∀ l, o.resolve a = some l →
      ∀ (p : Loc T) (step : StepR T) (ts : List (StepR T)) (w : Place),
      ((p.extend [step]).extend ts = l ∨ (p.extend [step]).extend ts = .path l.known) →
      step.readsStorage = true →
      p.select o.tc val (recalledStore t) g.readAct targets = some (.one w) →
      Store.KeepsStorage o.tc (recalledStore t) (recalledStore (t + 1)) w) →
    ∀ t, j < t → t ≤ n → stands t := by
  intro names recalledStore stands plain first kept t
  induction t with
  | zero => intro h; exact False.elim (Nat.not_lt_zero _ h)
  | succ t ih =>
    intro after le
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ after) with eq | lt
    · subst t; exact first
    have prior := ih lt (Nat.le_of_lt le)
    exact memberPathStep o val targets (ms j) g a (ms t).store (ms (t + 1)).store viewed
      plain (kept t lt le prior) prior

#print axioms memberPathAlong

theorem handBackStop (w : MemberAt) (a : ActId) {reach : StrandReach} {s : Store}
    {es : List RowEvent} {why : String} (stop : execRow reach (w.handBack a) s es = .stuck why) :
    stuckOwner why = some .ownership := by
  have ends : RowEnds (fun ctl => ctl = .ret []) (fun _ => False) (w.handBack a) :=
    w.handBack_ends a rfl
  exact (ends.stuck stop).resolve_left id

#print axioms handBackStop

end Kernel.CallProof
