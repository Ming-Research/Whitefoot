module

public import Whitefoot.SafetyProof.HeaderProjection
public import Whitefoot.StatementFrames

/-! # The preparation attempt at a particular counted header read -/

@[expose] public section

namespace Kernel.MemberEntry

variable {T : Type} [DecidableEq T] {c : Ctx T} {a : AState T} {node : Node T}

private theorem preparationIndex (kw : ReadWidths) (ctx : Ctx T) (start : Nat) (state : AState T)
    (past : List String) (x : String) (rest : List String) :
    (nodeAccessesFrom kw ctx start state ((past ++ x :: rest).map Ev.prepareRef))[past.length]? =
      some ⟨.read, [bindingLoc x], false, none, some (.preparation x)⟩ := by
  induction past generalizing state start with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append, List.map_cons, nodeAccessesFrom, List.length_cons]
    exact ih (start + 1) (evStep ctx state (.prepareRef y)).1

/-- Count accesses, not events. The header node itself does not consist
of preparations. Only its appended suffix has that form. -/
theorem headerAttemptAt {R : Realized (Started SiteCode) SourcePt T}
    {m : Machine SourcePt} {st : Strand SourcePt} {f : Frame SourcePt}
    {past rest : List String} {x : String} {p : Place} {next : Held → Row SourcePt}
    {events : List RowEvent} {v : Held}
    (checks : StatementAttempts R m st f c a node)
    (names : R.headerNames m f = past ++ x :: rest)
    (cut : RowPrefix st.reach (R.statementRow m f) (R.statementStore m)
      (.read p next) (R.statementStore m) events)
    (offset : (RowEvent.accesses events).length =
      (nodeAccesses (keyWidths (R.val m f)) c a node.evs).length + past.length)
    (get : (R.statementStore m).get? (p.redirectBy st.reach.redirect) = some v) :
    p.redirectBy st.reach.redirect = Place.binding (m.statementFrame f).readAct x ∧
      v.targets.isSome = true := by
  have all := cut.attemptsAll checks.1
  rw [Row.attemptsAll] at all
  have here := (Bool.and_eq_true_iff.mp all).1
  unfold attemptRealizes at here
  simp only [Row.attempt, Bool.and_eq_true] at here
  obtain ⟨sa, index, fits⟩ := any_witness here.2
  simp only [Bool.and_eq_true] at fits
  have held := fits.1.1.2
  simp only [offset, names, Node.preparing] at index
  unfold nodeAccesses at index
  rw [nodeAccessesFrom_append, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, preparationIndex] at index
  obtain rfl := Option.some.inj index
  simp only [accessHeld, Option.all_some, Bool.and_eq_true, beq_iff_eq] at held
  obtain ⟨⟨_, place⟩, shape⟩ := held
  change p.redirectBy st.reach.redirect = Place.binding (m.statementFrame f).readAct x at place
  rw [place] at get
  change (R.statementStore m).root? (.binding (m.statementFrame f).readAct x) = some v at get
  rw [get] at shape
  refine ⟨place, ?_⟩
  cases v with
  | owned _ => exact Bool.noConfusion (show false = true from shape)
  | ref _ _ | range _ _ _ => rfl

/-- Read the classification back at the physical home. The same cut
provides the holder check, even if the next read stops. -/
theorem headerReadKind {R : Realized (Started SiteCode) SourcePt T}
    {m : Machine SourcePt} {st : Strand SourcePt} {f : Frame SourcePt}
    {past rest : List String} {x : String} {p : Place} {next : Held → Row SourcePt}
    {events : List RowEvent} {v : Held}
    (checks : StatementAttempts R m st f c a node)
    (names : R.headerNames m f = past ++ x :: rest)
    (cut : RowPrefix st.reach (R.statementRow m f) (R.statementStore m)
      (.read p next) (R.statementStore m) events)
    (offset : (RowEvent.accesses events).length =
      (nodeAccesses (keyWidths (R.val m f)) c a node.evs).length + past.length)
    {physical : Place} {P : Type} {b q : Machine P} {k : InOrder.Kept}
    {runs : String → Option Bool} {ty : T}
    (sites : R.code.code.sites.isEmpty = false)
    (mapped : physical.renamed (viewNames m.running) = p.redirectBy st.reach.redirect)
    (get : m.store.get? physical = some v)
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ loc h, q.store.get? loc = some h → h.counted)
    (held : ReferenceKinds.HeldSo c.body runs q.store (m.statementFrame f).readAct)
    (decl : c.body.decl? x = some (ty, .ref))
    (word : ∀ h, fitsTy c.tc c.tc.word h = true ↔ h.isInt 64 false = true) :
    DescribeProof.Loop.ReturnValue c.body runs x v ∧
      Kind.admitsAt c.tc (bindingKind c.body runs x) v := by
  have seen : (R.statementStore m).get? (p.redirectBy st.reach.redirect) =
      some (v.renamed (viewNames m.running)) := by
    rw [← mapped, Realized.statementStore, Machine.asStatements, sites]
    exact (Store.get?_renamed (viewNames_injective _) m.store physical).trans (by rw [get]; rfl)
  obtain ⟨place, ref⟩ := headerAttemptAt checks names cut offset seen
  have actual : v.targets.isSome = true := by
    cases v <;> exact ref
  have value : DescribeProof.Loop.ReturnValue c.body runs x v :=
    ⟨⟨ty, decl⟩, headerSelected view carry get actual (mapped.trans place) held decl⟩
  exact ⟨value, value.admits word (headerCounts view carry counts _ _ get)⟩

section
variable {R : Realized (Started SiteCode) SourcePt T} {m : Machine SourcePt} {P : Type} {b q : Machine P}
  {st : Strand SourcePt} {f : Frame SourcePt} {k : InOrder.Kept}
  {base : ActId} {home : String → ActId} {runs : String → Option Bool}

omit [DecidableEq T] in
/-- Move the statement cut only after the corresponding physical read
has succeeded. The statement keeps the renamed value in its argument list. -/
private theorem headerAdvance {x : String} {v : Held} {next : Held → Row SourcePt}
    {events : List RowEvent}
    (sites : R.code.code.sites.isEmpty = false)
    (plain : st.reach.redirect = []) (live : base ∈ (R.statementStore m).acts)
    (mapped : (holderRead st.reach home x).place.renamed (viewNames m.running) =
      Place.binding base x)
    (cut : RowPrefix st.reach (R.statementRow m f) (R.statementStore m)
      (.read (Place.binding base x) next) (R.statementStore m) events)
    (get : m.store.get? (holderRead st.reach home x).place = some v) :
    RowPrefix st.reach (R.statementRow m f) (R.statementStore m)
      (next (v.renamed (viewNames m.running))) (R.statementStore m)
      (events ++ [.access (holderRead st.reach (fun _ => base) x) none]) := by
  have seen : (R.statementStore m).get? (Place.binding base x) =
      some (v.renamed (viewNames m.running)) := by
    rw [← mapped, Realized.statementStore, Machine.asStatements, sites]
    exact (Store.get?_renamed (viewNames_injective _) m.store _).trans (by rw [get]; rfl)
  refine .step cut (.read rfl (headerBindingAllowed plain live seen) ?_)
  rw [holderRead, plain]
  exact seen

/-- The remainder of preparation can be missing a binding. No later
lookup is needed to classify any successful read in the prefix. -/
theorem headerSuffix {past names : List String} {seen : List (String × Held)}
    {events : List RowEvent} {done : List (String × Held) → SourcePt}
    (checks : StatementAttempts R m st f c a node)
    (sites : R.code.code.sites.isEmpty = false)
    (plain : st.reach.redirect = []) (live : base ∈ (R.statementStore m).acts)
    (mapped : ∀ x, (holderRead st.reach home x).place.renamed (viewNames m.running) =
      Place.binding base x)
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ loc h, q.store.get? loc = some h → h.counted)
    (held : ReferenceKinds.HeldSo c.body runs q.store (m.statementFrame f).readAct)
    (word : ∀ h, fitsTy c.tc c.tc.word h = true ↔ h.isInt 64 false = true)
    (decl : ∀ x ∈ names, ∃ ty, c.body.decl? x = some (ty, .ref))
    (listed : R.headerNames m f = past ++ names)
    (cut : RowPrefix st.reach (R.statementRow m f) (R.statementStore m)
      (readRefs (fun _ => base) names seen fun vs => .finish (.goto (done vs)))
      (R.statementStore m) events)
    (offset : (RowEvent.accesses events).length =
      (nodeAccesses (keyWidths (R.val m f)) c a node.evs).length + past.length)
    (saved : List (String × Held)) (next : List (String × Held) → SourcePt) :
    RowAnswers c.tc st.reach (readRefs home names saved fun vs => .finish (.goto (next vs)))
      (names.map (bindingKind c.body runs)) m.store := by
  induction names generalizing past seen events saved with
  | nil => simp [readRefs, RowAnswers]
  | cons x xs ih =>
    rw [readRefs] at cut
    rw [readRefs, List.map_cons, RowAnswers]
    intro v _ get
    obtain ⟨ty, named⟩ := decl x List.mem_cons_self
    have same : (holderRead st.reach home x).place.renamed (viewNames m.running) =
        (Place.binding base x).redirectBy st.reach.redirect := by
      rw [plain]
      exact mapped x
    have kind := headerReadKind checks listed cut offset sites same get view carry counts held named word
    have more := headerAdvance sites plain live (mapped x) cut get
    refine ⟨kind.2, ih (past := past ++ [x]) (fun y hy => decl y (List.mem_cons_of_mem _ hy))
      ?_ more ?_ _⟩
    · simpa only [List.append_assoc, List.singleton_append] using listed
    · simp only [RowEvent.accesses, List.filterMap_append, List.length_append] at offset ⊢
      simp [offset, Nat.add_assoc]

omit [DecidableEq T] in
/-- Determine the preparation list at this occurrence. Both physical
reads are transported to the same statement store before testing the
range. In particular equality of the endpoints leaves the list empty. -/
theorem headerList {fn : SourceFn} {i top : String} {lo hi : Int}
    (sites : R.code.code.sites.isEmpty = false)
    (phase : (m.statementFrame f).point.phase = 2)
    (loop : R.code.code.isLoop (m.statementFrame f).point.fn (m.statementFrame f).point.pos = true)
    (body : R.code.code.base.source.fn? (m.statementFrame f).point.fn = some fn)
    (pair : R.code.code.loopEnds (m.statementFrame f).point.fn (m.statementFrame f).point.pos =
      some (i, top))
    (mapped : ∀ x, (holderRead st.reach home x).place.renamed (viewNames m.running) =
      Place.binding (m.statementFrame f).act x)
    (low : m.store.get? (holderRead st.reach home i).place = some (.owned (.int 64 false lo)))
    (high : m.store.get? (holderRead st.reach home top).place = some (.owned (.int 64 false hi))) :
    R.headerNames m f = if lo < hi then usedRefs fn [(m.statementFrame f).point.pos] else [] := by
  have copy (x : String) (n : Int)
      (get : m.store.get? (holderRead st.reach home x).place = some (.owned (.int 64 false n))) :
      (R.statementStore m).root? (.binding (m.statementFrame f).act x) = some (.owned (.int 64 false n)) := by
    change (R.statementStore m).get? (Place.binding (m.statementFrame f).act x) = _
    rw [← mapped x, Realized.statementStore, Machine.asStatements, sites]
    exact (Store.get?_renamed (viewNames_injective _) m.store _).trans (by rw [get]; rfl)
  by_cases lt : lo < hi <;>
    simp [Realized.headerNames, SiteCode.headerNames, SiteCode.headerRange, phase, loop,
      pair, copy i lo low, copy top hi high, lt, body]

/-- The generated test reads the binder and branches on the hidden
upper bound. Neither whole binding introduces resolution accesses. -/
theorem headerAccessCount (ctx : Ctx T) (state : AState T) (val : Valuation)
    {i top : String} (evs : node.evs = [.read (wholeOf i), .branch (wholeOf top)]) :
    (nodeAccesses (keyWidths val) ctx state node.evs).length = 2 := by
  rw [evs]
  rfl

#print axioms headerList
#print axioms headerAccessCount

/-- The ordinary node accounts for the two endpoints. The statement
attempts cover exactly the extra reads on the nonempty branch. -/
theorem headerAlong {names : List String} {i top : String}
    {next done : Int → Int → List (String × Held) → SourcePt} {leave exit : SourcePt}
    (checks : StatementAttempts R m st f c a node)
    (sites : R.code.code.sites.isEmpty = false)
    (plain : st.reach.redirect = []) (live : base ∈ (R.statementStore m).acts)
    (mapped : ∀ x, (holderRead st.reach home x).place.renamed (viewNames m.running) =
      Place.binding base x)
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ loc h, q.store.get? loc = some h → h.counted)
    (held : ReferenceKinds.HeldSo c.body runs q.store (m.statementFrame f).readAct)
    (word : ∀ h, fitsTy c.tc c.tc.word h = true ↔ h.isInt 64 false = true)
    (decl : ∀ x ∈ names, ∃ ty, c.body.decl? x = some (ty, .ref))
    (two : (nodeAccesses (keyWidths (R.val m f)) c a node.evs).length = 2)
    (source : R.statementRow m f = headerReads (Place.binding base i) (Place.binding base top)
      (fun _ => base) names done exit)
    (listed : ∀ lo hi : Int,
      m.store.get? (holderRead st.reach home i).place = some (.owned (.int 64 false lo)) →
      m.store.get? (holderRead st.reach home top).place = some (.owned (.int 64 false hi)) →
      lo < hi → R.headerNames m f = names)
    (ends : RowAnswers c.tc st.reach (headerReads (Place.binding (home i) i)
      (Place.binding (home top) top) home names next leave)
      [some (.value c.tc.word), some (.value c.tc.word)] m.store) :
    RowAnswers c.tc st.reach (headerReads (Place.binding (home i) i)
      (Place.binding (home top) top) home names next leave)
      (some (.value c.tc.word) :: some (.value c.tc.word) :: names.map (bindingKind c.body runs))
      m.store := by
  have start : RowPrefix st.reach (R.statementRow m f) (R.statementStore m)
      (headerReads (Place.binding base i) (Place.binding base top) (fun _ => base) names done exit)
      (R.statementStore m) [] := by
    rw [← source]
    exact .entry
  unfold headerReads at start
  simp only [headerReads, RowAnswers] at ends ⊢
  intro v allowed low
  obtain ⟨first, more⟩ := ends v allowed low
  refine ⟨first, ?_⟩
  intro w valid high
  refine ⟨(more w valid high).1, ?_⟩
  split
  · rename_i lo hi
    split
    · rename_i lt
      have one := headerAdvance sites plain live (mapped i) start low
      have both := headerAdvance sites plain live (mapped top) one high
      simp only [Held.renamed, ite_eq_left lt] at both
      refine headerSuffix (past := []) checks sites plain live mapped view carry counts held word
        decl (listed lo hi low high lt) both ?_ [] (next lo hi)
      rw [two]
      rfl
    · simp [RowAnswers]
  · simp [RowAnswers]

/-- Apply the checked node at a statement header. Both answers use
the physical store. Only the two word reads use the projected row.
The remaining reads use the statement attempts at their own cuts. -/
theorem headerOnStatement {fn : SourceFn} {i top : String}
    {next done : Int → Int → List (String × Held) → SourcePt} {leave exit : SourcePt}
    {plan : RowWalk T} {kw : KeyWidths} {widths : List Nat}
    {u : StrandReach} {rest : Held → Held → Row P}
    (checks : StatementAttempts R m st f c a node)
    (sites : R.code.code.sites.isEmpty = false)
    (phase : (m.statementFrame f).point.phase = 2)
    (loop : R.code.code.isLoop (m.statementFrame f).point.fn (m.statementFrame f).point.pos = true)
    (body : R.code.code.base.source.fn? (m.statementFrame f).point.fn = some fn)
    (pair : R.code.code.loopEnds (m.statementFrame f).point.fn (m.statementFrame f).point.pos =
      some (i, top))
    (plain : st.reach.redirect = [])
    (mapped : ∀ x, (holderRead st.reach home x).place.renamed (viewNames m.running) =
      Place.binding (m.statementFrame f).act x)
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ loc h, q.store.get? loc = some h → h.counted)
    (held : ReferenceKinds.HeldSo c.body runs q.store (m.statementFrame f).readAct)
    (word : ∀ h, fitsTy c.tc c.tc.word h = true ↔ h.isInt 64 false = true)
    (checked : plan.sound c.tc c.body runs (nodeTape sourceWidths c runs a node) = true)
    (header : plan.header = some (fn, { (m.statementFrame f).point with caller := none }))
    (expanded : expandBlocks (nodeTape sourceWidths c runs a node) widths =
      some (nodeTape kw c runs a node))
    (evs : node.evs = [.read (wholeOf i), .branch (wholeOf top)])
    (source : R.statementRow m f = headerReads (Place.binding (m.statementFrame f).act i)
      (Place.binding (m.statementFrame f).act top) (fun _ => (m.statementFrame f).act)
      (usedRefs fn [(m.statementFrame f).point.pos]) done exit)
    (physical : Code.rowAt R.code f.point f.act = headerReads (Place.binding (home i) i)
      (Place.binding (home top) top) home (usedRefs fn [(m.statementFrame f).point.pos]) next leave)
    (straight : u.redirect = []) (live : (m.statementFrame f).act ∈ q.store.acts)
    (answers : RowAnswers c.tc u
      (.read (Place.binding (m.statementFrame f).act i) fun v =>
        .read (Place.binding (m.statementFrame f).act top) (rest v))
      (nodeTape kw c runs a node) q.store) :
    RowAnswers c.tc st.reach (Code.rowAt R.code f.point f.act) (nodeTape kw c runs a node) m.store ∧
    RowAnswers c.tc st.reach (Code.rowAt R.code f.point f.act)
      (nodeTape kw c runs a (node.preparing (usedRefs fn [(m.statementFrame f).point.pos]))) m.store := by
  have standing : (m.statementFrame f).act ∈ (R.statementStore m).acts := by
    have prior : (m.statementFrame f).act ∈ b.store.acts := (carry.acts _).mpr live
    rw [view] at prior
    rw [Realized.statementStore, Machine.asStatements, sites]
    exact prior
  have words := (headerWords checked header expanded).2
  rw [words] at answers
  rw [physical, preparedTape, words]
  constructor
  · exact headerEndpoints view carry mapped straight live answers
  · refine headerAlong checks sites plain standing mapped view carry counts held word
      (headerKinds checked header).2 (headerAccessCount c a _ evs) source ?_
      (headerEndpoints view carry mapped straight live answers)
    intro lo hi low high lt
    exact (headerList sites phase loop body pair mapped low high).trans (ite_eq_left lt)

#print axioms headerOnStatement
#print axioms headerAlong

end

#print axioms headerSuffix
#print axioms headerReadKind
#print axioms headerAttemptAt

end Kernel.MemberEntry
