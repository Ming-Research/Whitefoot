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
    {physical : Place} {b q : Machine SourcePt} {k : InOrder.Kept}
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

#print axioms headerReadKind
#print axioms headerAttemptAt

end Kernel.MemberEntry
