import Whitefoot.ReferentOperand
import Whitefoot.OpProof.DomainFailure

/-!
# The value of a referent operand

Follow the row to the operation and then, for an assignment, follow its
continuation to the edge. Neither an access failure nor the control at
that edge can report an operation's Domain failure.
-/

namespace Kernel

theorem referentBinding_referentName (r : String) :
    referentBinding (referentName r) = some r := by
  simp [referentBinding, referentName, String.toList_append,
    show "^".toList = ['^'] by decide]

namespace ReferentOperand

variable {P α β : Type} {R : StrandReach} {keep : Bool}

private theorem different (why : String) (h : why.toList.take 5 ≠ "the d".toList) (sp : String) :
    why ≠ domainFailureText sp := by
  intro eq
  apply h
  rw [eq]
  change (("the domain of " ++ sp ++ "'s row does not hold at its operands").toList.take 5) = _
  rw [String.append_assoc, String.toList_append, List.take_append_of_le_length (by decide)]
  decide

private theorem other {why : String} (h : why.toList.take 5 ≠ "the d".toList) :
    OtherStuck (P := P) (.stuck why) := ⟨why, rfl, different why h⟩

/-- The row either stops before `k` or runs `k` at the store and trace
left by its accesses. The same flag is passed down to every subexpression. -/
private def Through (R : StrandReach) (keep : Bool) (k : α → Row P) (row : Row P) : Prop :=
  ∀ s acc, OtherStuck (execRow R row s acc) ∨
    ∃ x s' acc', (keep = true → s' = s) ∧ execRow R row s acc = execRow R (k x) s' acc'

private theorem doneAt {k : α → Row P} (x : α) : Through R keep k (k x) :=
  fun _ _ => .inr ⟨x, _, _, fun _ => rfl, rfl⟩

private theorem outside {k : α → Row P} {why : String}
    (h : why.toList.take 5 ≠ "the d".toList) : Through R keep k (.outside why) := by
  intro s acc
  rw [execRow]
  exact .inl (other h)

private theorem via {k : α → Row P} {g : β → Row P} {row : Row P}
    (first : Through R keep g row) (next : ∀ y, Through R keep k (g y)) :
    Through R keep k row := by
  intro s acc
  rcases first s acc with stop | ⟨y, u, es, hu, eq⟩
  · exact .inl stop
  rw [eq]
  rcases next y u es with stop | ⟨x, v, fs, hv, eq'⟩
  · exact .inl stop
  exact .inr ⟨x, v, fs, fun h => (hv h).trans (hu h), eq'⟩

private theorem readAt (R : StrandReach) (p : Place) (k : Held → Row P) (s : Store) (acc : List RowEvent) :
    OtherStuck (execRow R (.read p k) s acc) ∨
      ∃ h es, s.get? (p.redirectBy R.redirect) = some h ∧
        execRow R (.read p k) s acc = execRow R (k h) s es := by
  rw [execRow]
  split
  · rename_i h _ got
    exact .inr ⟨h, _, got, rfl⟩
  · left
    apply other
    decide

private theorem reading {p : Place} {g : Held → Row P} {k : α → Row P}
    (next : ∀ h, Through R keep k (g h)) : Through R keep k (.read p g) := by
  intro s acc
  rcases readAt R p g s acc with stop | ⟨h, es, _, eq⟩
  · exact .inl stop
  rw [eq]
  exact next h s es

private theorem consuming {p : Place} {k : Held → Row P} (move : keep ≠ true) :
    Through R keep k (.consume p k) := by
  intro s acc
  rw [execRow]
  split
  · rename_i h s' _ _ _
    exact .inr ⟨h, s', _, fun h => (move h).elim, rfl⟩
  · left
    apply other
    decide

private theorem literalFailure {t : Tok} {why : String} (h : literalValue t = .error why) :
    why.toList.take 5 ≠ "the d".toList := by
  unfold literalValue at h
  (repeat' split at h) <;> cases h <;> decide

/-- The induction follows `withAtom`, `withPlace` and `withSteps` together.
Only a move consumes. Both sorts of subscript recurse through the offset. -/
private theorem paths (prm : Params) (src : Source) (act : ActId) (scope : List (String × String))
    (R : StrandReach) (keep : Bool) (fuel : Nat) :
    (∀ a (k : Held → Row P), (keep = true → atomKeepsStore fuel a = true) →
      Through R keep k (withAtom prm src act scope fuel a k)) ∧
    (∀ p (k : Place → Row P), (keep = true → placeKeepsStore fuel p = true) →
      Through R keep k (withPlace prm src act scope fuel p k)) ∧
    (∀ p ss (k : Place → Row P), (keep = true → stepsKeepStore fuel ss = true) →
      Through R keep k (withSteps prm src act scope fuel p ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps] <;> apply outside <;> decide
  | succ n ih =>
    obtain ⟨atom, place, steps⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro a k safe
      rw [withAtom]
      split
      · split
        · exact doneAt _
        · rename_i why err
          exact outside (literalFailure err)
      · rename_i t p kids
        have move : keep ≠ true := by
          intro h
          simpa [atomKeepsStore, kids] using safe h
        exact via (place p _ (fun h => (move h).elim)) (fun _ => consuming move)
      · rename_i x p kids
        refine via (place p (fun q => k (.ref q)) ?_) (fun q => doneAt (Held.ref q))
        intro h
        simpa only [atomKeepsStore, kids] using safe h
      · refine via (place _ _ ?_) (fun _ => reading (fun v => doneAt v))
        intro h
        have ok := safe h
        rw [atomKeepsStore] at ok
        split at ok <;> grind
      · apply outside; decide
    · intro p k safe
      rw [withPlace]
      split
      · rename_i x ss kids
        split
        · apply steps
          intro h
          simpa only [placeKeepsStore, kids, List.tail_cons] using safe h
        · apply outside
          change ("the name " ++ x.text ++ " is not in scope").toList.take 5 ≠ _
          rw [String.append_assoc, String.toList_append, List.take_append_of_le_length (by decide)]
          decide
      · apply outside; decide
    · intro p ss k safe
      cases ss with
      | nil => rw [withSteps]; exact doneAt _
      | cons s rest =>
        have tail (h : keep = true) : stepsKeepStore n rest = true := by
          have ok := safe h
          rw [stepsKeepStore.eq_def] at ok
          exact (Bool.and_eq_true_iff.mp ok).1
        rw [withSteps]
        split
        · split
          · exact steps _ _ _ tail
          · apply outside; decide
        · split
          · exact steps _ _ _ tail
          · apply outside; decide
        · rename_i t kids
          apply reading
          intro held
          cases held with
          | owned => apply outside; decide
          | ref q => exact steps q rest k tail
          | range base elems =>
            cases rest with
            | nil => apply outside; decide
            | cons s' more =>
              dsimp only
              split
              · rename_i tok a ts sub
                split
                · apply outside; decide
                split
                · apply outside; decide
                have offsets (h : keep = true) :
                    atomKeepsStore n a = true ∧ stepsKeepStore n more = true := by
                  have ok := safe h
                  simp only [stepsKeepStore, kids, sub, Bool.and_eq_true] at ok
                  exact ok.2
                refine via (atom a _ (fun h => (offsets h).1)) ?_
                intro i
                split
                · split
                  · exact steps _ _ _ (fun h => (offsets h).2)
                  · apply outside; decide
                · apply outside; decide
              · apply outside; decide
        · split
          · apply outside; decide
          refine via (atom _ _ ?_) ?_
          · intro h
            have ok := safe h
            rw [stepsKeepStore.eq_def] at ok
            have offset := (Bool.and_eq_true_iff.mp ok).2
            split at offset <;> grind
          · intro i
            split
            · exact steps _ _ _ tail
            · apply outside; decide
        · apply outside; decide

/-- A single referent step has precisely two reads, with no intervening
write. The whole referent must be a plain reference's target. -/
private theorem referent (prm : Params) (src : Source) (act : ActId) (scope : List (String × String))
    (fuel : Nat) (b : Tree) (k : Held → Row P) (R : StrandReach) (s : Store) (acc : List RowEvent)
    (r : String) (site : referentAtom? scope b = some r) :
    let res := execRow R (withAtom prm src act scope fuel b k) s acc
    OtherStuck res ∨ ∃ q h,
      s.get? ((Place.binding act r).redirectBy R.redirect) = some (.ref q) ∧
      s.get? (q.redirectBy R.redirect) = some h ∧
      res = execRow R (k h) s
        ((acc ++ [.access { kind := .read, place := (Place.binding act r).redirectBy R.redirect } none]) ++
          [.access { kind := .read, place := q.redirectBy R.redirect } none]) := by
  unfold referentAtom? at site
  split at site <;> try contradiction
  rename_i name x suffix kids
  split at site <;> try contradiction
  rename_i tok step
  dsimp only
  cases fuel with
  | zero => rw [withAtom, execRow]; left; apply other; decide
  | succ n =>
    by_cases borrow : name = "borrow_expr"
    · subst name
      cases n <;> simp only [withAtom, kids, withPlace, step, execRow] <;>
        left <;> apply other <;> decide
    have plain : withAtom prm src act scope (n + 1) b k =
        withPlace prm src act scope n (.node name [.node "pbase" [.leaf x], suffix])
          (fun p => .read p k) := by
      rw [withAtom, kids]
      split <;> first | rfl | grind
    rw [plain]
    cases n with
    | zero => rw [withPlace, execRow]; left; apply other; decide
    | succ n =>
      simp only [withPlace, Tree.kids, site]
      cases n with
      | zero => rw [withSteps, execRow]; left; apply other; decide
      | succ n =>
        simp only [withSteps, step]
        rw [execRow]
        split
        · rename_i held _ ref
          cases held with
          | owned | range => rw [execRow]; left; apply other; decide
          | ref q =>
            cases n with
            | zero =>
              simp only [derefStep, withSteps, execRow]
              left; apply other; decide
            | succ n =>
              simp only [derefStep, withSteps]
              rw [execRow]
              split
              · rename_i h _ got
                exact .inr ⟨q, h, ref, got, rfl⟩
              · left; apply other; decide
        · left; apply other; decide

end ReferentOperand

open ReferentOperand

theorem infixReadsReferent : InfixReadsReferent := by
  intro P prm src act scope fuel e a op b k R s acc r kids site
  let app := fun (x y : Held) =>
    match ownedAll [x, y] with
    | some vs => fromResult (prm.operation (String.join (op.tokens.map Tok.text)) [] vs) k
    | none => Row.outside "an operation on a reference"
  let right := fun x => withAtom prm src act scope fuel b (app x)
  have row : withExpr prm src act scope fuel e k = withAtom prm src act scope fuel a right := by
    simp only [withExpr, kids, withAtoms, right, app]
    rfl
  dsimp only
  rw [row]
  rcases (paths (P := P) prm src act scope R (atomKeepsStore fuel a) fuel).1 a right id s acc with
    stop | ⟨x, u, es, same, first⟩
  · exact .inl stop
  rw [first]
  rcases referent prm src act scope fuel b (app x) R u es r site with
    stop | ⟨q, y, ref, got, second⟩
  · exact .inl stop
  dsimp only [right]
  rw [second]
  cases x <;> cases y <;>
    try (left; simp only [app, ownedAll, Option.map, execRow]; apply other; decide)
  rename_i va vb
  refine .inr ⟨va, u, q, vb, same, ref, got, ?_⟩
  simp only [app, ownedAll, Option.map]
  cases opResult : prm.operation (String.join (op.tokens.map Tok.text)) [] [va, vb] with
  | error why => exact .inl ⟨why, rfl, rfl⟩
  | ok v => exact .inr ⟨v, _, rfl, rfl⟩

namespace ReferentOperand

variable {P : Type}

/-- Where the row can report this stop, including through its control
after the accesses are complete. -/
private def Reports (sp : String) : RowResult P → Prop
  | .stuck why => why = domainFailureText sp
  | .ok _ _ ctl => ∃ env m st f callers accs eff,
      applyControl env m st f callers ctl accs eff = .stop (.stuck (domainFailureText sp))

private theorem other_not_report {res : RowResult P} (h : OtherStuck res) (sp : String) :
    ¬ Reports sp res := by
  obtain ⟨why, rfl, ne⟩ := h
  exact ne sp

private theorem reportRow (c : SourceCodeK) (env : Env) (m : Machine SourcePt)
    (st : Strand SourcePt) (f : Frame SourcePt) (callers : List (Frame SourcePt)) (sp : String)
    (frames : st.frames = f :: callers)
    (stop : rowStep c env m st = .stop (.stuck (domainFailureText sp))) :
    Reports sp (execRow st.reach (Code.rowAt c f.point f.act) m.store []) := by
  unfold rowStep at stop
  rw [frames] at stop
  cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
  | stuck why =>
    simp only [hr, StrandStep.stop.injEq, Stop.stuck.injEq] at stop
    exact stop
  | ok u evs ctl =>
    simp only [hr] at stop
    exact ⟨env, _, st, f, callers, _, _, stop⟩

private theorem reportStep (c : SourceCodeK) (env : Env) (m : Machine SourcePt) (s : StrandId)
    (st : Strand SourcePt) (f : Frame SourcePt) (sp : String)
    (ready : Ready m s f) (hs : m.strand? s = some st)
    (stop : stepStrand c env m s = .stop (.stuck (domainFailureText sp))) :
    Reports sp (execRow st.reach (sourceRowOf c.params c.source posInfo f.point f.act) m.store []) := by
  obtain ⟨he, st', hs', hc, hp, hm, callers, hf⟩ := ready
  have eq := Option.some.inj (hs'.symm.trans hs)
  subst st'
  cases hx : m.exhausted env with
  | true => simp [stepStrand, he, hs, hc, hx] at stop
  | false =>
    have row : rowStep c env m { st with steps := st.steps + 1 } =
        .stop (.stuck (domainFailureText sp)) := by
      simpa only [stepStrand, he, hs, hc, hx, Bool.false_eq_true, ↓reduceIte, hp, hm] using stop
    exact reportRow c env m { st with steps := st.steps + 1 } f callers sp hf row

private theorem edge_not_report (mk : SourcePt → List Passed → P) (prm : Params)
    (info : PosLookup) (fn : SourceFn) (act : ActId) (pos : SPos) (ph : Nat) (target : Option Arrival)
    (R : StrandReach) (s : Store) (acc : List RowEvent) (sp : String) :
    ¬ Reports sp (execRow R (edge mk prm info fn act pos ph target) s acc) := by
  unfold edge
  split
  · rw [execRow, Reports]
    apply different; decide
  · split
    · rw [execRow, Reports]
      apply different; decide
    · dsimp only
      split
      · rw [execRow, Reports]
        rintro ⟨env, m, st, f, callers, accs, eff, stop⟩
        simp [applyControl] at stop
      · rw [execRow, Reports]
        rintro ⟨env, m, st, f, callers, accs, eff, stop⟩
        simp only [applyControl] at stop
        split at stop <;> try contradiction
        exact different _ (by decide) sp (Stop.stuck.inj (StrandStep.stop.inj stop))

/-- The continuation of the right side of an assignment. -/
private def assign (prm : Params) (src : Source) (act : ActId) (pi : PosInfo)
    (jump : Row P) (v : Held) : Row P :=
  match pi.stmt.kids.find? (·.prod == "place") with
  | some p => withPlace prm src act pi.scope pi.fuel p (fun q => .write q v jump)
  | none => .outside "an assignment with no target"

set_option maxHeartbeats 1000000 in
private theorem set_row (mk : SourcePt → List Passed → P) (prm : Params) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) (fn : SourceFn) (pi : PosInfo)
    (e a op b : Tree) (hf : src.fn? pt.fn = some fn) (hi : info fn pt.pos = some pi)
    (phase : pt.phase = 0) (kind : pi.stmt.prod = "set_stmt")
    (he : pi.stmt.kids.find? (·.prod == "expr") = some e)
    (kids : e.kids = [a, .node "infix_tail" [op, b]]) :
    sourceRowWith mk prm src info pt act =
      withExpr prm src act pi.scope pi.fuel e
        (assign prm src act pi (edge mk prm info fn act pt.pos 0 pi.next)) := by
  have call : callOf prm src e = none := by simp only [callOf, kids]
  simp only [sourceRowWith, hf, hi, phase, kind, he, call, beq_self_eq_true, ↓reduceIte]
  rfl

private theorem assign_not_report (prm : Params) (src : Source) (act : ActId) (pi : PosInfo)
    (R : StrandReach) (sp : String) (jump : Row P)
    (next : ∀ s acc, ¬ Reports sp (execRow R jump s acc)) (v : Held) (s : Store)
    (acc : List RowEvent) : ¬ Reports sp (execRow R (assign prm src act pi jump v) s acc) := by
  unfold assign
  split
  · rename_i p _
    rcases (paths (P := P) prm src act pi.scope R false pi.fuel).2.1 p
        (fun q => .write q v jump) (by simp) s acc with stop | ⟨q, u, es, _, eq⟩
    · exact other_not_report stop sp
    rw [eq, execRow]
    split
    · exact next _ _
    · rw [Reports]
      apply different; decide
  · rw [execRow, Reports]
    apply different; decide

end ReferentOperand

theorem stepStuckAtDomain : StepStuckAtDomain := by
  intro c n sp r env m s f st route ready hs direct site stop
  have report := reportStep c env m s st f sp ready hs stop
  unfold referentOperandSite? at site
  split at site <;> try contradiction
  rename_i fn hf
  split at site <;> try contradiction
  rename_i pi hi
  split at site <;> try contradiction
  rename_i kind
  split at site <;> try contradiction
  rename_i e he
  split at site <;> try contradiction
  rename_i a op b kids
  split at site <;> try contradiction
  rename_i keep
  obtain ⟨name, refSite, pair⟩ := Option.map_eq_some_iff.mp site
  injection pair with spelling binding
  subst name
  let jump := edge (fun q _ => q) c.params posInfo fn f.act f.point.pos 0 pi.next
  let k := assign c.params c.source f.act pi jump
  unfold sourceRowOf at report
  rw [set_row _ _ _ _ _ _ fn pi e a op b hf hi kind.1 kind.2 he kids] at report
  rcases infixReadsReferent c.params c.source f.act pi.scope pi.fuel e a op b k st.reach
      m.store [] r kids refSite with before | ⟨va, u, q, vb, same, ref, got, outcome⟩
  · exact False.elim (other_not_report before sp report)
  have noCopies : st.reach.redirect = [] := by
    unfold Strand.reach
    split <;> exact direct
  rw [same keep, noCopies] at ref got
  have held : rootHeld m.store f.act (referentName r) = some (.owned vb) := by
    simp only [Place.redirectBy, List.find?_nil] at ref got
    simp [rootHeld, placesAt, referentBinding_referentName, ref, got]
  rcases outcome with ⟨why, fail, eq⟩ | ⟨v, es, _, eq⟩
  · rw [eq, Reports] at report
    rw [spelling, route, report] at fail
    obtain ⟨o, ts, resolved⟩ := (tableDomainFailure n sp [] [va, vb]).mp fail
    exact ⟨va, vb, o, ts, held, resolved⟩
  · rw [eq] at report
    refine False.elim (assign_not_report c.params c.source f.act pi st.reach sp jump ?_
      (.owned v) u es report)
    exact fun _ _ => edge_not_report _ _ _ _ _ _ _ _ _ _ _ _

theorem divisionStuckOnlyAtZero : DivisionStuckOnlyAtZero := by
  intro c n r env m s f st route ready hs direct site stop
  obtain ⟨va, vb, o, ts, held, row⟩ :=
    stepStuckAtDomain c n "/" r env m s f st route ready hs direct site stop
  have fail := (tableDomainFailure n "/" [] [va, vb]).mpr ⟨o, ts, row⟩
  obtain ⟨t, a, b, eq, _, _, domain⟩ := (divisionDomainFailure n [va, vb]).mp fail
  obtain ⟨rfl, rest⟩ := List.cons.inj eq
  obtain ⟨rfl, _⟩ := List.cons.inj rest
  exact ⟨t, a, b, held, domain, fun h => (divDomain_unsigned h a b).mp domain⟩

end Kernel
