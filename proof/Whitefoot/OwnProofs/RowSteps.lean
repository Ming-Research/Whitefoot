import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block D, part 2 (#1010): a row's events keep the frame invariant

`execRow_induction` follows the actual execution. For each valid output
holder, `rowSelected_at_finish` needs the selection at a prefix only when
the remaining records do not bind that holder. This starts preservation at
the last binding, or on entry when there is no binding. The other clauses
of the invariant are needed only at the finish.
-/

namespace Kernel

section
variable {P : Type}

/-- Induction along a successful execution. The step gets both the path to
the instruction and the execution from its continuation to the given result.
A claim that leaves the store unchanged still advances the records. -/
theorem execRow_induction (r : StrandReach) (start : Row P) (initial final : Store)
    (events : List RowEvent) (ctl : Control P) (ok : execRow r start initial [] = .ok final events ctl)
    (Q : Store → List RowEvent → Prop) (entry : Q initial [])
    (step : ∀ {row s acc a added next t},
      RowPrefix r start initial row s acc → RowAdvance r row s a added next t →
      execRow r next t (acc ++ added) = .ok final events ctl → Q s acc → Q t (acc ++ added)) :
    Q final events := by
  suffices walk : ∀ (row : Row P) (s : Store) (acc : List RowEvent),
      RowPrefix r start initial row s acc → execRow r row s acc = .ok final events ctl →
      Q s acc → Q final events from walk start initial [] .entry ok entry
  intro row
  induction row with
  | read p k ih =>
    intro s acc path run q
    simp only [execRow] at run
    split at run
    · rename_i v hd hg
      have move : RowAdvance r (.read p k) s _ _ (k v) s := .read rfl hd hg
      exact ih v _ _ (.step path move) run (step path move run q)
    · cases run
  | takeValue p mark k ih =>
    intro s acc path run q
    simp only [execRow] at run
    split at run
    · rename_i v t hd hg hp
      have move : RowAdvance r (.takeValue p mark k) s _ _ (k v) t := .takeValue rfl hd hg hp
      exact ih v _ _ (.step path move) run (step path move run q)
    · cases run
  | write p v next ih =>
    intro s acc path run q
    simp only [execRow] at run
    split at run
    · rename_i t hd hp
      have move : RowAdvance r (.write p v next) s _ _ next t := .write rfl hd hp
      exact ih _ _ (.step path move) run (step path move run q)
    · cases run
  | claim p u k ih =>
    intro s acc path run q
    simp only [execRow] at run
    split at run
    · rename_i old hd hg
      split at run
      · rename_i hu
        have move : RowAdvance r (.claim p u k) s _ _ (k old) s :=
          .claim rfl hd hg (by rw [hu])
        exact ih old _ _ (.step path move) run (step path move run q)
      · rename_i v hu
        split at run
        · rename_i t hp
          have move : RowAdvance r (.claim p u k) s _ _ (k old) t :=
            .claim rfl hd hg (by rw [hu]; exact hp)
          exact ih old _ _ (.step path move) run (step path move run q)
        · cases run
    · cases run
  | outside why =>
    intro s acc _ run
    simp [execRow] at run
  | finish c =>
    intro s acc _ run q
    simp only [execRow, RowResult.ok.injEq] at run
    rw [← run.1, ← run.2.1]
    exact q

/-- A binding adds a trace record without consuming a static access. -/
theorem RowAdvance.one_access {r : StrandReach} {row next : Row P} {s t : Store}
    {a : Access} {added : List RowEvent} (h : RowAdvance r row s a added next t) :
    RowEvent.accesses added = [a] := by
  cases h with
  | write =>
    unfold RowEvent.ofWrite
    split <;> rfl
  | _ => rfl

end

/-! ## From a machine prefix to a static event -/

section
variable {Ty : Type} [DecidableEq Ty]

private theorem access_at {tc : TypeCells Ty} {val : Valuation} {s : Store} {act : ActId}
    {dest : Option Place} (pre : List Access) (a : Access) (post : List Access) (ss : List (SAccess Ty))
    (h : accessesMatch tc val s act dest (pre ++ a :: post) ss = true) :
    ∃ sa, ss[pre.length]? = some sa ∧ accessMatches tc val s act dest a sa = true := by
  induction pre generalizing ss with
  | nil =>
    cases ss with
    | nil => simp [accessesMatch] at h
    | cons sa ss =>
      simp only [List.nil_append, accessesMatch, Bool.and_eq_true] at h
      exact ⟨sa, rfl, h.1⟩
  | cons b pre ih =>
    cases ss with
    | nil => simp [accessesMatch] at h
    | cons sb ss =>
      simp only [List.cons_append, accessesMatch, Bool.and_eq_true] at h
      obtain ⟨sa, hi, hm⟩ := ih ss h.2
      exact ⟨sa, by simpa only [List.length_cons, List.getElem?_cons_succ] using hi, hm⟩

/-- Locate an access inside the current event or give its index in the
remaining events, including the case of an event with no accesses. -/
private theorem in_event_or_rest {α : Type} (xs ys : List α) (i : Nat) (x : α)
    (h : (xs ++ ys)[i]? = some x) :
    (∃ left right, xs = left ++ x :: right ∧ i = left.length) ∨
    (∃ j, ys[j]? = some x ∧ i = xs.length + j) := by
  induction xs generalizing i with
  | nil => exact .inr ⟨i, h, by simp⟩
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h
      exact .inl ⟨[], xs, by simp [h], rfl⟩
    | succ i =>
      simp only [List.cons_append, List.getElem?_cons_succ] at h
      rcases ih i h with ⟨l, r, he, hi⟩ | ⟨j, hj, hi⟩
      · exact .inl ⟨a :: l, r, by simp [he], by simp [hi]⟩
      · exact .inr ⟨j, hj, by simp only [List.length_cons]; omega⟩

private theorem event_at (c : Ctx Ty) (es : List (Ev Ty)) (k : Nat) (st : AState Ty)
    (i : Nat) (sa : SAccess Ty) (h : (nodeAccessesFrom c k st es)[i]? = some sa) :
    ∃ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (left right : List (SAccess Ty)),
      es = pre ++ e :: post ∧
      evAccesses c (pre.foldl (fun s ev => (evStep c s ev).1) st) (k + pre.length) e = left ++ sa :: right ∧
      i = (nodeAccessesFrom c k st pre).length + left.length := by
  induction es generalizing k st i with
  | nil => simp [nodeAccessesFrom] at h
  | cons e es ih =>
    rw [nodeAccessesFrom] at h
    rcases in_event_or_rest _ _ _ _ h with ⟨l, r, he, hi⟩ | ⟨j, hj, hi⟩
    · exact ⟨[], e, es, l, r, rfl, he, by simpa [nodeAccessesFrom] using hi⟩
    · obtain ⟨pre, ev, post, l, r, hes, hev, hn⟩ := ih (k + 1) (evStep c st e).1 j hj
      refine ⟨e :: pre, ev, post, l, r, by simp [hes], ?_, ?_⟩
      · simp only [List.foldl_cons, List.length_cons]
        rw [show k + (pre.length + 1) = k + 1 + pre.length by omega]
        exact hev
      · simp only [nodeAccessesFrom, List.length_append]
        omega

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The static access at this point is determined by the row's complete
realization and the number of preceding accesses. -/
theorem RowAccess.matched {d : RowContext C P Ty} (x : RowAccess d) : x.Matched := by
  obtain ⟨fn, j, point, real⟩ := realizes_at d.reached.1 d.running
  rw [d.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have ok := d.result
  unfold Realized.result at ok
  rw [ok] at real
  obtain ⟨c, st, node, atNode, acts, _⟩ := stepRealizes_ok real
  have ins := Realized.ins_of_stateAt d.body d.state
  simp only [nodeAt?, d.body, ins, Option.bind_some, id, d.atNode, Option.some.injEq, Prod.mk.injEq] at atNode
  obtain ⟨rfl, rfl, rfl⟩ := atNode
  unfold stepActs at acts
  simp only [Bool.and_eq_true] at acts
  have hm := acts.1
  obtain ⟨tail, he⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  have hacc : RowEvent.accesses d.events =
      RowEvent.accesses x.prior ++ x.access :: RowEvent.accesses tail := by
    rw [he]
    have one := x.advance.one_access
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.filterMap_append, one, List.append_assoc]
    rfl
  rw [hacc] at hm
  obtain ⟨sa, hi, hs⟩ := access_at _ _ _ _ hm
  obtain ⟨pre, e, post, l, r, hevs, hev, hn⟩ :=
    event_at (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.node.evs 0 d.input _ sa hi
  rw [Nat.zero_add] at hev
  exact ⟨pre, e, post, l, sa, r, hevs, hev, hn, hs⟩

/-! ## The last binding and the accesses after it -/

/-- No binding in the row. Read the actual selection from the entry
agreement, with the very same valuation and stack root types. -/
private theorem selected_on_entry (holes : HeldFitsWithHoles) (d : RowContext C P Ty) (h : Holder Ty)
    (hin : h ∈ d.input.holders) (hv : h.invalid = none) :
    ∃ w, RowSelected d h d.m.store [] w := by
  obtain ⟨v, ts, root, targets, anyLoc, existsAt, valid, fit⟩ := holder_of_frameAgrees d.agrees hin hv
  obtain ⟨loc, mem, selected⟩ := List.any_eq_true.mp anyLoc
  refine ⟨⟨v, ts, loc⟩, root, targets, mem, selected, existsAt, ?_, ?_⟩
  · have empty : (d.m.afterRow d.strand d.m.store []).trace = d.m.trace := by
      cases hr : d.m.record <;>
        simp [Machine.afterRow, Machine.emit, Machine.noteClaims, RowEvent.accesses, hr]
    rw [empty]
    exact valid
  · intro _ _
    have agree := d.agrees
    unfold frameAgrees refsTyped at agree
    simp only [Bool.and_eq_true, List.all_eq_true] at agree
    have typed := agree.1.2.2.2 h hin
    simp only [hv, Option.isSome_none, Bool.false_or] at typed
    exact ⟨holes Ty _ _ _ _ _ _ fit, typed⟩

/-- The induction hypothesis is needed only if the suffix does not bind
this root. A new binding supplies all the witnesses together. Every later
access keeps those same witnesses by parts 5 and 6. -/
theorem rowSelected_at_finish (entry : RowEntryHolder) (bound : RowLastBinding)
    (sound : RowInvalidationSound) (kept : RowSelectionKept) (holes : HeldFitsWithHoles)
    (d : RowContext C P Ty) (h : Holder Ty) (hm : h ∈ d.output.holders) (hv : h.invalid = none) :
    ∃ w, RowSelected d h d.store d.events w := by
  let root := Root.binding d.f.act h.name
  let Q := fun (s : Store) (es : List RowEvent) =>
    ∀ tail, d.events = es ++ tail → ¬ BindsRoot root tail → ∃ w, RowSelected d h s es w
  have finished : Q d.store d.events := by
    refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
      d.store d.events d.ctl d.result Q ?_ ?_
    · intro tail he noBind
      have noneHere : ¬ BindsRoot root d.events := by rw [he, List.nil_append]; exact noBind
      exact selected_on_entry holes d h (entry C P Ty d h hm hv noneHere) hv
    · intro row s acc a added next t pre move run ih tail he noLater
      let x : RowAccess d := ⟨row, s, acc, a, added, next, t, pre, move, run⟩
      have survives : x.Survives h := ⟨hm, hv, tail, he, noLater⟩
      have matched := x.matched
      by_cases binds : BindsRoot root added
      · exact bound C P Ty d x h matched survives binds
      · have noBind : ¬ BindsRoot root (added ++ tail) := by
          rintro ⟨ts, base, mem⟩
          rcases List.mem_append.mp mem with here | later
          · exact binds ⟨ts, base, here⟩
          · exact noLater ⟨ts, base, later⟩
        obtain ⟨w, hw⟩ := ih (added ++ tail) (he.trans (List.append_assoc _ _ _)) noBind
        have safe := sound C P Ty d x h w matched survives binds hw
        exact ⟨w, kept C P Ty d x h w matched survives binds hw safe⟩
  exact finished [] (List.append_nil _).symm (by simp [BindsRoot])

end

/-- The complete row conclusion, conditional on the parts of block D still
to prove. In particular, no invariant of all reached machines is assumed. -/
theorem rowEventsAgree_of_obligations (live : RowLiveFit) (entries : RowEntryTargetsFit)
    (temps : RowTemporariesFit) (owners : RowOwnersLive) (apart : RowEntriesApart)
    (typed : RowEntriesTyped) (entry : RowEntryHolder) (bound : RowLastBinding)
    (sound : RowInvalidationSound) (kept : RowSelectionKept) (holes : HeldFitsWithHoles) :
    RowEventsAgree := by
  intro C P Ty _ _ R m s st f fn j b node a o store evs ctl
    hr hrun hp hb hn ht ha ho hag hok
  let d : RowContext C P Ty :=
    ⟨R, m, s, st, f, fn, j, b, node, a, o, store, evs, ctl, hr, hrun, hp, hb, hn, ht, ha, ho, hag, hok⟩
  have fit : fitsIn R.tc store b f.act ctl.pendingDest.toList o = true := by
    simp only [fitsIn, Bool.and_eq_true]
    exact ⟨⟨live C P Ty d, entries C P Ty d⟩, temps C P Ty d⟩
  have selected := rowSelected_at_finish entry bound sound kept holes d
  unfold frameAgrees refsTyped
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨fit, owners C P Ty d⟩, apart C P Ty d, typed C P Ty d, ?_⟩, ?_⟩
  · intro h hm
    cases hv : h.invalid with
    | some _ => rfl
    | none =>
      obtain ⟨w, hw⟩ := selected h hm hv
      exact (hw.shapes rfl fit).2
  · intro h hm
    cases hv : h.invalid with
    | some _ => rfl
    | none =>
      obtain ⟨w, hw⟩ := selected h hm hv
      have root : store.root? (.binding f.act h.name) = some w.held := hw.root
      simp only [Option.isSome_none, Bool.false_or, root, hw.places, Bool.and_eq_true]
      exact ⟨⟨⟨List.any_eq_true.mpr ⟨w.loc, hw.member, hw.selection⟩, hw.existsAt⟩,
        hw.valid⟩, (hw.shapes rfl fit).1⟩

end Kernel
