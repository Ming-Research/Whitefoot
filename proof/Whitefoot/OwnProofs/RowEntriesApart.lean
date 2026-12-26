import Whitefoot.OwnProofs.RowEntries
import Whitefoot.OwnProofs.CallProjection
import Whitefoot.OwnProofs.RowOwners
import Whitefoot.OwnProofs.RowShares
import Whitefoot.OwnProofs.RowTailSelections

/-!
# Part L4, block D, part 4d (#1574): reference parameters stay apart after a row

`rowsApartHeld` compares each `writes` entry of a reference parameter with
every entry of another one, below what the two were passed: the entry copies
against each other, and the argument temporaries of a self-tail call against
each other. The entry copies are those the row started with
(`RowPrefixReferences`), so the frame's agreement on entry decides them. A
row with no self-tail call leaves no prepared reference (`noPreparedRefs`).
At a self-tail call, the caller compared the substituted entries in the
state before the call (`refArgsApart`). The selections that the temporaries
keep were made at the boundary before the call, under one map
(`RowTailSelections`, `tailComparisonInput`), and the shared pair lemma
`RowComparison.heldApart` turns the judgment into separate places, a
projection from captured elements included.
-/

namespace Kernel

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- One pair of roots of `rowsApartHeld`: each place entry `e` selects below
root `r` misses what entry `e'` selects below root `r'`. -/
private def pairApart (store : Store) (act : ActId) (e e' : RowPath) (r r' : String) : Bool :=
  (heldRowPlaces e (store.root? (.binding act r))).all fun w =>
    rowApartFrom w (store.root? (.binding act r')) e'

private theorem rootSel_refParam (st : Store) (act : ActId) (x : String) :
    rootSel st act (.refParam x) = (st.root? (.binding act (entryName x))).bind Held.sel? := by
  simp only [rootSel]
  cases st.root? (.binding act (entryName x)) with
  | none => rfl
  | some h => cases h <;> rfl

/-- The comparison reads a held value only through its selection. -/
private theorem heldRowPlaces_of_sel {a b : Option Held} (h : a.bind Held.sel? = b.bind Held.sel?)
    (path : RowPath) : heldRowPlaces path a = heldRowPlaces path b := by
  unfold heldRowPlaces
  rw [h]

private theorem rowApartFrom_of_sel {a b : Option Held} (h : a.bind Held.sel? = b.bind Held.sel?)
    (w : Place) (path : RowPath) : rowApartFrom w a path = rowApartFrom w b path := by
  obtain ⟨name, steps⟩ := path
  rcases a with _ | (_ | qa | ⟨ba, ea⟩) <;> rcases b with _ | (_ | qb | ⟨bb, eb⟩) <;>
    cases steps <;> simp_all [rowApartFrom, heldRowPlaces, Held.sel?]

omit [DecidableEq Ty] in
/-- With distinct parameter names, the first parameter of a name is the one. -/
private theorem param_index {ps : List (String × Ty × BindMode)}
    (hd : (ps.map Prod.fst).Nodup) {x : String} {t : Ty} {mode : BindMode}
    (hp : (x, t, mode) ∈ ps) :
    ∃ i, ps.findIdx? (·.1 == x) = some i ∧ ps[i]? = some (x, t, mode) := by
  induction ps with
  | nil => cases hp
  | cons p ps ih =>
    obtain ⟨y, u, m⟩ := p
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨hn, hd⟩ := hd
    rcases List.mem_cons.mp hp with he | hm
    · cases he
      exact ⟨0, by simp [List.findIdx?_cons], rfl⟩
    · have ne : y ≠ x := fun eq => hn (List.mem_map.mpr ⟨_, hm, eq.symm⟩)
      obtain ⟨i, hi, hg⟩ := ih hd hm
      exact ⟨i + 1, by simp [List.findIdx?_cons, ne, hi], by simpa using hg⟩

/-- Each row entry names a reference parameter, the first parameter of
its name [EFF-1, TYPE-6]. -/
private theorem entry_param (d : RowDone C P Ty) {e : RowEntry} (he : e ∈ d.b.row) :
    ∃ i t, d.b.params.findIdx? (·.1 == e.path.param) = some i ∧
      d.b.params[i]? = some (e.path.param, t, .ref) := by
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows d.b (List.mem_of_getElem? d.body)) e he
  obtain ⟨⟨name, u, m⟩, hm, eq⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have namesB := List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at namesB
  have hd := namesB.1
  unfold Body.boundNames at hd
  obtain ⟨i, hi, hg⟩ := param_index (List.nodup_append.mp hd).1 hm
  exact ⟨i, u, hi, hg⟩

private theorem entry_param_at (d : RowDone C P Ty) {e : RowEntry} (he : e ∈ d.b.row) {i : Nat}
    (hi : d.b.params.findIdx? (·.1 == e.path.param) = some i) :
    ∃ t, d.b.params[i]? = some (e.path.param, t, .ref) := by
  obtain ⟨k, t, hk, ht⟩ := entry_param d he
  rw [hi] at hk
  obtain rfl := Option.some.inj hk
  exact ⟨t, ht⟩

omit [DecidableEq Ty] in
/-- Both pairs of roots of a `writes` entry and an entry of another
parameter, read off `rowsApartHeld`. -/
private theorem pairs_of_rowsApartHeld {store : Store} {b : Body Ty} {act : ActId}
    (h : rowsApartHeld store b act = true) {e e' : RowEntry} (he : e ∈ b.row)
    (hw : e.cat = .writes) (he' : e' ∈ b.row) (hn : e'.path.param ≠ e.path.param) {i j : Nat}
    (hi : b.params.findIdx? (·.1 == e.path.param) = some i)
    (hj : b.params.findIdx? (·.1 == e'.path.param) = some j) :
    pairApart store act e.path e'.path (entryName e.path.param) (entryName e'.path.param) = true ∧
      pairApart store act e.path e'.path (tempName "arg" i) (tempName "arg" j) = true := by
  simp only [rowsApartHeld] at h
  have h1 := List.all_eq_true.mp h e he
  simp only [hw, bne_self_eq_false, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 e' he'
  simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_or, hi, hj] at h2
  simpa [pairApart] using h2

omit [DecidableEq Ty] in
/-- `rowsApartHeld` from both pairs of roots of each compared pair of
entries. -/
private theorem rowsApartHeld_of_pairs {store : Store} {b : Body Ty} {act : ActId}
    (found : ∀ e ∈ b.row, ∃ i, b.params.findIdx? (·.1 == e.path.param) = some i)
    (pairs : ∀ e ∈ b.row, e.cat = .writes → ∀ e' ∈ b.row, e'.path.param ≠ e.path.param →
      ∀ i j, b.params.findIdx? (·.1 == e.path.param) = some i →
        b.params.findIdx? (·.1 == e'.path.param) = some j →
        pairApart store act e.path e'.path (entryName e.path.param) (entryName e'.path.param) = true ∧
          pairApart store act e.path e'.path (tempName "arg" i) (tempName "arg" j) = true) :
    rowsApartHeld store b act = true := by
  simp only [rowsApartHeld]
  apply List.all_eq_true.mpr
  intro e he
  cases hw : e.cat with
  | reads => simp
  | writes =>
    simp only [bne_self_eq_false, Bool.false_or]
    apply List.all_eq_true.mpr
    intro e' he'
    by_cases hn : e'.path.param = e.path.param
    · simp [hn]
    simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_or]
    obtain ⟨i, hi⟩ := found e he
    obtain ⟨j, hj⟩ := found e' he'
    have both := pairs e he hw e' he' hn i j hi hj
    simp only [hi, hj]
    simpa [pairApart] using both

omit [DecidableEq Ty] in
private theorem tail_event {e : Ev Ty} (h : Ev.isTailCall e = true) :
    ∃ fn args writes dest, e = .call fn args writes dest true := by
  cases e <;> try contradiction
  case call fn args writes dest tail =>
    cases tail <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩

/-- With no self-tail call in the node, no argument temporary holds a
target, so its pair selects nothing. -/
private theorem temps_unprepared (d : RowDone C P Ty)
    (empty : noPreparedRefs d.store d.f.act = true) (e e' : RowPath) (i j : Nat) :
    pairApart d.store d.f.act e e' (tempName "arg" i) (tempName "arg" j) = true := by
  have none : (d.store.root? (.binding d.f.act (tempName "arg" i))).bind Held.sel? = none := by
    cases hr : d.store.root? (.binding d.f.act (tempName "arg" i)) with
    | none => rfl
    | some h =>
      have kept := List.all_eq_true.mp empty _ (ov_root?_mem hr)
      simp [Creation.argument_name] at kept
      cases h with
      | owned => rfl
      | ref => simp [Held.targets] at kept
      | range => simp [Held.targets] at kept
  unfold pairApart heldRowPlaces
  rw [none, rowSels_none]
  rfl

/-- At a self-tail call, the temporaries hold the selections made at the
boundary before the call, which the call's comparison keeps apart. -/
private theorem temps_at_tail (tails : RowTailSelections) (boundaries : RowBoundaryWitnesses)
    (d : RowDone C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : Option String}
    (events : d.node.evs = pre ++ .call fn args writes dest true :: post)
    {e e' : RowEntry} (he : e ∈ d.b.row) (hw : e.cat = .writes) (he' : e' ∈ d.b.row)
    (hn : e'.path.param ≠ e.path.param) {i j : Nat}
    (hi : d.b.params.findIdx? (·.1 == e.path.param) = some i)
    (hj : d.b.params.findIdx? (·.1 == e'.path.param) = some j) :
    pairApart d.store d.f.act e.path e'.path (tempName "arg" i) (tempName "arg" j) = true := by
  obtain ⟨_, _, _, typed, _, _, _, compared, _⟩ := d.reached.1
  have mem : Ev.call fn args writes dest true ∈ d.node.evs := by
    rw [events]
    simp
  have self : fn = d.fn := by
    have check := (callsTyped_at typed d.body (List.mem_of_getElem? d.atNode) mem).1
    simp only [evTyped] at check
    split at check
    · have call := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1)
      simpa using call.2
    · contradiction
  subst self
  obtain ⟨s, prior, cut⟩ := (rowPrefixPositions C P Ty d).1 pre ⟨_, events.symm⟩
  obtain ⟨G, inputs⟩ := d.tailComparisonInput tails boundaries events cut
  obtain ⟨t, pi⟩ := entry_param_at d he hi
  obtain ⟨t', pj⟩ := entry_param_at d he' hj
  obtain ⟨p, v, x, _, hv, sx, memp, ndp, wx, atx⟩ := inputs i e t he pi
  obtain ⟨p', v', y, _, hv', sy, memp', ndp', wy, aty⟩ := inputs j e' t' he' pj
  by_cases frozen : x.inFrozen = true ∨ y.inFrozen = true
  · unfold pairApart
    rw [hv, hv']
    exact RowComparison.heldApart_frozen wx wy sx sy frozen
  rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at frozen
  obtain ⟨l, hl, lx⟩ := atx frozen.1
  obtain ⟨r, hr, ry⟩ := aty frozen.2
  have good := RowEdit.prefix_good (d := d.toRowRun) cut.1
  have dx := RowComparison.argumentSuffix (c := d.context) good ndp hl
  have dy := RowComparison.argumentSuffix (c := d.context) good ndp' hr
  obtain ⟨facts, roots⟩ := d.comparisonAt cut
  have ne : i ≠ j := by
    rintro rfl
    rw [pi] at pj
    exact hn (Prod.mk.inj (Option.some.inj pj)).1.symm
  -- The call's comparison, in the state its predecessors leave.
  unfold refArgsApart at compared
  have check := RowOwners.evs_check _ compared d.body d.atNode
    (Realized.ins_of_stateAt d.body d.state) events
  simp only [Ev.calledRow, d.body, Option.map_some, Bool.and_eq_true] at check
  have written := List.all_eq_true.mp check.2 _ memp
  simp only [hw, bne_self_eq_false, Bool.false_or] at written
  have other := List.all_eq_true.mp written _ memp'
  simp only [beq_eq_false_iff_ne.mpr ne, Bool.false_or] at other
  have stEq := (d.toRowRun.capturePositions pre).2.2.1
  rw [stEq] at hl hr
  have ml : l.extend (e.path.steps.map RowStep.toStepR) ∈
      resolve (pre.foldl (fun st ev => (evStep d.context st ev).1) d.input) (e.path.subst p) := by
    rw [RowComparison.resolve_row_subst]
    exact List.mem_map_of_mem hl
  have mr : r.extend (e'.path.steps.map RowStep.toStepR) ∈
      resolve (pre.foldl (fun st ev => (evStep d.context st ev).1) d.input) (e'.path.subst p') := by
    rw [RowComparison.resolve_row_subst]
    exact List.mem_map_of_mem hr
  have against := List.all_eq_true.mp (List.all_eq_true.mp other _ ml) _ mr
  have hjudge : judgeLoc d.context.tc d.context.proves (l.extend (e.path.steps.map RowStep.toStepR))
      (r.extend (e'.path.steps.map RowStep.toStepR)) = .disjoint := by
    have judged := against
    simp [overlapsLoc] at judged
    exact judged
  have apart := RowComparison.heldApart (c := d.context) (e := e.path) (e' := e'.path) facts roots
    (fun p q answer => d.grounded p q answer) (StatesApart.at_boundary d.toRowContext cut) lx ry dx dy sx sy hjudge
  unfold pairApart
  rw [hv, hv']
  exact apart

/-- Part 4d, #1574. After a row, different reference parameters' entries
stay apart where one writes, the entry copies as on entry and the
temporaries a self-tail call prepares as the call compared them [EFF-5,
FN-10], from the statement of #1572 and the boundary witnesses of the
sharing induction. -/
theorem rowEntriesApart_of (tails : RowTailSelections) (boundaries : RowBoundaryWitnesses) :
    RowEntriesApart := by
  intro C P Ty _ _ d
  have before := d.agrees
  simp only [frameAgrees, Bool.and_eq_true] at before
  have old : rowsApartHeld d.m.store d.b d.f.act = true := before.1.2.1.1
  have ends := (rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).2.1
  have entrySel (z : String) : (d.store.root? (.binding d.f.act (entryName z))).bind Held.sel? =
      (d.m.store.root? (.binding d.f.act (entryName z))).bind Held.sel? := by
    rw [← rootSel_refParam, ← rootSel_refParam]
    exact ends z
  have choice := (stepLeaves_parts d.stepChecks.2).noPreparedRefs
  apply rowsApartHeld_of_pairs (fun e he => by
    obtain ⟨i, _, hi, _⟩ := entry_param d he
    exact ⟨i, hi⟩)
  intro e he hw e' he' hn i j hi hj
  refine ⟨?_, ?_⟩
  · have prior := (pairs_of_rowsApartHeld old he hw he' hn hi hj).1
    unfold pairApart at prior ⊢
    rw [heldRowPlaces_of_sel (entrySel e.path.param)]
    simp only [rowApartFrom_of_sel (entrySel e'.path.param)]
    exact prior
  · rcases Bool.or_eq_true_iff.mp choice with tail | empty
    · obtain ⟨ev, mem, isTail⟩ := List.any_eq_true.mp tail
      obtain ⟨fn, args, writes, dest, rfl⟩ := tail_event isTail
      obtain ⟨pre, post, events⟩ := List.append_of_mem mem
      exact temps_at_tail tails boundaries d events he hw he' hn hi hj
    · exact temps_unprepared d empty e.path e'.path i j

/-- Part 4d (#1574): `RowEntriesApart`. -/
theorem rowEntriesApart : RowEntriesApart := rowEntriesApart_of rowTailSelections RowShares.rowBoundaryWitnesses

end

end Kernel
