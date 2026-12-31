module

public import Whitefoot.DescribeProof.Expressions.HolderReads
public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.OwnProofs.ExchangeEvents
public import Whitefoot.OwnProofs.LaterAccesses

/-!
# The two places of an exchange are one or apart, and hold owned values [OP-11]

The judgment of an exchange keeps its two places equal or apart
(`exchange_chosen`), whatever selects them. A row that stands at an exchange
reads the places its node's event names, so what the judgment says of the
event holds of the row's two places. That the row's exchange is the node's
event is a premise on the two readings of one source, `OwnershipPremises.exchanges`.
-/

@[expose] public section


namespace Kernel

namespace EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The event `exchangeNext` finds, and the accesses before it. -/
private theorem exchange_event (kw : ReadWidths) (c : Ctx Ty) (made : Nat) :
    ∀ (es : List (Ev Ty)) (k n : Nat) (st : AState Ty), exchangeNext kw c made k n st es = true →
      ∃ pre l r post, es = pre ++ .swap l r :: post ∧
        made + 4 = n + (nodeAccessesFrom kw c k st pre).length +
          (evAccesses kw c (pre.foldl (fun s e => (evStep c s e).1) st) (k + pre.length) (.swap l r)).length
  | [], _, _, _, h => by simp [exchangeNext] at h
  | e :: es, k, n, st, h => by
    simp only [exchangeNext, Bool.or_eq_true] at h
    rcases h with here | later
    · cases e with
      | swap l r => exact ⟨[], l, r, es, rfl, beq_iff_eq.mp here⟩
      | _ => cases here
    · obtain ⟨pre, l, r, post, rfl, count⟩ := exchange_event kw c made es _ _ _ later
      refine ⟨e :: pre, l, r, post, rfl, ?_⟩
      rw [count, nodeAccessesFrom, List.length_append, List.foldl_cons, List.length_cons,
        show k + (pre.length + 1) = k + 1 + pre.length by omega]
      omega

/-- An access of a place the judgment types is where chapter 7 has a value of that
type, unless the place names a descriptor's word. -/
private theorem held_placed {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty} {act : ActId}
    {prior : List RowEvent} {acc : Access} {p : RPlace Ty} {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool}
    {key : Option (Subject Ty)}
    (held : accessHeld c val entry now rt act prior acc ⟨kind, locs, mark, some p, key⟩ = true)
    (last : ∀ i, p.steps.getLast? ≠ some (.measure i)) {t : Ty} (ty : c.body.placeTy c.tc p = some t) :
    RowEdit.selectionPlaced c.tc now rt t (.one acc.place) = true := by
  simp only [accessHeld] at held
  split at held
  · exact selectionPlaced_one.mpr
      (RowShape.edit_placed (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).2 last ty)
  · cases held

/-- The read of an exchange's operand is of an owned value, at a place the
judgment's locations of the operand select, and of the operand's type. -/
private theorem operand_read {d : RowPart C P Ty} {pre post : List (Ev Ty)} {p q z : RPlace Ty}
    (I : Inside d pre post (.swap p q)) {left right : List (SAccess Ty)}
    (eq : accs d pre (.swap p q) = left ++ itsAccess (d.after pre) .read z :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (reads : ∀ s ∈ left, s.kind = .read) (ready : FirstEvent.Ready d.context (d.after pre) z)
    (parts : namesPart z = false) (named : Named d.context (d.after pre) z)
    (kept : RowEditEvents.Kept d.context (d.after pre) z) {G : TargetMap}
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true) {acc : Access} {value : Option Held}
    (starts : d.row.attempt d.st.reach = .access acc value) :
    (∃ w, d.store.get? acc.place = some (.owned w)) ∧ (∃ x, Chosen I G z x ∧ acc.place ∈ x.places) ∧
      ∀ t, d.b.placeTy d.R.tc z = some t →
        RowEdit.selectionPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) t (.one acc.place) = true := by
  obtain ⟨_, sa, index, matched, held, _⟩ := d.next starts
  have here : (accs d pre (.swap p q))[left.length]? = some (itsAccess (d.after pre) .read z) := by
    rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  rw [count, node_at I.split (List.getElem?_eq_some_iff.mp here).1, here] at index
  obtain rfl := Option.some.inj index
  have mem : itsAccess (d.after pre) .read z ∈ accs d pre (.swap p q) := by rw [eq]; simp
  have U := bare_usable I eq count reads ready parts named
  refine ⟨(U.itself (I.under mem) matched held (by simp)).2.1,
    access_chosen I entry (reads_roots I eq count reads) named ready.1 held, fun t ty => ?_⟩
  obtain ⟨_, l, at_, _⟩ := RowOwners.match_loc matched rfl
  exact held_placed held (RowEditEvents.nonmeasure_of_kept kept at_) ty

/-- Keep the same exchange event for the history and both reads. -/
theorem exchange_boundary (d : RowPart C P Ty) (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true) (listed : ∀ l r more,
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store (Row.exchange l r more) d.store d.events →
      exchangeNext d.widths d.context d.made 0 0 d.input d.node.evs = true)
    (plain : d.st.reach.redirect = []) {a b : Place} {next : Row P} (row : d.row = Row.exchange a b next) :
    ∃ pre post p q, Nonempty (Inside d pre post (.swap p q)) ∧
      d.made = (nodeAccesses d.widths d.context d.input pre).length + (lead d pre p q).length ∧
      ∃ x y, d.store.get? a = some (.owned x) ∧ d.store.get? b = some (.owned y) ∧
        (a.covers b = true → a = b) ∧ ∃ t,
          RowEdit.selectionPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) t (.one a) = true ∧
          RowEdit.selectionPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) t (.one b) = true := by
  have path := d.path
  rw [row] at path
  obtain ⟨pre, p, q, post, split, size⟩ := exchange_event _ _ _ _ _ _ _
    (listed _ _ _ path)
  have count : d.made = (nodeAccesses d.widths d.context d.input pre).length + (lead d pre p q).length := by
    have four : (accs d pre (.swap p q)).length = (lead d pre p q).length + 4 := by
      rw [exchange_shape, List.length_append]
      rfl
    have size : d.made + 4 = 0 + (nodeAccesses d.widths d.context d.input pre).length +
        (evAccesses d.widths d.context (d.after pre) (0 + pre.length) (.swap p q)).length := size
    have here : evAccesses d.widths d.context (d.after pre) (0 + pre.length) (.swap p q) = accs d pre (.swap p q) := rfl
    rw [here, four] at size
    omega
  obtain ⟨I⟩ := inside_at d headers named states (partBoundariesHold C P Ty d named) split (by omega)
  obtain ⟨⟨readyp, partsp, namedp, keptp⟩, ⟨readyq, partsq, namedq, keptq⟩, t, tyP, tyQ⟩ := exchange_ready I
  obtain ⟨G, entry⟩ : ∃ G, targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b
    d.f.act G d.input = true := I.S.row.shares
  have direct : ∀ z : Place, z.redirectBy d.st.reach.redirect = z := fun z => by rw [plain]; rfl
  obtain ⟨tail, form, second⟩ : ∃ tail : Held → Row P, Row.exchange a b next = .read a tail ∧
      ∀ x, ∃ k, tail x = .read b k := ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩
  have starts : d.row.attempt d.st.reach = .access { kind := .read, place := a } none := by
    rw [row, form]
    show Attempt.access { kind := .read, place := a.redirectBy d.st.reach.redirect } none = _
    rw [direct]
  obtain ⟨⟨x, gx⟩, ⟨X, hX, hP⟩, placedP⟩ := operand_read I (left := lead d pre p q) (right := [itsAccess (d.after pre) .read q,
    itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) rfl count lead_reads readyp partsp namedp
    keptp entry starts
  have goes := RowStops.part_goes partBoundariesHold laterAccessesDefined d headers named states
  rw [row, form] at goes
  rw [form] at path
  obtain ⟨added, rest, t, move⟩ : ∃ added rest t, RowAdvance d.st.reach (.read a tail) d.store
      { kind := .read, place := a.redirectBy d.st.reach.redirect } added rest t := goes
  obtain ⟨h, rfl, rfl⟩ : ∃ h, rest = tail h ∧ t = d.store := by
    cases move with
    | read _ _ _ => exact ⟨_, rfl, rfl⟩
  have path₁ := RowPrefix.step path move
  have starts₁ : (d.cut path₁).row.attempt (d.cut path₁).st.reach = .access { kind := .read, place := b } none := by
    show (tail h).attempt d.st.reach = _
    obtain ⟨k, eq⟩ := second h
    rw [eq]
    show Attempt.access { kind := .read, place := b.redirectBy d.st.reach.redirect } none = _
    rw [direct]
  have count₁ : (d.cut path₁).made = (nodeAccesses d.widths d.context d.input pre).length +
      (lead d pre p q ++ [itsAccess (d.after pre) .read p]).length := by
    have one : (d.cut path₁).made = d.made + 1 := AttemptsRealized.count_step d.events move
    have more : (lead d pre p q ++ [itsAccess (d.after pre) .read p]).length = (lead d pre p q).length + 1 :=
      List.length_append
    rw [one, more, count, Nat.add_assoc]
  obtain ⟨⟨y, gy⟩, ⟨Y, hY, hQ⟩, placedQ⟩ := operand_read (I.recut path₁) (left := lead d pre p q ++ [itsAccess (d.after pre) .read p])
    (right := [itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) (by rw [List.append_assoc]; rfl)
    count₁ (fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact lead_reads s hs
      · rw [List.mem_singleton.mp hs]) readyq partsq namedq keptq entry starts₁
  refine ⟨pre, post, p, q, ⟨I⟩, count, x, y, gx, gy, fun cover => ?_, t, placedP t tyP, placedQ t tyQ⟩
  have hY : Chosen I G q Y := hY
  rcases exchange_chosen I hX hY a hP b hQ with eq | apart
  · exact eq
  · simp [Place.overlaps, cover] at apart

/-- Where a row stands at an exchange of `a` and `b`, both hold owned values,
and `a` is not strictly above `b`. -/
theorem exchange_apart (d : RowPart C P Ty) (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true) (listed : ∀ l r more,
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store (Row.exchange l r more) d.store d.events →
      exchangeNext d.widths d.context d.made 0 0 d.input d.node.evs = true)
    (plain : d.st.reach.redirect = []) {a b : Place} {next : Row P} (row : d.row = Row.exchange a b next) :
    ∃ x y, d.store.get? a = some (.owned x) ∧ d.store.get? b = some (.owned y) ∧ (a.covers b = true → a = b) := by
  obtain ⟨_, _, _, _, _, _, x, y, gx, gy, safe, _⟩ := exchange_boundary d headers named states listed plain row
  exact ⟨x, y, gx, gy, safe⟩

end EventCut

namespace DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {acc : List RowEvent} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}

/-- Chapter 7 gives the two places of an exchange the row stands at one type, in the
row's own store. -/
theorem exchange_places_typed (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {p q : Place} {next : Row SourcePt} (row : RowAt R src m s f strand False (Row.exchange p q next) acc st a) :
    ∃ u x y want, KeepsComplete u a.store ∧ u.get? p = some (.owned x) ∧ u.get? q = some (.owned y) ∧
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (Row.exchange p q next) u acc ∧
      RowEdit.selectionPlaced (R.cells src) u ((w.realized src env start received).run.rootTy strand.frames u) want
        (.one p) = true ∧
      RowEdit.selectionPlaced (R.cells src) u ((w.realized src env start received).run.rootTy strand.frames u) want
        (.one q) = true := by
  obtain ⟨u, path, keeps, _⟩ := row.stands
  obtain ⟨good, run⟩ := row_runs (h.runsAt free reach) ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  let part := RowPart.ofPrefix good (h.tries free).attempts run point body atNode state path
  obtain ⟨_, _, _, _, _, _, x, y, gx, gy, _, t, tp, tq⟩ := EventCut.exchange_boundary part (h.tries free).headers
    h.ownership.named h.ownership.states
    (fun l r more prefix_ => h.ownership.exchanges free _ _ _ _ _ _ _ _ _
      (Realized.run_running.mp run) point part.nodeAtRow l r more _ _ prefix_) plain rfl
  exact ⟨u, x, y, t, keeps, gx, gy, path, tp, tq⟩

/-- What an arrival finds at the two places of an exchange the row stands at. -/
theorem exchange_places_apart (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {p q : Place} {next : Row SourcePt} (row : RowAt R src m s f strand False (Row.exchange p q next) acc st a)
    {o₁ o₂ : Held} (left : a.store.get? p = some o₁) (right : a.store.get? q = some o₂) :
    ∃ x y, o₁ = .owned x ∧ o₂ = .owned y ∧ (p.covers q = true → p = q) := by
  obtain ⟨u, path, keeps, same⟩ := row.stands
  obtain ⟨good, run⟩ := row_runs (h.runsAt free reach) ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  let part := RowPart.ofPrefix good (h.tries free).attempts run point body atNode state path
  obtain ⟨x, y, gx, gy, safe⟩ := EventCut.exchange_apart part (h.tries free).headers
    h.ownership.named h.ownership.states
    (fun l r more prefix_ => h.ownership.exchanges free _ _ _ _ _ _ _ _ _
      (Realized.run_running.mp run) point part.nodeAtRow l r more _ _ prefix_) plain rfl
  have owned : ∀ {o : Held} {v : Owned} {z : Place}, a.store.get? z = some o → u.get? z = some (.owned v) →
      ∃ v, o = .owned v := by
    intro o v z there here
    have alike := alike_at keeps same here there
    cases o with
    | owned v => exact ⟨v, rfl⟩
    | ref | range => cases alike.leaf rfl
  obtain ⟨x', rfl⟩ := owned left gx
  obtain ⟨y', rfl⟩ := owned right gy
  exact ⟨x', y', rfl, rfl, safe⟩

end DescribeProof
end Kernel
