import Whitefoot.DescribeProof.Expressions.HolderReads
import Whitefoot.DescribeProof.Expressions.RowReads
import Whitefoot.OwnProofs.ExchangeEvents
import Whitefoot.OwnProofs.LaterAccesses

/-!
# The two places of an exchange are one or apart, and hold owned values [OP-11]

The judgment of an exchange keeps its two places equal or apart
(`exchange_chosen`), whatever selects them. A row that stands at an exchange
reads the places its node's event names, so what the judgment says of the
event holds of the row's two places. That the row's exchange is the node's
event is a fact of the two readings of one source, `ExchangesAtTheirEvents`:
the accesses alone do not tell an exchange from other events that read two
places and then write them.
-/

namespace Kernel

/-- Where a row stands at an exchange of two places, its node has the
exchange's event there, whose operands the row has resolved. -/
def ExchangesAtTheirEvents {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    RunningFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    ∀ (p q : Place) (next : Row P) (u : Store) (acc : List RowEvent),
      RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store (Row.exchange p q next) u acc →
      ∃ (pre : List (Ev Ty)) (l r : RPlace Ty) (post : List (Ev Ty)), node.evs = pre ++ .swap l r :: post ∧
        (RowEvent.accesses acc).length = (nodeAccesses (keyWidths (R.val m f)) c a pre).length +
          (resolveAccesses (keyWidths (R.val m f)) c (pre.foldl (fun s e => (evStep c s e).1) a) l ++
            resolveAccesses (keyWidths (R.val m f)) c (pre.foldl (fun s e => (evStep c s e).1) a) r).length

namespace EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The read of an exchange's operand is of an owned value, at a place the
judgment's locations of the operand select. -/
private theorem operand_read {d : RowPart C P Ty} {pre post : List (Ev Ty)} {p q z : RPlace Ty}
    (I : Inside d pre post (.swap p q)) {left right : List (SAccess Ty)}
    (eq : accs d pre (.swap p q) = left ++ itsAccess (d.after pre) .read z :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (reads : ∀ s ∈ left, s.kind = .read) (ready : FirstEvent.Ready d.context (d.after pre) z)
    (parts : namesPart z = false) (named : Named d.context (d.after pre) z) {G : TargetMap}
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true) {acc : Access} {value : Option Held}
    (starts : d.row.attempt d.st.reach = .access acc value) :
    (∃ w, d.store.get? acc.place = some (.owned w)) ∧ ∃ x, Chosen I G z x ∧ acc.place ∈ x.places := by
  obtain ⟨_, sa, index, matched, held, _⟩ := d.next starts
  have here : (accs d pre (.swap p q))[left.length]? = some (itsAccess (d.after pre) .read z) := by
    rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  rw [count, node_at I.split (List.getElem?_eq_some_iff.mp here).1, here] at index
  obtain rfl := Option.some.inj index
  have mem : itsAccess (d.after pre) .read z ∈ accs d pre (.swap p q) := by rw [eq]; simp
  have U := bare_usable I eq count reads ready parts named
  exact ⟨(U.itself (I.under mem) matched held (by simp)).2.1,
    access_chosen I entry (reads_roots I eq count reads) named ready.1 held⟩

/-- Where a row stands at an exchange of `a` and `b`, both hold owned values,
and `a` is not strictly above `b`. -/
theorem exchange_apart (d : RowPart C P Ty) (headers : HeadersMatchTheirStatements d.R)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true) (listed : ExchangesAtTheirEvents d.R)
    (plain : d.st.reach.redirect = []) {a b : Place} {next : Row P} (row : d.row = Row.exchange a b next) :
    ∃ x y, d.store.get? a = some (.owned x) ∧ d.store.get? b = some (.owned y) ∧ (a.covers b = true → a = b) := by
  have path := d.path
  rw [row] at path
  obtain ⟨pre, p, q, post, split, size⟩ := listed _ _ _ _ _ _ _ _ _ d.running d.point d.nodeAtRow _ _ _ _ _ path
  have count : d.made = (nodeAccesses d.widths d.context d.input pre).length + (lead d pre p q).length := size
  obtain ⟨I⟩ := inside_at d headers named states (partBoundariesHold C P Ty d named) split (by omega)
  obtain ⟨⟨readyp, partsp, namedp, _⟩, ⟨readyq, partsq, namedq, _⟩, _⟩ := exchange_ready I
  obtain ⟨G, entry⟩ : ∃ G, targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b
    d.f.act G d.input = true := I.S.row.shares
  have direct : ∀ z : Place, z.redirectBy d.st.reach.redirect = z := fun z => by rw [plain]; rfl
  obtain ⟨tail, form, second⟩ : ∃ tail : Held → Row P, Row.exchange a b next = .read a tail ∧
      ∀ x, ∃ k, tail x = .read b k := ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩
  have starts : d.row.attempt d.st.reach = .access { kind := .read, place := a } none := by
    rw [row, form]
    show Attempt.access { kind := .read, place := a.redirectBy d.st.reach.redirect } none = _
    rw [direct]
  obtain ⟨⟨x, gx⟩, X, hX, hP⟩ := operand_read I (left := lead d pre p q) (right := [itsAccess (d.after pre) .read q,
    itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) rfl count lead_reads readyp partsp namedp
    entry starts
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
    rw [one, count, List.length_append, List.length_singleton]
    omega
  obtain ⟨⟨y, gy⟩, Y, hY, hQ⟩ := operand_read (I.recut path₁) (left := lead d pre p q ++ [itsAccess (d.after pre) .read p])
    (right := [itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) (by rw [List.append_assoc]; rfl)
    count₁ (fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact lead_reads s hs
      · rw [List.mem_singleton.mp hs]) readyq partsq namedq entry starts₁
  refine ⟨x, y, gx, gy, fun cover => ?_⟩
  have hY : Chosen I G q Y := hY
  rcases exchange_chosen I hX hY a hP b hQ with eq | apart
  · exact eq
  · simp [Place.overlaps, cover] at apart

end EventCut

namespace DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {acc : List RowEvent} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}

/-- What an arrival finds at the two places of an exchange the row stands at. -/
theorem exchange_places_apart (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    (listed : ExchangesAtTheirEvents (w.realized src env start received))
    {p q : Place} {next : Row SourcePt} (row : RowAt R src m s f strand False (Row.exchange p q next) acc st a)
    {o₁ o₂ : Held} (left : a.store.get? p = some o₁) (right : a.store.get? q = some o₂) :
    ∃ x y, o₁ = .owned x ∧ o₂ = .owned y ∧ (p.covers q = true → p = q) := by
  obtain ⟨u, path, keeps, same⟩ := row.stands
  obtain ⟨good, run⟩ := row_runs h free reach ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  obtain ⟨x, y, gx, gy, safe⟩ := EventCut.exchange_apart
    (RowPart.ofPrefix good (h.ownership.attempts free) run point body atNode state path) (h.ownership.headers free)
    h.ownership.named h.ownership.states listed plain rfl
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
