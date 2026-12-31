module

public import Whitefoot.ConcurrencyProof.PartRows
public import Whitefoot.ConcurrencyProof.CellWriteValues
public import Whitefoot.ConcurrencyProof.MemberAccumulates
public import Whitefoot.ConcurrencyProof.CellLaws

/-! # From an executed accumulation to its operand and final put [PAR-4]

Work in one execution. In particular, the operand need not be known to
finish until the actual row has reached its continuation. -/

@[expose] public section


namespace Kernel.CellDelivery

open Varied Operand

variable {P : Type} {r : StrandReach} {s t : Store} {es acc : List RowEvent}
  {ctl finish : Control P} {p q temp : Place} {u v : Owned} {T : Owned → Prop}

private theorem readOld {k : Held → Row P}
    (get : s.get? (p.redirectBy r.redirect) = some (.owned u))
    (row : execRow r (.read p k) s acc = .ok t es ctl) :
    execRow r (k (.owned u)) s (acc ++ [accessAt .read (p.redirectBy r.redirect)]) = .ok t es ctl := by
  rw [execRow] at row
  split at row
  · rename_i _ _ got
    cases get.symm.trans got
    exact row
  · cases row

/-- The same operand judgment is used when the saved old value is the
right operand. Its accesses have to spare the place supplying that value. -/
theorem operation {old : Place} {left : Bool} {eval : List Owned → Except String Owned}
    {op : Owned → Owned → Owned} {E : Row Held} {k : Held → Row P}
    (get : s.get? (old.redirectBy r.redirect) = some (.owned u)) (typed : T u)
    (rule : Combines left eval op T)
    (free : ∀ mid events h, execRow r E s [] = .ok mid events (.goto h) →
      ∀ a ∈ RowEvent.accesses events, a.place.overlaps (old.redirectBy r.redirect) = false)
    (run : execRow r (accRow left eval old E k) s [] = .ok t es ctl) :
    ∃ mid events d, execRow r E s [] = .ok mid events (.goto (.owned d)) ∧
      T d ∧ mid.get? (old.redirectBy r.redirect) = some (.owned u) ∧
      execRow r (k (.owned (op u d))) mid (operandEvents left (old.redirectBy r.redirect) events) =
        .ok t es ctl := by
  have keep : ∀ mid events h, execRow r E s [] = .ok mid events (.goto h) →
      mid.get? (old.redirectBy r.redirect) = some (.owned u) := by
    intro mid events h operand
    have same := row_preserves operand (free mid events h operand)
    exact (same.1.2 _ (ov_covers_refl _)).symm.trans get
  have finishOp : ∀ mid events h, execRow r E s [] = .ok mid events (.goto h) →
      execRow r (operated left eval k (.owned u) h) mid
        (operandEvents left (old.redirectBy r.redirect) events) = .ok t es ctl →
      ∃ d, h = .owned d ∧ T d ∧
        execRow r (k (.owned (op u d))) mid (operandEvents left (old.redirectBy r.redirect) events) =
          .ok t es ctl := by
    intro mid events h _ rest
    obtain ⟨d, result, eq, got, tail⟩ := operated_ok rest
    have td := rule.operand u d result typed got
    cases got.symm.trans (rule.value u d typed td)
    exact ⟨d, eq, td, tail⟩
  cases left with
  | true =>
    simp only [accRow, ↓reduceIte] at run
    obtain ⟨mid, before, h, first, rest⟩ := of_execRow_graft (readOld get run)
    obtain ⟨events, eq, all⟩ := execRow_after E first
    rw [eq] at rest
    have operand := all []
    obtain ⟨d, rfl, td, tail⟩ := finishOp mid events h operand rest
    exact ⟨mid, events, d, operand, td, keep _ _ _ operand, tail⟩
  | false =>
    simp only [accRow, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨mid, events, h, operand, rest⟩ := of_execRow_graft run
    have same := keep _ _ _ operand
    obtain ⟨d, rfl, td, tail⟩ := finishOp mid events h operand (readOld same rest)
    exact ⟨mid, events, d, operand, td, same, tail⟩

/-- The last instruction of a mark or a delivery from a temporary. -/
theorem put (run : execRow r (.write p (.owned v) (.finish finish)) s acc = .ok t es ctl) :
    ctl = finish ∧ s.put (p.redirectBy r.redirect) (some (.owned v)) = some t ∧
    es = acc ++ [accessAt .write (p.redirectBy r.redirect)] := by
  rw [execRow] at run
  split at run
  · rename_i _ _ done
    simp only [execRow, RowResult.ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    refine ⟨rfl, done, ?_⟩
    unfold RowEvent.ofWrite
    cases (p.redirectBy r.redirect).path <;> rfl
  · cases run

/-- The displaced value goes to a separate temporary. Both puts are
from this execution, including the store immediately between them. -/
theorem displaced {hold : Held → Held} (owned : ∀ w, hold (.owned w) = .owned w)
    (get : s.get? (p.redirectBy r.redirect) = some (.owned u))
    (apart : (temp.redirectBy r.redirect).overlaps (p.redirectBy r.redirect) = false)
    (run : execRow r (displace hold p temp finish (.owned v)) s acc = .ok t es ctl) :
    ∃ mid, s.put (temp.redirectBy r.redirect) (some (.owned u)) = some mid ∧
      mid.get? (p.redirectBy r.redirect) = some (.owned u) ∧
      mid.put (p.redirectBy r.redirect) (some (.owned v)) = some t ∧ ctl = finish ∧
      es = ((acc ++ [accessAt .read (p.redirectBy r.redirect)]) ++
        [accessAt .write (temp.redirectBy r.redirect)]) ++ [accessAt .write (p.redirectBy r.redirect)] := by
  unfold displace at run
  have rest := readOld get run
  rw [owned, execRow] at rest
  split at rest
  · rename_i mid _ save
    obtain ⟨eq, last, log⟩ := put rest
    refine ⟨mid, save, (FrameStep.get?_put_apart save apart).trans get, last, eq, ?_⟩
    rw [log]
    unfold RowEvent.ofWrite
    cases (temp.redirectBy r.redirect).path <;> rfl
  · cases rest

/-- Restrictions on every write access in the executed row, including
claims that would leave no edit. -/
def Exact (q : Place) (events : List RowEvent) : Prop :=
  ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps q = true →
    a.place = q ∧ a.kind ≠ .consume

/-- A last write with no earlier write touching the same target. -/
def FinalWrite (q : Place) (es : List RowEvent) : Prop :=
  ∃ prior, es = prior ++ [accessAt .write q] ∧
    ∀ a ∈ RowEvent.accesses prior, a.writes = true → a.place.overlaps q = false

theorem FinalWrite.exact (one : FinalWrite q es) : Exact q es := by
  obtain ⟨prior, rfl, quiet⟩ := one
  intro a mem write hit
  rw [RowEvent.accesses_append] at mem
  rcases List.mem_append.mp mem with earlier | last
  · cases (quiet a earlier write).symm.trans hit
  · change a ∈ [({ kind := .write, place := q } : Access)] at last
    cases List.mem_singleton.mp last
    exact ⟨rfl, by intro h; cases h⟩

/-- Only after excluding earlier edits may the delivered value be used
as the value of every put at this position. -/
theorem FinalWrite.installed {row : Row P} {i : Nat} {w : Option Held}
    (one : FinalWrite q es) (edit : CellWriteValues.At r row s t es ctl i q w) :
    w = t.get? q := by
  obtain ⟨prior, log, quiet⟩ := one
  have bound : prior.length ≤ i := by
    apply Nat.le_of_not_gt
    intro early
    obtain ⟨a, h, event, place, write, _⟩ := edit.record
    rw [log, List.getElem?_append_left early] at event
    have mem : a ∈ RowEvent.accesses prior :=
      List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? event, rfl⟩
    have off := quiet a mem write
    rw [place, Place.overlaps, ov_covers_refl] at off
    cases off
  obtain ⟨_, _, before, _, added, next, _, _, index, step, rest, _, _, put, _, _⟩ := edit
  obtain ⟨more, eq, run⟩ := execRow_after next rest
  obtain ⟨_, tail, first⟩ := step.starts
  have size := congrArg List.length (log.symm.trans eq)
  simp only [first, List.length_append, List.length_cons, List.length_nil] at size
  have empty : more = [] := List.length_eq_zero_iff.mp (by omega)
  subst more
  have same := row_preserves (p := q) (run []) (by simp [RowEvent.accesses])
  exact (StateProof.get?_put_self put).symm.trans (same.1.2 _ (ov_covers_refl _))

theorem FinalWrite.typedEdits {row : Row P} (one : FinalWrite q es)
    (run : execRow r row s [] = .ok t es ctl)
    (got : t.get? q = some (.owned v)) (typed : T v) (trace : List Event)
    (log : CellWriteValues.Logged es trace) :
    FrameStep.Edits (fun p w => FrameStep.WrittenAt trace p w ∧
      (p = q → ∃ u, w = some (.owned u) ∧ T u)) q.root s t :=
  CellWriteValues.typedEdits run q T trace log fun _ _ edit =>
    ⟨v, (one.installed edit).trans got, typed⟩

theorem mark (hit : p.redirectBy r.redirect = q)
    (run : execRow r (.write p (.owned v) (.finish finish)) s [] = .ok t es ctl) :
    FinalWrite q es ∧ t.get? q = some (.owned v) := by
  obtain ⟨_, write, log⟩ := put run
  subst q
  exact ⟨⟨[], log, by simp [RowEvent.accesses]⟩, StateProof.get?_put_self write⟩

private theorem finalLog {left : Bool} {events : List RowEvent}
    (free : ∀ a ∈ RowEvent.accesses events, a.place.overlaps q = false)
    (apart : temp.overlaps q = false) :
    FinalWrite q (((operandEvents left p events ++ [accessAt .read q]) ++
      [accessAt .write temp]) ++ [accessAt .write q]) := by
  refine ⟨_, rfl, ?_⟩
  have first : ∀ a ∈ RowEvent.accesses (operandEvents left p events), a.writes = true →
      a.place.overlaps q = false := by
    intro a mem write
    cases left with
    | false =>
      change a ∈ RowEvent.accesses (events ++ [accessAt .read p]) at mem
      rw [RowEvent.accesses_append] at mem
      rcases List.mem_append.mp mem with seen | read
      · exact free a seen
      · change a ∈ [({ kind := .read, place := p } : Access)] at read
        cases List.mem_singleton.mp read
        cases write
    | true =>
      change a ∈ ({ kind := .read, place := p } : Access) :: RowEvent.accesses events at mem
      rcases List.mem_cons.mp mem with rfl | seen
      · cases write
      · exact free a seen
  intro a mem write
  rw [RowEvent.accesses_append, RowEvent.accesses_append] at mem
  rcases List.mem_append.mp mem with before | saved
  · rcases List.mem_append.mp before with earlier | read
    · exact first a earlier write
    · change a ∈ [({ kind := .read, place := q } : Access)] at read
      cases List.mem_singleton.mp read
      cases write
  · change a ∈ [({ kind := .write, place := temp } : Access)] at saved
    cases List.mem_singleton.mp saved
    exact apart

/-- The operand of this expression, the old value's physical source,
and the stores on either side of saving the displaced value. -/
structure Delivery (r : StrandReach) (s t : Store) (es : List RowEvent)
    (left : Bool) (eval : List Owned → Except String Owned) (E : Row Held)
    (old q temp : Place) (u d : Owned) (op : Owned → Owned → Owned) (T : Owned → Prop)
    (mid saved : Store) (events : List RowEvent) : Prop where
  operand : execRow r E s [] = .ok mid events (.goto (.owned d))
  operandType : T d
  result : eval (pairOf left u d) = .ok (op u d)
  resultType : T (op u d)
  source : s.get? old = some (.owned u)
  current : mid.get? q = some (.owned u)
  save : mid.put temp (some (.owned u)) = some saved
  unchanged : saved.get? q = some (.owned u)
  put : saved.put q (some (.owned (op u d))) = some t
  log : es = ((operandEvents left old events ++ [accessAt .read q]) ++
    [accessAt .write temp]) ++ [accessAt .write q]
  finalWrite : FinalWrite q es
  displacedValue : t.get? temp = some (.owned u)

section
variable {left : Bool} {eval : List Owned → Except String Owned} {E : Row Held}
  {old : Place} {d : Owned} {op : Owned → Owned → Owned}
  {mid saved : Store} {events : List RowEvent}

/-- An alternative operand must come from the same execution of the
source expression. No cancellation property of the operation is used. -/
theorem operandUnique {d' : Owned} {mid' : Store} {events' : List RowEvent}
    (actual : execRow r E s [] = .ok mid events (.goto (.owned d)))
    (other : execRow r E s [] = .ok mid' events' (.goto (.owned d'))) :
    d = d' ∧ mid = mid' ∧ events = events' := by
  obtain ⟨stores, records, control⟩ := RowResult.ok.inj (actual.symm.trans other)
  cases control
  exact ⟨rfl, stores, records⟩

/-- Keep the expression before grafting. Equality of the compiled rows
alone need not identify the operand of a non-injective operation. -/
structure Assignment where
  left : Bool
  eval : List Owned → Except String Owned
  operand : Row Held
  source : Place
  target : Place
  temporary : Place
  hold : Held → Held

def Assignment.Matches (a : Assignment) (r : StrandReach) (start : Row P) (ctl : Control P)
    (left : Bool) (eval : List Owned → Except String Owned) (E : Row Held)
    (old q temp : Place) : Prop :=
  a.operand = E ∧ a.left = left ∧ a.eval = eval ∧
  a.source.redirectBy r.redirect = old ∧ a.target.redirectBy r.redirect = q ∧
  a.temporary.redirectBy r.redirect = temp ∧
  (∀ v, a.hold (.owned v) = .owned v) ∧
  start = accRow left eval a.source E (displace a.hold a.target a.temporary ctl)

theorem Delivery.atEdit {row : Row P} {i : Nat} {w : Option Held}
    (h : Delivery r s t es left eval E old q temp u d op T mid saved events)
    {a : Assignment} (instruction : a.Matches r row ctl left eval E old q temp)
    (edit : CellWriteValues.At r row s t es ctl i q w) :
    i = ((operandEvents left old events ++ [accessAt .read q]) ++ [accessAt .write temp]).length ∧
    w = some (.owned (op u d)) ∧ T (op u d) ∧
    execRow r a.operand s [] = .ok mid events (.goto (.owned d)) := by
  refine ⟨?_, (h.finalWrite.installed edit).trans (StateProof.get?_put_self h.put), h.resultType,
    by rw [instruction.1]; exact h.operand⟩
  obtain ⟨prior, log, quiet⟩ := h.finalWrite
  obtain ⟨a, v, seen, place, writes, _⟩ := edit.record
  have lt := (List.getElem?_eq_some_iff.mp seen).1
  have lower : prior.length ≤ i := by
    apply Nat.le_of_not_gt
    intro early
    rw [log, List.getElem?_append_left early] at seen
    have off := quiet a (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? seen, rfl⟩) writes
    rw [place, Place.overlaps, ov_covers_refl] at off
    cases off
  have size := congrArg List.length (log.symm.trans h.log)
  rw [log, List.length_append, List.length_singleton] at lt
  simp only [List.length_append, List.length_singleton] at size ⊢
  omega

end

/-- Includes the case where a temporary supplies the old value. In that
case the source proof must show it still holds the current value. -/
theorem accumulate {old : Place} {left : Bool} {eval : List Owned → Except String Owned}
    {op : Owned → Owned → Owned} {E : Row Held} {hold : Held → Held} {identity : Owned}
    (hit : p.redirectBy r.redirect = q)
    (get : s.get? q = some (.owned u)) (saved : s.get? (old.redirectBy r.redirect) = some (.owned u))
    (typed : T u) (law : (AccRow.mk op identity).Lawful T) (rule : Combines left eval op T)
    (owned : ∀ w, hold (.owned w) = .owned w) (apart : (temp.redirectBy r.redirect).overlaps q = false)
    (free : ∀ mid events h, execRow r E s [] = .ok mid events (.goto h) →
      ∀ a ∈ RowEvent.accesses events, a.place.overlaps (old.redirectBy r.redirect) = false ∧
        a.place.overlaps q = false)
    (run : execRow r (accRow left eval old E (displace hold p temp finish)) s [] = .ok t es ctl) :
    ctl = finish ∧ ∃ d mid beforePut events,
      Delivery r s t es left eval E (old.redirectBy r.redirect) q (temp.redirectBy r.redirect)
        u d op T mid beforePut events := by
  subst q
  obtain ⟨mid, events, d, operand, td, _, tail⟩ :=
    operation saved typed rule (fun _ _ _ h a ha => (free _ _ _ h a ha).1) run
  have quiet := fun a ha => (free _ _ _ operand a ha).2
  have same := row_preserves operand quiet
  have current := (same.1.2 _ (ov_covers_refl _)).symm.trans get
  obtain ⟨beforePut, save, unchanged, last, eq, log⟩ := displaced owned current apart tail
  have back : (p.redirectBy r.redirect).overlaps (temp.redirectBy r.redirect) = false := by
    rw [Place.overlaps, Bool.or_comm]
    exact apart
  refine ⟨eq, d, mid, beforePut, events, operand, td, rule.value u d typed td,
    law.2.1 u d typed td, saved, current, save, unchanged, last, log, ?_,
    (FrameStep.get?_put_apart last back).trans (StateProof.get?_put_self save)⟩
  rw [log]
  exact finalLog quiet apart

theorem memberMark {c : SiteCode} {w : MemberAt} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}
    {x name : String} {e : Tree} {act : ActId} {result : Control SourcePt}
    (point : SetPoint c w pt f pi x e) (found : pi.scope.lookup x = some name)
    (constant : constant? c.base.params c.base.source e = some v) (marked : c.marks pt.fn pt.pos = true)
    (hit : (w.place act (.binding act name)).redirectBy r.redirect = q)
    (run : execRow r (Code.rowAt c pt act) s [] = .ok t es result) :
    FinalWrite q es ∧ t.get? q = some (.owned v) ∧ Transfers result := by
  rcases point.marks (act := act) found constant marked with dead | ⟨control, transfer, row⟩
  · exact (dead.no run).elim
  rw [row] at run
  obtain ⟨exact_, value⟩ := mark hit run
  exact ⟨exact_, value, (put run).1.symm ▸ transfer⟩

/-- Use the source point's own row and its independent operand execution.
The binding supplying the old value may be a temporary. -/
theorem memberOperation {c : SiteCode} {w : MemberAt} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}
    {x name o row : String} {e atom : Tree} {act : ActId} {result : Control SourcePt}
    {tok : Tok} {left : Bool} {op : Owned → Owned → Owned} {identity : Owned}
    (point : SetPoint c w pt f pi x e) (found : pi.scope.lookup x = some name)
    (binary : binaryRow? c.base.params c.base.source e =
      some (row, if left then named tok else atom, if left then atom else named tok))
    (source : pi.scope.lookup tok.text = some o)
    (held : c.base.params.displaced c.base.source { pt with caller := none } act ≠ some .vacant)
    (local_ : w.isOuter displacedName = false) (home : w.home act displacedName = act)
    (hit : (w.place act (.binding act name)).redirectBy r.redirect = q)
    (get : s.get? q = some (.owned u))
    (saved : s.get? ((w.place act (.binding act o)).redirectBy r.redirect) = some (.owned u))
    (typed : T u) (law : (AccRow.mk op identity).Lawful T)
    (rule : Combines left (c.base.params.operation row []) op T)
    (apart : ((Place.binding act displacedName).redirectBy r.redirect).overlaps q = false)
    (free : ∀ mid events h, execRow r (c.operandRow pt act pi atom) s [] = .ok mid events (.goto h) →
      ∀ a ∈ RowEvent.accesses events,
        a.place.overlaps ((w.place act (.binding act o)).redirectBy r.redirect) = false ∧
        a.place.overlaps q = false)
    (run : execRow r (Code.rowAt c pt act) s [] = .ok t es result) :
    Transfers result ∧
    (Assignment.mk left (c.base.params.operation row []) (c.operandRow pt act pi atom)
      (w.place act (.binding act o)) (w.place act (.binding act name))
      (.binding act displacedName) (w.held act)).Matches r (Code.rowAt c pt act) result
        left (c.base.params.operation row []) (c.operandRow pt act pi atom)
        ((w.place act (.binding act o)).redirectBy r.redirect) q
        ((Place.binding act displacedName).redirectBy r.redirect) ∧
    ∃ d mid beforePut events,
      Delivery r s t es left (c.base.params.operation row []) (c.operandRow pt act pi atom)
        ((w.place act (.binding act o)).redirectBy r.redirect) q
        ((Place.binding act displacedName).redirectBy r.redirect) u d op T mid beforePut events := by
  rcases point.accumulates found binary source held local_ home with dead | ⟨_, _, _, _, _, made⟩
  · exact (dead.no run).elim
  rw [made] at run
  obtain ⟨eq, delivery⟩ := accumulate hit get saved typed law rule (fun _ => rfl) apart free run
  refine ⟨.inr ⟨_, _, _, eq⟩, ⟨rfl, rfl, rfl, rfl, hit, rfl, fun _ => rfl, ?_⟩, delivery⟩
  rw [eq]
  exact made

#print axioms FinalWrite.installed
#print axioms FinalWrite.exact
#print axioms FinalWrite.typedEdits
#print axioms operandUnique
#print axioms Delivery.atEdit
#print axioms memberOperation
#print axioms accumulate
#print axioms memberMark
#print axioms operation
#print axioms displaced
#print axioms mark

end Kernel.CellDelivery
