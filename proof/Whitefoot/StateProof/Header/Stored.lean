module

public import Whitefoot.StateProof.Header.Listed
public import Whitefoot.StateProof.Header.Refill
public import Whitefoot.StateProof.Header.RowWindow

/-!
# Closing a call's writes at a loop header (STATE-3, STATE-5)

A selected operand supplies its window from the version before the
call. The row's result replaces the effects at that window. A target
not selected leaves the old content, discharging just its condition.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

open Growing

variable {σ : StateSetting} {v : SValuation} {memo : List (String × Option Held)}
  {types : String → Option σ.Ty} {call : TableCall} {t : TableTarget} {k i : Nat}
  {x old name : String} {ts : List TableTarget} {p : Place} {q : Path} {cs : List ChangedPlace}
  {ty : σ.Ty} {o a b : Owned} {N R : PlaceSet} {d : Differing}

/-- The result goes back at the target's own path. A change of variant
earlier in the iteration is itself covered by the list. -/
theorem supplied_window (laws : StateLaws σ) (ok : cs.any ChangedPlace.everyValue = false)
    (op : σ.rowOp call.callee = some call.op) (param : (σ.rowRefs call.callee)[k]? = some (x, i))
    (arg : call.operands[i]? = some (.ref ts)) (mem : t ∈ ts) (rows : ListedRows σ call.callee x t.src cs)
    (picks : call.operands.all (TableOperand.picksOne v memo) = true)
    (active : t.target.selected v memo = true) (place : t.place v memo = some (p, q))
    (within : t.src.within σ (v.place t.src.root) (t.src.projection.bind (contentIn memo))
      (contentIn memo t.src.ref) (types t.src.ref) (some ty) (contentValue memo t.before) = true)
    {ws : List Owned} {result : Owned} (gives : call.gives σ v memo types = some (ws, result)) (out : ws[k]? = some b)
    (start : AtPlaces (namedAt σ cs t.src.projection.isSome ty) (roomsAt σ cs t.src.projection.isSome ty) o
      (contentIn memo t.before))
    (prior : Tracks v memo (namedAt σ cs t.src.projection.isSome ty) (roomsAt σ cs t.src.projection.isSome ty) o
      (.window t.src t.before none) (contentIn memo old))
    (oldVal : contentValue memo old = some a) :
    DiffersAt (namedAt σ cs t.src.projection.isSome ty) (roomsAt σ cs t.src.projection.isSome ty)
      o ((b.putPart q a).getD a) := by
  obtain ⟨arr, w, u, ref, hw, read, overlay⟩ := row_window laws op param arg mem picks active place gives out
  have before := start.value hw
  have closed := named_closed cs t.src.projection.isSome ty
  unfold TableTarget.place at place
  rw [active, ite_eq_left (rfl : true = true)] at place
  split at place
  · next p' ks cap =>
    obtain ⟨q', path, eq⟩ := Option.map_eq_some_iff.1 place
    obtain ⟨ep, eq'⟩ := Prod.mk.inj eq
    subst p' q'
    have current := (prior.1 p ks q cap path).value oldVal
    cases locs : t.src.locs.isEmpty with
    | true =>
      rw [empty_window_changes rows locs cap path] at overlay
      have same : u = b := overlay
      subst u
      refine put_unchanged closed before (current.mono ?_ (fun _ r => .inl r)) read
      exact fun _ h => h.resolve_right fun e => Bool.false_ne_true (e.1.symm.trans locs)
    | false =>
      rw [cap, hw] at within
      have inner := row_part laws ok rows locs within ref path before read overlay
      refine put_window closed (window_closed closed _ _ _) current (fun _ h => h.imp id And.right) ?_ inner
      unfold RangeSource.within at within
      rw [locs, Bool.false_or] at within
      have clear : (t.src.versionPath (v.place t.src.root) (t.src.projection.bind (contentIn memo)) p).all
          (fun r => (some w).all (·.unmapped r)) = true := by
        simp only [Option.any_some, heldPlaces, List.all_cons, List.all_nil, Bool.and_true] at within
        exact (Bool.and_eq_true_iff.1 within).2
      rw [path] at clear
      intro y r m eq ne hm
      apply Classical.byContradiction
      intro away
      obtain ⟨s, hs⟩ := (before.map_at closed y away).1 ⟨m, hm⟩
      exact unmapped_iff.1 (show w.unmapped q = true from clear) y r eq ne s hs
  · cases place

/-- What is written back when the operand is selected. If the row can
give no window and the version has content anyway, the effects already
describe all changes. -/
theorem stored_selected (laws : StateLaws σ) (ok : cs.any ChangedPlace.everyValue = false)
    (op : σ.rowOp call.callee = some call.op) (param : (σ.rowRefs call.callee)[k]? = some (x, i))
    (arg : call.operands[i]? = some (.ref ts)) (mem : t ∈ ts) (rows : ListedRows σ call.callee x t.src cs)
    (active : t.target.selected v memo = true) (typed : types t.before = some ty)
    (start : AtPlaces (namedAt σ cs t.src.projection.isSome ty) (roomsAt σ cs t.src.projection.isSome ty) o
      (contentIn memo t.before))
    (prior : Tracks v memo (namedAt σ cs t.src.projection.isSome ty) (roomsAt σ cs t.src.projection.isSome ty) o
      (.window t.src t.before none) (contentIn memo old)) :
    AtPlaces (namedAt σ cs t.src.projection.isSome ty) (roomsAt σ cs t.src.projection.isSome ty) o
      (nodeContent σ v memo types ⟨name, .ver (.stored old call k t), ty⟩) ∨
    (σ.changesLess call.callee = false ∧
      nodeContent σ v memo types ⟨name, .ver (.stored old call k t), ty⟩ = contentIn memo old) := by
  simp only [nodeContent]
  cases lacks : call.lacks σ v memo types k t with
  | true => exact .inl fun _ h => nomatch h
  | false =>
    unfold TableCall.lacks at lacks
    rw [active, Bool.true_and, typed] at lacks
    obtain ⟨both, less⟩ := Bool.or_eq_false_iff.1 lacks
    obtain ⟨picks, within⟩ := Bool.or_eq_false_iff.1 both
    simp only [Bool.not_eq_false'] at picks within
    by_cases has : ((t.place v memo).isSome && (call.gives σ v memo types).any fun g => (g.1[k]?).isSome) = true
    · obtain ⟨somePlace, window⟩ := Bool.and_eq_true_iff.1 has
      obtain ⟨⟨p, q⟩, hp⟩ := Option.isSome_iff_exists.1 somePlace
      obtain ⟨⟨ws, result⟩, gives, h⟩ := CallWrites.any_some window
      obtain ⟨b, out⟩ := Option.isSome_iff_exists.1 (show (ws[k]?).isSome = true from h)
      left
      intro y got
      cases ha : contentValue memo old with
      | none =>
        rw [ha] at got
        have own : contentIn memo old = some (.owned y) := got
        simp [contentValue, own] at ha
      | some a =>
        have d := supplied_window laws ok op param arg mem rows picks active hp within gives out start prior ha
        have put : call.puts σ v memo types k t a = b.putPart q a := by
          simp [TableCall.puts, gives, hp, out]
        rw [ha, Option.bind_some, put] at got
        cases hb : b.putPart q a with
        | none =>
          rw [hb] at got d
          have own : contentIn memo old = some (.owned y) := got
          rw [contentValue_some ha] at own
          cases own
          exact d
        | some z =>
          rw [hb] at got d
          cases got
          exact d
    · right
      refine ⟨by simpa [has] using less, ?_⟩
      have no : ∀ a, call.puts σ v memo types k t a = none := by
        intro a
        unfold TableCall.puts
        split
        · next ws result p q gives hp =>
          cases out : ws[k]? with
          | none => rfl
          | some b => exact absurd (by simp [hp, gives, out]) has
        · rfl
      cases contentValue memo old with
      | none => rfl
      | some a => rw [Option.bind_some, no]; rfl

variable {due : List (Cond × Option TargetChoice)}

/-- If the target is off, deleting its condition does not change whether
any outstanding condition holds. -/
theorem stored_off (off : t.target.selected v memo = false)
    (prior : Tracks v memo N R o (.window t.src t.before (some due)) (contentIn memo old))
    (checked : (match due.filter (· != (t.target.cond, t.target.choice)) with
      | [] => some Differing.listed
      | rest => some (.window t.src t.before (some rest))) = some d) :
    Tracks v memo N R o d (contentIn memo old) := by
  have kept : ∀ rest, due.filter (· != (t.target.cond, t.target.choice)) = rest →
      (∀ pair ∈ rest, (v.holds pair.1 && choiceHolds memo pair.2) = false) →
      AtPlaces N R o (contentIn memo old) := by
    intro rest eq noneOn
    apply prior.2 due rfl
    intro pair mem
    by_cases same : pair = (t.target.cond, t.target.choice)
    · subst pair
      exact off
    · exact noneOn pair (by rw [← eq]; exact List.mem_filter.2 ⟨mem, bne_iff_ne.2 same⟩)
  cases eq : due.filter (· != (t.target.cond, t.target.choice)) with
  | nil =>
    rw [eq] at checked
    cases checked
    exact kept [] eq fun _ mem => nomatch mem
  | cons pair rest =>
    rw [eq] at checked
    cases checked
    refine ⟨prior.1, ?_⟩
    intro l el
    cases el
    exact kept _ eq

private theorem checked_some {P : Prop} [Decidable P] {result : Option Differing}
    (h : (if P then result else none) = some d) : P ∧ result = some d := by
  split at h
  · next yes => exact ⟨yes, h⟩
  · cases h

/-- Reading the node check and the row's postcondition together. The
pending changes have to be to the same source in the same version. -/
theorem stored_tracks (laws : StateLaws σ) {r : String} {projection : Option String}
    {known : String → Option Differing} (ok : cs.any ChangedPlace.everyValue = false)
    (prev : ∀ y e, known y = some e → types y = some ty ∧
      Tracks v memo (namedAt σ cs projection.isSome ty) (roomsAt σ cs projection.isSome ty) o e (contentIn memo y))
    (checked : (Ver.stored old call k t).differing σ r projection cs known = some d) :
    Tracks v memo (namedAt σ cs projection.isSome ty) (roomsAt σ cs projection.isSome ty) o d
      (nodeContent σ v memo types ⟨name, .ver (.stored old call k t), ty⟩) := by
  simp only [Ver.differing] at checked
  obtain ⟨conditions, passed⟩ := checked_some checked
  simp only [Bool.and_eq_true, beq_iff_eq] at conditions
  obtain ⟨⟨⟨⟨⟨_, proj⟩, op⟩, operand⟩, first⟩, rows⟩ := conditions
  subst projection
  obtain ⟨x, i, param⟩ : ∃ x i, (σ.rowRefs call.callee)[k]? = some (x, i) := by
    cases hp : (σ.rowRefs call.callee)[k]? with
    | none => rw [hp] at operand; cases operand
    | some z => exact ⟨z.1, z.2, rfl⟩
  rw [param] at operand rows
  obtain ⟨ts, arg, mem⟩ : ∃ ts, call.operands[i]? = some (.ref ts) ∧ t ∈ ts := by
    cases ha : call.operands[i]? with
    | none => simp [ha] at operand
    | some a =>
      cases a with
      | value => simp [ha] at operand
      | ref ts => exact ⟨ts, rfl, by simpa [ha] using operand⟩
  have listed : ListedRows σ call.callee x t.src cs := by
    intro row member
    exact List.all_eq_true.1 rows (x, row) (List.mem_filter.2 ⟨member, by simp⟩)
  obtain ⟨typed, start⟩ := prev _ _ first
  have skip : t.target.selected v memo = false →
      nodeContent σ v memo types ⟨name, .ver (.stored old call k t), ty⟩ = contentIn memo old := by
    intro off
    have no : ∀ a, call.puts σ v memo types k t a = none := by
      intro a
      cases gives : call.gives σ v memo types <;> simp [TableCall.puts, TableTarget.place, off, gives]
    simp only [nodeContent, TableCall.lacks, off, Bool.false_and]
    cases contentValue memo old with
    | none => rfl
    | some a => rw [Option.bind_some, no]; rfl
  split at passed
  · next knownOld =>
    cases passed
    have prior := (prev _ _ knownOld).2
    cases active : t.target.selected v memo with
    | false => rw [skip active]; exact prior
    | true =>
      rcases stored_selected (name := name) laws ok op param arg mem listed active typed start
          (tracks_listed prior _) with yes | ⟨_, same⟩
      · exact yes
      · rw [same]
        exact prior
  · next src before due knownOld =>
    split at passed
    · next eq =>
      obtain ⟨hs, hb, less⟩ := eq
      subst before
      have prior := tracks_window_key hs (prev _ _ knownOld).2
      cases active : t.target.selected v memo with
      | false =>
        rw [skip active]
        exact stored_off active prior passed
      | true =>
        rcases stored_selected (name := name) laws ok op param arg mem listed active typed start
            ⟨prior.1, fun _ e => nomatch e⟩ with yes | ⟨no, _⟩
        · exact tracks_listed yes d
        · rw [less] at no
          cases no
    · cases passed
  · cases passed

end HeaderPlaces
end StateProof
end Kernel
