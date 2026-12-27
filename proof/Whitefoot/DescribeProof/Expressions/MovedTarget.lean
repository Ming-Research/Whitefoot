import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.DescribeProof.Expressions.HolderReads
import Whitefoot.DescribeProof.Expressions.TakenApart
import Whitefoot.OwnProofs.CopiedTarget
import Whitefoot.OwnProofs.CutRowEvents
import Whitefoot.OwnProofs.ExitBinderSet

/-!
# The arguments after a moved target (part L8, #2154)

An in-place update that moves its target takes the target's value before it
evaluates its other arguments, where its acts only read it. So the row goes on
in a store that has nothing at the target, and the acts in one that still has
the value. The two hold the same at every place apart from the target
(`SameOff`).

No access the row attempts after the take touches the target, a place above it
or one below it (`takes_apart`). A row looks at its store only at the places it
accesses, so it goes the same way from either store: to the same control with
the same records, or to a stop for the same reason (`row_same_off`).
-/

namespace Kernel

/-! ## The row takes the target once -/

namespace EventCut

open PlaceReads FirstAccess

section Marks
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {k : Nat} {e : Ev Ty}
  {s : SAccess Ty}

/-- An event that takes a place and marks it as an update's target is an
in-place update. -/
theorem marked_update (mem : s ∈ evAccesses kw c st k e) (kind : s.kind = .consume) (mark : s.updateTarget = true) :
    ∃ p f args ws, e = .update p f args ws := by
  have nonread : s.kind ≠ .read := by rw [kind]; simp
  have operand : ∀ x : Arg Ty, s ∉ RowTail.argAccesses kw c st x := fun x h => by
    have plain := (operand_takes h nonread).2
    rw [mark] at plain
    cases plain
  have leaf : ∀ l : Leaf Ty, s ∉ leafAccesses kw c st l := fun l h => operand (.own l) h
  have resolved : ∀ p : RPlace Ty, s ∉ resolveAccesses kw c st p := fun p h => nonread (resolveAccesses_read h)
  have other : ∀ (kind : AccessKind) (ls : List (Loc Ty)) p v, s ≠ ⟨kind, ls, false, p, v⟩ := by
    rintro kind ls p v rfl
    cases mark
  cases goes : e.endsStep with
  | false =>
    have plain := CutRow.unmarked_event goes s mem
    rw [mark] at plain
    cases plain
  | true =>
    cases e with
    | update p f args ws => exact ⟨p, f, args, ws, rfl⟩
    | call f args ws dest tail =>
      exfalso
      cases tail with
      | true => simp [Ev.endsStep] at goes
      | false =>
        simp only [evAccesses, Bool.false_eq_true, ↓reduceIte, List.append_nil] at mem
        obtain ⟨x, _, mem⟩ := List.mem_flatMap.mp mem
        cases x with
        | own l => exact leaf l mem
        | ref p => exact resolved p mem
    | ret ss r =>
      exfalso
      obtain ⟨l, _, mem⟩ := List.mem_flatMap.mp mem
      exact leaf l mem
    | share x src t =>
      exfalso
      obtain ⟨l, _, mem⟩ := List.mem_flatMap.mp mem
      exact leaf l mem
    | start f args dest =>
      exfalso
      obtain ⟨l, _, mem⟩ := List.mem_flatMap.mp mem
      exact leaf l mem
    | transfer f n =>
      exfalso
      obtain ⟨i, _, mem⟩ := List.mem_flatMap.mp mem
      rcases List.mem_cons.mp mem with eq | mem
      · exact other _ _ _ _ eq
      · split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        · rcases mem with eq | eq <;> exact other _ _ _ _ eq
        · exact other _ _ _ _ mem
        · exact other _ _ _ _ mem
    | test p v =>
      exfalso
      rcases List.mem_append.mp mem with mem | mem
      · exact resolved _ mem
      · exact other _ _ _ _ (List.mem_singleton.mp mem)
    | branch p =>
      exfalso
      rcases List.mem_append.mp mem with mem | mem
      · exact resolved _ mem
      · exact other _ _ _ _ (List.mem_singleton.mp mem)
    | handle x h =>
      exfalso
      rcases List.mem_append.mp mem with mem | mem
      · exact resolved _ mem
      · exact other _ _ _ _ (List.mem_singleton.mp mem)
    | atomicBegin x h guard =>
      exfalso
      rcases List.mem_append.mp mem with mem | mem
      · exact resolved _ mem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with eq | eq <;> exact other _ _ _ _ eq
    | _ => first | (simp [Ev.endsStep] at goes; done) | (simp [evAccesses] at mem; done)

end Marks

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- After a row took the target of an in-place update, each access it attempts
is a read or takes a value, at a place apart from the target. -/
theorem marked_apart (d : RowPart C P Ty) (headers : HeadersMatchTheirStatements d.R)
    (transfers : transfersFollowTailCalls d.R.prog = true) (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true) {acc : Access} {value : Option Held}
    (starts : d.row.attempt d.st.reach = .access acc value) {a : Access} (mem : a ∈ RowEvent.accesses d.events)
    (kind : a.kind = .consume) (mark : a.updateTarget = true) :
    a.place.overlaps acc.place = false ∧ acc.kind ≠ .write := by
  obtain ⟨plain, sa, index, matched, held, stores⟩ := d.next starts
  have T : Tries d acc value sa := ⟨starts, plain, matched, held, stores⟩
  -- the node's access that the take realizes
  obtain ⟨i, made⟩ := List.getElem?_of_mem mem
  have lt : i < d.made := (List.getElem?_eq_some_iff.mp made).1
  obtain ⟨s, at_, kind', mark'⟩ : ∃ s, (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some s ∧
      s.kind = .consume ∧ s.updateTarget = true := by
    obtain ⟨row₂, s₂, acc₂, a', added, next, t, rest, path₂, move, size, eq⟩ := CutRow.cut_at d.path lt
    have same := (CutRow.access_made move eq).1
    rw [size, made] at same
    obtain rfl := Option.some.inj same
    obtain ⟨_, sb, index, _, _, kinds, marks, _⟩ := CutRow.access_at d path₂ move
    rw [size] at index
    exact ⟨sb, index, kinds ▸ kind, marks ▸ mark⟩
  cases ordinary : d.node.transfers with
  | true =>
    -- a transfer marks nothing
    exfalso
    have mem := List.mem_of_getElem? at_
    rw [RowPart.transfer_accesses d ordinary] at mem
    obtain ⟨j, _, mem⟩ := List.mem_flatMap.mp mem
    unfold AttemptsRealized.passAccesses at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · cases mark'
    · split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      · rcases mem with rfl | rfl <;> cases mark'
      · subst mem
        cases mark'
      · subst mem
        cases mark'
  | false =>
    obtain ⟨pre, e, post, left, right, split, inside, count⟩ :=
      nodeAccesses_at d.widths d.context d.node.evs 0 d.input _ _ index
    rw [Nat.zero_add] at inside
    have eq : accs d pre e = left ++ sa :: right := inside
    have count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length := count
    obtain ⟨I⟩ := inside_at d headers transfers named states ordinary
      (partBoundariesHold C P Ty d transfers named ordinary) split (by omega)
    have low : (RowEvent.accesses I.acc₁).length ≤ i := by
      -- no event before this one ends the row's step, as an update does
      refine Nat.le_of_not_lt fun before => ?_
      rw [I.count₁] at before
      have there : s ∈ nodeAccessesFrom d.widths d.context 0 d.input pre := by
        have at_ := at_
        rw [split] at at_
        unfold nodeAccesses at at_ before
        rw [nodeAccessesFrom_append, List.getElem?_append_left before] at at_
        exact List.mem_of_getElem? at_
      obtain ⟨x, hx, k, st, of_⟩ := BinderSet.mem_nodeAccessesFrom d.context pre 0 d.input s there
      obtain ⟨p, f, args, ws, rfl⟩ := marked_update of_ kind' mark'
      have goes := I.S.goes hx
      simp [Ev.endsStep] at goes
    have inLeft : s ∈ left := I.since eq count low lt at_
    obtain ⟨p, f, args, ws, rfl⟩ := marked_update (e := e) (c := d.context) (st := d.after pre) (k := pre.length)
      (kw := d.widths) (s := s) (by
        show s ∈ accs d pre e
        rw [eq]
        exact List.mem_append_left _ inLeft) kind' mark'
    have whole : resolveAccesses d.widths d.context (d.after pre) p ++ targetAccess d.context (d.after pre) p ::
        args.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right := by
      rw [← eq]
      exact (List.append_assoc _ [targetAccess d.context (d.after pre) p] _).symm
    have unread : s ∉ resolveAccesses d.widths d.context (d.after pre) p := fun h => by
      have read := resolveAccesses_read h
      rw [kind'] at read
      cases read
    rcases split_append _ _ whole with ⟨r, first⟩ | ⟨l, before, rest⟩
    · exact absurd (by rw [first]; exact List.mem_append_left _ inLeft) unread
    · cases l with
      | nil =>
        rw [List.append_nil] at before
        exact absurd (before ▸ inLeft) unread
      | cons x l =>
        rw [List.cons_append, List.cons.injEq] at rest
        obtain ⟨rfl, rest⟩ := rest
        refine ⟨update_apart I eq count before rest T low made (by rw [kind]; simp), fun write => ?_⟩
        have mem : sa ∈ args.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) := by
          rw [rest]
          simp
        obtain ⟨y, _, mem⟩ := List.mem_flatMap.mp mem
        have write : sa.kind = .write := (RowOwners.match_loc matched).1.symm.trans write
        have takes_ := (operand_takes mem (by rw [write]; simp)).1
        rw [write] at takes_
        cases takes_

end EventCut

/-! ## Two stores that differ at the target alone -/

namespace DescribeProof

private theorem not_above_consumed {s t : Store} {p q : Place} (put : s.put p none = some t)
    (exists_ : t.placeExists q = true) : p.covers q = true → q.path.length ≤ p.path.length := by
  intro covers
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨root, more, eq⟩ := ov_covers_iff.mp covers
  unfold Store.placeExists at exists_
  have held := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp exists_).1).2
    p.path.length (List.mem_range.mpr lt)
  have same : (⟨q.root, q.path.take p.path.length⟩ : Place) = p := by
    rw [root, ← eq, List.take_left]
  rw [same, Store.holds, StateProof.get?_put_self put] at held
  cases held

/-- Taking a value cannot create a place for a reference passed later. -/
theorem before_consume {s t : Store} {p q : Place} (put : s.put p none = some t)
    (exists_ : t.placeExists q = true) : s.placeExists q = true :=
  (PlaceFrame.put_exists_of_not_above put (not_above_consumed put exists_)).symm.trans exists_

/-- The row's store `u` is empty at the target. The other store `t` agrees
off it and includes every place still present in `u`, even an empty one. -/
structure SameOff (q : Place) (t u : Store) : Prop where
  empty : u.get? q = none
  holds : ∀ z, q.overlaps z = false → t.get? z = u.get? z
  acts : t.acts = u.acts
  shape : ∀ z, q.covers z ≠ true → (t.get? z).map Held.shape = (u.get? z).map Held.shape
  places : ∀ z, u.placeExists z = true → t.placeExists z = true

/-- What a store holds above a part taken, before and after. -/
theorem put_above {s t : Store} {r : Root} {pre : Path} {i : Nat} {rest : Path}
    (h : s.put ⟨r, pre ++ i :: rest⟩ none = some t) :
    ∃ v v', s.get? ⟨r, pre⟩ = some (.owned v) ∧ t.get? ⟨r, pre⟩ = some (.owned v') ∧
      v.setAt (i :: rest) none = some v' := by
  cases pre with
  | nil =>
    obtain ⟨y, v, v', none_, there, set, rfl⟩ := StateProof.put_part h
    cases y with
    | some _ => cases none_
    | none => exact ⟨v, v', there, by simp only [Store.get?, Store.root?_setRoot_self], set⟩
  | cons k ks =>
    obtain ⟨y, v, v', none_, root, set, rfl⟩ := StateProof.put_part h
    cases y with
    | some _ => cases none_
    | none =>
      rcases StateProof.Writes.put_child (List.cons_ne_nil k ks) set with
        ⟨e, _⟩ | ⟨a, b, before, there, _, below⟩
      · cases e
      · exact ⟨a, b, by simp [Store.get?, root, before],
          by simp only [Store.get?, Store.root?_setRoot_self, there, Option.map_some], below⟩

/-- Two stores that hold the same at a place do so after the same place is taken
from both. -/
theorem put_same {s t s' t' : Store} {p z : Place} (hs : s.put p none = some s') (ht : t.put p none = some t')
    (same : s.get? z = t.get? z) : s'.get? z = t'.get? z := by
  cases apart : p.overlaps z with
  | false => rw [StateProof.get?_put_apart hs apart, StateProof.get?_put_apart ht apart, same]
  | true =>
    obtain ⟨r, path⟩ := p
    obtain ⟨r', tail⟩ := z
    have gone := StateProof.get?_put_self hs
    have gone' := StateProof.get?_put_self ht
    simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.isPrefixOf_iff_prefix] at apart
    rcases apart with ⟨rfl, rest, rfl⟩ | ⟨rfl, rest, rfl⟩
    · rw [get?_below gone rest, get?_below gone' rest]
    · cases rest with
      | nil =>
        rw [List.append_nil] at gone gone'
        rw [gone, gone']
      | cons i rest =>
        obtain ⟨v, v', before, after, set⟩ := put_above hs
        obtain ⟨x, x', before', after', set'⟩ := put_above ht
        rw [before, before'] at same
        obtain rfl : v = x := by simpa using same
        rw [set] at set'
        obtain rfl := Option.some.inj set'
        rw [after, after']

theorem SameOff.put {q p : Place} {s t s' t' : Store} (same : SameOff q s t) (apart : q.overlaps p = false)
    (hs : s.put p none = some s') (ht : t.put p none = some t') : SameOff q s' t' where
  empty := (StateProof.get?_put_apart ht ((StateProof.overlaps_comm p q).trans apart)).trans same.empty
  holds := fun z off => put_same hs ht (same.holds z off)
  acts := (PlaceFrame.put_acts hs).trans (same.acts.trans (PlaceFrame.put_acts ht).symm)
  shape := fun z off => by
    by_cases below : p.covers z = true
    · rw [RowOwners.emptied hs below, RowOwners.emptied ht below]
    · rw [PlaceFrame.put_held hs below, PlaceFrame.put_held ht below, same.shape z off]
  places := fun z there => by
    rw [PlaceFrame.put_exists_of_not_above hs (not_above_consumed ht there)]
    exact same.places z (before_consume ht there)

/-- The take of a place leaves a store the same off it. -/
theorem SameOff.of_put {q : Place} {s s' : Store} (h : s.put q none = some s') : SameOff q s s' where
  empty := StateProof.get?_put_self h
  holds := fun _ apart => (StateProof.get?_put_apart h apart).symm
  acts := (PlaceFrame.put_acts h).symm
  shape := fun _ off => (PlaceFrame.put_held h off).symm
  places := fun _ => before_consume h

/-- An access a row makes from one of the stores, apart from `q`, is defined in
the other. -/
theorem SameOff.defined {q : Place} {t u : Store} {x : Held} {a : Access} {hs : List ObjId} (same : SameOff q t u)
    (apart : q.overlaps a.place = false) (there : u.get? a.place = some x) (ok : a.defined u hs = true) :
    a.defined t hs = true := by
  unfold Access.defined at ok ⊢
  simp only [Bool.and_eq_true] at ok ⊢
  refine ⟨⟨same.places _ ok.1.1, ?_⟩, ok.2⟩
  rw [Bool.or_eq_true]
  exact .inr (by unfold Store.holds; rw [same.holds _ apart, there]; rfl)

/-- The records have the take of an update's target at `q`. -/
def Took (q : Place) (acc : List RowEvent) : Prop :=
  ∃ a ∈ RowEvent.accesses acc, a.kind = .consume ∧ a.updateTarget = true ∧ a.place = q

theorem Took.more {q : Place} {acc : List RowEvent} (h : Took q acc) (added : List RowEvent) :
    Took q (acc ++ added) := by
  obtain ⟨a, mem, rest⟩ := h
  exact ⟨a, by rw [RowEvent.accesses_append]; exact List.mem_append_left _ mem, rest⟩

/-- Each access that a row attempts once it took the target `q` is a read or
takes a value, at a place apart from `q`. -/
def ApartFrom {P : Type} (r : StrandReach) (start : Row P) (initial : Store) (q : Place) : Prop :=
  ∀ {row : Row P} {u : Store} {acc : List RowEvent} {a : Access} {value : Option Held},
    RowPrefix r start initial row u acc → Took q acc → row.attempt r = .access a value →
      q.overlaps a.place = false ∧ a.kind ≠ .write

/-- Once a row took the target `q`, it goes the same way from its own store and
from one that is the same off `q`: to the same control with the same records,
or to a stop of an operation's for the same reason. -/
theorem row_same_off {P : Type} {r : StrandReach} {start : Row P} {initial : Store} {q : Place}
    (apart : ApartFrom r start initial q) : ∀ (row : Row P) {t u : Store} {acc : List RowEvent},
      RowPrefix r start initial row u acc → Took q acc → SameOff q t u →
      match execRow r row u acc with
      | .ok u' evs c => ∃ t', execRow r row t acc = .ok t' evs c ∧ SameOff q t' u'
      | .stuck why => stuckOwner why = some .operations → execRow r row t acc = .stuck why := by
  intro row
  induction row with
  | read p k ih =>
    intro t u acc path took same
    obtain ⟨off, _⟩ := apart path took rfl
    simp only [execRow]
    cases there : u.get? (p.redirectBy r.redirect) with
    | none =>
      cases ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined u r.holding <;>
        exact fun owner => absurd owner (by decide +kernel)
    | some x =>
      cases ok : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined u r.holding with
      | false =>
        intro owner
        exact absurd owner (by decide +kernel)
      | true =>
        rw [same.defined off there ok, (same.holds _ off).trans there]
        exact ih x (path.step (.read rfl ok there)) (took.more _) same
  | consume p k mark ih =>
    intro t u acc path took same
    obtain ⟨off, _⟩ := apart path took rfl
    simp only [execRow]
    cases there : u.get? (p.redirectBy r.redirect) with
    | none =>
      cases ({ kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } : Access).defined u
          r.writeHolding <;>
        exact fun owner => absurd owner (by decide +kernel)
    | some x =>
      cases ok : ({ kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } : Access).defined u
          r.writeHolding with
      | false =>
        intro owner
        exact absurd owner (by decide +kernel)
      | true =>
        have there' := (same.holds _ off).trans there
        obtain ⟨u', hu⟩ := FirstAccess.put_none (s := u) (q := p.redirectBy r.redirect)
          (by unfold Store.holds; rw [there]; rfl)
        obtain ⟨t', ht⟩ := FirstAccess.put_none (s := t) (q := p.redirectBy r.redirect)
          (by unfold Store.holds; rw [there']; rfl)
        rw [same.defined off there ok, there', hu, ht]
        exact ih x (path.step (.consume rfl ok there hu)) (took.more _) (same.put off ht hu)
  | write p v next _ =>
    intro t u acc path took _
    exact absurd rfl (apart path took rfl).2
  | claim p f k _ =>
    intro t u acc path took _
    exact absurd rfl (apart path took rfl).2
  | outside why =>
    intro t u acc _ _ _
    exact fun _ => rfl
  | finish c =>
    intro t u acc _ _ same
    exact ⟨t, rfl, same⟩

section Rows
variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}

/-- A row of an accepted program that took an update's target touches nothing at,
above or under it after. -/
theorem takes_apart (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand) (q : Place) :
    ApartFrom strand.reach (Code.rowAt (R.code src) f.point f.act) m.store q := by
  rintro row u acc a value path ⟨b, mem, kind, mark, rfl⟩ starts
  obtain ⟨good, run⟩ := row_runs h free reach ready found
  obtain ⟨fn, j, b', node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  exact EventCut.marked_apart (RowPart.ofPrefix good (h.ownership.attempts free) run point body atNode state path)
    (h.ownership.headers free) h.ownership.transfers h.ownership.named h.ownership.states starts mem kind mark

end Rows

end DescribeProof
end Kernel
