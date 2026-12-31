module

public import Whitefoot.OwnProofs.EntryOccupancy
public import Whitefoot.OwnProofs.RowEntryHolder
public import Whitefoot.OwnProofs.RowLastBinding
public import Whitefoot.OwnProofs.RowHeldFit
public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.StateOrigins

/-!
# Part L4, block D, part 6c2c (#1576): an outermost entry slot stays filled

A valid reference at the row's end selects a place `q` outside the
activation, not a constant's and under no reached entry target. Below `q`
lies an outermost entry target `e` that is a slot `p.below [slots, j]` and no
pending destination covers. `RowOuterEntryOccupied` asks that the window at
`p` still count `e` as filled in the store the row leaves.

The proof has two halves.

* Counted on entry. Each binding record of a user reference variable in the
  row selects places under a place of this activation, a constant, a reached
  entry target, the state an atomic begin of this node binds, or a target of
  a reference variable valid on entry (`Traced`): a formation's steps stay
  under the selection they start from (`fresh_under`), which a parameter's
  entry target, a binding, a constant, an earlier record of the row or, when
  the row has not rebound it, a holder valid at the node's entry gives
  (`formed_traced`). The length of selected entries is the exception, being
  under none of them, but it is a word, and no entry target is below a word
  (`length_traced`). The final selection of the valid holder is its last
  record's or, with no record, the one it held on entry (`origin_last`). The
  statement's premises leave only the holder's kind. That holder's target fits
  with no exempt place on entry (`frameAgrees`), so the window at `p`, which
  lies under it, has the shape of [WIN-1], and `e`, present on entry as an
  entry target, is among its filled slots (`counted`).
* Kept to the end. The row's end is an event boundary, at which a reached
  entry target is counted as filled exactly where it was on entry
  (`EntryOccupancy.occupancy_kept`).

No premise is added; the pending destinations, the output fit and the premise
that `e` is outermost are not needed.
-/

@[expose] public section


namespace Kernel
namespace OuterEntry

open EntryOccupancy

section Records

/-- `boundSoFar` of an append, read through `List.lookup`. -/
theorem lookup_append {β : Type} (g : String) (l2 : List (String × β)) :
    ∀ (l1 : List (String × β)), (l1 ++ l2).lookup g = (l1.lookup g).or (l2.lookup g)
  | [] => by simp [List.lookup]
  | (k, v) :: l1 => by
    cases hk : g == k <;> simp [List.lookup, hk, lookup_append g l2 l1]

theorem lookup_isSome {β : Type} {g : String} :
    ∀ {l : List (String × β)}, g ∈ l.map Prod.fst → (l.lookup g).isSome = true
  | [], h => by simp at h
  | (k, w) :: l, h => by
    cases hk : g == k
    · simp only [List.lookup, hk]
      have rest : g ∈ l.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with eq | mem
        · simp [eq] at hk
        · exact mem
      exact lookup_isSome rest
    · simp [List.lookup, hk]

/-- A name the bindings so far select from was bound by a record. -/
theorem lookup_record {act : ActId} {g : String} {o : Option Sel} :
    ∀ {prior : List RowEvent}, (boundSoFar act prior).lookup g = some o →
      ∃ ts base, RowEvent.refBind (.binding act g) ts base ∈ prior ∧ recordSel ts base.base = o
  | [], h => by simp [boundSoFar] at h
  | ev :: rest, h => by
    rw [show ev :: rest = [ev] ++ rest from rfl, boundSoFar_append, lookup_append] at h
    cases hl : (boundSoFar act rest).lookup g with
    | some v =>
      rw [hl] at h
      have hv : v = o := by simpa using h
      subst hv
      obtain ⟨ts, base, mem, eq⟩ := lookup_record hl
      exact ⟨ts, base, List.mem_cons_of_mem _ mem, eq⟩
    | none =>
      rw [hl] at h
      cases ev with
      | access _ _ => simp [boundSoFar] at h
      | refBind r ts base =>
        cases r with
        | binding a x =>
          by_cases ha : a = act
          · subst ha
            cases hgx : g == x with
            | false => simp [boundSoFar, List.lookup, hgx] at h
            | true =>
              have gx : g = x := beq_iff_eq.mp hgx
              subst gx
              simp [boundSoFar] at h
              exact ⟨ts, base, List.mem_cons_self, h⟩
          · simp [boundSoFar, ha] at h
        | _ => simp [boundSoFar] at h

/-- A record of a binding of the activation enters the bindings so far. -/
theorem record_mem {act : ActId} {g : String} {ts : List Place} {base : RefSupport} :
    ∀ {prior : List RowEvent}, RowEvent.refBind (.binding act g) ts base ∈ prior →
      (g, recordSel ts base.base) ∈ boundSoFar act prior
  | [], h => by cases h
  | ev :: rest, h => by
    rw [show ev :: rest = [ev] ++ rest from rfl, boundSoFar_append]
    rcases List.mem_cons.mp h with eq | mem
    · subst eq
      apply List.mem_append_right
      simp [boundSoFar]
    · exact List.mem_append_left _ (record_mem mem)

theorem recordSel_places {ts : List Place} {base : Option RunBase} {sel : Sel}
    (h : recordSel ts base = some sel) : sel.places = ts := by
  cases base with
  | some b =>
    simp only [recordSel, Option.some.injEq] at h
    subst h
    rfl
  | none =>
    rcases ts with _ | ⟨q, _ | ⟨q2, rest⟩⟩
    · simp [recordSel] at h
    · simp only [recordSel, Option.some.injEq] at h
      subst h
      rfl
    · simp [recordSel] at h

/-- A record's selection uses the states its targets and base lie in. -/
theorem recordSel_uses {ts : List Place} {base : Option RunBase} {sel : Sel} {o : ObjId}
    (h : recordSel ts base = some sel) : ExitFacts.SelUses sel o ↔ ExitHistory.Selects ts base (.state o) := by
  cases base with
  | some b =>
    simp only [recordSel, Option.some.injEq] at h
    subst h
    exact ⟨fun u => u.elim (fun r => .inr ⟨b, rfl, r⟩) .inl,
      fun u => u.elim .inr fun ⟨q, eq, r⟩ => .inl (by cases eq; exact r)⟩
  | none =>
    rcases ts with _ | ⟨q, _ | ⟨q2, rest⟩⟩
    · simp [recordSel] at h
    · simp only [recordSel, Option.some.injEq] at h
      subst h
      exact ⟨fun u => .inl ⟨q, List.mem_singleton_self q, u⟩,
        fun u => u.elim (fun ⟨p, mem, r⟩ => by rw [List.mem_singleton.mp mem] at r; exact r)
          fun ⟨_, no, _⟩ => by cases no⟩
    · simp [recordSel] at h

theorem sel_targets {held : Held} {x : Sel} (h : held.sel? = some x) : held.targets = some x.places := by
  cases held with
  | owned => simp [Held.sel?] at h
  | ref q =>
    simp only [Held.sel?, Option.some.injEq] at h
    subst h
    rfl
  | range b es =>
    simp only [Held.sel?, Option.some.injEq] at h
    subst h
    rfl

/-- The records before an access whose count does not pass the access's
are a prefix of the records before it. -/
theorem prior_prefix {events acc added tail prior tail0 rest : List RowEvent} {a : Access}
    {v : Option Held} (full : events = (acc ++ added) ++ tail) (start : added = .access a v :: rest)
    (cut : events = prior ++ tail0)
    (le : (RowEvent.accesses prior).length ≤ (RowEvent.accesses acc).length) : prior <+: acc := by
  have eq : prior ++ tail0 = acc ++ (.access a v :: (rest ++ tail)) := by
    rw [← cut, full, start]
    simp
  rcases List.append_eq_append_iff.mp eq with ⟨a', h1, _⟩ | ⟨c', h1, h2⟩
  · exact ⟨a', h1.symm⟩
  · cases c' with
    | nil => exact ⟨[], by simp [h1]⟩
    | cons y ys =>
      exfalso
      have hy : RowEvent.access a v = y := (List.cons.inj h2).1
      subst hy
      rw [h1] at le
      simp [RowEvent.accesses, List.filterMap_append] at le <;> omega

/-- The record at the end of a prefix that leaves a reference at a root:
the last binding record of the root, or the root's value at the start where
no record binds it. -/
theorem origin_last {P : Type} {reach : StrandReach} {start row : Row P} {initial s : Store}
    {prior : List RowEvent} (path : RowPrefix reach start initial row s prior)
    (claims : ∀ a value, RowEvent.access a value ∈ prior → a.claim = true →
      (value.bind Held.targets).isNone = true)
    {r : Root} {held : Held} {ts : List Place} (hr : s.root? r = some held) (ht : held.targets = some ts) :
    (initial.root? r = some held ∧ ¬ BindsRoot r prior) ∨ RowEvent.refBind r ts held.support ∈ prior := by
  induction path with
  | entry => exact .inl ⟨hr, fun ⟨_, _, h⟩ => by cases h⟩
  | @step row₁ s₁ acc₁ a₁ added₁ next₁ t₁ prev step ih =>
    have before := fun a value (h : RowEvent.access a value ∈ acc₁) =>
      claims a value (List.mem_append.mpr (.inl h))
    have here := fun a value (h : RowEvent.access a value ∈ added₁) =>
      claims a value (List.mem_append.mpr (.inr h))
    by_cases hb : BindsRoot r added₁
    · obtain ⟨ts', base', hm⟩ := hb
      obtain ⟨_, place, _⟩ := step.binding_write hm
      refine .inr (List.mem_append.mpr (.inr ?_))
      cases step with
      | write ha hd hp =>
        rw [place, Store.put_root] at hp
        rw [← Option.some.inj hp, Store.root?_setRoot_self] at hr
        obtain rfl := Option.some.inj hr
        rw [place]
        simp [RowEvent.ofWrite, ht]
      | read => simp at hm
      | consume => simp at hm
      | claim => simp at hm
    · rcases step.reference_origin here hr ht with old | new
      · rcases ih before old with ⟨init, free⟩ | rec
        · refine .inl ⟨init, ?_⟩
          rintro ⟨ts', base', hm⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact free ⟨ts', base', h1⟩
          · exact hb ⟨ts', base', h2⟩
        · exact .inr (List.mem_append.mpr (.inl rec))
      · exact .inr (List.mem_append.mpr (.inr new))

end Records

section Steps
variable {Ty : Type} [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- One step of a selection selects places under the places it starts
from, the referent step aside, in a frozen value, or the length of the entries
it starts from. -/
theorem sel_under {tc : TypeCells Ty} {val : Valuation} {st : Store} {x z : Sel} {a : StepR Ty}
    (h : selStep tc val st x a = some z) (nd : a ≠ .deref) :
    ∀ q ∈ z.places, q.root.isFrozen = false → (∃ y ∈ x.places, y.covers q = true) ∨
      ∃ b es i, x = .elems b es ∧ a = .measure i ∧ z = .one q ∧ q = b.below [Layout.lengths, es.length] := by
  intro q hq nf
  have slots (sub : Subscript) (b : Place) (hd c : Nat) (offs : List Nat)
      (mem : q ∈ slotPlaces sub b hd c offs) : b.covers q = true := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
    exact ov_covers_below _ _
  cases x with
  | one b =>
    refine .inl ⟨b, List.mem_singleton_self b, ?_⟩
    cases a with
    | deref => exact absurd rfl nd
    | content =>
      obtain ⟨o, rfl⟩ := RowOperands.selStep_enters h
      obtain rfl := List.mem_singleton.mp hq
      cases nf
    | field i =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      simp only [Sel.places, List.mem_singleton] at hq
      subst hq
      exact ov_covers_below _ _
    | payload _ i =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      simp only [Sel.places, List.mem_singleton] at hq
      subst hq
      exact ov_covers_below _ _
    | measure i =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      simp only [Sel.places, List.mem_singleton] at hq
      subst hq
      exact ov_covers_below _ _
    | index t i =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc, slotPlaces] at h
        subst h
        simp only [Sel.places, List.mem_singleton] at hq
        subst hq
        exact ov_covers_below _ _
    | range t lo hi =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc] at h
        subst h
        exact slots _ _ _ _ _ hq
    | page t k =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc] at h
        subst h
        exact slots _ _ _ _ _ hq
    | segAll t =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc] at h
        subst h
        exact slots _ _ _ _ _ hq
    | part t w =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc] at h
        subst h
        exact slots _ _ _ _ _ hq
    | segment t i =>
      cases desc : descriptor st b with
      | none =>
        cases hv : st.get? b with
        | none => simp [selStep, hv, desc] at h
        | some v => cases v <;> simp [selStep, hv, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        cases hv : st.get? b with
        | none => simp [selStep, hv, desc] at h
        | some v =>
          cases v with
          | owned w =>
            cases ext : tc.segmentExtent t w (val i) with
            | none => simp [selStep, hv, desc, ext] at h
            | some pr =>
              obtain ⟨lo, hi⟩ := pr
              simp [selStep, hv, desc, ext] at h
              subst h
              exact slots _ _ _ _ _ hq
          | ref _ _ => simp [selStep, hv, desc] at h
          | range _ _ _ => simp [selStep, hv, desc] at h
    | key i =>
      simp only [selStep] at h
      split at h
      all_goals first
        | (simp only [Option.some.injEq] at h
           subst h
           simp only [Sel.places, List.mem_singleton] at hq
           subst hq
           exact ov_covers_below _ _)
        | cases h
    | keys i =>
      simp only [selStep] at h
      split at h
      all_goals first
        | (unfold entriesAt at h
           cases hk : Prelude.KeySet.capturedKeys (val i) with
           | none => simp [hk] at h
           | some keys =>
             simp only [hk] at h
             by_cases nd : (keys.map b.entry).Nodup
             · simp only [nd, ↓reduceIte, Option.some.injEq] at h
               subst h
               obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
               exact ov_covers_below _ _
             · simp [nd] at h)
        | cases h
  | elems b es =>
    cases a with
    | deref => exact absurd rfl nd
    | index t i =>
      simp only [selStep] at h
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Sel.places, List.mem_singleton] at hq
      subst hq
      exact .inl ⟨q, List.mem_of_getElem? hp', ov_covers_refl q⟩
    | range t lo hi =>
      simp only [selStep] at h
      split at h
      · cases h
      obtain rfl := Option.some.inj h
      exact .inl ⟨q, List.mem_of_mem_drop (List.mem_of_mem_take hq), ov_covers_refl q⟩
    | measure i =>
      simp only [selStep] at h
      split at h
      · obtain rfl := Option.some.inj h
        obtain rfl := List.mem_singleton.mp hq
        exact .inr ⟨b, es, i, rfl, rfl, rfl, rfl⟩
      · cases h
    | _ => simp [selStep] at h

/-- A checked formation step selects places under the places it starts
from, or the length of the entries it starts from: a referent step does not
pass the parent's check. -/
theorem step_under {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty}
    {x z : Sel} {a : StepR Ty} (h : RowEdit.freshStep tc val s rt x a = some z) :
    ∀ q ∈ z.places, q.root.isFrozen = false → (∃ y ∈ x.places, y.covers q = true) ∨
      (z = .one q ∧ RowEdit.lengthPlace tc s rt q = true) := by
  unfold RowEdit.freshStep formationStep at h
  split at h
  · rename_i parent
    split at h
    · intro q hq nf
      rcases sel_under h (by rintro rfl; cases x <;> simp [RowEdit.parentFits] at parent) q hq nf with
        under | ⟨b, es, i, rfl, rfl, rfl, rfl⟩
      · exact .inl under
      · exact .inr ⟨rfl, measure_length parent⟩
    · contradiction
  · contradiction

/-- No checked step starts at the length of selected entries. -/
theorem length_stops {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {q : Place}
    (len : RowEdit.lengthPlace tc s rt q = true) (a : StepR Ty) : RowEdit.parentFits tc s rt (.one q) a = false := by
  have untyped := RowEdit.wordPos_untyped (lengthPlace_word len)
  have none_ : RowEdit.storageAt tc s rt q = none := by simp [RowEdit.storageAt, untyped]
  cases a <;> simp [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, untyped, none_]

/-- The checked steps of a formation select places under the places of the
selection they start from, or the length of selected entries. -/
theorem fresh_under {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty} :
    ∀ (ss : List (StepR Ty)) (start : Option Sel) {z : Sel},
      ss.foldl (fun o a => o.bind fun y => RowEdit.freshStep tc val s rt y a) start = some z →
      ∃ x, start = some x ∧ ∀ q ∈ z.places, q.root.isFrozen = false → (∃ y ∈ x.places, y.covers q = true) ∨
        (z = .one q ∧ RowEdit.lengthPlace tc s rt q = true)
  | [], start, z, h => ⟨z, h, fun q hq _ => .inl ⟨q, hq, ov_covers_refl q⟩⟩
  | a :: ss, start, z, h => by
    rw [List.foldl_cons] at h
    obtain ⟨x', next, under⟩ := fresh_under ss _ h
    obtain ⟨x, init, adv⟩ := Option.bind_eq_some_iff.mp next
    refine ⟨x, init, fun q hq nf => ?_⟩
    rcases under q hq nf with ⟨y, hy, c⟩ | length
    · rcases step_under adv y hy ((congrArg Root.isFrozen (ov_covers_iff.mp c).1).symm.trans nf) with ⟨y0, hy0, c0⟩ | ⟨rfl, len⟩
      · exact .inl ⟨y0, hy0, ov_covers_trans c0 c⟩
      · rw [next] at h
        cases ss with
        | nil =>
          obtain rfl := Option.some.inj h
          obtain rfl := List.mem_singleton.mp hq
          exact .inr ⟨rfl, len⟩
        | cons b ss =>
          have stop : RowEdit.freshStep tc val s rt (.one y) b = none := by
            simp [RowEdit.freshStep, length_stops len b]
          rw [List.foldl_cons, Option.bind_some, stop] at h
          obtain ⟨_, no, _⟩ := fresh_under ss _ h
          cases no
    · exact .inr length

end Steps

section Run
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Where the state of an object a reference of the row uses comes from: the
atomic begin of this node, an entry target, or a reference variable valid on
entry. -/
def StateNamed (d : RowInput C P Ty) (o : ObjId) : Prop :=
  d.node.beginsAtomic = true ∨ (∃ x, ExitFacts.selectsState d.m.store d.f.act (entryName x) o) ∨
    ∃ g ∈ d.input.holders, g.invalid = none ∧ ExitFacts.selectsState d.m.store d.f.act g.name o

/-- What a place an access may select or a record may bind lies under: a
place of this activation, a constant, a reached entry target, the state an
atomic begin of this node binds, a target of a reference variable valid
on entry, or the length of selected entries, which has no entry target below
it. -/
def Traced (d : RowInput C P Ty) (q : Place) : Prop :=
  outsideAct d.f.act q = false ∨
  (∃ c, q.root = .constant c) ∨
  (∃ z ∈ rowHoles d.m.store d.b d.f.act [], z.covers q = true) ∨
  ((∃ o, q.root = .state o) ∧ d.node.beginsAtomic = true) ∨
  (∃ g ∈ d.input.holders, g.invalid = none ∧ ∃ held, d.m.store.root? (.binding d.f.act g.name) = some held ∧
    ∃ t ∈ held.targets.getD [], t.covers q = true) ∨
  ((∀ e ∈ rowHoles d.m.store d.b d.f.act [], q.covers e = true → q = e) ∧
    ∀ o, q.root = .state o → StateNamed d o)

theorem Traced.mono {d : RowInput C P Ty} {y q : Place} (h : Traced d y) (c : y.covers q = true) :
    Traced d q := by
  have same : q.root = y.root := (ov_covers_iff.mp c).1
  rcases h with h | ⟨k, hk⟩ | ⟨z, hz, zc⟩ | ⟨⟨o, ho⟩, hb⟩ | ⟨g, gm, gv, held, hr, t, ht, tc'⟩ |
    ⟨free, named⟩
  · left
    unfold outsideAct at h ⊢
    rw [same]
    exact h
  · exact .inr (.inl ⟨k, same.trans hk⟩)
  · exact .inr (.inr (.inl ⟨z, hz, ov_covers_trans zc c⟩))
  · exact .inr (.inr (.inr (.inl ⟨⟨o, same.trans ho⟩, hb⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨g, gm, gv, held, hr, t, ht, ov_covers_trans tc' c⟩))))
  · refine .inr (.inr (.inr (.inr (.inr ⟨fun e he under => ?_, fun o root => named o (same.symm.trans root)⟩))))
    obtain rfl := free e he (ov_covers_trans c under)
    exact covers_antisymm under c

/-- Every binding record of a user reference variable among `acc` selects
traced places outside every frozen value, and uses states that are named. -/
def RecordsTraced (d : RowInput C P Ty) (acc : List RowEvent) : Prop :=
  ∀ r ts base, RowEvent.refBind (.binding d.f.act r) ts base ∈ acc → machineName r = false →
    (∀ q ∈ ts, q.root.isFrozen = false → Traced d q) ∧ ∀ o, ExitHistory.Selects ts base.base (.state o) → StateNamed d o

/-- The target of a reference variable valid on entry is typed and fits
with no exempt place. -/
theorem held_fit_typed (d : RowInput C P Ty) {g : Holder Ty} (gm : g ∈ d.input.holders)
    (gv : g.invalid = none) {held : Held} (hr : d.m.store.root? (.binding d.f.act g.name) = some held)
    {t : Place} (ht : t ∈ held.targets.getD []) :
    ∃ U, placeTyped d.R.tc d.m.store (RowKept.startTy d) U t = true ∧
      holdsFitExcept d.R.tc d.m.store U t [] = true := by
  obtain ⟨held', ts, hr', _, _, _, _, fits⟩ := holder_of_frameAgrees d.agrees gm gv
  rw [hr] at hr'
  obtain rfl := Option.some.inj hr'
  have agree := d.agrees
  simp only [frameAgrees, refsTyped, Bool.and_eq_true] at agree
  have typed := List.all_eq_true.mp agree.1.2.1.2.2 g gm
  simp only [gv, Option.isSome_none, Bool.false_or] at typed
  unfold heldFits at fits
  unfold holderTyped at typed
  split at fits
  · rename_i u decl
    simp only [decl] at typed
    exact target_fit hr ((Bool.or_eq_true_iff.mp typed).imp id fun word => (Bool.and_eq_true_iff.mp word).2)
      (Bool.and_eq_true_iff.mp fits).1 ht
  · contradiction

/-- An outermost entry slot under the target of a reference variable valid
on entry is counted as filled on entry: the window it is a slot of lies
under that target, whose fit gives it the shape of [WIN-1], and the slot
holds a value. -/
theorem counted (d : RowInput C P Ty) {p q : Place} {j : Nat}
    (he : p.below [Layout.slots, j] ∈ rowHoles d.m.store d.b d.f.act [])
    (src : ∃ g ∈ d.input.holders, g.invalid = none ∧ ∃ held,
      d.m.store.root? (.binding d.f.act g.name) = some held ∧ ∃ t ∈ held.targets.getD [], t.covers q = true)
    (qe : q.covers (p.below [Layout.slots, j]) = true) (ne : q ≠ p.below [Layout.slots, j])
    (nonconst : ∀ x, q.root ≠ .constant x) (nf : q.root.isFrozen = false) :
    slotFilled d.R.tc d.m.store (RowKept.startTy d) (p.below [Layout.slots, j]) = true := by
  obtain ⟨g, gm, gv, held, hr, t, ht, tq⟩ := src
  obtain ⟨U, typed, fit⟩ := held_fit_typed d gm gv hr ht
  have troot : q.root = t.root := (ov_covers_iff.mp tq).1
  have apart : t ≠ p.below [Layout.slots, j] := by
    rintro rfl
    exact ne (covers_antisymm qe tq)
  have typed := typed_above (RowEditAccess.lawful d) typed fit (ov_covers_trans tq qe) apart (entry_present d he)
  exact filled_of_fit (CallFill.address_of_typed (fun c h => nonconst c (troot.trans h))
    (RowEdit.typedAt_some (fun c h => nonconst c (troot.trans h)) (by rw [← troot]; exact nf) typed) typed) fit (by simp)
    (ov_covers_trans tq qe) apart (entry_present d he)

/-- The root of a formed place is a slot path's (`slotRootTyped`). -/
theorem formed_root (d : RowInput C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs) {name : String}
    (bound : name ∈ e.boundRefs) {p : RPlace Ty} (place : e.formedPlace d.context name = some p) :
    ∃ p0 : RPlace Ty, slotRootTyped d.b p0 = true ∧ p0.root = p.root := by
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole he)).1
  cases e with
  | formRef x q =>
    have eq : name = x := by simpa [Ev.boundRefs] using bound
    have ep : q = p := by simpa [Ev.formedPlace, eq] using place
    subst p
    simp only [evTyped] at typed
    split at typed
    · simp only [Bool.and_eq_true] at typed
      exact ⟨q, typed.1, rfl⟩
    · contradiction
  | formRange x base lo hi =>
    have eq : name = x := by simpa [Ev.boundRefs] using bound
    cases ht : d.context.body.placeTy d.context.tc base with
    | none => simp [Ev.formedPlace, eq, ht] at place
    | some t =>
      have ep : base.extend [.range t lo hi] = p := by simpa [Ev.formedPlace, eq, ht] using place
      subst p
      simp only [evTyped] at typed
      split at typed
      · simp only [Bool.and_eq_true] at typed
        exact ⟨_, (slot_path_typed typed.1 (by simp [RPlace.extend, StepR.isSlot])).1, rfl⟩
      · contradiction
  | selectRef q tag bs =>
    obtain ⟨⟨y, i⟩, _, eqp⟩ := Option.map_eq_some_iff.mp place
    have ep : q.extend [.payload tag i] = p := eqp
    subst p
    simp only [evTyped, Bool.and_eq_true] at typed
    have checks := typed.2
    split at checks
    · simp only [Bool.and_eq_true] at checks
      exact ⟨q, checks.1, rfl⟩
    · contradiction
  | formEntries x m keys i =>
    have eq : name = x := by simpa [Ev.boundRefs] using bound
    have ep : m.extend [.keys i] = p := by simpa [Ev.formedPlace, eq] using place
    subst p
    simp only [evTyped] at typed
    split at typed
    · simp only [Bool.and_eq_true] at typed
      exact ⟨m, typed.1.1.1.1, rfl⟩
    · contradiction
  | _ => simp [Ev.boundRefs] at bound

/-- A name an earlier event of the node binds has a capture. -/
theorem captures_isSome (d : RowInput C P Ty) {pre : List (Ev Ty)} {name : String}
    (h : name ∈ pre.flatMap Ev.boundRefs) : ((d.captures pre).refs.lookup name).isSome = true := by
  have names := nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input pre
  apply lookup_isSome
  have hm : name ∈ (nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input pre).map
      RefCapture.name := by
    rw [names]
    exact h
  simpa [CaptureState.refs, nodeCaptures, RowRun.captures, List.map_map, Function.comp_def] using hm

/-- A reference variable valid at an event boundary that no record before it
binds was valid on entry. -/
theorem valid_before (d : RowInput C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) {g : Holder Ty} (gm : g ∈ (d.captures pre).input.holders)
    (valid : g.invalid = none) (free : ¬ BindsRoot (.binding d.f.act g.name) prior) : g ∈ d.input.holders := by
  have gmem : g ∈ (pre.foldl (fun st e => (evStep d.context st e).1) d.input).holders := by
    rw [← (d.position_of_boundary pre s prior cut).2.2.1]
    exact gm
  refine EntryHolder.earlier_of_unbound (h := g) (input := d.input) d.context pre ?_ valid gmem
  intro hw
  obtain ⟨⟨rest, whole⟩, _⟩ := id cut
  obtain ⟨e, he, hw'⟩ := List.mem_flatMap.mp hw
  have inNode : e ∈ d.node.evs := by rw [← whole]; exact List.mem_append_left _ he
  unfold refWrites at hw'
  rcases List.mem_append.mp hw' with hb | ha
  · have inPre : g.name ∈ pre.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, hb⟩
    have same := d.toRowRun.written_lookup (x := g.name) cut
      (List.mem_flatMap.mpr ⟨e, inNode, hb⟩)
    have isSome := captures_isSome d inPre
    rw [← same] at isSome
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp isSome
    obtain ⟨ts, base, rec, _⟩ := lookup_record ho
    exact free ⟨ts, base, rec⟩
  · cases e with
    | atomicBegin y q0 g0 =>
      have only := d.toRowRun.atomic_only inNode
      have all : pre = d.node.evs := by
        have len := congrArg List.length (whole.trans only)
        have pos := List.length_pos_of_mem he
        simp only [List.length_append, List.length_cons, List.length_nil] at len
        have none : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [none, List.append_nil] at whole
        exact whole
      apply free
      subst all
      obtain ⟨_, count, row, path, _⟩ := cut
      obtain ⟨_, count', row', path', _⟩ := d.finalBoundary
      rw [(path.same_cut d.f.point path' (count.trans count'.symm)).2]
      exact d.toRowRun.binds_of_refWrites (List.mem_flatMap.mpr ⟨_, inNode, List.mem_append_right _ ha⟩)
    | _ => simp [Ev.begun] at ha

/-- The reference variable a formed place goes through is a user's, valid at
the event. -/
theorem formed_holder (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) {name : String} (bound : name ∈ e.boundRefs) {p : RPlace Ty}
    (place : e.formedPlace d.context name = some p) {r : String} (ref : holderOf d.context p = some r) :
    ∃ g ∈ (d.captures pre).input.holders, g.name = r ∧ g.invalid = none ∧ machineName r = false := by
  obtain ⟨ready, _⟩ := RowOccupied.formed_ready (RowBinding.event_clean (d := d) split) bound place
  obtain ⟨g, found, valid⟩ := ready.1 r ref
  refine ⟨g, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, valid, ?_⟩
  obtain ⟨isRef, _⟩ := RowOperands.holder_some ref
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  apply RowOccupied.declared_user names (List.mem_of_getElem? d.body)
  change d.b.isRef r = true at isRef
  cases hd : d.b.decl? r with
  | none => simp [Body.isRef, hd] at isRef
  | some _ => rfl

/-- The states a formed selection uses are named, where those of the records
before the event are: they are those of the selection the formation starts
with (`RowOperands.resolved_with`). -/
theorem formed_named (d : RowInput C P Ty) {acc : List RowEvent} (ih : RecordsTraced d acc)
    {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (sub : ∀ ev ∈ prior, ev ∈ acc) {name : String} (bound : name ∈ e.boundRefs) {p : RPlace Ty} {sel : Sel}
    {rt' : Root → Option Ty}
    (place : e.formedPlace d.context name = some p)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s rt' d.f.act
      (boundSoFar d.f.act prior) p = some sel) :
    ∀ o, ExitFacts.SelUses sel o → StateNamed d o := by
  intro o uses
  have he : e ∈ d.node.evs := by simp [split]
  have nd := RowBinding.fresh_suffix fresh
  obtain ⟨p0, typed0, root0⟩ := formed_root d he bound place
  have steps : ∀ z a y, RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s rt' z a = some y →
      selStep d.context.tc (d.R.val d.m d.f) s z a = some y := by
    intro z a y h
    unfold RowEdit.freshStep formationStep at h
    split at h
    · split at h
      · exact h
      · cases h
    · cases h
  unfold RowEdit.fresh at fresh
  rcases RowOperands.resolved_with steps nd fresh uses with
    ⟨r, x, ref, lk, used⟩ | ⟨r, ref, lk, held, ts, root, targets, used⟩ |
    ⟨x, _, param, held, ts, root, targets, used⟩ | ⟨x, _, state, _⟩
  · obtain ⟨_, _, _, _, user⟩ := formed_holder d split bound place ref
    obtain ⟨ts, base, rec, pick⟩ := lookup_record lk
    exact (ih r ts base (sub _ rec) user).2 o ((recordSel_uses pick).mp used)
  · obtain ⟨g, gm, rfl, valid, _⟩ := formed_holder d split bound place ref
    obtain ⟨_, start, _⟩ := RowOperands.holder_some ref
    rw [start] at root
    have root : s.root? (.binding d.f.act g.name) = some held := root
    have free : ¬ BindsRoot (.binding d.f.act g.name) prior := by
      rintro ⟨ts, base, rec⟩
      have bound' := lookup_isSome (List.mem_map.mpr ⟨_, record_mem rec, rfl⟩)
      rw [lk] at bound'
      cases bound'
    obtain ⟨_, _, row, path, _⟩ := id cut
    rcases RowPrefix.reference_origin path (d.cut_claims cut) root targets with init | rec
    · exact .inr (.inr ⟨g, valid_before d cut gm valid free, valid, held, ts, init, targets, .inl used⟩)
    · exact (free ⟨_, _, rec⟩).elim
  · rw [param] at root
    exact .inr (.inl ⟨x, held, ts, by simpa only [formationStore, Store.root?_setRoot_self] using root, targets, .inl used⟩)
  · rw [state] at root0
    simp [slotRootTyped, root0] at typed0

/-- The length of selected entries is traced: no entry target, which a row
keeps placed, is below a word. -/
theorem length_traced (d : RowInput C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) (noBegin : d.node.beginsAtomic = false) {q : Place}
    (len : RowEdit.lengthPlace d.R.tc s (d.R.rootTy d.st.frames s) q = true)
    (named : ∀ o, q.root = .state o → StateNamed d o) : Traced d q := by
  by_cases const : ∃ c, q.root = .constant c
  · exact .inr (.inl const)
  refine .inr (.inr (.inr (.inr (.inr ⟨fun e he under => ?_, named⟩))))
  have nc : ∀ c, e.root ≠ .constant c := fun c root => const ⟨c, (ov_covers_iff.mp under).1.symm.trans root⟩
  obtain ⟨ty, typed⟩ := entry_typed d he
  obtain ⟨x, u, v, hp, row, saved, hz⟩ := entry_parts d he
  have now : placeTyped d.R.tc s (RowKept.startTy d) ty e = true := by
    refine d.toRowRun.boundary_invariant
      (Q := fun u => placeTyped d.R.tc u (RowKept.startTy d) ty e = true) typed (fun x before => ?_) cut
    rcases RowKept.edit_of_advance x.advance with eq | ⟨wr, edit, fixed⟩
    · rw [← eq]
      exact before
    · exact edit.place (EntriesTyped.protected_write d row saved hz typed x wr fixed) before
  rw [RowShares.boundary_types d noBegin cut] at len
  have word := lengthPlace_word len
  have above : ∀ z t, RowEdit.addressTy d.R.tc s (RowKept.startTy d) z = some t → q.covers z = true → False := by
    intro z t address over
    have no := RowHeldFit.word_covers_none word address
    rw [over] at no
    cases no
  have top : (RowKept.startTy d e.root).isSome = true := by
    obtain ⟨z, ws, t, same, _, address⟩ := wordPos_iff.mp word
    exact RowEdit.address_some ((ov_covers_iff.mp under).1.trans (by simp only [same, Place.below])) (q := z) address
  rcases RowHeldFit.placed_position nc top now with ⟨t, address⟩ | target
  · exact (above e t address under).elim
  · obtain ⟨z, ws, t, rfl, path, address⟩ := wordPos_iff.mp target
    rcases RowEdit.word_over path address (.inr word) under with over | eq
    · exact (above z t address over).elim
    · exact eq

/-- A selection a binder of the node is formed with is traced, where the
records before the event are: its steps stay under where it starts
(`fresh_under`), at a reached parameter's entry target, a binding or a
constant, or through a reference variable, which an earlier record of the
row binds or, unbound so far, holds what it held valid on entry. -/
theorem formed_traced (d : RowInput C P Ty) {acc : List RowEvent} (ih : RecordsTraced d acc)
    {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (sub : ∀ ev ∈ prior, ev ∈ acc) {name : String} (bound : name ∈ e.boundRefs) {p : RPlace Ty} {sel : Sel}
    {rt' : Root → Option Ty} (agree : ∀ r : Root, r.isFrozen = false → rt' r = d.R.rootTy d.st.frames s r)
    (place : e.formedPlace d.context name = some p)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s rt' d.f.act
      (boundSoFar d.f.act prior) p = some sel) :
    ∀ q ∈ sel.places, q.root.isFrozen = false → Traced d q := by
  have he : e ∈ d.node.evs := by simp [split]
  obtain ⟨ready, _⟩ := RowOccupied.formed_ready (RowBinding.event_clean (d := d) split) bound place
  have nd := RowBinding.fresh_suffix fresh
  obtain ⟨p0, typed0, root0⟩ := formed_root d he bound place
  have named := formed_named d ih split cut sub bound place fresh
  have lengthy : ∀ q, q.root.isFrozen = false → sel = .one q ∧ RowEdit.lengthPlace d.R.tc s rt' q = true →
      Traced d q := by
    rintro q nf ⟨rfl, len⟩
    rw [RowEdit.lengthPlace_root (agree _ nf)] at len
    exact length_traced d cut (RowShares.begins_none d.toRowRun he bound) len fun o root => named o root
  cases ref : holderOf d.context p with
  | none =>
    have plain : .deref ∉ p.steps := by simpa [writtenSteps, ref] using nd
    unfold RowEdit.fresh at fresh
    rw [RowBinding.direct_resolution plain] at fresh
    obtain ⟨x, root, under⟩ := fresh_under p.steps _ fresh
    intro q hq nf
    rcases under q hq nf with ⟨y, hy, cover⟩ | length
    rotate_left
    · exact lengthy q nf length
    refine Traced.mono ?_ cover
    cases hr : p.root with
    | refParam y' =>
      rw [hr] at root root0
      have start : rootSel d.m.store d.f.act (.refParam y') = some x := by
        simpa only [formationStore, rootSel, Store.root?_setRoot_self] using root
      simp only [slotRootTyped, root0, Bool.and_eq_true, beq_iff_eq] at typed0
      obtain ⟨row, mode⟩ := typed0
      obtain ⟨⟨y'', t'', m''⟩, found, meq⟩ := Option.map_eq_some_iff.mp mode
      have hname : y'' = y' := by simpa using List.find?_some found
      have hm : m'' = .ref := meq
      subst hname
      subst hm
      have hp := List.mem_of_find?_eq_some found
      refine .inr (.inr (.inl ⟨y, ?_, ov_covers_refl y⟩))
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨_, hp, by simpa [row] using rootSel_targets start y hy⟩
    | binding x0 =>
      rw [hr] at root
      simp only [rootSel, Option.some.injEq] at root
      subst x
      simp only [Sel.places, List.mem_singleton] at hy
      subst hy
      exact .inl (by simp [outsideAct, Place.binding])
    | constant c =>
      rw [hr] at root
      simp only [rootSel, Option.some.injEq] at root
      subst x
      simp only [Sel.places, List.mem_singleton] at hy
      subst hy
      exact .inr (.inl ⟨c, rfl⟩)
    | state o =>
      rw [hr] at root0
      simp [slotRootTyped, root0] at typed0
  | some name' =>
    obtain ⟨g, found, valid⟩ := ready.1 name' ref
    have same : g.name = name' := by simpa using List.find?_some found
    subst name'
    obtain ⟨ss, rfl, isRef⟩ := RowBinding.holder_shape ref
    obtain ⟨_, _, _, _, user⟩ := formed_holder d split bound place ref
    cases lk : (boundSoFar d.f.act prior).lookup g.name with
    | some o =>
      cases o with
      | none =>
        have suffix : ss.foldl (fun o b => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s
            rt' y b) none = some sel := by
          simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, lk] using fresh
        obtain ⟨_, bad, _⟩ := fresh_under ss none suffix
        cases bad
      | some x =>
        have suffix : ss.foldl (fun o b => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s
            rt' y b) (some x) = some sel := by
          simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, lk] using fresh
        obtain ⟨ts, base, rec, pick⟩ := lookup_record lk
        have places := recordSel_places pick
        obtain ⟨x', hx', under⟩ := fresh_under ss (some x) suffix
        obtain rfl := Option.some.inj hx'
        intro q hq nf
        rcases under q hq nf with ⟨y, hy, cover⟩ | length
        · exact Traced.mono ((ih g.name ts base (sub _ rec) user).1 y (by rw [← places]; exact hy)
            ((congrArg Root.isFrozen (ov_covers_iff.mp cover).1).symm.trans nf)) cover
        · exact lengthy q nf length
    | none =>
      cases hs : (s.root? (.binding d.f.act g.name)).bind Held.sel? with
      | none =>
        have suffix : ss.foldl (fun o b => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s
            rt' y b) none = some sel := by
          simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, lk, hs] using fresh
        obtain ⟨_, bad, _⟩ := fresh_under ss none suffix
        cases bad
      | some x =>
        have suffix : ss.foldl (fun o b => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s
            rt' y b) (some x) = some sel := by
          simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, lk, hs] using fresh
        obtain ⟨held, hheld, hsel⟩ := Option.bind_eq_some_iff.mp hs
        have targets := sel_targets hsel
        have init : d.m.store.root? (.binding d.f.act g.name) = some held := by
          obtain ⟨_, _, row, path, _⟩ := id cut
          rcases RowPrefix.reference_origin path (d.cut_claims cut) hheld targets with init | rec
          · exact init
          · have bound' := lookup_isSome (List.mem_map.mpr ⟨_, record_mem rec, rfl⟩)
            rw [lk] at bound'
            cases bound'
        have gin := valid_before d cut (List.mem_of_find?_eq_some found) valid (by
          rintro ⟨ts, base, rec⟩
          have bound' := lookup_isSome (List.mem_map.mpr ⟨_, record_mem rec, rfl⟩)
          rw [lk] at bound'
          cases bound')
        obtain ⟨x', hx', under⟩ := fresh_under ss (some x) suffix
        obtain rfl := Option.some.inj hx'
        intro q hq nf
        rcases under q hq nf with ⟨y, hy, cover⟩ | length
        · exact .inr (.inr (.inr (.inr (.inl ⟨g, gin, valid, held, init, y, by rw [targets]; exact hy, cover⟩))))
        · exact lengthy q nf length

/-- Every binding record of a user reference variable in the row selects
traced places, by induction over the row's accesses: the source records
read only the records before their event. -/
theorem records_traced (d : RowInput C P Ty) : RecordsTraced d d.events := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result (fun _ acc => RecordsTraced d acc)
    (fun _ _ _ mem => absurd mem List.not_mem_nil) ?_
  intro row u0 acc a added next t path step rest ih
  intro r ts base mem user
  rcases List.mem_append.mp mem with old | new
  · exact ih r ts base old user
  rcases d.toRowRun.source_records.2 ⟨row, u0, acc, a, added, next, t, path, step, rest⟩ _ ts base new with
    atomic | ⟨pre, e, post, i, name, split, slot, _, source⟩
  · obtain ⟨_, _, last, begun, _⟩ := atomicBindMatches_root atomic
    obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun begun
    obtain ⟨o, rfl, rfl⟩ := RowOccupied.atomic_shape atomic
    have begins : d.node.beginsAtomic = true := List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? last, rfl⟩
    refine ⟨fun q hq _ => ?_, fun _ _ => .inl begins⟩
    rw [List.mem_singleton.mp hq]
    exact .inr (.inr (.inr (.inl ⟨⟨o, rfl⟩, begins⟩)))
  · unfold RowAccess.sourceAt at source
    obtain ⟨lower, index, _, s', sel, reads, snap, capture, pick, _⟩ := source
    obtain ⟨s, prior, before⟩ := d.boundary_exists pre ⟨e :: post, split.symm⟩
    have pos := d.position_of_boundary pre s prior before
    have snap0 : d.snapshot (d.captures pre).accesses = some s := pos.2.2.2.1
    have eqs : s' = s := Option.some.inj (snap.symm.trans snap0)
    subst s'
    have bound : name ∈ e.boundRefs := List.mem_of_getElem? slot
    obtain ⟨p, sel', reads', place, capture', _, _, _, _, fresh⟩ :=
      (d.toRowRun.formation_checked split before) name bound
    have eqSel : sel' = sel := congrArg (fun x : Store × Sel × List (Nat × Place) => x.2.1)
      (Option.some.inj (capture'.symm.trans capture))
    subst sel'
    obtain ⟨tail, hfull⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
    obtain ⟨v, rest', hadd⟩ := step.starts
    obtain ⟨_, _, row0, path0, rest0⟩ := id before
    obtain ⟨tail0, h0⟩ := own_execRow_extends _ _ _ _ _ _ _ rest0
    have lo : (d.captures pre).accesses + e.boundRefs.length ≤ (d.captures (pre ++ [e])).accesses := lower
    have idx : (RowEvent.accesses acc).length =
        (d.captures (pre ++ [e])).accesses - e.boundRefs.length + i := index
    have cnt : (d.captures pre).accesses = (RowEvent.accesses prior).length := pos.2.1
    have pref := prior_prefix hfull hadd h0 (by omega)
    refine ⟨fun q hq nf => ?_, fun o used => formed_named d ih split before (fun ev h => pref.subset h) bound place
      fresh o ((recordSel_uses pick).mpr used)⟩
    rw [← recordSel_places pick] at hq
    exact formed_traced d ih split before (fun ev h => pref.subset h) bound (fun _ => d.toRowRun.typesIn_of) place fresh q hq nf

/-- What a reference variable valid at an event boundary selects there is
traced: its last record of the row, or what it held valid on entry. -/
theorem target_traced (d : RowInput C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) {h : Holder Ty} (mem : h ∈ (d.captures pre).input.holders)
    (valid : h.invalid = none) {held : Held} {ts : List Place}
    (root : s.root? (.binding d.f.act h.name) = some held) (places : held.targets = some ts) :
    ∀ q ∈ ts, q.root.isFrozen = false → Traced d q := by
  intro q hq nf
  obtain ⟨sub, _, row, path, rest⟩ := id cut
  rcases origin_last path (d.cut_claims cut) root places with ⟨init, free⟩ | rec
  · exact .inr (.inr (.inr (.inr (.inl ⟨h, valid_before d cut mem valid free, valid, held, init, q,
      by rw [places]; exact hq, ov_covers_refl q⟩))))
  · obtain ⟨tail, whole⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
    exact (records_traced d h.name ts held.support (by rw [whole]; exact List.mem_append_left _ rec)
      (d.toRowRun.prefix_user sub mem)).1 q hq nf

end Run
end OuterEntry

open EntryOccupancy OuterEntry in
/-- Part 6c2c (#1576): an outermost entry slot under a larger selection
outside the activation that no pending destination covers counts as filled
after the row. -/
theorem rowOuterEntryOccupied : RowOuterEntryOccupied := by
  intro C P Ty instCode instEq d h w mem valid selected _
  dsimp only
  intro q hq outside nonconst notUnder e he qe ne _ _
  have final : h ∈ (d.captures d.node.evs).input.holders := by
    rw [(d.toRowRun.capturePositions d.node.evs).2.2.1, ← d.output_after]
    exact mem
  cases nf : q.root.isFrozen with
  | true => exact filled_frozen d.toInput (by rw [(ov_covers_iff.mp qe).1]; exact nf)
  | false =>
  rcases target_traced d.toInput d.finalBoundary final valid selected.root selected.places q hq nf with h1 | ⟨c, hc⟩ | ⟨z, hz, zc⟩ |
    ⟨⟨o, ho⟩, hb⟩ | src | ⟨free, _⟩
  · rw [outside] at h1
    cases h1
  · exact absurd hc (nonconst c)
  · rw [notUnder z hz] at zc
    cases zc
  · have eroot : e.root = .state o := (ov_covers_iff.mp qe).1.trans ho
    have hb' := (d.toInput.entry_state he eroot).2
    rw [hb] at hb'
    cases hb'
  · rcases slot_cases (tc := d.R.tc) e with filled | ⟨p, j, rfl⟩
    · exact filled _ _
    · rw [occupancy_kept d.toInput d.finalBoundary he]
      exact counted d.toInput he src qe ne nonconst nf
  · exact absurd (free e he qe) ne

end Kernel
