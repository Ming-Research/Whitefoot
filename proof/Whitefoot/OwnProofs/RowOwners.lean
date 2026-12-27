import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.LiveTargets
import Whitefoot.OwnProofs.Resolution
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OpProof.WindowFacts

/-!
# Release work after a row [OWN-17, STOR-3]

For one binding, track whether it can hold release work. A write anywhere
under it can introduce work, even though a claim may in fact do nothing.
Taking a part can only remove work. Taking the whole clears the binding,
including work introduced earlier in this row.
-/

namespace Kernel.RowOwners

variable {kw : ReadWidths}

private theorem empty_set {ps qs : Parts} {i : Nat} {w : Option Owned}
    (he : EmptyParts ps) (hw : w.any Owned.releaseWork = false)
    (hs : ps.set? i w = some qs) : EmptyParts qs := by
  induction i generalizing ps qs with
  | zero =>
    cases ps with
    | nil => cases hs
    | vacant ps =>
      cases w <;> cases hs
      · exact he
      · exact empty_full.mpr ⟨hw, he⟩
    | full v ps =>
      have ht := (empty_full.mp he).2
      cases w <;> cases hs
      · exact ht
      · exact empty_full.mpr ⟨hw, ht⟩
  | succ i ih =>
    cases ps with
    | nil => cases hs
    | vacant ps =>
      rw [Parts.set?] at hs
      obtain ⟨tail, h, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ih (ps := ps) (qs := tail) he h
    | full v ps =>
      obtain ⟨hv, ht⟩ := empty_full.mp he
      rw [Parts.set?] at hs
      obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact empty_full.mpr ⟨hv, ih ht h⟩

private theorem empty_skip {n : Nat} {s : Sparse} (he : EmptySparse s) : EmptySparse (Sparse.skip n s) := by
  cases s with
  | nil => exact he
  | cell k ps tail => exact empty_cell.mpr (empty_cell.mp he)

private theorem empty_put {w : Option Parts} (hw : ∀ ps, w = some ps → EmptyParts ps) :
    ∀ {s : Sparse} {i : Nat}, EmptySparse s → EmptySparse (s.put i w)
  | .nil _, i, he => by
    simp only [Sparse.put]
    cases w with
    | none => exact he
    | some ps => exact empty_cell.mpr ⟨hw ps rfl, he⟩
  | .cell k qs tail, i, he => by
    obtain ⟨hq, ht⟩ := empty_cell.mp he
    simp only [Sparse.put]
    split
    · cases w with
      | none => exact he
      | some ps => exact empty_cell.mpr ⟨hw ps rfl, empty_cell.mpr ⟨hq, ht⟩⟩
    · split
      · cases w with
        | none => exact empty_skip ht
        | some ps => exact empty_cell.mpr ⟨hw ps rfl, ht⟩
      · exact empty_cell.mpr ⟨hq, empty_put hw ht⟩

/-- Installing a value with no release work, or a vacancy, keeps a map's
entries free of it. -/
private theorem empty_keyed_set {s : Sparse} {i : Nat} {w : Option Owned} {v : Owned}
    (he : EmptySparse s) (hw : w.any Owned.releaseWork = false) (hs : s.set? i w = some v) :
    v.releaseWork = false := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hs
  refine empty_keyed.mpr (empty_put ?_ he)
  intro ps hp
  subst hp
  have back := Sparse.unpack_pack hu
  by_cases empty : ps = .nil
  · subst empty
    simp [EmptyParts, Parts.handles, Parts.allocations]
  rw [Sparse.unpack_present empty] at back
  subst back
  change (Sparse.present s.numbers ps).releaseWork = false at hw
  simpa [Owned.releaseWork, Sparse.present_handles, Sparse.present_allocations, EmptyParts] using hw

/-- Removing one part of an aggregate or one entry of a map. -/
private theorem remove_one {v w : Owned} {i : Nat} (hs : v.setAt [i] none = some w) :
    (∃ h tag ps qs, v = .agg h tag ps ∧ ps.set? i none = some qs ∧ w = .agg h tag qs) ∨
    (∃ e, v = .keyed e ∧ e.set? i none = some w) := by
  cases v
  case agg h tag ps =>
    obtain ⟨qs, hq, rfl⟩ := WinFacts.setAt_one_agg hs
    exact .inl ⟨h, tag, ps, qs, rfl, hq, rfl⟩
  case keyed e =>
    right
    refine ⟨e, rfl, ?_⟩
    simpa [Owned.setAt] using hs
  all_goals simp [Owned.setAt] at hs

private theorem nested {v w : Owned} {i j : Nat} {tail : Path}
    (hs : v.setAt (i :: j :: tail) none = some w) :
    (∃ h tag ps qs x y, v = .agg h tag ps ∧ w = .agg h tag qs ∧
      ps.get? i = some (some x) ∧ x.setAt (j :: tail) none = some y ∧
      ps.set? i (some y) = some qs) ∨
    (∃ e x y, v = .keyed e ∧ e.get i = some x ∧ x.setAt (j :: tail) none = some y ∧
      e.set? i (some y) = some w) := by
  cases v
  case agg h tag ps =>
    left
    rw [Owned.setAt] at hs
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs <;> try contradiction
    rename_i x hx
    split at hs <;> try contradiction
    rename_i y hy
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨h, tag, ps, qs, x, y, rfl, rfl, hx, hy, hq⟩
  case keyed e =>
    right
    rw [Owned.setAt] at hs
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs <;> try contradiction
    rename_i x hx
    split at hs <;> try contradiction
    rename_i y hy
    exact ⟨e, x, y, rfl, hx, hy, hs⟩
  all_goals simp [Owned.setAt] at hs

private theorem empty_remove {v w : Owned} {i : Nat} {rest : Path} (hv : v.releaseWork = false)
    (hs : v.setAt (i :: rest) none = some w) : w.releaseWork = false := by
  induction rest generalizing v w i with
  | nil =>
    rcases remove_one hs with ⟨_, _, _, _, rfl, h, rfl⟩ | ⟨e, rfl, h⟩
    · obtain ⟨rfl, he⟩ := empty_agg.mp hv
      exact empty_agg.mpr ⟨rfl, empty_set (w := none) he rfl h⟩
    · exact empty_keyed_set (empty_keyed.mp hv) rfl h
  | cons j tail ih =>
    rcases nested hs with ⟨_, _, _, _, _, y, rfl, rfl, hx, hy, h⟩ | ⟨e, x, y, rfl, hx, hy, h⟩
    · obtain ⟨rfl, he⟩ := empty_agg.mp hv
      exact empty_agg.mpr ⟨rfl, empty_set (w := some y) he (ih (empty_get he hx) hy) h⟩
    · have he := empty_keyed.mp hv
      exact empty_keyed_set he (by simpa only [Option.any_some] using ih (empty_entry he hx) hy) h

/-- Removing a part leaves that part vacant and cannot fill another vacancy. -/
private theorem vacant_part {v w : Owned} {i : Nat} {rest q : Path}
    (hs : v.setAt (i :: rest) none = some w) (hq : q = i :: rest ∨ v.at? q = none) :
    w.at? q = none := by
  induction rest generalizing v w i q with
  | nil =>
    rcases remove_one hs with ⟨_, _, ps, qs, rfl, h, rfl⟩ | ⟨e, rfl, h⟩
    · cases q with
      | nil => simp [Owned.at?] at hq
      | cons k path =>
        by_cases hk : k = i
        · subst k
          simp [Owned.at?, WinFacts.get?_set?_self ps i none qs h]
        · have ho := hq.resolve_left (fun e => hk (List.cons.inj e).1)
          simpa only [Owned.at?, WinFacts.get?_set?_ne ps i none qs k h hk] using ho
    · obtain ⟨e', rfl, get⟩ := Sparse.set_spec h
      cases q with
      | nil => simp [Owned.at?] at hq
      | cons k path =>
        by_cases hk : k = i
        · subst k
          have gi : e'.get i = none := by rw [get]; simp
          simp [Owned.at?, gi]
        · have ho := hq.resolve_left (fun eq => hk (List.cons.inj eq).1)
          have gk : e'.get k = e.get k := by rw [get, ite_eq_right hk]
          simpa only [Owned.at?, gk] using ho
  | cons j tail ih =>
    rcases nested hs with ⟨_, _, ps, qs, x, y, rfl, rfl, hx, hy, h⟩ | ⟨e, x, y, rfl, hx, hy, h⟩
    rotate_left
    · obtain ⟨e', rfl, get⟩ := Sparse.set_spec h
      cases q with
      | nil => simp [Owned.at?] at hq
      | cons k path =>
        by_cases hk : k = i
        · subst k
          have gi : e'.get i = some y := by rw [get]; simp
          simp only [Owned.at?, gi]
          apply ih hy
          simpa only [Owned.at?, hx, List.cons.injEq, true_and] using hq
        · have ho := hq.resolve_left (fun eq => hk (List.cons.inj eq).1)
          have gk : e'.get k = e.get k := by rw [get, ite_eq_right hk]
          simpa only [Owned.at?, gk] using ho
    cases q with
    | nil => simp [Owned.at?] at hq
    | cons k path =>
      by_cases hk : k = i
      · subst k
        simp only [Owned.at?, WinFacts.get?_set?_self ps i (some y) qs h]
        apply ih hy
        simpa only [Owned.at?, hx, List.cons.injEq, true_and] using hq
      · have ho := hq.resolve_left (fun e => hk (List.cons.inj e).1)
        simpa only [Owned.at?, WinFacts.get?_set?_ne ps i (some y) qs k h hk] using ho

private def work (s : Store) (r : Root) := (s.root? r).any Held.releaseWork

private def track (r : Root) (b : Bool) (a : Access) : Bool :=
  match a.kind with
  | .read => b
  | .write => a.place.root == r || b
  | .consume => a.place != ⟨r, []⟩ && b

private theorem put_other {s t : Store} {p : Place} {r : Root} {w : Option Held}
    (h : s.put p w = some t) (hne : p.root ≠ r) : t.root? r = s.root? r := by
  obtain ⟨root, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at h
    cases h
    exact Store.root?_setRoot_other _ _ (Ne.symm hne)
  | cons i path =>
    simp only [Store.put] at h
    split at h <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Store.root?_setRoot_other _ _ (Ne.symm hne)

private theorem taken {s t : Store} {p : Place} {r : Root} (hp : s.put p none = some t)
    (ht : work t r = true) : p ≠ ⟨r, []⟩ ∧ work s r = true := by
  by_cases ne : p.root ≠ r
  · exact ⟨fun e => ne (congrArg Place.root e), by rwa [work, put_other hp ne] at ht⟩
  obtain ⟨root, path⟩ := p
  have eq : root = r := Classical.byContradiction ne
  subst root
  cases path with
  | nil =>
    rw [Store.put_root] at hp
    cases hp
    simp [work, Store.root?_setRoot_self] at ht
  | cons i path =>
    refine ⟨by simp, ?_⟩
    simp only [Store.put] at hp
    split at hp <;> try contradiction
    rename_i v hv _
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hp
    simp only [work, Store.root?_setRoot_self, Option.any, Held.releaseWork] at ht
    simp only [work, hv, Option.any, Held.releaseWork]
    cases h : v.releaseWork with
    | true => rfl
    | false => exact absurd (empty_remove h hw) (by simp [ht])

private theorem tracks {P : Type} {reach : StrandReach} {row next : Row P} {s t : Store}
    {a : Access} {added : List RowEvent} {r : Root} {b : Bool}
    (step : RowAdvance reach row s a added next t)
    (ih : work s r = true → b = true) (ht : work t r = true) : track r b a = true := by
  have writing (p : Place) (w : Held) (hp : s.put p (some w) = some t) :
      (p.root == r || b) = true := by
    by_cases he : p.root = r
    · simp [he]
    · rw [work, put_other hp he] at ht
      simp [ih ht]
  cases step with
  | read ha _ _ => subst a; exact ih ht
  | consume ha _ _ hp =>
    obtain ⟨hne, h⟩ := taken hp ht
    subst a
    exact Bool.and_eq_true_iff.mpr ⟨own_bne_of_ne hne, ih h⟩
  | write ha _ hp =>
    subst a
    exact writing _ _ hp
  | claim ha _ _ _ hp =>
    subst a
    split at hp
    · cases hp; simp [track, ih ht]
    · exact writing _ _ hp

private theorem tracked {P : Type} {reach : StrandReach} {row : Row P} {s t : Store}
    {events : List RowEvent} {ctl : Control P} (run : execRow reach row s [] = .ok t events ctl)
    (r : Root) : work t r = true →
      (RowEvent.accesses events).foldl (track r) (work s r) = true := by
  apply execRow_induction reach row s t events ctl run
    (fun u es => work u r = true → (RowEvent.accesses es).foldl (track r) (work s r) = true)
  · exact fun h => h
  · intro row u acc a added next v _ step _ ih hv
    have one := step.one_access
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.foldl_append, one]
    exact tracks step ih hv

/-! ## The destination of a consuming update [OP-12] -/

theorem vacant_put {s t : Store} {p q : Place} (hp : s.put p none = some t)
    (hq : q = p ∨ s.get? q = none) : t.get? q = none := by
  obtain ⟨r, path⟩ := p
  obtain ⟨u, qs⟩ := q
  by_cases ne : r ≠ u
  · have ho := hq.resolve_left (fun e => ne (Place.mk.inj e).1.symm)
    unfold Store.get? at ho ⊢
    simp only [put_other hp ne]
    exact ho
  have e : r = u := Classical.byContradiction ne
  subst u
  cases path with
  | nil =>
    rw [Store.put_root] at hp
    cases hp
    cases qs <;> simp [Store.get?, Store.root?_setRoot_self]
  | cons i path =>
    simp only [Store.put] at hp
    split at hp <;> try contradiction
    rename_i v hv _
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hp
    cases qs with
    | nil => simp [Store.get?, hv] at hq
    | cons j qs =>
      have ho : j :: qs = i :: path ∨ v.at? (j :: qs) = none := by
        simpa [Store.get?, hv] using hq
      simp [Store.get?, Store.root?_setRoot_self, vacant_part hw ho]

private def vacant (q : Place) (b : Bool) (a : Access) : Bool :=
  match a.kind with
  | .write => false
  | .read => b
  | .consume => q == a.place || b

private theorem vacant_run {P : Type} {reach : StrandReach} {row : Row P} {s t : Store}
    {events : List RowEvent} {ctl : Control P} (run : execRow reach row s [] = .ok t events ctl)
    (q : Place) : (RowEvent.accesses events).foldl (vacant q) false = true → t.get? q = none := by
  apply execRow_induction reach row s t events ctl run
    (fun u es => (RowEvent.accesses es).foldl (vacant q) false = true → u.get? q = none)
  · intro h; cases h
  · intro row u acc a added next v _ step _ ih
    have one := step.one_access
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.foldl_append, one, List.foldl_cons, List.foldl_nil]
    cases step with
    | read ha _ _ => subst a; exact ih
    | consume ha _ _ hp =>
      subst a
      intro h
      apply vacant_put hp
      exact (Bool.or_eq_true_iff.mp h).imp beq_iff_eq.mp ih
    | write ha _ _ | claim ha _ _ _ _ => subst a; intro h; cases h

/-! ## Matching consecutive parts of the access list -/

variable {Ty : Type}

section
variable {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId} {dests : List Place}
  {as : List Access} {xs ys : List (SAccess Ty)}

/-- Each access is matched in the store `before` gives for it; what follows a
prefix is matched in the stores after it. -/
private theorem split_match {bf : Nat → Option Store}
    (hm : accessesMatch tc val entry bf act dests as (xs ++ ys) = true) :
    ∃ left right, as = left ++ right ∧ accessesMatch tc val entry bf act dests left xs = true ∧
      ∃ bf', accessesMatch tc val entry bf' act dests right ys = true := by
  induction xs generalizing as bf with
  | nil => exact ⟨[], as, rfl, rfl, bf, hm⟩
  | cons x xs ih =>
    cases as with
    | nil => contradiction
    | cons a rest =>
      simp only [List.cons_append, accessesMatch, Bool.and_eq_true] at hm
      obtain ⟨left, right, rfl, hl, hr⟩ := ih hm.2
      exact ⟨a :: left, right, rfl, Bool.and_eq_true_iff.mpr ⟨hm.1, hl⟩, hr⟩

private theorem cons_match {bf : Nat → Option Store} {x : SAccess Ty}
    (hm : accessesMatch tc val entry bf act dests as (x :: xs) = true) :
    ∃ a rest, as = a :: rest ∧ (∃ now, accessMatches tc val entry now act dests a x = true) ∧
      ∃ bf', accessesMatch tc val entry bf' act dests rest xs = true := by
  cases as with
  | nil => contradiction
  | cons a rest =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨now, -, hn⟩ := any_witness h1
    exact ⟨a, rest, rfl, ⟨now, hn⟩, _, h2⟩

private theorem match_kind {now : Store} {a : Access} {x : SAccess Ty}
    (hm : accessMatches tc val entry now act dests a x = true) : a.kind = x.kind := by
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at hm
  exact hm.1.1.1

def NoWrites (xs : List (SAccess Ty)) := ∀ x ∈ xs, x.kind ≠ .write

theorem noWrites_append : NoWrites (xs ++ ys) ↔ NoWrites xs ∧ NoWrites ys := by
  simp [NoWrites, or_imp, forall_and]

private theorem noWrites_nil : NoWrites ([] : List (SAccess Ty)) := by simp [NoWrites]

private theorem noWrites_cons {x : SAccess Ty} : NoWrites (x :: xs) ↔ x.kind ≠ .write ∧ NoWrites xs := by
  simp [NoWrites]

theorem noWrites_flatMap {α : Type} {ls : List α} {f : α → List (SAccess Ty)} :
    NoWrites (ls.flatMap f) ↔ ∀ i ∈ ls, NoWrites (f i) := by
  constructor
  · exact fun h i hi z hz => h z (List.mem_flatMap.mpr ⟨i, hi, hz⟩)
  · intro h z hz
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hz
    exact h i hi z hmem

attribute [local simp] noWrites_nil noWrites_cons noWrites_append noWrites_flatMap

theorem noWrites_resolve (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    NoWrites (resolveAccesses kw c st p) :=
  fun _ h => by rw [resolveAccesses_read h]; decide

theorem noWrites_valueRead (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : NoWrites (valueRead kw c st p) :=
  fun _ h => by rw [valueRead_read h]; decide

attribute [local simp] noWrites_resolve noWrites_valueRead

theorem noWrites_leaf (c : Ctx Ty) (st : AState Ty) (l : Leaf Ty) :
    NoWrites (leafAccesses kw c st l) := by
  cases l with
  | lit => simp [leafAccesses]
  | use p mode => cases mode <;> simp [leafAccesses]

attribute [local simp] noWrites_leaf

theorem noWrites_args (c : Ctx Ty) (st : AState Ty) (args : List (Arg Ty)) :
    NoWrites (args.flatMap fun
      | .own l => leafAccesses kw c st l
      | .ref p => resolveAccesses kw c st p) := by
  apply noWrites_flatMap.mpr
  intro a _
  cases a <;> simp

private theorem noWrites_fold {bf : Nat → Option Store}
    (hm : accessesMatch tc val entry bf act dests as xs = true)
    (hn : NoWrites xs) (r : Root) (q : Place) (b : Bool) :
    (as.foldl (track r) b = true → b = true) ∧ as.foldl (vacant q) true = true := by
  induction xs generalizing as b bf with
  | nil => cases as <;> first | contradiction | exact ⟨id, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, rest, rfl, ⟨_, ha⟩, _, hr⟩ := cons_match hm
    obtain ⟨hx, hn⟩ := noWrites_cons.mp hn
    have hw : a.kind ≠ .write := fun e => hx ((match_kind ha).symm.trans e)
    obtain ⟨ht, hv⟩ := ih (b := track r b a) hr hn
    constructor
    · intro h
      have hb := ht h
      cases he : a.kind <;> simp [track, he] at hb hw
      · exact hb
      · exact hb.2
    · cases he : a.kind <;> simp [vacant, he, hv] at hw ⊢

private theorem taken_update {bf : Nat → Option Store} {q : Place} {ls : List (Loc Ty)}
    {pl : Option (RPlace Ty)}
    (hm : accessesMatch tc val entry bf act [q] as
      (xs ++ (⟨.consume, ls, true, pl, none⟩ :: ys)) = true)
    (hn : NoWrites ys) : as.foldl (vacant q) false = true := by
  obtain ⟨before, rest, rfl, _, _, hr⟩ := split_match hm
  obtain ⟨a, after, rfl, ⟨_, ha⟩, _, hm⟩ := cons_match hr
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at ha
  have eq : q = a.place := by simpa [ha.1.1.2] using ha.1.2
  have ht (b : Bool) : vacant q b a = true := by simp [vacant, ha.1.1.1, eq]
  rw [List.foldl_append, List.foldl_cons, ht]
  exact (noWrites_fold hm hn q.root q true).2

end

section
variable [DecidableEq Ty]

private theorem node_append (c : Ctx Ty) (k : Nat) (st : AState Ty) (pre post : List (Ev Ty)) :
    nodeAccessesFrom kw c k st (pre ++ post) =
      nodeAccessesFrom kw c k st pre ++
        nodeAccessesFrom kw c (k + pre.length) (pre.foldl (fun a e => (evStep c a e).1) st) post := by
  induction pre generalizing k st with
  | nil => simp [nodeAccessesFrom]
  | cons e pre ih =>
    simp only [List.cons_append, nodeAccessesFrom, List.foldl_cons, List.length_cons, ih, List.append_assoc]
    rw [show k + 1 + pre.length = k + (pre.length + 1) by omega]

private theorem update_vacant {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {pre : List (Ev Ty)}
    {val : Valuation} {entry : Store} {bf : Nat → Option Store} {act : ActId} {q : Place}
    {as : List Access}
    (hm : accessesMatch c.tc val entry bf act [q] as
      (nodeAccesses kw c st (pre ++ [.update p f args ws])) = true)
    (ht : targetConsumed c p = true) : as.foldl (vacant q) false = true := by
  unfold nodeAccesses at hm
  rw [node_append] at hm
  simp only [nodeAccessesFrom, evAccesses, ht, ite_true, List.append_nil,
    List.append_assoc, List.cons_append, List.nil_append] at hm
  rw [← List.append_assoc] at hm
  exact taken_update hm (noWrites_args _ _ _)

omit [DecidableEq Ty] in
theorem primitive_quiet {tc : TypeCells Ty} (law : LawfulCells tc)
    {t : Ty} (ht : tc.primitive t = true) {v : Owned} (hv : fitsTy tc t v = true) :
    v.releaseWork = false := by
  have hh := law.primitive_not_handle t ht
  cases v <;> first | rfl | simp [fitsTy, fitsF, ht, hh] at hv

end

/-! ## Liveness through the effects of an event -/

section
variable [DecidableEq Ty]

omit [DecidableEq Ty] in
private theorem bind_self (s : AState Ty) (x : String) : x ∈ (s.bind x).live := by
  simp only [AState.bind]
  split
  · rename_i h
    exact List.contains_iff_mem.mp h
  · exact List.mem_append_right _ (List.mem_singleton_self x)

omit [DecidableEq Ty] in
theorem mem_bind {s : AState Ty} {y : String} (x : String) (h : y ∈ s.live) :
    y ∈ (s.bind x).live := by
  simp only [AState.bind]
  split
  · exact h
  · exact List.mem_append_left _ h

omit [DecidableEq Ty] in
theorem sub_bind {s : AState Ty} {x y : String} (h : y ∈ (s.bind x).live) :
    y ∈ s.live ∨ y = x := by
  simp only [AState.bind] at h
  split at h
  · exact .inl h
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact .inr (List.mem_singleton.mp h)

theorem live_write (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    (writeEffect c a p).live = a.live := by
  unfold writeEffect
  split
  · rfl
  · exact Joins.fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)

private theorem live_window (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (w : Ty)
    (k : Loc Ty → Loc Ty → Bool) : (endWindowRefs c a p w k).live = a.live := by
  unfold endWindowRefs
  exact Joins.fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)

private theorem live_invalidate (c : Ctx Ty) (a : AState Ty) (e : InvEv (Loc Ty) String) (w : String) :
    (a.invalidate c e w).live = a.live := rfl

omit [DecidableEq Ty] in
private theorem fold_same {α : Type} {f : AState Ty → α → AState Ty} (hf : ∀ s x, (f s x).live = s.live) :
    ∀ (xs : List α) (s : AState Ty), (xs.foldl f s).live = s.live := by
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih => exact fun s => (ih (f s x)).trans (hf s x)

/-- A consumption kills only the owner of the consumed place. -/
private theorem consume_keep (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) {y : String} (h : y ∈ a.live) :
    y ∈ (consumeEffect c a p).live ∨ ownRoot c p = some y := by
  unfold consumeEffect
  split
  · rename_i x hx
    by_cases hy : y = x
    · subst hy
      exact .inr hx
    · exact .inl ((List.mem_erase_of_ne hy).mpr h)
  · left
    have he : ((resolve a p).foldl (fun s l => s.invalidate c (.consume l)
        "a consumption of a prefix of its path") a).live = a.live :=
      Joins.fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)
    simpa only [AState.recordWrite, he] using h

/-- What an operand's use keeps live. -/
theorem leaf_keep (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) {y : String} (h : y ∈ a.live) :
    y ∈ (useLeaf c a l).1.live ∨ ∃ p, l = .use p .move ∧ ownRoot c p = some y := by
  cases l with
  | lit => exact .inl h
  | use p sp =>
    simp only [useLeaf]
    split
    · exact .inl h
    · cases sp with
      | bare => exact .inl h
      | move =>
        cases consumeRejection c p <;>
          cases countedRejection c c.counted ((Kernel.resolve a p).map Loc.root) <;>
          first
          | exact .inl h
          | exact (consume_keep c a p h).imp id (fun ho => ⟨p, rfl, ho⟩)

/-- Generic: a fold of steps each of which keeps `y` live or names a
consumption of its owner. -/
private theorem fold_keep {α β : Type} {f : β → α → β} {live : β → List String} {P : α → Prop}
    {y : String} (h : ∀ z x, y ∈ live z → y ∈ live (f z x) ∨ P x) :
    ∀ (xs : List α) (z : β), y ∈ live z → y ∈ live (xs.foldl f z) ∨ ∃ x ∈ xs, P x := by
  intro xs
  induction xs with
  | nil => exact fun _ hz => .inl hz
  | cons x xs ih =>
    intro z hz
    rcases h z x hz with h1 | h1
    · rcases ih (f z x) h1 with h2 | ⟨w, hw, hp⟩
      · exact .inl h2
      · exact .inr ⟨w, List.mem_cons_of_mem _ hw, hp⟩
    · exact .inr ⟨x, List.mem_cons_self, h1⟩

theorem leaves_keep (c : Ctx Ty) (a : AState Ty) (ls : List (Leaf Ty)) {y : String}
    (h : y ∈ a.live) :
    y ∈ (useLeaves c a ls).1.live ∨ ∃ p, Leaf.use p .move ∈ ls ∧ ownRoot c p = some y := by
  rcases fold_keep (f := FirstEvent.leafStep c) (live := fun z : AState Ty × List OwnRejection => z.1.live)
      (P := fun l => ∃ p, l = .use p .move ∧ ownRoot c p = some y)
      (fun z l hz => leaf_keep c z.1 l hz) ls (a, []) h with h1 | ⟨l, hl, p, rfl, hp⟩
  · exact .inl h1
  · exact .inr ⟨p, hl, hp⟩

private theorem leaves_sub (c : Ctx Ty) (a : AState Ty) (ls : List (Leaf Ty)) {y : String}
    (h : y ∈ (useLeaves c a ls).1.live) : y ∈ a.live :=
  (FirstEvent.leaves c a ls).1.live y h

private theorem leaf_sub (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) {y : String}
    (h : y ∈ (useLeaf c a l).1.live) : y ∈ a.live :=
  (FirstEvent.leaf c (a, []) l).1.live y h

omit [DecidableEq Ty] in
/-- Generic: each step of a fold binds its element's name, keeping what is live. -/
private theorem fold_binds {α : Type} {f : AState Ty → α → AState Ty} {name : α → String}
    (hin : ∀ s z, name z ∈ (f s z).live) (hmono : ∀ s z y, y ∈ s.live → y ∈ (f s z).live)
    (hsub : ∀ s z y, y ∈ (f s z).live → y ∈ s.live ∨ y = name z) :
    ∀ (xs : List α) (s : AState Ty),
      (∀ y ∈ s.live, y ∈ (xs.foldl f s).live) ∧ (∀ z ∈ xs, name z ∈ (xs.foldl f s).live) ∧
      (∀ y ∈ (xs.foldl f s).live, y ∈ s.live ∨ ∃ z ∈ xs, y = name z) := by
  intro xs
  induction xs with
  | nil => exact fun s => ⟨fun _ h => h, by simp, fun _ h => .inl h⟩
  | cons x xs ih =>
    intro s
    obtain ⟨h1, h2, h3⟩ := ih (f s x)
    refine ⟨fun y hy => h1 y (hmono s x y hy), fun z hz => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact h1 _ (hin s z)
      · exact h2 z hz
    · rcases h3 y hy with h | ⟨z, hz, he⟩
      · rcases hsub s x y h with h | h
        · exact .inl h
        · exact .inr ⟨x, List.mem_cons_self, h⟩
      · exact .inr ⟨z, List.mem_cons_of_mem _ hz, he⟩

/-- The binders of a selection or destructuring: each is written whole and bound. -/
private theorem binders (c : Ctx Ty) (bs : List (String × Nat)) (s : AState Ty) :
    (∀ y ∈ s.live, y ∈ (bs.foldl (fun s (x, _) => (writeEffect c s (wholeOf x)).bind x) s).live) ∧
    (∀ z ∈ bs, z.1 ∈ (bs.foldl (fun s (x, _) => (writeEffect c s (wholeOf x)).bind x) s).live) ∧
    (∀ y ∈ (bs.foldl (fun s (x, _) => (writeEffect c s (wholeOf x)).bind x) s).live,
      y ∈ s.live ∨ ∃ z ∈ bs, y = z.1) := by
  apply fold_binds (name := Prod.fst)
  · rintro s ⟨x, i⟩
    exact bind_self _ x
  · rintro s ⟨x, i⟩ y hy
    apply mem_bind
    rw [live_write]
    exact hy
  · rintro s ⟨x, i⟩ y hy
    rcases sub_bind hy with h | h
    · rw [live_write] at h
      exact .inl h
    · exact .inr h

private theorem binds_live (c : Ctx Ty) (y : String) (xs : List String) (a : AState Ty) :
    (y ∈ a.live → y ∈ (xs.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) a).live) ∧
    (y ∈ (xs.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) a).live → y ∈ a.live ∨ y ∈ xs) := by
  induction xs generalizing a with
  | nil => exact ⟨id, .inl⟩
  | cons x xs ih =>
    obtain ⟨keep, only⟩ := ih ((writeEffect c a (wholeOf x)).bind x)
    refine ⟨fun h => keep (mem_bind x (by rw [live_write]; exact h)), fun h => ?_⟩
    rcases only h with h | h
    · rcases sub_bind h with h | rfl
      · rw [live_write] at h
        exact .inl h
      · exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ h)

/-- A call's step: its owned arguments are used in order, and only its
destinations are bound. -/
private theorem call_live (c : Ctx Ty) (a : AState Ty) (args : List (Arg Ty)) (ws : List (RPlace Ty))
    (d : List String) (y : String) :
    (y ∈ a.live → y ∈ (callStep c a args ws d).1.live ∨
      ∃ p, Leaf.use p .move ∈ ownOperands args ∧ ownRoot c p = some y) ∧
    (y ∈ (callStep c a args ws d).1.live → y ∈ a.live ∨ y ∈ d) := by
  have hk : y ∈ a.live → y ∈ (args.foldl (FirstEvent.argStep c) (a, [])).1.live ∨
      ∃ p, Leaf.use p .move ∈ ownOperands args ∧ ownRoot c p = some y := by
    intro h
    rcases fold_keep (f := FirstEvent.argStep c) (live := fun z : AState Ty × List OwnRejection => z.1.live)
        (P := fun x => ∃ p, x = .own (.use p .move) ∧ ownRoot c p = some y)
        (fun z x hz => by
          cases x with
          | own l =>
            rcases leaf_keep c z.1 l hz with h1 | ⟨p, rfl, hp⟩
            · exact .inl h1
            · exact .inr ⟨p, rfl, hp⟩
          | ref q => exact .inl hz) args (a, []) h with h1 | ⟨x, hx, p, rfl, hp⟩
    · exact .inl h1
    · exact .inr ⟨p, List.mem_filterMap.mpr ⟨_, hx, rfl⟩, hp⟩
  have hs : y ∈ (args.foldl (FirstEvent.argStep c) (a, [])).1.live → y ∈ a.live :=
    (FirstEvent.operands c FirstEvent.argPlace (FirstEvent.argStep c) (FirstEvent.argument c) args
      (a, [])).1.live y
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : args.foldl (FirstEvent.argStep c) (a, []) = z := he
  rw [hz] at hk hs
  obtain ⟨s, rs⟩ := z
  have hw : (ws.foldl (writeEffect c) s).live = s.live := fold_same (fun u p => live_write c u p) ws s
  simp only
  generalize hW : (windowChanges c ws).foldl _ (ws.foldl (writeEffect c) s) = W
  have hWl : W.live = s.live := by
    rw [← hW, fold_same, hw]
    rintro u ⟨x', w, k⟩
    exact live_window c u x' w _
  obtain ⟨keep, only⟩ := binds_live c y d W
  rw [hWl] at keep only
  exact ⟨fun h => (hk h).imp_left keep, fun h => (only h).imp_left hs⟩

private theorem pop_live (c : Ctx Ty) (a : AState Ty) (b : RPlace Ty) (x : String) :
    (∀ y ∈ a.live, y ∈ (popStep c a b x).1.live) ∧
    (∀ y ∈ (popStep c a b x).1.live, y ∈ a.live ∨ y = x) ∧
    ((popStep c a b x).2 = [] → accessRejection c a b = none ∧ x ∈ (popStep c a b x).1.live) := by
  unfold popStep
  split
  · exact ⟨fun _ h => h, fun _ h => .inl h, fun h => by simp at h⟩
  · rename_i hok
    split
    · refine ⟨fun y hy => mem_bind x (by rw [live_write, live_window]; exact hy),
        fun y hy => ?_, fun _ => ⟨hok, bind_self _ x⟩⟩
      rcases sub_bind hy with h | h
      · rw [live_write, live_window] at h
        exact .inl h
      · exact .inr h
    · refine ⟨fun y hy => mem_bind x (by rw [live_write, live_invalidate]; exact hy),
        fun y hy => ?_, fun _ => ⟨hok, bind_self _ x⟩⟩
      rcases sub_bind hy with h | h
      · rw [live_write, live_invalidate] at h
        exact .inl h
      · exact .inr h

private theorem mem_write {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {y : String} (h : y ∈ a.live) :
    y ∈ (writeEffect c a p).live := by
  rw [live_write]
  exact h

theorem sub_write {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {y : String}
    (h : y ∈ (writeEffect c a p).live) : y ∈ a.live := by
  rw [live_write] at h
  exact h

end

/-! ## Accesses to one root -/

section
variable {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId} {dests : List Place}

/-- A run of accesses leaves a root tracked only after a write under it, or
when it was tracked before and nothing took it whole. -/
private theorem track_cases (r : Root) : ∀ (as : List Access) (b : Bool), as.foldl (track r) b = true →
    (∃ w ∈ as, w.kind = .write ∧ w.place.root = r) ∨
      (b = true ∧ ∀ w ∈ as, w.kind = .consume → w.place ≠ ⟨r, []⟩) := by
  intro as
  induction as with
  | nil => exact fun b h => .inr ⟨h, by simp⟩
  | cons w ws ih =>
    intro b h
    rcases ih (track r b w) h with ⟨v, hv, hk, hr⟩ | ⟨ht, hn⟩
    · exact .inl ⟨v, List.mem_cons_of_mem _ hv, hk, hr⟩
    · cases hk : w.kind with
      | read =>
        simp only [track, hk] at ht
        refine .inr ⟨ht, fun v hv hc => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · rw [hk] at hc
          cases hc
        · exact hn v hv hc
      | write =>
        simp only [track, hk, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht with he | ht
        · exact .inl ⟨w, List.mem_cons_self, hk, he⟩
        · refine .inr ⟨ht, fun v hv hc => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv
          · rw [hk] at hc
            cases hc
          · exact hn v hv hc
      | consume =>
        simp only [track, hk, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
        refine .inr ⟨ht.2, fun v hv hc => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ht.1
        · exact hn v hv hc

private theorem matched_mem {bf : Nat → Option Store} {as : List Access} {xs : List (SAccess Ty)}
    (hm : accessesMatch tc val entry bf act dests as xs = true) :
    ∀ x ∈ xs, ∃ a ∈ as, ∃ now, accessMatches tc val entry now act dests a x = true := by
  induction xs generalizing as bf with
  | nil => intro x hx; simp at hx
  | cons x' xs ih =>
    obtain ⟨a, rest, rfl, ha, _, hr⟩ := cons_match hm
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨b, hb, h⟩ := ih hr x hx
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

private theorem match_back {bf : Nat → Option Store} {as : List Access} {xs : List (SAccess Ty)}
    (hm : accessesMatch tc val entry bf act dests as xs = true) :
    ∀ a ∈ as, ∃ x ∈ xs, ∃ now, accessMatches tc val entry now act dests a x = true := by
  induction xs generalizing as bf with
  | nil =>
    cases as with
    | nil => intro a ha; simp at ha
    | cons => simp [accessesMatch] at hm
  | cons x' xs ih =>
    obtain ⟨a, rest, rfl, ha, _, hr⟩ := cons_match hm
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x', List.mem_cons_self, ha⟩
    · obtain ⟨y, hy, h⟩ := ih hr b hb
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- A matched access is at a place one of its locations selects in the store
of its formation: the store before it, with a reference parameter's entry
target read from the store the step starts from (`formationStore`). -/
theorem match_loc {now : Store} {a : Access} {x : SAccess Ty}
    (h : accessMatches tc val entry now act dests a x = true) :
    a.kind = x.kind ∧ ∃ l ∈ x.locs,
      concretizesB tc val (formationStore entry now act l.known.root) act l a.place = true := by
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨hk, _⟩, _⟩, l, hl, hc, _⟩ := h
  exact ⟨hk, l, hl, hc⟩

variable [DecidableEq Ty]

private theorem no_deref {p : RPlace Ty} (h : p.hasDeref = false) : StepR.deref ∉ p.steps := by
  intro hm
  have hc : p.steps.contains .deref = true := List.contains_iff_mem.mpr hm
  have h' : p.steps.contains .deref = false := h
  rw [hc] at h'
  cases h'

/-- The root a location's root selects in its formation store: a reference
parameter's root is its entry target, outside the activation. -/
theorem root_ok_formation {now : Store} (hpass : passedRefsOutside entry act = true) (r : SRoot) :
    ∀ x ∈ ovReach (rootSel (formationStore entry now act r) act r), RootOK act r x.root := by
  cases r with
  | refParam n =>
    have same : rootSel (formationStore entry now act (.refParam n)) act (.refParam n) =
        rootSel entry act (.refParam n) := by
      simp [formationStore, rootSel, Store.root?_setRoot_self]
    rw [same]
    exact ov_root_ok hpass _
  | binding n =>
    intro x hx
    rw [ov_reach_one.mp hx]
    exact rfl
  | constant n =>
    intro x hx
    rw [ov_reach_one.mp hx]
    exact rfl
  | state n =>
    intro x hx
    change x ∈ ovReach (rootSel now act (.state n)) at hx
    simp only [rootSel] at hx
    split at hx
    · rename_i o _ _
      rw [ov_reach_one.mp hx]
      exact ⟨o, rfl⟩
    · exact absurd hx ov_reach_none

/-- A location with no referent step left selects a place of this
activation's binding only when it is rooted at that binding. -/
private theorem binding_of_conc {now : Store} (hpass : passedRefsOutside entry act = true) {l : Loc Ty}
    {q : Place} {x : String}
    (hc : concretizesB tc val (formationStore entry now act l.known.root) act l q = true)
    (hq : q.root = .binding act x) (hnd : l.known.hasDeref = false) : l.root = .binding x := by
  obtain ⟨r, hr, cover⟩ := rootCovers hnd hc (by rw [hq]; rfl)
  have hok := root_ok_formation (now := now) hpass l.known.root r hr
  have hroot : q.root = r.root := (ov_covers_iff.mp cover).1
  rw [hq] at hroot
  have hl : l.root = l.known.root := by cases l <;> rfl
  rw [hl]
  cases hk : l.known.root with
  | binding n =>
    rw [hk] at hok
    have he : Root.binding act x = Root.binding act n := hroot.trans hok
    cases he
    rfl
  | refParam n =>
    rw [hk] at hok
    exact absurd hroot.symm (hok x)
  | constant n =>
    rw [hk] at hok
    have he : Root.binding act x = Root.constant n := hroot.trans hok
    cases he
  | state n =>
    rw [hk] at hok
    obtain ⟨o, ho⟩ := hok
    rw [ho] at hroot
    cases hroot

omit [DecidableEq Ty] in
private theorem conc_binding {s : Store} {x : String} {q : Place}
    (h : concretizesB tc val s act (bindingLoc x) q = true) : q = Place.binding act x := by
  simp [concretizesB, bindingLoc, concretize, rootSel, Sel.places] at h
  first | exact h | exact h.symm

end

/-! ## Places and their owners -/

section
variable [DecidableEq Ty]

omit [DecidableEq Ty] in
private theorem binding_root {x y : String} (h : (bindingLoc x : Loc Ty).root = .binding y) : y = x := by
  simp [bindingLoc, Loc.root] at h
  first | exact h.symm | exact h

private theorem owned_root {c : Ctx Ty} {p : RPlace Ty} {x : String} (h : ownRoot c p = some x) :
    p.root = .binding x ∧ c.body.isOwn x = true := by
  unfold ownRoot at h
  split at h
  · rename_i z hz
    split at h
    · rename_i hc
      cases h
      exact ⟨hz, (Bool.and_eq_true_iff.mp hc).1⟩
    · cases h
  · cases h

omit [DecidableEq Ty] in
private theorem own_not_ref {b : Body Ty} {y : String} (h : b.isOwn y = true) : b.isRef y = false := by
  unfold Body.isOwn at h
  unfold Body.isRef
  cases hd : b.decl? y with
  | none => simp [hd] at h
  | some d =>
    obtain ⟨t, m⟩ := d
    cases m <;> simp [hd] at h ⊢

omit [DecidableEq Ty] in
private theorem own_decl {b : Body Ty} {y : String} (h : b.isOwn y = true) : ∃ t, b.decl? y = some (t, .own) := by
  unfold Body.isOwn at h
  cases hd : b.decl? y with
  | none => simp [hd] at h
  | some d =>
    obtain ⟨t, m⟩ := d
    cases m
    · exact ⟨t, rfl⟩
    · simp [hd] at h

private theorem path_owner {c : Ctx Ty} {p : RPlace Ty} {y : String} {t : Ty}
    (hy : p.root = .binding y) (hnd : p.hasDeref = false)
    (hty : c.body.placeTy c.tc p = some t) (hnr : c.body.isRef y = false) : ownRoot c p = some y := by
  rcases LiveTargets.declared_of_placeTy hty hy with h | h
  · have hc : p.steps.contains .deref = false := hnd
    simp [ownRoot, hy, h, no_deref hnd]
  · rw [hnr] at h
    cases h

/-- A projection the construct table forms from a reference variable starts
at its referent, so with no referent step it names the variable whole. -/
private theorem ref_whole {b : Body Ty} {p : RPlace Ty} {y : String} {base : Bool}
    (hpf : ((!base && p.steps.isEmpty) || !b.isRef y || p.steps.head? == some .deref) = true)
    (hnd : p.hasDeref = false) (hr : b.isRef y = true) : base = false ∧ p.steps = [] := by
  have hc : p.steps.contains .deref = false := hnd
  cases hs : p.steps with
  | nil =>
    rw [hs] at hpf
    cases base
    · exact ⟨rfl, rfl⟩
    · simp [hr] at hpf
  | cons st rest =>
    rw [hs] at hpf hc
    exfalso
    have hd : st = .deref := by simpa [hr] using hpf
    rw [hd] at hc
    simp at hc

private theorem not_ref_of {b : Body Ty} {p : RPlace Ty} {y : String}
    (hpf : ((!false && p.steps.isEmpty) || !b.isRef y || p.steps.head? == some .deref) = true)
    (hnd : p.hasDeref = false) (hwhole : p.steps = [] → b.isOwn y = true) : b.isRef y = false := by
  cases hr : b.isRef y with
  | false => rfl
  | true =>
    obtain ⟨-, hs⟩ := ref_whole hpf hnd hr
    have h := own_not_ref (hwhole hs)
    rw [hr] at h
    cases h

private theorem reinit_root {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {x : String}
    (h : targetJudgment c st p = .reinit x) : ownRoot c p = some x := by
  unfold targetJudgment at h
  cases ho : ownRoot c p <;> simp only [ho] at h <;> repeat' (split at h)
  all_goals (cases h; try rfl)

theorem displaces_live {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {y : String}
    (h : targetJudgment c st p = .displaces) (ho : ownRoot c p = some y) : y ∈ st.live := by
  unfold targetJudgment at h
  simp only [ho] at h
  by_cases hl : st.live.contains y = true
  · exact List.contains_iff_mem.mp hl
  · exfalso
    simp only [hl, ↓reduceIte, Bool.false_eq_true] at h
    split at h <;> cases h

private theorem reinit_sub {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {z y : String}
    (hj : targetJudgment c st p = .reinit z) (hy : y ∈ (writeEffect c (st.bind z) p).live) :
    y ∈ st.live ∨ c.body.isOwn y = true := by
  rcases sub_bind (sub_write hy) with h | rfl
  · exact .inl h
  · exact .inr (owned_root (reinit_root hj)).2

omit [DecidableEq Ty] in
/-- What a binding's resolution selects, where its access is admitted: a
valid reference's locations, whose local roots are live, or the place itself. -/
theorem resolve_cases {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} (hd : FirstEvent.Declared c.body a)
    (ht : LiveTargets.TargetsLive a) (hv : ∀ r, holderOf c p = some r → FirstEvent.Valid a.holders r)
    {l : Loc Ty} (hl : l ∈ resolve a p) :
    LiveTargets.LiveRoot a.live l.root ∨ (holderOf c p = none ∧ l = .path p) := by
  unfold resolve at hl
  split at hl
  · rename_i r rest hr he
    cases hg : a.holders.find? (·.name == r) with
    | some g =>
      simp only [hg] at hl
      have hgm := List.mem_of_find?_eq_some hg
      have hrf : c.body.isRef r = true := by
        have hn : g.name = r := by simpa using List.find?_some hg
        rw [← hn]
        exact hd g hgm
      have hh : holderOf c p = some r := by simp [holderOf, hr, he, hrf]
      obtain ⟨g', hg', hv'⟩ := hv r hh
      rw [hg] at hg'
      cases hg'
      left
      obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hl
      rw [LiveTargets.root_extend]
      exact ht g hgm hv' t htm
    | none =>
      simp only [hg] at hl
      right
      refine ⟨?_, List.mem_singleton.mp hl⟩
      by_cases hrf : c.body.isRef r = true
      · have hh : holderOf c p = some r := by simp [holderOf, hr, he, hrf]
        obtain ⟨g', hg', _⟩ := hv r hh
        rw [hg] at hg'
        cases hg'
      · simp [holderOf, hr, he, hrf]
  · rename_i other
    right
    refine ⟨?_, List.mem_singleton.mp hl⟩
    unfold holderOf
    split
    · exact False.elim (other _ _ ‹p.root = _› ‹p.steps = _›)
    · rfl

theorem plain_of_under {tc : TypeCells Ty} {pr : Query Ty → Bool} {row : List RowEntry} {w : Bool}
    {l : Loc Ty} (h : underRow tc pr row w l = true) : l.known.hasDeref = false := by
  unfold underRow at h
  simp only [Bool.and_eq_true] at h
  simpa using h.1

end

/-! ## The events of a node -/

/-- An argument temporary of a self-tail call, a name the body does not
declare. -/
def ArgTemp (b : Body Ty) (x : String) : Prop :=
  b.decl? x = none ∧ ∃ i < b.params.length, tempName "arg" i = x

/-- A binding whose whole value a node's releases release. -/
private def Owed (rels : List (Loc Ty × Ty)) (x : String) : Prop := ∃ t, (bindingLoc x, t) ∈ rels

section
variable [DecidableEq Ty]

/-- What the analysis holds of a state: valid references name live local
roots, every live binding is an own-mode one, and every holder is declared. -/
structure RInv (c : Ctx Ty) (a : AState Ty) : Prop where
  targets : LiveTargets.TargetsLive a
  own : ∀ y ∈ a.live, c.body.isOwn y = true
  declared : FirstEvent.Declared c.body a

/-- The facts of the program's form an event of an ordinary node has. -/
structure EvOk (c : Ctx Ty) (prog : OwnProgram Ty) (fn : Nat) (e : Ev Ty) : Prop where
  formed : LiveTargets.EvFormed c prog fn e
  values : ∀ z ∈ e.valueWrites, c.body.isOwn z = true
  plain : e.isTransfer = false

theorem RInv.leaves {c : Ctx Ty} {a : AState Ty} (h : RInv c a) (ls : List (Leaf Ty)) :
    RInv c (useLeaves c a ls).1 :=
  ⟨h.targets.leaves c ls, fun y hy => h.own y (leaves_sub c a ls hy),
    h.declared.restrict (FirstEvent.leaves c a ls).1⟩

/-- An assignment's step, where it is not rejected. -/
theorem assign_after {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {src : Src Ty}
    (h : (evStep c a (.assign p src)).2 = []) :
    (∀ r, holderOf c p = some r → FirstEvent.Valid (useLeaves c a src.leaves).1.holders r) ∧
    (∀ r, targetJudgment c (useLeaves c a src.leaves).1 p ≠ .rejected r) ∧
    (∀ y, y ∈ (useLeaves c a src.leaves).1.live ∨
        targetJudgment c (useLeaves c a src.leaves).1 p = .reinit y →
      y ∈ (evStep c a (.assign p src)).1.live) := by
  simp only [evStep] at h ⊢
  generalize useLeaves c a src.leaves = u at h ⊢
  obtain ⟨st, rs⟩ := u
  try dsimp only at h ⊢
  cases hh : (if (holderOf c p).isSome then accessRejection c st p else keyRejection c st p) with
  | some r => simp [hh] at h
  | none =>
    simp only [hh] at h ⊢
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun y hy => ?_⟩
    · simp only [hr, Option.isSome_some, ↓reduceIte] at hh
      exact (FirstEvent.access hh).1 r hr
    · simp [hr] at h
    · cases hj : targetJudgment c st p with
      | rejected r => simp [hj] at h
      | reinit z =>
        apply mem_write
        rcases hy with hy | hy
        · exact mem_bind z hy
        · rw [hj] at hy
          cases hy
          exact bind_self _ _
      | displaces =>
        apply mem_write
        rcases hy with hy | hy
        · exact hy
        · rw [hj] at hy
          cases hy

/-- What an event other than a scope exit leaves live: what was live, but an
owner one of its operands or its control consumes, and what it binds, own-mode
bindings. -/
private theorem event_live (c : Ctx Ty) (a : AState Ty) (e : Ev Ty) (hse : ∀ sc, e ≠ .scopeExit sc)
    (hvw : ∀ z ∈ e.valueWrites, c.body.isOwn z = true) (y : String) :
    (y ∈ (evStep c a e).1.live → y ∈ a.live ∨ c.body.isOwn y = true) ∧
    (y ∈ a.live → y ∈ (evStep c a e).1.live ∨
      ∃ p, Leaf.use p .move ∈ (e.closes.map fun z => Leaf.use (wholeOf z) .move) ++ e.operands ∧
        ownRoot c p = some y) := by
  cases e with
  | close x z =>
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · rcases sub_bind (s := writeEffect c (useLeaves c a [.use (wholeOf z) .move]).1 (wholeOf x)) hy with h | rfl
      · exact .inl (leaves_sub c a _ (sub_write h))
      · exact .inr (hvw _ (by simp [Ev.valueWrites]))
    · rcases leaves_keep c a [.use (wholeOf z) .move] hy with h | h
      · exact .inl (mem_bind (s := writeEffect c (useLeaves c a [.use (wholeOf z) .move]).1 (wholeOf x)) x
          (mem_write h))
      · exact .inr h
  | init x src | share x src _ =>
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · rcases sub_bind (s := writeEffect c (useLeaves c a src.leaves).1 (wholeOf x)) hy with h | rfl
      · exact .inl (leaves_sub c a _ (sub_write h))
      · exact .inr (hvw _ (by simp [Ev.valueWrites]))
    · rcases leaves_keep c a src.leaves hy with h | h
      · exact .inl (mem_bind (s := writeEffect c (useLeaves c a src.leaves).1 (wholeOf x)) x (mem_write h))
      · exact .inr h
  | assign p src =>
    have hr : ∀ z ∈ (useLeaves c a src.leaves).1.live, z ∈ a.live := fun z h => leaves_sub c a _ h
    have hk := leaves_keep c a src.leaves (y := y)
    simp only [evStep]
    generalize useLeaves c a src.leaves = u at hr hk ⊢
    obtain ⟨st, rs⟩ := u
    try dsimp only at hr hk ⊢
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · repeat' (split at hy)
      all_goals first
        | exact .inl (hr y hy)
        | exact .inl (hr y (sub_write hy))
        | exact (reinit_sub ‹_› hy).imp (hr y) id
    · rcases hk hy with h | h
      · left
        repeat' split
        all_goals first
          | exact h
          | exact mem_write h
          | exact mem_write (mem_bind _ h)
      · exact .inr h
  | update p f args ws =>
    have hc := call_live c a args ws [] y
    simp only [evStep]
    generalize callStep c a args ws [] = u at hc ⊢
    obtain ⟨st, rs⟩ := u
    try dsimp only at hc ⊢
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · repeat' (split at hy)
      all_goals first
        | exact .inl hy
        | exact .inl ((hc.2 hy).resolve_right (by simp))
        | exact .inl ((hc.2 (sub_write hy)).resolve_right (by simp))
    · rcases hc.1 hy with h | h
      · left
        repeat' split
        all_goals first
          | exact hy
          | exact h
          | exact mem_write h
      · exact .inr h
  | swap p q =>
    simp only [evStep]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · repeat' (split at hy)
      all_goals first
        | exact .inl hy
        | exact .inl (sub_write (sub_write hy))
    · left
      repeat' split
      all_goals first
        | exact hy
        | exact mem_write (mem_write hy)
  | read | test | branch | storeRef | transfer | join | atomicBegin | atomicEnd =>
    exact ⟨fun hy => .inl hy, fun hy => .inl hy⟩
  | joinOne x | input x _ | handle x _ =>
    refine ⟨fun hy => ?_, fun hy => .inl (mem_bind (s := writeEffect c a (wholeOf x)) x (mem_write hy))⟩
    rcases sub_bind (s := writeEffect c a (wholeOf x)) hy with h | rfl
    · exact .inl (sub_write h)
    · exact .inr (hvw _ (by simp [Ev.valueWrites]))
  | start f args d =>
    exact ⟨fun hy => .inl (leaves_sub c a args hy), fun hy => leaves_keep c a args hy⟩
  | formRef r p =>
    simp only [evStep, formRef]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · split at hy <;> exact .inl hy
    · left
      split <;> exact hy
  | formEntries r m keys i =>
    simp only [evStep]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · split at hy <;> exact .inl hy
    · left
      split <;> exact hy
  | formRange r b lo hi =>
    simp only [evStep, formRange, formRef]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · repeat' (split at hy)
      all_goals exact .inl hy
    · left
      repeat' split
      all_goals exact hy
  | selectRef p v bs =>
    have hsr : (selectRef a p v bs).live = a.live := by
      unfold selectRef
      apply fold_same
      rintro s ⟨x, i⟩
      rfl
    simp only [evStep]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · split at hy
      · exact .inl hy
      · rw [hsr] at hy
        exact .inl hy
    · left
      split
      · exact hy
      · rw [hsr]
        exact hy
  | select l v bs cov | destructure l bs cov =>
    have hl := leaf_keep c a l (y := y)
    have hls : ∀ z ∈ (useLeaf c a l).1.live, z ∈ a.live := fun z h => leaf_sub c a l h
    simp only [evStep]
    generalize useLeaf c a l = u at hl hls ⊢
    obtain ⟨st, rs⟩ := u
    try dsimp only at hl hls ⊢
    obtain ⟨h1, -, h3⟩ := binders c bs st
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · rcases h3 y hy with h | ⟨z, hz, rfl⟩
      · exact .inl (hls _ h)
      · exact .inr (hvw _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
    · rcases hl hy with h | ⟨p, rfl, hp⟩
      · exact .inl (h1 y h)
      · exact .inr ⟨p, by simp [Ev.operands], hp⟩
  | call f args ws d tail =>
    have hc := call_live c a args ws d y
    refine ⟨fun hy => ?_, fun hy => hc.1 hy⟩
    rcases hc.2 hy with h | h
    · exact .inl h
    · exact .inr (hvw _ h)
  | ret s r =>
    have hk := leaves_keep c a (s.flatMap Src.leaves) (y := y)
    have hr : ∀ z ∈ (useLeaves c a (s.flatMap Src.leaves)).1.live, z ∈ a.live :=
      fun z h => leaves_sub c a _ h
    simp only [evStep]
    generalize useLeaves c a (s.flatMap Src.leaves) = u at hk hr ⊢
    obtain ⟨st, rs⟩ := u
    try dsimp only at hk hr ⊢
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · cases r <;> exact .inl (hr y hy)
    · rcases hk hy with h | ⟨p, hp, ho⟩
      · left
        cases r <;> exact h
      · right
        refine ⟨p, ?_, ho⟩
        cases s <;> first | (simp at hp; done) | simpa [Ev.operands, Ev.closes] using hp
  | pop b x =>
    obtain ⟨h1, h2, -⟩ := pop_live c a b x
    refine ⟨fun hy => ?_, fun hy => .inl (h1 y hy)⟩
    rcases h2 y hy with h | rfl
    · exact .inl h
    · exact .inr (hvw _ (by simp [Ev.valueWrites]))
  | scopeExit sc => exact absurd rfl (hse sc)

theorem RInv.event {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {a : AState Ty} (h : RInv c a)
    {e : Ev Ty} (hok : EvOk c prog fn e) : RInv c (evStep c a e).1 := by
  refine ⟨h.targets.event c e hok.formed, ?_, h.declared.event e hok.formed.typed⟩
  intro y hy
  by_cases hse : ∃ sc, e = .scopeExit sc
  · obtain ⟨sc, rfl⟩ := hse
    exact h.own y (List.mem_filter.mp hy).1
  · rcases (event_live c a e (fun sc he => hse ⟨sc, he⟩) hok.values y).1 hy with h1 | h1
    · exact h.own y h1
    · exact h1

theorem RInv.events {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {a : AState Ty} (h : RInv c a)
    {evs : List (Ev Ty)} (hok : ∀ e ∈ evs, EvOk c prog fn e) :
    RInv c (evs.foldl (fun u e => (evStep c u e).1) a) :=
  Joins.fold_inv (RInv c) h (fun _ hu e he => hu.event (hok e he))

/-- Every access of an operand is one of its event's. -/
private theorem operand_accesses (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) {l : Leaf Ty}
    (hl : l ∈ e.operands) {sa : SAccess Ty} (hs : sa ∈ leafAccesses kw c a l) : sa ∈ evAccesses kw c a k e := by
  cases e with
  | init x src => exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, hs⟩)
  | share x src _ => exact List.mem_flatMap.mpr ⟨l, hl, hs⟩
  | assign p src =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨l, hl, hs⟩)))
  | select l' v bs cov | destructure l' bs cov =>
    obtain rfl := List.mem_singleton.mp hl
    exact List.mem_append_left _ (List.mem_append_left _ hs)
  | call f args ws d tail =>
    obtain ⟨arg, ha, he⟩ := List.mem_filterMap.mp hl
    cases arg with
    | own l'' =>
      cases he
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨.own _, ha, hs⟩)
    | ref q => cases he
  | update p f args ws =>
    obtain ⟨arg, ha, he⟩ := List.mem_filterMap.mp hl
    cases arg with
    | own l'' =>
      cases he
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨.own _, ha, hs⟩)
    | ref q => cases he
  | ret s r => exact List.mem_flatMap.mpr ⟨l, hl, hs⟩
  | start f args d => exact List.mem_flatMap.mpr ⟨l, hl, hs⟩
  | _ => simp [Ev.operands] at hl

/-- Every part a consumed operand's owner leaves is released by its event. -/
private theorem operand_siblings (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) {l : Leaf Ty}
    (hl : l ∈ e.operands) {r : Loc Ty × Ty} (hs : r ∈ leafSiblings c l) : r ∈ evTempReleases c a k e := by
  cases e with
  | init x src | share x src _ => exact List.mem_flatMap.mpr ⟨l, hl, hs⟩
  | assign p src =>
    simp only [evTempReleases]
    split
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, hs⟩)
    · exact List.mem_flatMap.mpr ⟨l, hl, hs⟩
  | select l' v bs cov | destructure l' bs cov =>
    obtain rfl := List.mem_singleton.mp hl
    exact List.mem_append_left _ hs
  | call f args ws d tail =>
    obtain ⟨arg, ha, he⟩ := List.mem_filterMap.mp hl
    cases arg with
    | own l'' =>
      cases he
      exact List.mem_flatMap.mpr ⟨.own _, ha, hs⟩
    | ref q => cases he
  | update p f args ws =>
    obtain ⟨arg, ha, he⟩ := List.mem_filterMap.mp hl
    cases arg with
    | own l'' =>
      cases he
      exact List.mem_flatMap.mpr ⟨.own _, ha, hs⟩
    | ref q => cases he
  | ret s r => exact List.mem_flatMap.mpr ⟨l, hl, hs⟩
  | start f args d => exact List.mem_flatMap.mpr ⟨l, hl, hs⟩
  | _ => simp [Ev.operands] at hl

/-- A consumption of a proper part releases its owner's remaining node. -/
private theorem sibling_owed {c : Ctx Ty} {p : RPlace Ty} {x : String} (hp : ownRoot c p = some x)
    (hs : p.steps ≠ []) : ∃ t, (bindingLoc x, t) ∈ siblingReleases c p := by
  obtain ⟨hr, hown⟩ := owned_root hp
  obtain ⟨t, hd⟩ := own_decl hown
  have he : p.steps.isEmpty = false := by
    cases hs' : p.steps with
    | nil => exact absurd hs' hs
    | cons _ _ => rfl
  exact ⟨t, by simp [siblingReleases, hp, hr, he, hd]⟩

/-- An exchange writes a place of a binding its access finds live. -/
private theorem swap_side {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {a : AState Ty} {p q r' : RPlace Ty}
    (hinv : RInv c a) (hok : EvOk c prog fn (.swap p q)) (hr' : r' = p ∨ r' = q)
    (hok' : accessRejection c a r' = none) {l : Loc Ty} (hl : l ∈ resolve a r')
    (hnd : l.known.hasDeref = false) {y : String} (hy : l.root = .binding y) : y ∈ a.live := by
  have hready := FirstEvent.access hok'
  rcases resolve_cases hinv.declared hinv.targets hready.1 hl with hlr | ⟨_, rfl⟩
  · exact hlr y hy
  · have hy' : r'.root = .binding y := hy
    have hnd' : r'.hasDeref = false := hnd
    have ht := hok.formed.typed
    simp only [evTyped] at ht
    obtain ⟨t, hpt⟩ : ∃ t, c.body.placeTy c.tc r' = some t := by
      split at ht
      · rename_i t u hp hq
        rcases hr' with rfl | rfl
        · exact ⟨t, hp⟩
        · exact ⟨u, hq⟩
      · cases ht
    have hmem : r' ∈ (Ev.swap p q).places := by
      rcases hr' with rfl | rfl <;> simp [Ev.places]
    have hpf := List.all_eq_true.mp hok.formed.projections r' hmem
    simp only [hy'] at hpf
    have hwhole : r'.steps = [] → c.body.isOwn y = true := fun hs => by
      apply hok.values y
      rcases hr' with rfl | rfl <;> simp [Ev.valueWrites, RPlace.wholeBinding, hy', hs]
    exact hready.2 y (path_owner hy' hnd' hpt (not_ref_of hpf hnd' hwhole))

/-- Event typing supplies the type of each covered field used by its release. -/
private theorem covered_type {c : Ctx Ty} {l : Leaf Ty} {v : Option Nat}
    {bs : List (String × Nat)} {cov : List Nat} {i : Nat}
    (typed : armFieldsTyped c.tc c.body l v bs cov = true) (hi : i ∈ cov) :
    ∃ t, (coveredTypes c l v)[i]? = some t := by
  suffices bound : i < (coveredTypes c l v).length from ⟨_, List.getElem?_eq_getElem bound⟩
  cases l with
  | lit _ => simp [armFieldsTyped] at typed
  | use p mode =>
    cases ty : c.body.placeTy c.tc p with
    | none => simp [armFieldsTyped, ty] at typed
    | some t =>
      cases v with
      | none =>
        by_cases struct : (c.tc.elem t).isNone && (c.tc.variants t).isEmpty && !c.tc.releaseAction t &&
            !c.tc.handle t && !c.tc.primitive t
        · simp only [armFieldsTyped, ty, Option.bind_some, ite_eq_left struct] at typed
          simp only [Bool.and_eq_true] at typed
          have bound := of_decide_eq_true (List.all_eq_true.mp typed.1.2 i hi)
          simpa only [coveredTypes, leafTy, ty, Option.map_some, Option.getD_some] using bound
        · simp only [armFieldsTyped, ty, Option.bind_some, ite_eq_right struct, Bool.false_eq_true] at typed
      | some v =>
        cases el : (c.tc.elem t).isNone with
        | false => simp only [armFieldsTyped, ty, Option.bind_some, el, Bool.false_eq_true, ite_false] at typed
        | true =>
        cases fields : (c.tc.variants t)[v]? with
        | none => simp [armFieldsTyped, ty, fields] at typed
        | some fs =>
          simp only [armFieldsTyped, ty, Option.bind_some, el, ite_true, fields, Bool.and_eq_true] at typed
          have bound := of_decide_eq_true (List.all_eq_true.mp typed.1.2 i hi)
          simpa only [coveredTypes, leafTy, ty, Option.bind_some, fields, Option.getD_some] using bound

/-- Every place an event writes is of a binding live after it, a temporary
its releases release, a binding it writes a reference to, or an argument
temporary. -/
private theorem writes_owned {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} (hb : prog[fn]? = some c.body)
    (htemp : ∀ i, c.body.decl? (tempName "arg" i) = none)
    {a : AState Ty} {e : Ev Ty} {k : Nat} (hinv : RInv c a) (hok : EvOk c prog fn e)
    (hcl : (evStep c a e).2 = []) (htt : e.temporariesTyped c a = true)
    {sa : SAccess Ty} (hsa : sa ∈ evAccesses kw c a k e) (hk : sa.kind = .write)
    {l : Loc Ty} (hl : l ∈ sa.locs) (hnd : l.known.hasDeref = false) {y : String}
    (hy : l.root = .binding y) :
    y ∈ (evStep c a e).1.live ∨ Owed (evTempReleases c a k e) y ∨ y ∈ refWrites e ∨ ArgTemp c.body y := by
  have nwl : ∀ ls : List (Leaf Ty), NoWrites (ls.flatMap (leafAccesses kw c a)) :=
    fun ls => noWrites_flatMap.mpr (fun l _ => noWrites_leaf c a l)
  cases e with
  | init x src =>
    rcases List.mem_append.mp hsa with h | h
    · exact absurd hk (nwl _ sa h)
    · obtain rfl := List.mem_singleton.mp h
      obtain rfl := List.mem_singleton.mp hl
      obtain rfl := binding_root hy
      exact .inl (bind_self _ _)
  | share x src t => exact absurd hk (nwl _ sa hsa)
  | close x z =>
    obtain rfl := List.mem_singleton.mp hsa
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := binding_root hy
    exact .inl (bind_self _ _)
  | assign p src =>
    obtain ⟨hv, hj, hlive⟩ := assign_after hcl
    have hinv' := hinv.leaves src.leaves
    rcases List.mem_append.mp hsa with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact absurd hk (nwl _ sa h)
        · exact absurd hk (noWrites_resolve c _ p sa h)
      · revert h
        cases hjt : targetJudgment c (useLeaves c a src.leaves).1 p with
        | displaces =>
          intro h
          rcases List.mem_cons.mp h with rfl | h
          · cases hk
          · obtain rfl := List.mem_singleton.mp h
            obtain rfl := List.mem_singleton.mp hl
            obtain rfl := binding_root hy
            obtain ⟨t, hpt⟩ : ∃ t, c.body.placeTy c.tc p = some t := by
              simp only [Ev.temporariesTyped, hjt] at htt
              exact Option.isSome_iff_exists.mp htt
            refine .inr (.inl ⟨t, ?_⟩)
            simp only [evTempReleases, hjt, hpt]
            exact List.mem_append_right _ (List.mem_singleton_self _)
        | _ =>
          intro h
          simp at h
    · obtain rfl := List.mem_singleton.mp h
      rcases resolve_cases hinv'.declared hinv'.targets hv hl with hlr | ⟨_, rfl⟩
      · exact .inl (hlive y (.inl (hlr y hy)))
      · have hy' : p.root = .binding y := hy
        have hnd' : p.hasDeref = false := hnd
        cases hjt : targetJudgment c (useLeaves c a src.leaves).1 p with
        | rejected r => exact absurd hjt (hj r)
        | reinit z =>
          have hz := (owned_root (reinit_root hjt)).1
          rw [hy'] at hz
          cases hz
          exact .inl (hlive _ (.inr hjt))
        | displaces =>
          obtain ⟨t, hpt⟩ : ∃ t, c.body.placeTy c.tc p = some t := by
            simp only [Ev.temporariesTyped, hjt] at htt
            exact Option.isSome_iff_exists.mp htt
          have hpf := List.all_eq_true.mp hok.formed.projections p (by simp [Ev.places])
          simp only [hy'] at hpf
          have hwhole : p.steps = [] → c.body.isOwn y = true := fun hs =>
            hok.values y (by simp [Ev.valueWrites, RPlace.wholeBinding, hy', hs])
          have ho := path_owner hy' hnd' hpt (not_ref_of hpf hnd' hwhole)
          exact .inl (hlive y (.inl (displaces_live hjt ho)))
  | swap p q =>
    have hpok : swapOperandRejection c a p = none := by
      cases h : swapOperandRejection c a p with
      | none => rfl
      | some r => simp [evStep, h] at hcl
    have hqok : swapOperandRejection c a q = none := by
      cases h : swapOperandRejection c a q with
      | none => rfl
      | some r => simp [evStep, hpok, h] at hcl
    have hst : (evStep c a (.swap p q)).1.live = (writeEffect c (writeEffect c a p) q).live := by
      simp [evStep, hpok, hqok]
    rw [hst]
    rcases List.mem_append.mp hsa with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd hk (noWrites_resolve c a p sa h)
      · exact absurd hk (noWrites_resolve c a q sa h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · cases hk
      · cases hk
      · exact .inl (mem_write (mem_write (swap_side hinv hok (.inl rfl) (swapOperandAccess hpok) hl hnd hy)))
      · exact .inl (mem_write (mem_write (swap_side hinv hok (.inr rfl) (swapOperandAccess hqok) hl hnd hy)))
  | pop b x =>
    obtain ⟨h1, -, h3⟩ := pop_live c a b x
    obtain ⟨hbok, hx⟩ := h3 hcl
    rcases List.mem_append.mp hsa with h | h
    · exact absurd hk (noWrites_resolve c a b sa h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [wordRead] at hk
      · simp [wordRead] at hk
      · simp [wordRead] at hk
      · simp at hk
      · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
        have hy0 : l0.root = .binding y := (LiveTargets.root_extend l0 _).symm.trans hy
        have hready := FirstEvent.access hbok
        rcases resolve_cases hinv.declared hinv.targets hready.1 hl0 with hlr | ⟨_, rfl⟩
        · exact .inl (h1 y (hlr y hy0))
        · have hy' : b.root = .binding y := hy0
          have hnd' : b.hasDeref = false := by
            cases hc : b.hasDeref with
            | false => rfl
            | true =>
              have hm : StepR.deref ∈ b.steps := List.contains_iff_mem.mp hc
              have h2 : ((Loc.path b).extend [.measure Layout.len]).known.hasDeref = true :=
                List.contains_iff_mem.mpr (List.mem_append_left _ hm)
              exact absurd (hnd.symm.trans h2) (by decide)
          obtain ⟨t, hpt⟩ : ∃ t, c.body.placeTy c.tc b = some t := by
            have ht := hok.formed.typed
            simp only [evTyped] at ht
            split at ht
            · rename_i t hp
              exact ⟨t, hp⟩
            · cases ht
          have hpf := List.all_eq_true.mp hok.formed.projections b (by simp [Ev.places])
          simp only [hy'] at hpf
          have hnr : c.body.isRef y = false := by
            cases hr : c.body.isRef y with
            | false => rfl
            | true => exact absurd (ref_whole (base := true) hpf hnd' hr).1 (by decide)
          exact .inl (h1 y (hready.2 y (path_owner hy' hnd' hpt hnr)))
      · obtain rfl := List.mem_singleton.mp hl
        obtain rfl := binding_root hy
        exact .inl hx
  | formRef r p =>
    rcases List.mem_append.mp hsa with h | h
    · exact absurd hk (noWrites_resolve c a p sa h)
    · obtain rfl := List.mem_singleton.mp h
      obtain rfl := List.mem_singleton.mp hl
      obtain rfl := binding_root hy
      exact .inr (.inr (.inl (List.mem_append_left _ (List.mem_singleton_self _))))
  | formEntries r m keys i =>
    rcases List.mem_append.mp hsa with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd hk (noWrites_resolve c a m sa h)
      · exact absurd hk (noWrites_resolve c a keys sa h)
    · rcases List.mem_cons.mp h with rfl | h
      · cases hk
      · obtain rfl := List.mem_singleton.mp h
        obtain rfl := List.mem_singleton.mp hl
        obtain rfl := binding_root hy
        exact .inr (.inr (.inl (List.mem_append_left _ (List.mem_singleton_self _))))
  | formRange r b lo hi =>
    cases hpt : c.body.placeTy c.tc b with
    | none => simp [evAccesses, hpt] at hsa
    | some t =>
      simp only [evAccesses, hpt] at hsa
      rcases List.mem_append.mp hsa with h | h
      · exact absurd hk (noWrites_resolve c a _ sa h)
      · obtain rfl := List.mem_singleton.mp h
        obtain rfl := List.mem_singleton.mp hl
        obtain rfl := binding_root hy
        exact .inr (.inr (.inl (List.mem_append_left _ (List.mem_singleton_self _))))
  | selectRef p v bs =>
    rcases List.mem_append.mp hsa with h | h
    · exact absurd hk (noWrites_resolve c a p sa h)
    · obtain ⟨⟨z, i⟩, hzi, rfl⟩ := List.mem_map.mp h
      obtain rfl := List.mem_singleton.mp hl
      obtain rfl := binding_root hy
      exact .inr (.inr (.inl (List.mem_append_left _ (List.mem_map.mpr ⟨(_, i), hzi, rfl⟩))))
  | select l' v bs cov =>
    have hb' := (binders c bs (useLeaf c a l').1).2.1
    rcases List.mem_append.mp hsa with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd hk (noWrites_leaf c a l' sa h)
      · obtain ⟨⟨z, i⟩, hzi, rfl⟩ := List.mem_map.mp h
        obtain rfl := List.mem_singleton.mp hl
        obtain rfl := binding_root hy
        exact .inl (hb' (_, i) hzi)
    · split at h
      · rename_i hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        obtain rfl := List.mem_singleton.mp hl
        obtain rfl := binding_root hy
        obtain ⟨t, ht⟩ := covered_type (c := c) (l := l') (v := some v) (bs := bs) hok.formed.typed hi
        refine .inr (.inl ⟨t, List.mem_append_right _ ?_⟩)
        rw [ite_eq_left hc]
        exact List.mem_filterMap.mpr ⟨i, hi, by simp [ht]⟩
      · simp at h
  | destructure l' bs cov =>
    have hb' := (binders c bs (useLeaf c a l').1).2.1
    rcases List.mem_append.mp hsa with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd hk (noWrites_leaf c a l' sa h)
      · obtain ⟨⟨z, i⟩, hzi, rfl⟩ := List.mem_map.mp h
        obtain rfl := List.mem_singleton.mp hl
        obtain rfl := binding_root hy
        exact .inl (hb' (_, i) hzi)
    · split at h
      · rename_i hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        obtain rfl := List.mem_singleton.mp hl
        obtain rfl := binding_root hy
        obtain ⟨t, ht⟩ := covered_type (c := c) (l := l') (v := none) (bs := bs) hok.formed.typed hi
        refine .inr (.inl ⟨t, List.mem_append_right _ ?_⟩)
        rw [ite_eq_left hc]
        exact List.mem_filterMap.mpr ⟨i, hi, by simp [ht]⟩
      · simp at h
  | call f args ws d tail =>
    rcases List.mem_append.mp hsa with h | h
    · exact absurd hk (noWrites_args c a args sa h)
    · split at h
      · rename_i htail
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        obtain rfl := List.mem_singleton.mp hl
        obtain rfl := binding_root hy
        refine .inr (.inr (.inr ⟨htemp i, i, ?_, rfl⟩))
        have ht := hok.formed.typed
        simp only [evTyped] at ht
        cases hcb : prog[f]? with
        | none => simp [hcb] at ht
        | some cb =>
          simp only [hcb, Bool.and_eq_true, htail, Bool.not_true, Bool.false_or, beq_iff_eq] at ht
          obtain ⟨⟨hargs, rfl⟩, -⟩ := ht
          rw [hb] at hcb
          cases hcb
          simp only [argsTyped, Bool.and_eq_true, beq_iff_eq, Nat.add_zero] at hargs
          rw [← hargs.1]
          exact List.mem_range.mp hi
      · simp at h
  | update p f args ws =>
    rcases List.mem_append.mp hsa with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd hk (noWrites_resolve c a p sa h)
      · obtain rfl := List.mem_singleton.mp h
        exfalso
        revert hk
        cases targetConsumed c p <;> simp
    · exact absurd hk (noWrites_args c a args sa h)
  | read p =>
    rcases List.mem_append.mp hsa with h | h
    · exact absurd hk (noWrites_resolve c a p sa h)
    · exact absurd hk (noWrites_valueRead c a p sa h)
  | test p _ | branch p =>
    rcases List.mem_append.mp hsa with h | h
    · exact absurd hk (noWrites_resolve c a p sa h)
    · obtain rfl := List.mem_singleton.mp h
      simp at hk
  | ret s r => exact absurd hk (nwl _ sa hsa)
  | start f args d => exact absurd hk (nwl _ sa hsa)
  | handle x h =>
    rcases List.mem_append.mp hsa with h' | h'
    · exact absurd hk (noWrites_resolve c a h sa h')
    · obtain rfl := List.mem_singleton.mp h'
      simp at hk
  | atomicBegin x h g =>
    rcases List.mem_append.mp hsa with h' | h'
    · exact absurd hk (noWrites_resolve c a h sa h')
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl
      · simp at hk
      · obtain rfl := List.mem_singleton.mp hl
        obtain rfl := binding_root hy
        exact .inr (.inr (.inl (List.mem_append_right _ (List.mem_singleton_self _))))
  | storeRef | scopeExit | join | joinOne | input | atomicEnd => simp [evAccesses] at hsa
  | transfer => exact absurd hok.plain (by simp [Ev.isTransfer])

omit [DecidableEq Ty] in
/-- The bindings an event leaves to something other than the state after it: one
it writes a reference to, and the one whose handle its control consumes
[EXEC-2]. -/
private def handsOff (e : Ev Ty) : List String := refWrites e ++ e.closes

/-- One event: a binding that may hold release work after its accesses is
live after it, released by its node, or bound, passed or closed by it; or it was
so before the event and the event did not take it whole. -/
private theorem event_step {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {val : Valuation} {s : Store}
    {act : ActId} {dests : List Place} (hpass : passedRefsOutside s act = true)
    (hb : prog[fn]? = some c.body) (htemp : ∀ i, c.body.decl? (tempName "arg" i) = none)
    {a : AState Ty} {e : Ev Ty} {k : Nat} (hinv : RInv c a) (hok : EvOk c prog fn e)
    (hse : ∀ sc, e ≠ .scopeExit sc) (hcl : (evStep c a e).2 = []) (htt : e.temporariesTyped c a = true)
    (hnd : ∀ sa ∈ evAccesses kw c a k e, ∀ l ∈ sa.locs, l.known.hasDeref = false)
    {bf : Nat → Option Store} {as : List Access}
    (hm : accessesMatch c.tc val s bf act dests as (evAccesses kw c a k e) = true)
    {x : String} {b : Bool} {Q : Prop} (ht : as.foldl (track (.binding act x)) b = true)
    (hb0 : b = true → x ∈ a.live ∨ Q) :
    x ∈ (evStep c a e).1.live ∨ Owed (evTempReleases c a k e) x ∨ Q ∨ x ∈ handsOff e ∨
      ArgTemp c.body x := by
  rcases track_cases _ as b ht with ⟨w, hw, hwk, hwr⟩ | ⟨hbt, hnc⟩
  · obtain ⟨sa, hsa, _, hma⟩ := match_back hm w hw
    obtain ⟨hk, l, hl, hc⟩ := match_loc hma
    have hnd' := hnd sa hsa l hl
    have hlr := binding_of_conc hpass hc hwr hnd'
    rcases writes_owned hb htemp hinv hok hcl htt hsa (hk.symm.trans hwk) hl hnd' hlr with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inl (List.mem_append_left _ h))))
    · exact .inr (.inr (.inr (.inr h)))
  · rcases hb0 hbt with hx | hq
    · rcases (event_live c a e hse hok.values x).2 hx with h | ⟨p, hp, ho⟩
      · exact .inl h
      · obtain ⟨hroot, -⟩ := owned_root ho
        rcases List.mem_append.mp hp with closed | hp
        · obtain ⟨z, hz, eq⟩ := List.mem_map.mp closed
          cases eq
          obtain rfl : z = x := SRoot.binding.inj hroot
          exact .inr (.inr (.inr (.inl (List.mem_append_right _ hz))))
        cases hs : p.steps with
        | nil =>
          exfalso
          have hpe : p = ⟨.binding x, []⟩ := by
            obtain ⟨r, ss⟩ := p
            change r = _ at hroot
            change ss = [] at hs
            subst hroot hs
            rfl
          have hacc : (⟨.consume, resolve a p, false, some p, none⟩ : SAccess Ty) ∈ evAccesses kw c a k e :=
            operand_accesses c a k e hp (by simp [leafAccesses])
          obtain ⟨w, hw, _, hmw⟩ := matched_mem hm _ hacc
          obtain ⟨hk, l, hl, hc⟩ := match_loc hmw
          have hres : resolve a p = [bindingLoc x] := by
            rw [hpe]
            rfl
          change l ∈ resolve a p at hl
          rw [hres] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact hnc w hw hk (by rw [conc_binding hc]; rfl)
        | cons st rest =>
          obtain ⟨t, ht'⟩ := sibling_owed ho (by rw [hs]; simp)
          exact .inr (.inl ⟨t, operand_siblings c a k e hp ht'⟩)
    · exact .inr (.inr (.inl hq))

private theorem rels_cons (c : Ctx Ty) (k : Nat) (a : AState Ty) (e : Ev Ty) (es : List (Ev Ty))
    (hse : ∀ sc, e ≠ .scopeExit sc) :
    (nodeReleasesFrom c k a (e :: es)).1 =
      evTempReleases c a k e ++ (nodeReleasesFrom c (k + 1) (evStep c a e).1 es).1 := by
  cases es <;> cases e <;> first | exact absurd rfl (hse _) | rfl

/-- What a node releases before its last event is released by the node. -/
private theorem rels_snoc (c : Ctx Ty) : ∀ (pre : List (Ev Ty)) (k : Nat) (a : AState Ty) (e : Ev Ty),
    (∀ sc, e ≠ .scopeExit sc) → (∀ e' ∈ pre, ∀ sc, e' ≠ .scopeExit sc) →
    ∀ r ∈ (nodeReleasesFrom c k a pre).1, r ∈ (nodeReleasesFrom c k a (pre ++ [e])).1
  | [], _, _, _, _, _, r, hr => by simp [nodeReleasesFrom] at hr
  | e' :: pre, k, a, e, he, hpre, r, hr => by
    have h' := hpre e' List.mem_cons_self
    rw [rels_cons c k a e' pre h'] at hr
    rw [List.cons_append, rels_cons c k a e' (pre ++ [e]) h']
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ (rels_snoc c pre (k + 1) _ e he
        (fun e'' h => hpre e'' (List.mem_cons_of_mem _ h)) r hr)

omit [DecidableEq Ty] in
private theorem edge_mem {b : Body Ty} {a : AState Ty} {sc : List (List String)} {x : String} {t : Ty}
    (hd : b.decl? x = some (t, .own)) (hl : x ∈ a.live) (hx : x ∈ sc.flatten) :
    (x, t) ∈ edgeReleases b a sc := by
  obtain ⟨s, hs, hxs⟩ := List.mem_flatten.mp hx
  unfold edgeReleases
  refine List.mem_flatMap.mpr ⟨s, hs, List.mem_filterMap.mpr ⟨x, List.mem_reverse.mpr hxs, ?_⟩⟩
  simp [hd, hl]

/-- The events of a node from index `k` on, each in the state its
predecessors leave: a binding that may hold release work after their
accesses is live after them, released by them, bound or passed by them, or
`Q` held before them. -/
private theorem walk {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {val : Valuation} {s : Store}
    {act : ActId} {dests : List Place} (hpass : passedRefsOutside s act = true)
    (hb : prog[fn]? = some c.body) (htemp : ∀ i, c.body.decl? (tempName "arg" i) = none) (x : String) :
    ∀ (evs : List (Ev Ty)) (k : Nat) (a : AState Ty) (as : List Access) (b : Bool) (Q : Prop),
      RInv c a → (∀ e ∈ evs, EvOk c prog fn e) → (∀ e ∈ evs.dropLast, e.endsStep = false) →
      (∀ pre e post, evs = pre ++ e :: post →
        (evStep c (pre.foldl (fun u e => (evStep c u e).1) a) e).2 = []) →
      temporariesTyped c a evs = true →
      (∀ sa ∈ nodeAccessesFrom kw c k a evs, ∀ l ∈ sa.locs, l.known.hasDeref = false) →
      (∃ bf, accessesMatch c.tc val s bf act dests as (nodeAccessesFrom kw c k a evs) = true) →
      as.foldl (track (.binding act x)) b = true → (b = true → x ∈ a.live ∨ Q) →
      x ∈ (evs.foldl (fun u e => (evStep c u e).1) a).live ∨ Owed (nodeReleasesFrom c k a evs).1 x ∨ Q ∨
        x ∈ evs.flatMap handsOff ∨ ArgTemp c.body x := by
  intro evs
  induction evs with
  | nil =>
    intro k a as b Q _ _ _ _ _ _ ⟨_, hm⟩ ht hb0
    cases as with
    | nil =>
      rcases hb0 ht with h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
    | cons => simp [nodeAccessesFrom, accessesMatch] at hm
  | cons e es ih =>
    intro k a as b Q hinv hok hmid hclean htt hnd ⟨_, hm⟩ ht hb0
    have hoke := hok e List.mem_cons_self
    have hcl : (evStep c a e).2 = [] := hclean [] e es rfl
    have htt2 : e.temporariesTyped c a = true ∧ temporariesTyped c (evStep c a e).1 es = true := by
      simpa only [temporariesTyped, Bool.and_eq_true] using htt
    simp only [nodeAccessesFrom] at hm hnd
    obtain ⟨left, right, rfl, hl, hr⟩ := split_match hm
    rw [List.foldl_append] at ht
    have hndl : ∀ sa ∈ evAccesses kw c a k e, ∀ l ∈ sa.locs, l.known.hasDeref = false :=
      fun sa h => hnd sa (List.mem_append_left _ h)
    have hndr : ∀ sa ∈ nodeAccessesFrom kw c (k + 1) (evStep c a e).1 es, ∀ l ∈ sa.locs,
        l.known.hasDeref = false :=
      fun sa h => hnd sa (List.mem_append_right _ h)
    by_cases hse : ∃ sc, e = .scopeExit sc
    · obtain ⟨sc, rfl⟩ := hse
      cases es with
      | cons e' es' =>
        exfalso
        have h := hmid (.scopeExit sc) List.mem_cons_self
        simp [Ev.endsStep] at h
      | nil =>
        have hl0 : left = [] := by
          cases left with
          | nil => rfl
          | cons => simp [evAccesses, accessesMatch] at hl
        have hr0 : right = [] := by
          cases right with
          | nil => rfl
          | cons => simp [nodeAccessesFrom, accessesMatch] at hr
        subst hl0 hr0
        rcases hb0 ht with hx | hq
        · by_cases hn : x ∈ sc.flatten
          · obtain ⟨t, hd⟩ := own_decl (hinv.own x hx)
            exact .inr (.inl ⟨t, List.mem_map.mpr ⟨(x, t), edge_mem hd hx hn, rfl⟩⟩)
          · exact .inl (List.mem_filter.mpr ⟨hx, by simp [hn]⟩)
        · exact .inr (.inr (.inl hq))
    · have hns : ∀ sc, e ≠ .scopeExit sc := fun sc he => hse ⟨sc, he⟩
      have hmid' : ∀ e' ∈ es.dropLast, e'.endsStep = false := by
        intro e' he'
        apply hmid
        cases es with
        | nil => simp at he'
        | cons e2 es2 => exact List.mem_cons_of_mem _ he'
      have hclean' : ∀ pre e' post, es = pre ++ e' :: post →
          (evStep c (pre.foldl (fun u e => (evStep c u e).1) (evStep c a e).1) e').2 = [] := by
        intro pre e' post he
        exact hclean (e :: pre) e' post (by rw [he]; rfl)
      have hrec := ih (k + 1) (evStep c a e).1 right (left.foldl (track (.binding act x)) b)
        (Owed (evTempReleases c a k e) x ∨ Q ∨ x ∈ handsOff e ∨ ArgTemp c.body x)
        (hinv.event hoke) (fun e' h => hok e' (List.mem_cons_of_mem _ h)) hmid' hclean' htt2.2 hndr hr ht
        (fun hb' => by
          rcases event_step hpass hb htemp hinv hoke hns hcl htt2.1 hndl hl hb' hb0 with h | h
          · exact .inl h
          · exact .inr h)
      rw [rels_cons c k a e es hns]
      rcases hrec with h | ⟨t, ht'⟩ | (⟨t, ht'⟩ | hq | hbr | harg) | hbr | harg
      · exact .inl h
      · exact .inr (.inl ⟨t, List.mem_append_right _ ht'⟩)
      · exact .inr (.inl ⟨t, List.mem_append_left _ ht'⟩)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl (List.mem_flatMap.mpr ⟨e, List.mem_cons_self, hbr⟩))))
      · exact .inr (.inr (.inr (.inr harg)))
      · obtain ⟨e', he', hx'⟩ := List.mem_flatMap.mp hbr
        exact .inr (.inr (.inr (.inl (List.mem_flatMap.mpr ⟨e', List.mem_cons_of_mem _ he', hx'⟩))))
      · exact .inr (.inr (.inr (.inr harg)))

omit [DecidableEq Ty] in
private theorem dropLast_mem {α : Type} {x : α} : ∀ (l : List α), x ∈ l.dropLast → x ∈ l := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a l ih =>
    intro h
    cases l with
    | nil => simp at h
    | cons b l =>
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

omit [DecidableEq Ty] in
private theorem dropLast_prefix {α : Type} {x : α} (post : List α) :
    ∀ (pre : List α), x ∈ pre.dropLast → x ∈ (pre ++ post).dropLast := by
  intro pre
  induction pre with
  | nil => intro h; simp at h
  | cons a pre ih =>
    intro h
    cases pre with
    | nil => simp at h
    | cons b pre' =>
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem tt_prefix (c : Ctx Ty) (post : List (Ev Ty)) : ∀ (pre : List (Ev Ty)) (a : AState Ty),
    temporariesTyped c a (pre ++ post) = true → temporariesTyped c a pre = true := by
  intro pre
  induction pre with
  | nil => intro _ _; rfl
  | cons e pre ih =>
    intro a h
    simp only [List.cons_append, temporariesTyped, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩

/-- The facts of a node and its step that the walk over its events reads. -/
private structure Facts (c : Ctx Ty) (prog : OwnProgram Ty) (fn : Nat) (val : Valuation) (s : Store)
    (act : ActId) (dests : List Place) (evs : List (Ev Ty)) (a : AState Ty) (as : List Access) : Prop where
  pass : passedRefsOutside s act = true
  body : prog[fn]? = some c.body
  temps : ∀ i, c.body.decl? (tempName "arg" i) = none
  inv : RInv c a
  ok : ∀ e ∈ evs, EvOk c prog fn e
  mid : ∀ e ∈ evs.dropLast, e.endsStep = false
  clean : ∀ pre e post, evs = pre ++ e :: post →
    (evStep c (pre.foldl (fun u e => (evStep c u e).1) a) e).2 = []
  tt : temporariesTyped c a evs = true
  plain : ∀ sa ∈ nodeAccessesFrom (keyWidths val) c 0 a evs, ∀ l ∈ sa.locs, l.known.hasDeref = false
  matched : ∃ bf, accessesMatch c.tc val s bf act dests as (nodeAccessesFrom (keyWidths val) c 0 a evs) = true

/-- The walk over the events before ones that write nothing. -/
private theorem walk_prefix {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {val : Valuation} {s : Store}
    {act : ActId} {dests : List Place} {evs : List (Ev Ty)} {a : AState Ty} {as : List Access}
    (F : Facts c prog fn val s act dests evs a as) (x : String) {pre post : List (Ev Ty)}
    (hsplit : evs = pre ++ post)
    (hpost : NoWrites (nodeAccessesFrom (keyWidths val) c (0 + pre.length) (pre.foldl (fun u e => (evStep c u e).1) a) post))
    {b : Bool} {Q : Prop} (ht : as.foldl (track (.binding act x)) b = true)
    (hb0 : b = true → x ∈ a.live ∨ Q) :
    x ∈ (pre.foldl (fun u e => (evStep c u e).1) a).live ∨ Owed (nodeReleasesFrom c 0 a pre).1 x ∨ Q ∨
      x ∈ pre.flatMap handsOff ∨ ArgTemp c.body x := by
  subst hsplit
  obtain ⟨bf, hm⟩ := F.matched
  have hnd := F.plain
  rw [node_append] at hm hnd
  obtain ⟨left, right, rfl, hl, _, hr⟩ := split_match hm
  rw [List.foldl_append] at ht
  have hlt := (noWrites_fold hr hpost (.binding act x) ⟨.binding act x, []⟩ _).1 ht
  exact walk F.pass F.body F.temps x pre 0 a left b Q F.inv
    (fun e he => F.ok e (List.mem_append_left _ he))
    (fun e he => F.mid e (dropLast_prefix post pre he))
    (fun p1 e p2 he => F.clean p1 e (p2 ++ post) (by rw [he]; simp))
    (tt_prefix c post pre a F.tt) (fun sa h => hnd sa (List.mem_append_left _ h)) ⟨bf, hl⟩ hlt hb0

omit [DecidableEq Ty] in
/-- An event whose control consumes a binding's handle ends its step. -/
private theorem closes_ends {e : Ev Ty} {x : String} (h : x ∈ e.closes) : e.endsStep = true := by
  cases e <;> first | rfl | simp [Ev.closes] at h

/-- A destination dead before a node's last event, which writes nothing,
holds no release work after the step. -/
private theorem dead_quiet {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {val : Valuation} {s : Store}
    {act : ActId} {dests : List Place} {evs : List (Ev Ty)} {a : AState Ty} {as : List Access}
    (F : Facts c prog fn val s act dests evs a as) {store : Store}
    (hfold : ∀ x, work store (.binding act x) = true →
      as.foldl (track (.binding act x)) (work s (.binding act x)) = true)
    (hseed : ∀ x, work s (.binding act x) = true → x ∈ a.live ∨ ArgTemp c.body x)
    (hrels : (nodeReleasesFrom c 0 a evs).1 = [])
    (hbound : ∀ x ∈ evs.flatMap refWrites, ∀ v, store.root? (.binding act x) = some (.owned v) → False)
    {e : Ev Ty} (he : evs = evs.dropLast ++ [e]) (hse : ∀ sc, e ≠ .scopeExit sc)
    (hquiet : NoWrites (nodeAccessesFrom (keyWidths val) c (0 + evs.dropLast.length)
      (evs.dropLast.foldl (fun u e => (evStep c u e).1) a) [e]))
    {y : String} (hy : c.body.isOwn y = true)
    (hdead : y ∉ (evs.dropLast.foldl (fun u e => (evStep c u e).1) a).live)
    {v : Owned} (hv : store.root? (.binding act y) = some (.owned v)) : v.releaseWork = false := by
  cases hw : v.releaseWork with
  | false => rfl
  | true =>
    exfalso
    have hwork : work store (.binding act y) = true := by simp [work, hv, Held.releaseWork, hw]
    rcases walk_prefix F y he hquiet (hfold y hwork) (hseed y) with h | ⟨t, ht⟩ | h | h | h
    · exact hdead h
    · have hpre : ∀ e' ∈ evs.dropLast, ∀ sc, e' ≠ .scopeExit sc := by
        intro e' he' sc hsc
        have h2 := F.mid e' he'
        rw [hsc] at h2
        simp [Ev.endsStep] at h2
      have hm := rels_snoc c evs.dropLast 0 a e hse hpre _ ht
      rw [← he, hrels] at hm
      simp at hm
    · simp [Body.isOwn, h.1] at hy
    · obtain ⟨e', he', hy'⟩ := List.mem_flatMap.mp h
      have hy' := (List.mem_append.mp hy').resolve_right fun closed => by
        have ends := F.mid e' he'
        rw [closes_ends closed] at ends
        cases ends
      exact hbound y (List.mem_flatMap.mpr ⟨e', dropLast_mem _ he', hy'⟩) v hv
    · simp [Body.isOwn, h.1] at hy

private theorem call_quiet (c : Ctx Ty) (n : Nat) (B : AState Ty) (f : Nat) (args : List (Arg Ty))
    (ws : List (RPlace Ty)) (d : List String) :
    NoWrites (nodeAccessesFrom kw c n B [.call f args ws d false]) := by
  intro z hz
  simp only [nodeAccessesFrom, List.append_nil] at hz
  rcases List.mem_append.mp hz with h | h
  · exact noWrites_args c B args z h
  · simp at h

private theorem share_quiet (c : Ctx Ty) (n : Nat) (B : AState Ty) (x : String) (src : Src Ty) (t : Ty) :
    NoWrites (nodeAccessesFrom kw c n B [.share x src t]) := by
  intro z hz
  simp only [nodeAccessesFrom, List.append_nil] at hz
  exact noWrites_flatMap.mpr (fun l _ => noWrites_leaf c B l) z hz

/-- An event whose control writes its result to binding `y` after the row
[EXEC-2, WAIT-3, OP-12]: a call that is no self-tail call, an object's
creation, a further handle, a join of one strand, or an input. -/
def ResultEv (e : Ev Ty) (y : String) : Prop :=
  (∃ f args ws ds, e = .call f args ws ds false ∧ y ∈ ds) ∨ (∃ src t, e = .share y src t) ∨
    (∃ g, e = .handle y g) ∨ e = .joinOne y ∨ ∃ t, e = .input y t

/-- Such an event's own accesses write nothing. -/
private theorem result_quiet (c : Ctx Ty) (n : Nat) (B : AState Ty) {e : Ev Ty} {y : String}
    (he : ResultEv e y) : NoWrites (nodeAccessesFrom kw c n B [e]) := by
  rcases he with ⟨f, args, ws, ds, rfl, _⟩ | ⟨src, t, rfl⟩ | ⟨g, rfl⟩ | rfl | ⟨t, rfl⟩
  · exact call_quiet c n B f args ws ds
  · exact share_quiet c n B y src t
  · intro z hz
    simp only [nodeAccessesFrom, evAccesses, List.append_nil] at hz
    rcases List.mem_append.mp hz with h | h
    · exact noWrites_resolve c B g z h
    · obtain rfl := List.mem_singleton.mp h
      simp
  · intro z hz
    simp [nodeAccessesFrom, evAccesses] at hz
  · intro z hz
    simp [nodeAccessesFrom, evAccesses] at hz

omit [DecidableEq Ty] in
/-- Such an event writes its binding whole with a value. -/
private theorem result_writes {e : Ev Ty} {y : String} (he : ResultEv e y) : y ∈ e.valueWrites := by
  rcases he with ⟨f, args, ws, ds, rfl, hy⟩ | ⟨src, t, rfl⟩ | ⟨g, rfl⟩ | rfl | ⟨t, rfl⟩
  · exact hy
  all_goals simp [Ev.valueWrites]

omit [DecidableEq Ty] in
private theorem result_not_exit {e : Ev Ty} {y : String} (he : ResultEv e y) : ∀ sc, e ≠ .scopeExit sc := by
  intro sc h
  subst h
  rcases he with ⟨f, args, ws, ds, h, _⟩ | ⟨src, t, h⟩ | ⟨g, h⟩ | h | ⟨t, h⟩ <;> cases h

end

/-! ## The control a step ends with -/

section
variable [DecidableEq Ty]

private theorem split_last {α : Type} {e : α} (xs : List α) (h : xs.getLast? = some e) :
    xs = xs.dropLast ++ [e] := by
  induction xs with
  | nil => cases h
  | cons a l ih =>
    cases l with
    | nil => cases h; rfl
    | cons b l => exact congrArg (List.cons a) (ih h)

private theorem pass_after (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :
    (passEvents c a es).1 = es.foldl (fun u e => (evStep c u e).1) a :=
  Joins.passEvents_fst c a es

/-- `ok` at an event of a reached node, in the state its predecessors leave. -/
theorem evs_check {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    (ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool) (hg : programEvsAll tc pr prog ok = true)
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (hi : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a))
    {pre post : List (Ev Ty)} {e : Ev Ty} (h : node.evs = pre ++ e :: post) :
    ok fn b (ctxAt tc (pr fn) b j) (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a) e =
      true := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨lj, _⟩ := List.getElem?_eq_some_iff.mp hj
  unfold programEvsAll at hg
  have hf := List.all_eq_true.mp hg fn (List.mem_range.mpr lt)
  simp only [hb] at hf
  have hn := List.all_eq_true.mp hf j (List.mem_range.mpr lj)
  simp only [hi, hj, Option.bind_some, id, h] at hn
  let c := ctxAt tc (pr fn) b j
  let step := fun (acc : Bool × AState Ty) (d : Ev Ty) =>
    (acc.1 && ok fn b c acc.2 d, (evStep c acc.2 d).1)
  have state (es : List (Ev Ty)) (z : Bool × AState Ty) :
      (es.foldl step z).2 = es.foldl (fun s e => (evStep c s e).1) z.2 := by
    induction es generalizing z with
    | nil => rfl
    | cons d ds ih => exact ih (step z d)
  have kept (es : List (Ev Ty)) (z : Bool × AState Ty) :
      (es.foldl step z).1 = true → z.1 = true := by
    induction es generalizing z with
    | nil => exact id
    | cons d ds ih => exact fun ht => (Bool.and_eq_true_iff.mp (ih (step z d) ht)).1
  change ((pre ++ e :: post).foldl step (true, a)).1 = true at hn
  rw [List.foldl_append, List.foldl_cons] at hn
  have ht := (Bool.and_eq_true_iff.mp (kept post _ hn)).2
  change ok fn b c (pre.foldl step (true, a)).2 e = true at ht
  rw [state] at ht
  exact ht

omit [DecidableEq Ty] in
private theorem releases_mem {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId} :
    ∀ (ls : List (Loc Ty × Ty)) (rs : List (Place × (Owned → List ObjId))),
      releasesMatch tc val st act ls rs = true → ∀ l t, (l, t) ∈ ls →
        ∃ qw ∈ rs, concretizesB tc val st act l qw.1 = true
  | [], _, _, _, _, hl => by simp at hl
  | _ :: _, [], h, _, _, _ => by simp [releasesMatch] at h
  | (l', t') :: ls, (q, w) :: rs, h, l, t, hl => by
    simp only [releasesMatch, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hl with he | hl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨(q, w), List.mem_cons_self, h.1.1⟩
    · obtain ⟨qw, hqw, hc⟩ := releases_mem ls rs h.2 l t hl
      exact ⟨qw, List.mem_cons_of_mem _ hqw, hc⟩

/-- A step's control owes the node's releases only at a scope exit. -/
private theorem rels_empty {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    (hne : ∀ es rs n, ctl ≠ .scopeExit es rs n) : (nodeReleases c st0 evs).1 = [] := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 evs = pair at hc ⊢
  obtain ⟨rels, ends⟩ := pair
  cases rels with
  | nil => rfl
  | cons r rest =>
    exfalso
    cases ctl
    case scopeExit es rs n => exact hne es rs n rfl
    all_goals (try cases ‹ObjKind›)
    all_goals simp at hc

/-- A release the node owes is one the step's control leaves to the strand. -/
private theorem released_of_owed {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) {l : Loc Ty} {t : Ty}
    (hl : (l, t) ∈ (nodeReleases c st0 evs).1) :
    ∃ q ∈ ctl.releasedPlaces, concretizesB c.tc val store act l q = true := by
  cases ctl
  case scopeExit es rs n =>
    unfold controlMatches at hc
    generalize nodeReleases c st0 evs = pair at hc hl
    obtain ⟨rels, ends⟩ := pair
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨-, hr, -⟩, -⟩ := hc
    obtain ⟨qw, hqw, hcq⟩ := releases_mem rels rs hr l t hl
    exact ⟨qw.1, by simp only [Control.releasedPlaces]; exact List.mem_map.mpr ⟨qw, hqw, rfl⟩, hcq⟩
  all_goals
    rw [rels_empty hc (by intro _ _ _ h; cases h)] at hl
    simp at hl

/-- The event a pending destination comes from: the binding a call's,
a creation's, a further handle's or a join's result goes to, or the one
place the target of an update selects. -/
theorem pending_shape {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) {q : Place}
    (hq : q ∈ ctl.pendingDest) :
    (∃ e y, evs.getLast? = some e ∧ ResultEv e y ∧ q = Place.binding act y) ∨
    (∃ p f args ws, evs.getLast? = some (.update p f args ws) ∧ ctl.pendingDest = [q] ∧
      (resolve (stateBeforeLast c st0 evs) p).any (fun l =>
        concretizesB c.tc val store act l q && l.stored c.tc val store act q) = true) := by
  cases ctl
  case input dest n =>
    simp only [Control.pendingDest, List.mem_singleton] at hq
    obtain ⟨x, t, hl, eq, _⟩ := controlMatches_input hc
    exact .inl ⟨_, x, hl, .inr (.inr (.inr (.inr ⟨t, rfl⟩))), hq.trans eq⟩
  case host name args waits dest writes n =>
    simp only [Control.pendingDest, List.mem_singleton] at hq ⊢
    obtain ⟨_, last⟩ := controlMatches_host hc
    rcases last with ⟨g, actual, ws, x, hl, _, eq⟩ | ⟨p, g, actual, ws, hl, _, target⟩
    · exact .inl ⟨_, x, hl, .inl ⟨g, actual, ws, [x], rfl, List.mem_singleton_self x⟩, hq.trans eq⟩
    · exact .inr ⟨p, g, actual, ws, hl, by rw [hq], by rw [hq]; exact target⟩
  case endExecution name args status dest =>
    obtain ⟨g, actual, ws, d, hl, _, eq⟩ := controlMatches_end hc
    have hq : q ∈ dest.toList := hq
    rw [eq] at hq
    obtain ⟨x, hx, same⟩ := List.mem_map.mp hq
    exact .inl ⟨_, x, hl, .inl ⟨g, actual, ws, d, rfl, hx⟩, same.symm⟩
  all_goals
    unfold controlMatches at hc
    generalize nodeReleases c st0 evs = pair at hc
    obtain ⟨rels, ends⟩ := pair
  case call entry args dests resume =>
    simp only [Control.pendingDest] at hq ⊢
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i g actual ws d hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.2] at hq
      obtain ⟨y, hy, same⟩ := List.mem_map.mp hq
      exact .inl ⟨_, y, hl, .inl ⟨g, actual, ws, d, rfl, hy⟩, same.symm⟩
    · rename_i p g actual ws hl
      simp only [Bool.and_eq_true] at h
      obtain ⟨-, hm⟩ := h
      cases dests with
      | nil => simp at hq
      | cons q' rest =>
        cases rest with
        | cons => simp at hm
        | nil =>
          obtain rfl := List.mem_singleton.mp hq
          exact .inr ⟨p, g, actual, ws, hl, rfl, hm⟩
    · contradiction
  case create k w v dest n =>
    simp only [Control.pendingDest, List.mem_singleton] at hq
    subst hq
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i x src t hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inl ⟨_, x, hl, .inr (.inl ⟨src, t, rfl⟩), h.1.2⟩
    · contradiction
  case share o dest n =>
    simp only [Control.pendingDest, List.mem_singleton] at hq
    subst hq
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i x g hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inl ⟨_, x, hl, .inr (.inr (.inl ⟨g, rfl⟩)), h.1.1⟩
    · contradiction
  case joinOne dest n =>
    simp only [Control.pendingDest, List.mem_singleton] at hq
    subst hq
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i x hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inl ⟨_, x, hl, .inr (.inr (.inr (.inl rfl))), h.1⟩
    · contradiction
  all_goals simp [Control.pendingDest] at hq

/-- An atomic statement's begin, a node's last event, leaves its binding a
reference to the object's state [SHARE-2]. -/
theorem atomic_held {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) {x : String} {h : RPlace Ty}
    {g : List (RPlace Ty)} (hl : evs.getLast? = some (.atomicBegin x h g)) :
    ∃ o, store.root? (.binding act x) = some (.ref ⟨.state o, []⟩) := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  cases ctl
  case atomicBegin o _ n =>
    simp only [hl, Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨_, hc.2.1.1⟩
  case create k w v dest n =>
    cases k <;> simp [hl] at hc
  all_goals simp [hl, Ev.goesOn, Ev.endsStep] at hc

/-- A close, a node's last event, leaves its handle to the step's control
[EXEC-2]. -/
theorem closed_released {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) {x y : String}
    (hl : evs.getLast? = some (.close x y)) : Place.binding act y ∈ ctl.releasedPlaces := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  cases ctl
  case close handle dest n =>
    simp only [hl, Bool.and_eq_true, beq_iff_eq] at hc
    exact List.mem_singleton.mpr hc.2.1.1.symm
  case create k w v dest n =>
    cases k <;> simp [hl] at hc
  all_goals simp [hl, Ev.goesOn, Ev.endsStep] at hc

private theorem captureEvent_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (e : Ev Ty) :
    (captureEvent c val act before s e).rev.map RefCapture.name =
      e.boundRefs.reverse ++ s.rev.map RefCapture.name := by
  simp [captureEvent, List.map_reverse, List.map_map, Function.comp_def]

private theorem captureFold_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (evs : List (Ev Ty)) :
    ((evs.foldl (captureEvent c val act before) s).rev.map RefCapture.name).reverse =
      (s.rev.map RefCapture.name).reverse ++ evs.flatMap Ev.boundRefs := by
  induction evs generalizing s with
  | nil => simp
  | cons e evs ih =>
    rw [List.foldl_cons, ih, captureEvent_names]
    simp [List.reverse_append, List.append_assoc]

/-- The node's captures are its events' reference bindings, in order. -/
private theorem nodeCaptures_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (a : AState Ty) (evs : List (Ev Ty)) :
    (nodeCaptures c val act before a evs).map RefCapture.name = evs.flatMap Ev.boundRefs := by
  simpa [nodeCaptures, capturesThrough, List.map_reverse] using
    captureFold_names c val act before ⟨a, 0, 0, []⟩ evs

omit [DecidableEq Ty] in
/-- Every capture's binding holds a reference after the step: the last
capture of each name holds its selection there. -/
private theorem captures_held {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {store : Store} (bs : List (RefCapture Ty)) (h : boundRefsHeld tc val st act store bs = true) :
    ∀ b ∈ bs, ∀ v, store.root? (.binding act b.name) ≠ some (.owned v) := by
  induction bs with
  | nil => intro b hb; simp at hb
  | cons b bs ih =>
    simp only [boundRefsHeld, Bool.and_eq_true] at h
    obtain ⟨hhead, hrest⟩ := h
    intro b' hb' v
    rcases List.mem_cons.mp hb' with he | hb'
    · rw [he]
      cases hf : b.formed with
      | none => simp [hf] at hhead
      | some fm =>
        obtain ⟨now, sel, reads⟩ := fm
        simp only [hf, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hhead
        rcases hhead with ⟨b2, hb2, hn⟩ | hs
        · rw [← hn]
          exact ih hrest b2 hb2 v
        · intro hv
          rw [hv] at hs
          simp [Held.selects] at hs
    · exact ih hrest b' hb' v

omit [DecidableEq Ty] in
private theorem last_of_mem {α : Type} {e : α} {l : List α} (he : e ∈ l) :
    e ∈ l.dropLast ∨ l.getLast? = some e := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    cases l with
    | nil =>
      right
      simp only [List.mem_singleton] at he
      subst he
      rfl
    | cons b l =>
      rcases List.mem_cons.mp he with rfl | he
      · exact .inl List.mem_cons_self
      · rcases ih he with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h

/-- A binding a node writes a reference to holds a reference after the step:
a reference variable it binds (`boundRefsHeld`), or the binding of an atomic
statement it begins, its last event (`controlMatches`). -/
private theorem refs_quiet {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st : Store} {act : ActId}
    {before : Nat → Option Store} {st0 : AState Ty} {evs : List (Ev Ty)} {store : Store} {ctl : Control P}
    (hbr : boundRefsHeld c.tc val st act store (nodeCaptures c val act before st0 evs) = true)
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    (hmid : ∀ e ∈ evs.dropLast, e.endsStep = false) :
    ∀ x ∈ evs.flatMap refWrites, ∀ v, store.root? (.binding act x) = some (.owned v) → False := by
  intro x hx v hv
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
  rcases List.mem_append.mp hxe with hb | ha
  · have hn : x ∈ (nodeCaptures c val act before st0 evs).map RefCapture.name := by
      rw [nodeCaptures_names]
      exact List.mem_flatMap.mpr ⟨e, he, hb⟩
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hn
    exact captures_held _ hbr b hb' v hv
  · cases e
    case atomicBegin y h g =>
      obtain rfl := List.mem_singleton.mp ha
      rcases last_of_mem he with hd | hl
      · have := hmid _ hd
        simp [Ev.endsStep] at this
      · obtain ⟨q, hq⟩ := atomic_held hc hl
        rw [hq] at hv
        cases hv
    all_goals simp at ha

/-- A pending destination that was live before the node's last event, of a
call, a creation, a further handle or a join, has a primitive declared type. -/
theorem land_live {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    (hg : resultsLandDead tc pr prog = true) {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (hb : prog[fn]? = some b) (hj : b.nodes[j]? = some node)
    (hi : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a))
    {pre : List (Ev Ty)} {e : Ev Ty} {y : String} (h : node.evs = pre ++ [e]) (he : ResultEv e y)
    (hlive : y ∈ (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a).live) :
    ∃ t m, b.decl? y = some (t, m) ∧ tc.primitive t = true := by
  unfold resultsLandDead at hg
  have hck := evs_check _ hg hb hj hi h
  have hc : (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) a).live.contains y = true :=
    List.contains_iff_mem.mpr hlive
  rcases he with ⟨f, args, ws, ds, rfl, hy⟩ | ⟨src, t, rfl⟩ | ⟨g, rfl⟩ | rfl | ⟨_, rfl⟩
  · have one := List.all_eq_true.mp hck y hy
    simp only [hc, Bool.not_true, Bool.false_or] at one
    cases hd : b.decl? y with
    | none => simp [hd] at one
    | some dm =>
      obtain ⟨t', m⟩ := dm
      simp only [hd] at one
      exact ⟨t', m, rfl, one⟩
  all_goals
    simp only [hc, Bool.not_true, Bool.false_or] at hck
    cases hd : b.decl? y with
    | none => simp [hd] at hck
    | some dm =>
      obtain ⟨t', m⟩ := dm
      simp only [hd] at hck
      exact ⟨t', m, rfl, hck⟩

/-- What a live destination of a call, a creation, a further handle or a join
holds after the step fits its declared type. -/
private theorem fit_live {c : Ctx Ty} {store : Store} {st : AState Ty} {es : List (Ev Ty)}
    {dests : List Place} (h : pendingFit c store st es dests = true) {e : Ev Ty} {y : String} {act : ActId}
    (hl : es.getLast? = some e) (he : ResultEv e y)
    (hds : ∀ f args ws ds, e = .call f args ws ds false → dests = ds.map (Place.binding act))
    (hlive : y ∈ (stateBeforeLast c st es).live) {t : Ty} {m : BindMode}
    (hd : c.body.decl? y = some (t, m)) (hp : c.tc.primitive t = true) (hq : Place.binding act y ∈ dests)
    {v : Owned} (hv : store.get? (Place.binding act y) = some (.owned v)) : fitsTy c.tc t v = true := by
  unfold pendingFit at h
  have hc : (stateBeforeLast c st es).live.contains y = true := List.contains_iff_mem.mpr hlive
  rcases he with ⟨f, args, ws, ds, rfl, hy⟩ | ⟨src, t', rfl⟩ | ⟨g, rfl⟩ | rfl | ⟨_, rfl⟩
  · rw [hds f args ws ds rfl] at h
    simp only [hl] at h
    have one := List.all_eq_true.mp h (y, Place.binding act y) (mem_zip_map (Place.binding act) hy)
    simp only [hc, Bool.not_true, Bool.false_or, hd, Option.any, hp, List.all_cons, List.all_nil, Bool.and_true, hv]
      at one
    exact one
  all_goals
    simp only [hl, hc, Bool.not_true, Bool.false_or, hd, Option.any, hp, List.all_eq_true] at h
    have h2 := h _ hq
    simp only [hv] at h2
    exact h2

/-- What a copied update target holds after the step fits its type and owns
nothing. -/
private theorem fit_update {c : Ctx Ty} {store : Store} {st : AState Ty} {es : List (Ev Ty)} {q : Place}
    (h : pendingFit c store st es [q] = true) {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)}
    {ws : List (RPlace Ty)} (hl : es.getLast? = some (.update p f args ws))
    (htc : targetConsumed c p = false) {t : Ty} (hpt : c.body.placeTy c.tc p = some t)
    (hp : c.tc.copy t = true) {v : Owned} (hv : store.get? q = some (.owned v)) :
    fitsTy c.tc t v = true ∧ v.releaseWork = false := by
  unfold pendingFit at h
  simp only [hl, htc, Bool.false_or, hpt, Option.any, copyOwnsNothing, hp, Bool.not_true, List.all_cons,
    List.all_nil, Bool.and_true, hv, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

end

/-! ## The step's facts -/

section
variable [DecidableEq Ty]

private theorem reserved_name (kind : String) (i : Nat) : machineName (tempName kind i) = true := by
  have h (x : String) : ("$" ++ x).startsWith "$" = true := by
    rw [String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  change machineName ("$" ++ kind ++ toString i) = true
  rw [String.append_assoc]
  simp [machineName, h]

omit [DecidableEq Ty] in
/-- A body declares no argument temporary: its names are not machine names. -/
private theorem arg_undeclared {prog : OwnProgram Ty} {b : Body Ty} (hn : namesFormed prog = true)
    (hb : b ∈ prog) (i : Nat) : b.decl? (tempName "arg" i) = none := by
  cases h : (b.params ++ b.locals).find? (·.1 == tempName "arg" i) with
  | none => simp [Body.decl?, h]
  | some p =>
    exfalso
    have he : p.1 = tempName "arg" i := by simpa using List.find?_some h
    have hm : tempName "arg" i ∈ (b.params ++ b.locals).map Prod.fst :=
      List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some h, he⟩
    have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b hb)).2
    have hx := List.all_eq_true.mp hall _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hm))))
    have hx' : (!machineName (tempName "arg" i)) = true := hx
    rw [reserved_name] at hx'
    simp at hx'

omit [DecidableEq Ty] in
/-- What the frame's agreement on entry to the node says of a root that holds
release work. -/
theorem seed_cases {store : Store} {b : Body Ty} {act : ActId} {a : AState Ty}
    {holes releasing : List Place} {x : String} {h : Held}
    (hl : ownersLive store b act holes releasing a = true)
    (hx : store.root? (.binding act x) = some h) (hw : h.releaseWork = true) :
    (∃ t, b.decl? x = some (t, .own) ∧ x ∈ a.live) ∨ ArgTemp b x ∨
      ∃ q ∈ releasing, q.root = .binding act x := by
  have hm : Root.binding act x ∈ store.activationRoots act :=
    List.mem_filterMap.mpr ⟨(_, _), ov_root?_mem hx, by simp⟩
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).1 _ hm
  simp only [hx, hw, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hr
  rcases hr with (hl | ht) | hq
  · left
    cases hd : b.decl? x with
    | none => simp [hd] at hl
    | some p =>
      obtain ⟨t, mode⟩ := p
      cases mode <;> simp [hd] at hl
      exact ⟨t, rfl, hl⟩
  · exact .inr (.inl ⟨Option.isNone_iff_eq_none.mp ht.1, ht.2⟩)
  · exact .inr (.inr hq)

omit [DecidableEq Ty] in
/-- `ownersLive` from what each root and each pending destination holds. -/
theorem owners_of {store : Store} {b : Body Ty} {act : ActId} {holes releasing : List Place}
    {a : AState Ty}
    (hroot : ∀ x h, store.root? (.binding act x) = some h → h.releaseWork = true →
      (∃ t, b.decl? x = some (t, .own) ∧ x ∈ a.live) ∨ ArgTemp b x ∨
        ∃ q ∈ releasing, q.root = .binding act x)
    (hholes : ∀ q ∈ holes, ∀ x, q.root = .binding act x → ∀ h, store.get? q = some h → h.releaseWork = false) :
    ownersLive store b act holes releasing a = true := by
  unfold ownersLive
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨⟨r', h0⟩, -, hsome⟩ := List.mem_filterMap.mp hr
    cases r' with
    | binding a' x =>
      by_cases ha : a' = act
      · subst ha
        have hr' : r = .binding a' x := by simpa using hsome.symm
        subst hr'
        cases hv : store.root? (.binding a' x) with
        | none => simp
        | some h =>
          cases hw : h.releaseWork with
          | false => simp [hw]
          | true =>
            simp only [hw, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
              List.any_eq_true, List.mem_range, beq_iff_eq]
            rcases hroot x h hv hw with ⟨t, hd, hl⟩ | ⟨hd, i, hi, hx⟩ | ⟨q, hq, hqr⟩
            · exact .inl (.inl (by rw [hd]; exact List.contains_iff_mem.mpr hl))
            · exact .inl (.inr ⟨by simp [hd], i, hi, hx⟩)
            · exact .inr ⟨q, hq, hqr⟩
      · simp [ha] at hsome
    | _ => simp at hsome
  · apply List.all_eq_true.mpr
    intro q hq
    cases hqr : q.root with
    | binding a' x =>
      cases hg : store.get? q with
      | none => simp
      | some h =>
        by_cases ha : a' = act
        · subst ha
          simp [hholes q hq x hqr h hg]
        · simp [ha]
    | _ => simp

/-- The analysis's state on entry to an ordinary node, and what the program's
form says of each of the node's events. -/
theorem state_facts {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {fn j : Nat}
    {b : Body Ty} {node : Node Ty} {input : AState Ty} (hacc : accepted tc pr prog = true)
    (hform : programFormed tc pr prog = true) (htyped : callsTyped tc prog = true) (hnames : namesFormed prog = true)
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (ins : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some input)) :
    RInv (ctxAt tc (pr fn) b j) input ∧
      ∀ e ∈ node.evs, e.isTransfer = false → EvOk (ctxAt tc (pr fn) b j) prog fn e := by
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp atNode
  obtain ⟨ex, hp⟩ := Joins.final_pass hacc hform body
  have eqi := Option.some.inj (Option.some.inj ((hp.atNode hj).before.symm.trans ins))
  have hNF : LiveTargets.NodesFormed tc (pr fn) prog fn b := by
    intro k hk e he
    obtain ⟨nd, hnd⟩ : ∃ nd, b.nodes[k]? = some nd := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [hnd, Option.getD_some] at he
    have hfk := Creation.formed_at hform body (hp.atNode hk).before hnd
    have hty := callsTyped_at htyped body (List.mem_of_getElem? hnd) he
    simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at hfk
    exact ⟨hfk.1.2 e he, hfk.1.1.1.1.1.2 e he, hty.1⟩
  have htl := (LiveTargets.pass_live hp hform body hNF j hj).1
  rw [eqi] at htl
  have hf := Creation.formed_at hform body ins atNode
  simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hproj⟩, -⟩, hvals⟩, -⟩, href⟩, hlive⟩ := hf
  refine ⟨⟨htl, hlive, FirstEvent.declared_at hnames htyped body hj ins⟩, fun e he hnt => ?_⟩
  refine ⟨⟨href e he, hproj e he, (callsTyped_at htyped body (List.mem_of_getElem? atNode) he).1⟩,
    hvals e he, ?_⟩
  exact hnt

/-- The same of a node of a realized program. -/
theorem node_facts {C P : Type} [Code C P] {R : Realized C P Ty} {fn j : Nat} {b : Body Ty} {node : Node Ty}
    {input : AState Ty} (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) (state : R.stateAt fn j = some input) :
    RInv (ctxAt R.tc (R.pr fn) b j) input ∧
      ∀ e ∈ node.evs, e.isTransfer = false → EvOk (ctxAt R.tc (R.pr fn) b j) R.prog fn e :=
  state_facts real.1 real.2.1 real.2.2.2.1 real.2.2.2.2.2.2.2.2.1 body atNode (Realized.ins_of_stateAt body state)

/-- The same of a row's node. -/
theorem row_facts {C P : Type} [Code C P] (d : RowRun C P Ty) :
    RInv (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.input ∧
      ∀ e ∈ d.node.evs, EvOk (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.R.prog d.fn e :=
  have facts := node_facts d.reached.1 d.body d.atWhole d.state
  ⟨facts.1, fun e he => facts.2 e (d.mem_whole he) (Bool.eq_false_iff.mpr (List.any_eq_false.mp d.ordinary e he))⟩

/-- Only live owners, argument temporaries and places owed release hold
release work after an ordinary node's step, and its pending destination
holds none. -/
private theorem live {C P : Type} [Code C P] (d : RowDone C P Ty) :
    ownersLive d.store d.b d.f.act d.ctl.pendingDest d.ctl.releasedPlaces d.output = true := by
  -- The step's realization at the node.
  obtain ⟨fn, j, point, real⟩ := realizes_at d.reached.1 d.running
  rw [d.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have run := d.ran
  unfold Realized.result at run
  rw [run] at real
  obtain ⟨c, st0, node, hnode, acts, leaves⟩ := stepRealizes_ok real
  have ins := Realized.ins_of_stateAt d.body d.state
  obtain ⟨b', hb', hi', hn', hcq⟩ := nodeAt?_some hnode
  obtain rfl := Option.some.inj (d.body.symm.trans hb')
  obtain rfl := Option.some.inj (Option.some.inj (ins.symm.trans hi'))
  obtain rfl := Option.some.inj (d.atNode.symm.trans hn')
  have hctx : c = ctxAt d.R.tc (d.R.pr d.fn) d.b d.j := hcq
  subst hctx
  unfold stepActs at acts
  simp only [Bool.and_eq_true] at acts
  have hm := acts.1.2
  have hc := acts.2
  have facts := stepLeaves_parts leaves
  have hbr := facts.boundRefsHeld
  have hfit := facts.pendingFit
  obtain ⟨hacc, hform, _, _, _, hrows, _, _, hnames, _, _, _, _, _, law⟩ := d.reached.1
  have hland : resultsLandDead d.R.tc d.R.pr d.R.prog = true := by
    have h := hform
    simp only [programFormed, Bool.and_eq_true] at h
    exact h.1.2
  -- The frame on entry to the node.
  have hag := d.agrees
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hag
  have hseed0 := hag.1.1.2
  have hpass := hag.1.2.2.1
  -- The analysis's state on entry and on exit.
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp d.atNode
  obtain ⟨ex, hp⟩ := Joins.final_pass hacc hform d.body
  have hrec := hp.atNode hj
  have eqi := Option.some.inj (Option.some.inj (hrec.before.symm.trans ins))
  have heq : d.output =
      d.node.evs.foldl (fun u e => (evStep (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) u e).1) d.input := by
    have eqo := Option.some.inj (d.out.symm.trans (Realized.outAt_of d.body hrec.after))
    rw [eqo]
    simp only [Joins.output, eqi, d.atNode, Option.getD_some]
    exact pass_after _ _ _
  have hf := Creation.formed_at hform d.body ins d.atNode
  simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmid, -⟩, -⟩, -⟩, htt⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  -- The facts the walk over the node's events reads.
  obtain ⟨hinv, hok⟩ := row_facts d.toRowRun
  have hunder := nodeAccessesUnderRow (kw := d.widths) hnode hrows
  have F : Facts (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.R.prog d.fn (d.R.val d.m d.f) d.m.store d.f.act
      d.ctl.pendingDest d.node.evs d.input (RowEvent.accesses d.events) :=
    { pass := hpass
      body := d.body
      temps := arg_undeclared hnames (List.mem_of_getElem? d.body)
      inv := hinv
      ok := hok
      mid := fun e he => by simpa using hmid e he
      clean := fun pre e post he => event_not_rejected hacc hnode pre e post he
      tt := htt
      plain := fun sa hsa l hl =>
        plain_of_under (List.all_eq_true.mp (List.all_eq_true.mp hunder sa hsa) l hl)
      matched := ⟨_, hm⟩ }
  have hseed : ∀ x, work d.m.store (.binding d.f.act x) = true → x ∈ d.input.live ∨ ArgTemp d.b x := by
    intro x hw
    obtain ⟨h, hh, hwh⟩ : ∃ h, d.m.store.root? (.binding d.f.act x) = some h ∧ h.releaseWork = true := by
      cases hr : d.m.store.root? (.binding d.f.act x) with
      | none => simp [work, hr, Option.any] at hw
      | some h => exact ⟨h, rfl, by simpa [work, hr, Option.any] using hw⟩
    rcases seed_cases hseed0 hh hwh with ⟨t, -, hl⟩ | h | ⟨q, hq, -⟩
    · exact .inl hl
    · exact .inr h
    · simp at hq
  -- Each root that holds release work after the step.
  have hroot : ∀ x h, d.store.root? (.binding d.f.act x) = some h → h.releaseWork = true →
      (∃ t, d.b.decl? x = some (t, .own) ∧ x ∈ d.output.live) ∨ ArgTemp d.b x ∨
        ∃ q ∈ d.ctl.releasedPlaces, q.root = .binding d.f.act x := by
    intro x h hx hw
    have hwork : work d.store (.binding d.f.act x) = true := by simp [work, hx, hw, Option.any]
    rcases walk_prefix F x (pre := d.node.evs) (post := []) (List.append_nil _).symm
        (fun z hz => by simp [nodeAccessesFrom] at hz) (tracked run _ hwork) (hseed x)
      with hl | ⟨t, ht⟩ | ha | hbx | ha
    · obtain ⟨t, hd⟩ := own_decl ((hinv.events hok).own x hl)
      exact .inl ⟨t, hd, by rw [heq]; exact hl⟩
    · obtain ⟨q, hq, hcq⟩ := released_of_owed hc ht
      refine .inr (.inr ⟨q, hq, ?_⟩)
      have hqx := conc_binding hcq
      subst hqx
      rfl
    · exact .inr (.inl ha)
    · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hbx
      rcases List.mem_append.mp hxe with hbx | closed
      · cases h with
        | owned v => exact (refs_quiet hbr hc F.mid x (List.mem_flatMap.mpr ⟨e, he, hbx⟩) v hx).elim
        | ref _ => simp [Held.releaseWork] at hw
        | range _ _ => simp [Held.releaseWork] at hw
      · rcases last_of_mem he with before | last
        · have ends := F.mid e before
          rw [closes_ends closed] at ends
          cases ends
        · cases e with
          | close z y =>
            obtain rfl := List.mem_singleton.mp closed
            exact .inr (.inr ⟨_, closed_released hc last, rfl⟩)
          | _ => simp [Ev.closes] at closed
    · exact .inr (.inl ha)
  -- The pending destinations after the step.
  have hholes : ∀ q ∈ d.ctl.pendingDest, ∀ h, d.store.get? q = some h → h.releaseWork = false := by
    intro q hq h hh
    cases h with
    | ref _ => rfl
    | range _ _ => rfl
    | owned v =>
      change v.releaseWork = false
      have hrel := rels_empty hc (fun es rs n he => by rw [he] at hq; simp [Control.pendingDest] at hq)
      rcases pending_shape hc hq with ⟨e, y, hl, hre, rfl⟩ | ⟨p, f, args, ws, hl, hpd, -⟩
      · have he := split_last _ hl
        have hmem : e ∈ d.node.evs := by rw [he]; simp
        have hy : d.b.isOwn y = true := (hok _ hmem).values y (result_writes hre)
        by_cases hlv : y ∈ (d.node.evs.dropLast.foldl
            (fun s e => (evStep (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) s e).1) d.input).live
        · obtain ⟨t, m, hd, hpr⟩ := land_live hland d.body d.atNode ins he hre hlv
          exact primitive_quiet law hpr (fit_live hfit hl hre
            (fun _ _ _ _ eq => pendingDest_of_call hc (by rw [hl, eq])) hlv hd hpr hq hh)
        · exact dead_quiet F (fun z => tracked run _) hseed hrel (refs_quiet hbr hc F.mid)
            he (result_not_exit hre) (result_quiet _ _ _ hre) hy hlv hh
      · have he := split_last _ hl
        have hfit' := hfit
        rw [hpd] at hfit'
        cases htc : targetConsumed (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) p with
        | true =>
          have hm2 := hm
          rw [hpd, he] at hm2
          have hnone := vacant_run run q (update_vacant hm2 htc)
          rw [hnone] at hh
          cases hh
        | false =>
          obtain ⟨t, hpt, copied⟩ := copied_target htc
          exact (fit_update hfit' hl htc hpt copied hh).2
  exact owners_of hroot fun q hq _ _ => hholes q hq

/-- The node ends with an update of `p` at `q`, whose first argument reads the
target. Its type `t` has copy, and what `q` still holds when the row ends fits
`t` and owns nothing [OP-12, OWN-16]. -/
structure Copied {C P : Type} [Code C P] (d : RowDone C P Ty) (q : Place) (p : RPlace Ty) (t : Ty) : Prop where
  last : ∃ f args ws, d.node.evs.getLast? = some (.update p f args ws)
  pending : d.ctl.pendingDest = [q]
  read : targetConsumed (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) p = false
  type : d.b.placeTy d.R.tc p = some t
  copy : d.R.tc.copy t = true
  value : ∀ v, d.store.get? q = some (.owned v) → fitsTy d.R.tc t v = true ∧ v.releaseWork = false

/-- After an ordinary node's step, each pending destination is a binding of
the activation, holds nothing (a consuming update's target), or is the target
of a copying update (`Copied`) [OP-12]. -/
theorem dest_holds {C P : Type} [Code C P] (d : RowDone C P Ty) {q : Place}
    (hq : q ∈ d.ctl.pendingDest) :
    (∃ y, q = Place.binding d.f.act y) ∨ d.store.get? q = none ∨ ∃ p t, Copied d q p t := by
  -- The step's realization at the node, as `live` reads it.
  obtain ⟨fn, j, point, real⟩ := realizes_at d.reached.1 d.running
  rw [d.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have run := d.ran
  unfold Realized.result at run
  rw [run] at real
  obtain ⟨c, st0, node, hnode, acts, leaves⟩ := stepRealizes_ok real
  have ins := Realized.ins_of_stateAt d.body d.state
  obtain ⟨b', hb', hi', hn', hcq⟩ := nodeAt?_some hnode
  obtain rfl := Option.some.inj (d.body.symm.trans hb')
  obtain rfl := Option.some.inj (Option.some.inj (ins.symm.trans hi'))
  obtain rfl := Option.some.inj (d.atNode.symm.trans hn')
  have hctx : c = ctxAt d.R.tc (d.R.pr d.fn) d.b d.j := hcq
  subst hctx
  unfold stepActs at acts
  simp only [Bool.and_eq_true] at acts
  have hm := acts.1.2
  have hc := acts.2
  have hfit := (stepLeaves_parts leaves).pendingFit
  rcases pending_shape hc hq with ⟨e, y, -, -, rfl⟩ | ⟨p, f, args, ws, hl, hpd, -⟩
  · exact .inl ⟨y, rfl⟩
  · have he := split_last _ hl
    cases htc : targetConsumed (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) p with
    | true =>
      have hm2 := hm
      rw [hpd, he] at hm2
      exact .inr (.inl (vacant_run run q (update_vacant hm2 htc)))
    | false =>
      obtain ⟨t, hpt, copied⟩ := copied_target htc
      have hfit' := hfit
      rw [hpd] at hfit'
      exact .inr (.inr ⟨p, t, ⟨f, args, ws, hl⟩, hpd, htc, hpt, copied,
        fun v hv => fit_update hfit' hl htc hpt copied hv⟩)

end

end Kernel.RowOwners

namespace Kernel

/-- Part 4b (#1013): after an ordinary node's step, only live owners,
argument temporaries and places the step leaves to be released hold release
work in the frame, and its pending destination holds none
[OWN-17, FN-10, STOR-3, OP-12]. -/
theorem rowOwnersLive : RowOwnersLive := by
  intro C P Ty _ _ d
  exact RowOwners.live d

end Kernel
