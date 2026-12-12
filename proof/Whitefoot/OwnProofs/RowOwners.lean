import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OpProof.WindowFacts

/-!
# Release work after a row [OWN-17, STOR-3]

For one binding, track whether it can hold release work. A write anywhere
under it can introduce work, even though a claim may in fact do nothing.
Taking a part can only remove work. Taking the whole clears the binding,
including work introduced earlier in this row.
-/

namespace Kernel.RowOwners

private def EmptyParts (ps : Parts) : Prop := ps.handles = [] ∧ ps.allocations = 0

private theorem empty_agg {h t ps} :
    (Owned.agg h t ps).releaseWork = false ↔ h = false ∧ EmptyParts ps := by
  cases h <;> simp [Owned.releaseWork, Owned.handles, Owned.allocations, EmptyParts]

private theorem empty_full {v ps} :
    EmptyParts (.full v ps) ↔ v.releaseWork = false ∧ EmptyParts ps := by
  simp [EmptyParts, Parts.handles, Parts.allocations, Owned.releaseWork, and_assoc,
    and_left_comm, and_comm]

private theorem empty_get {ps : Parts} {i : Nat} {v : Owned}
    (he : EmptyParts ps) (hg : ps.get? i = some (some v)) : v.releaseWork = false := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> cases hg
    exact (empty_full.mp he).1
  | succ i ih =>
    cases ps with
    | nil => cases hg
    | vacant ps => exact ih (ps := ps) he hg
    | full _ ps => exact ih (empty_full.mp he).2 hg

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

private theorem nested {v w : Owned} {i j : Nat} {tail : Path}
    (hs : v.setAt (i :: j :: tail) none = some w) :
    ∃ h tag ps qs x y, v = .agg h tag ps ∧ w = .agg h tag qs ∧
      ps.get? i = some (some x) ∧ x.setAt (j :: tail) none = some y ∧
      ps.set? i (some y) = some qs := by
  cases v
  case agg h tag ps =>
    rw [Owned.setAt] at hs
    split at hs <;> try contradiction
    rename_i x hx
    split at hs <;> try contradiction
    rename_i y hy
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨h, tag, ps, qs, x, y, rfl, rfl, hx, hy, hq⟩
  all_goals simp [Owned.setAt] at hs

private theorem empty_remove {v w : Owned} {i : Nat} {rest : Path} (hv : v.releaseWork = false)
    (hs : v.setAt (i :: rest) none = some w) : w.releaseWork = false := by
  induction rest generalizing v w i with
  | nil =>
    obtain ⟨_, _, _, _, rfl, h, rfl⟩ := WinFacts.setAt_one hs
    obtain ⟨rfl, he⟩ := empty_agg.mp hv
    exact empty_agg.mpr ⟨rfl, empty_set (w := none) he rfl h⟩
  | cons j tail ih =>
    obtain ⟨_, _, _, _, _, y, rfl, rfl, hx, hy, h⟩ := nested hs
    obtain ⟨rfl, he⟩ := empty_agg.mp hv
    exact empty_agg.mpr ⟨rfl, empty_set (w := some y) he (ih (empty_get he hx) hy) h⟩

/-- Removing a part leaves that part vacant and cannot fill another vacancy. -/
private theorem vacant_part {v w : Owned} {i : Nat} {rest q : Path}
    (hs : v.setAt (i :: rest) none = some w) (hq : q = i :: rest ∨ v.at? q = none) :
    w.at? q = none := by
  induction rest generalizing v w i q with
  | nil =>
    obtain ⟨_, _, ps, qs, rfl, h, rfl⟩ := WinFacts.setAt_one hs
    cases q with
    | nil => simp [Owned.at?] at hq
    | cons k path =>
      by_cases hk : k = i
      · subst k
        simp [Owned.at?, WinFacts.get?_set?_self ps i none qs h]
      · have ho := hq.resolve_left (fun e => hk (List.cons.inj e).1)
        simpa only [Owned.at?, WinFacts.get?_set?_ne ps i none qs k h hk] using ho
  | cons j tail ih =>
    obtain ⟨_, _, ps, qs, x, y, rfl, rfl, hx, hy, h⟩ := nested hs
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

private theorem vacant_put {s t : Store} {p q : Place} (hp : s.put p none = some t)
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
variable {tc : TypeCells Ty} {val : Valuation} {s : Store} {act : ActId} {dest : Option Place}
  {as : List Access} {xs ys : List (SAccess Ty)}

private theorem split_match (hm : accessesMatch tc val s act dest as (xs ++ ys) = true) :
    ∃ left right, as = left ++ right ∧ accessesMatch tc val s act dest left xs = true ∧
      accessesMatch tc val s act dest right ys = true := by
  induction xs generalizing as with
  | nil => exact ⟨[], as, rfl, rfl, hm⟩
  | cons x xs ih =>
    cases as with
    | nil => contradiction
    | cons a rest =>
      simp only [List.cons_append, accessesMatch, Bool.and_eq_true] at hm
      obtain ⟨left, right, rfl, hl, hr⟩ := ih hm.2
      exact ⟨a :: left, right, rfl, Bool.and_eq_true_iff.mpr ⟨hm.1, hl⟩, hr⟩

private theorem cons_match {x : SAccess Ty}
    (hm : accessesMatch tc val s act dest as (x :: xs) = true) :
    ∃ a rest, as = a :: rest ∧ accessMatches tc val s act dest a x = true ∧
      accessesMatch tc val s act dest rest xs = true := by
  cases as with
  | nil => contradiction
  | cons a rest => exact ⟨a, rest, rfl, Bool.and_eq_true_iff.mp hm⟩

private theorem match_kind {a : Access} {x : SAccess Ty}
    (hm : accessMatches tc val s act dest a x = true) : a.kind = x.kind := by
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at hm
  exact hm.1.1.1

private def NoWrites (xs : List (SAccess Ty)) := ∀ x ∈ xs, x.kind ≠ .write

private theorem noWrites_append : NoWrites (xs ++ ys) ↔ NoWrites xs ∧ NoWrites ys := by
  simp [NoWrites, or_imp, forall_and]

private theorem noWrites_nil : NoWrites ([] : List (SAccess Ty)) := by simp [NoWrites]

private theorem noWrites_cons {x : SAccess Ty} : NoWrites (x :: xs) ↔ x.kind ≠ .write ∧ NoWrites xs := by
  simp [NoWrites]

private theorem noWrites_flatMap {α : Type} {ls : List α} {f : α → List (SAccess Ty)} :
    NoWrites (ls.flatMap f) ↔ ∀ i ∈ ls, NoWrites (f i) := by
  constructor
  · exact fun h i hi z hz => h z (List.mem_flatMap.mpr ⟨i, hi, hz⟩)
  · intro h z hz
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hz
    exact h i hi z hmem

private theorem noWrites_sym (b : Body Ty) (i : Sym) : NoWrites (symRead b i) := by
  unfold symRead
  split <;> simp [NoWrites]

attribute [local simp] noWrites_nil noWrites_cons noWrites_append noWrites_flatMap noWrites_sym

private theorem noWrites_resolve (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    NoWrites (resolveAccesses c st p) := by
  have he : ∃ d ss, writtenSteps c p = (d, ss) :=
    ⟨(writtenSteps c p).1, (writtenSteps c p).2, rfl⟩
  obtain ⟨d, ss, he⟩ := he
  simp only [resolveAccesses, he, noWrites_append, noWrites_flatMap]
  constructor
  · split <;> simp
  · intro n _
    split <;> simp [wordRead] <;> split <;> simp

attribute [local simp] noWrites_resolve

private theorem noWrites_leaf (c : Ctx Ty) (st : AState Ty) (l : Leaf Ty) :
    NoWrites (leafAccesses c st l) := by
  cases l with
  | lit => simp [leafAccesses]
  | use p mode => cases mode <;> simp [leafAccesses]

attribute [local simp] noWrites_leaf

private theorem noWrites_args (c : Ctx Ty) (st : AState Ty) (args : List (Arg Ty)) :
    NoWrites (args.flatMap fun
      | .own l => leafAccesses c st l
      | .ref p => resolveAccesses c st p) := by
  apply noWrites_flatMap.mpr
  intro a _
  cases a <;> simp

private theorem noWrites_fold (hm : accessesMatch tc val s act dest as xs = true)
    (hn : NoWrites xs) (r : Root) (q : Place) (b : Bool) :
    (as.foldl (track r) b = true → b = true) ∧ as.foldl (vacant q) true = true := by
  induction xs generalizing as b with
  | nil => cases as <;> first | contradiction | exact ⟨id, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, rest, rfl, ha, hr⟩ := cons_match hm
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

private theorem taken_update {q : Place} {ls : List (Loc Ty)}
    (hm : accessesMatch tc val s act (some q) as
      (xs ++ (⟨.consume, ls, true⟩ :: ys)) = true)
    (hn : NoWrites ys) : as.foldl (vacant q) false = true := by
  obtain ⟨before, rest, rfl, _, hr⟩ := split_match hm
  obtain ⟨a, after, rfl, ha, hm⟩ := cons_match hr
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at ha
  have eq : q = a.place := by simpa [ha.1.1.2] using ha.1.2
  have ht (b : Bool) : vacant q b a = true := by simp [vacant, ha.1.1.1, eq]
  rw [List.foldl_append, List.foldl_cons, ht]
  exact (noWrites_fold hm hn q.root q true).2

end

section
variable [DecidableEq Ty]

private theorem node_append (c : Ctx Ty) (k : Nat) (st : AState Ty) (pre post : List (Ev Ty)) :
    nodeAccessesFrom c k st (pre ++ post) =
      nodeAccessesFrom c k st pre ++
        nodeAccessesFrom c (k + pre.length) (pre.foldl (fun a e => (evStep c a e).1) st) post := by
  induction pre generalizing k st with
  | nil => simp [nodeAccessesFrom]
  | cons e pre ih =>
    simp only [List.cons_append, nodeAccessesFrom, List.foldl_cons, List.length_cons, ih, List.append_assoc]
    rw [show k + 1 + pre.length = k + (pre.length + 1) by omega]

private theorem update_vacant {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {pre : List (Ev Ty)}
    {val : Valuation} {s : Store} {act : ActId} {q : Place} {as : List Access}
    (hm : accessesMatch c.tc val s act (some q) as
      (nodeAccesses c st (pre ++ [.update p f args ws])) = true)
    (ht : targetConsumed c p = true) : as.foldl (vacant q) false = true := by
  unfold nodeAccesses at hm
  rw [node_append] at hm
  simp only [nodeAccessesFrom, evAccesses, ht, ite_true, List.append_nil,
    List.append_assoc, List.cons_append, List.nil_append] at hm
  rw [← List.append_assoc] at hm
  exact taken_update hm (noWrites_args _ _ _)

omit [DecidableEq Ty] in
private theorem primitive_quiet {tc : TypeCells Ty} (law : LawfulCells tc)
    {t : Ty} (ht : tc.primitive t = true) {v : Owned} (hv : fitsTy tc t v = true) :
    v.releaseWork = false := by
  have hh := law.primitive_not_handle t ht
  cases v <;> first | rfl | simp [fitsTy, fitsF, ht, hh] at hv

end

end Kernel.RowOwners
