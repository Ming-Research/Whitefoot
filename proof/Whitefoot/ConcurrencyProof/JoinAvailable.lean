import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.Judgments
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OpProof.WindowFacts

/-! # Availability of targets and returned copies at a ready join (#1128)

Each completed child agrees with its isolated return on places protected
from other branches. A change to a target would therefore require two
branches capable of changing it. The permission compares those branches
even when their two steps are witnessed by different paths to the join.
-/

namespace Kernel
namespace JoinProtection

variable {C P Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {b : MemberSite P} {m n : Machine P}
  {env : Env} {y : StrandId} {st : Strand P} {ids : List StrandId} {k : MemberKey}
  {p : Place}

private theorem identical (s : Store) (p : Place) : PlaceAgrees s s p :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem reverse {s t : Store} (h : PlaceAgrees s t p) : PlaceAgrees t s p :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

private theorem chain {s t u : Store} (a : PlaceAgrees s t p) (b : PlaceAgrees t u p) :
    PlaceAgrees s u p :=
  ⟨a.1.trans b.1, fun q hq => (a.2 q hq).trans (b.2 q hq)⟩

private theorem atPlace {s t : Store} (a : PlaceAgrees s t p) : s.get? p = t.get? p :=
  a.2 _ (ov_covers_refl _)

private theorem defined {s t : Store} {a : Access} {hs : List ObjId}
    (h : PlaceAgrees s t a.place) (d : a.defined t hs = true) : a.defined s hs = true := by
  simpa only [Access.defined, Store.holds, h.1, atPlace h] using d

private theorem sameRoot {s t : Store} (hr : s.root? p.root = t.root? p.root)
    (he : s.rootExists p.root = t.rootExists p.root) : PlaceAgrees s t p := by
  constructor
  · simp only [Store.placeExists, Store.holds, Store.get?, hr, he]
  · intro q h
    simp only [Store.get?, (ov_covers_iff.mp h).1, hr]

private theorem setLength : ∀ (ps : Parts) (i : Nat) (x : Option Owned) (qs : Parts),
    ps.set? i x = some qs → qs.length = ps.length
  | .nil, _, _, _, h => by simp [Parts.set?] at h
  | .vacant _, 0, x, _, h | .full _ _, 0, x, _, h => by
    cases x <;> simp [Parts.set?] at h <;> subst h <;> rfl
  | .vacant ps, i+1, x, qs, h => by
    simp only [Parts.set?] at h
    obtain ⟨q, set, rfl⟩ := WinFacts.map_some h
    exact congrArg (· + 1) (setLength ps i x q set)
  | .full v ps, i+1, x, qs, h => by
    simp only [Parts.set?] at h
    obtain ⟨q, set, rfl⟩ := WinFacts.map_some h
    exact congrArg (· + 1) (setLength ps i x q set)

private def arity : Option Held → Nat
  | some (.owned (.agg _ _ ps)) => ps.length
  | _ => 0

private def Shape (a b : Option Held) : Prop :=
  a.isSome = b.isSome ∧ arity a = arity b

/-- A strict ancestor can change value. Its presence and number of
children are enough to decide whether the next slot exists. -/
private theorem setPath {v w : Owned} {x : Option Owned} {path : Path}
    (h : v.setAt path x = some w) (q : Path) (away : ¬ path <+: q) :
    Shape ((v.at? q).map Held.owned) ((w.at? q).map Held.owned) ∧
    (¬ q <+: path → v.at? q = w.at? q) := by
  induction path generalizing v w q with
  | nil => exact (away ⟨q, rfl⟩).elim
  | cons i rest ih =>
    have diff : ∀ (ps qs : Parts) (val : Option Owned) (hp : Bool) (tag : Nat) (j : Nat)
        (tail : Path), ps.set? i val = some qs → j ≠ i →
        (Owned.agg hp tag ps).at? (j :: tail) = (Owned.agg hp tag qs).at? (j :: tail) := by
      intro ps qs val hp tag j tail set ne
      simp only [Owned.at?, WinFacts.get?_set?_ne _ _ _ _ _ set ne]
    cases rest with
    | nil =>
      obtain ⟨hp, tag, ps, qs, rfl, set, rfl⟩ := WinFacts.setAt_one h
      cases q with
      | nil => exact ⟨⟨rfl, (setLength ps i x qs set).symm⟩, fun no => (no ⟨_, rfl⟩).elim⟩
      | cons j tail =>
        have ne : j ≠ i := fun eq => away (by subst j; exact ⟨tail, rfl⟩)
        rw [diff _ _ _ _ _ _ tail set ne]
        exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩
    | cons k ks =>
      cases v <;> simp only [Owned.setAt] at h <;> try contradiction
      case agg hp tag ps =>
        split at h <;> try contradiction
        rename_i a get
        split at h <;> try contradiction
        rename_i a' write
        obtain ⟨qs, set, rfl⟩ := WinFacts.map_some h
        cases q with
        | nil => exact ⟨⟨rfl, (setLength _ _ _ _ set).symm⟩, fun no => (no ⟨_, rfl⟩).elim⟩
        | cons j tail =>
          by_cases eq : j = i
          · subst j
            simp only [Owned.at?, get, WinFacts.get?_set?_self _ _ _ _ set]
            have notBelow : ¬ k :: ks <+: tail := by
              rintro ⟨t, eq⟩
              exact away ⟨t, congrArg (i :: ·) eq⟩
            obtain ⟨same, kept⟩ := ih write tail notBelow
            refine ⟨same, fun no => kept ?_⟩
            rintro ⟨t, e⟩
            exact no ⟨t, congrArg (i :: ·) e⟩
          · rw [diff _ _ _ _ _ _ tail set eq]
            exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem storePath {s : Store} {v : Owned} {r : Root} (hr : s.root? r = some (.owned v))
    (path : Path) : s.get? ⟨r, path⟩ = (v.at? path).map Held.owned := by
  cases path <;> simp [Store.get?, hr, Owned.at?]

private def slot (i : Nat) (a : Option Held) : Bool :=
  match a with
  | some (.owned (.agg _ _ ps)) => decide (i < ps.length)
  | _ => false

private theorem slotArity (i : Nat) (a : Option Held) : slot i a = decide (i < arity a) := by
  cases a with
  | none => simp [slot, arity]
  | some h =>
    cases h with
    | owned v => cases v <;> first | rfl | simp [slot, arity]
    | _ => simp [slot, arity]

private theorem pathsAgree {s t : Store} (existsRoot : s.rootExists p.root = t.rootExists p.root)
    (shape : ∀ q, q <+: p.path → Shape (s.get? ⟨p.root, q⟩) (t.get? ⟨p.root, q⟩))
    (get : ∀ q, p.path <+: q → s.get? ⟨p.root, q⟩ = t.get? ⟨p.root, q⟩) :
    PlaceAgrees s t p := by
  constructor
  · have holds : ∀ i, s.holds ⟨p.root, p.path.take i⟩ = t.holds ⟨p.root, p.path.take i⟩ :=
      fun i => (shape _ ⟨p.path.drop i, List.take_append_drop ..⟩).1
    simp only [Store.placeExists, existsRoot, holds]
    cases h : p.path.getLast? with
    | none => rfl
    | some i =>
      have pre : p.path.dropLast <+: p.path := by
        generalize p.path = l
        exact ⟨l.drop (l.length - 1), by rw [List.dropLast_eq_take, List.take_append_drop]⟩
      have eq : slot i (s.get? ⟨p.root, p.path.dropLast⟩) =
          slot i (t.get? ⟨p.root, p.path.dropLast⟩) := by
        rw [slotArity, slotArity, (shape _ pre).2]
      exact congrArg (fun ok => (t.rootExists p.root &&
        (List.range p.path.length).all (fun j => t.holds ⟨p.root, p.path.take j⟩)) && ok) eq
  · rintro ⟨r, path⟩ cover
    obtain ⟨root, prefixPath⟩ := ov_covers_iff.mp cover
    change r = p.root at root
    subst r
    exact get _ prefixPath

private theorem aggregate {s : Store} {path : Path} {x : Option Owned} {v w : Owned}
    (hr : s.root? p.root = some (.owned v)) (set : v.setAt path x = some w)
    (left : ¬ path <+: p.path) (right : ¬ p.path <+: path) :
    PlaceAgrees s (s.setRoot p.root (some (.owned w))) p := by
  have written := Store.root?_setRoot_self s p.root (some (.owned w))
  apply pathsAgree (by cases p.root <;> rfl)
  · intro q pre
    rw [storePath hr, storePath written]
    exact (setPath set q (fun h => left (ov_prefix_trans h pre))).1
  · intro q pre
    have away : ¬ path <+: q := by
      intro h
      exact (ov_prefix_total _ _ _ h pre).elim left right
    rw [storePath hr, storePath written, (setPath set q away).2 (fun h => right (ov_prefix_trans pre h))]

private theorem putApart {s t : Store} {q : Place} {value : Option Held}
    (put : s.put q value = some t) (apart : q.overlaps p = false) : PlaceAgrees s t p := by
  by_cases root : p.root = q.root
  · have left : ¬ q.path <+: p.path := by
      intro pre
      have c : q.covers p = true := ov_covers_iff.mpr ⟨root, pre⟩
      simp [Place.overlaps, c] at apart
    have right : ¬ p.path <+: q.path := by
      intro pre
      have c : p.covers q = true := ov_covers_iff.mpr ⟨root.symm, pre⟩
      simp [Place.overlaps, c] at apart
    unfold Store.put at put
    rw [← root] at put
    split at put
    · rename_i eq
      exact (left (by rw [eq]; exact ⟨_, rfl⟩)).elim
    · split at put <;> try contradiction
      all_goals
        obtain ⟨w, set, rfl⟩ := WinFacts.map_some put
        exact aggregate (by assumption) set left right
  · unfold Store.put at put
    split at put
    · cases put
      refine sameRoot (Store.root?_setRoot_other _ _ root).symm ?_
      cases value <;> cases p.root <;> rfl
    · split at put <;> try contradiction
      all_goals
        obtain ⟨w, _, rfl⟩ := WinFacts.map_some put
        refine sameRoot (Store.root?_setRoot_other _ _ root).symm ?_
        cases p.root <;> rfl


private theorem bindApart {act : ActId} (s : Store) (args : List (String × Held))
    (apart : ∀ name, p.root ≠ .binding act name) : PlaceAgrees (bindArgs s act args) s p := by
  have roots : ∀ a : Store,
      (args.foldl (fun t (n, v) => t.setRoot (.binding act n) (some v)) a).root? p.root =
        a.root? p.root ∧
      (args.foldl (fun t (n, v) => t.setRoot (.binding act n) (some v)) a).acts = a.acts := by
    induction args with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons]
      obtain ⟨root, acts⟩ := ih (a.setRoot (.binding act x.1) (some x.2))
      exact ⟨root.trans (Store.root?_setRoot_other _ _ (apart _)), acts⟩
  obtain ⟨root, acts⟩ := roots (s.beginActivation act)
  refine sameRoot root ?_
  change (bindArgs s act args).acts = act :: s.acts at acts
  cases hp : p.root with
  | binding a name =>
    have ne : act ≠ a := fun eq => apart name (eq.symm ▸ hp)
    simp [Store.rootExists, acts, ne, Ne.symm ne]
  | _ => rfl

private theorem bindActs (s : Store) (act : ActId) (args : List (String × Held)) :
    (bindArgs s act args).acts = act :: s.acts := by
  suffices ∀ u : Store,
      (args.foldl (fun t (n, v) => t.setRoot (.binding act n) (some v)) u).acts = u.acts from
    this (s.beginActivation act)
  induction args with
  | nil => exact fun _ => rfl
  | cons x xs ih => exact fun u => ih (u.setRoot (.binding act x.1) (some x.2))

private theorem dropApart (s : Store) (act : ActId)
    (apart : ∀ name, p.root ≠ .binding act name) : PlaceAgrees s (s.dropActivation act) p := by
  apply sameRoot
  · symm
    unfold Store.dropActivation Store.root?
    simp only
    congr 1
    apply own_find?_filter_of_keeps
    intro x hx
    rw [beq_iff_eq.mp hx]
    cases hp : p.root with
    | binding a name =>
      exact bne_iff_ne.mpr fun h => apart name (by rw [hp, h])
    | _ => rfl
  · cases hp : p.root with
    | binding a name =>
      have ne : a ≠ act := fun h => apart name (by rw [hp, h])
      apply Bool.eq_iff_iff.mpr
      simp [Store.rootExists, Store.dropActivation, List.contains_iff_mem, ne]
    | _ => rfl

private theorem dropMany (s : Store) (acts : List ActId)
    (apart : ∀ a ∈ acts, ∀ name, p.root ≠ .binding a name) :
    PlaceAgrees s (acts.foldl Store.dropActivation s) p := by
  induction acts generalizing s with
  | nil => exact identical _ _
  | cons a as ih =>
    exact chain (dropApart s a (apart a (by simp)))
      (ih _ (fun t ht => apart t (List.mem_cons_of_mem _ ht)))

private theorem keepAct {s : Store} {act : ActId} (acts : List ActId)
    (live : act ∈ s.acts) (apart : act ∉ acts) :
    act ∈ (acts.foldl Store.dropActivation s).acts := by
  induction acts generalizing s with
  | nil => exact live
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at apart
    exact ih (s := s.dropActivation a) (List.mem_filter.mpr ⟨live, bne_iff_ne.mpr apart.1⟩) apart.2

private theorem putActs {s t : Store} {q : Place} {value : Option Held}
    (put : s.put q value = some t) : t.acts = s.acts := by
  unfold Store.put at put
  split at put
  · cases put
    cases value <;> rfl
  · split at put <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := WinFacts.map_some put
      rfl

/-- A program write retains its original operand as a witness. This
distinguishes direct names from a write reaching a reserved binding. -/
private def Named (r : StrandReach) (dest : Place) : Prop :=
  ∃ q, q.outsideCopies = true ∧ dest = q.redirectBy r.redirect

private structure RowWrites (r : StrandReach) (s t : Store) (evs : List RowEvent) : Prop where
  acts : t.acts = s.acts
  changed : ∀ p, ¬ PlaceAgrees s t p →
    ∃ a : Access, EvKind.access a ∈ evs.map RowEvent.toEvKind ∧ a.writes = true ∧
      a.place.overlaps p = true ∧ Named r a.place

private theorem RowWrites.prepend {r : StrandReach} {s u t : Store} {evs : List RowEvent}
    (tail : RowWrites r u t evs) (a : Access) {v : Option Held}
    (put : s.put a.place v = some u) (named : Named r a.place) (write : a.writes = true)
    (seen : EvKind.access a ∈ evs.map RowEvent.toEvKind) : RowWrites r s t evs := by
  refine ⟨tail.acts.trans (putActs put), ?_⟩
  intro p diff
  cases apart : a.place.overlaps p with
  | true => exact ⟨a, seen, write, apart, named⟩
  | false => exact tail.changed p fun h => diff (chain (putApart put apart) h)

private theorem rowWrites (r : StrandReach) (row : Row P) {s t : Store}
    {acc evs : List RowEvent} {ctl : Control P}
    (run : execRow r row.checkCopyNames s acc = .ok t evs ctl) : RowWrites r s t evs := by
  induction row generalizing s acc with
  | outside => simp [Row.checkCopyNames, execRow] at run
  | finish ctl =>
    rw [Row.checkCopyNames] at run
    split at run <;> simp only [execRow] at run <;> try contradiction
    cases run
    exact ⟨rfl, fun p h => (h (identical _ _)).elim⟩
  | read q k ih =>
    rw [Row.checkCopyNames] at run
    split at run <;> rw [execRow] at run <;> try contradiction
    split at run <;> try contradiction
    exact ih _ run
  | consume q k mark ih =>
    rw [Row.checkCopyNames] at run
    split at run <;> rw [execRow] at run <;> try contradiction
    rename_i plain
    split at run <;> try contradiction
    rename_i h store _ _ put
    refine (ih h run).prepend ⟨.consume, q.redirectBy r.redirect, false, mark⟩ put
      ⟨q, plain, rfl⟩ rfl ?_
    obtain ⟨es, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ run
    rw [eq]
    simp [RowEvent.toEvKind]
  | write q v next ih =>
    rw [Row.checkCopyNames] at run
    split at run <;> rw [execRow] at run <;> try contradiction
    rename_i plain
    split at run <;> try contradiction
    rename_i store _ put
    refine (ih run).prepend ⟨.write, q.redirectBy r.redirect, false, false⟩ put
      ⟨q, (Bool.and_eq_true_iff.mp plain).1, rfl⟩ rfl ?_
    obtain ⟨es, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ run
    rw [eq]
    unfold RowEvent.ofWrite
    split <;> simp [RowEvent.toEvKind]
  | claim q update k ih =>
    rw [Row.checkCopyNames] at run
    split at run <;> rw [execRow] at run <;> try contradiction
    rename_i plain
    split at run <;> try contradiction
    rename_i old _ _
    split at run
    · exact ih old run
    · split at run <;> try contradiction
      rename_i store put
      refine (ih old run).prepend ⟨.write, q.redirectBy r.redirect, true, false⟩ put
        ⟨q, plain, rfl⟩ rfl ?_
      obtain ⟨es, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ run
      rw [eq]
      simp [RowEvent.toEvKind]


private theorem reserved (z : StrandId) (i : Nat) : (copyPlace (z, 0) i).outsideCopies = false := by
  have h : (copyName i).startsWith copyPrefix = true := by
    rw [copyName, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  simp [copyPlace, Place.binding, Place.outsideCopies, h]

private theorem differentRoots {q : Place} (plain : p.outsideCopies = true)
    (copy : q.outsideCopies = false) : p.root ≠ q.root := by
  intro e
  unfold Place.outsideCopies at plain copy
  rw [e, copy] at plain
  contradiction

private structure Redirects (r : List (Place × Place)) : Prop where
  copies : ∀ x ∈ r, x.2.outsideCopies = false ∧ x.2.path = []
  unique : ∀ x ∈ r, ∀ t ∈ r, x.2.root = t.2.root → x.1 = t.1

private theorem suffix {x q : Place} (h : x.covers q = true) :
    x.path ++ q.path.drop x.path.length = q.path := by
  obtain ⟨_, tail, he⟩ := ov_covers_iff.mp h
  rw [← he, List.drop_left]

/-- Redirection to a given copy retains path order, including below a
cell which was already redirected by the enclosing launch. -/
private theorem original {q : Place} {r : List (Place × Place)} (ok : Redirects r)
    (hp : p.outsideCopies = true) (hq : q.outsideCopies = true)
    (cover : (p.redirectBy r).covers (q.redirectBy r) = true) : p.covers q = true := by
  unfold Place.redirectBy at cover
  cases a : r.find? (fun (x, _) => x.covers p) with
  | none =>
    rw [a] at cover
    cases d : r.find? (fun (x, _) => x.covers q) with
    | none => rw [d] at cover; exact cover
    | some t =>
      rw [d] at cover
      exact (differentRoots hp (ok.copies t (List.mem_of_find?_eq_some d)).1
        (ov_covers_iff.mp cover).1.symm).elim
  | some x =>
    rw [a] at cover
    have hx := List.mem_of_find?_eq_some a
    cases d : r.find? (fun (x, _) => x.covers q) with
    | none =>
      rw [d] at cover
      exact (differentRoots hq (ok.copies x hx).1 (ov_covers_iff.mp cover).1).elim
    | some t =>
      rw [d] at cover
      have ht := List.mem_of_find?_eq_some d
      obtain ⟨root, sub⟩ := ov_covers_iff.mp cover
      have same := ok.unique t ht x hx root
      have xp := List.find?_some a
      have tq := List.find?_some d
      change x.1.covers p = true at xp
      change t.1.covers q = true at tq
      rw [same] at tq
      simp only [(ok.copies x hx).2, (ok.copies t ht).2, List.nil_append, same] at sub
      refine ov_covers_iff.mpr ⟨(ov_covers_iff.mp tq).1.trans (ov_covers_iff.mp xp).1.symm, ?_⟩
      obtain ⟨l, eq⟩ := sub
      exact ⟨l, by
        calc
          p.path ++ l = (x.1.path ++ p.path.drop x.1.path.length) ++ l :=
            congrArg (· ++ l) (suffix xp).symm
          _ = q.path := by rw [List.append_assoc, eq, suffix tq]⟩

private theorem awayFromCells {r : List (Place × Place)} {q : Place} {cl : Cell}
    (ok : Redirects r) (here : ∃ dest, (cl.cell, dest) ∈ r)
    (plain : cl.cell.outsideCopies = true) : cl.cell.covers (q.redirectBy r) ≠ true := by
  intro cover
  unfold Place.redirectBy at cover
  split at cover
  · rename_i x dest found
    exact differentRoots plain (ok.copies _ (List.mem_of_find?_eq_some found)).1
      (ov_covers_iff.mp cover).1.symm
  · rename_i miss
    obtain ⟨dest, mem⟩ := here
    have h := List.find?_eq_none.mp miss (cl.cell, dest) mem
    simp [cover] at h

private theorem belowTarget {r front : List (Place × Place)} {q : Place}
    (ok : Redirects r) (hp : p.outsideCopies = true) (hq : q.outsideCopies = true)
    (here : ∃ dest, (p, dest) ∈ front)
    (fresh : ∀ x ∈ front, x.2.root ≠ (p.redirectBy r).root) :
    (p.redirectBy r).covers (q.redirectBy (front ++ r)) ≠ true := by
  intro cover
  unfold Place.redirectBy at cover
  rw [List.find?_append] at cover
  cases d : front.find? (fun (x, _) => x.covers q) with
  | none =>
    rw [d] at cover
    have h := original ok hp hq cover
    obtain ⟨dest, mem⟩ := here
    have miss := List.find?_eq_none.mp d (p, dest) mem
    simp [h] at miss
  | some t =>
    rw [d] at cover
    exact fresh t (List.mem_of_find?_eq_some d) (ov_covers_iff.mp cover).1


private theorem emitMembers (m : Machine P) (s : StrandId) (es : List EvKind) :
    (m.emit s es).members = m.members := by
  unfold Machine.emit
  split <;> rfl

private theorem claimsMembers (as : List Access) (m : Machine P) :
    (m.noteClaims as).members = m.members := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

/-- Step events and the membership table both grow along an execution.
A write on any prefix is therefore available to the cover at its end. -/
private structure History (m n : Machine P) : Prop where
  record : n.record = m.record
  members : ∀ x ∈ m.members, x ∈ n.members
  trace : n.trace.toList = m.trace.toList ++ stepEvents m n

private theorem historyOf {es : List Event}
    (record : n.record = m.record) (members : ∀ x ∈ m.members, x ∈ n.members)
    (trace : n.trace.toList = m.trace.toList ++ es) : History m n := by
  refine ⟨record, members, ?_⟩
  unfold stepEvents
  rw [trace, show m.trace.size = m.trace.toList.length by simp, List.drop_left]

private theorem History.same (record : n.record = m.record)
    (members : n.members = m.members) (trace : n.trace = m.trace) : History m n :=
  historyOf (es := []) record (fun _ h => members.symm ▸ h) (by rw [trace, List.append_nil])

private theorem History.events {u : Machine P} (a : History m u) (b : History u n) :
    stepEvents m n = stepEvents m u ++ stepEvents u n := by
  change n.trace.toList.drop m.trace.size = _
  rw [b.trace, a.trace, List.append_assoc, show m.trace.size = m.trace.toList.length by simp,
    List.drop_left]

private theorem History.trans {u : Machine P} (a : History m u) (b : History u n) :
    History m n :=
  ⟨b.record.trans a.record, fun x h => b.members x (a.members x h),
    by rw [a.events b, b.trace, a.trace, List.append_assoc]⟩

private theorem History.atEnd {e : Event} {u : Machine P} (a : History m u)
    (b : History u n) (he : e ∈ stepEvents m u) : ∃ i, n.trace[i]? = some e := by
  have seen : e ∈ n.trace.toList := by
    rw [b.trace, a.trace]
    exact List.mem_append_left _ (List.mem_append_right _ he)
  simpa using List.mem_iff_getElem?.mp seen

private theorem History.emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    History m (m.emit s ks) := by
  unfold Machine.emit
  split
  · exact historyOf (es := ks.map fun k => ⟨s, k, m.originOf s⟩) rfl
      (fun _ h => h) (by simp)
  · exact .same rfl rfl rfl

private theorem emitted {s : StrandId} {ks : List EvKind} {k : EvKind}
    (on : m.record = true) (mem : k ∈ ks) :
    (⟨s, k, m.originOf s⟩ : Event) ∈ stepEvents m (m.emit s ks) := by
  have trace : (m.emit s ks).trace.toList = m.trace.toList ++
      ks.map (fun k => (⟨s, k, m.originOf s⟩ : Event)) := by simp [Machine.emit, on]
  unfold stepEvents
  rw [trace, show m.trace.size = m.trace.toList.length by simp, List.drop_left]
  exact List.mem_map_of_mem mem

/-- Between activation changes a difference must come from a recorded
write. The caller establishes the permissible destinations of this part
of the step, including deferred destinations on returns and releases. -/
private structure Writes (s : StrandId) (allow : Place → Prop) (m n : Machine P) : Prop where
  history : History m n
  strands : n.strands = m.strands
  origins : n.origins = m.origins
  acts : n.store.acts = m.store.acts
  changed : m.record = true → ∀ p, ¬ PlaceAgrees m.store n.store p →
    ∃ a : Access, (⟨s, .access a, m.originOf s⟩ : Event) ∈ stepEvents m n ∧
      a.writes = true ∧ a.place.overlaps p = true ∧ allow a.place

section
variable {allow : Place → Prop} {s : StrandId} {u : Machine P}

private theorem Writes.unchanged (history : History m n) (strands : n.strands = m.strands)
    (origins : n.origins = m.origins) (store : n.store = m.store) : Writes s allow m n :=
  ⟨history, strands, origins, by rw [store], fun _ p diff =>
    (diff (by rw [store]; exact identical _ _)).elim⟩

private theorem Writes.refl (m : Machine P) : Writes s allow m m :=
  .unchanged (.same rfl rfl rfl) rfl rfl rfl

private theorem Writes.emit (m : Machine P) (ks : List EvKind) : Writes s allow m (m.emit s ks) :=
  .unchanged (.emit ..) (Machine.emit_strands ..) (Machine.emit_origins ..) (Machine.emit_store ..)

private theorem Writes.trans (a : Writes s allow m u) (b : Writes s allow u n) :
    Writes s allow m n := by
  refine ⟨a.history.trans b.history, b.strands.trans a.strands, b.origins.trans a.origins,
    b.acts.trans a.acts, ?_⟩
  intro on p diff
  rw [a.history.events b.history]
  by_cases same : PlaceAgrees m.store u.store p
  · obtain ⟨w, seen, rest⟩ :=
      b.changed (a.history.record.trans on) p (fun h => diff (chain same h))
    have org : u.originOf s = m.originOf s := by
      simp only [Machine.originOf, Machine.strand?, a.strands]
    rw [org] at seen
    exact ⟨w, List.mem_append_right _ seen, rest⟩
  · obtain ⟨w, seen, rest⟩ := a.changed on p same
    exact ⟨w, List.mem_append_left _ seen, rest⟩

private theorem Writes.put {t : Store} {v : Option Held} (a : Access)
    (update : m.store.put a.place v = some t) (write : a.writes = true)
    (ok : allow a.place) {ks : List EvKind} (mem : .access a ∈ ks) :
    Writes s allow m (({ m with store := t } : Machine P).emit s ks) := by
  let u := { m with store := t }
  refine ⟨(show History m u from .same rfl rfl rfl).trans (.emit ..),
    Machine.emit_strands .., Machine.emit_origins .., ?_, ?_⟩
  · rw [Machine.emit_store]
    exact putActs update
  · intro on p diff
    rw [Machine.emit_store] at diff
    refine ⟨a, emitted (m := u) (s := s) on mem, write, ?_, ok⟩
    cases apart : a.place.overlaps p with
    | true => rfl
    | false => exact (diff (putApart update apart)).elim

private theorem Writes.lifecycle {hs : List ObjId} {dest : Place} {v : Held}
    (ok : allow dest) (h : lifecycleWrite m s hs dest v = .ok n) : Writes s allow m n := by
  unfold lifecycleWrite at h
  split at h <;> try contradiction
  rename_i store _ put
  cases h
  apply Writes.put ⟨.write, dest, false, false⟩ put rfl ok
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> simp [RowEvent.toEvKind]

private theorem Writes.reduce {r : StrandReach} {acts : List ActId} {i : Nat}
    {cells : List Cell} (plain : ∀ cl ∈ cells, cl.cell.outsideCopies = true)
    (h : reduceCells m s r acts i cells = .ok n) : Writes s (Named r) m n := by
  induction cells generalizing m i with
  | nil =>
    simp only [reduceCells, Except.ok.injEq] at h
    subst n
    exact .refl _
  | cons cl cells ih =>
    rw [reduceCells] at h
    split at h <;> try contradiction
    rename_i next firstCell
    refine Writes.trans ?_ (ih (fun t ht => plain t (List.mem_cons_of_mem _ ht)) h)
    have target : Named r (cl.cell.redirectBy r.redirect) :=
      ⟨cl.cell, plain _ (List.mem_cons_self ..), rfl⟩
    simp only [reduceCell] at firstCell
    split at firstCell
    · split at firstCell <;> try contradiction
      split at firstCell <;> try contradiction
      exact Writes.trans (.emit ..) (.lifecycle target firstCell)
    · split at firstCell
      · exact Writes.trans (.emit ..) (.lifecycle target firstCell)
      · cases firstCell
        exact .emit ..

private def ResultNames (m : Machine P) : Prop :=
  ∀ x ∈ m.strands, ∀ d, x.resultTo = some d → d.outsideCopies = true

private theorem Writes.results {r : StrandReach} (names : ResultNames m)
    (h : joinResults m s r ids = .ok n) : Writes s (Named r) m n := by
  induction ids generalizing m with
  | nil =>
    simp only [joinResults, Except.ok.injEq] at h
    subst n
    exact .refl _
  | cons id rest ih =>
    rw [joinResults] at h
    split at h <;> try exact ih names h
    rename_i x hx
    split at h <;> try contradiction
    · rename_i dest value hd _
      split at h <;> try contradiction
      rename_i u write
      have ok : Named r (dest.redirectBy r.redirect) :=
        ⟨dest, names x (List.mem_of_find?_eq_some hx) dest hd, rfl⟩
      have first := Writes.lifecycle ok write
      apply first.trans
      apply ih _ h
      unfold ResultNames
      rw [first.strands]
      exact names
    · exact ih names h


private theorem claimsTrace (as : List Access) (m : Machine P) :
    (m.noteClaims as).trace = m.trace := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

private theorem Writes.row {r : StrandReach} {store : Store} {evs : List RowEvent}
    (h : RowWrites r m.store store evs) :
    Writes s (Named r) m (m.afterRow s store evs) := by
  let u := { m with store }
  let v := u.emit s (evs.map RowEvent.toEvKind)
  have before : History m u := .same rfl rfl rfl
  have middle : History u v := .emit ..
  have after : History v (m.afterRow s store evs) :=
    .same (Machine.noteClaims_record ..) (claimsMembers ..) (claimsTrace ..)
  refine ⟨before.trans (middle.trans after), Machine.afterRow_strands .., ?_, ?_, ?_⟩
  · simp only [Machine.afterRow, Machine.noteClaims_origins, Machine.emit_origins]
  · rw [Machine.afterRow_store]
    exact h.acts
  · intro on p diff
    rw [Machine.afterRow_store] at diff
    obtain ⟨a, mem, rest⟩ := h.changed p diff
    rw [before.events (middle.trans after), middle.events after]
    exact ⟨a, List.mem_append_right _ (List.mem_append_left _
      (emitted (m := u) (s := s) on mem)), rest⟩

end


private theorem setCountsAt (m : Machine P) (o : StrandId) (cs : Counts) :
    (m.setCounts o cs).counts o = cs := by
  simp [Machine.setCounts, Machine.counts]

/-- Every edge of the origin has already been issued by its parent.
This includes intermediate origins that ran as in-order frames. -/
private def Issued (m : Machine P) (x : StrandId) : Prop :=
  ∀ o i, o ++ [i] <+: x → i < (m.counts o).started

private theorem Issued.root (m : Machine P) : Issued m [] := by
  intro o i h
  have := h.length_le
  simp at this

private theorem Issued.ancestor {x : StrandId} (h : Issued m x) (pre : y <+: x) :
    Issued m y := fun o i sub => h _ _ (ov_prefix_trans sub pre)

private theorem Issued.later {x : StrandId} (h : Issued m x)
    (mono : ∀ o, (m.counts o).started ≤ (n.counts o).started) :
    Issued n x := fun o i sub => Nat.lt_of_lt_of_le (h _ _ sub) (mono o)

private theorem Issued.fresh {x o : StrandId} (h : Issued m x) (j : Nat) :
    ¬ o ++ [(m.counts o).started + j] <+: x := by
  intro pre
  have := h _ _ pre
  omega

private theorem lastEdge {x o : StrandId} {i j : Nat}
    (eq : x ++ [i] = o ++ [j]) : x = o ∧ i = j := by
  have rev := congrArg List.reverse eq
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.cons.injEq] at rev
  exact ⟨by simpa using congrArg List.reverse rev.2, rev.1⟩

private theorem Issued.child {o : StrandId} (h : Issued m o)
    {i : Nat} (hi : i < (m.counts o).started) : Issued m (o ++ [i]) := by
  intro x j pre
  rcases ov_prefix_total _ _ _ pre (show o <+: o ++ [i] from ⟨_, rfl⟩) with short | long
  · exact h _ _ short
  · obtain ⟨rest, eq⟩ := pre
    have len := congrArg List.length eq
    have ge := long.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at len ge
    have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
    rw [empty, List.append_nil] at eq
    obtain ⟨rfl, rfl⟩ := lastEdge eq
    exact hi

private theorem otherCount (m : Machine P) {o x : StrandId} (cs : Counts) (ne : x ≠ o) :
    (m.setCounts o cs).counts x = m.counts x := by
  have kept := own_find?_filter_of_keeps (fun e : StrandId × Counts => e.1 != o)
    (fun e => e.1 == x) (fun e he => by simp [beq_iff_eq.mp he, ne]) m.origins
  simp [Machine.counts, Machine.setCounts, ne, Ne.symm ne, kept]

private theorem startsMono (m : Machine P) (o : StrandId) (cs : Counts)
    (more : (m.counts o).started ≤ cs.started) (x : StrandId) :
    (m.counts x).started ≤ ((m.setCounts o cs).counts x).started := by
  by_cases eq : x = o
  · rw [eq, setCountsAt]
    exact more
  · rw [otherCount m cs eq]

/-- Only roots to which the starter has write access can be targets. -/
private def Prior (m : Machine P) (r : Root) : Prop :=
  match r with
  | .binding a _ => Issued m a.1
  | .state o => Issued m o.1
  | _ => False

private theorem Prior.outside {r : Root} (h : Prior m r) {o : StrandId} (j : Nat) :
    ¬ OwnRoot (o ++ [(m.counts o).started + j]) r := by
  cases r with
  | binding a name | state a =>
    rcases a with ⟨x, i⟩
    simp only [OwnRoot, ownRootB, List.isPrefixOf_iff_prefix]
    exact Issued.fresh (m := m) (x := x) h j
  | _ => exact False.elim h

private theorem notBinding {z : StrandId} {r : Root} (h : ¬ OwnRoot z r)
    {a : ActId} (under : z <+: a.1) (name : String) : r ≠ .binding a name := by
  rintro rfl
  rcases a with ⟨x, i⟩
  exact h (List.isPrefixOf_iff_prefix.mpr under)


/-- Allocation is contiguous even for a launch with no new strands.
Each new membership records the offset used to allocate its strand. -/
private structure Installed (before after : Machine P) (o : StrandId)
    (site first size : Nat) (ids : List StrandId) : Prop where
  allocated : ∀ z ∈ ids, ∃ j, j < size ∧ z = o ++ [(before.counts o).started + j]
  keys : ∀ z key, (z, key) ∈ after.members → (z, key) ∉ before.members →
    key.origin = o ∧ key.site = site ∧ key.taken = true ∧
    ∃ j, j < size ∧ key.index = first + j ∧ z = o ++ [(before.counts o).started + j]
  bound : ∀ q : Place, (∀ z ∈ ids, ∀ name, q.root ≠ .binding (z, 0) name) →
    PlaceAgrees after.store before.store q
  active : ∀ a, a ∈ before.store.acts ∨ (a.1 ∈ ids ∧ a.2 = 0) → a ∈ after.store.acts

private theorem prepend {o : StrandId} {site i size : Nat} {u : Machine P}
    (rest : Installed u n o site (i+1) size ids)
    (count : (u.counts o).started = (m.counts o).started + 1)
    (keys : u.members = m.members ++
      [(o ++ [(m.counts o).started], { origin := o, site, index := i, taken := true })])
    (acts : u.store.acts = (o ++ [(m.counts o).started], 0) :: m.store.acts)
    (bound : ∀ q : Place, (∀ label, q.root ≠ .binding (o ++ [(m.counts o).started], 0) label) →
      PlaceAgrees u.store m.store q) :
    Installed m n o site i (size + 1) ((o ++ [(m.counts o).started]) :: ids) := by
  constructor
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | mem
    · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
    · obtain ⟨j, hj, hjw⟩ := rest.allocated w mem
      exact ⟨j+1, Nat.succ_lt_succ hj, by rw [hjw, count, Nat.add_right_comm, Nat.add_assoc]⟩
  · intro w k mem fresh
    by_cases added : (w, k) ∈ u.members
    · rw [keys, List.mem_append] at added
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (added.resolve_left fresh))
      exact ⟨rfl, rfl, rfl, 0, Nat.zero_lt_succ _, by simp, by simp⟩
    · obtain ⟨org, loc, taken, j, hj, ix, eq⟩ := rest.keys w k mem added
      refine ⟨org, loc, taken, j+1, Nat.succ_lt_succ hj, by omega, ?_⟩
      rw [eq, count, Nat.add_right_comm, Nat.add_assoc]
  · intro q sep
    exact chain (rest.bound q (fun u hu => sep u (List.mem_cons_of_mem _ hu)))
      (bound q (sep _ (List.mem_cons_self ..)))
  · rintro ⟨x, j⟩ h
    apply rest.active
    simp only [acts, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with old | ⟨head | tail, zero⟩
    · exact .inl (.inr old)
    · exact .inl (.inl ⟨head, zero⟩)
    · exact .inr ⟨tail, zero⟩

private theorem installed (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (i : Nat) (entries : List (P × List (String × Held))) :
    Installed m (startMembers m s o site cells r i entries).1 o site i entries.length
      (startMembers m s o site cells r i entries).2 := by
  induction entries generalizing m i with
  | nil =>
    exact ⟨by simp [startMembers], fun _ _ mem fresh => (fresh mem).elim,
      fun _ _ => identical _ _, by simp [startMembers]⟩
  | cons e es ih =>
    obtain ⟨point, args⟩ := e
    simp only [startMembers, List.length_cons]
    refine prepend (ih _ (i+1)) ?_ ?_ ?_ ?_
    · simp [Machine.counts, Machine.emit_origins, Machine.setCounts]
    · rw [emitMembers]
      rfl
    · rw [Machine.emit_store]
      exact bindActs ..
    · intro q sep
      rw [Machine.emit_store]
      exact bindApart _ _ sep

private theorem atTarget {r : StrandReach} {cl : Cell} {a : Access}
    (h : a ∈ cl.reductionAccesses r) : a.place = cl.cell.redirectBy r.redirect := by
  cases family : cl.family <;> simp [Cell.reductionAccesses, family] at h
  · rcases h with rfl | rfl <;> rfl
  · subst a
    rfl

private theorem writeAt (r : StrandReach) (cl : Cell) :
    ({ kind := .write, place := cl.cell.redirectBy r.redirect } : Access) ∈
      cl.reductionAccesses r := by
  cases family : cl.family <;> simp [Cell.reductionAccesses, family]

/-- The separating judgment used for this particular pair, with its proof
steps in the certified case. -/
private theorem pairAt {o : StrandId} {site count i j : Nat} {a d : FootAccess Q}
    (fits : (V o site).fitsLaunch true count = true) (permitted : (V o site).permits J = true)
    (hi : i < count) (hj : j < count) (ne : i ≠ j)
    (ha : a ∈ ((V o site).member i).accesses) (hd : d ∈ ((V o site).member j).accesses) :
    ∃ sep, pairOk sep ((V o site).acc J) a d = true ∧
      ∀ x z, sep x z = .proved → J.separate x z = .proved ∨
        ∃ l basis rels, V o site = .certified l ∧
          judgeProofSteps (J.steps l) basis l.steps = .ok rels ∧
          J.separateWith rels x z = .proved := by
  cases view : V o site with
  | run ms =>
    rw [view] at fits permitted ha hd
    simp [SiteView.fitsLaunch] at fits
    have li : i < ms.length := by omega
    have lj : j < ms.length := by omega
    simp only [SiteView.permits, Judges.runPermits, List.all_eq_true, List.mem_range] at permitted
    have ok := permitted i li j lj
    simp [ne, List.getElem?_eq_getElem li, List.getElem?_eq_getElem lj,
      Judges.pairPermits] at ok
    simp [SiteView.member, List.getD, li, lj] at ha hd
    exact ⟨J.separate, ok.2 a ha d hd, fun _ _ h => .inl h⟩
  | loop it =>
    rw [view] at permitted ha hd
    simp [SiteView.permits, Judges.loopPermits, Judges.pairPermits] at permitted
    exact ⟨J.separate, permitted.2 a ha d hd, fun _ _ h => .inl h⟩
  | certified l =>
    rw [view] at permitted ha hd
    simp [SiteView.permits, Judges.certifiedPermits] at permitted
    obtain ⟨basis, rels, steps, pairs⟩ := steps_hold_of_certificate J l permitted.1
    exact ⟨J.separateWith rels, pairOk_of_firstOverlapping_none _ _ _ pairs a d ha hd,
      fun _ _ h => .inr ⟨l, basis, rels, rfl, steps, h⟩⟩

/-- A change made below a direct child must be visible to the permission
at the common site. A write covering the target cannot have been made
under any original cell, since there it would reach a private copy. -/
private structure Change (V : Views Q) (den : Denotes Q) (m : Machine P)
    (b : MemberSite P) (ids : List StrandId) (p : Place) (origin : StrandId) : Prop where
  witness : ∃ z key a, z ∈ ids ∧ b.Starts z key ∧ z <+: origin ∧
    AccessCovered V den m z key a ∧ a.writes = true ∧ a.place.covers p = true ∧
    (¬ OwnRoot z a.place.root) ∧ ∀ cl ∈ b.cells, cl.cell.covers a.place ≠ true

section
variable [Code C P] {c : C}

private theorem replaced {t : Strand P} (h : (m.setStrand t).strand? t.id = some st) :
    st = t := by
  have found : st ∈ (m.setStrand t).strands := List.mem_of_find?_eq_some h
  have id := strand?_id h
  obtain ⟨x, _, eq⟩ := List.mem_map.mp found
  split at eq
  · exact eq.symm
  · rename_i ne
    subst st
    exact (ne (beq_iff_eq.mpr id)).elim

private theorem launchStep (launch : b.Occurs c env m) :
    ∃ base : Machine P, base.store = b.store ∧ base.members = b.before.members ∧
      (base.counts b.frame.origin).started = (b.before.counts b.frame.origin).started ∧
      let pair := startMembers base b.starter.id b.frame.origin
        (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0 b.entries
      let waiting := { b.starter with
        steps := b.starter.steps + 1, mode := .joining pair.2 b.cells b.next }
      b.start.store = pair.1.store ∧ b.start.members = pair.1.members ∧
        b.start.strand? b.starter.id = (pair.1.setStrand waiting).strand? b.starter.id := by
  obtain ⟨_, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, choice, step, _⟩ := launch
  let o := b.frame.origin
  let cs := b.before.counts o
  let a := b.before.afterRow b.starter.id b.store evs
  let base := a.setCounts o { cs with sites := cs.sites + 1 }
  refine ⟨base, Machine.afterRow_store .., ?_, ?_, ?_⟩
  · simp only [base, a, Machine.setCounts, Machine.afterRow, claimsMembers, emitMembers]
  · dsimp only [base, o]
    rw [setCountsAt]
  · unfold stepBy stepStrand at step
    cases ended : b.before.ended with
    | some _ => simp [ended] at step
    | none =>
      cases done : b.starter.completed <;> cases res : b.before.exhausted env <;>
        simp only [ended, current, done, res, Bool.false_eq_true, ↓reduceIte] at step <;>
        try contradiction
      simp only [pending, run, rowStep, stack] at step
      have ran : execRow ({ b.starter with steps := b.starter.steps + 1 }).reach
          (Code.rowAt c b.frame.point b.frame.act) b.before.store [] =
          .ok b.store evs (.overlap b.entries b.cells b.next) := row
      simp only [Strand.reach] at ran step
      rw [ran] at step
      have same : a.counts o = cs := Machine.afterRow_counts ..
      simp only [applyControl] at step
      change a.counts b.frame.origin = b.before.counts b.frame.origin at same
      unfold a Machine.afterRow at same
      simp only [same, choice, ↓reduceIte] at step
      split at step
      · have eq := Option.some.inj step
        rw [← eq]
        refine ⟨rfl, rfl, ?_⟩
        simp only [stack, pending, done]
        rfl
      · contradiction

private theorem installedAt (wait : MemberWaiting c env m y k st b ids n) :
    st.id = y ∧ st.frames = b.starter.frames ∧ st.reach = b.starter.reach ∧
    Installed { b.before with store := b.store } b.start b.frame.origin
      (b.before.counts b.frame.origin).sites 0 b.entries.length ids := by
  obtain ⟨base, store, members, count, data⟩ := launchStep wait.launch
  obtain ⟨_, paused⟩ := wait.paused
  let pair := startMembers base b.starter.id b.frame.origin
    (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0 b.entries
  let t := { b.starter with steps := b.starter.steps + 1, mode := .joining pair.2 b.cells b.next }
  have updated : (pair.1.setStrand t).strand? t.id = some st := by
    have fromStart : b.start.strand? b.starter.id = some st := paused.id.symm ▸ wait.same
    exact data.2.2.symm.trans fromStart
  have eq := replaced updated
  have mode := wait.waiting
  rw [eq] at mode
  have order : pair.2 = ids := (Mode.joining.inj mode).1
  refine ⟨strand?_id wait.current, by rw [eq], by rw [eq] <;> rfl, ?_⟩
  have born : Installed base pair.1 b.frame.origin (b.before.counts b.frame.origin).sites 0
      b.entries.length pair.2 := installed _ _ _ _ _ _ _ _
  rw [order] at born
  constructor
  · intro z hz
    obtain ⟨j, hj, eq⟩ := born.allocated z hz
    exact ⟨j, hj, by rw [eq, count]; rfl⟩
  · intro z key mem fresh
    rw [data.2.1] at mem
    obtain ⟨x, y, t, j, hj, idx, eq⟩ :=
      born.keys z key mem (by rw [members]; exact fresh)
    exact ⟨x, y, t, j, hj, idx, by rw [eq, count]; rfl⟩
  · intro q sep
    rw [data.1]
    have kept := born.bound q sep
    rw [store] at kept
    exact kept
  · intro a ha
    rw [data.1]
    apply born.active
    rw [store]
    exact ha


private theorem startsAt (wait : MemberWaiting c env m y k st b ids n)
    {z : StrandId} {l : MemberKey} (born : (z, l) ∈ b.start.members)
    (fresh : (z, l) ∉ b.before.members) : b.Starts z l := by
  obtain ⟨_, _, _, installed⟩ := installedAt wait
  obtain ⟨org, site, taken, j, hj, index, child⟩ := installed.keys z l born fresh
  refine ⟨org, ?_, taken, ?_, ?_, fresh, born⟩
  · rw [org, site]
  · omega
  · rw [org, index, Nat.zero_add]
    exact child

private theorem checkedControl (r : Row P) :
    RowFinishes (fun ctl => ctl.outsideCopies = true) r.checkCopyNames := by
  induction r with
  | read p k ih =>
    rw [Row.checkCopyNames]
    split
    · exact .read _ _ ih
    · exact .outside _
  | consume p k mark ih =>
    rw [Row.checkCopyNames]
    split
    · exact .consume _ _ ih
    · exact .outside _
  | write p v next ih =>
    rw [Row.checkCopyNames]
    split
    · exact .write _ _ _ ih
    · exact .outside _
  | claim p update k ih =>
    rw [Row.checkCopyNames]
    split
    · exact .claim _ _ _ ih
    · exact .outside _
  | outside => exact .outside _
  | finish ctl =>
    rw [Row.checkCopyNames]
    split
    · exact .finish _ (by assumption)
    · exact .outside _

/-- The checked execution of the launch row must actually finish on
the same control. In particular the listed cells have program names. -/
private theorem cellNames (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) (cl : Cell) (hc : cl ∈ b.cells) :
    cl.cell.outsideCopies = true := by
  obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, _, step, rest⟩ := launch
  have ok := facts.names b.before b.starter.id ⟨pre, b.start, step, rest⟩
    _ _ _ _ _ _ current run pending stack row
  have names := own_execRow_finishes _ (checkedControl _) ok
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp names).1 _
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨cl, hc, rfl⟩)))

private theorem postRowActs (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) : b.store.acts = b.before.store.acts := by
  obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, _, step, rest⟩ := launch
  have checked := facts.names b.before b.starter.id ⟨pre, b.start, step, rest⟩
    _ _ _ _ _ _ current run pending stack row
  exact (rowWrites _ _ checked).acts

private theorem priorTarget (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) {cl : Cell} (hc : cl ∈ b.cells)
    (bindings : ∀ a ∈ b.before.store.acts, Issued b.before a.1)
    (held : ∀ o ∈ b.starter.reach.holding, Issued b.before o.1) :
    Prior b.before (b.starter.reached cl.cell).root := by
  have write := (((facts.sites b launch).1.2 cl hc).2 _ (writeAt _ _)).2.1
  have place : b.store.placeExists (b.starter.reached cl.cell) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp write).1).1
  have existsRoot := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp place).1).1
  have admit : (Access.mk .write (b.starter.reached cl.cell) false false).admitted
      b.starter.writes = true := (Bool.and_eq_true_iff.mp write).2
  cases root : (b.starter.reached cl.cell).root with
  | binding a name =>
    simp only [root, Store.rootExists, postRowActs facts launch] at existsRoot
    exact bindings a (List.contains_iff_mem.mp existsRoot)
  | state o =>
    simp only [Access.admitted, root, Strand.writes, StrandReach.writeHolding] at admit
    split at admit
    · simp at admit
    · exact held o (List.contains_iff_mem.mp admit)
  | constant | frozen | word => simp [Access.admitted, root] at admit

private theorem oldTarget (wait : MemberWaiting c env m y k st b ids n)
    (prior : Prior b.before p.root) {z : StrandId} (hz : z ∈ ids) :
    ¬ OwnRoot z p.root := by
  obtain ⟨j, _, eq⟩ := (installedAt wait).2.2.2.allocated z hz
  rw [eq]
  exact prior.outside (o := b.frame.origin) j

private theorem targetBound (wait : MemberWaiting c env m y k st b ids n)
    (prior : Prior b.before p.root) : PlaceAgrees b.start.store b.store p := by
  apply (installedAt wait).2.2.2.bound p
  intro z hz
  exact notBinding (oldTarget wait prior hz) (a := (z, 0)) ⟨[], List.append_nil _⟩


/-- A step of this child which changes a pre-existing target must
have written above it. Its trace entry supplies a permission cover. -/
private theorem changeOfAccess (facts : MemberFacts c env J V den T m)
    (wait : MemberWaiting c env m y k st b ids n)
    {cl : Cell} (hc : cl ∈ b.cells) {z origin : StrandId} (hz : z ∈ ids) (under : z <+: origin)
    (old : ¬ OwnRoot z (b.starter.reached cl.cell).root)
    (members : ∀ x ∈ b.start.members, x ∈ m.members)
    {a : Access} {e : Event} {i : Nat} (seen : m.trace[i]? = some e)
    (access : e.kind = .access a) (atOrigin : e.origin = origin)
    (program : m.objectReleaseAt i = false) (write : a.writes = true)
    (overlap : a.place.overlaps (b.starter.reached cl.cell) = true)
    {q : Place} {front : List (Place × Place)} (name : q.outsideCopies = true)
    (hit : a.place = q.redirectBy (front ++ b.starter.reach.redirect))
    (inner : Redirects (front ++ b.starter.reach.redirect))
    (outer : Redirects b.starter.reach.redirect)
    (maps : ∀ d ∈ b.cells, ∃ dest, (d.cell, dest) ∈ front)
    (fresh : ∀ x ∈ front, x.2.root ≠ (b.starter.reached cl.cell).root) :
    Change V den m b ids (b.starter.reached cl.cell) origin := by
  obtain ⟨child, key, _, born, newKey, _⟩ := wait.children z hz
  have cov := facts.faithful.covered i e a z key seen access program (members _ born)
    (atOrigin.symm ▸ under)
  have names := cellNames facts wait.launch
  have no : (b.starter.reached cl.cell).covers a.place ≠ true := by
    rw [hit]
    exact belowTarget outer (names cl hc) name (maps cl hc) fresh
  have above := (Bool.or_eq_true_iff.mp overlap).resolve_right no
  refine ⟨z, key, a, hz, startsAt wait born newKey, under, cov, write, above, ?_, ?_⟩
  · rw [← (ov_covers_iff.mp above).1]
    exact old
  · intro d hd
    rw [hit]
    obtain ⟨dest, mem⟩ := maps d hd
    exact awayFromCells inner ⟨dest, List.mem_append.mpr (.inl mem)⟩ (names d hd)


private theorem incompatible (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) {z w : StrandId} {l : MemberKey} {a d : Access}
    (xz : b.Starts z k) (xw : b.Starts w l) (different : z ≠ w)
    (ac : AccessCovered V den m z k a) (dc : AccessCovered V den m w l d)
    (aw : a.writes = true) (dw : d.writes = true)
    (ap : a.place.covers p = true) (dp : d.place.covers p = true)
    (oldA : ¬ OwnRoot z a.place.root) (oldD : ¬ OwnRoot w d.place.root)
    (away : ∀ cl ∈ b.cells, cl.cell.covers a.place ≠ true) : False := by
  obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, choice, step, rest⟩ := launch
  have through : PassesThrough c env m b.before := ⟨pre, .step _ _ _ _ step rest⟩
  obtain ⟨fits, numbers, cells⟩ := facts.faithful.sites.1 _ _ _ _ _ _ _ _ _
    through (List.mem_of_find?_eq_some current) run pending stack row
  rw [choice] at fits
  obtain ⟨ko, ks, _, ki, kz, _⟩ := xz
  obtain ⟨lo, ls, _, li, lw, _⟩ := xw
  rw [ko] at ks kz
  rw [lo] at ls lw
  have ne : k.index ≠ l.index := by
    intro eq
    rw [eq] at kz
    exact different (kz.trans lw.symm)
  obtain ⟨_, u, hu, ownU, wu, locU⟩ := ac.resolve_left oldA
  obtain ⟨_, v, hv, ownV, wv, locV⟩ := dc.resolve_left oldD
  rw [ko, ks] at hu locU
  rw [lo, ls] at hv locV
  obtain ⟨sep, ok, reflects⟩ := pairAt fits (facts.permitted _ _ choice) ki li ne hu hv
  have noAcc : accumulatingPair ((V b.frame.origin
      (b.before.counts b.frame.origin).sites).acc J) u.use v.use = false := by
    cases useU : u.use.cell? with
    | none => simp [accumulatingPair, useU]
    | some i =>
      cases useV : v.use.cell? with
      | none => simp [accumulatingPair, useU, useV]
      | some j =>
        by_cases h : i < b.cells.length
        · have entry := List.getElem?_eq_getElem h
          obtain ⟨q, eq, cell⟩ := (cells i _ entry).2 k.index u hu useU
          rcases locU with absent | ⟨q', x, someQ, dx, covers⟩
          · simp [eq] at absent
          · have same := Option.some.inj (someQ.symm.trans eq)
            subst q'
            rw [cell x dx] at covers
            exact (away _ (List.getElem_mem h) covers).elim
        · have miss := numbers i
          simp [h] at miss
          simp [accumulatingPair, useU, useV, miss]
  have left := wu aw
  have right := wv dw
  simp only [pairOk, ownU, ownV, left, right, noAcc, Bool.false_or, Bool.true_or,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
  rcases locU with absent | ⟨q, x, hq, dx, xa⟩
  · simp [absent] at ok
  rcases locV with absent | ⟨r, t, hr, dt, td⟩
  · simp [absent] at ok
  have proof : sep q r = .proved := by simpa [hq, hr] using ok
  have disjoint := facts.separation _ _ _ _ _ _ _ _ ne dx dt (reflects q r proof)
  have bad := ov_apart_of_covers disjoint (ov_covers_trans xa ap) (ov_covers_trans td dp)
  simp [Place.overlaps, ov_covers_refl] at bad

/-- A path on which the endpoints disagree has a step that fails to
preserve the place. -/
private theorem changed {start : Machine P} (path : Reaches c env start m)
    (bad : ¬ PlaceAgrees start.store m.store p) :
    ∃ u v s, Reaches c env start u ∧ stepBy c env u s = some v ∧ Reaches c env v m ∧
      ¬ PlaceAgrees u.store v.store p := by
  induction path with
  | refl => exact (bad (identical _ _)).elim
  | step a b d s step rest ih =>
    by_cases h : PlaceAgrees a.store b.store p
    · obtain ⟨u, v, r, first, next, last, diff⟩ := ih (fun eq => bad (chain h eq))
      exact ⟨u, v, r, .step _ _ _ _ step first, next, last, diff⟩
    · exact ⟨a, b, s, .refl _, step, rest, h⟩

/-- The two steps need not lie on one chosen path. Each is judged at
the same launch with the covers of the common endpoint. -/
private theorem protectedTarget (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) (outside : OutsidePreserves c env b.start m y p)
    (internal : ∀ u v s, Reaches c env b.start u → stepBy c env u s = some v →
      Reaches c env v m → y <+: u.originOf s → ¬ PlaceAgrees u.store v.store p →
      Change V den m b ids p (u.originOf s))
    (alone : ∀ z ∈ ids, OutsidePreserves c env b.start m z p →
      PlaceAgrees m.store b.start.store p) : PlaceAgrees m.store b.start.store p := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u, v, s, pre, step, post, diff⟩ :=
    changed launch.2.2.2.2.2.2.2.2 (fun h => bad (reverse h))
  have inside : y <+: u.originOf s := by
    apply Classical.byContradiction
    intro h
    exact diff (outside u v s pre step post h)
  obtain ⟨z, key, a, hz, xz, _, ac, aw, ap, oldA, away⟩ :=
    (internal u v s pre step post inside diff).witness
  apply bad
  apply alone z hz
  intro u' v' s' pre' step' post' other
  apply Classical.byContradiction
  intro diff'
  have inside' : y <+: u'.originOf s' := by
    apply Classical.byContradiction
    intro h
    exact diff' (outside u' v' s' pre' step' post' h)
  obtain ⟨w, l, d, _, xw, under, dc, dw, dp, oldD, _⟩ :=
    (internal u' v' s' pre' step' post' inside' diff').witness
  exact incompatible facts launch xz xw (fun e => other (e ▸ under)) ac dc aw dw ap dp
    oldA oldD away


/-- Facts from a completed child's comparison and the contribution law
at its actual initial copies. -/
private structure Returned (c : C) (env : Env) (T : Place → Owned → Prop)
    (m : Machine P) (b : MemberSite P) (z : StrandId) (key : MemberKey)
    (child : Strand P) (u : Machine P) : Prop where
  done : child.completed = true
  result : child.resultTo = none
  newKey : (z, key) ∉ b.before.members
  position : MemberPosition c env m z key child b.start u
  clear : ∀ e ∈ u.trace.toList.drop b.start.trace.size, ∀ a, e.kind = .access a →
    ∀ cl ∈ b.cells, a.place.overlaps (b.starter.reached cl.cell) = false
  leaves : ∀ i cl, b.cells[i]? = some cl →
    let p := copyPlace (z, 0) i
    cl.family.Leaves (T cl.cell) cl.family.initialCopy cl.family.initialCopy
      (u.store.get? p) (u.store.get? p)

private theorem returned (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) (z : StrandId) (hz : z ∈ ids) :
    ∃ key child u, Returned c env T m b z key child u := by
  obtain ⟨child, key, current, member, fresh, complete⟩ := ready.wait.children z hz
  have done : child.completed = true := by
    have all := ready.ready
    unfold waitingAtJoin at all
    have h := List.find?_eq_none.mp all z hz
    simpa [current] using h
  obtain ⟨u, pos⟩ := complete done
  obtain ⟨t, seen, control, _⟩ := pos.control
  obtain ⟨_, ended, _, _, _, _, _, _, _, _, result, _⟩ := control
  obtain ⟨initial, starts, both⟩ := (facts.sites b ready.wait.launch).2 z key member fresh
  obtain ⟨_, v, _, _, _, _, _, _, _, clean, last⟩ :=
    both _ _ starts starts u pos.alone
  refine ⟨key, child, u, done, result, fresh, pos, ?_, ?_⟩
  · intro e he a ha cl hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have ok := clean e he a ha i _ (List.getElem?_eq_getElem hi)
    simp only [Cell.copyAccess, Bool.and_eq_true_iff] at ok
    simpa [Strand.reached] using ok.1
  · intro i cl hi
    have h := last t seen (ended.symm.trans done) i cl hi
    dsimp only at h ⊢
    rw [initial i cl hi] at h
    cases family : cl.family with
    | op identity combine =>
      rw [family] at h
      obtain ⟨d, hd, eq, _⟩ := h
      exact ⟨d, hd, eq, eq⟩
    | mark value =>
      rw [family] at h
      rcases h with ⟨eq, _⟩ | ⟨eq, _⟩
      · exact .inl ⟨eq, eq⟩
      · exact .inr ⟨eq, eq⟩

private theorem typedCopy {f : Family} {U : Owned → Prop} {value : Option Held}
    (law : f.Lawful U) (mark : ∀ v, f = .mark v → U v)
    (leaves : f.Leaves U f.initialCopy f.initialCopy value value) :
    f.Holds U value ∧ (value = none ∨ ∃ v, value = some (.owned v) ∧ U v) := by
  cases f with
  | op identity combine =>
    obtain ⟨d, hd, eq, _⟩ := leaves
    rw [eq]
    have typed := law.2.1 identity d law.1 hd
    exact ⟨typed, .inr ⟨_, rfl, typed⟩⟩
  | mark v =>
    refine ⟨trivial, ?_⟩
    rcases leaves with ⟨eq, _⟩ | ⟨eq, _⟩
    · exact .inr ⟨_, eq, mark v rfl⟩
    · exact .inl eq

private theorem lawful (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) (cl : Cell) (hc : cl ∈ b.cells) :
    cl.family.Lawful (T cl.cell) ∧
    cl.family.Holds (T cl.cell) (b.store.get? (b.starter.reached cl.cell)) := by
  obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, _, step, rest⟩ := launch
  exact facts.lawful _ _ _ _ _ _ _ _ _ _ ⟨pre, .step _ _ _ _ step rest⟩
    (List.mem_of_find?_eq_some current) run pending stack row hc

private theorem targetStorage {u : Machine P} {t : Strand P} {cl : Cell}
    (targets : b.Targets V den T) (hc : cl ∈ b.cells)
    (holds : t.reach.holding = b.starter.reach.holding) :
    MemberStorage u t (b.starter.reached cl.cell) := by
  have write := ((targets.2 cl hc).2 _ (writeAt _ _)).2.1
  have admit : (Access.mk .write (b.starter.reached cl.cell) false false).admitted
      b.starter.writes = true := (Bool.and_eq_true_iff.mp write).2
  unfold MemberStorage
  cases root : (b.starter.reached cl.cell).root with
  | binding => trivial
  | state o =>
    rw [holds]
    simp only [Access.admitted, root, Strand.writes, StrandReach.writeHolding] at admit
    split at admit
    · simp at admit
    · exact List.contains_iff_mem.mp admit
  | constant | frozen | word => simp [Access.admitted, root] at admit

/-- Machine facts over the interval ending immediately before reduction.
The isolated side only needs to preserve a target with no access to it. -/
private structure Interval (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (m : Machine P) (b : MemberSite P) (ids : List StrandId) (y : StrandId)
    (st : Strand P) : Prop where
  id : st.id = y
  frames : ∃ fs, st.frames = b.frame :: fs
  reach : st.reach = b.starter.reach
  bound : ∀ cl ∈ b.cells, PlaceAgrees b.start.store b.store (b.starter.reached cl.cell)
  separate : ∀ cl ∈ b.cells, ∀ z ∈ ids, ∀ name,
    (b.starter.reached cl.cell).root ≠ .binding (z, 0) name
  active : ∀ z ∈ ids, (z, 0) ∈ m.store.acts
  copies : ∀ z ∈ ids, ∀ i, OutsidePreserves c env b.start m z (copyPlace (z, 0) i)
  internal : ∀ cl ∈ b.cells, ∀ u v s, Reaches c env b.start u → stepBy c env u s = some v →
    Reaches c env v m → y <+: u.originOf s →
    ¬ PlaceAgrees u.store v.store (b.starter.reached cl.cell) →
    Change V den m b ids (b.starter.reached cl.cell) (u.originOf s)
  solo : ∀ cl ∈ b.cells, ∀ z ∈ ids, ∀ u t,
    StepsAlone c env.solo z (fun _ => True) b.start u → u.strand? z = some t →
    (∀ e ∈ u.trace.toList.drop b.start.trace.size, ∀ a, e.kind = .access a →
      a.place.overlaps (b.starter.reached cl.cell) = false) →
    t.reach.holding = b.starter.reach.holding ∧
      PlaceAgrees u.store b.start.store (b.starter.reached cl.cell)

private theorem inputs (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n)
    (interval : Interval c env V den m b ids y st) : JoinAvailable c env T m y st b ids := by
  have targets := (facts.sites b ready.wait.launch).1
  have resources : m.exhausted env = false := by
    simp [Machine.exhausted]
    exact fun x _ _ => facts.inexhaustible x.id x.steps
  refine ⟨ready.live, resources, ready.wait.current, interval.id, ready.running,
    ready.wait.pending, ready.wait.waiting, interval.frames, interval.reach, ?_, ?_, ?_⟩
  · simpa only [Strand.reached, interval.reach] using targets.1
  · intro cl hc
    have outside : OutsidePreserves c env b.start m y (b.starter.reached cl.cell) :=
      ready.targets cl hc _ (writeAt _ _)
    have same := protectedTarget facts ready.wait.launch outside (interval.internal cl hc)
      (by
        intro z hz kept
        obtain ⟨key, child, u, h⟩ := returned facts ready z hz
        obtain ⟨t, seen, _, compare⟩ := h.position.control
        obtain ⟨holds, intact⟩ := interval.solo cl hc z hz u t h.position.alone seen
          (fun e he a ha => h.clear e he a ha cl hc)
        exact chain (compare _ (targetStorage targets hc holds) kept) intact)
    have agree := chain same (interval.bound cl hc)
    obtain ⟨law, contents⟩ := lawful facts ready.wait.launch cl hc
    simp only [Strand.reached, Strand.writes, interval.reach]
    refine ⟨law, ?_, agree, interval.separate cl hc, ?_⟩
    · rw [← atPlace agree] at contents
      exact contents
    · intro a ha
      apply defined _ ((targets.2 cl hc).2 a ha).2.1
      rw [atTarget ha]
      exact agree
  · intro z hz
    obtain ⟨key, child, u, h⟩ := returned facts ready z hz
    refine ⟨interval.active z hz, child, key, u, h.done, h.result, h.newKey, h.position, ?_⟩
    intro i cl hi
    have hc := List.mem_of_getElem? hi
    obtain ⟨t, _, _, compare⟩ := h.position.control
    have eq := atPlace (compare _ (by trivial) (interval.copies z hz i))
    refine ⟨eq, ?_⟩
    rw [eq]
    apply typedCopy (lawful facts ready.wait.launch cl hc).1 _ (h.leaves i cl hi)
    intro v family
    have mark := (targets.2 cl hc).1
    rw [family] at mark
    exact mark.1

end
end JoinProtection
end Kernel
