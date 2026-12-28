import Whitefoot.CallProof.RangeElements
import Whitefoot.CallProof.RowApart

/-!
# The entries of one parameter are apart at each running frame [EFF-5]

A row may name two paths at one parameter, one of them written. EFF-5 compares
them at each call, though one argument supplies both, unless they overlap at
every position (`comparedPairs`). `ownEntriesApart` says that they then select
places apart at each frame of the function (`OwnEntriesApart`), a range past
the length included. The premises are those of `rowApartSound`, and the
induction is the same (`Setting.apart`), but that a call needs nothing of its
caller's row: the two paths go on from one argument, so their roots are one
and the caller's row separates neither from the other (`separated_alone`).
-/

namespace Kernel
namespace CallProof

open Joins RowComparison RowOperands StateProof.ComparedCalls

variable {T K C P : Type}

section
variable {tc : TypeCells T} {v w : Valuation} {s u : Store}

/-! ## A range below the length, read alike in two stores -/

/-- Steps read alike from one selection, the first ending in a range: what
stands before the range is one selection, and the ends have the same values. -/
theorem below_alike {many : Bool} {ss us : List (StepR T)} {t : T} {lo hi : Sym} {z y : Sel}
    (shapes : SameFrom many (ss ++ [.range t lo hi]) us) (vals : SamePositions v w (ss ++ [.range t lo hi]) us)
    (elems : many = true → ∃ b es, z = .elems b es) (nd : .deref ∉ ss)
    (hz : z.RootsIn fun R => s.root? R = u.root? R) (h : stepsFrom tc v s z ss = some y) :
    ∃ us' t' lo' hi', us = us' ++ [.range t' lo' hi'] ∧ us'.length = ss.length ∧ v lo = w lo' ∧ v hi = w hi' ∧
      (t = t' ∨ ∃ b es, y = .elems b es) ∧ y.RootsIn fun R => s.root? R = u.root? R := by
  unfold SamePositions at vals
  induction ss generalizing us z many with
  | nil =>
    rw [List.nil_append] at shapes vals
    obtain rfl : z = y := Option.some.inj h
    cases us with
    | nil => cases shapes
    | cons b us =>
      obtain ⟨here, after⟩ := shapes
      cases us with
      | cons => cases after
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
        cases b with
        | range t' lo' hi' =>
          simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
          refine ⟨[], t', lo', hi', rfl, rfl, vals.1, vals.2, ?_, hz⟩
          rcases here with shape | ⟨many, _⟩
          · simp only [StepR.shape, StepR.range.injEq, and_true] at shape
            exact .inl shape
          · exact .inr (elems many)
        | _ =>
          exfalso
          rcases here with shape | ⟨_, both⟩
          · simp only [StepR.shape, reduceCtorEq] at shape
          · cases both
  | cons a ss ih =>
    rw [List.cons_append] at shapes vals
    cases us with
    | nil => cases shapes
    | cons b us =>
      obtain ⟨here, after⟩ := shapes
      simp only [List.map_cons, List.cons.injEq] at vals
      obtain ⟨x, formed, rest⟩ := from_cons h
      have ne : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
      obtain ⟨us', t', lo', hi', eq, len, more⟩ := ih after vals.2
        (fun many => many_elems many (formation_sel formed)) (fun mem => nd (List.mem_cons_of_mem _ mem))
        (step_roots hz ne (formation_sel formed)) rest
      exact ⟨b :: us', t', lo', hi', congrArg (b :: ·) eq, congrArg Nat.succ len, more⟩

/-- What a range holds below the length, taken of a selection or of one that
begins with it, in two stores that agree at its roots. -/
theorem rangeBelow_alike {y y' x : Sel} {t t' : T} {lo hi : Nat} (same : t = t' ∨ ∃ b es, y = .elems b es)
    (roots : y.RootsIn fun R => s.root? R = u.root? R) (pre : y.IsPrefix y')
    (h : y.rangeBelow tc s t lo hi = some x) :
    ∃ x', y'.rangeBelow tc u t' lo hi = some x' ∧ x.places ⊆ x'.places := by
  cases y with
  | one q =>
    cases y' with
    | elems => exact pre.elim
    | one q' =>
      obtain rfl : q = q' := pre
      obtain rfl : t = t' := same.resolve_right fun ⟨_, _, e⟩ => by cases e
      have root := roots.1 q List.mem_cons_self
      have words : ∀ i, wordAt s q i = wordAt u q i := fun i => by
        unfold wordAt
        rw [get_congr (p := q.below [i]) root]
      have desc : descriptor s q = descriptor u q := by simp only [descriptor, words]
      refine ⟨x, ?_, fun _ h => h⟩
      simp only [Sel.rangeBelow] at h ⊢
      rw [← desc]
      exact h
  | elems b es =>
    cases y' with
    | one => exact pre.elim
    | elems b' es' =>
      obtain ⟨rfl, ⟨rest, rfl⟩, _⟩ := pre
      simp only [Sel.rangeBelow] at h ⊢
      split at h
      · cases h
      · rename_i plain
        cases h
        refine ⟨_, ite_eq_right plain, ?_⟩
        show (es.drop lo).take (hi - lo) ⊆ ((es ++ rest).drop lo).take (hi - lo)
        rw [List.drop_append, List.take_append]
        exact List.subset_append_left _ _

/-! ## Two locations of one root -/

variable [DecidableEq T]

/-- A path that ends in a range past the length holds the same below it, read
by steps of the same shapes and values in a store that agrees at its root. -/
theorem standsBelow_alike {a b : ActId} {r r' : SRoot} {ts us : List (StepR T)} {x : Sel}
    (h : (⟨r, ts⟩ : RPlace T).StandsBelow tc v s a x) (shapes : SameShapes ts us) (vals : SamePositions v w ts us)
    (root : ∀ z, rootSel s a r = some z → rootSel u b r' = some z ∧ z.RootsIn fun R => s.root? R = u.root? R) :
    ∃ x', (⟨r', us⟩ : RPlace T).StandsBelow tc w u b x' ∧ x.places ⊆ x'.places := by
  obtain ⟨front, t, lo, hi, z, eq, hz, cut⟩ := h
  have eq : ts = front ++ [.range t lo hi] := eq
  subst eq
  obtain ⟨nd, y, hy, steps⟩ := steps_of_stands hz
  obtain ⟨_, agree⟩ := root y hy
  obtain ⟨us', t', lo', hi', rfl, len, eLo, eHi, same, roots⟩ :=
    below_alike (from_shapes shapes false) vals (fun no => by cases no) nd agree steps
  have front_ := shapes_take shapes front.length
  have vals_ := positions_take vals front.length
  rw [List.take_left, ← len, List.take_left] at front_ vals_
  have there := stands_alike hz front_ vals_ root
  obtain ⟨x', hx', sub⟩ := rangeBelow_alike same roots (Sel.IsPrefix.refl z) cut
  rw [eLo, eHi] at hx'
  exact ⟨x', ⟨us', t', lo', hi', z, rfl, there, hx'⟩, sub⟩

variable {val : Valuation} {entry st : Store} {act : ActId} {targets : Nat × String → Option Sel}
  {pr : Query T → Bool}

/-- Of two locations that answers other than the rows' separate, each place the
first selects, or holds below the length, is apart from the other's and covers
no storage a part of the other ends at. -/
theorem locations_beside (cells : LawfulCells tc) (held : heldWellFormed st act = true)
    (yes : ∀ q, q.isApart = false → pr q = true → q.holds tc val entry act = true) {l r : Loc T} {x : Sel} {p : Place}
    (judged : judgeLoc tc (noApart pr) l r = .disjoint ∨ judgeLoc tc (noApart pr) r l = .disjoint)
    (hx : LocStands tc val st act targets l x ∨ l.belowLength tc val st act targets = some x) (mem : p ∈ x.places) :
    (∀ y, (LocStands tc val st act targets r y ∨ r.belowLength tc val st act targets = some y) → ∀ q ∈ y.places,
      p.overlaps q = false) ∧
    ∀ c z, c.CutOf r → r.known.hasDeref = false → r.targetHeld tc val st act targets = true →
      LocStands tc val st act targets c z → p.covers z.storage = false := by
  have yes' : ∀ q, q.isApart = false → noApart pr q = true → q.holds tc val entry act = true :=
    fun q no h => yes q no (Bool.and_eq_true_iff.mp h).2
  have silent : ∀ {p q : RPlace T}, noApart pr (.apart p q) = true ∨ noApart pr (.apart q p) = true → False :=
    fun h => h.elim (fun h => Bool.false_ne_true h) fun h => Bool.false_ne_true h
  have says : RowSays tc (noApart pr) val st act :=
    ⟨fun _ _ _ h _ => (silent h).elim, fun _ _ _ h _ => (silent h).elim⟩
  have facts : RowFacts tc (noApart pr) val entry st act :=
    ⟨cells, held, yes', fun _ _ _ _ h => (silent (.inl h)).elim⟩
  have clear : RowsClear tc (noApart pr) val st act := fun _ _ _ _ _ h => (silent h).elim
  rcases hx with hx | hx
  · refine ⟨fun y hy q hq => ?_, fun c z cut known target hz => ?_⟩
    · rcases hy with hy | hy
      · have apart : x.Apart y := by
          rcases judged with h | h
          · exact ViewsProof.locationsApart facts h hx.held hy.held hx.target hy.target hx.select hy.select
          · exact (ViewsProof.locationsApart facts h hy.held hx.held hy.target hx.target hy.select hx.select).swap
        exact apart.beside.1 p mem q hq
      · have no := (below_apart cells held yes' says judged.symm hy hq).1 x (.inl hx) p mem
        rw [Place.overlaps, Bool.or_comm]
        exact no
    · exact clears_places (ViewsProof.cutClears facts clear judged.symm cut known target hz.held hz.target hx.held
        hx.target hz.select hx.select) p mem
  · exact below_apart cells held yes' says judged hx mem

end

section
variable [DecidableEq T] [TypeSys T] [ContractReads K]

/-- A function's row holds no two places of one root apart. -/
theorem rowApart_same {self : Boundary T K} {o : OverlapAt T} {p q : RPlace T} (h : p.root = q.root) :
    rowApart self o p q = false := by
  obtain ⟨rp, ps⟩ := p
  obtain ⟨rq, qs⟩ := q
  obtain rfl : rp = rq := h
  unfold rowApart coversApart
  cases rp <;> simp [statesApart]

/-- Two locations of one root are separated by answers other than the row's. -/
theorem separated_alone {self : Boundary T K} {o : OverlapAt T} {val : Valuation} {entry : Store} {act : ActId}
    {l r : Loc T} (sep : SeparatedByTrue o.tc (o.withRow self).pr val entry act l r)
    (root : l.known.root = r.known.root) :
    ∃ ans : Query T → Bool, (∀ q, q.isApart = false → ans q = true → q.holds o.tc val entry act = true) ∧
      judgeLoc o.tc (noApart ans) l r = .disjoint := by
  obtain ⟨ans, true_, judged⟩ := sep
  refine ⟨ans, fun q no yes => (true_ q yes).2 no, (judgeLoc_says judged).resolve_right ?_⟩
  rintro ⟨n, m, h | h⟩
  · have yes : rowApart self o (l.known.take n) (r.known.take m) = true := (true_ _ h).1
    exact Bool.false_ne_true ((rowApart_same (p := l.known.take n) (q := r.known.take m) root).symm.trans yes)
  · have yes : rowApart self o (r.known.take m) (l.known.take n) = true := (true_ _ h).1
    exact Bool.false_ne_true ((rowApart_same (p := r.known.take m) (q := l.known.take n) root.symm).symm.trans yes)

/-! ## From a call to the activation it begins -/

variable {ok : String → Prop} {og o : OverlapAt T} {vg v : Valuation} {S s : Store} {ga a : ActId}
  {tg : Nat × String → Option Sel} {callee : Boundary T K} {ch : String → CodePath}

omit [DecidableEq T] [TypeSys T] in
theorem extend_root (l : Loc T) (us : List (StepR T)) : (l.extend us).known.root = l.known.root := by
  cases l <;> rfl

omit [DecidableEq T] [TypeSys T] in
theorem extend_inj {l : Loc T} {us vs : List (StepR T)} (h : l.extend us = l.extend vs) : us = vs := by
  have h := congrArg Loc.allSteps h
  rw [extend_steps, extend_steps] at h
  exact List.append_cancel_left h

/-- What the callee's path at parameter `x` selects lies among what the
caller's location `l` does: whole, a range past the length included, and at
each cut of it. -/
structure Shown (og : OverlapAt T) (vg : Valuation) (S : Store) (ga : ActId) (tg : Nat × String → Option Sel)
    (o : OverlapAt T) (v : Valuation) (s : Store) (a : ActId) (x : String) (ts : List (StepR T)) (l : Loc T) : Prop where
  known : l.known.hasDeref = false
  target : l.targetHeld og.tc vg S ga tg = true
  whole : ∀ X, ((⟨.refParam x, ts⟩ : RPlace T).Stands o.tc v s a X ∨
      (⟨.refParam x, ts⟩ : RPlace T).StandsBelow o.tc v s a X) →
    ∃ X', (LocStands og.tc vg S ga tg l X' ∨ l.belowLength og.tc vg S ga tg = some X') ∧ X.places ⊆ X'.places
  parts : ∀ k z, (⟨.refParam x, ts.take k⟩ : RPlace T).Stands o.tc v s a z →
    ∃ c z', c.CutOf l ∧ LocStands og.tc vg S ga tg c z' ∧ z.storage = z'.storage

/-- The path the call compares for an entry of the callee's row shows what the
entry's own path selects, and goes on from the argument's location. -/
theorem Linked.shown {args : List CallArg} (L : Linked ok og vg S ga tg callee args o v s a ch) {e : Entry}
    (he : e ∈ callee.row) (kept : ok e.root) {ts : List (StepR T)} {u : Sel}
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (hu : rootSel s a (.refParam e.root) = some u) :
    ∃ x ∈ callAccesses callee args, ∃ l, x.declared = some e.steps ∧ x.access.write = (e.cat == .writes) ∧
      og.resolve (ch e.root) = some l ∧ ∀ l', og.resolve x.access.path = some l' →
        Shown og vg S ga tg o v s a e.root ts l' ∧ l'.known.root = l.known.root := by
  obtain ⟨⟨paths, arg⟩, roots, selects⟩ := L.passed _ _ e.root u (row_cover he) rfl hu
  obtain ⟨l, u', hl, held, target, sel, pre⟩ := selects kept
  have mem := L.chosen _ _ arg
  unfold Boundary.argument at arg
  obtain ⟨i, found, supplied⟩ := Option.bind_eq_some_iff.mp arg
  refine ⟨CallEffect.mk i ⟨e.cat == .writes, { ch e.root with
    steps := (ch e.root).steps ++ e.steps.map (substStep callee args) }⟩ (some e.steps), ?_, l, rfl, rfl, hl,
    fun l' hl' => ?_⟩
  · unfold callAccesses Boundary.substRow
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
    simp only [found, supplied]
    exact List.mem_map.mpr ⟨ch e.root, mem, rfl⟩
  have as_ : ComparedAs callee args ch (e.cat == .writes) ⟨.refParam e.root, e.steps⟩
      { ch e.root with steps := (ch e.root).steps ++ e.steps.map (substStep callee args) } := .row e he
  obtain ⟨us, eq, shapes, nd, go, _⟩ := L.goes as_ (row_cover he) rfl res hu hl held target sel pre hl'
  obtain ⟨_, l₀, us₀, hl₀, eq₀, _, vals⟩ := L.steps _ _ _ e.root ts l' as_ (row_cover he) rfl res hl'
  obtain rfl : l = l₀ := Option.some.inj (hl.symm.trans hl₀)
  obtain rfl : us = us₀ := extend_inj (eq.symm.trans eq₀)
  subst eq
  refine ⟨⟨extend_known held nd, (ViewsProof.targetHeld_extend l us).trans target, fun X hX => ?_, fun k z hz => ?_⟩,
    extend_root l us⟩
  · rcases hX with hX | ⟨front, t, lo, hi, z, eq, hz, cut⟩
    · obtain ⟨X', held', target', sel', pX⟩ := go ts.length X (by rw [List.take_length]; exact hX)
      rw [from_length shapes, List.take_length] at held' target' sel'
      exact ⟨X', .inl ⟨held', target', sel'⟩, pX.places_subset⟩
    · have eq : ts = front ++ [.range t lo hi] := eq
      subst eq
      obtain ⟨z', held', target', sel', pz⟩ := go front.length z (by rw [List.take_left]; exact hz)
      obtain ⟨nd', y, hy, steps⟩ := steps_of_stands hz
      obtain rfl : u = y := Option.some.inj (hu.symm.trans hy)
      have elems : l.endsMany = true → ∃ b es, u = .elems b es := fun many => by
        obtain ⟨b, es, rfl⟩ := location_many many sel
        cases u with
        | one => cases pre
        | elems b' es' => exact ⟨b', es', rfl⟩
      obtain ⟨us', t', lo', hi', rfl, len, eLo, eHi, same, rootsz⟩ := below_alike shapes vals elems nd' roots steps
      obtain ⟨X', hX', sub⟩ := rangeBelow_alike same rootsz pz cut
      rw [eLo, eHi, L.cells] at hX'
      rw [← len, List.take_left] at held' target' sel'
      rw [← extend_append]
      exact ⟨X', .inr (below_of ⟨held', target', sel'⟩ hX'), sub⟩
  · obtain ⟨z', held', target', sel', pz⟩ := go k z hz
    exact ⟨_, z', cut_extend l us k, ⟨held', target', sel'⟩, (prefix_base pz).2⟩

/-- The judgment of the call that began an activation keeps the entries of its
row at one parameter apart in the store in question. -/
theorem Linked.ownEntries {self : Boundary T K} {E : Store} {site : CallSite}
    (L : Linked ok og vg S ga tg callee site.args o v s a ch) (cells : LawfulCells og.tc)
    (held : heldWellFormed S ga = true) (named : ∀ e ∈ callee.row, ok e.root)
    (accepted : eff5Check (og.withRow self) callee site = none)
    (trues : ∀ {e e' : CallEffect} {l r : Loc T},
      (e, e') ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) →
      (e.access.write || e'.access.write) = true → og.resolve e.access.path = some l →
      og.resolve e'.access.path = some r → judgeLoc og.tc (og.withRow self).pr l r = .disjoint →
      SeparatedByTrue og.tc (og.withRow self).pr vg E ga l r) : OwnEntriesApart callee o v s a := by
  rintro x _ _ xs ys ⟨e, he, e', he', root, root', rfl, rfl, no, no', hxs, hys⟩ write X hX p hp
  obtain ⟨u, hu⟩ : ∃ u, rootSel s a (.refParam x) = some u := by
    rcases hX with hX | ⟨_, _, _, _, _, _, hz, _⟩
    · obtain ⟨_, u, hu, _⟩ := steps_of_stands hX
      exact ⟨u, hu⟩
    · obtain ⟨_, u, hu, _⟩ := steps_of_stands hz
      exact ⟨u, hu⟩
  obtain ⟨d, hd, l, dd, wd, hl, one⟩ := L.shown he (named e he) (ts := xs) (u := u) (by rw [root]; exact hxs)
    (by rw [root]; exact hu)
  obtain ⟨d', hd', l', dd', wd', hl', two⟩ := L.shown he' (named e' he') (ts := ys) (u := u)
    (by rw [root']; exact hys) (by rw [root']; exact hu)
  rw [root] at hl one
  rw [root'] at hl' two
  obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
  rw [← wd, ← wd'] at write
  have finish : ∀ {l₁ l₂ : Loc T}, og.resolve d.access.path = some l₁ → og.resolve d'.access.path = some l₂ →
      (SeparatedByTrue og.tc (og.withRow self).pr vg E ga l₁ l₂ ∨
        SeparatedByTrue og.tc (og.withRow self).pr vg E ga l₂ l₁) →
      (∀ Y, ((⟨.refParam x, ys⟩ : RPlace T).Stands o.tc v s a Y ∨
          (⟨.refParam x, ys⟩ : RPlace T).StandsBelow o.tc v s a Y) → ∀ q ∈ Y.places, p.overlaps q = false) ∧
        ∀ k z, (⟨.refParam x, ys.take k⟩ : RPlace T).Stands o.tc v s a z → p.covers z.storage = false := by
    intro l₁ l₂ h₁ h₂ sep
    obtain ⟨shown, r₁⟩ := one l₁ h₁
    obtain ⟨shown', r₂⟩ := two l₂ h₂
    have roots : l₁.known.root = l₂.known.root := r₁.trans r₂.symm
    obtain ⟨ans, yes, judged⟩ : ∃ ans : Query T → Bool,
        (∀ q, q.isApart = false → ans q = true → q.holds og.tc vg E ga = true) ∧
          (judgeLoc og.tc (noApart ans) l₁ l₂ = .disjoint ∨ judgeLoc og.tc (noApart ans) l₂ l₁ = .disjoint) := by
      rcases sep with sep | sep
      · obtain ⟨ans, yes, judged⟩ := separated_alone sep roots
        exact ⟨ans, yes, .inl judged⟩
      · obtain ⟨ans, yes, judged⟩ := separated_alone sep roots.symm
        exact ⟨ans, yes, .inr judged⟩
    obtain ⟨X', hX', sub⟩ := shown.whole X hX
    obtain ⟨others, parts⟩ := locations_beside cells held yes judged hX' (sub hp)
    refine ⟨fun Y hY q hq => ?_, fun k z hz => ?_⟩
    · obtain ⟨Y', hY', sub'⟩ := shown'.whole Y hY
      exact others Y' hY' q (sub' hq)
    · obtain ⟨c, z', cut, stands, same⟩ := shown'.parts k z hz
      rw [same]
      exact parts c z' cut shown'.known shown'.target stands
  have ok_ : (eff5Check (og.withRow self) callee site).isNone = true := by
    rw [accepted]
    rfl
  rcases own_compared (fs := footprint callee site.args) (ks := keySetReads site) hd hd'
      (.inr ⟨_, _, dd, dd', no, no'⟩) with pair | pair
  · obtain ⟨l₁, l₂, h₁, h₂, judged⟩ := disjoint_locations (ViewsProof.compared_apart ok_ pair write)
    exact finish h₁ h₂ (.inl (trues pair write h₁ h₂ judged))
  · have write' : (d'.access.write || d.access.write) = true := by
      rw [Bool.or_comm]
      exact write
    obtain ⟨l₂, l₁, h₂, h₁, judged⟩ := disjoint_locations (ViewsProof.compared_apart ok_ pair write')
    exact finish h₁ h₂ (.inr (trues pair write' h₂ h₁ judged))

/-- The entries' separation at one node of a function and store, from that at
another where the paths and the referents are the same (`covers_transfer`). -/
theorem own_transfer {self : Boundary T K} {o₀ : OverlapAt T} {v₀ : Valuation} {s₀ : Store} {a₀ : ActId}
    (H : OwnEntriesApart self o₀ v₀ s₀ a₀) (cells : o.tc = o₀.tc)
    (alike : ∀ w c x ts, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      o.resolve c = some (.path ⟨.refParam x, ts⟩) →
      ∃ us, o₀.resolve c = some (.path ⟨.refParam x, us⟩) ∧ SameShapes ts us ∧ SamePositions v v₀ ts us)
    (refs : ∀ w c x u, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      rootSel s a (.refParam x) = some u →
      rootSel s₀ a₀ (.refParam x) = some u ∧ u.RootsIn fun R => s.root? R = s₀.root? R) :
    OwnEntriesApart self o v s a := by
  rintro x v' w' xs ys ⟨e, he, e', he', rfl, root', hv, hw, no, no', hxs, hys⟩ write X hX p hp
  have cover : (e'.cat == .writes, (⟨.refParam e.root, e'.steps⟩ : CodePath)) ∈ comparedCovers self := by
    rw [← root']
    exact row_cover he'
  obtain ⟨xs', hxs', shapes, vals⟩ := alike _ _ e.root xs (row_cover he) rfl hxs
  obtain ⟨ys', hys', shapes', vals'⟩ := alike _ _ e.root ys cover rfl hys
  have root : ∀ z, rootSel s a (.refParam e.root) = some z →
      rootSel s₀ a₀ (.refParam e.root) = some z ∧ z.RootsIn fun R => s.root? R = s₀.root? R :=
    fun z hz => refs _ _ e.root z (row_cover he) rfl hz
  rw [cells] at hX ⊢
  have whole : ∀ {ts us : List (StepR T)}, SameShapes ts us → SamePositions v v₀ ts us → ∀ Z,
      ((⟨.refParam e.root, ts⟩ : RPlace T).Stands o₀.tc v s a Z ∨
        (⟨.refParam e.root, ts⟩ : RPlace T).StandsBelow o₀.tc v s a Z) →
      ∃ Z', ((⟨.refParam e.root, us⟩ : RPlace T).Stands o₀.tc v₀ s₀ a₀ Z' ∨
        (⟨.refParam e.root, us⟩ : RPlace T).StandsBelow o₀.tc v₀ s₀ a₀ Z') ∧ Z.places ⊆ Z'.places := by
    intro ts us shapes vals Z hZ
    rcases hZ with hZ | hZ
    · exact ⟨Z, .inl (stands_alike hZ shapes vals root), fun _ h => h⟩
    · obtain ⟨Z', hZ', sub⟩ := standsBelow_alike hZ shapes vals root
      exact ⟨Z', .inr hZ', sub⟩
  obtain ⟨X', hX', sub⟩ := whole shapes vals X hX
  obtain ⟨others, parts⟩ :=
    H e.root v' w' xs' ys' ⟨e, he, e', he', rfl, root', hv, hw, no, no', hxs', hys'⟩ write X' hX' p (sub hp)
  refine ⟨fun Y hY q hq => ?_, fun k z hz =>
    parts k z (stands_alike hz (shapes_take shapes' k) (positions_take vals' k) root)⟩
  obtain ⟨Y', hY', sub'⟩ := whole shapes' vals' Y hY
  exact others Y' hY' q (sub' hq)

end

/-! ## Along an execution -/

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {ms : Nat → Machine P} {p : Nat}

/-- `Setting.apart` of the entries of one parameter. -/
theorem Setting.own {e : EntryCall T} (H : Setting prog c r env e ms p) {q : Nat} {act : ActId} {fn : String}
    (began : Began prog r c env ms q act fn) : q ≤ p → InUse c env ms p act →
    ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (i : Nat) (f : Fn T K) (b : BodyView T),
      RunningFrame c env (ms q) s st fr → fr.act = act → AtNode prog r fr.point fn i f b → i ∈ reachableVertices b →
      OwnEntriesApart f.boundary (r.states fn i) (r.val (ms q) fr) ((ms q).store.recall (ms p).store act) act := by
  induction began with
  | @start n fn f b at₀ =>
    intro path used s st fr i f' b' run same at' reached
    obtain rfl := Option.some.inj (at₀.fn.symm.trans at'.fn)
    obtain rfl := Option.some.inj (at₀.body.symm.trans at'.body)
    have here : InUse c env ms p fr.act := by
      rw [same]
      exact used
    have referents := (H.passed.called _ here n s st fr fn i f b path run rfl at').2.2 same
    rw [same] at referents
    have made := H.made fn f b at₀
    have kept := H.passed.entry used fn f b at₀
    refine own_transfer ((entry_linked made kept).ownEntries (E := (Machine.start c : Machine P).store)
      (by rw [← made.cells]; exact H.cells _ _) kept.1 (fun w hw => .inl ⟨w, hw, rfl⟩) made.judged
      fun _ _ _ _ judged => ⟨(e.state.withRow (Boundary.outside : Boundary T K)).pr, fun q yes =>
        ⟨yes, fun no => made.answers q (own_answer no yes)⟩, judged⟩)
      (H.paths.cells _ _ _ _) ?_ (same_referents referents)
    intro w cv x ts mem root res
    obtain ⟨us, res', shapes⟩ := covers_alike H.paths at₀.fn at₀.body reached (entry_reachable b) mem root res
    exact ⟨us, res', shapes,
      ((H.kept _ (H.run.reaches path (Nat.le_refl _))).1 s st fr fn i f b run at').2.2 same w cv x ts us mem res res'⟩
  | @call j n s₀ st₀ g act gn k gf gb site _ begins at₀ reached₀ node after _ =>
    intro path used s st fr i f b run same at' reached
    subst same
    have lt : j < p := Nat.lt_of_lt_of_le after path
    have on : Reaches c env (ms (j + 1)) (ms p) := H.run.reaches lt (Nat.le_refl _)
    obtain ⟨held, ch, linked⟩ := H.linked begins at₀ reached₀ node after path used run at' reached
    have passes := (H.laid.node at₀.fn at₀.body reached₀).2
    rw [fn_name at₀.fn] at passes
    obtain ⟨callee, resolved, judged⟩ := accepted_call passes node
    obtain rfl : f.boundary = callee := Option.some.inj ((boundary_of at'.fn).symm.trans resolved)
    exact linked.ownEntries (E := (ms j).store) (H.cells _ _) held (fun w hw => .inl ⟨w, hw, rfl⟩) judged
      fun mem write hl hr sep => H.answers _ (.strand s₀) _ begins.step on s₀ st₀ g gn k gf gb site
        _ _ _ _ _ begins.running at₀ node resolved mem write hl hr sep
  | @member j n s₀ st₀ g act gn k gf gb before begins at₀ reached₀ node after ih =>
    intro path used s st fr i f b run same at' reached
    subst same
    obtain rfl := Option.some.inj (at₀.fn.symm.trans at'.fn)
    obtain rfl := Option.some.inj (at₀.body.symm.trans at'.body)
    have lt : j < p := Nat.lt_of_lt_of_le after path
    have I := ih (Nat.le_of_lt lt) (InUse.before used begins lt) s₀ st₀ g k gf gb
      begins.running rfl at₀ reached₀
    refine own_transfer I (H.paths.cells _ _ _ _) ?_
      (same_referents
        ((H.passed.called _ used n s st fr gn i gf gb path run rfl at').2.1 j s₀ st₀ g k begins after at₀ node))
    intro w cv x ts mem root res
    obtain ⟨us, res', shapes⟩ := covers_alike H.paths at₀.fn at₀.body reached reached₀ mem root res
    exact ⟨us, res', shapes, ((H.kept _ (H.run.reaches path (Nat.le_refl _))).1 s st fr gn i gf gb run at').2.1 _ s₀ st₀ g
      _ k w cv x ts us begins (H.run.reaches after path) at₀ node mem res res'⟩

/-- The entries of a function's row that EFF-5 compares at one parameter are
apart at each running frame of it, under the premises of `RowApartSound`. -/
theorem ownEntriesApart {e : EntryCall T} (H : Setting prog c r env e ms p) :
    OwnEntriesApartHoldsAt c env prog r (ms p) := by
  intro s st fr fn i f running site hf
  obtain ⟨began, f', b, at_, reached⟩ := H.laid.began H.paths.selfTail H.run running site
  obtain rfl := Option.some.inj (hf.symm.trans at_.fn)
  have used : InUse c env ms p fr.act := by
    obtain ⟨_, _, here, _, _, rest, frames⟩ := running
    exact ⟨st, List.mem_of_find?_eq_some here, fr, by rw [frames]; exact List.mem_cons_self, .self⟩
  exact own_transfer (H.own began (Nat.le_refl _) used s st fr i f b running rfl at_ reached) rfl
    (fun _ _ _ ts _ _ res => ⟨ts, res, rfl, rfl⟩)
    fun _ _ _ _ _ _ hu => ⟨by rw [rootSel_recall]; exact hu,
      fun _ _ => (recall_self _).symm, fun _ _ => (recall_self _).symm⟩

end

end CallProof
end Kernel
