import Whitefoot.Modules.Graph

/-! # Package and row closure of a successfully formed graph -/

namespace Kernel.Modules.Selection

variable {p : Program} {w : Walk} {d : DirId}

theorem bind_ok {α β : Type} {x : Formed α} {k : α → Formed β} {b : β}
    (h : x >>= k = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | reject _ | input _ => contradiction

/-! ## The package walk

Each stack frame records the already visited bindings of its graph. For
a name it has not visited yet the same lookup starts at the remaining
bindings. Every recorded destination is already in the package order. -/

private def pending (p : Program) (d : DirId) (bs : List Binding) (n : String) : Option DirId :=
  match bs.find? (·.name == n) with
  | none => none
  | some b => match reach p d b with
    | .ok t => some t
    | _ => none

private def Visited (p : Program) (ds : List DirId) (d : DirId) (bs : List (String × DirId)) : Prop :=
  ∀ n t, bs.lookup n = some t → p.boundPackage d n = some t ∧ t ∈ ds

private def FrameOk (p : Program) (ds : List DirId) (f : Frame) : Prop :=
  Visited p ds f.dir f.reached ∧
  ∀ n, f.reached.lookup n = none → p.boundPackage f.dir n = pending p f.dir f.rest n

private def WalkOk (p : Program) (w : Walk) : Prop :=
  ∀ d bs, (d, bs) ∈ w.binds → Visited p w.order d bs

private theorem fresh {f : Frame} (h : openGraph p d = .ok f) (ds : List DirId) :
    FrameOk p ds f := by
  unfold openGraph at h
  split at h
  · contradiction
  next g hg =>
    split at h
    · contradiction
    · cases h
      constructor
      · intro n t e
        contradiction
      · intro n _
        simp only [Program.boundPackage, Program.graphAt, hg, Option.getD_some, pending]
        rfl

private theorem lookup_snoc (bs : List (String × DirId)) (n x : String) (t : DirId) :
    (bs ++ [(x, t)]).lookup n =
      match bs.lookup n with
      | some u => some u
      | none => if x == n then some t else none := by
  induction bs with
  | nil =>
    by_cases h : x = n
    · subst x; simp [List.lookup]
    · have he : (n == x) = false := by simpa using Ne.symm h
      simp [List.lookup, h, he]
  | cons b bs ih =>
    rcases b with ⟨a,u⟩
    simp only [List.cons_append, List.lookup_cons]
    cases n == a
    · exact ih
    · rfl

private theorem advance {ds ds' : List DirId} {b : Binding} {bs : List Binding}
    {rs : List (String × DirId)} {t : DirId}
    (hf : FrameOk p ds ⟨d, b :: bs, rs⟩) (hr : reach p d b = .ok t)
    (inc : ∀ x ∈ ds, x ∈ ds') (ht : t ∈ ds') :
    FrameOk p ds' ⟨d, bs, rs ++ [(b.name, t)]⟩ := by
  have step (n : String) (hn : rs.lookup n = none) :
      p.boundPackage d n = if b.name == n then some t else pending p d bs n := by
    have e := hf.2 n hn
    change p.boundPackage d n = pending p d (b :: bs) n at e
    cases he : b.name == n <;> simpa [pending, List.find?, he, hr] using e
  constructor
  · intro n u e
    change (rs ++ [(b.name, t)]).lookup n = some u at e
    rw [lookup_snoc] at e
    cases hn : rs.lookup n with
    | some v =>
      have hv : v = u := by simpa [hn] using e
      subst v
      exact ⟨(hf.1 n u hn).1, inc _ (hf.1 n u hn).2⟩
    | none =>
      cases he : b.name == n <;> simp [hn, he] at e
      subst u
      exact ⟨by simpa [he] using step n hn, ht⟩
  · intro n e
    change (rs ++ [(b.name, t)]).lookup n = none at e
    rw [lookup_snoc] at e
    cases hn : rs.lookup n with
    | some v => simp [hn] at e
    | none =>
      cases he : b.name == n
      · simpa [he] using step n hn
      · simp [hn, he] at e

private theorem loop_ok {fuel : Nat} {stack : List Frame} {v : Walk}
    (h : walkLoop p fuel stack w = .ok v) (hw : WalkOk p w)
    (hs : ∀ f ∈ stack, FrameOk p w.order f) :
    WalkOk p v ∧ ∀ x ∈ w.order, x ∈ v.order := by
  induction fuel generalizing stack w with
  | zero =>
    cases stack with
    | nil => simp only [walkLoop, Formed.ok.injEq] at h; subst v; exact ⟨hw, fun _ hx => hx⟩
    | cons => simp [walkLoop] at h
  | succ fuel ih =>
    cases stack with
    | nil => simp only [walkLoop, Formed.ok.injEq] at h; subst v; exact ⟨hw, fun _ hx => hx⟩
    | cons f fs =>
      obtain ⟨d, rest, rs⟩ := f
      have hf := hs _ (List.mem_cons_self ..)
      have tail : ∀ g ∈ fs, FrameOk p w.order g := fun g hg => hs g (List.mem_cons_of_mem _ hg)
      cases rest with
      | nil =>
        simp only [walkLoop] at h
        refine ih (w := { w with binds := w.binds ++ [(d, rs)] }) h ?_ tail
        intro a bs hab
        simp only [List.mem_append, List.mem_singleton] at hab
        rcases hab with hab | hab
        · exact hw a bs hab
        · cases hab; exact hf.1
      | cons b bs =>
        simp only [walkLoop] at h
        split at h
        · contradiction
        · contradiction
        next t ht =>
          split at h
          · contradiction
          split at h
          · contradiction
          split at h
          next seen =>
            refine ih h hw ?_
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact advance hf ht (fun _ hx => hx) (List.contains_iff_mem.mp seen)
            · exact tail g hg
          next =>
            split at h
            next g hg =>
              have inc : ∀ x ∈ w.order, x ∈ w.order ++ [t] :=
                fun _ hx => List.mem_append.mpr (Or.inl hx)
              have lift {a : DirId} {l : List (String × DirId)} (hv : Visited p w.order a l) :
                  Visited p (w.order ++ [t]) a l :=
                fun n u e => ⟨(hv n u e).1, inc _ (hv n u e).2⟩
              obtain ⟨ok, ext⟩ := ih h (fun a l hl => lift (hw a l hl)) (by
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz
                · exact fresh hg _
                rcases List.mem_cons.mp hz with rfl | hz
                · exact advance hf ht inc (by simp)
                · exact ⟨lift (tail z hz).1, (tail z hz).2⟩)
              exact ⟨ok, fun x hx => ext x (inc x hx)⟩
            · contradiction
            · contradiction

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    {x : α} {y : β} (h : xs.lookup x = some y) : (x, y) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    rcases a with ⟨u, v⟩
    by_cases e : u = x
    · subst u; simp [List.lookup] at h; subst v; exact List.mem_cons_self ..
    · have he : (x == u) = false := by simpa using Ne.symm e
      exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup_cons, he] using h))

private theorem bound_ok (hw : WalkOk p w) {n : String} {t : DirId} (h : w.bound d n = some t) :
    p.boundPackage d n = some t ∧ t ∈ w.order := by
  unfold Walk.bound at h
  cases e : w.binds.lookup d with
  | none => simp [e] at h
  | some bs => exact hw d bs (lookup_mem e) n t (by simpa [e] using h)

private theorem walk_ok (h : walk p d = .ok w) : WalkOk p w ∧ d ∈ w.order ∧
    (d = p.stdRoot → (p.graphAt d).bindings = []) := by
  unfold walk at h
  obtain ⟨f, hf, hl⟩ := bind_ok h
  obtain ⟨ok, inc⟩ := loop_ok hl (by intro a l hm; contradiction)
    (by intro g hg; obtain rfl := List.mem_singleton.mp hg; exact fresh hf _)
  refine ⟨ok, inc d (by simp), ?_⟩
  intro hd
  unfold openGraph at hf
  split at hf
  · contradiction
  next g hg =>
    simp only [Program.graphAt, hg, Option.getD_some]
    cases he : g.bindings with
    | nil => rfl
    | cons b bs => simp [formFailure, hd, he] at hf

private theorem no_failure {α β : Type} {xs : List α} {f : α → Option β}
    (h : xs.findSome? f = none) : ∀ a ∈ xs, f a = none := by
  simpa using h

theorem graph_ok (h : graphFormation p d = .ok w) :
    d ∈ w.order ∧ (d = p.stdRoot → (p.graphAt d).bindings = []) ∧
    (∀ a ∈ w.order, rowsFailure p w a (p.graphAt a).rows [] = none) ∧
    ∀ a n t, w.bound a n = some t → p.boundPackage a n = some t ∧ t ∈ w.order := by
  unfold graphFormation at h
  obtain ⟨v, hv, he⟩ := bind_ok h
  obtain ⟨ok, hm, std⟩ := walk_ok hv
  dsimp only at he
  split at he
  · contradiction
  next hn =>
    change Formed.ok v = Formed.ok w at he
    cases he
    refine ⟨hm, std, ?_, fun _ _ _ h => bound_ok ok h⟩
    intro a ha
    have h := no_failure hn a ha
    split at h
    · contradiction
    · assumption

/-! ## Row facts from the graph judgment -/

abbrev Paths := List (List String)

def Edge (p : Program) (w : Walk) (d : DirId) (prev : Paths) (q : Path) : Prop :=
  match q.root with
  | .pkg => q.comps ∈ prev
  | .std => d ≠ p.stdRoot ∧ q.comps ∈ registeredIn (p.graphAt p.stdRoot)
  | .ident n => ∃ t, w.bound d n = some t ∧ q.comps ∈ registeredIn (p.graphAt t)
  | .here => False

private theorem edges {prev : Paths} {r : Row} {qs : List (Path × Site)} {seen : List Path}
    (h : depFailure p w d prev r qs seen = none) :
    ∀ a ∈ qs, Edge p w d prev a.1 := by
  induction qs generalizing seen with
  | nil => simp
  | cons a qs ih =>
    rcases a with ⟨q, s⟩
    simp only [depFailure] at h
    split at h
    · contradiction
    next he =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · split at he
        · contradiction
        split at he
        · contradiction
        change Edge p w d prev q
        unfold Edge
        cases e : q.root <;> rw [e] at he
        · split at he
          · exact List.contains_iff_mem.mp (by assumption)
          · contradiction
        · split at he
          · contradiction
          next hd =>
            split at he
            · exact ⟨by simpa using hd, List.contains_iff_mem.mp (by assumption)⟩
            · contradiction
        · split at he
          · contradiction
          next t ht =>
            split at he
            · exact ⟨t, ht, List.contains_iff_mem.mp (by assumption)⟩
            · contradiction
        · contradiction
      · exact ih h b hb

inductive Rows (p : Program) (w : Walk) (d : DirId) : Paths → List Row → Prop
  | nil (prev) : Rows p w d prev []
  | cons {prev r rs} : r.path.root = .pkg → r.path.comps ∉ prev →
      (∀ a ∈ r.deps, Edge p w d prev a.1) →
      Rows p w d (prev ++ [r.path.comps]) rs → Rows p w d prev (r :: rs)

theorem rows_ok {rs : List Row} {prev : Paths} (h : rowsFailure p w d rs prev = none) :
    Rows p w d prev rs := by
  induction rs generalizing prev with
  | nil => exact .nil _
  | cons r rs ih =>
    simp only [rowsFailure] at h
    split at h
    · contradiction
    next he =>
      split at he
      · contradiction
      · contradiction
      · contradiction
      next e =>
        split at he
        · contradiction
        next hn =>
          exact .cons e (fun hm => hn (List.contains_iff_mem.mpr hm)) (edges he) (ih h)

theorem Rows.edge {rs : List Row} {prev : Paths} (h : Rows p w d prev rs)
    {r : Row} (hr : r ∈ rs) {a : Path × Site} (ha : a ∈ r.deps) :
    Edge p w d (prev ++ (rs.filterMap fun x =>
      if x.path.root == .pkg then some x.path.comps else none)) a.1 := by
  induction h with
  | nil => contradiction
  | @cons prev s ss root _he deps _tail ih =>
    simp only [List.filterMap_cons, root, BEq.refl, ↓reduceIte, Option.toList_some]
    rcases List.mem_cons.mp hr with rfl | hr
    · have he := deps a ha
      unfold Edge at *
      cases e : a.1.root <;> rw [e] at he
      · exact List.mem_append.mpr (Or.inl he)
      · exact he
      · exact he
      · exact he
    · simpa only [List.append_assoc, List.singleton_append] using ih hr

/-! ## The reverse selection pass -/

def registered (rs : List Row) : Paths :=
  rs.filterMap fun x => if x.path.root == .pkg then some x.path.comps else none

def scan (rs : List Row) (seeds : Paths) := rs.foldr selectRow (seeds, [])

variable {rs : List Row} {seeds : Paths} {c : List String}

theorem retained (h : c ∈ seeds) (rs : List Row) : c ∈ (scan rs seeds).1 := by
  induction rs with
  | nil => exact h
  | cons r rs ih =>
    change c ∈ (selectRow r (scan rs seeds)).1
    unfold selectRow
    split
    · exact List.mem_append.mpr (Or.inr ih)
    · exact ih

theorem seed_selected (hs : c ∈ seeds) (hr : c ∈ registered rs) : c ∈ (scan rs seeds).2 := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    change c ∈ (selectRow r (scan rs seeds)).2
    obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hr
    rcases List.mem_cons.mp hx with rfl | hx
    · split at he
      next h =>
        cases he
        have hm := List.contains_iff_mem.mpr (retained hs rs)
        simp [selectRow, h, hm, retained hs rs]
      · contradiction
    · have h := ih (List.mem_filterMap.mpr ⟨x, hx, he⟩)
      unfold selectRow
      split
      · exact List.mem_cons_of_mem _ h
      · exact h

/-- No hypothesis on row formation: even the decision to check a faulty
library graph has to depend only on a registered seed. -/
theorem scan_empty (rs : List Row) (seeds : Paths) :
    (scan rs seeds).2 = [] ↔ ∀ x ∈ seeds, x ∉ registered rs := by
  constructor
  · intro h x hx hr
    have hm := seed_selected hx hr
    rw [h] at hm
    contradiction
  · intro h
    suffices scan rs seeds = (seeds, []) by rw [this]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hs : scan rs seeds = (seeds, []) := ih (by
        intro x hx hr
        obtain ⟨s, hm, he⟩ := List.mem_filterMap.mp hr
        exact h x hx (List.mem_filterMap.mpr ⟨s, List.mem_cons_of_mem _ hm, he⟩))
      change selectRow r (scan rs seeds) = _
      rw [hs]
      unfold selectRow
      split
      next he =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true.mp he
        exact False.elim (h _ (List.contains_iff_mem.mp h2)
          (List.mem_filterMap.mpr ⟨r, List.mem_cons_self .., by simp [h1]⟩))
      · rfl

theorem scan_order (rs : List Row) (seeds : Paths) :
    (scan rs seeds).2.Sublist (registered rs) := by
  induction rs with
  | nil => exact .slnil
  | cons r rs ih =>
    change (selectRow r (scan rs seeds)).2.Sublist _
    cases e : r.path.root == .pkg
    · simpa [selectRow, registered, e] using ih
    · by_cases hx : r.path.comps ∈ (scan rs seeds).1
      · simpa [selectRow, registered, e, hx] using ih.cons₂ r.path.comps
      · simpa [selectRow, registered, e, hx] using ih.cons r.path.comps

/-- Every selected path is forced by the seeds and dependencies. -/
theorem scan_least (good : List String → Prop) (hs : ∀ x ∈ seeds, good x)
    (step : ∀ r ∈ rs, good r.path.comps → ∀ a ∈ r.deps, a.1.root = .pkg → good a.1.comps) :
    (∀ x ∈ (scan rs seeds).1, good x) ∧ (∀ x ∈ (scan rs seeds).2, good x) := by
  induction rs with
  | nil => exact ⟨hs, by simp [scan]⟩
  | cons r rs ih =>
    obtain ⟨req, sel⟩ := ih (fun s hm => step s (List.mem_cons_of_mem _ hm))
    change (∀ x ∈ (selectRow r (scan rs seeds)).1, _) ∧ (∀ x ∈ (selectRow r (scan rs seeds)).2, _)
    unfold selectRow
    split
    next he =>
      have hg := req _ (List.contains_iff_mem.mp (Bool.and_eq_true.mp he).2)
      constructor
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hx
          split at e
          next hr =>
            cases e
            apply step r (List.mem_cons_self ..) hg a ha
            cases h : a.1.root <;> simp [h] at hr ⊢
          · contradiction
        · exact req _ hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hg
        · exact sel _ hx
    · exact ⟨req, sel⟩

end Kernel.Modules.Selection
