import Whitefoot.Modules.Graph

/-! # Package and row closure of a successfully formed graph -/

namespace Kernel.Modules

theorem modId_eq_of_beq {a b : ModId} (h : (a == b) = true) : a = b := by
  rcases a with ⟨p1, q1⟩
  rcases b with ⟨p2, q2⟩
  have h2 : (p1 == p2 && q1 == q2) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  rw [h2.1, h2.2]

theorem modId_beq_refl (a : ModId) : (a == a) = true := by
  rcases a with ⟨p1, q1⟩
  exact (show (p1 == p1 && q1 == q1) = true by simp)

instance : LawfulBEq ModId where
  eq_of_beq h := modId_eq_of_beq h
  rfl := modId_beq_refl _

end Kernel.Modules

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
        cases e : q.root <;> simp only [e] at he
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
    simp only [List.filterMap_cons, root, show (Root.pkg == Root.pkg) = true from rfl, ↓reduceIte]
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
        simp [selectRow, h, retained hs rs]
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
        simp only [Bool.and_eq_true] at he
        obtain ⟨h1,h2⟩ := he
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
      · simpa [selectRow, registered, e, hx] using ih.cons_cons r.path.comps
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
      simp only [Bool.and_eq_true] at he
      have hg := req _ (List.contains_iff_mem.mp he.2)
      constructor
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hx
          split at e
          next hr =>
            cases e
            apply step r (List.mem_cons_self ..) hg a ha
            cases h : a.1.root <;> rw [h] at hr <;> first | rfl | contradiction
          · contradiction
        · exact req _ hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hg
        · exact sel _ hx
    · exact ⟨req, sel⟩

theorem Rows.fresh {prev : Paths} (h : Rows p w d prev rs) {r : Row} (hr : r ∈ rs) :
    r.path.comps ∉ prev := by
  induction h with
  | nil => contradiction
  | cons _ hn _ _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hn
    · exact fun hm => ih hr (List.mem_append.mpr (Or.inl hm))

/-- A dependency requested in the suffix has already been selected or
still lies in the prefix. In either case the request remains in the scan. -/
private theorem scan_deps {prev : Paths} (h : Rows p w d prev rs) (seeds : Paths)
    {r : Row} (hr : r ∈ rs) (hm : r.path.comps ∈ (scan rs seeds).2)
    {a : Path × Site} (ha : a ∈ r.deps) (hp : a.1.root = .pkg) :
    a.1.comps ∈ (scan rs seeds).1 ∧
      (a.1.comps ∈ prev ∨ a.1.comps ∈ (scan rs seeds).2) := by
  induction h with
  | nil => contradiction
  | @cons prev s ss root hn hd tail ih =>
    change r.path.comps ∈ (selectRow s (scan ss seeds)).2 at hm
    change a.1.comps ∈ (selectRow s (scan ss seeds)).1 ∧
      (a.1.comps ∈ prev ∨ a.1.comps ∈ (selectRow s (scan ss seeds)).2)
    unfold selectRow at hm ⊢
    split at hm
    next yes =>
      rw [ite_eq_left yes]
      rcases List.mem_cons.mp hr with he | hr
      · subst r
        have hdep := hd a ha
        simp only [Edge, hp] at hdep
        exact ⟨List.mem_append.mpr (Or.inl (List.mem_filterMap.mpr
          ⟨a, ha, by simp [hp, show (Root.pkg == Root.pkg) = true from rfl]⟩)), Or.inl hdep⟩
      · have ne : r.path.comps ≠ s.path.comps :=
          fun e => tail.fresh hr (by simp [e])
        obtain ⟨req, rest⟩ := ih hr ((List.mem_cons.mp hm).resolve_left ne)
        refine ⟨List.mem_append.mpr (Or.inr req), ?_⟩
        simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_assoc] using rest
    next no =>
      rw [ite_eq_right no]
      have absent : s.path.comps ∉ (scan ss seeds).1 := by
        intro mem
        exact no (by simp [root, mem, show (Root.pkg == Root.pkg) = true from rfl])
      rcases List.mem_cons.mp hr with he | hr
      · subst r
        have reg := (scan_order ss seeds).subset hm
        obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp reg
        split at e
        · have eq := Option.some.inj e
          exact False.elim (tail.fresh hr (by simp [eq]))
        · contradiction
      · obtain ⟨req, rest⟩ := ih hr hm
        refine ⟨req, ?_⟩
        rcases rest with h | h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · rw [List.mem_singleton.mp h] at req
            exact False.elim (absent req)
        · exact Or.inr h

theorem std_closed {r : Row} {a : Path × Site} (hg : graphFormation p p.stdRoot = .ok w)
    (hr : r ∈ (p.graphAt p.stdRoot).rows) (hm : r.path.comps ∈ stdClose p seeds)
    (ha : a ∈ r.deps) : a.1.root = .pkg ∧ a.1.comps ∈ stdClose p seeds := by
  obtain ⟨hroot, hb, rows, binds⟩ := graph_ok hg
  have valid := rows_ok (rows _ hroot)
  have he := valid.edge hr ha
  unfold Edge at he
  have hp : a.1.root = .pkg := by
    cases e : a.1.root <;> simp only [e] at he
    · rfl
    · exact False.elim (he.1 rfl)
    · obtain ⟨t, ht, _⟩ := he
      have h := (binds _ _ _ ht).1
      simp [Program.boundPackage, hb rfl] at h
  exact ⟨hp, (scan_deps valid seeds hr hm ha hp).2.resolve_left (by simp)⟩

/-! ## From graph edges to bound units -/

private theorem std_only (h : graphFormation p p.stdRoot = .ok w) : w.order = [p.stdRoot] := by
  have hb := (graph_ok h).2.1 rfl
  unfold graphFormation at h
  obtain ⟨v, hv, he⟩ := bind_ok h
  dsimp only at he
  split at he
  · contradiction
  change Formed.ok v = Formed.ok w at he
  cases he
  unfold walk at hv
  obtain ⟨f, hf, hl⟩ := bind_ok hv
  unfold openGraph at hf
  split at hf
  · contradiction
  next g hg =>
    split at hf
    · contradiction
    · cases hf
      simp only [Program.graphAt, hg, Option.getD_some] at hb
      rw [hb] at hl
      cases e : walkFuel p <;> simp [e, walkLoop] at hl
      cases hl
      rfl

private theorem listed_dep {m n : ModId} (hb : p.isBundleModule m = false)
    (hn : n ∈ p.deps m) :
    ∃ r ∈ (p.graphAt m.pkg).rows, r.path.comps = m.path ∧
      ∃ a ∈ r.deps, p.pathModule m.pkg a.1 = some n := by
  simp only [Program.deps, hb, Bool.false_eq_true, ↓reduceIte] at hn
  split at hn
  · contradiction
  next r hr =>
    have he := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact ⟨r, List.mem_of_find?_eq_some hr, he.2, List.mem_filterMap.mp hn⟩

def stdList (p : Program) (seeds : Paths) : List ModId :=
  (stdClose p seeds).map fun c => ⟨p.stdRoot, c⟩

private theorem std_dep {m n : ModId} (hs : ∃ z, stdFormation p (stdList p seeds) = .ok z)
    (hm : m ∈ stdList p seeds) (hb : p.isBundleModule m = false)
    (hn : n ∈ p.deps m) : n ∈ stdList p seeds := by
  obtain ⟨z, hz⟩ := hs
  unfold stdFormation at hz
  split at hz
  next he =>
    have empty := List.isEmpty_iff.mp he
    rw [empty] at hm
    contradiction
  obtain ⟨v, hv, _⟩ := bind_ok hz
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  obtain ⟨r, hr, hrp, a, ha, hn⟩ := listed_dep hb hn
  have hmem : r.path.comps ∈ stdClose p seeds := hrp.symm ▸ hc
  obtain ⟨hp, hdep⟩ := std_closed hv hr hmem ha
  simp only [Program.pathModule, hp, Program.rootPackage, Option.map_some, Option.some.injEq] at hn
  exact List.mem_map.mpr ⟨_, hdep, hn⟩

def ownList (p : Program) (w : Walk) : List ModId :=
  w.order.flatMap fun d => (registeredIn (p.graphAt d)).map fun c => ⟨d, c⟩

def listed (p : Program) (w : Walk) : Paths :=
  w.order.flatMap fun d => (p.graphAt d).rows.flatMap fun r =>
    r.deps.filterMap fun q => if q.1.root == .std then some q.1.comps else none

def libraries (p : Program) (root : DirId) (w : Walk) : List ModId :=
  if root == p.stdRoot then [] else stdList p (listed p w)

private theorem own_dep {m n : ModId} {root : DirId} (hg : graphFormation p root = .ok w)
    (hb : p.isBundleModule m = false) (hm : m ∈ ownList p w) (hn : n ∈ p.deps m) :
    n ∈ ownList p w ++ libraries p root w := by
  obtain ⟨_, _, rows, binds⟩ := graph_ok hg
  obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
  obtain ⟨r, hr, _, a, ha, he⟩ := listed_dep hb hn
  have edge := (rows_ok (rows d hd)).edge hr ha
  change Edge p w d ([] ++ registeredIn (p.graphAt d)) a.1 at edge
  change p.pathModule d a.1 = some n at he
  simp only [List.nil_append, Edge] at edge
  unfold Program.pathModule at he
  cases e : a.1.root with
  | pkg =>
    simp only [e, Program.rootPackage, Option.map_some, Option.some.injEq] at he
    simp only [e] at edge
    exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨_, edge, he⟩⟩))
  | std =>
    simp only [e, Program.rootPackage, Option.map_some, Option.some.injEq] at he
    simp only [e] at edge
    have hrn : root ≠ p.stdRoot := by
      intro eq
      subst root
      rw [std_only hg] at hd
      exact edge.1 (List.mem_singleton.mp hd)
    have seed : a.1.comps ∈ listed p w :=
      List.mem_flatMap.mpr ⟨d, hd, List.mem_flatMap.mpr ⟨r, hr,
        List.mem_filterMap.mpr ⟨a, ha, by simp [e, show (Root.std == Root.std) = true from rfl]⟩⟩⟩
    apply List.mem_append.mpr
    right
    simp only [libraries, beq_iff_eq, hrn, ↓reduceIte]
    have mem : a.1.comps ∈ stdClose p (listed p w) :=
      seed_selected (rs := (p.graphAt p.stdRoot).rows) seed edge.2
    exact List.mem_map.mpr ⟨_, mem, he⟩
  | ident name =>
    simp only [e] at edge
    obtain ⟨t, ht, hc⟩ := edge
    obtain ⟨hbound, horder⟩ := binds d name t ht
    simp only [e, Program.rootPackage, hbound, Option.map_some, Option.some.injEq] at he
    exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨t, horder, List.mem_map.mpr ⟨_, hc, he⟩⟩))
  | here => simp [e, Program.rootPackage] at he

private theorem bundle_ne_std {files : List FileId} (h : p.main = .bundle files) :
    p.stdRoot ≠ p.ownRoot := by
  cases hs : p.stdRoot <;> simp [Program.ownRoot, h, hs]

/-- A reference outside its module reads a module with an interface.
In a bundle, even a dependency of a selected library module stays in
the library. -/
theorem foreign_module {u : BoundUnit} {m n : ModId} (hu : boundUnit p = .ok u)
    (hm : m ∈ u.modules) (allowed : p.mayName m n = true) (ne : n ≠ m) :
    p.isBundleModule n = false := by
  cases main : p.main with
  | graph => simp [Program.isBundleModule, main]
  | bundle files =>
    have dep : n ∈ p.deps m := by simpa [Program.mayName, ne] using allowed
    rw [boundUnit, main] at hu
    obtain ⟨rs, _, hu⟩ := bind_ok hu
    obtain ⟨z, hs, hu⟩ := bind_ok hu
    obtain ⟨_, _, hu⟩ := bind_ok hu
    cases hu
    change m ∈ (⟨p.ownRoot, []⟩ : ModId) :: stdList p (bundleSeeds p rs) at hm
    have lib : n.pkg = p.stdRoot := by
      cases hb : p.isBundleModule m with
      | true =>
        simp only [Program.deps, hb, ↓reduceIte] at dep
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp dep
        rfl
      | false =>
        have mem := (List.mem_cons.mp hm).resolve_left (by
          intro eq; subst m; simp [Program.isBundleModule, main] at hb)
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp (std_dep ⟨z, hs⟩ mem hb dep)
        rfl
    apply Bool.eq_false_iff.mpr
    intro bundle
    rw [Program.isBundleModule, main] at bundle
    have eq : n = ⟨p.ownRoot, []⟩ := modId_eq_of_beq bundle
    subst n
    exact bundle_ne_std main lib.symm

/-- A module a record actually names and may name belongs to the unit.
Only the bundle's own module needs the written occurrence as evidence. -/
theorem selected {u : BoundUnit} {m n : ModId} (hu : boundUnit p = .ok u)
    (hm : m ∈ u.modules) (hn : p.mayName m n = true)
    (written : p.isBundleModule m = true → ∃ f ∈ p.recordsOf m, n ∈ recordModules p m f) :
    n ∈ u.modules := by
  simp only [Program.mayName, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hn
  rcases hn with rfl | hn
  · exact hm
  unfold boundUnit at hu
  cases hmain : p.main with
  | bundle files =>
    simp only [hmain] at hu
    obtain ⟨rs, hrs, hu⟩ := bind_ok hu
    obtain ⟨z, hs, hu⟩ := bind_ok hu
    obtain ⟨recs, _, hu⟩ := bind_ok hu
    change Formed.ok _ = Formed.ok u at hu
    cases hu
    change m ∈ (⟨p.ownRoot, []⟩ : ModId) :: stdList p (bundleSeeds p rs) at hm
    change n ∈ (⟨p.ownRoot, []⟩ : ModId) :: stdList p (bundleSeeds p rs)
    by_cases hb : p.isBundleModule m = true
    · obtain ⟨f, hf, hrec⟩ := written hb
      simp only [Program.isBundleModule, hmain, beq_iff_eq] at hb
      subst m
      have bm : p.isBundleModule ⟨p.ownRoot, []⟩ = true := by simp [Program.isBundleModule, hmain]
      simp only [moduleRecords, bm, ↓reduceIte] at hrs
      cases hx : p.recordsOf ⟨p.ownRoot, []⟩ with
      | nil => rw [hx] at hf; contradiction
      | cons first rest =>
        simp only [hx, Formed.ok.injEq] at hrs
        subst rs
        rw [hx] at hf
        simp only [Program.deps, bm, ↓reduceIte] at hn
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
        have seed : c ∈ bundleSeeds p (first :: rest) := List.mem_filterMap.mpr
          ⟨_, List.mem_flatMap.mpr ⟨_, hf, hrec⟩, by simp⟩
        simp only [Program.registered, hmain, beq_iff_eq, bundle_ne_std hmain, ↓reduceIte] at hc
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨c, seed_selected (rs := (p.graphAt p.stdRoot).rows) seed hc, rfl⟩)
    · have mem := (List.mem_cons.mp hm).resolve_left (by
        intro e; subst m; exact hb (by simp [Program.isBundleModule, hmain]))
      exact List.mem_cons_of_mem _ (std_dep ⟨z, hs⟩ mem (by simpa using hb) hn)
  | graph root =>
    simp only [hmain] at hu
    obtain ⟨v, hg, hu⟩ := bind_ok hu
    obtain ⟨z, hs, hu⟩ := bind_ok hu
    obtain ⟨recs, _, hu⟩ := bind_ok hu
    change Formed.ok _ = Formed.ok u at hu
    cases hu
    change m ∈ ownList p v ++ libraries p root v at hm
    change n ∈ ownList p v ++ libraries p root v
    have hb : p.isBundleModule m = false := by simp [Program.isBundleModule, hmain]
    rcases List.mem_append.mp hm with hm | hm
    · exact own_dep hg hb hm hn
    · apply List.mem_append.mpr
      right
      change stdFormation p (libraries p root v) = .ok z at hs
      unfold libraries at hm hs ⊢
      split at hm
      next e => contradiction
      next e =>
        rw [ite_eq_right e] at hs ⊢
        exact std_dep ⟨z, hs⟩ hm hb hn

/-- A successful traversal read the records of every input module. -/
theorem ok_mapM {α β : Type} {g : α → Formed β} {xs : List α} {ys : List β}
    (h : xs.mapM g = .ok ys) : ∀ x ∈ xs, ∃ y, g x = .ok y := by
  letI : LawfulMonad Formed := LawfulMonad.mk' _
    (id_map := by intro α x; cases x <;> rfl)
    (pure_bind := by intros; rfl)
    (bind_assoc := by intro α β γ x f k; cases x <;> rfl)
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨_, hbs, _⟩ := bind_ok h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb⟩
    · exact ih hbs x hx

theorem interface_present {m : ModId} {rs : List FileId}
    (hb : p.isBundleModule m = false) (h : moduleRecords p m = .ok rs) :
    m.interfaceFile ∈ p.recordsOf m := by
  have present : ((p.host.files.filter (·.1 == m.dir)).map (·.2)).contains "module.wfm" = true := by
    simp only [moduleRecords, hb, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h
    · contradiction
    · rename_i ok
      simpa using ok
  simp only [Program.recordsOf, hb, Bool.false_eq_true, ↓reduceIte, present]
  exact List.mem_append_left _ List.mem_cons_self

/-- A lookup across module boundaries reads an interface recorded by
the bound unit. In a bundle only other library modules can be imported,
even when the host lists additional files at the bundle's root. -/
theorem imported_interface {u : BoundUnit} {m n : ModId} (hu : boundUnit p = .ok u)
    (hm : m ∈ u.modules) (hn : n ∈ u.modules) (different : n ≠ m)
    (allowed : p.mayName m n = true) : n.interfaceFile ∈ p.recordsOf n := by
  unfold boundUnit at hu
  cases main : p.main with
  | graph root =>
    simp only [main] at hu
    obtain ⟨_, _, hu⟩ := bind_ok hu
    obtain ⟨_, _, hu⟩ := bind_ok hu
    obtain ⟨_, recs, hu⟩ := bind_ok hu
    cases hu
    obtain ⟨_, ok⟩ := ok_mapM recs n hn
    obtain ⟨_, records, _⟩ := bind_ok ok
    exact interface_present (by simp [Program.isBundleModule, main]) records
  | bundle files =>
    simp only [main] at hu
    obtain ⟨rs, _, hu⟩ := bind_ok hu
    obtain ⟨z, hs, hu⟩ := bind_ok hu
    obtain ⟨_, recs, hu⟩ := bind_ok hu
    change Formed.ok _ = Formed.ok u at hu
    cases hu
    have std : n ∈ stdList p (bundleSeeds p rs) := by
      by_cases own : m = ⟨p.ownRoot, []⟩
      · subst m
        exact (List.mem_cons.mp hn).resolve_left different
      · have dep : n ∈ p.deps m := by
          simpa [Program.mayName, different] using allowed
        exact std_dep ⟨z, hs⟩ ((List.mem_cons.mp hm).resolve_left own)
          (by simp [Program.isBundleModule, main, own]) dep
    obtain ⟨_, ok⟩ := ok_mapM recs n std
    obtain ⟨_, records, _⟩ := bind_ok ok
    apply interface_present _ records
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp std
    have ne : (⟨p.stdRoot, c⟩ : ModId) ≠ ⟨p.ownRoot, []⟩ :=
      fun h => bundle_ne_std main (congrArg ModId.pkg h)
    simp [Program.isBundleModule, main, ne]

end Kernel.Modules.Selection
