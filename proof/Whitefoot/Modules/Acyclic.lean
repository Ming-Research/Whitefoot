module

public import Whitefoot.Modules.Selection
public import Whitefoot.Modules.Statements

/-! # The module graph of a formed unit is acyclic (part L13)

Every module of a formed unit has a rank that each row dependency lowers:
its package's place in the order in which the walk finishes packages, then
its row's place in its graph. A row lists only earlier rows of its own
graph. The walk finishes a bound package before the package that binds it,
because it refuses a binding to a package it is still visiting. The
standard library binds no package and lists no `std` module, so it ranks
below every other package. -/

@[expose] public section


namespace Kernel.Modules.Acyclic

open Selection

variable {p : Program} {w : Walk} {d : DirId}

/-! ## Places in a list -/

/-- The first place of an element, or the length of a list without it. -/
def place {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, a => if x = a then 0 else place xs a + 1

theorem place_lt {α : Type} [DecidableEq α] {xs : List α} (ys : List α) {a b : α}
    (ha : a ∈ xs) (hb : b ∉ xs) : place (xs ++ ys) a < place (xs ++ ys) b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    have nb : x ≠ b := fun e => hb (e ▸ List.mem_cons_self)
    have rest : b ∉ xs := fun m => hb (List.mem_cons_of_mem _ m)
    simp only [List.cons_append, place, ite_eq_right nb]
    by_cases e : x = a
    · rw [ite_eq_left e]
      exact Nat.succ_pos _
    · rw [ite_eq_right e]
      have inside : a ∈ xs := (List.mem_cons.mp ha).resolve_left (fun h => e h.symm)
      exact Nat.succ_lt_succ (ih inside rest)

/-! ## The walk finishes a bound package first -/

/-- Each graph's bindings reach only packages finished before it. -/
def Finished : List DirId → List (DirId × List (String × DirId)) → Prop
  | _, [] => True
  | before, (d, bs) :: rest => (∀ t ∈ bs.map (·.2), t ∈ before) ∧ Finished (before ++ [d]) rest

theorem Finished.snoc {l : List (DirId × List (String × DirId))} {before : List DirId}
    {bs : List (String × DirId)} (h : Finished before l)
    (new : ∀ t ∈ bs.map (·.2), t ∈ before ++ l.map (·.1)) : Finished before (l ++ [(d, bs)]) := by
  induction l generalizing before with
  | nil => exact ⟨fun t ht => by simpa using new t ht, trivial⟩
  | cons a l ih =>
    obtain ⟨e, cs⟩ := a
    refine ⟨h.1, ih h.2 fun t ht => ?_⟩
    have old := new t ht
    simp only [List.map_cons, List.mem_append, List.mem_cons] at old
    simp only [List.mem_append, List.mem_singleton]
    rcases old with old | old | old
    · exact .inl (.inl old)
    · exact .inl (.inr old)
    · exact .inr old

theorem Finished.lower {l : List (DirId × List (String × DirId))} {before : List DirId}
    {bs : List (String × DirId)} {t : DirId} (h : Finished before l) (new : d ∉ before)
    (found : l.lookup d = some bs) (ht : t ∈ bs.map (·.2)) :
    place (before ++ l.map (·.1)) t < place (before ++ l.map (·.1)) d := by
  induction l generalizing before with
  | nil => cases found
  | cons a l ih =>
    obtain ⟨e, cs⟩ := a
    by_cases eq : d = e
    · subst eq
      simp only [List.lookup_cons, beq_self_eq_true] at found
      cases found
      exact place_lt _ (h.1 t ht) new
    · have ne : (d == e) = false := by simpa using eq
      simp only [List.lookup_cons, ne] at found
      have fresh : d ∉ before ++ [e] := by
        simp only [List.mem_append, List.mem_singleton]
        rintro (old | old)
        · exact new old
        · exact eq old
      have low := ih h.2 fresh found
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using low

/-- The packages reached from the graphs still being visited: each is
finished, or is the graph directly above on the stack (`above`). -/
def Visiting (done : List DirId) : List DirId → List Frame → Prop
  | _, [] => True
  | above, f :: fs => (∀ t ∈ f.reached.map (·.2), t ∈ done ∨ t ∈ above) ∧ Visiting done [f.dir] fs

theorem Visiting.more {done : List DirId} (x : DirId) {above : List DirId} {fs : List Frame}
    (h : Visiting done above fs) : Visiting (done ++ [x]) above fs := by
  induction fs generalizing above with
  | nil => trivial
  | cons f fs ih =>
    exact ⟨fun t ht => (h.1 t ht).imp_left fun m => List.mem_append.mpr (.inl m), ih h.2⟩

theorem Visiting.pop {done : List DirId} {fs : List Frame} (h : Visiting done [d] fs) :
    Visiting (done ++ [d]) [] fs := by
  cases fs with
  | nil => trivial
  | cons f fs =>
    exact ⟨fun t ht => .inl (List.mem_append.mpr (h.1 t ht)), Visiting.more d h.2⟩

theorem Visiting.weaken {done above : List DirId} {fs : List Frame} (h : Visiting done [] fs) :
    Visiting done above fs := by
  cases fs with
  | nil => trivial
  | cons f fs => exact ⟨fun t ht => (h.1 t ht).imp_right (fun m => nomatch m), h.2⟩

/-- The standard library's graph binds nothing in a package order. -/
def StdBindsNone (p : Program) (ds : List DirId) : Prop :=
  p.stdRoot ∈ ds → (p.graphAt p.stdRoot).bindings = []

theorem opened {f : Frame} (h : openGraph p d = .ok f) :
    f.dir = d ∧ f.reached = [] ∧ (d = p.stdRoot → (p.graphAt d).bindings = []) := by
  unfold openGraph at h
  split at h
  · contradiction
  next g hg =>
    split at h
    · contradiction
    next clean =>
      cases h
      refine ⟨rfl, rfl, fun hd => ?_⟩
      simp only [Program.graphAt, hg, Option.getD_some]
      cases he : g.bindings with
      | nil => rfl
      | cons b bs => simp [formFailure, hd, he] at clean

theorem loop_finished {fuel : Nat} {stack : List Frame} {v : Walk}
    (h : walkLoop p fuel stack w = .ok v) (fin : Finished [] w.binds)
    (visit : Visiting (w.binds.map (·.1)) [] stack)
    (known : ∀ x ∈ w.order, x ∈ w.binds.map (·.1) ∨ ∃ f ∈ stack, f.dir = x)
    (std : StdBindsNone p w.order) : Finished [] v.binds ∧ StdBindsNone p v.order := by
  induction fuel generalizing stack w with
  | zero =>
    cases stack with
    | nil => simp only [walkLoop, Formed.ok.injEq] at h; subst v; exact ⟨fin, std⟩
    | cons => simp [walkLoop] at h
  | succ fuel ih =>
    cases stack with
    | nil => simp only [walkLoop, Formed.ok.injEq] at h; subst v; exact ⟨fin, std⟩
    | cons f fs =>
      obtain ⟨d, rest, rs⟩ := f
      have top : ∀ t ∈ rs.map (·.2), t ∈ w.binds.map (·.1) :=
        fun t ht => (visit.1 t ht).resolve_right (fun m => nomatch m)
      cases rest with
      | nil =>
        simp only [walkLoop] at h
        refine ih (w := { w with binds := w.binds ++ [(d, rs)] }) h ?_ ?_ ?_ std
        · exact fin.snoc fun t ht => by simpa using top t ht
        · have popped := Visiting.pop visit.2
          simpa only [List.map_append, List.map_cons, List.map_nil] using popped
        · intro x hx
          rcases known x hx with old | ⟨g, hg, rfl⟩
          · exact .inl (by simp only [List.map_append, List.mem_append]; exact .inl old)
          · rcases List.mem_cons.mp hg with rfl | hg
            · exact .inl (by simp)
            · exact .inr ⟨g, hg, rfl⟩
      | cons b bs =>
        simp only [walkLoop] at h
        split at h
        · contradiction
        · contradiction
        next t ht =>
          split at h
          · contradiction
          next open_ =>
            simp only [Bool.or_eq_true, not_or, List.any_eq_true, beq_iff_eq, not_exists, not_and] at open_
            split at h
            · contradiction
            split at h
            next seen =>
              have done : t ∈ w.binds.map (·.1) := by
                rcases known t (List.contains_iff_mem.mp seen) with old | ⟨g, hg, eq⟩
                · exact old
                · rcases List.mem_cons.mp hg with rfl | hg
                  · exact absurd eq.symm open_.1
                  · exact absurd eq (open_.2 g hg)
              refine ih h fin ⟨?_, visit.2⟩ ?_ std
              · intro x hx
                simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
                  List.mem_singleton] at hx
                rcases hx with hx | rfl
                · exact .inl (top x hx)
                · exact .inl done
              · intro x hx
                rcases known x hx with old | ⟨g, hg, eq⟩
                · exact .inl old
                · rcases List.mem_cons.mp hg with rfl | hg
                  · exact .inr ⟨_, List.mem_cons_self, eq⟩
                  · exact .inr ⟨g, List.mem_cons_of_mem _ hg, eq⟩
            next =>
              split at h
              next g hg =>
                obtain ⟨dir, empty, none⟩ := opened hg
                refine ih h fin ⟨?_, ?_, visit.2⟩ ?_ ?_
                · intro x hx
                  rw [empty] at hx
                  cases hx
                · intro x hx
                  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
                    List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact .inl (top x hx)
                  · exact .inr (by rw [dir]; exact List.mem_singleton.mpr rfl)
                · intro x hx
                  rcases List.mem_append.mp hx with hx | hx
                  · rcases known x hx with old | ⟨k, hk, eq⟩
                    · exact .inl old
                    · rcases List.mem_cons.mp hk with rfl | hk
                      · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, eq⟩
                      · exact .inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), eq⟩
                  · exact .inr ⟨g, List.mem_cons_self, dir.trans (List.mem_singleton.mp hx).symm⟩
                · intro hx
                  rcases List.mem_append.mp hx with hx | hx
                  · exact std hx
                  · have eq := List.mem_singleton.mp hx
                    have bare := none eq.symm
                    rwa [← eq] at bare
              · contradiction
              · contradiction

theorem graph_finished (h : graphFormation p d = .ok w) :
    Finished [] w.binds ∧ StdBindsNone p w.order := by
  unfold graphFormation at h
  obtain ⟨v, hv, he⟩ := bind_ok h
  dsimp only at he
  split at he
  · contradiction
  change Formed.ok v = Formed.ok w at he
  cases he
  unfold walk at hv
  obtain ⟨f, hf, hl⟩ := bind_ok hv
  obtain ⟨dir, empty, none⟩ := opened hf
  refine loop_finished hl trivial ⟨?_, trivial⟩ ?_ ?_
  · intro x hx
    rw [empty] at hx
    cases hx
  · intro x hx
    exact .inr ⟨f, List.mem_cons_self, dir.trans (List.mem_singleton.mp hx).symm⟩
  · intro hx
    have eq := List.mem_singleton.mp hx
    have bare := none eq.symm
    rwa [← eq] at bare

/-! ## A row lists earlier rows of its graph -/

theorem row_before {rs : List Row} {before : Paths} (h : Rows p w d before rs) {r : Row} (hr : r ∈ rs)
    {a : Path × Site} (ha : a ∈ r.deps) (own : a.1.root = .pkg) :
    place (before ++ Selection.registered rs) a.1.comps < place (before ++ Selection.registered rs) r.path.comps := by
  induction h with
  | nil => cases hr
  | @cons before s ss root fresh deps _tail ih =>
    have split : Selection.registered (s :: ss) = s.path.comps :: Selection.registered ss := by
      simp only [Selection.registered, List.filterMap_cons, root,
        show (Root.pkg == Root.pkg) = true from rfl, ↓reduceIte]
    rw [split]
    rcases List.mem_cons.mp hr with rfl | hr
    · have edge := deps a ha
      unfold Edge at edge
      rw [own] at edge
      exact place_lt _ edge fresh
    · simpa only [List.append_assoc, List.singleton_append] using ih hr

/-- What a dependency of a judged row is: an earlier row of its graph, a
standard library module, or a module of a package its graph binds. -/
theorem dependency {m n : ModId} (rows : rowsFailure p w m.pkg (p.graphAt m.pkg).rows [] = none)
    (hb : p.isBundleModule m = false) (hn : n ∈ p.deps m) :
    (n.pkg = m.pkg ∧ place (registeredIn (p.graphAt m.pkg)) n.path <
        place (registeredIn (p.graphAt m.pkg)) m.path) ∨
      (m.pkg ≠ p.stdRoot ∧ n.pkg = p.stdRoot) ∨
      ∃ name t, w.bound m.pkg name = some t ∧ p.boundPackage m.pkg name = some n.pkg := by
  obtain ⟨r, hr, at_, a, ha, he⟩ := listed_dep hb hn
  have valid := rows_ok rows
  have edge := valid.edge hr ha
  unfold Edge at edge
  unfold Program.pathModule at he
  cases e : a.1.root with
  | pkg =>
    simp only [e, Program.rootPackage, Option.map_some, Option.some.injEq] at he
    subst n
    refine .inl ⟨rfl, ?_⟩
    have low := row_before valid hr ha e
    rw [at_, List.nil_append] at low
    exact low
  | std =>
    simp only [e, Program.rootPackage, Option.map_some, Option.some.injEq] at he edge
    subst n
    exact .inr (.inl ⟨edge.1, rfl⟩)
  | ident name =>
    simp only [e] at edge
    obtain ⟨t, ht, _⟩ := edge
    simp only [e, Program.rootPackage] at he
    cases found : p.boundPackage m.pkg name with
    | none => simp [found] at he
    | some t' =>
      simp only [found, Option.map_some, Option.some.injEq] at he
      subst n
      exact .inr (.inr ⟨name, t, ht, found⟩)
  | here => simp [e, Program.rootPackage] at he

/-! ## The rank -/

/-- The standard library ranks below every package, and each other package
at its place in the order in which the walk finishes them. -/
def packageRank (p : Program) (w : Walk) (d : DirId) : Nat :=
  if d = p.stdRoot then 0 else place (w.binds.map (·.1)) d + 1

/-- `n` ranks below `m`. -/
def Below (p : Program) (w : Walk) (n m : ModId) : Prop :=
  packageRank p w n.pkg < packageRank p w m.pkg ∨
    (n.pkg = m.pkg ∧ place (registeredIn (p.graphAt m.pkg)) n.path <
      place (registeredIn (p.graphAt m.pkg)) m.path)

theorem Below.irrefl {m : ModId} : ¬ Below p w m m := by
  rintro (h | ⟨_, h⟩)
  · exact Nat.lt_irrefl _ h
  · exact Nat.lt_irrefl _ h

theorem Below.trans {a b c : ModId} (h : Below p w a b) (k : Below p w b c) : Below p w a c := by
  rcases h with h | ⟨e, h⟩
  · rcases k with k | ⟨f, _⟩
    · exact .inl (Nat.lt_trans h k)
    · exact .inl (f ▸ h)
  · rcases k with k | ⟨f, k⟩
    · exact .inl (by rw [e]; exact k)
    · exact .inr ⟨e.trans f, by rw [f] at h; exact Nat.lt_trans h k⟩

/-- A selected library module lists only earlier rows of the library. -/
theorem library_below {m n : ModId} {seeds : Paths} {z : Unit} (formed : stdFormation p (stdList p seeds) = .ok z)
    (hm : m ∈ stdList p seeds) (hb : p.isBundleModule m = false) (hn : n ∈ p.deps m) : Below p w n m := by
  unfold stdFormation at formed
  split at formed
  next empty =>
    rw [List.isEmpty_iff.mp empty] at hm
    cases hm
  obtain ⟨v, hv, _⟩ := bind_ok formed
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
  obtain ⟨root, bare, rows, _⟩ := graph_ok hv
  rcases dependency (m := ⟨p.stdRoot, c⟩) (rows _ root) hb hn with low | ⟨other, _⟩ | ⟨name, t, _, found⟩
  · exact .inr low
  · exact absurd rfl other
  · simp [Program.boundPackage, bare rfl] at found

/-- A module of a walked package lists earlier rows of its graph, library
modules and modules of packages the walk finished before its own. -/
theorem own_below {m n : ModId} {root : DirId} (formed : graphFormation p root = .ok w)
    (hm : m ∈ ownList p w) (hb : p.isBundleModule m = false) (hn : n ∈ p.deps m) : Below p w n m := by
  obtain ⟨_, _, rows, binds⟩ := graph_ok formed
  obtain ⟨fin, bare⟩ := graph_finished formed
  obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
  rcases dependency (m := ⟨d, c⟩) (rows d hd) hb hn with low | ⟨other, lib⟩ | ⟨name, t, bound, found⟩
  · exact .inr low
  · refine .inl ?_
    unfold packageRank
    rw [ite_eq_left lib, ite_eq_right other]
    exact Nat.succ_pos _
  · have other : d ≠ p.stdRoot := by
      intro eq
      subst eq
      simp [Program.boundPackage, bare hd] at found
    have same : n.pkg = t := Option.some.inj (found.symm.trans (binds d name t bound).1)
    refine .inl ?_
    unfold packageRank
    rw [ite_eq_right other]
    split
    · exact Nat.succ_pos _
    · apply Nat.succ_lt_succ
      unfold Walk.bound at bound
      cases row : w.binds.lookup d with
      | none => simp [row] at bound
      | some bs =>
        rw [row, Option.getD_some] at bound
        have reached : n.pkg ∈ bs.map (·.2) := List.mem_map.mpr ⟨_, lookup_mem bound, same.symm⟩
        exact fin.lower (fun m => nomatch m) row reached

/-- Each row dependency of a graph module of the unit lowers the rank. -/
theorem step_below {u : BoundUnit} {m n : ModId} (hu : boundUnit p = .ok u) (hm : m ∈ u.modules)
    (hb : p.isBundleModule m = false) (hn : n ∈ p.deps m) : Below p u.walk n m := by
  unfold boundUnit at hu
  cases hmain : p.main with
  | bundle files =>
    simp only [hmain] at hu
    obtain ⟨rs, _, hu⟩ := bind_ok hu
    obtain ⟨z, hs, hu⟩ := bind_ok hu
    obtain ⟨recs, _, hu⟩ := bind_ok hu
    change Formed.ok _ = Formed.ok u at hu
    cases hu
    change m ∈ (⟨p.ownRoot, []⟩ : ModId) :: stdList p (bundleSeeds p rs) at hm
    have mem := (List.mem_cons.mp hm).resolve_left (by
      intro e; subst m; simp [Program.isBundleModule, hmain] at hb)
    exact library_below hs mem hb hn
  | graph root =>
    simp only [hmain] at hu
    obtain ⟨v, hg, hu⟩ := bind_ok hu
    obtain ⟨z, hs, hu⟩ := bind_ok hu
    obtain ⟨recs, _, hu⟩ := bind_ok hu
    change Formed.ok _ = Formed.ok u at hu
    cases hu
    change m ∈ ownList p v ++ libraries p root v at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact own_below hg hm hb hn
    · change stdFormation p (libraries p root v) = .ok z at hs
      unfold libraries at hm hs
      split at hm
      · cases hm
      next e =>
        rw [ite_eq_right e] at hs
        exact library_below hs hm hb hn

/-- A path from a graph module of the unit stays among them and ends below
its start. -/
theorem path_below {u : BoundUnit} (hu : boundUnit p = .ok u) {m n : ModId} (path : Reaches (DependsOn p) m n)
    (hm : m ∈ u.modules) (hb : p.isBundleModule m = false) : Below p u.walk n m := by
  induction path with
  | step edge => exact step_below hu hm hb edge
  | @trans a b c edge _ ih =>
    have low := step_below hu hm hb edge
    have may : p.mayName a b = true := by
      simp only [Program.mayName, Bool.or_eq_true, List.contains_iff_mem]
      exact .inr edge
    have mem : b ∈ u.modules := selected hu hm may (fun bundle => by rw [hb] at bundle; cases bundle)
    have row : p.isBundleModule b = false :=
      foreign_module hu hm may (fun e => Below.irrefl (e ▸ low))
    exact (ih mem row).trans low

end Kernel.Modules.Acyclic

namespace Kernel.Modules

/-- MOD-1, line 4. -/
theorem acceptedGraphAcyclic : AcceptedGraphAcyclic :=
  fun _ _ hu _ hm hb path => Acyclic.Below.irrefl (Acyclic.path_below hu path hm hb)

end Kernel.Modules
