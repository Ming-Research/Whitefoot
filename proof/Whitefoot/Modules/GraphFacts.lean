module

import Std.Data.String.ToNat
public import Whitefoot.Modules.Selection
public import Whitefoot.Modules.Statements

/-!
# Package order, labels, ordinals and written dependency order (part L13)

What a formed graph fixes: the walk reaches each package once and starts at
the program's own, a label is fresh when it is given, the program's own
records keep their ordinals whatever the unit selects, and the order in
which a row writes its dependencies changes nothing the graph means.
-/

@[expose] public section


namespace Kernel.Modules
open Selection (bind_ok)
namespace GraphFacts

/-! ## The package order -/

theorem loop_order {p : Program} {fuel : Nat} {stack : List Frame} {w v : Walk}
    (h : walkLoop p fuel stack w = .ok v) (nd : w.order.Nodup) :
    v.order.Nodup ∧ ∃ rest, v.order = w.order ++ rest := by
  induction fuel generalizing stack w with
  | zero =>
    cases stack with
    | nil => simp only [walkLoop, Formed.ok.injEq] at h; subst v; exact ⟨nd, [], by simp⟩
    | cons => simp [walkLoop] at h
  | succ fuel ih =>
    cases stack with
    | nil => simp only [walkLoop, Formed.ok.injEq] at h; subst v; exact ⟨nd, [], by simp⟩
    | cons f fs =>
      obtain ⟨d, rest, rs⟩ := f
      cases rest with
      | nil =>
        simp only [walkLoop] at h
        exact ih (w := { w with binds := w.binds ++ [(d, rs)] }) h nd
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
          next seen => exact ih h nd
          next new =>
            split at h
            next g hg =>
              have fresh : (w.order ++ [t]).Nodup := by
                refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
                intro a ha b hb e
                obtain rfl := List.mem_singleton.mp hb
                exact new (List.contains_iff_mem.mpr (e ▸ ha))
              obtain ⟨all, rest, eq⟩ := ih (w := { w with order := w.order ++ [t] }) h fresh
              exact ⟨all, t :: rest, by rw [eq]; simp⟩
            · contradiction
            · contradiction

theorem formation_walk {p : Program} {d : DirId} {w : Walk} (h : graphFormation p d = .ok w) :
    walk p d = .ok w := by
  unfold graphFormation at h
  obtain ⟨v, hv, he⟩ := bind_ok h
  dsimp only at he
  split at he
  · contradiction
  · change Formed.ok v = Formed.ok w at he
    cases he
    exact hv

/-- The walk reaches each package once, the program's own first. -/
theorem formed_order {p : Program} {d : DirId} {w : Walk} (h : graphFormation p d = .ok w) :
    w.order.Nodup ∧ ∃ rest, w.order = d :: rest := by
  have hw := formation_walk h
  unfold walk at hw
  obtain ⟨f, _, hl⟩ := bind_ok hw
  obtain ⟨nd, rest, eq⟩ := loop_order hl (by simp)
  exact ⟨nd, rest, eq⟩

end GraphFacts

theorem packageOrderNoRepeat : PackageOrderNoRepeat :=
  fun _ _ _ h => (GraphFacts.formed_order h).1

namespace GraphFacts

/-! ## Labels -/

private theorem numbered_inj {n : String} {a b : Nat} (h : s!"{n}.{a + 2}" = s!"{n}.{b + 2}") :
    a = b := by
  have h := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at h
  have h : a + 2 = b + 2 := Nat.repr_inj.mp (String.toList_injective h)
  omega

/-- One more candidate than there are labels in use leaves one unused. -/
theorem fresh_label (used : List String) (n : String) : freshLabel used n ∉ used := by
  unfold freshLabel
  split
  next h =>
    intro hm
    rw [List.contains_iff_mem.mpr hm] at h
    cases h
  next =>
    have nd : ((List.range (used.length + 1)).map fun k => s!"{n}.{k + 2}").Nodup :=
      List.pairwise_map.mpr (List.nodup_range.imp fun ne e => ne (numbered_inj e))
    cases found : ((List.range (used.length + 1)).map fun k => s!"{n}.{k + 2}").find?
        (!used.contains ·) with
    | some c =>
      have ok := List.find?_some found
      intro hm
      rw [Option.getD_some] at hm
      simp only [List.contains_iff_mem.mpr hm] at ok
      cases ok
    | none =>
      exfalso
      have sub : ((List.range (used.length + 1)).map fun k => s!"{n}.{k + 2}") ⊆ used := by
        intro c hc
        have := List.find?_eq_none.mp found c hc
        simpa using this
      have := nd.length_le_of_subset sub
      simp only [List.length_map, List.length_range] at this
      omega

private theorem label_fold (bs : List (String × DirId)) (acc : List (DirId × String))
    (nd : (acc.map (·.2)).Nodup) :
    ((bs.foldl (fun acc nt => if acc.any (·.1 == nt.2) then acc
      else acc ++ [(nt.2, freshLabel (acc.map (·.2)) nt.1)]) acc).map (·.2)).Nodup := by
  induction bs generalizing acc with
  | nil => exact nd
  | cons b bs ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact nd
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
      intro a ha c hc e
      have hc : c = freshLabel (acc.map (·.2)) b.1 := by simpa using hc
      exact fresh_label _ _ (hc ▸ e ▸ ha)

end GraphFacts

theorem labelsDistinct : LabelsDistinct :=
  fun _ _ w _ => GraphFacts.label_fold _ [] (by simp)

namespace GraphFacts

/-! ## Ordinals -/

private theorem index_append {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α} (ys : List α)
    (h : x ∈ xs) : indexOf x (xs ++ ys) = indexOf x xs := by
  induction xs with
  | nil => cases h
  | cons y xs ih =>
    simp only [List.cons_append, indexOf]
    cases e : y == x with
    | true => rfl
    | false =>
      have hx : x ∈ xs := (List.mem_cons.mp h).resolve_left fun eq => by simp [eq] at e
      rw [ih hx]

private theorem records_found {p : Program} {ms : List ModId} {recs : List (ModId × List FileId)}
    (h : (ms.mapM fun n => do
      let r ← moduleRecords p n
      pure (n, r) : Formed (List (ModId × List FileId))) = .ok recs) :
    ∀ n ∈ ms, ∃ rs, moduleRecords p n = .ok rs ∧ recs.lookup n = some rs := by
  letI : LawfulMonad Formed := LawfulMonad.mk' _
    (id_map := by intro α x; cases x <;> rfl)
    (pure_bind := by intros; rfl)
    (bind_assoc := by intro α β γ x f k; cases x <;> rfl)
  induction ms generalizing recs with
  | nil => simp
  | cons a ms ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hbs, h⟩ := bind_ok h
    change Formed.ok (b :: bs) = Formed.ok recs at h
    cases h
    obtain ⟨rs, hr, hb⟩ := bind_ok hb
    change Formed.ok (a, rs) = Formed.ok b at hb
    cases hb
    intro n hn
    by_cases e : n = a
    · subst e
      exact ⟨rs, hr, by simp⟩
    · have ne : (n == a) = false := by simp [e]
      obtain ⟨ss, hs, found⟩ := ih hbs n ((List.mem_cons.mp hn).resolve_left e)
      exact ⟨ss, hs, by rw [List.lookup_cons, ne]; exact found⟩

/-- The records of a module that is no source bundle's are its directory's. -/
theorem records_of {p : Program} {m : ModId} {rs : List FileId}
    (hb : p.isBundleModule m = false) (h : moduleRecords p m = .ok rs) : rs = p.recordsOf m := by
  simp only [moduleRecords, hb, Bool.false_eq_true, ↓reduceIte] at h
  repeat (split at h <;> try contradiction)
  exact (Formed.ok.inj h).symm

def rootModules (p : Program) (r : DirId) : List ModId :=
  (registeredIn (p.graphAt r)).map fun c => ⟨r, c⟩

private theorem unit_records {p : Program} {u : BoundUnit} {r : DirId} (hm : p.main = .graph r)
    (hu : boundUnit p = .ok u) :
    (∃ rest, u.modules = rootModules p r ++ rest) ∧
    (∀ m ∈ u.modules, m.pkg = r → m ∈ rootModules p r) ∧
    ∀ m ∈ u.modules, (u.records.lookup m).getD [] = p.recordsOf m := by
  unfold boundUnit at hu
  simp only [hm] at hu
  obtain ⟨w, hg, hu⟩ := bind_ok hu
  obtain ⟨z, _, hu⟩ := bind_ok hu
  obtain ⟨recs, hr, hu⟩ := bind_ok hu
  change Formed.ok _ = Formed.ok u at hu
  cases hu
  obtain ⟨_, rest, order⟩ := formed_order hg
  change (∃ rest, Selection.ownList p w ++ Selection.libraries p r w = rootModules p r ++ rest) ∧
    (∀ m ∈ Selection.ownList p w ++ Selection.libraries p r w, m.pkg = r → m ∈ rootModules p r) ∧
    ∀ m ∈ Selection.ownList p w ++ Selection.libraries p r w,
      (recs.lookup m).getD [] = p.recordsOf m
  have own : Selection.ownList p w = rootModules p r ++
      rest.flatMap fun d => (registeredIn (p.graphAt d)).map fun c => (⟨d, c⟩ : ModId) := by
    unfold Selection.ownList
    rw [order]
    rfl
  refine ⟨⟨_, by rw [own, List.append_assoc]⟩, ?_, ?_⟩
  · intro m hm pkg
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨d, _, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      cases pkg
      exact List.mem_map.mpr ⟨c, hc, rfl⟩
    · unfold Selection.libraries at hm
      split at hm
      · cases hm
      next ne =>
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
        exact (ne (beq_iff_eq.mpr pkg.symm)).elim
  · intro m hm'
    obtain ⟨rs, ok, found⟩ := records_found hr m hm'
    rw [found, Option.getD_some]
    exact records_of (by simp [Program.isBundleModule, hm]) ok

private theorem records_exact {p : Program} {m : ModId} {rs : List FileId}
    (ok : moduleRecords p m = .ok rs) : rs = p.recordsOf m := by
  cases h : p.isBundleModule m with
  | false => exact records_of h ok
  | true =>
    simp only [moduleRecords, h, ↓reduceIte] at ok
    cases e : p.recordsOf m with
    | nil => rw [e] at ok; cases ok
    | cons f fs => rw [e] at ok; exact (Formed.ok.inj ok).symm

/-- The unread check visits every record of a selected module, including
a bundle's implementation files and the library records it selects. -/
theorem record_mem {p : Program} {u : BoundUnit} {m : ModId} {f : FileId}
    (hu : boundUnit p = .ok u) (hm : m ∈ u.modules) (hf : f ∈ p.recordsOf m) :
    f ∈ u.recordOrder := by
  refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
  cases main : p.main with
  | graph r => rw [(unit_records main hu).2.2 m hm]; exact hf
  | bundle files =>
    unfold boundUnit at hu
    simp only [main] at hu
    obtain ⟨rs, ok, hu⟩ := bind_ok hu
    obtain ⟨_, _, hu⟩ := bind_ok hu
    obtain ⟨recs, hr, hu⟩ := bind_ok hu
    change Formed.ok _ = Formed.ok u at hu
    cases hu
    change f ∈ (((⟨p.ownRoot, []⟩, rs) :: recs).lookup m).getD []
    by_cases eq : m = (⟨p.ownRoot, []⟩ : ModId)
    · subst m
      rw [records_exact ok]
      simpa using hf
    · obtain ⟨ss, hs, found⟩ := records_found hr m ((List.mem_cons.mp hm).resolve_left eq)
      have ne := beq_eq_false_iff_ne.mpr eq
      rw [List.lookup_cons, ne]
      change f ∈ (recs.lookup m).getD []
      rw [found, Option.getD_some, records_exact hs]
      exact hf

/-- The records of the program's own package come first in the unit. -/
private theorem unit_order {p : Program} {u : BoundUnit} {r : DirId} (hm : p.main = .graph r)
    (hu : boundUnit p = .ok u) :
    ∃ rest, u.recordOrder = (rootModules p r).flatMap p.recordsOf ++ rest := by
  obtain ⟨⟨rest, eq⟩, _, recs⟩ := unit_records hm hu
  refine ⟨rest.flatMap fun m => (u.records.lookup m).getD [], ?_⟩
  unfold BoundUnit.recordOrder
  have own : ∀ m ∈ rootModules p r, (u.records.lookup m).getD [] = p.recordsOf m :=
    fun m h => recs m (by rw [eq]; exact List.mem_append_left _ h)
  rw [eq, List.flatMap_append]
  congr 1
  generalize rootModules p r = ms at own
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, List.flatMap_cons, own m List.mem_cons_self,
      ih fun n hn => own n (List.mem_cons_of_mem _ hn)]

end GraphFacts

open GraphFacts in
theorem programOrdinalsStable : ProgramOrdinalsStable := by
  intro p p' u u' r hm hm' hu hu' rows files m f mem pkg hf
  obtain ⟨rest, order⟩ := unit_order hm hu
  obtain ⟨rest', order'⟩ := unit_order hm' hu'
  have mods : rootModules p' r = rootModules p r := by
    simp only [rootModules, registeredIn, rows]
  have recs : p'.recordsOf = p.recordsOf := by
    funext n
    simp only [Program.recordsOf, Program.isBundleModule, hm, hm', files]
  have own := (unit_records hm hu).2.1 m mem pkg
  have at_ : f ∈ (rootModules p r).flatMap p.recordsOf := List.mem_flatMap.mpr ⟨m, own, hf⟩
  unfold BoundUnit.ordinal
  rw [order, order', mods, recs, index_append _ at_, index_append _ at_]

namespace GraphFacts

/-! ## The written order of dependencies -/

/-- Rows alike but for the order of their dependencies. -/
def SameRows : List Row → List Row → Prop
  | [], [] => True
  | r :: rs, r' :: rs' => (r.path = r'.path ∧ List.Perm r.deps r'.deps) ∧ SameRows rs rs'
  | _, _ => False

private theorem sameRows_of : ∀ {rs rs' : List Row}, rs.length = rs'.length →
    (∀ (i : Nat) (r r' : Row), rs[i]? = some r → rs'[i]? = some r' →
      r.path = r'.path ∧ r.site = r'.site ∧ List.Perm r.deps r'.deps) → SameRows rs rs'
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rs, r' :: rs', h, k =>
    ⟨⟨(k 0 r r' rfl rfl).1, (k 0 r r' rfl rfl).2.2⟩,
      sameRows_of (by simpa using h) fun i a b ha hb => k (i + 1) a b (by simpa using ha) (by simpa using hb)⟩

private theorem same_registered : ∀ {rs rs' : List Row}, SameRows rs rs' →
    (rs.filterMap fun r => if r.path.root == .pkg then some r.path.comps else none) =
      rs'.filterMap fun r => if r.path.root == .pkg then some r.path.comps else none
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | r :: rs, r' :: rs', h => by
    rw [List.filterMap_cons, List.filterMap_cons, same_registered h.2, h.1.1]

private theorem same_found (P : Path → Bool) (f : Path × Site → Option ModId) :
    ∀ {rs rs' : List Row}, SameRows rs rs' →
    List.Perm
      (match rs.find? (fun r => P r.path) with
        | none => []
        | some r => r.deps.filterMap f)
      (match rs'.find? (fun r => P r.path) with
        | none => []
        | some r => r.deps.filterMap f)
  | [], [], _ => .refl _
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | r :: rs, r' :: rs', h => by
    rw [List.find?_cons, List.find?_cons, ← h.1.1]
    cases P r.path with
    | true => exact h.1.2.filterMap f
    | false => exact same_found P f h.2

/-- More fuel keeps the result of a walk that ended. -/
theorem loop_more {p : Program} {fuel : Nat} {stack : List Frame} {w v : Walk}
    (h : walkLoop p fuel stack w = .ok v) (n : Nat) : walkLoop p (fuel + n) stack w = .ok v := by
  induction fuel generalizing stack w with
  | zero =>
    cases stack with
    | nil => cases n <;> exact h
    | cons => simp [walkLoop] at h
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases stack with
    | nil => exact h
    | cons f fs =>
      obtain ⟨d, rest, rs⟩ := f
      cases rest with
      | nil =>
        simp only [walkLoop] at h ⊢
        exact ih h
      | cons b bs =>
        simp only [walkLoop] at h ⊢
        cases hr : reach p d b with
        | input _ => simp [hr] at h
        | reject _ => simp [hr] at h
        | ok t =>
          simp only [hr] at h ⊢
          split at h
          · contradiction
          next a =>
            rw [ite_eq_right a]
            split at h
            · contradiction
            next b =>
              rw [ite_eq_right b]
              split at h
              next c => rw [ite_eq_left c]; exact ih h
              next c =>
                rw [ite_eq_right c]
                cases ho : openGraph p t with
                | input _ => simp [ho] at h
                | reject _ => simp [ho] at h
                | ok g =>
                  simp only [ho] at h ⊢
                  exact ih h

private theorem loop_agree {p p' : Program} (hr : ∀ d b, reach p' d b = reach p d b)
    (ho : ∀ d, openGraph p' d = openGraph p d) (n : Nat) (fs : List Frame) (w : Walk) :
    walkLoop p' n fs w = walkLoop p n fs w := by
  induction n generalizing fs w with
  | zero => cases fs <;> rfl
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons f fs => simp only [walkLoop, hr, ho, ih]

private theorem lookup_keys {gs gs' : List (DirId × GraphRecord)} (h : gs.map (·.1) = gs'.map (·.1))
    (d : DirId) : (gs'.lookup d).isSome = (gs.lookup d).isSome := by
  induction gs generalizing gs' with
  | nil =>
    cases gs' with
    | nil => rfl
    | cons => simp at h
  | cons g gs ih =>
    cases gs' with
    | nil => simp at h
    | cons g' gs' =>
      obtain ⟨k, x⟩ := g
      obtain ⟨k', x'⟩ := g'
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [List.lookup_cons]
      cases d == k
      · exact ih h
      · rfl

end GraphFacts

open GraphFacts in
theorem graphMeaningOrderFree : GraphMeaningOrderFree := by
  intro p p' w w' r host std main records keys same hw hw'
  have present := lookup_keys keys
  have bindings : ∀ d, (p'.graphAt d).bindings = (p.graphAt d).bindings := by
    intro d
    have hp := present d
    unfold Program.graphAt
    cases hg : p.graphs.lookup d with
    | none => cases hg' : p'.graphs.lookup d with
      | none => rfl
      | some g' => simp [hg, hg'] at hp
    | some g => cases hg' : p'.graphs.lookup d with
      | none => simp [hg, hg'] at hp
      | some g' => exact (same d g g' hg hg').1.symm
  have rows : ∀ d, SameRows (p.graphAt d).rows (p'.graphAt d).rows := by
    intro d
    have hp := present d
    unfold Program.graphAt
    cases hg : p.graphs.lookup d with
    | none => cases hg' : p'.graphs.lookup d with
      | none => exact trivial
      | some g' => simp [hg, hg'] at hp
    | some g => cases hg' : p'.graphs.lookup d with
      | none => simp [hg, hg'] at hp
      | some g' =>
        have s := same d g g' hg hg'
        exact sameRows_of s.2.2.1 s.2.2.2
  have reachEq : ∀ d b, reach p' d b = reach p d b := by
    intro d b
    simp only [reach, host, present]
  have openEq : ∀ d, openGraph p' d = openGraph p d := by
    intro d
    have hp := present d
    unfold openGraph
    cases hg : p.graphs.lookup d with
    | none => cases hg' : p'.graphs.lookup d with
      | none => rfl
      | some g' => simp [hg, hg'] at hp
    | some g => cases hg' : p'.graphs.lookup d with
      | none => simp [hg, hg'] at hp
      | some g' => simp only [formFailure, std, (same d g g' hg hg').1]
  constructor
  · have a := formation_walk hw
    have b := formation_walk hw'
    unfold walk at a b
    obtain ⟨f, hf, a⟩ := bind_ok a
    obtain ⟨f', hf', b⟩ := bind_ok b
    rw [openEq, hf] at hf'
    cases hf'
    rw [loop_agree reachEq openEq] at b
    have a := loop_more a (walkFuel p')
    have b := loop_more b (walkFuel p)
    rw [Nat.add_comm, a] at b
    exact Formed.ok.inj b
  · intro m
    have own : p'.ownRoot = p.ownRoot := by simp only [Program.ownRoot, main, std]
    have bundle : p'.isBundleModule m = p.isBundleModule m := by
      simp only [Program.isBundleModule, main, own]
    have bound : ∀ d n, p'.boundPackage d n = p.boundPackage d n := by
      intro d n
      simp only [Program.boundPackage, bindings, reachEq]
    have path : ∀ d q, p'.pathModule d q = p.pathModule d q := by
      intro d q
      cases h : q.root <;> simp only [Program.pathModule, Program.rootPackage, h, bound, std]
    have reg : ∀ d, registeredIn (p'.graphAt d) = registeredIn (p.graphAt d) :=
      fun d => (same_registered (rows d)).symm
    unfold Program.deps
    rw [bundle]
    cases p.isBundleModule m with
    | true =>
      simp only [↓reduceIte, Program.registered, main, own, reg, std]
      exact .refl _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, path]
      exact same_found (fun q => q.root == .pkg && q.comps == m.path) _ (rows m.pkg)

end Kernel.Modules
