import Whitefoot.TypeProof.SelectedItems
import Whitefoot.TypeProof.SelectedNames
import Whitefoot.Chapter6Statements

/-! # Every written function target is selected

Expansion follows each binding, interface member and constant into its own
declaring record. The enclosing scope continues to supply the paths of a
call's own arguments. -/

namespace Kernel
namespace L3.Selection

open Modules (BoundUnit CallW Site TyW WTok)

variable {u : BoundUnit} {sc : NameScope} {pt : Point} {s : Site} {a : Argument}

private theorem atom {t : Ty} (hn : ∀ d ts cs fs, t ≠ .named d ts cs fs) (he : typePart a = some t) :
    Covered u a := by
  cases a <;> simp [typePart] at he
  case nominal d xs => exact False.elim (hn _ _ _ _ he.symm)
  all_goals constructor

private theorem expansion {ws : List TyW} {xs : List Argument} (h : Expands sc pt s ws xs) :
    InUnit u sc → Written sc.d ws.flatten → CoveredList u xs := by
  induction h with
  | nil => intro _ _ x hx; contradiction
  | append sc pt s x xs ys zs _ _ ih iy =>
    intro v hw
    rw [List.flatten_cons] at hw
    have first : Written sc.d x := fun t ht => hw t (List.mem_append.mpr (Or.inl ht))
    exact (ih v first.single).append (iy v (fun t ht => hw t (List.mem_append.mpr (Or.inr ht))))
  | const => exact fun _ _ => Covered.single (.constant _)
  | atom _ _ _ _ _ _ _ _ hn he => exact fun _ _ => (atom hn he).single
  | nominal sc pt s q n rest items d ts cs fs args _ ht _ _ ih =>
    intro v hw
    have written : Written sc.d (.name q n :: rest) := by simpa using hw
    exact Covered.single (.nominal _ _ (ih v (written.nested ht)))
  | formal => exact fun _ _ => Covered.single (.fnParam _)
  | function sc pt s q n rest items target r args htarget hr _ ht _ ih =>
    intro v hw
    have written : Written sc.d (.fnArg q n :: rest) := by simpa using hw
    have hq := written (.fnArg q n) (by simp) q (by simp [WTok.paths, Modules.Path.callablePaths])
    exact Covered.single (.function _ _ (v.fn hq (fnArgTarget_ordinary_ref htarget hr)) (ih v (written.nested ht)))
  | boundMember sc pt s q r b j src args selected ht _ _ hp _ ih =>
    intro v hw
    let groupPath : Modules.Path := { q with comps := q.comps.dropLast }
    have short := (fnArgTarget_member_prefix ht).1
    have hq := hw (.fnArg q 0) (by simp) groupPath (by simp [WTok.paths, Modules.Path.callablePaths, groupPath, short])
    have h : Written sc.d [[.name groupPath 0]].flatten := by
      intro tok mem name path
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton] at mem
      subst tok
      simp [WTok.paths, WTok.path?] at path
      simpa only [path] using hq
    exact (ih v h selected (List.mem_of_getElem? hp)).single
  | binding sc pt s q r b bsc target items dst args entries hg hb ht _ _ _ _ _ ia ie =>
    intro v hw
    have hq := hw (.name q 0) (by simp) q (by simp [WTok.paths, WTok.path?])
    have vb := v.scope (v.binding hq hg) hb
    have hd : bsc.d = b := by
      obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hb
      rfl
    exact (ia vb (hd.symm ▸ written_binding ht)).append (ie vb (hd.symm ▸ written_entries b))
  | group => exact fun _ _ => forwarded _ _ _ _

private theorem item {w : TyW} (v : InUnit u sc) (hw : Written sc.d w)
    (h : ItemAt sc pt s w a) : Covered u a := by
  obtain ⟨xs, he, ha⟩ := h
  exact expansion he v (hw.referent sc pt s) a ha

private theorem argument (v : InUnit u sc) (h : ArgumentUse sc s a) : Covered u a := by
  rcases h with member | ⟨pt, w, written, hi⟩ | ⟨id, xs, hc, rfl⟩
  · obtain ⟨_, gi, g, hg, r, isc, hs, mem, hm, w, b, hw, hi, he⟩ := member
    have vi := v.member (List.mem_of_getElem? hg) hs
    exact (item vi (written_member hm hw) hi).substitution (forwarded u sc gi g) he
  · apply item v _ hi
    rcases written with hr | ⟨_, e, he, _, rfl⟩
    · exact written_expansion hr
    · exact written_entry he
  · obtain ⟨pt, c, hw, _, _, he⟩ := hc
    refine .nominal _ _ (expansion he v ?_)
    rcases hw with ⟨i, _, h⟩ | ⟨_, h⟩
    · exact (written_call h).1
    · exact written_ctor h

theorem pure_result (x : Option CalleeIs) :
    (Id.run ((pure x : TM (Option CalleeIs)).run {})).1 = x := rfl

/-- Only lookup of a lexical name can return a source function. -/
theorem calleeLookup {cx : TCtx} {c : CallW} {m f d}
    (h : (Id.run ((resolveCallee cx pt c).run {})).1 = some (.source m f d)) :
    ∃ use : NameUse, use.path = c.callee ∧ use.point = pt ∧ use.domain = .lexical ∧
      use.admits = [.function, .fnParam] ∧ ∃ r cls,
      lookup cx.sc use = .ok (.target (.decl r d) cls) ∧ declSource cx.sc.p r d = some (m, f) := by
  simp only [resolveCallee] at h
  split at h
  · cases hl : lookup cx.sc (typeCalleeUse c.callee pt c.member c.site) with
    | error miss =>
      simp only [typeCallee, hl] at h
      split at h <;> change none = some (CalleeIs.source m f d) at h <;> cases h
    | ok x =>
      simp only [typeCallee, hl, pure_result] at h
      repeat' split at h
      all_goals cases h
  · split at h
    · split at h <;> simp only [pure_result] at h <;> cases h
    next r b cls hl =>
      split at h
      next n g hg =>
        simp only [pure_result] at h
        cases h
        exact ⟨{ path := c.callee, domain := .lexical, admits := [.function, .fnParam],
                 role := "callee name", rule := "OP-7", point := pt, site := c.site },
          rfl, rfl, rfl, rfl, r, cls, hl, hg⟩
      · simp only [pure_result] at h; cases h
    · simp only [pure_result] at h; cases h
    · simp only [pure_result] at h; cases h
    · split at h
      · simp only [pure_result] at h; cases h
      · split at h <;> change none = some (CalleeIs.source m f d) at h <;> cases h

/-- The callee's lookup reads the same fields of its use as a function
argument's lookup, so it selects the same declaration. -/
theorem callee_source {cx : TCtx} {c : CallW} {m f d}
    (h : (Id.run ((resolveCallee cx pt c).run {})).1 = some (.source m f d)) :
    ∃ r cls, lookup cx.sc (fnArgUse c.callee pt c.site) = .ok (.target (.decl r d) cls) ∧
      declSource cx.sc.p r d = some (m, f) := by
  obtain ⟨use, path, point, domain, admits, r, cls, look, found⟩ := calleeLookup h
  cases use
  dsimp only at path point domain admits
  subst path point domain admits
  exact ⟨r, cls, look, found⟩

theorem callee {cx : TCtx} {c : CallW} {m f d}
    (v : InUnit u cx.sc) (hq : c.callee ∈ cx.sc.d.paths)
    (h : (Id.run ((resolveCallee cx pt c).run {})).1 = some (.source m f d)) :
    m ∈ u.modules ∧ f ∈ cx.sc.p.recordsOf m ∧ d ∈ (cx.sc.p.view f).decls := by
  obtain ⟨use, path, _, _, _, _, _, look, found⟩ := calleeLookup h
  exact source found (v.declaration (use := use) (.inr (path.symm ▸ hq)) look)

private theorem call (v : InUnit u sc) (h : Call sc s a) : Covered u a := by
  obtain ⟨i, c, hc, _, ht⟩ := h
  have hw := (written_call hc).2
  simp only [TargetOf] at ht
  split at ht
  · obtain ⟨_, _, rfl⟩ := ht
    exact .fnParam _
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := ht
    exact .fnParam _
  next m f d he =>
    obtain ⟨args, hx, rfl⟩ := ht
    exact .function _ _ (callee (c := c) v (written_callee hc) he).1 (expansion hx v hw)
  · obtain ⟨_, args, hx, rfl⟩ := ht
    exact .function _ _ trivial (expansion hx v hw)
  · contradiction

theorem targets (v : InUnit u sc) (h : (∃ s, Use sc s a) ∨ ConstantItem sc a)
    {n name xs} (sub : Subterm a (.function (.decl n name) xs)) : n ∈ u.modules := by
  have ha : Covered u a := by
    rcases h with ⟨s, hc | hw⟩ | ⟨s, src, hs, hi⟩
    · exact call v hc
    · exact argument v hw
    · exact item (v.constant hs) (written_const _) hi
  cases ha.subterm sub with
  | function _ _ home _ => exact home

/-- Substitution keeps an argument's kind. -/
theorem substitute_kind {xs : List Argument} {a b : Argument} (h : substitute xs a = some b) :
    b.kind = a.kind := by
  cases a with
  | typeParam | fnParam =>
    rw [substitute] at h
    exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_getElem? h)).2
  | nominal | function =>
    rw [substitute] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | _ =>
    rw [substitute] at h
    · cases h; rfl
    all_goals simp

/-- An argument of a substituted list is the image of the one at its place
among the arguments of its kind. -/
theorem actual_image {start zs xs : List Argument} {b : Argument} {k : Kind} {j : Nat}
    (h : substituteList start zs = some xs)
    (hit : actual xs k j = some b) : ∃ a, actual zs k j = some a ∧ substitute start a = some b := by
  induction zs generalizing xs j with
  | nil =>
    rw [substituteList] at h
    cases h
    simp [actual] at hit
  | cons a zs ih =>
    obtain ⟨c, cs, hc, hcs, rfl⟩ := subst_cons h
    have same := substitute_kind hc
    unfold actual at hit ih ⊢
    by_cases hk : a.kind = k
    · have hk' : c.kind = k := same.trans hk
      rw [List.filter_cons_of_pos (by simp [hk'])] at hit
      rw [List.filter_cons_of_pos (by simp [hk])]
      cases j with
      | zero =>
        have eq : c = b := by simpa using hit
        exact ⟨a, by simp, eq ▸ hc⟩
      | succ j =>
        obtain ⟨d, hd, hs⟩ := ih (j := j) hcs (by simpa using hit)
        exact ⟨d, by simpa using hd, hs⟩
    · have hk' : ¬ c.kind = k := fun e => hk (same.symm.trans e)
      rw [List.filter_cons_of_neg (by simp [hk'])] at hit
      rw [List.filter_cons_of_neg (by simp [hk])]
      exact ih hcs hit

end L3.Selection

theorem allCallTargetsSelected : AllCallTargetsSelected := by
  intro pr l3 p r sc scope a n name xs use sub
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  cases hu : Modules.boundUnit p with
  | reject | input => simp [Modules.Program.unitModules, hu] at hm
  | ok u =>
    simp only [Modules.Program.unitModules, hu] at hm ⊢
    obtain ⟨g, hg, hmap⟩ := List.mem_flatMap.mp hd
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp hmap
    cases eq
    exact L3.Selection.targets (u := u) ⟨hu, hm, hg, hb⟩ use sub

end Kernel
