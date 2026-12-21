import Whitefoot.TypeProof.InputArgumentBindings
import Whitefoot.TypeProof.ArgumentRoots

/-! # The argument reports of a module's input: covered roots (#1660)

Every name token of every root `constRoots` lists for a kept declaration is
covered in its record, so a lookup of the name reads alike in both programs.
The roots are the declaration's header types, the applications its calls,
destructurings, initializers, binding header and entries write, its const
parameters' types and its literals' suffixes. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site WTok)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

theorem tokCov_name {f : FileId} {r : Modules.RecordView} {q : Modules.Path} {k : Nat}
    (h : SourceRecord.roleCovered f r (groupUse q none default) = true) : TokCov f r (.name q k) :=
  List.all_eq_true.mpr fun x hx => by
    rw [List.mem_singleton.mp hx]
    exact nominal_covered rfl rfl rfl h

/-- The tokens after a position of a root are covered, and so is the name at
the position. -/
def RowCov (f : FileId) (r : Modules.RecordView) (w : Modules.TyW) : Prop :=
  ∀ j tok rest, w.drop j = tok :: rest →
    (∀ t ∈ rest, TokCov f r t) ∧ (∀ q k, tok = .name q k → TokCov f r tok)

theorem rowCov_full {f : FileId} {r : Modules.RecordView} {w : Modules.TyW}
    (h : ∀ t ∈ w, TokCov f r t) : RowCov f r w := by
  intro j tok rest hd
  have m : tok ∈ w.drop j := by
    rw [hd]
    exact List.mem_cons_self
  refine ⟨fun t ht => h t (List.mem_of_mem_drop ?_), fun _ _ _ => h tok (List.mem_of_mem_drop m)⟩
  rw [hd]
  exact List.mem_cons_of_mem _ ht

theorem rowCov_head {f : FileId} {r : Modules.RecordView} {hd : WTok} {tl : Modules.TyW}
    (htl : ∀ t ∈ tl, TokCov f r t) (hhd : ∀ q k, hd = .name q k → TokCov f r hd) :
    RowCov f r (hd :: tl) := by
  intro j tok rest e
  cases j with
  | zero =>
    simp only [List.drop_zero, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨htl, hhd⟩
  | succ j =>
    rw [List.drop_succ_cons] at e
    exact (rowCov_full htl) j tok rest e

theorem rawItems_of_written {d : DeclView} {row : Point × Modules.TyW × Site}
    (h : row ∈ d.writtenTypes) : row ∈ rawItems d := by
  simp only [rawItems, nonInitializerItems, List.mem_append, h, true_or]

/-- The streams `expansionItems` lists are covered. -/
theorem expansion_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) :
    ∀ row ∈ expansionItems sc.d, ∀ t ∈ row.2.1, TokCov sc.f (p.view sc.f) t := by
  intro row hrow t ht
  simp only [expansionItems, List.mem_append] at hrow
  rcases hrow with non | init
  · have mem : row ∈ rawItems sc.d := by
      simp only [rawItems, List.mem_append]
      exact Or.inl non
    exact kept_items fmt h row.1 row.2.1 row.2.2 mem t ht
  · obtain ⟨c, hc, hw⟩ := List.mem_flatMap.mp init
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hw
    exact init_cov fmt h hc w hw' t ht

/-- Every root of a kept declaration is covered after its first position, and
its first position too where it is a name. -/
theorem roots_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) :
    ∀ row ∈ sc.d.constRoots, RowCov sc.f (p.view sc.f) row.2.1 := by
  have hd : sc.d ∈ (p.view sc.f).decls := (mem_moduleDecls (retained_decl h.ret)).2
  have hp := kept_paths fmt h
  unfold SourceRecord.paths at hp
  simp only [Bool.and_eq_true] at hp
  have calls := hp.1.2
  have stmts := hp.2
  have items := kept_items fmt h
  have shape0 := fmt.shape sc.f sc.d hd
  have sh := shape0
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at sh
  obtain ⟨_, _, _, _, _, _, _, _, wcalls, _⟩ := sh
  have viaRaw : ∀ row, row ∈ rawItems sc.d → RowCov sc.f (p.view sc.f) row.2.1 :=
    fun row mem => rowCov_full (items row.1 row.2.1 row.2.2 mem)
  intro row hrow
  simp only [Modules.DeclView.constRoots, List.mem_append] at hrow
  rcases hrow with ((header | app) | generic) | suffix
  · rw [ArgumentExpansion.header_eq, List.mem_append] at header
    rcases header with binding | ordinary
    · obtain ⟨⟨q0, args⟩, hx, rfl⟩ := List.mem_map.mp binding
      have hb : sc.d.bindsTo = some (q0, args) := by simpa using hx
      obtain ⟨tcov, gcov⟩ := kept_args fmt h hb
      refine rowCov_head (fun t ht => ?_) (fun q k e => ?_)
      · obtain ⟨w, hw, hqw⟩ := List.mem_flatten.mp ht
        exact tokCov_of (tcov w hw) _ hqw
      · cases e
        exact tokCov_name gcov
    · have mem := (ArgumentExpansion.header_row (d := sc.d) (row := row) shape0 ordinary).1
      exact rowCov_full (expansion_cov fmt h row mem)
  · simp only [Modules.DeclView.applicationRoots, List.mem_append] at app
    rcases app with (((init | call) | destr) | entry)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp init
      have mem : ((none : Point), Modules.WTok.name c.callee c.bare.length :: c.bare.flatten, c.site) ∈
          rawItems sc.d :=
        List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      exact viaRaw _ mem
    · obtain ⟨⟨i, c⟩, hc, inside⟩ := List.mem_flatMap.mp call
      try dsimp only at inside
      rcases List.mem_append.mp inside with args | bare
      · split at args <;> try contradiction
        obtain rfl := List.mem_singleton.mp args
        refine rowCov_head (fun t ht => ?_) (fun q k e => by cases e)
        obtain ⟨w, hw, hqw⟩ := List.mem_flatten.mp ht
        exact written_call_cov fmt h hc w (List.mem_append_right _ hw) _ hqw
      · split at bare <;> try contradiction
        rename_i nonempty
        obtain rfl := List.mem_singleton.mp bare
        refine rowCov_head (fun t ht => ?_) (fun q k e => ?_)
        · obtain ⟨w, hw, hqw⟩ := List.mem_flatten.mp ht
          exact written_call_cov fmt h hc w (List.mem_append_left _ hw) _ hqw
        · cases e
          have ok := List.all_eq_true.mp wcalls (i, c) hc
          simp only [Bool.and_eq_true] at ok
          have shaped := ok.1.1.1
          have empty : (c.bare.isEmpty && c.member.isNone) = false := by
            cases hb : c.bare.isEmpty
            · rfl
            · exact absurd hb nonempty
          rw [empty] at shaped
          simp only [Bool.false_eq_true, ↓reduceIte] at shaped
          have typed : Modules.isTypeId (c.callee.comps.getLast?.getD "") = true := by
            simp only [SourceRecord.typePath, Bool.and_eq_true] at shaped
            exact shaped.2
          have cok := List.all_eq_true.mp calls (i, c) hc
          have cov : SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse c.callee none default) = true := by
            dsimp only at cok
            have spelled : isTypeSpelling (c.callee.comps.getLast?.getD "") = true := typed
            simp only [spelled, Bool.or_true, ↓reduceIte] at cok
            exact cok
          exact tokCov_name cov
    · obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp destr
      try dsimp only at hr
      split at hr <;> try contradiction
      rename_i q0 args _ _ _ _ eq
      obtain rfl := List.mem_singleton.mp hr
      refine rowCov_head (fun t ht => ?_) (fun q k e => ?_)
      · obtain ⟨w, hw, hqw⟩ := List.mem_flatten.mp ht
        have listed : (some i, w, st.site) ∈ sc.d.writtenTypes := by
          simp only [Modules.DeclView.writtenTypes, List.mem_append]
          refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨(i, st), hi, List.mem_append_right _ ?_⟩))
          simp only [eq]
          exact List.mem_map.mpr ⟨w, hw, rfl⟩
        exact items _ _ _ (rawItems_of_written listed) _ hqw
      · cases e
        have ok := List.all_eq_true.mp stmts st (List.of_mem_zip hi).2
        simp only [eq] at ok
        exact tokCov_name ok
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp entry
      refine rowCov_head (fun t ht => ?_) (fun q k e' => by cases e')
      obtain ⟨w, hw, hqw⟩ := List.mem_flatten.mp ht
      have mem : ((none : Point), w, e.site) ∈ rawItems sc.d :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)))
      exact items _ _ _ mem _ hqw
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp generic
    have listed : ((none : Point), g.ty, sc.d.site) ∈ sc.d.writtenTypes := by
      simp only [Modules.DeclView.writtenTypes, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨g, hg, rfl⟩)))))
    exact viaRaw _ (rawItems_of_written listed)
  · obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp suffix
    have listed : row ∈ sc.d.writtenTypes := by
      simp only [Modules.DeclView.writtenTypes, List.mem_append]
      exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨(i, st), hi, List.mem_append_left _ hr⟩))
    exact viaRaw _ (rawItems_of_written listed)

end Kernel.L3.ModuleInput
