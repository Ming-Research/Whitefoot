module

public import Whitefoot.TypeProof.Dependencies

/-! # Paths retained while reading an argument

Reading prefix notation partitions the original tokens. This lets every
nested application use the path list of the record that wrote it. -/

@[expose] public section


namespace Kernel.L3.Selection

open Modules (DeclView WTok TyW Site CallW BindEntry)

variable {d : DeclView} {ts rest : TyW} {ws : List TyW} {t : WTok}
  {pt : Point} {s : Site} {c : CallW} {i : Nat}

theorem partition_items {fuel n : Nat}
    (h : takeItems fuel n ts = some (ws, rest)) : ws.flatten ++ rest = ts := by
  induction fuel generalizing n ts ws rest with
  | zero =>
    cases n <;> simp [takeItems] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ fuel ih =>
    cases n with
    | zero =>
      simp [takeItems] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | succ n =>
      cases ts with
      | nil => contradiction
      | cons tok more =>
        simp only [takeItems] at h
        split at h
        · contradiction
        next subs r hfirst =>
          split at h
          · contradiction
          next others tail hrest =>
            cases h
            simp only [List.flatten_cons, List.cons_append, List.append_assoc, ih hrest, ih hfirst]

def Written (d : DeclView) (ts : TyW) : Prop :=
  ∀ t ∈ ts, ∀ q, q ∈ t.paths → q ∈ d.paths

theorem Written.tail (h : Written d (t :: ts)) : Written d ts :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Written.nested {fuel n : Nat} (hw : Written d (t :: ts))
    (h : takeItems fuel n ts = some (ws, [])) : Written d ws.flatten := by
  have e := partition_items h
  rw [List.append_nil] at e
  rw [e]
  exact hw.tail

theorem Written.single (h : Written d ts) : Written d [ts].flatten := by
  simpa using h

theorem Written.referent (h : Written d ts) (sc : NameScope) (pt : Point) (s : Site) :
    Written d (referentItems sc pt s ts).flatten := by
  unfold referentItems
  split
  · exact h.tail.single
  · split
    · split
      · exact h.nested (by assumption)
      · exact h.single
    · exact h.single
  · exact h.single

private theorem written_list (h : ∀ w ∈ ws, Written d w) : Written d ws.flatten := by
  intro x hx
  obtain ⟨w, hw, hm⟩ := List.mem_flatten.mp hx
  exact h w hw x hm

theorem written_raw (h : (pt, ts, s) ∈ rawItems d) : Written d ts := by
  intro x hx q hq
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨(pt, ts, s), h, List.mem_flatMap.mpr ⟨x, hx, hq⟩⟩))

private theorem written_type (h : (pt, ts, s) ∈ d.writtenTypes) : Written d ts := by
  apply written_raw (pt := pt) (s := s)
  simp only [rawItems, nonInitializerItems, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))

theorem written_const (d : DeclView) : Written d d.constTy := by
  by_cases e : d.constTy.isEmpty = true
  · intro x hx
    simp [List.isEmpty_iff.mp e] at hx
  · apply written_type (pt := none) (s := d.site)
    simp only [Modules.DeclView.writtenTypes, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (by simp [e])))

theorem written_callee (h : (i, c) ∈ d.writtenCalls) : c.callee ∈ d.paths := by
  simp only [Modules.DeclView.paths, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (List.mem_map.mpr ⟨(i, c), h, rfl⟩))))))

theorem written_call (h : (i, c) ∈ d.writtenCalls) :
    Written d c.bare.flatten ∧ Written d c.targs.flatten := by
  have part : ∀ w ∈ c.bare ++ c.targs, Written d w := by
    intro w hw
    apply written_type (pt := some i) (s := c.site)
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨(i, c), h, List.mem_map.mpr ⟨w, hw, rfl⟩⟩))
  exact ⟨written_list fun w hw => part w (List.mem_append.mpr (Or.inl hw)),
    written_list fun w hw => part w (List.mem_append.mpr (Or.inr hw))⟩

theorem written_ctor (h : c ∈ d.initializerCalls) : Written d c.bare.flatten := by
  apply Written.tail (t := .name c.callee c.bare.length)
  apply written_raw (pt := none) (s := c.site)
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c, h, rfl⟩))

theorem written_expansion (h : (pt, ts, s) ∈ expansionItems d) : Written d ts := by
  rcases List.mem_append.mp h with ordinary | init
  · exact written_raw (List.mem_append.mpr (.inl ordinary))
  obtain ⟨c, hc, mem⟩ := List.mem_flatMap.mp init
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp mem
  cases eq
  intro x hx
  exact written_ctor hc x (List.mem_flatten.mpr ⟨ts, hw, hx⟩)

theorem written_stream {e : BindEntry} (h : e ∈ d.entries) : Written d (entryStream e) := by
  intro x hx q hq
  rcases List.mem_cons.mp hx with rfl | hx
  · change q ∈ e.fn.callablePaths at hq
    simp only [Modules.DeclView.paths, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨e, h, hq⟩))))))
  · obtain ⟨w, hw, hm⟩ := List.mem_flatten.mp hx
    refine written_raw (d := d) (pt := none) (ts := w) (s := e.site) ?_ x hm q hq
    simp only [rawItems, nonInitializerItems, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨e, h, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)))

theorem written_entry {e : BindEntry} (h : e ∈ d.entries) : Written d (entryItem e) := by
  unfold entryItem
  split
  · exact written_stream h
  · intro x hx
    contradiction

theorem written_entries (d : DeclView) : Written d (d.entries.map entryItem).flatten := by
  apply written_list
  intro w hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  exact written_entry he

theorem written_binding {q : Modules.Path} (h : d.bindsTo = some (q, ws)) :
    Written d ws.flatten := by
  apply written_list
  intro w hw
  apply written_raw (pt := none) (s := d.site)
  simp only [rawItems, nonInitializerItems, List.mem_append, h, Option.map_some, Option.getD_some]
  exact Or.inl (Or.inr (List.mem_map.mpr ⟨w, hw, rfl⟩))

theorem written_member {m : Modules.MemberView} (h : m ∈ d.members) (hw : ts ∈ signatureTypes m.sig) :
    Written d ts := by
  apply written_raw (pt := none) (s := m.site)
  simp only [rawItems, nonInitializerItems, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨m, h, List.mem_map.mpr ⟨ts, hw, rfl⟩⟩))))

/-! ## Paths of bindings supplying const arguments -/

private theorem tail_written (h : Written d ts) : Written d ts.tail := by
  cases ts with
  | nil => exact h
  | cons => exact h.tail

/-- The tokens of a root come from the declaring record, whole or after a
head that names one of the record's paths. -/
def RootTokens (d : DeclView) (ts : TyW) : Prop :=
  Written d ts ∨ ∃ t rest, ts = t :: rest ∧ Written d rest ∧ ∀ q, t.path? = some q → q ∈ d.paths

private theorem type_root {r : ConstRoot} (h : r ∈ d.writtenTypes) : RootTokens d r.2.1 := by
  obtain ⟨pt, ts, s⟩ := r
  exact .inl (written_type h)

private theorem headed {q p : Modules.Path} {t : WTok} (named : t.path? = some q) (h : q ∈ d.paths)
    (some' : t.path? = some p) : p ∈ d.paths := by
  rw [named] at some'
  cases some'
  exact h

private theorem signature_root {r : Site × Modules.Param × Bool}
    (h : r ∈ d.signatureTypeRoots) : Written d r.2.1.ty := by
  have part (site : Site) (sig : Modules.FnSigW)
      (mem : r ∈ sig.params.map (fun p => (site, p, false)) ++
        sig.results.map (fun p => (site, p, true))) : r.2.1.ty ∈ signatureTypes sig := by
    rcases List.mem_append.mp mem with hp | hr
    · obtain ⟨p, param, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map.mpr ⟨p, List.mem_append_left _ param, rfl⟩
    · obtain ⟨p, result, rfl⟩ := List.mem_map.mp hr
      exact List.mem_map.mpr ⟨p, List.mem_append_right _ result, rfl⟩
  simp only [Modules.DeclView.signatureTypeRoots, List.mem_append] at h
  rcases h with hf | hm
  · obtain ⟨sig, hs, hr⟩ := List.mem_flatMap.mp hf
    apply written_raw (pt := none) (s := d.site)
    unfold rawItems
    iterate 4 apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨sig, hs, part d.site sig hr⟩, rfl⟩
  · obtain ⟨m, hm, hr⟩ := List.mem_flatMap.mp hm
    exact written_member hm (part m.site m.sig hr)

private theorem header_root {r : ConstRoot} (h : r ∈ d.constHeader) :
    RootTokens d r.2.1 := by
  simp only [Modules.DeclView.constHeader, Modules.DeclView.constHeaderPrefix, List.mem_append] at h
  rcases h with (((hb | hp) | hs) | hf) | hc
  · obtain ⟨⟨q, args⟩, ha, rfl⟩ := List.mem_map.mp hb
    have bind : d.bindsTo = some (q, args) := by
      cases e : d.bindsTo with
      | none => simp [e] at ha
      | some pair =>
        rw [e] at ha
        exact congrArg some (List.mem_singleton.mp ha).symm
    refine .inr ⟨_, _, rfl, written_binding bind, fun p => headed rfl ?_⟩
    simp only [Modules.DeclView.paths, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [bind]))))
  · apply type_root
    unfold Modules.DeclView.writtenTypes
    iterate 5 apply List.mem_append_left
    exact hp
  · obtain ⟨⟨site, p, result⟩, hx, rfl⟩ := List.mem_map.mp hs
    exact .inl (signature_root hx)
  · apply type_root
    unfold Modules.DeclView.writtenTypes
    iterate 3 apply List.mem_append_left
    exact List.mem_append_right _ hf
  · apply type_root
    unfold Modules.DeclView.writtenTypes
    iterate 2 apply List.mem_append_left
    exact List.mem_append_right _ hc

private theorem application_root {r : ConstRoot} (h : r ∈ d.applicationRoots) :
    RootTokens d r.2.1 := by
  simp only [Modules.DeclView.applicationRoots, List.mem_append] at h
  rcases h with ((hc | hw) | hd) | he
  · obtain ⟨c, ctor, rfl⟩ := List.mem_map.mp hc
    exact .inl (written_raw (pt := none) (s := c.site)
      (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c, ctor, rfl⟩))))
  · obtain ⟨⟨i, c⟩, hc, hm⟩ := List.mem_flatMap.mp hw
    try dsimp only at hm
    rcases List.mem_append.mp hm with h | h
    · split at h <;> try contradiction
      obtain rfl := List.mem_singleton.mp h
      exact .inr ⟨_, _, rfl, (written_call hc).2, fun p => headed rfl (written_callee hc)⟩
    · split at h <;> try contradiction
      obtain rfl := List.mem_singleton.mp h
      exact .inr ⟨_, _, rfl, (written_call hc).1, fun p => headed rfl (written_callee hc)⟩
  · obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp hd
    try dsimp only at hr
    split at hr <;> try contradiction
    rename_i q args _ _ _ _ eq
    obtain rfl := List.mem_singleton.mp hr
    refine .inr ⟨_, _, rfl, ?_, fun p => headed (q := q) rfl ?_⟩
    rotate_left
    · simp only [Modules.DeclView.paths, List.mem_append]
      refine Or.inl (Or.inr (List.mem_filterMap.mpr ⟨st, (List.of_mem_zip hi).2, ?_⟩))
      simp only [eq]
    apply written_list
    intro w hw
    apply written_type (pt := some i) (s := st.site)
    unfold Modules.DeclView.writtenTypes
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(i, st), hi, List.mem_append_right _ ?_⟩
    try dsimp only
    rw [eq]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  · obtain ⟨e, entry, rfl⟩ := List.mem_map.mp he
    exact .inl (written_stream entry)

private theorem written_root {r : ConstRoot} (h : r ∈ d.constRoots) : RootTokens d r.2.1 := by
  simp only [Modules.DeclView.constRoots, List.mem_append] at h
  rcases h with ((hh | ha) | hg) | hs
  · exact header_root hh
  · exact application_root ha
  · apply type_root
    unfold Modules.DeclView.writtenTypes
    iterate 4 apply List.mem_append_left
    exact List.mem_append_right _ hg
  · obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp hs
    apply type_root
    unfold Modules.DeclView.writtenTypes
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨(i, st), hi, List.mem_append_left _ hr⟩

/-- A const application can start at a synthetic head. Every argument
following that head still comes from the declaring record's tokens. -/
theorem written_root_tail {r : ConstRoot} (h : r ∈ d.constRoots) : Written d r.2.1.tail := by
  rcases written_root h with whole | ⟨t, rest, eq, tail, _⟩
  · exact tail_written whole
  · rw [eq]
    exact tail

private theorem path_listed {q : Modules.Path} (h : t.path? = some q) : q ∈ t.paths := by
  cases t <;> cases h
  · exact List.mem_cons_self
  · exact List.mem_cons_self

/-- Every name a root writes, its head's included, is a path of the record. -/
theorem written_root_path {r : ConstRoot} (h : r ∈ d.constRoots) (mem : t ∈ r.2.1) {q : Modules.Path}
    (name : t.path? = some q) : q ∈ d.paths := by
  rcases written_root h with whole | ⟨x, rest, eq, tail, head⟩
  · exact whole t mem q (path_listed name)
  · rw [eq] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact head q name
    · exact tail t later q (path_listed name)

end Kernel.L3.Selection
