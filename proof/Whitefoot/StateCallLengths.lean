module

public import Whitefoot.StateCallsAgree
public import Whitefoot.Judge

/-!
# An accepted row names the lengths its regions lie by (parts L6 and L8)

A part of a window and a page lie by the length of what they are taken from,
and the store after a call that writes that length through another reference
has them elsewhere. EFF-1 refuses a row that names such a place and no length
of it, and a write entry of any measure but the length of a window.
`rowLengths` gives both of the regions the setting has for the function, so
that EFF-5 compared the length a region lies by with every write of the call.
-/

@[expose] public section


namespace Kernel

/-! ## What acceptance says of an entry -/

section Row

variable {T K : Type} [TypeSys T]

/-- An entry of a row EFF-1 accepts: it is rooted at a reference parameter,
writes no measure but the length of a window, and misses no length. -/
theorem eff1Check_entry {params : List (BoundaryParam T)} {row : EffRow} (h : eff1Check params row = none)
    {e : Entry} (he : e ∈ row) :
    e.root ∈ (params.filter fun p => p.mode != .owned).map (·.name) ∧
      (∀ p, params.find? (·.name == e.root) = some p → e.writesOtherMeasure p.type = false) ∧
      missingLength row e = none := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hr : i ∈ List.range row.length := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1
  unfold eff1Check at h
  dsimp only at h
  obtain ⟨judged, lengths⟩ := List.append_eq_nil_iff.mp (List.head?_eq_none_iff.mp h)
  have at_ := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp judged).1 i hr
  have named := List.filterMap_eq_nil_iff.mp lengths i hr
  have last : missingLength row e = none := by
    cases hl : missingLength row e with
    | none => rfl
    | some k =>
      simp only [hi, Option.bind_some, hl, Option.map_some] at named
      cases named
  simp only [hi] at at_
  split at at_
  · cases at_
  · split at at_
    · cases at_
    · rename_i root
      split at at_
      · cases at_
      · split at at_
        · cases at_
        · split at at_
          · cases at_
          · split at at_
            · cases at_
            · rename_i fixed
              refine ⟨?_, fun p hp => ?_, last⟩
              · cases hc : ((params.filter fun p => p.mode != .owned).map (·.name)).contains e.root with
                | true => exact List.contains_iff_mem.mp hc
                | false => exact absurd (by rw [hc]; rfl) root
              · rw [hp] at fixed
                cases hw : e.writesOtherMeasure p.type with
                | false => rfl
                | true => exact absurd hw fixed

/-- Each position along an entry of a row EFF-1 accepts is named by a value
parameter of type `u64`. -/
theorem eff1Check_names {params : List (BoundaryParam T)} {row : EffRow} (h : eff1Check params row = none)
    {e : Entry} (he : e ∈ row) : ∀ s ∈ e.steps, ∀ n ∈ s.names, ∃ p ∈ params, p.name = n ∧ p.mode = .owned ∧
      TypeSys.intRange p.type = some (0, 18446744073709551615) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hr : i ∈ List.range row.length := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1
  unfold eff1Check at h
  dsimp only at h
  have at_ := List.filterMap_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.head?_eq_none_iff.mp h)).1).1 i hr
  simp only [hi] at at_
  have named : e.misnamed params = none := by
    cases hm : e.misnamed params with
    | none => rfl
    | some n =>
      simp only [hm] at at_
      split at at_
      · cases at_
      · split at at_
        · cases at_
        · split at at_ <;> cases at_
  intro s hs n hn
  have shown := List.find?_eq_none.mp named n (List.mem_flatMap.mpr ⟨s, hs, hn⟩)
  have shown : namesU64 params n = true := by
    cases eq : namesU64 params n with
    | true => rfl
    | false => exact absurd (by rw [eq]; rfl) shown
  obtain ⟨p, hp, all⟩ := List.any_eq_true.mp shown
  obtain ⟨front, range⟩ := Bool.and_eq_true_iff.mp all
  obtain ⟨name, mode⟩ := Bool.and_eq_true_iff.mp front
  exact ⟨p, hp, eq_of_beq name, eq_of_beq mode, eq_of_beq range⟩

/-- A part or page has a companion on the same parameter. Keep the
written path so that callers can substitute their own argument. -/
theorem eff1Check_length {params : List (BoundaryParam T)} {row : EffRow}
    (form : eff1Check params row = none) {e : Entry} (he : e ∈ row)
    {k : Nat} {step : RStep} (here : e.steps[k]? = some step) (uses : step.byLength = true) :
    ∃ o ∈ row, (o.root == e.root) = true ∧
      (o.steps == e.steps.take k ++ [.measure "len"] || o.steps.isPrefixOf (e.steps.take k)) = true := by
  have covered := (eff1Check_entry form he).2.2
  unfold missingLength at covered
  have at_ := List.find?_eq_none.mp covered k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp here).1)
  change ¬ ((e.steps[k]?).any RStep.byLength && !row.any (·.namesLength e.root (e.steps.take k))) = true at at_
  have found : row.any (·.namesLength e.root (e.steps.take k)) = true := by
    cases hf : row.any (·.namesLength e.root (e.steps.take k)) with
    | true => rfl
    | false => exact absurd (by rw [here, hf]; simp [uses]) at_
  obtain ⟨o, ho, named⟩ := List.any_eq_true.mp found
  exact ⟨o, ho, Bool.and_eq_true_iff.mp named⟩

/-- EFF-1 accepts the row of every function of an accepted program, whether or
not it has a body. -/
theorem fnCheck_row [DecidableEq T] [ContractReads K] {prog : Prog T K} {states : Nat → OverlapAt T} {f : Fn T K}
    (h : fnCheck prog states f = none) : eff1Check f.boundary.params f.boundary.row = none := by
  unfold fnCheck at h
  cases hb : f.body with
  | none =>
    simp only [hb] at h
    cases e : eff1Check f.boundary.params f.boundary.row with
    | none => rfl
    | some x => rw [e] at h; cases h
  | some b =>
    simp only [hb] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i form
            exact form

end Row

/-! ## A region by its declared path -/

/-- Whether a selection names its slots by the length. -/
def SRowSelection.byLength : SRowSelection → Bool
  | .window _ | .page _ => true
  | _ => false

theorem SRowSelection.declared_cases (s : SRowSelection) :
    s = .whole ∨ (∃ i, s = .segment i) ∨ s.declared = [.inr s] := by
  cases s with
  | whole => exact .inl rfl
  | segment i => exact .inr (.inl ⟨i, rfl⟩)
  | _ => exact .inr (.inr rfl)

private theorem some_inj {l l' : List DeclaredStep} (h : l.map some = l'.map some) : l = l' :=
  (List.map_inj_right (f := some) (fun _ _ => Option.some.inj)).mp h

private theorem inl_inj {l l' : SPath} (h : (l.map Sum.inl : List DeclaredStep) = l'.map Sum.inl) : l = l' :=
  (List.map_inj_right (f := (Sum.inl : SStep → DeclaredStep)) (fun _ _ => Sum.inl.inj)).mp h

private theorem not_plain {l : SPath} {s : SRowSelection} : (Sum.inr s : DeclaredStep) ∉ l.map Sum.inl := by
  intro h
  obtain ⟨_, _, e⟩ := List.mem_map.mp h
  cases e

private theorem split_plain : ∀ {a b : SPath} {x y : SRowSelection} {c d : List DeclaredStep},
    a.map Sum.inl ++ Sum.inr x :: c = b.map Sum.inl ++ Sum.inr y :: d → a = b ∧ x = y ∧ c = d
  | [], [], _, _, _, _, h => by
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | s :: a, t :: b, x, y, c, d, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rest⟩ := split_plain h
    exact ⟨rfl, rest⟩

/-- A region whose declared path is a measure below the steps `q` is that
measure at `q`. -/
theorem RowRegion.of_measure {r : RowRegion} {q : SPath} {m : String}
    (h : r.declared = q.map Sum.inl ++ [Sum.inr (.measure m)]) :
    r.path = q ∧ r.selection = .measure m ∧ r.suffix = [] := by
  obtain ⟨p, sel, suf⟩ := r
  have h : p.map Sum.inl ++ sel.declared ++ suf.map Sum.inl = q.map Sum.inl ++ [Sum.inr (.measure m)] := h
  have ends : (Sum.inr (.measure m) : DeclaredStep) ∈ p.map Sum.inl ++ sel.declared ++ suf.map Sum.inl := by
    rw [h]
    exact List.mem_append_right _ List.mem_cons_self
  rcases sel.declared_cases with rfl | ⟨i, rfl⟩ | e
  · rcases List.mem_append.mp ends with e | e
    · rcases List.mem_append.mp e with e | e
      · exact (not_plain e).elim
      · cases e
    · exact (not_plain e).elim
  · rcases List.mem_append.mp ends with e | e
    · rcases List.mem_append.mp e with e | e
      · exact (not_plain e).elim
      · cases List.mem_singleton.mp e
    · exact (not_plain e).elim
  · rw [e, List.append_assoc] at h
    obtain ⟨e1, e2, e3⟩ := split_plain
      (show p.map Sum.inl ++ Sum.inr sel :: suf.map Sum.inl = q.map Sum.inl ++ [Sum.inr (.measure m)] from h)
    exact ⟨e1, e2, List.map_eq_nil_iff.mp e3⟩

/-- The step of a path that writes a region's selection, and what stands
before and after it. -/
private theorem step_of {r : RowRegion} {p : List RStep} (h : writtenAs r p = true)
    (hs : r.selection.declared = [.inr r.selection]) :
    ∃ before step after, p = before ++ step :: after ∧
      before.map declaredStep = (r.path.map Sum.inl : List DeclaredStep).map some ∧
      declaredStep step = some (.inr r.selection) ∧
      after.map declaredStep = (r.suffix.map Sum.inl : List DeclaredStep).map some := by
  have e : p.map declaredStep =
      ((r.path.map Sum.inl ++ r.selection.declared ++ r.suffix.map Sum.inl : List DeclaredStep)).map some :=
    of_decide_eq_true h
  rw [hs, List.append_assoc, List.map_append] at e
  obtain ⟨before, rest, hp, hb, hr⟩ := List.map_eq_append_iff.mp e
  obtain ⟨step, after, hrest, hstep, hafter⟩ := List.map_eq_cons_iff.mp
    (show rest.map declaredStep = some (Sum.inr r.selection) :: (r.suffix.map Sum.inl).map some from hr)
  exact ⟨before, step, after, by rw [hp, hrest], hb, hstep, hafter⟩

/-- A step that writes such a selection names its slots by the length too. -/
private theorem step_byLength {step : RStep} {s : SRowSelection} (h : declaredStep step = some (.inr s))
    (hs : s.byLength = true) : step.byLength = true := by
  cases step with
  | part _ => rfl
  | page _ => rfl
  | measure m =>
    cases Sum.inr.inj (Option.some.inj h)
    cases hs
  | range lo hi =>
    cases Sum.inr.inj (Option.some.inj h)
    cases hs
  | field _ => cases Option.some.inj h
  | payload _ _ => cases Option.some.inj h
  | index _ => cases Option.some.inj h
  | below _ _ => cases h

/-! ## The regions of a function's row -/

/-- The regions a function's row names below the parameter `x`, read or
written, at the supporting word of each measure [EFF-1]. -/
def rowRegions (σ : StateSetting) (name x : String) : List RowRegion :=
  (σ.rowPaths name x).map RowRegion.readWord ++ ((σ.rowWrites name).filter (·.1 == x)).map (·.2)

theorem mem_rowRegions {σ : StateSetting} {name x : String} {r : RowRegion} :
    r ∈ rowRegions σ name x ↔ (x, r) ∈ σ.rowWrites name ∨ r ∈ (σ.rowPaths name x).map RowRegion.readWord := by
  unfold rowRegions
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · exact .inr h
    · obtain ⟨⟨y, s⟩, hm, e⟩ := List.mem_map.mp h
      obtain ⟨hm, same⟩ := List.mem_filter.mp hm
      have ey : y = x := eq_of_beq same
      have es : s = r := e
      rw [← ey, ← es]
      exact .inl hm
  · rintro (h | h)
    · exact .inr (List.mem_map.mpr ⟨(x, r), List.mem_filter.mpr ⟨h, beq_self_eq_true x⟩, rfl⟩)
    · exact .inl h

private theorem original_region {σ : StateSetting} {name x : String} {r : RowRegion}
    (h : r ∈ rowRegions σ name x) (ne : r.selection ≠ .measure "len") :
    (x, r) ∈ σ.rowWrites name ∨ r ∈ σ.rowPaths name x := by
  rcases mem_rowRegions.mp h with hw | hr
  · exact .inl hw
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp hr
  unfold RowRegion.readWord at eq
  split at eq
  · exact absurd (congrArg RowRegion.selection eq.symm) ne
  · exact .inr (eq ▸ hq)

/-- What an accepted function's rows say of lengths.

- `written`: a measure the row writes is a length.
- `beside`: each part of a window and each page the row names below a
  parameter has among the regions below that parameter the length of the place
  it is taken from, or that place or one around it as a whole. -/
structure RowLengths (σ : StateSetting) (name : String) : Prop where
  written : ∀ x r m, (x, r) ∈ σ.rowWrites name → r.selection = .measure m → m = "len"
  beside : ∀ x, ∀ r ∈ rowRegions σ name x, r.selection.byLength = true → ∃ r' ∈ rowRegions σ name x,
    (r'.path = r.path ∧ r'.selection = .measure "len" ∧ r'.suffix = []) ∨
      (r'.selection = .whole ∧ r'.path ++ r'.suffix <+: r.path)

section Regions

variable {σ : StateSetting} {T K : Type} [TypeSys T] [ContractReads K] {name : String} {sig : EntrySig σ} {tyOf : T → σ.Ty}
  {b : Boundary T K}

omit [TypeSys T] [ContractReads K] in
private theorem of_entriesOf {cat : Cat} {x : String} {p : List RStep} (h : (x, p) ∈ b.entriesOf cat) :
    ∃ e ∈ b.row, e.cat = cat ∧ e.root = x ∧ e.steps = p := by
  obtain ⟨e, he, same⟩ := List.mem_map.mp h
  obtain ⟨he, kind⟩ := List.mem_filter.mp he
  exact ⟨e, he, eq_of_beq kind, congrArg Prod.fst same, congrArg Prod.snd same⟩

private theorem write_entry (agrees : CallViewsAgree name sig tyOf b) {x : String} {r : RowRegion}
    (h : (x, r) ∈ σ.rowWrites name) :
    ∃ e ∈ b.row, e.cat = .writes ∧ e.root = x ∧ writtenAs r e.steps = true := by
  have all := agrees.regions
  unfold Boundary.regionsRead at all
  obtain ⟨p, hp, hw⟩ := regionsWritten_left (Bool.and_eq_true_iff.mp all).2 h
  obtain ⟨e, he, kind, root, steps⟩ := of_entriesOf hp
  exact ⟨e, he, kind, root, by rw [steps]; exact hw⟩

/-- Each region of an accepted row is the region of one of its entries. -/
theorem region_entry (agrees : CallViewsAgree name sig tyOf b) (form : eff1Check b.params b.row = none)
    {x : String} {r : RowRegion} (h : r ∈ rowRegions σ name x) :
    ∃ e ∈ b.row, e.root = x ∧ writtenAs r e.steps = true := by
  rcases mem_rowRegions.mp h with h | h
  · obtain ⟨e, he, _, root, hw⟩ := write_entry agrees h
    exact ⟨e, he, root, hw⟩
  · obtain ⟨q, hq, _⟩ := List.mem_map.mp h
    have tokens : q.rowTokens ∈ ((b.rowEntries .reads).filter (·.1 == x)).map fun e => some e.2 := by
      rw [← agrees.reads x]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    obtain ⟨p, hp, _⟩ := List.mem_map.mp tokens
    obtain ⟨hp, same⟩ := List.mem_filter.mp hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have root : e.root = x := eq_of_beq same
    have isRef := (eff1Check_entry form (List.mem_filter.mp he).1).1
    rw [root] at isRef
    have all := agrees.regions
    unfold Boundary.regionsRead at all
    have at_ := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).1 x isRef
    obtain ⟨p, hp, hw⟩ := regionsWritten_left at_ (x := x) (d := r) (List.mem_map.mpr ⟨r, h, rfl⟩)
    obtain ⟨e, he, _, root, steps⟩ := of_entriesOf (List.mem_filter.mp hp).1
    exact ⟨e, he, root, by rw [steps]; exact hw⟩

private theorem entry_region (agrees : CallViewsAgree name sig tyOf b) (form : eff1Check b.params b.row = none)
    {e : Entry} (he : e ∈ b.row) : ∃ r ∈ rowRegions σ name e.root, writtenAs r e.steps = true := by
  have all := agrees.regions
  unfold Boundary.regionsRead at all
  obtain ⟨reads, writes⟩ := Bool.and_eq_true_iff.mp all
  have mem : ∀ cat, e.cat = cat → (e.root, e.steps) ∈ b.entriesOf cat := fun cat kind =>
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by rw [kind]; exact beq_self_eq_true cat⟩, rfl⟩
  cases kind : e.cat with
  | writes =>
    obtain ⟨r, hr, hw⟩ := regionsWritten_right writes (mem _ kind)
    exact ⟨r, mem_rowRegions.mpr (.inl hr), hw⟩
  | reads =>
    have at_ := List.all_eq_true.mp reads e.root (eff1Check_entry form he).1
    obtain ⟨r, hr, hw⟩ := regionsWritten_right at_ (x := e.root) (p := e.steps)
      (List.mem_filter.mpr ⟨mem _ kind, beq_self_eq_true e.root⟩)
    obtain ⟨s, hs, same⟩ := List.mem_map.mp hr
    have es : s = r := congrArg Prod.snd same
    rw [es] at hs
    exact ⟨r, mem_rowRegions.mpr (.inr hs), hw⟩

/-- The length stands beside a region that lies by it, by declared paths. -/
private theorem length_beside (agrees : CallViewsAgree name sig tyOf b) (form : eff1Check b.params b.row = none)
    {x : String} {r : RowRegion} (hr : r ∈ rowRegions σ name x) (hs : r.selection.byLength = true) :
    ∃ r' ∈ rowRegions σ name x, r'.declared = r.path.map Sum.inl ++ [Sum.inr (.measure "len")] ∨
      r'.declared <+: r.path.map Sum.inl := by
  obtain ⟨e, he, root, hw⟩ := region_entry agrees form hr
  have shown : r.selection.declared = [.inr r.selection] := by
    rcases r.selection.declared_cases with h | ⟨i, h⟩ | h
    · rw [h] at hs
      cases hs
    · rw [h] at hs
      cases hs
    · exact h
  obtain ⟨before, step, after, hp, hb, hstep, _⟩ := step_of hw shown
  have here : e.steps[before.length]? = some step := by rw [hp]; simp
  obtain ⟨o, ho, sameRoot, covers⟩ := eff1Check_length form he here (step_byLength hstep hs)
  rw [show e.steps.take before.length = before by rw [hp]; simp] at covers
  obtain ⟨r', hr', hw'⟩ := entry_region agrees form ho
  rw [(eq_of_beq sameRoot).trans root] at hr'
  have written : o.steps.map declaredStep = r'.declared.map some := of_decide_eq_true hw'
  refine ⟨r', hr', ?_⟩
  rcases Bool.or_eq_true_iff.mp covers with same | around
  · refine .inl (some_inj ?_)
    rw [← written, eq_of_beq same, List.map_append, List.map_append, hb]
    rfl
  · obtain ⟨rest, h⟩ := List.isPrefixOf_iff_prefix.mp around
    rw [← h, List.map_append, written] at hb
    obtain ⟨front, back, whole, hfront, _⟩ := List.map_eq_append_iff.mp hb.symm
    rw [some_inj hfront] at whole
    exact .inr ⟨back, whole.symm⟩

private theorem length_written (agrees : CallViewsAgree name sig tyOf b) (form : eff1Check b.params b.row = none)
    {x : String} {r : RowRegion} {m : String} (hr : (x, r) ∈ σ.rowWrites name) (hs : r.selection = .measure m)
    (last : r.suffix = []) : m = "len" := by
  obtain ⟨e, he, kind, _, hw⟩ := write_entry agrees hr
  obtain ⟨before, step, after, hp, _, hstep, hafter⟩ := step_of hw (by rw [hs]; rfl)
  rw [last] at hafter
  have none_ : after = [] := List.map_eq_nil_iff.mp hafter
  rw [hs] at hstep
  have isMeasure : step = .measure m := declaredStep_injective (by rw [hstep]; rfl) hstep
  have ends : e.steps.getLast? = some (.measure m) := by
    rw [hp, none_, isMeasure]
    simp
  obtain ⟨isRef, fixed, _⟩ := eff1Check_entry form he
  obtain ⟨p, hmem, hname⟩ := List.mem_map.mp isRef
  cases found : b.params.find? (·.name == e.root) with
  | none =>
    have no := List.find?_eq_none.mp found p (List.mem_filter.mp hmem).1
    exact absurd (by rw [hname]; exact beq_self_eq_true e.root) no
  | some q =>
    have fixed := fixed q found
    by_cases hm : m = "len"
    · exact hm
    · simp [Entry.writesOtherMeasure, kind, ends, hm] at fixed

end Regions

/-! ## The types a region is taken at -/

/-- A subscript on a path of elements is taken from a type whose subscript
selects no segment. -/
theorem SubscriptsElements.at_index {σ : StateSetting} {i : String} {rest : SPath} : ∀ {p : SPath} {t base : σ.Ty},
    SubscriptsElements σ t (p ++ .index i :: rest) → pathTy σ t p = some base →
      ∀ tc, σ.rangeCells = some tc → tc.segmented base = false
  | [], _, _, h, e, tc, hc => by
    cases e
    exact h.1 i rfl tc hc
  | s :: p, t, base, h, e, tc, hc => by
    rw [pathTy_cons] at e
    cases hu : pathTy σ t [s] with
    | none =>
      rw [hu] at e
      cases e
    | some u =>
      rw [hu] at e
      exact SubscriptsElements.at_index (h.2 u hu) e tc hc

private theorem same_entry {α : Type} : ∀ {l : List (String × α)}, (l.map (·.1)).Nodup → ∀ {p q : String × α},
    p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, h, _, _ => absurd h List.not_mem_nil
  | a :: l, distinct, p, q, hp, hq, e => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hp with ep | hp <;> rcases List.mem_cons.mp hq with eq | hq
    · rw [ep, eq]
    · exact absurd (List.mem_map.mpr ⟨q, hq, by rw [← e, ep]⟩) distinct.1
    · exact absurd (List.mem_map.mpr ⟨p, hp, by rw [e, eq]⟩) distinct.1
    · exact same_entry distinct.2 hp hq e

/-! ## The rows of an accepted program -/

/-- The rows the setting gives a function of an accepted program, whether or
not it has a body, write no measure but a length, and name the length of each
place they name a part or a page of. Chapter 9 judged the entries [EFF-1], and
`CallReading` says that the regions are those entries. -/
theorem rowLengths {σ : StateSetting} {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {src : Source}
    {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)} {tyOf : T → σ.Ty}
    {functions : Prog T K} {states : String → Nat → OverlapAt T} (reading : StateReading src prm sp bound)
    (calls : CallReading src sp tyOf functions) (accepts : Accepted functions states) {f : SourceFn}
    (hf : f ∈ src.fns) : RowLengths σ f.name := by
  obtain ⟨g, hg, named⟩ : ∃ g ∈ functions, functions.fn? f.name = some g := by
    cases found : functions.fn? f.name with
    | some g => exact ⟨g, List.mem_of_find?_eq_some found, rfl⟩
    | none =>
      have none_ : functions.filter (·.name == f.name) = [] :=
        List.filter_eq_nil_iff.mpr fun g hg => List.find?_eq_none.mp found g hg
      have one := calls.once f hf
      rw [none_] at one
      cases one
  have hb : boundaryOf functions f.name = some g.boundary := by
    unfold boundaryOf
    rw [named]
    rfl
  have form := fnCheck_row (accepts g hg)
  obtain ⟨sig, he, agrees, _⟩ := stateCallsAgree reading calls hf hb
  have placed := reading.rows.placed f hf sig he
  refine ⟨fun x r m hr hs => ?_, fun x r hr hs => ?_⟩
  · obtain ⟨_, _, _, _, t, _, typed, _⟩ := placed x r (.inl hr)
    refine length_written agrees form hr hs ?_
    unfold RowRegion.typedAt at typed
    cases hp : pathTy σ t r.path with
    | none =>
      rw [hp] at typed
      cases typed
    | some base =>
      rw [hp, hs] at typed
      exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp typed).1
  · obtain ⟨r', hr', beside⟩ := length_beside agrees form hr hs
    refine ⟨r', hr', beside.imp RowRegion.of_measure fun around => ?_⟩
    obtain ⟨rest, h⟩ := around
    have h : r'.path.map Sum.inl ++ r'.selection.declared ++ r'.suffix.map Sum.inl ++ rest = r.path.map Sum.inl := h
    rcases r'.selection.declared_cases with whole | ⟨i, segment⟩ | shown
    · refine ⟨whole, ?_⟩
      rw [whole] at h
      have h : (r'.path ++ r'.suffix).map Sum.inl ++ rest = r.path.map Sum.inl := by
        rw [← h, List.map_append]
        simp [SRowSelection.declared]
      obtain ⟨front, back, all, hfront, _⟩ := List.map_eq_append_iff.mp h.symm
      rw [inl_inj hfront] at all
      exact ⟨back, all.symm⟩
    · exfalso
      rw [segment] at h
      have h : (r'.path ++ [SStep.index i]).map Sum.inl ++ (r'.suffix.map Sum.inl ++ rest) = r.path.map Sum.inl := by
        rw [← h, List.map_append]
        simp [SRowSelection.declared]
      obtain ⟨front, back, all, hfront, _⟩ := List.map_eq_append_iff.mp h.symm
      rw [inl_inj hfront, List.append_assoc] at all
      obtain ⟨p, hp, ep, _, t, ht, _, elements, _⟩ := placed x r (original_region hr (by intro e; rw [e] at hs; cases hs))
      obtain ⟨p', hp', ep', _, t', ht', typed, _, selects⟩ := placed x r' (original_region hr' (by rw [segment]; nofun))
      obtain ⟨sig', he', _, names, _⟩ := reading.entry f hf
      rw [he] at he'
      cases he'
      have distinct : (sig.params.map (·.1)).Nodup := by
        rw [names]
        exact (List.nodup_append.mp (reading.keys f hf)).1
      have one := same_entry distinct hp hp' (ep.trans ep'.symm)
      rw [← one, ht] at ht'
      cases ht'
      rw [all] at elements
      cases hbase : pathTy σ t r'.path with
      | none =>
        unfold RowRegion.typedAt at typed
        rw [hbase] at typed
        cases typed
      | some base =>
        have at_ := (selects base hbase).1
        rw [segment] at at_
        obtain ⟨tc, cells, segmented, _⟩ := at_
        rw [SubscriptsElements.at_index elements hbase tc cells] at segmented
        cases segmented
    · exfalso
      rw [shown] at h
      refine not_plain (l := r.path) (s := r'.selection) ?_
      rw [← h]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))

end Kernel
