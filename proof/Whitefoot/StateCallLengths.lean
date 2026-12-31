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
          · rename_i fixed
            refine ⟨?_, fun p hp => ?_, last⟩
            · cases hc : ((params.filter fun p => p.mode != .owned).map (·.name)).contains e.root with
              | true => exact List.contains_iff_mem.mp hc
              | false => exact absurd (by rw [hc]; rfl) root
            · rw [hp] at fixed
              cases hw : e.writesOtherMeasure p.type with
              | false => rfl
              | true => exact absurd hw fixed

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
        · rename_i form
          exact form

end Row

/-! ## A region by its declared path -/

/-- Whether a selection names its slots by the length. -/
def SRowSelection.byLength : SRowSelection → Bool
  | .window _ | .reached _ | .page _ => true
  | _ => false

private theorem some_inj {l l' : List DeclaredStep} (h : l.map some = l'.map some) : l = l' :=
  (List.map_inj_right (f := some) (fun _ _ => Option.some.inj)).mp h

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

/-- What an accepted function's rows say of lengths.

- `written`: a measure the row writes is a length.
- `beside`: each part of a window and each page the row names below a
  parameter, wherever the path has it, has among the regions below that
  parameter the length of the place it is taken from, or that place or one
  around it as a whole. -/
structure RowLengths (σ : StateSetting) (name : String) : Prop where
  written : ∀ x r m, (x, r) ∈ σ.rowWrites name → r.declared.getLast? = some (.inr (.measure m)) → m = "len"
  beside : ∀ x, ∀ r ∈ rowRegions σ name x, ∀ front sel back, r.declared = front ++ .inr sel :: back →
    sel.byLength = true → ∃ r' ∈ rowRegions σ name x,
      r'.declared = front ++ [.inr (.measure "len")] ∨ r'.declared <+: front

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

private theorem region_entry (agrees : CallViewsAgree name sig tyOf b) (form : eff1Check b.params b.row = none)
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
    {x : String} {r : RowRegion} (hr : r ∈ rowRegions σ name x) {front back : List DeclaredStep} {sel : SRowSelection}
    (at_ : r.declared = front ++ .inr sel :: back) (hs : sel.byLength = true) :
    ∃ r' ∈ rowRegions σ name x, r'.declared = front ++ [.inr (.measure "len")] ∨ r'.declared <+: front := by
  obtain ⟨e, he, root, hw⟩ := region_entry agrees form hr
  have eq : e.steps.map declaredStep = r.declared.map some := of_decide_eq_true hw
  rw [at_, List.map_append] at eq
  obtain ⟨before, rest, hp, hb, hrest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨step, after, htail, hstep, _⟩ := List.map_eq_cons_iff.mp
    (show rest.map declaredStep = some (Sum.inr sel) :: back.map some from hrest)
  rw [htail] at hp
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
  · obtain ⟨more, h⟩ := List.isPrefixOf_iff_prefix.mp around
    rw [← h, List.map_append, written] at hb
    obtain ⟨own, left, whole, hown, _⟩ := List.map_eq_append_iff.mp hb.symm
    rw [some_inj hown] at whole
    exact .inr ⟨left, whole.symm⟩

private theorem length_written (agrees : CallViewsAgree name sig tyOf b) (form : eff1Check b.params b.row = none)
    {x : String} {r : RowRegion} {m : String} (hr : (x, r) ∈ σ.rowWrites name)
    (last : r.declared.getLast? = some (.inr (.measure m))) : m = "len" := by
  obtain ⟨e, he, kind, _, hw⟩ := write_entry agrees hr
  have ends : e.steps.getLast? = some (.measure m) := by
    have eq := congrArg List.getLast? (show e.steps.map declaredStep = r.declared.map some from of_decide_eq_true hw)
    rw [List.getLast?_map, List.getLast?_map, last] at eq
    obtain ⟨step, listed, is_⟩ := Option.map_eq_some_iff.mp eq
    rw [listed, declaredStep_injective (a := step) (b := .measure m) (by rw [is_]; rfl) is_]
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
  exact ⟨fun x r m hr hs => length_written agrees form hr hs,
    fun x r hr front sel back at_ hs => length_beside agrees form hr at_ hs⟩

end Kernel
