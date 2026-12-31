module

public import Whitefoot.DescribeProof.EntryArrivals

/-!
# Comparing a call in the store in which its arguments were evaluated

The comparison reads through the arguments twice. An effect or a clause
uses the captured contents, and the terms that select positions are
evaluated in an entry frame with the arguments and the named constants.
Neither evaluation reads the callee's newly allocated bindings.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof

variable {σ : StateSetting} {s t : Store} {params : List (RootEntry σ.toRelSetting)}

private theorem frozen_same (st : State σ) (d : FormalReads)
    (held : ∀ e ∈ params, FramesAlike.HeldAgree s t e.held)
    (constants : ∀ x ty k, σ.constant x = some (ty, k) →
      s.get? ⟨.constant x, []⟩ = t.get? ⟨.constant x, []⟩) :
    let memo := params.map fun e => (entryVerName e.name, some e.held)
    frozenIndex st s memo d = frozenIndex st t memo d := by
  intro memo
  let τ : RelSetting := { σ.toRelSetting with History := Unit, refValid := fun _ _ => true }
  let roots : List (RootEntry τ) := d.params.filterMap fun x =>
    match st.tyOf (entryVerName x), contentIn memo (entryVerName x) with
    | some ty, some h => some { name := x, root := .binding ([], 0) x, held := h, ty }
    | _, _ => none
  let f : RelFrame τ := { entry := s, now := s, history := (), roots }
  have same : StoresAlike.Agree f s t := by
    refine ⟨?_, constants⟩
    intro e he
    obtain ⟨x, _, found⟩ := List.mem_filterMap.mp (show e ∈ roots from he)
    split at found <;> try contradiction
    rename_i ty h _ content
    obtain rfl := Option.some.inj found
    have lookup : memo.lookup (entryVerName x) = some (some h) := by
      unfold contentIn at content
      cases eq : memo.lookup (entryVerName x) with
      | none => rw [eq] at content; cases content
      | some w => exact congrArg some (show w = some h by rwa [eq] at content)
    obtain ⟨arg, mem, eq⟩ := List.mem_map.mp (show (_, _) ∈ memo from RelSubst.mem_of_lookup lookup)
    have value : arg.held = h := Option.some.inj (congrArg Prod.snd eq)
    exact value ▸ held arg mem
  funext term
  exact StoresAlike.evalInt_agree same term

theorem comparison_same (sig : EntrySig σ)
    (held : ∀ e ∈ params, FramesAlike.HeldAgree s t e.held)
    (constants : ∀ x ty k, σ.constant x = some (ty, k) →
      s.get? ⟨.constant x, []⟩ = t.get? ⟨.constant x, []⟩) :
    comparisonParts σ sig s params = comparisonParts σ sig t params := by
  unfold comparisonParts
  dsimp only
  congr 1
  apply listMapM_congr
  rintro ⟨r, d⟩ _
  dsimp only
  rw [frozen_same (entryRoots σ sig) d held constants]
  cases found : params.find? (fun e => e.name == d.parameter) with
  | none => rfl
  | some e =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [captureContents_agree e.held (held e (List.mem_of_find?_eq_some found))]

/-- The calling row may have taken a result destination. Each reference
passed still sees exactly what the argument arrival recorded. -/
theorem comparison_at_call {entry : SourcePt} {R : Reader} {src : SourceProgram} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {store : Store} {passed : List (String × Held)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {v : SValuation} (sig : EntrySig (R.setting src))
    (gives : ArgumentsPassed R src st before info a inputs store entry passed a1 values)
    (hv : values v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (args : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (constants : ∀ x ty k, (R.setting src).constant x = some (ty, k) →
      a1.store.get? ⟨.constant x, []⟩ = store.get? ⟨.constant x, []⟩) :
    comparedApart (R.setting src) sig a1.store params = comparedApart (R.setting src) sig store params := by
  have held : ∀ e ∈ params, FramesAlike.HeldAgree a1.store store e.held := by
    intro e he
    rcases (args.2.2 e he).2 with ⟨_, _, _, own, _⟩ | ⟨r, ty, ref, content, tp, refers, _⟩
    · rw [own]
      intro q hq
      cases hq
    · exact (gives.references v hv cov e.name r e.held e.ty ty ref content tp refers).2.2
  unfold comparedApart
  rw [comparison_same sig held constants]

/-- The comparison uses a parameter's name, type and value. The name
of the binding that holds the value is local to each frame. -/
theorem comparison_rebind (sig : EntrySig σ) (root : RootEntry σ.toRelSetting → Root) :
    comparisonParts σ sig s (params.map fun e => { e with root := root e }) =
      comparisonParts σ sig s params := by
  unfold comparisonParts
  dsimp only
  congr 1
  apply listMapM_congr
  rintro ⟨r, d⟩ _
  dsimp only
  rw [List.find?_map, List.map_map]
  simp only [Function.comp_def]
  cases params.find? (fun e => e.name == d.parameter) <;> rfl

private theorem fold_preserves_known {α : Type} {xs : List α} {step : State σ → α → State σ}
    (init : State σ) (same : ∀ st x, x ∈ xs → (step st x).known = st.known) :
    (xs.foldl step init).known = init.known := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (fun st y hy => same st y (List.mem_cons_of_mem _ hy))]
    exact same init x List.mem_cons_self

/-- WAIT-3 excludes even a saved reference in the vector passed by a start.
Thus a signature whose reference parameters are bound by this vector
contributes no regions, in any store and under any fresh activation. -/
theorem comparison_started {sig : EntrySig σ} {code : SiteCode} {pt entry next : SourcePt}
    {act : ActId} {reach : StrandReach} {events : List RowEvent} {args : List (String × Held)}
    {dest : Option Place} {walk : Option (Owned → List ObjId)}
    (ran : execRow reach (Code.rowAt code pt act) s [] = .ok t events (.start entry args dest next walk))
    (bound : ∀ x ty, (x, ty, true) ∈ sig.params → ∃ h, (x, h) ∈ args ∧ h.targets.isSome = true)
    (a : ArrivalAt σ) : comparedApart σ sig a.entry (entryFrame σ sig a).roots = true := by
  have empty : (entryRoots σ sig).known = [] := by
    unfold entryRoots
    refine (fold_preserves_known _ ?_).trans rfl
    rintro st ⟨x, ty, ref⟩ mem
    cases ref with
    | false =>
      change (st.addNode (entryVerName x) (.ver .base) ty).known = st.known
      unfold State.addNode
      split <;> rfl
    | true =>
      obtain ⟨h, given, targets⟩ := bound x ty mem
      obtain ⟨v, owned⟩ := siteCode_startArgsAreValues code pt act reach s t events entry args dest next walk ran _ given
      have eq : h = .owned v := owned
      rw [eq] at targets
      cases targets
  unfold comparedApart comparisonParts
  dsimp only
  rw [empty]
  rfl

/-- The root of the binding an activation reads the parameter from at its entry. -/
def installed (a : ArrivalAt σ) (e : RootEntry σ.toRelSetting) : Root :=
  ((a.place e.name).map Place.root).getD e.root

private theorem frame_params (a : ArrivalAt σ) (xs : List (RootEntry σ.toRelSetting))
    (placed : ∀ e ∈ xs, ∃ p, a.place e.name = some p ∧ a.store.get? p = some e.held) :
    (xs.filterMap fun e => match a.place e.name with
      | some p => (a.store.get? p).map fun h =>
          (⟨e.name, p.root, h, e.ty⟩ : RootEntry σ.toRelSetting)
      | none => none) = xs.map fun e => { e with root := installed a e } := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨p, at_, held⟩ := placed e List.mem_cons_self
    rw [List.filterMap_cons, List.map_cons, at_]
    simp only [held, Option.map_some]
    rw [ih fun b hb => placed b (List.mem_cons_of_mem _ hb)]
    simp only [installed, at_, Option.map_some, Option.getD_some]

private theorem installed_roots {sig : EntrySig σ} {a : ArrivalAt σ}
    (order : sig.params = params.map fun e => (e.name, e.ty, (σ.referent e.ty).isSome))
    (placed : ∀ e ∈ params, ∃ p, a.place e.name = some p ∧ a.store.get? p = some e.held) :
    (entryFrame σ sig a).roots = params.map fun e => { e with root := installed a e } := by
  unfold entryFrame
  dsimp only
  rw [order, List.filterMap_map]
  exact frame_params a params placed

/-- A supplied entry can have different parameter names from the formal at the
call. Use the selected signature and its ordered arguments on both sides. -/
theorem comparison_installed {sig : EntrySig σ} {a : ArrivalAt σ}
    (same : a.entry = a.store)
    (order : sig.params = params.map fun e => (e.name, e.ty, (σ.referent e.ty).isSome))
    (placed : ∀ e ∈ params, ∃ p, a.place e.name = some p ∧ a.store.get? p = some e.held)
    (held : ∀ e ∈ params, FramesAlike.HeldAgree s a.store e.held)
    (constants : ∀ x ty k, σ.constant x = some (ty, k) →
      s.get? ⟨.constant x, []⟩ = a.store.get? ⟨.constant x, []⟩) :
    comparisonParts σ sig s params = comparisonParts σ sig a.entry (entryFrame σ sig a).roots := by
  rw [same, installed_roots order placed, comparison_rebind]
  exact comparison_same sig held constants

/-- The entry frame lists the parameters in the call's order, each read from its own
binding there. -/
theorem entry_roots {sig : EntrySig σ} {info : CallInfo σ} {a : ArrivalAt σ}
    {st : State σ} {v : SValuation} (entered : EntryFrame.Entered sig info)
    (args : ReturnArgs σ st info v params) (arrived : EntryFrame.Arrived params sig a) :
    (entryFrame σ sig a).roots = params.map fun e => { e with root := installed a e } := by
  have order : sig.params = params.map fun e => (e.name, e.ty, (σ.referent e.ty).isSome) := by
    rw [← entered.same]
    unfold CallInfo.sig
    dsimp only
    rw [← args.1, List.map_map]
    rfl
  exact installed_roots order fun e he => by
    obtain ⟨p, place, value, _⟩ := arrived.placed e he
    exact ⟨p, place, value⟩

/-- The value a parameter's positions have does not depend on the bindings that hold
the arguments. -/
theorem index_rebind (sig : EntrySig σ) (d : FormalReads) (root : RootEntry σ.toRelSetting → Root) :
    RegionReads.entryIndex σ sig s (params.map fun e => { e with root := root e }) d =
      RegionReads.entryIndex σ sig s params d := by
  unfold RegionReads.entryIndex
  rw [List.map_map]
  rfl

/-- Use the same ordered parameters at entry and return, even when a
parameter has both an ordinary binding and a saved entry copy. -/
theorem compared_at_entry {sig : EntrySig σ} {info : CallInfo σ} {a : ArrivalAt σ}
    {st : State σ} {v : SValuation} (entered : EntryFrame.Entered sig info)
    (args : ReturnArgs σ st info v params) (arrived : EntryFrame.Arrived params sig a)
    (compared : comparedApart σ sig a.entry (entryFrame σ sig a).roots = true) :
    comparedApart σ sig a.store params = true := by
  unfold comparedApart at compared ⊢
  rwa [arrived.same, entry_roots entered args arrived, comparison_rebind] at compared

end Kernel.DescribeProof.Returns
