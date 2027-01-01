module

public import Whitefoot.DescribeProof.EntrySelections

/-! # Entry comparison under a renamed, wider formal boundary -/

@[expose] public section


namespace Kernel.DescribeProof.EntryArguments

open StateProof StateProof.PlacesSeen StateProof.ComparedCalls StateProof.SuppliedComparison CallProof

variable {T P K : Type} {tc : TypeCells T} {v : Valuation} {s : Store} {x y : Sel}
  {ts front : List (StepR T)} {z : Place} {support : Bool}

/-- Clipping a range keeps only slots of the window or elements of
the original run, even when the clipped range is empty. -/
private theorem clipped_under {t : T} {lo hi : Nat} (cut : x.rangeBelow tc s t lo hi = some y)
    {p : Place} (mem : p ∈ y.places) : ∃ q ∈ x.places, q.covers p = true := by
  cases x with
  | one q =>
    simp only [Sel.rangeBelow] at cut
    obtain ⟨⟨n, h, c⟩, _, ok⟩ := Option.bind_eq_some_iff.mp cut
    dsimp only at ok
    split at ok
    · cases ok
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      exact ⟨q, List.mem_cons_self, ov_covers_below _ _⟩
    · cases ok
  | elems b es =>
    simp only [Sel.rangeBelow] at cut
    split at cut
    · cases cut
    · cases cut
      exact ⟨p, List.mem_of_mem_drop (List.mem_of_mem_take mem), ov_covers_refl p⟩

variable [DecidableEq T]

/-- A keyed run also reaches its key lengths, which need not belong to
any selected element. Only shorten a path at a value or an unkeyed run. -/
def PlainCut (tc : TypeCells T) (v : Valuation) (s : Store) (x : Sel) (front : List (StepR T)) : Prop :=
  ∀ b es, StandsFrom tc v s x front (.elems b es) → b.keyed = false

private theorem under_cut (sub : front <+: ts) (nd : .deref ∉ ts)
    (plain : PlainCut tc v s x front) (walk : StandsFrom tc v s x ts y)
    {p : Place} (mem : p ∈ y.places) (cov : p.covers z = true) :
    LiesOn tc v s x front support z := by
  obtain ⟨tail, rfl⟩ := sub
  obtain ⟨u, before, after⟩ := from_append (ViewsProof.stepsFrom_of_held walk.1 walk.2)
  have stands : StandsFrom tc v s x front u := ⟨held_steps before, fold_steps before⟩
  have enc := RowComparison.encloses_steps (fun h => nd (List.mem_append.mpr (.inr h))) after
    (RowComparison.encloses_self u)
  obtain ⟨q, cell, above⟩ := enc.1 p mem
  rcases cell with place | ⟨b, es, _, eq, keyed, _⟩
  · exact .inr ⟨u, .inl stands, q, place, ov_covers_trans above cov⟩
  · cases eq
    exact absurd keyed (by simp [plain b es stands])

/-- Support before the cut remains support. A deeper observation
falls under the terminal selection of the shorter path. -/
theorem liesOn_cut (sub : front <+: ts) (nd : .deref ∉ ts)
    (plain : front ≠ ts → PlainCut tc v s x front) (lies : LiesOn tc v s x ts support z) :
    LiesOn tc v s x front support z := by
  by_cases same : front = ts
  · exact same.symm ▸ lies
  have ok := plain same
  rcases lies with ⟨supp, n, walk⟩ | ⟨y, walk, p, mem, cov⟩
  · rcases List.prefix_or_prefix_of_prefix sub (List.take_prefix n ts) with shorter | longer
    · exact under_cut shorter (fun h => nd (List.mem_of_mem_take h)) ok walk List.mem_cons_self (ov_covers_refl z)
    · refine .inl ⟨supp, (ts.take n).length, ?_⟩
      rw [← List.prefix_iff_eq_take.mp longer]
      exact walk
  · rcases walk with full | ⟨pre, t, lo, hi, u, rfl, walk, cut⟩
    · exact under_cut sub nd ok full mem cov
    · have len : front.length ≤ pre.length := by
        have le := sub.length_le
        have ne : front.length ≠ (pre ++ [StepR.range t lo hi]).length := by
          intro eq
          apply same
          exact (List.prefix_iff_eq_take.mp sub).trans (by rw [eq, List.take_length])
        simp only [List.length_append, List.length_cons, List.length_nil] at le ne
        omega
      obtain ⟨q, hq, above⟩ := clipped_under cut mem
      exact under_cut (List.prefix_of_prefix_length_le sub (List.prefix_append _ _) len)
        (fun h => nd (List.mem_append.mpr (.inl h))) ok walk hq (ov_covers_trans above cov)

variable [PointReading P] [TypeSys T] [ContractReads K] {actual formal : Boundary T K} {site : CallSite}
  {r : Realization T P} {m : Machine P} {fr : Frame P} {fn : String} {i : Nat}
  {o : OverlapAt T} {ch : String → CodePath} {targets : String → Option Sel}

/-- Interpret an EFF-5 prefix at the same argument. The resolver must
agree on the length of the retained suffix and its cuts. This condition
speaks only of paths and run kinds, independently of any observations. -/
def CoverPaths (r : Realization T P) (m : Machine P) (fn : String) (i : Nat)
    (site : CallSite) (actual formal : Boundary T K) (o : OverlapAt T) (v : Valuation)
    (ch : String → CodePath) (targets : String → Option Sel) (fr : Frame P) : Prop :=
  ∀ name x (l : Loc T) (ts us : List (StepR T)) (e f : CallEffect), targets name = some x →
    actual.params.findIdx? (·.name == name) = some e.arg →
    (e ∈ actual.substRow site.args ∨ e ∈ footprint actual site.args) →
    f ∈ formal.substRow site.args ++ footprint formal site.args → covers e f = true →
    (r.states fn i).resolve (ch name) = some l →
    SameFrom l.endsMany ts us → SamePositions v (r.val m fr) ts us →
    (r.states fn i).resolve e.access.path = some (l.extend us) →
    ∃ k, (r.states fn i).resolve f.access.path = some (l.extend (us.take k)) ∧
      (∀ j, ∃ n, (r.states fn i).resolve (f.access.path.upTo n) = some (l.extend ((us.take k).take j))) ∧
      (ts.take k ≠ ts → PlainCut o.tc v m.store x (ts.take k))

theorem bound_selection (paths : DirectPaths r m fr fn i site actual o v ch targets)
    (cuts : CoverPaths r m fn i site actual formal o v ch targets fr)
    {a : ComparedPart} (origin : EntryApart.ArgumentOrigin actual o v m.store targets a)
    (nd : a.descriptor = false) :
    ∃ e, SuppliedComparison.Origin actual site.args a e ∧ Selection r m fr fn i a e ∧
      ∀ f, FromEffect actual formal site.args a e f → Selection r m fr fn i a f := by
  obtain ⟨e, src, l, x, y, ts, us, target, hl, held, pre, plain, shapes, vals, res, steps, write, lies⟩ :=
    located_effect paths origin nd
  refine ⟨e, src, selection_of_path paths.cells held pre plain shapes vals res steps write lies, ?_⟩
  intro f hf
  have member : f ∈ formal.substRow site.args ++ footprint formal site.args := by
    cases c : a.contractRead with
    | true => exact (hf.clause c).2
    | false => exact List.mem_append_left _ (hf.row c).2.1
  have source : e ∈ actual.substRow site.args ∨ e ∈ footprint actual site.args := by
    cases c : a.contractRead with
    | true => exact src.clause c
    | false => exact .inl (src.row c).1
  obtain ⟨k, resolve, parts, unkeyed⟩ := cuts a.argument x l ts us e f target src.arg source member
    hf.cover hl shapes vals res
  refine selection_of_path paths.cells held pre (fun h => plain (List.mem_of_mem_take h))
    (from_take shapes k) (positions_take vals k) resolve parts (fun w => ⟨(write w).1, ?_⟩)
    (liesOn_cut (List.take_prefix k ts) plain unkeyed lies)
  have cover := hf.cover
  simp only [covers, Bool.and_eq_true, (write w).2, Bool.not_true, Bool.false_or] at cover
  exact cover.1.1.2

/-- Check only observations emitted together by this computation.
Regional origins describe where a part can lie but do not determine
whether the observer actually emitted traversal support there. -/
def InternalPairs {σ : StateSetting} (actual formal : Boundary T K) (site : CallSite)
    (sig : EntrySig σ) (s : Store) (params : List (RootEntry σ.toRelSetting)) : Prop :=
  ∀ parts, comparisonParts σ sig s params = some parts → ∀ a ∈ parts, ∀ b ∈ parts,
    a.argument = b.argument → a.descriptor = false → b.descriptor = false →
    a.contractRead = false → b.contractRead = false → (a.writes = true ∨ b.writes = true) →
    (a.declared.any fun x => b.declared.any fun y => overlapAtEveryPosition x.declared y.declared) = false →
    ∀ e f g k, FromEffect actual formal site.args a e f → FromEffect actual formal site.args b g k →
      Pair formal site f k ∨ DifferentBranches a b

/-- Interpretation at the selected occurrence. A direct call only needs
the actual paths. The extra cuts belong to a refinement. -/
def ReadAt {σ : StateSetting} (r : Realization T P) (m : Machine P) (fr : Frame P)
    (fn : String) (i : Nat) (site : CallSite) (actual formal : Boundary T K)
    (sig : EntrySig σ) (tyOf : T → σ.Ty) (o : OverlapAt T)
    (params : List (RootEntry σ.toRelSetting)) : Prop :=
  ∃ rt val choose, RegionReads.EntryPositionsRead σ actual o val sig params m.store ∧
    OperandTypes sig tyOf actual o rt m.store params ∧
    DirectPaths r m fr fn i site actual o val choose (targetOf (σ := σ) params) ∧
    (formal = actual ∨
      agrees actual formal site.args = true ∧
      CoverPaths r m fn i site actual formal o val choose (targetOf (σ := σ) params) fr ∧
      InternalPairs actual formal site sig m.store params)

/-- The comparison in the store of the caller's own arrival. It uses the
judgment of the call and the reading of its operands, and says nothing of
the frame the call installs. -/
theorem read_apart {σ : StateSetting} {sig : EntrySig σ} {tyOf : T → σ.Ty}
    {params : List (RootEntry σ.toRelSetting)} {passed : List (String × Held)}
    (typed : ∀ rt val, StateProof.EntryApart.ArgumentsTyped sig params actual o rt val m.store
      (targetOf (σ := σ) params))
    (lawful : LawfulCells o.tc) (formed : sig.formed = true)
    (regions : SuppliedRegions sig tyOf actual o)
    (captures : Captures sig m.store params)
    (judged : ArgumentsApart r m fr fn i site formal passed)
    (read : ReadAt r m fr fn i site actual formal sig tyOf o params) :
    comparedApart σ sig m.store params = true := by
  obtain ⟨rt, val, choose, positions, operands, paths, how⟩ := read
  have parts := supplied_parts (σ := σ) (sig := sig) (params := params) (rt := rt)
    (typed rt val) lawful formed regions positions captures operands
  unfold comparedApart
  rcases how with rfl | ⟨agree, cuts, inside⟩
  · exact direct_apart (σ := σ) (sig := sig) (params := params) judged.toComparedPathsApart paths parts
  obtain ⟨ps, eq, origins⟩ := parts
  rw [eq]
  show ComparedPart.separated (ps ++ []) = true
  rw [List.append_nil]
  exact SuppliedComparison.transfer (parts := ps) judged agree (fun a ha => bound_selection paths cuts (origins a ha))
    (inside ps eq)

/-- Derive the observations once in the caller's store, then move the
entire optional result through argument evaluation and installation. -/
theorem read_installed {σ : StateSetting} {sig : EntrySig σ} {tyOf : T → σ.Ty}
    {params : List (RootEntry σ.toRelSetting)} {passed : List (String × Held)}
    {arrival : ArrivalAt σ} {evaluated : Store}
    (typed : ∀ rt val, StateProof.EntryApart.ArgumentsTyped sig params actual o rt val m.store
      (targetOf (σ := σ) params))
    (lawful : LawfulCells o.tc) (formed : sig.formed = true)
    (regions : SuppliedRegions sig tyOf actual o)
    (captures : Captures sig m.store params)
    (judged : ArgumentsApart r m fr fn i site formal passed)
    (read : ReadAt r m fr fn i site actual formal sig tyOf o params)
    (moves : comparisonParts σ sig m.store params = comparisonParts σ sig evaluated params)
    (installed : comparisonParts σ sig evaluated params =
      comparisonParts σ sig arrival.entry (entryFrame σ sig arrival).roots) :
    comparedApart σ sig arrival.entry (entryFrame σ sig arrival).roots = true := by
  have here := read_apart (σ := σ) (sig := sig) (params := params)
    typed lawful formed regions captures judged read
  unfold comparedApart at here ⊢
  rw [← installed, ← moves]
  exact here

/-- The general reader discharges local typing from the state laws. -/
theorem read_installed_of_laws {σ : StateSetting} {sig : EntrySig σ} {tyOf : T → σ.Ty}
    {params : List (RootEntry σ.toRelSetting)} {passed : List (String × Held)}
    {arrival : ArrivalAt σ} {evaluated : Store}
    (laws : StateLaws σ) (lawful : LawfulCells o.tc) (formed : sig.formed = true)
    (regions : SuppliedRegions sig tyOf actual o)
    (captures : Captures sig m.store params)
    (judged : ArgumentsApart r m fr fn i site formal passed)
    (read : ReadAt r m fr fn i site actual formal sig tyOf o params)
    (moves : comparisonParts σ sig m.store params = comparisonParts σ sig evaluated params)
    (installed : comparisonParts σ sig evaluated params =
      comparisonParts σ sig arrival.entry (entryFrame σ sig arrival).roots) :
    comparedApart σ sig arrival.entry (entryFrame σ sig arrival).roots = true := by
  exact read_installed (arrival := arrival) (evaluated := evaluated) (params := params)
    (fun _ _ => StateProof.EntryApart.argumentsTyped_of_laws laws)
    lawful formed regions captures judged read moves installed

section Direct

variable {σ : StateSetting} {sig : EntrySig σ} {params : List (RootEntry σ.toRelSetting)}

/-- A direct library entry, with the declaration interpreted at the caller.
The two equalities transfer the successful computation, including every
support and descriptor, through evaluation and installation. -/
theorem direct_installed {passed : List (String × Held)} {tyOf : T → σ.Ty}
    {rt : Root → Option T} {arrival : ArrivalAt σ} {evaluated : Store}
    (laws : StateLaws σ) (lawful : LawfulCells o.tc) (formed : sig.formed = true)
    (regions : SuppliedRegions sig tyOf actual o)
    (positions : RegionReads.EntryPositionsRead σ actual o v sig params m.store)
    (captures : Captures sig m.store params)
    (operands : OperandTypes sig tyOf actual o rt m.store params)
    (judged : ArgumentsApart r m fr fn i site actual passed)
    (paths : DirectPaths r m fr fn i site actual o v ch (targetOf (σ := σ) params))
    (moves : comparisonParts σ sig m.store params = comparisonParts σ sig evaluated params)
    (installed : comparisonParts σ sig evaluated params =
      comparisonParts σ sig arrival.entry (entryFrame σ sig arrival).roots) :
    comparedApart σ sig arrival.entry (entryFrame σ sig arrival).roots = true := by
  exact read_installed_of_laws (arrival := arrival) (evaluated := evaluated) (params := params)
    laws lawful formed regions captures judged
    ⟨rt, v, ch, positions, operands, paths, .inl rfl⟩ moves installed

end Direct

/-- The actual signature orders the bindings. Both declarations use the
same operand vector. Derive the list and all its selections before using
the caller's formal comparison and installing the actual bindings. -/
theorem bound_installed {σ : StateSetting} {sig : EntrySig σ} {tyOf : T → σ.Ty}
    {params : List (RootEntry σ.toRelSetting)} {rt : Root → Option T} {arrival : ArrivalAt σ}
    (laws : StateLaws σ) (lawful : LawfulCells o.tc) (formed : sig.formed = true)
    (regions : SuppliedRegions sig tyOf actual o)
    (positions : RegionReads.EntryPositionsRead σ actual o v sig params m.store)
    (captures : Captures sig m.store params)
    (operands : OperandTypes sig tyOf actual o rt m.store params)
    (judged : ArgumentsApart r m fr fn i site formal (params.map fun e => (e.name, e.held)))
    (agree : agrees actual formal site.args = true)
    (paths : DirectPaths r m fr fn i site actual o v ch (targetOf (σ := σ) params))
    (cuts : CoverPaths r m fn i site actual formal o v ch (targetOf (σ := σ) params) fr)
    (inside : InternalPairs actual formal site sig m.store params)
    (same : arrival.entry = arrival.store)
    (order : sig.params = params.map fun e => (e.name, e.ty, (σ.referent e.ty).isSome))
    (placed : ∀ e ∈ params, ∃ p, arrival.place e.name = some p ∧ arrival.store.get? p = some e.held)
    (held : ∀ e ∈ params, FramesAlike.HeldAgree m.store arrival.store e.held)
    (constants : ∀ x ty k, σ.constant x = some (ty, k) →
      m.store.get? ⟨.constant x, []⟩ = arrival.store.get? ⟨.constant x, []⟩) :
    comparedApart σ sig arrival.entry (entryFrame σ sig arrival).roots = true := by
  exact read_installed_of_laws (params := params) (evaluated := m.store) (arrival := arrival)
    laws lawful formed regions captures judged
    ⟨rt, v, ch, positions, operands, paths, .inr ⟨agree, cuts, inside⟩⟩ rfl
    (Returns.comparison_installed same order placed held constants)

end Kernel.DescribeProof.EntryArguments
