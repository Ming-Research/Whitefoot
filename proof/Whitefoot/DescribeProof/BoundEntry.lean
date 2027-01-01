module

public import Whitefoot.DescribeProof.EntrySelections

/-! # Entry comparison under a renamed, wider formal boundary -/

@[expose] public section


namespace Kernel.DescribeProof.EntryArguments

open StateProof StateProof.PlacesSeen StateProof.ComparedCalls StateProof.SuppliedComparison CallProof

variable {T P K : Type} {tc : TypeCells T} {v : Valuation} {s : Store} {x y : Sel}
  {ts front : List (StepR T)} {z : Place} {support : Bool}

variable [DecidableEq T]

/-- A keyed run also reaches its key lengths, which need not belong to
any selected element. Only shorten a path at a value or an unkeyed run. -/
def PlainCut (tc : TypeCells T) (v : Valuation) (s : Store) (x : Sel) (front : List (StepR T)) : Prop :=
  ∀ b es, WalkNow tc v s true x front (.elems b es) → b.keyed = false

omit [DecidableEq T] in
/-- Where a longer path goes on, its beginning selects what it does where it ends,
or, at a window's `last` or `next`, one of the slots the call reaches by it. -/
theorem more_last {u : Sel} : ∀ {front : List (StepR T)} {x : Sel}, WalkNow tc v s true x front u →
    WalkNow tc v s false x front u ∨
      ∃ e y, u = .one e ∧ e ∈ y.places ∧ WalkNow tc v s false x (stepsDuringCall front) y
  | [], _, walk => .inl walk
  | [a], x, ⟨z, here, last⟩ => by
    have eq : u = z := last
    subst eq
    cases a with
    | part t w =>
      cases one : w.oneSlot with
      | false =>
        refine .inl ⟨u, ?_, rfl⟩
        have here : if (true && w.oneSlot) = true then
            ∃ z, formationStep tc v s x (.part t w.duringCall) = some z ∧ ∃ e ∈ z.places, u = .one e
          else formationStep tc v s x (.part t w) = some u := here
        show if (false && w.oneSlot) = true then
            ∃ z, formationStep tc v s x (.part t w.duringCall) = some z ∧ ∃ e ∈ z.places, u = .one e
          else formationStep tc v s x (.part t w) = some u
        rw [one] at here ⊢
        exact here
      | true =>
        have here : if (true && w.oneSlot) = true then
            ∃ z, formationStep tc v s x (.part t w.duringCall) = some z ∧ ∃ e ∈ z.places, u = .one e
          else formationStep tc v s x (.part t w) = some u := here
        rw [one, ite_eq_left (rfl : (true && true) = true)] at here
        obtain ⟨y, reached, e, mem, eq⟩ := here
        refine .inr ⟨e, y, eq, mem, y, ?_, rfl⟩
        show if (false && w.duringCall.oneSlot) = true then
            ∃ z, formationStep tc v s x (.part t w.duringCall.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
          else formationStep tc v s x (.part t w.duringCall) = some y
        rw [Bool.false_and, ite_eq_right Bool.false_ne_true]
        exact reached
    | _ => exact .inl ⟨u, here, rfl⟩
  | a :: b :: front, x, ⟨z, here, rest⟩ => by
    rcases more_last rest with same | ⟨e, y, eq, mem, walk⟩
    · exact .inl ⟨z, here, same⟩
    · refine .inr ⟨e, y, eq, mem, z, ?_, walk⟩
      have more : (stepsDuringCall (b :: front)).isEmpty = false := by cases front <;> rfl
      show StepNow tc v s (false || !(stepsDuringCall (b :: front)).isEmpty) x a z
      rw [more]
      exact here

/-- What a formal path that ends sooner covers of an observation on the actual one:
the observation lies on it, or below what it selects as the call reaches it. -/
def LiesCut (tc : TypeCells T) (v : Valuation) (s : Store) (x : Sel) (front : List (StepR T)) (support : Bool)
    (z : Place) : Prop :=
  LiesOn tc v s x front support z ∨
    ∃ y, WalkNow tc v s false x (stepsDuringCall front) y ∧ ∃ q ∈ y.places, q.covers z = true

private theorem under_cut {more : Bool} (sub : front <+: ts) (nd : .deref ∉ ts) (long : more = true ∨ front ≠ ts)
    (plain : PlainCut tc v s x front) (walk : WalkNow tc v s more x ts y)
    {p : Place} (mem : p ∈ y.places) (cov : p.covers z = true) :
    LiesCut tc v s x front support z := by
  obtain ⟨tail, rfl⟩ := sub
  obtain ⟨u, before, after⟩ := walk_split walk
  have goes : (more || !tail.isEmpty) = true := by
    rcases long with rfl | ne
    · rfl
    · cases tail with
      | nil => exact absurd (List.append_nil front).symm ne
      | cons => simp
  rw [goes] at before
  have enc := walk_encloses (fun h => nd (List.mem_append.mpr (.inr h))) after
    (RowComparison.encloses_self u)
  obtain ⟨q, cell, above⟩ := enc.1 p mem
  have inside : q ∈ u.places := by
    rcases cell with place | ⟨b, es, _, eq, keyed, _⟩
    · exact place
    · cases eq
      exact absurd keyed (by simp [plain b es before])
  rcases more_last before with same | ⟨e, y', rfl, here, walk'⟩
  · exact .inl (.inr ⟨u, same, q, inside, ov_covers_trans above cov⟩)
  · obtain rfl := List.mem_singleton.mp inside
    exact .inr ⟨y', walk', q, here, ov_covers_trans above cov⟩

/-- Support before the cut remains support. A deeper observation
falls under the terminal selection of the shorter path. -/
theorem liesOn_cut (sub : front <+: ts) (nd : .deref ∉ ts)
    (plain : front ≠ ts → PlainCut tc v s x front) (lies : LiesOn tc v s x ts support z) :
    LiesCut tc v s x front support z := by
  by_cases same : front = ts
  · exact .inl (same.symm ▸ lies)
  have ok := plain same
  rcases lies with ⟨supp, n, walk⟩ | ⟨y, walk, p, mem, cov⟩
  · rcases Nat.lt_or_ge n front.length with short | long
    · obtain ⟨tail, rfl⟩ := sub
      refine .inl (.inl ⟨supp, n, ?_⟩)
      rw [List.take_append_of_le_length (Nat.le_of_lt short), List.drop_append_of_le_length (Nat.le_of_lt short)] at walk
      have ne : front.drop n ≠ [] := fun e => absurd (List.drop_eq_nil_iff.mp e) (Nat.not_le.mpr short)
      have some_ : (front.drop n ++ tail).isEmpty = (front.drop n).isEmpty := by
        cases d : front.drop n with
        | nil => exact absurd d ne
        | cons => rfl
      rw [some_] at walk
      exact walk
    · have inside : front <+: ts.take n := by
        obtain ⟨tail, rfl⟩ := sub
        rw [List.take_append, List.take_of_length_le long]
        exact List.prefix_append _ _
      refine under_cut inside (fun h => nd (List.mem_of_mem_take h)) ?_ ok walk List.mem_cons_self (ov_covers_refl z)
      by_cases eq : front = ts.take n
      · left
        cases d : ts.drop n with
        | cons => rfl
        | nil =>
          refine absurd ?_ same
          rw [eq, List.take_of_length_le (List.drop_eq_nil_iff.mp d)]
      · exact .inr eq
  · exact under_cut sub nd (.inr same) ok walk mem cov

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

theorem bound_selection (judged : ComparedPathsApart r m fr fn i site formal)
    (paths : DirectPaths r m fr fn i site actual o v ch targets)
    (cuts : CoverPaths r m fn i site actual formal o v ch targets fr)
    {a : ComparedPart} (origin : EntryApart.ArgumentOrigin actual o v m.store targets a)
    (nd : a.descriptor = false) :
    ∃ e, SuppliedComparison.Origin actual site.args a e ∧ Selection r m fr fn i a e ∧
      ∀ f, FromEffect actual formal site.args a e f → Selection r m fr fn i a f := by
  obtain ⟨e, src, l, x, y, ts, us, target, hl, held, pre, plain, shapes, vals, res, _, write, lies⟩ :=
    located_effect paths origin nd
  have formed := located_plain judged paths target hl
  refine ⟨e, src, selection_of_path paths.cells formed held pre plain shapes vals res write (.inl lies), ?_⟩
  intro f hf
  have member : f ∈ formal.substRow site.args ++ footprint formal site.args := by
    cases c : a.contractRead with
    | true => exact (hf.clause c).2
    | false => exact List.mem_append_left _ (hf.row c).2.1
  have source : e ∈ actual.substRow site.args ∨ e ∈ footprint actual site.args := by
    cases c : a.contractRead with
    | true => exact src.clause c
    | false => exact .inl (src.row c).1
  obtain ⟨k, resolve, _, unkeyed⟩ := cuts a.argument x l ts us e f target src.arg source member
    hf.cover hl shapes vals res
  refine selection_of_path paths.cells formed held pre (fun h => plain (List.mem_of_mem_take h))
    (from_take shapes k) (positions_take vals k) resolve (fun w => ⟨(write w).1, ?_⟩)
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
  obtain ⟨rt, val, choose, positions, operands, paths, how⟩ := read
  have parts := supplied_parts (σ := σ) (sig := sig) (params := params) (rt := rt)
    (typed rt val) lawful formed regions positions captures operands
  unfold comparedApart
  rw [← installed, ← moves]
  rcases how with rfl | ⟨agree, cuts, inside⟩
  · exact direct_apart (σ := σ) (sig := sig) (params := params) judged.toComparedPathsApart paths parts
  obtain ⟨ps, eq, origins⟩ := parts
  rw [eq]
  show ComparedPart.separated (ps ++ []) = true
  rw [List.append_nil]
  exact SuppliedComparison.transfer (parts := ps) judged agree (fun a ha => bound_selection judged.toComparedPathsApart paths cuts (origins a ha))
    (inside ps eq)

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
