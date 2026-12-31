module

public import Whitefoot.ArgumentPaths
public import Whitefoot.DescribeProof.ReferentVersions.SourceRows
public import Whitefoot.StateProof.RowTrail
public import Whitefoot.ViewsProof.Grounds

/-!
# The row above an observation beside another parameter's write

The current scope of the proof includes RowAloneSeparates. It supplies
a covering row even for a contract path compared with another parameter's
write. No element need have been selected in the old store.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open ViewsProof StateProof.UnderRow ReferentVersions

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {tc : TypeCells T}
  {bodies : OwnProgram T} {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}

/-- The observed side may be covered by a read in either order of the comparison.
The cut ends before any subscript. -/
theorem compared_cut (rows : rowsAgree bodies prog states vm = true) (alone : RowAloneSeparates prog states)
    {fn j : Nat} {b : Body T} {node : Node T} (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node)
    {f : Fn T K} (hf : prog.fn? (vm.name fn) = some f)
    {x : String} {ps ts : List (StepR T)} {c c' : CodePath} {flag : Bool}
    {d : FormalReads}
    (ne : x ≠ d.parameter) (hc : (true, c) ∈ comparedCovers f.boundary)
    (hc' : (flag, c') ∈ comparedCovers f.boundary)
    (hr : (states (vm.name fn) (vm.node fn j)).resolve c = some (.path ⟨.refParam x, ps⟩))
    (hr' : (states (vm.name fn) (vm.node fn j)).resolve c' = some (.path ⟨.refParam d.parameter, ts⟩))
    (nd : .deref ∉ ps) (nd' : .deref ∉ ts) :
    ∃ e ∈ b.row, e.path.param = d.parameter ∧ (e.path.place (Ty := T)).steps <+: ts := by
  obtain ⟨listed, name⟩ := fn_name hf
  have says := rowApart_of ne hc hc' hr hr' nd nd'
  have row := alone f listed (vm.node fn j) ⟨.refParam x, ps⟩ ⟨.refParam d.parameter, ts⟩
    (by rw [name]; exact says)
  rw [name] at row
  have over : ∀ {write : Bool}, (f.boundary.rowCovers.any fun (w, c) =>
      (!write || w) && (states (vm.name fn) (vm.node fn j)).covers c ⟨.refParam d.parameter, ts⟩) = true →
      ∃ e ∈ b.row, e.path.param = d.parameter ∧ (e.path.place (Ty := T)).steps <+: ts := by
    intro write under
    obtain ⟨e, he, _, covers⟩ := row_covers (self := f.boundary) (write := write) under
    obtain ⟨root, y, hy, param, _, steps⟩ := entry_over rows hb hn hf he covers
    have eq : d.parameter = e.root := SRoot.refParam.inj root
    exact ⟨y, hy, param.trans eq.symm, steps⟩
  unfold coversApart at row
  dsimp only at row
  obtain ⟨_, pair⟩ := Bool.and_eq_true_iff.mp row
  obtain ⟨_, either⟩ := Bool.and_eq_true_iff.mp pair
  rcases Bool.or_eq_true_iff.mp either with both | both
  · exact over (write := false) (Bool.and_eq_true_iff.mp both).2
  · exact over (write := true) (Bool.and_eq_true_iff.mp both).2

private theorem all_anchored : ∀ steps : List RStep, steps.any RStep.isBelow = false →
    anchorSteps steps = steps
  | [], _ => rfl
  | s :: rest, plain => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at plain
    have ih := all_anchored rest plain.2
    unfold anchorSteps at ih ⊢
    rw [List.takeWhile_cons]
    simp [plain.1, ih]

omit [TypeSys T] in
theorem declaration_resolves {o : OverlapAt T} {e : Entry}
    (steps : o.stepwise ⟨.refParam e.root, e.steps⟩ = true) (plain : e.steps.any RStep.isBelow = false) :
    ∃ ps, o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ps⟩) ∧
      StepR.deref ∉ ps := by
  let c : CodePath := ⟨.refParam e.root, e.steps⟩
  change o.stepwise c = true at steps
  cases res : o.resolve c with
  | none => simp [OverlapAt.stepwise, res] at steps
  | some l =>
    obtain ⟨root, nd, take⟩ := stepwise_at steps res
    have full := take c.steps.length (by rw [all_anchored c.steps plain]; exact Nat.le_refl _)
    rw [List.take_length] at full
    have eq : l = .path (l.known.take c.steps.length) := Option.some.inj (res.symm.trans full)
    cases l with
    | cover => cases eq
    | path p =>
      have key : p.root = .refParam e.root := root
      refine ⟨p.steps, ?_, fun h => noDeref (p := p) nd _ h rfl⟩
      rw [← key]

/-- A declared writer supplies a compared path even if no current
write was attributed to it. Declarations have no summary step, so
stepwise resolution includes the full path. -/
theorem declared_writer {own : Boundary T K} {o : OverlapAt T} {row : List RowEntry}
    (same : o.sameRow own.row row = true) (plain : own.NamesNoSummary)
    {w : RowEntry} (mem : w ∈ row) (write : w.cat = .writes) :
    ∃ c ps, (true, c) ∈ comparedCovers own ∧
      o.resolve c = some (.path ⟨.refParam w.path.param, ps⟩) ∧ StepR.deref ∉ ps := by
  unfold OverlapAt.sameRow at same
  obtain ⟨each, back⟩ := Bool.and_eq_true_iff.mp same
  obtain ⟨e, he, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp back w mem)
  unfold OverlapAt.sameEntry at hit
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  obtain ⟨⟨cats, param⟩, _⟩ := hit
  have cat : (e.cat == .writes) = true := cats.symm.trans (by simp [write])
  have steps := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each e he)).2
  obtain ⟨ps, res, nd⟩ := declaration_resolves (e := e) steps (plain.1 e he)
  refine ⟨⟨.refParam e.root, e.steps⟩, ps, List.mem_append_left _ (List.mem_map.mpr ⟨e, he, ?_⟩), ?_, nd⟩
  · rw [cat]
  · rw [param]
    exact res

/-- At the entry node a compared write on a different parameter
protects the static cut of each ordinary observation. Only the cut
survives substitution of the real frozen positions. -/
theorem ordinary_entry_cut (rows : rowsAgree bodies prog states vm = true) (alone : RowAloneSeparates prog states)
    {fn j : Nat} {b : Body T} {node : Node T} (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node)
    {f : Fn T K} (hf : prog.fn? (vm.name fn) = some f)
    {x : String} {ps : List (StepR T)} {c : CodePath}
    {σ : StateSetting} {d : FormalReads} {eval : Term → Option Int} {ty : σ.Ty} {t : T}
    {obs : ObservationPath} {store : Store} {p base : Place} {ks : List Place}
    (ne : x ≠ d.parameter) (hc : (true, c) ∈ comparedCovers f.boundary)
    (hr : (states (vm.name fn) (vm.node fn j)).resolve c = some (.path ⟨.refParam x, ps⟩))
    (nd : .deref ∉ ps)
    (listed : RegionReads.EntryListed σ tc f.boundary (states (vm.name fn) (vm.node fn j)) d ty t)
    (held : captureTyped σ ty d.mode store p (.ref base ks) = true)
    (read : obs ∈ d.regions σ eval false) :
    ∃ e ∈ b.row, e.path.param = d.parameter ∧
      (∃ obs', RegionReads.ObservedAlong σ obs obs' ∧
        RegionReads.Seen σ tc (RegionReads.Shaped tc) (fun _ => some 0) (fun _ => 0) ty obs'
          (e.path.place (Ty := T)).steps) ∧
      ∃ ts, RegionReads.PathTyped tc t ts ∧ (e.path.place (Ty := T)).steps <+: ts := by
  have plain : d.mode = none := by
    cases mode : d.mode with
    | none => rfl
    | some => simp [captureTyped, mode] at held
  obtain ⟨o, mem, back⟩ := entry_cut_for_region (ty := ty) (tc := tc) (idx := fun _ => some 0) (val := fun _ => 0) read (fun _ => some 0)
  have path : ∃ flag path ts, (flag, path) ∈ comparedCovers f.boundary ∧
      (states (vm.name fn) (vm.node fn j)).resolve path = some (.path ⟨.refParam d.parameter, ts⟩) ∧
      RegionReads.ReadGoes σ tc d (fun _ => some 0) (fun _ => 0) ty t o ts := by
    rcases List.mem_append.mp mem with row | clause
    · obtain ⟨r, member, rfl⟩ := List.mem_map.mp row
      obtain ⟨e, he, name, _, _, ts, res, goes, _⟩ := listed.rows _ _ constant_read r member
      refine ⟨e.cat == .writes, ⟨.refParam e.root, e.steps⟩, ts,
        List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), ?_, goes.read⟩
      rw [name]
      exact res
    · rcases listed.contracts _ _ constant_read o clause with length | found
      · simp [plain] at length
      exact found
  obtain ⟨flag, path, ts, member, res, o', along, goes⟩ := path
  have noDeref : .deref ∉ ts := by
    unfold RegionReads.Goes at goes
    rw [plain] at goes
    exact fun hm => Bool.false_ne_true (RegionReads.PathTyped.plain goes.2 _ hm)
  obtain ⟨e, he, param, cut⟩ := compared_cut (d := d) rows alone hb hn hf ne hc member hr res nd noDeref
  unfold RegionReads.Goes at goes
  rw [plain] at goes
  refine ⟨e, he, param, back e.path.steps ⟨o', along, ?_⟩, ts, goes.2, cut⟩
  change RegionReads.Seen _ _ _ _ _ _ _ (e.path.place (Ty := T)).steps
  rw [List.prefix_iff_eq_take.mp cut]
  exact StateProof.TypedPath.seen_take goes.1 _

/-- Any write in the other parameter's declaration suffices. In particular
the current call need not write that parameter or reveal where its write went. -/
theorem observation_cut (rows : rowsAgree bodies prog states vm = true) (alone : RowAloneSeparates prog states)
    {fn j : Nat} {b : Body T} {node : Node T} (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node)
    {f : Fn T K} (hf : prog.fn? (vm.name fn) = some f)
    {σ : StateSetting} {rt : Root → Option T} {val : Valuation} {s : Store} {act : ActId}
    {S : State σ} {a : ArrivalAt σ} {d d' : FormalReads} {ty ty' : σ.Ty} {t u t' u' : T}
    {h h' : Held} {x x' : Sel} {obs : ObservationPath} {p : Place} {row : RowRegion}
    (F : FormalAt σ tc rt val f.boundary (states (vm.name fn) (vm.node fn j)) s act S a d ty t u h x)
    (G : FormalAt σ tc rt val f.boundary (states (vm.name fn) (vm.node fn j)) s act S a d' ty' t' u' h' x')
    (ne : d'.parameter ≠ d.parameter) (write : row ∈ d'.writes)
    (read : obs ∈ d.regions σ (frozenIndex S a.entry (a.inputs d) d) false)
    (held : captureTyped σ ty d.mode a.entry p h = true) :
    (d.mode.isSome = true ∧ ∃ m rest, obs = .measure m :: rest) ∨
      ∃ e ∈ b.row, e.path.param = d.parameter ∧
        ∃ obs', RegionReads.ObservedAlong σ obs obs' ∧ CutSelects σ ty h obs' e.path := by
  rcases F.listed.read _ val F.read obs read with length | ⟨w, c, ts, hc, res, obs', along, goes⟩
  · exact .inl length
  obtain ⟨c', ps, hc', res', goes'⟩ := G.listed.written _ val G.read row write
  have nd : .deref ∉ ps := fun hm => Bool.false_ne_true ((goes_from goes' G.sel G.mode G.elem G.keyed).2.plain _ hm)
  have nd' : .deref ∉ ts := fun hm => Bool.false_ne_true ((goes_from goes F.sel F.mode F.elem F.keyed).2.plain _ hm)
  obtain ⟨e, he, param, pre⟩ := compared_cut (d := d) rows alone hb hn hf ne hc' hc res' res nd nd'
  exact .inr ⟨e, he, param, obs', along, cut_of_prefix goes held pre⟩

end Kernel.DescribeProof.Returns
