module

public import Whitefoot.StateProof.PlainMeasures
public import Whitefoot.StateProof.ReadMap.Measured
public import Whitefoot.StateProof.MeasureInputs
public import Whitefoot.StateProof.Invariant
public import Whitefoot.StateProof.Untouched

/-! # Measure demands of clauses at their actual input batch -/

@[expose] public section


namespace Kernel.StateProof

open Extend PointValues PointReads ReadMapProof

variable {σ : StateSetting} {s t : State σ} {v w : SValuation} {a : ArrivalAt σ}
  {m : ReadMap} {us : List ReadUse} {F G : RelFrame σ.toRelSetting}

theorem transfer_measures {P : Type} {derive : State σ → Obligation → Bool}
    {lookup : P → Option (State σ)} {edge : Into σ P}
    (laws : StateLaws σ) (src : MeasureSources σ) (raw : transferRule σ derive lookup edge = some s)
    (wf : s.WellFormed = true) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v) :
    transfer σ derive lookup edge = some s.readMeasures ∧
      CoversUnder σ s.readMeasures a v ∧ MeasuresTyped σ s.readMeasures v := by
  have closed := measuresTypedForward laws src wf typed
  exact ⟨by rw [transfer, raw]; rfl, (measuresCover laws wf).2.2 a v cov closed, closed⟩

theorem typedName_of_held (wf : WF s) {y : String} {x : Owned} {ty : σ.Ty}
    (held : Holds1 s v y x ty) (typed : typedHeld σ (.owned x) ty = true) : TypedName s v y := by
  obtain ⟨⟨k, hk, rfl, rfl, _⟩, value⟩ := held
  intro n hn name c hc
  have same := node?_of_mem wf.nodup hn
  rw [name, node?_of_mem wf.nodup hk] at same
  cases same
  rw [value] at hc
  cases hc
  simp only [typedHeld, Bool.and_eq_true] at typed
  exact typed.2

theorem typedName_of_frame (wf : WF s) {u : ReadUse} {entry now : Store} {history : σ.History}
    (agree : u.Agrees σ m F (frameOf σ s (evalAll σ v s) entry now history))
    (ordinary : u.selection = none) : TypedName s v ((u.mapped m).getD u.root) := by
  unfold ReadUse.Agrees at agree
  rw [ordinary] at agree
  intro n hn name c hc
  cases eq : u.mapped m with
  | none =>
    rw [eq] at name agree
    have none := Option.isNone_iff_eq_none.mp (wf.noConst n hn)
    change n.name = u.root at name
    rw [name] at none
    have present := agree.1
    rw [none] at present
    cases present
  | some y =>
    rw [eq] at name agree
    change n.name = y at name
    obtain ⟨e, e', _, lookup, held, ty, typed⟩ := agree
    rw [← held, ← ty] at typed
    rw [frame_lookup _ _ _ _ wf.nodup, ← name, node?_of_mem wf.nodup hn, Option.bind_some] at lookup
    cases kind : n.kind <;> simp [frameEntry, kind, frameHeld, hc] at lookup
    subst e'
    simp only [typedHeld, Bool.and_eq_true] at typed
    exact typed.2

/-- The mapped names in a batch, indexed by the actual read use. -/
def UsesTyped (s : State σ) (v : SValuation) (m : ReadMap) (us : List ReadUse) : Prop :=
  ∀ u ∈ us, (u.selection = none → (u.mapped m = none → (σ.constant u.root).isSome = true) →
    TypedName s v ((u.mapped m).getD u.root)) ∧
    (∀ b y, u.selection = some b → u.mapped m = some y → m.length u.root = none → TypedName s v y)

theorem UsesTyped.subset {xs : List ReadUse} (h : UsesTyped s v m us) (sub : xs ⊆ us) :
    UsesTyped s v m xs := fun u hu => h u (sub hu)

theorem UsesTyped.same_nodes (h : UsesTyped s v m us) (nodes : t.nodes = s.nodes) :
    UsesTyped t v m us := by
  unfold UsesTyped TypedName
  rw [nodes, evalAll_of_nodes v nodes]
  exact h

theorem UsesTyped.add (h : UsesTyped s v m us) (typed : MeasuresTyped σ s v)
    (id : String) (cl : Stated) (src : FactSource) (route : Option (String × String))
    (shape : StatedShaped cl) (sub : cl.readUses ⊆ us) :
    MeasuresTyped σ (s.addMapped id cl m src route) v := by
  unfold State.addMapped
  split
  · next body checked =>
    apply typed.addRead
    intro _ _ r eq
    subst body
    cases cl with
    | range =>
      have impossible := (checkedValues_stable checked).1
      cases impossible
    | rel rel =>
      apply measured_names (TypedName s v) shape checked
      · intro u hu ordinary
        apply (h u (sub hu)).1 ordinary
        intro none
        exact ((checked_reads checked u hu).resolve_left (by simp [none])).2.2
      · intro u hu sel len y hy
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp sel
        exact (h u (sub hu)).2 b y hb hy len
  · exact typed

/-- Only mapped selections that reuse a version need a base. -/
def ForSelections (m : ReadMap) (us : List ReadUse) (P : String → Prop) : Prop :=
  ∀ u ∈ us, ∀ b y, u.selection = some b → u.mapped m = some y → m.length u.root = none → P u.root

def ClauseSelections (s : State σ) (xs : List String) (us : List ReadUse) (P : String → Prop) : Prop :=
  ForSelections (s.valuesFor xs (fun _ => none) (some us)).2 us P

/-- A point's batch keeps earlier demands and types each use of the map,
including already named versions selected by a new relation. -/
theorem point_measures {ev : String → Option String} {xs : List String}
    (laws : StateLaws σ) (wf : WF s) (versions : EntryVers s ev)
    (cov : CoversUnder σ s a w) (held : HeldAt σ s a xs) (sources : ReadSources σ s w a us)
    (pair : s.valuesFor xs ev (some us) = (t,m))
    (own : ∀ x h, (m.batch σ (pointFrame σ s w a)).lookup x = some h → w.own x = h)
    (bases : ForSelections m us (SelectedBases s w)) (typed : MeasuresTyped σ s v) (keep : KeepsInputs s v w) :
    MeasuresTyped σ t w ∧ UsesTyped t w m us := by
  have inv := valuesFor_inv laws wf xs ev (some us)
  rw [pair] at inv
  have wt : WF t := inv.wf
  obtain ⟨facts, _, _, mapped, _, selected⟩ :=
    covered_with_facts laws wf.wellFormed versions cov held sources pair own
  constructor
  · apply typed.of_facts wf wt inv.quiet.adds.nodes keep
    intro f hf new _ r eq p hp
    obtain ⟨n, _, _, _, h⟩ := (facts f hf).resolve_left new
    rw [eq] at h
    rw [type_no_measure h] at hp
    cases hp
  · intro u hu
    constructor
    · intro ordinary constant
      cases hy : u.mapped m with
      | some y =>
        rw [← hy]
        exact typedName_of_frame wt (mapped u hu y hy).2 ordinary
      | none =>
        intro n hn name
        change n.name = u.root at name
        have none := Option.isNone_iff_eq_none.mp (wt.noConst n hn)
        rw [name] at none
        have present := constant hy
        rw [none] at present
        cases present
    · intro b y sel hy len
      obtain ⟨_, _, h, good⟩ := selected u hu b y sel hy len (bases u hu b y sel hy len)
      exact typedName_of_held wt h good

theorem UsesTyped.clauses (h : UsesTyped s v m us) (laws : StateLaws σ)
    (name : Nat → String) (ls : List Stated) (src : FactSource)
    (formed : ∀ c ∈ ls, ∃ ctx k, MapSource σ.toRelSetting ctx k c)
    (sub : ∀ c ∈ ls, c.readUses ⊆ us)
    (t : State σ) (start : t.nodes = s.nodes ∧ MeasuresTyped σ t v) :
    let next := ls.zipIdx.foldl (fun st (c,i) => st.addMapped (name i) c m src) t
    next.nodes = s.nodes ∧ MeasuresTyped σ next v := by
  refine foldl_inv (fun st : State σ => st.nodes = s.nodes ∧ MeasuresTyped σ st v) _ ?_ t start
  rintro st ⟨c,i⟩ mem ⟨nodes, typed⟩
  have hc := mem_of_mem_zipIdx mem
  obtain ⟨ctx, k, source⟩ := formed c hc
  exact ⟨(addMapped_nodes_eq _ _ _ _ _ _).trans nodes,
    (h.same_nodes nodes).add typed _ _ _ _ (shaped_source laws source) (sub c hc)⟩

theorem entry_measures {sig : EntrySig σ} (laws : StateLaws σ) (entry : EntryArrival σ sig a) :
    let st := entryRoots σ sig
    let pair := st.valuesFor (entryNames σ sig) st.rootVer (some (entryUses σ sig))
    let initial := entryValuation σ sig a
    let w := initial.supply (pair.2.batch σ (pointFrame σ st initial a))
    CoversUnder σ (stateAtEntry σ sig) a w ∧ MeasuresTyped σ (stateAtEntry σ sig) w := by
  let st := entryRoots σ sig
  let pair := st.valuesFor (entryNames σ sig) st.rootVer (some (entryUses σ sig))
  have wf := entryRoots_wellFormed laws entry.1
  have versions := entryRoots_rootVer entry.1
  have held := entryRoots_heldAt entry (entryNames σ sig)
  obtain ⟨keep, roots, own, raw⟩ := entryCovered_at_roots transfersExtend readMapMeans valuesForCovered
    laws entry wf versions (entryRoots_apart entry.1 _) held (entryRoots_covered_at laws entry)
    (entryRoots_sources laws entry) (entryRoots_frame entry)
  have ev : EntryVers st st.rootVer :=
    fun r ver h => ⟨(versions r ver h).1, (versions r ver h).2, fun cur hr => by
      rw [Option.some.inj (h.symm.trans hr)]⟩
  have initial : MeasuresTyped σ st (entryValuation σ sig a) := by
    rintro p ⟨f, hf, _, r, hr, hp⟩
    obtain ⟨_, _, _, _, _, _, fact⟩ := (entryRoots_shape entry.1).facts f hf
    rw [hr] at fact
    rw [type_no_measure fact] at hp
    cases hp
  obtain ⟨typed, uses⟩ := point_measures laws (wellFormed_iff.mp wf) ev roots held
    (entryRoots_sources laws entry _ roots) (t := pair.1) (m := pair.2) rfl own
    (fun _ _ _ _ _ _ _ => (entry_single_bases entry roots).selected _) initial keep
  have formed : ∀ c ∈ entryClauses σ sig, ∃ ctx k, MapSource σ.toRelSetting ctx k c := by
    intro c hc
    obtain ⟨ctx, h⟩ := (entryClauses_hold entry c hc).1
    exact ⟨ctx, .requirement, h⟩
  have sub : ∀ c ∈ entryClauses σ sig, c.readUses ⊆ entryUses σ sig :=
    fun c hc _ h => List.mem_flatMap.mpr ⟨c,hc,h⟩
  have req := uses.clauses laws (fun i => s!"entry requirement {i}") sig.contract.requires .entry
    (fun c hc => formed c (List.mem_append_left _ hc)) (fun c hc => sub c (List.mem_append_left _ hc))
    pair.1 ⟨rfl,typed⟩
  exact ⟨raw, (uses.clauses laws (fun i => s!"entry invariant {i}") (entryInvariants σ sig) .entry
    (fun c hc => formed c (List.mem_append_right _ hc)) (fun c hc => sub c (List.mem_append_right _ hc))
    _ req).2⟩

theorem selectedBases_kept {x : String} (bases : SelectedBases s v x) (keep : KeepsInputs s v w) :
    SelectedBases s w x := by
  intro r d ver ty chosen formal single root type x hx
  obtain ⟨n, hn, _⟩ := node?_of_tyOf type
  obtain ⟨mem, name⟩ := Growing.node_of_node? hn
  have h := keep n mem
  rw [name] at h
  unfold contentValue at hx
  rw [← h] at hx
  exact bases r d ver ty chosen formal single root type x hx

theorem invariant_measures {out : SValuation → Prop}
    {derive : State σ → Obligation → Bool} {inv : LocalInvariant} {site : String}
    (laws : StateLaws σ) (sound : DerivesSound σ derive) (wf : s.WellFormed = true)
    (apart : s.bindingsApart (Stated.rel inv.rel).names = true)
    (available : ReadsAvailable σ s a [.rel inv.rel] out)
    (held : ReadsHeld σ s a (s.readsFor [.rel inv.rel])) (fold : StoresFold a)
    (input : out v) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v)
    (bases : ClauseSelections s (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses (SelectedBases s v)) :
    ∃ w, FromInput s a out w ∧ KeepsInputs s v w ∧
      CoversUnder σ (s.localInvariant derive inv site) a w ∧
      MeasuresTyped σ (s.localInvariant derive inv site) w := by
  by_cases accepted : (owedAtInvariant inv).all (derive s) = true
  · obtain ⟨w, raw, keep, batch⟩ :=
      localInvariantAt transfersExtend valuesForCovered readMapMeans site laws sound wf apart available held fold input cov
    refine ⟨w, ⟨v, input, cov, keep⟩, keep, raw, ?_⟩
    let cl := Stated.rel inv.rel
    let pair := s.valuesFor cl.names (requests := some cl.readUses)
    obtain ⟨before, names, sources, own⟩ := batch accepted
    have ev : EntryVers s (fun _ => none) := fun _ _ eq => by cases eq
    obtain ⟨base, uses⟩ := point_measures laws (wellFormed_iff.mp wf) ev before names sources
      (t := pair.1) (m := pair.2) rfl own (fun u hu b y sel hy len => selectedBases_kept (bases u hu b y sel hy len) keep) typed keep
    obtain ⟨ctx, k, formed⟩ := available.1 cl List.mem_cons_self
    rw [State.localInvariant, ite_eq_left accepted]
    exact uses.add base site cl .invariant none (shaped_of_formed laws formed) (fun _ h => h)
  · have keep : KeepsInputs s v v := fun _ _ => rfl
    rw [State.localInvariant, ite_eq_right accepted]
    exact ⟨v, ⟨v, input, cov, keep⟩, keep, cov, typed⟩

theorem untouched_measures {b : ArrivalAt σ} {out : SValuation → Prop}
    (laws : StateLaws σ) (wf : s.WellFormed = true) (input : out v)
    (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v)
    (carry : CarriedHold σ s v a.entry a.store a.history)
    (entry : b.entry = a.entry) (place : b.place = a.place) (took : b.took = a.took)
    (away : Untouched σ s v a b) :
    out v ∧ CoversUnder σ s b v ∧ MeasuresTyped σ s v ∧ CarriedHold σ s v b.entry b.store b.history := by
  obtain ⟨after, facts⟩ := untouchedKeepsCovered σ s a b v laws wf cov carry entry place took away
  exact ⟨input, after, typed, facts⟩

end Kernel.StateProof
