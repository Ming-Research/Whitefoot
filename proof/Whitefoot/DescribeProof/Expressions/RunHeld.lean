module

public import Whitefoot.DescribeProof.Expressions.RunBases
public import Whitefoot.DescribeProof.Expressions.AfterTaken
public import Whitefoot.DescribeProof.Expressions.PartReads
public import Whitefoot.DescribeProof.Expressions.RunVersions
public import Whitefoot.DescribeProof.KnownReferents.ExactCode
public import Whitefoot.DescribeProof.PassedParents
public import Whitefoot.DescribeProof.RootKeys.Readings

/-!
# What a run of a fixed place has at a cut (#2272)

The act that divides a run names the root and the path of the storage the run is of, and
asks three things of the arrival it is made in: that path leads to the run's base from
what the root's paths start from there, the run's reference is valid by its own name, and
the storage has the elements' type. The reference selected its target where it was given
(`ExactRun.selected`), and the acts of operands since then can only have emptied bindings
(`start_kept`). A path that the code knows has no subscript (`no_subscripts`), so no value
of a later state is read for it.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend KnownReferents HeldReferences

variable {σ : StateSetting} {types : String → σ.Ty → Prop} {proj : String → Option String} {st S T : State σ}
  {root ref : String} {path : SPath} {v w : SValuation} {rb : RunBase} {es ks : List Place}

/-! ## The path -/

/-- A path the code knows, whose subscripts are all wildcards, has none where it has no
wildcard. -/
theorem no_subscripts (wild : ∀ x ∈ path.subscripts, x = "*") (fixed : path.contains (.index "*") = false) :
    path.subscripts = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun x mem => ?_
  have name := wild x mem
  subst x
  unfold SPath.subscripts at mem
  obtain ⟨step, there, given⟩ := List.mem_filterMap.1 mem
  cases step with
  | field | payload => cases given
  | index i =>
    have eq : some i = some "*" := given
    rw [Option.some.inj eq] at there
    rw [List.contains_iff_mem.2 there] at fixed
    cases fixed

theorem canonical_plain (f : String → String) : ∀ {p : SPath}, p.subscripts = [] → p.canonical f = p
  | [], _ => rfl
  | .field x :: rest, h => congrArg (SStep.field x :: ·) (canonical_plain f (p := rest) h)
  | .payload x y :: rest, h => congrArg (SStep.payload x y :: ·) (canonical_plain f (p := rest) h)
  | .index i :: rest, h => by cases (show i :: SPath.subscripts rest = [] from h)

/-! ## The type of the storage -/

/-- The storage that a formed act divides has elements of the type the new run's are. -/
theorem formed_elements (laws : StateLaws σ) {name len : String} {ty target el : σ.Ty} {sel : Capture} {e : Term}
    (formed : (Act.formRange name len root path ty sel e : Act σ).formedIn st = true) (refers : σ.referent ty = some target)
    (elements : σ.element target = some el) :
    ∃ base, st.versionType root path = some base ∧ σ.element base = some el := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have range := formed.1.1.1.2
  unfold State.referenceRange at range
  obtain ⟨tc, cells, range⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 range).2
  obtain ⟨cell, stored, same⟩ := (Option.any_eq_true _ _).1 range
  obtain ⟨base, type, stored⟩ := Option.bind_eq_some_iff.1 stored
  rw [refers, Option.bind_some, elements] at same
  obtain rfl : cell = el := laws.same_ty _ _ same
  have stored : (if tc.keyed base then none else tc.elem base) = some _ := stored
  cases keyed : tc.keyed base with
  | true =>
    rw [keyed] at stored
    cases stored
  | false =>
    rw [keyed] at stored
    exact ⟨base, type, laws.range_element tc base _ target cells (.inl keyed) stored elements⟩

/-! ## Where the run starts when its reference is given -/

/-- The one target a reference selects is among those of its node. -/
theorem selected_member (wf : WF st) {ts : List RefTarget} {ty : σ.Ty} {t : RefTarget}
    (node : st.node? (st.canon ref) = some ⟨st.canon ref, .val (.ref ts), ty⟩)
    (only : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) : t ∈ ts := by
  have mem : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
    rw [only]
    exact List.mem_singleton_self t
  have mem := (List.mem_filter.1 mem).1
  have eq := (FormsProof.targets_canon st.nodes.length (node_alias wf node)).symm.trans
    (ReadKey.targetsOf_node wf.wellFormed (node?_mem node).1)
  rw [eq] at mem
  exact mem

/-- A reference to the number of selected entries holds no run. -/
theorem KnownReferents.Count.no_run (wf : WF st) (count : Count st (st.canon ref)) {s : Store} {ty : σ.Ty}
    (selected : SelectedSource σ st v s ref (.range rb es ks) ty) : False := by
  obtain ⟨ts, _, node, _, _, each⟩ := count
  obtain ⟨t, only, at_⟩ := selected
  obtain ⟨_, _, capture, _⟩ := each t (selected_member wf node only)
  have run := (targetAt_run at_).1
  rw [capture] at run
  cases run

/-- Where a reference of a run of a fixed place is given, that place is where the run it
holds starts. -/
theorem KnownReferents.ExactRun.selected (laws : StateLaws σ) {a : ArrivalAt σ} (wf : WF st)
    (cover : CoversUnder σ st a v) (exact_ : ExactRun types proj st root path (st.canon ref))
    (one : ∀ t u, types root t → types root u → t = u) (same : proj root = st.projectionOf root)
    (typed : RootTypes.Typed types st) {s : Store} {ty : σ.Ty}
    (content : contentIn (evalAll σ v st) (st.canon ref) = some (.range rb es ks))
    (selected : SelectedSource σ st v s ref (.range rb es ks) ty) :
    ∃ t p ver baseTy parent,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧ t.path = path ∧
        Stand σ st v root p baseTy parent ∧ st.rootVer root = some ver ∧ st.tyOf ver = some baseTy ∧
          pathPlace σ st v s t p baseTy parent = some rb.toPlace := by
  obtain ⟨t, only, at_⟩ := selected
  obtain ⟨_, _, node, _, each⟩ := exact_.value
  have target := each t (selected_member wf node only)
  have at_ : targetAt σ st v s { t with entriesLength := false } (.range rb es ks) ty = true := at_
  obtain ⟨p, ver, baseTy, parent, place, version, _, ofType, from_, _, run⟩ := targetAt_open at_ rfl
  obtain ⟨q, known, leads⟩ := run.leads
  have known : pathPlace σ st v s t p baseTy parent = some q := known
  have place : v.place root = some p := by
    rw [← target.atRoot]
    exact place
  have version : st.rootVer root = some ver := by
    rw [← target.atRoot]
    exact version
  have from_ : parentIn (evalAll σ v st) (st.projectionOf root) p = some parent := by
    rw [← target.atRoot]
    exact from_
  have stand := stand_of cover place version ofType from_
  obtain ⟨is, _⟩ := KnownReferents.ExactRun.base laws wf.wellFormed cover exact_ one same stand
    (typed _ _ (RootTypes.rootTyOf_some version ofType)) target.steps known content (leadsTo_covers leads)
  rw [← is] at known
  exact ⟨t, p, ver, baseTy, parent, only, target.steps, stand, version, ofType, known⟩

/-! ## Where it starts after the acts of operands -/

/-- What a root's paths start from at an arrival is what they start from in its state: the
root's place, or what its parameter was passed. -/
theorem source_stands {a : ArrivalAt σ} {b : ArrivalAt σ} (cover : CoversUnder σ S a v) {p : Place} {baseTy : σ.Ty}
    {parent : Held} {ver : String} (stand : Stand σ S v root p baseTy parent) (version : S.rootVer root = some ver)
    (formals : T.formal? root = S.formal? root) (place : b.place root = some p)
    (captured : ∀ d h, S.formal? root = some d → contentIn (evalAll σ v S) d.capture = some h → b.capture d = some h)
    (valid : formalValid T b root = true) :
    ∃ source, rootSource T b root = some source ∧
      ∀ (s : Store) (idx : String → Option Int) (ty : σ.Ty) (path : SPath),
        selectedPlace σ s idx ty source path = selectedPlace σ s idx ty parent path := by
  have from_ := stand.from_
  cases formal : S.formal? root with
  | none =>
    have none_ : S.projectionOf root = none := by
      unfold State.projectionOf
      rw [formal]
      rfl
    rw [none_] at from_
    obtain rfl := Option.some.inj from_
    refine ⟨.ref p, ?_, fun _ _ _ _ => rfl⟩
    unfold rootSource
    rw [formals, formal]
    exact congrArg (Option.map fun p => Held.ref p) place
  | some d =>
    obtain ⟨p', h, ty, place', content, _, typed⟩ := formal_captured cover (mem_of_lookup _ version) formal
    have here : a.place root = some p := by
      rw [← cover.2.1]
      exact stand.place
    cases here.symm.trans place'
    refine ⟨h, ?_, ?_⟩
    · unfold formalValid at valid
      rw [formals, formal] at valid
      obtain ⟨q, at_, ok⟩ := (Option.any_eq_true _ _).1 
        (show (b.place d.parameter).any (fun p => σ.refValid b.history p.root) = true from valid)
      have ok : σ.refValid b.history q.root = true := ok
      unfold rootSource
      rw [formals, formal]
      simp [at_, ok, captured d h formal content, guard]
    · have projection := projection_of_formal formal
      cases mode : d.mode with
      | some m =>
        rw [mode] at projection
        have projection : S.projectionOf root = some d.capture := projection
        rw [projection] at from_
        have from_ : contentIn (evalAll σ v S) d.capture = some parent := from_
        obtain rfl := Option.some.inj (content.symm.trans from_)
        exact fun _ _ _ _ => rfl
      | none =>
        rw [mode] at projection
        have projection : S.projectionOf root = none := projection
        rw [projection] at from_
        obtain rfl := Option.some.inj from_
        unfold captureTyped at typed
        rw [mode] at typed
        cases h with
        | ref q sel =>
          simp only [Bool.and_eq_true, beq_iff_eq] at typed
          rw [← typed.1.2]
          exact fun _ _ _ path => selected_keys path
        | range _ _ _ => simp at typed
        | owned _ => cases typed

/-- The acts of operands leave the place where a run of a fixed place starts. -/
theorem start_kept {act : ActId} {a b : ArrivalAt σ} (after : AfterTaken act S T a.store b.store v w)
    {t : RefTarget} {p q : Place} {baseTy : σ.Ty} {parent source : Held} {ver : String}
    (version : S.rootVer root = some ver) (ofType : S.tyOf ver = some baseTy) (fixed : t.path.subscripts = [])
    (known : pathPlace σ S v a.store t p baseTy parent = some q)
    (there : t.path ≠ [] → (b.store.root? q.root).isSome = true)
    (alike : ∀ (s : Store) (idx : String → Option Int) (ty : σ.Ty) (path : SPath),
      selectedPlace σ s idx ty source path = selectedPlace σ s idx ty parent path) :
    ∀ ver', T.rootVer root = some ver' → runBase σ T w b ver' p source t.path = some q := by
  intro ver' version'
  obtain ⟨k, at_, type⟩ := after.typed root ver baseTy version ofType
  obtain rfl := Option.some.inj (at_.symm.trans version')
  unfold pathPlace at known
  unfold runBase
  by_cases bare : t.path.isEmpty = true
  · rw [ite_eq_left bare] at known ⊢
    exact known
  · have same := selectedPlace_congr (S := b.store) (idx := contentIndex (evalAll σ w T))
      (idx' := contentIndex (evalAll σ v S)) (ty := baseTy) (h := parent) (path := t.path)
      (by rw [fixed]; exact fun _ mem => by cases mem)
    rw [ite_eq_right bare] at known ⊢
    rw [type, Option.bind_some, alike, same]
    exact selected_emptied after.store known (there fun none_ => bare (List.isEmpty_iff.2 none_))

/-! ## The reference by its own name -/

/-- A reference a version has held is no temporary. -/
theorem heldBy_not_temporary (well : st.WellFormed = true) {ver x : String} (held : PassedLive.HeldBy st ver x) :
    st.temporaryReference x = false := by
  cases is : st.temporaryReference x with
  | false => rfl
  | true =>
    exfalso
    unfold State.temporaryReference at is
    obtain ⟨formed, apart⟩ := Bool.and_eq_true_iff.1 is
    obtain ⟨n, mem, rfl, kind | ⟨m, inside, _, kind⟩⟩ := held
    · rw [node?_of_mem (wf_parts well).1 mem] at formed
      obtain ⟨_, k, _⟩ := n
      cases kind
      cases formed
    · have out := List.all_eq_true.1 apart m inside
      simp [kind] at out

/-- A valid reference that a binding gave is valid by the name of its value, which is how
the act that divides its run asks for it. -/
theorem valid_by_name {a : ArrivalAt σ} (well : st.WellFormed = true) {ver : String}
    (valid : referenceValid st a v ref = true) (held : PassedLive.HeldBy st ver (st.canon ref))
    (named : st.holdersOf ref ≠ [] ∨ st.temporaryReference (st.canon ref) = true)
    (idem : st.canon (st.canon ref) = st.canon ref) :
    validReferenceSource st a (evalAll σ v st) (st.canon ref) true = true := by
  have temp := heldBy_not_temporary well held
  have holders : st.holdersOf ref ≠ [] := named.resolve_right fun yes => by
    rw [temp] at yes
    cases yes
  unfold referenceValid at valid
  simp only [temp, Bool.false_and, Bool.or_false] at valid
  have same : st.holdersOf (st.canon ref) = st.holdersOf ref := by
    unfold State.holdersOf
    rw [idem]
  have some_ : (st.holdersOf ref).isEmpty = false := by
    cases is : st.holdersOf ref with
    | nil => exact absurd is holders
    | cons _ _ => rfl
  unfold heldReferenceValid validReferenceSource at valid
  unfold validReferenceSource
  dsimp only at valid ⊢
  rw [same, idem]
  simp only [some_, Bool.false_eq_true, ↓reduceIte] at valid ⊢
  exact valid

/-! ## The roots the code knows -/

section Roots

open _root_.Kernel.DescribeProof.Formed

variable {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)} {f : SourceFn}

/-- A root of the function whose type the source gives: a binding, or what one refers to. -/
def KnownRoot (f : SourceFn) (root : String) : Prop :=
  root ∈ bindingRoots f ∨ ∃ b ∈ bindingRoots f, root = referentName b

theorem within_root (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) :
    ∀ (n : Nat) (pos : SPos) (r : String) (rp : ReferentPlace),
      referentWithin f (fnPositions f) n pos r = some rp → KnownRoot f rp.root := by
  intro n
  induction n with
  | zero =>
    intro pos r rp found
    unfold referentWithin at found
    cases found
  | succ n ih =>
    intro pos r rp found
    unfold referentWithin at found
    obtain ⟨_, found⟩ := RootTypes.guarded found
    split at found
    · next root static =>
      cases found
      obtain ⟨is, how⟩ := static_from (mem_of_lookup _ static)
      refine Or.inr ⟨r, ?_, is⟩
      rcases how with param | ⟨q, atomic⟩
      · exact List.mem_append_left _ (ref_param reads hf param)
      · exact atomic.site.bound
    · obtain ⟨⟨q, p, payload⟩, source, found⟩ := Option.bind_eq_some_iff.1 found
      have here := (RootTypes.source_of source).1
      dsimp only at found
      split at found
      · next y steps hk =>
        obtain ⟨b, hb, found⟩ := Option.bind_eq_some_iff.1 found
        have inScope : KnownRoot f b := Or.inl (RootTypes.scope_root here hb)
        cases steps with
        | nil =>
          obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
          cases start
          obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
          cases found
          exact inScope
        | cons s rest =>
          dsimp only at found
          split at found
          · obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
            obtain ⟨above, inner, e⟩ := Option.map_eq_some_iff.1 start
            cases e
            obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
            cases found
            exact (ih _ _ above inner : KnownRoot f above.root)
          · obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
            cases start
            obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
            cases found
            exact inScope
      · cases found

/-- So is the root of each place a row's reading gives a binding. -/
theorem read_known_root (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {pt : SourcePt} {tree : Tree}
    {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp src f pt) {r : String} {rp : ReferentPlace}
    (place : rd.place r = some rp) : KnownRoot f rp.root := by
  have own : ∀ {rp : ReferentPlace}, selectedReferent (prm.storage src) f pt.pos r = some rp → KnownRoot f rp.root := by
    intro rp found
    obtain ⟨old, hit, same, _⟩ := selectedReferent_source found
    rw [← same]
    exact within_root reads hf _ _ _ _ hit
  unfold rowReads at listed
  split at listed
  · cases listed
  · next s hs =>
    dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact own place
    rcases List.mem_append.1 listed with listed | listed
    · obtain ⟨_, _, is⟩ := List.mem_map.1 listed
      cases is
      exact own place
    split at listed
    · next enabled =>
      cases List.mem_singleton.1 listed
      change (if (boundIn s.stmt 0 (pt.pos ++ [0])).any (·.2 == r) then some { root := referentName r }
        else selectedReferent (prm.storage src) f pt.pos r) = some rp at place
      split at place
      · next member =>
        cases place
        refine Or.inr ⟨r, ?_, rfl⟩
        obtain ⟨_, t, hs, is, x, ty, mem, eq⟩ := RootKeys.guard_member hs enabled member
        have targets : atomicTargets t.stmt = atomicTargets t := by
          unfold atomicTargets
          dsimp only
          rw [RootTypes.stmt_same (s := t.stmt) (by rw [is]; decide)]
        rw [targets] at mem
        exact (AtomicAt.site (q := pt.pos) ⟨t, hs, is, x, ty, mem, eq⟩).bound
      · exact own place
    · cases listed

end Roots

end Kernel.DescribeProof
