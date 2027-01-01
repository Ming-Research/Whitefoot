module

public import Whitefoot.DescribeProof.ReferentVersions.IdleWords
public import Whitefoot.DescribeProof.ReferentVersions.ListedPaths
public import Whitefoot.DescribeProof.ReferentVersions.WindowOperands
public import Whitefoot.DescribeProof.ReferentVersions.MeasureEdits
public import Whitefoot.DescribeProof.ReferentVersions.Trace
public import Whitefoot.DescribeProof.ReferentVersions.ParameterRoots
public import Whitefoot.DescribeProof.Returns.ObservationHistory
public import Whitefoot.OwnTypes
public import Whitefoot.OwnProofs.WriteSource

/-! # The words of a window that a row names alone, along a run (#2263)

The descriptor words of such a window hold at every arrival what they held at
the function's entry, in the store (`Physical`) and in the parameter's version
(`Auxiliary`). Its capacity is one of them, and a value of the window's type
has as many slots as its capacity says. So the versions two arrivals have of
the window agree at the listed word and hold equally many slots.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.HeaderPlaces StateProof.PlacesAgree StateProof.CallWrites RegionReads
open DescribeProof DescribeProof.FormalsApart

section Cells

variable {T : Type} {tc : TypeCells T} {s : Store} {rt : Root → Option T}

/-- Active steps of a typed path to a measure end at a window. -/
theorem ActiveSteps.window {p : Place} {steps : List RowStep} {i : Nat} {suffix : List (StepR T)}
    (active : ActiveSteps s p steps) : ∀ {t : T},
    PathTyped tc t (steps.map RowStep.toStepR ++ .measure i :: suffix) → RowEdit.addressTy tc s rt p = some t →
    FitsBelow tc s rt p →
    ∃ b u, RowEdit.addressTy tc s rt (p.below (steps.map RowStep.part)) = some b ∧ tc.elem b = some u := by
  induction active with
  | stop =>
    intro t typed addr _
    change PathTyped tc t (.measure i :: suffix) at typed
    cases typed with
    | many _ _ _ impossible => cases impossible
    | measure _ _ elem => exact ⟨_, _, by simpa [Place.below] using addr, elem⟩
  | @field p k tail present _ ih =>
    intro t typed addr fit
    change PathTyped tc t (.field k :: (tail.map RowStep.toStepR ++ .measure i :: suffix)) at typed
    generalize ht : tail.map (RowStep.toStepR (Ty := T)) ++ .measure i :: suffix = ts at typed
    cases typed with
    | many _ _ _ impossible => cases impossible
    | @field _ a _ _ plain none variants field more =>
      subst ts
      obtain ⟨v, held⟩ := Option.isSome_iff_exists.mp present
      obtain ⟨_, good⟩ := fit _ _ _ (ov_covers_refl p) addr held
      have tagged := TypedPath.tagged_of_fit plain good
      have target : partTy tc t v k = some a := by
        cases v <;> try cases tagged
        simpa only [partTy, variants] using field
      have child := RowHeldFit.addressTy_below addr (RowHeldFit.route_field (held_of_owned held) plain none target)
      simp only [List.map_cons, RowStep.part]
      rw [← List.singleton_append, ← below_twice]
      exact ih more child (fun _ _ _ h => fit _ _ _ (ov_covers_trans (ov_covers_below p _) h))
  | @payload p tag k tail present _ ih =>
    intro t typed addr fit
    change PathTyped tc t (.payload tag k :: (tail.map RowStep.toStepR ++ .measure i :: suffix)) at typed
    generalize ht : tail.map (RowStep.toStepR (Ty := T)) ++ .measure i :: suffix = ts at typed
    cases typed with
    | many _ _ _ impossible => cases impossible
    | @payload _ a _ _ fs _ plain none variant field more =>
      subst ts
      obtain ⟨v, held, tagged⟩ := Option.bind_eq_some_iff.mp present
      have target : partTy tc t v k = some a := by
        cases v <;> try cases tagged
        cases vs : tc.variants t with
        | nil => rw [vs] at variant; cases variant
        | cons =>
          rw [vs] at variant
          simp only [partTy, vs, variant, Option.getD_some]
          exact field
      have child := RowHeldFit.addressTy_below addr (RowHeldFit.route_field (held_of_owned held) plain none target)
      simp only [List.map_cons, RowStep.part]
      rw [← List.singleton_append, ← below_twice]
      exact ih more child (fun _ _ _ h => fit _ _ _ (ov_covers_trans (ov_covers_below p _) h))

/-- A storage that fits its type has as many slots as its capacity says. -/
theorem slots_by_cap {t : T} {n : Nat} {a : Owned} {hp : Bool} {g : Nat} {ps : Parts}
    (fit : fitsF tc n t a [] = true) (elem : (tc.elem t).isSome = true)
    (slots : a.at? [Layout.slots] = some (.agg hp g ps)) :
    ∃ b u z, a.at? [Layout.cap] = some (.int b u z) ∧ ps.length = z.toNat := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp elem
  cases n with
  | zero => simp [fitsF] at fit
  | succ n =>
    cases a with
    | agg heap tag parts =>
      simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, he] at fit
      obtain ⟨_, fit⟩ := fit
      cases keyed : tc.keyed t with
      | true =>
        rw [keyed] at fit
        simp only [↓reduceIte] at fit
        split at fit
        · simp [Owned.at?, Parts.get?, Layout.slots] at slots
        · cases fit
      | false =>
        simp only [keyed, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at fit
        have shape := fit.1
        obtain ⟨_, _, _, _, len, b2, s2, cap, _, _, head, _, _, xs, _, eq⟩ := window_form shape
        cases eq
        unfold windowShapedExcept at shape
        simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
        have here : ps = xs := by
          simp [Owned.at?, Parts.get?, Layout.slots] at slots
          exact slots.2.2.symm
        rw [here]
        exact ⟨b2, s2, cap, by simp [Owned.at?, Parts.get?, Layout.cap], shape.1.1.1⟩
    | keyed => simp [fitsF] at fit
    | _ => simp [Owned.at?] at slots

end Cells

section Shapes

/-- Equal shapes on the way give the same tags. -/
theorem tags_of_shapes : ∀ (q : Path) (w z : Option Owned),
    (∀ u, u <+: q → u ≠ q → shapeAt w u = shapeAt z u) → tagsTo w q = tagsTo z q
  | [], _, _, _ => rfl
  | i :: q, w, z, same => by
    rw [tagsTo_cons, tagsTo_cons]
    have first := same [] List.nil_prefix (List.cons_ne_nil _ _).symm
    rw [shapeAt_nil, shapeAt_nil] at first
    have tag : w.bind Owned.tag? = z.bind Owned.tag? := by
      cases w with
      | none => cases z with
        | none => rfl
        | some => cases first
      | some a => cases z with
        | none => cases first
        | some b => exact (shape_parts (Option.some.inj first)).1
    have below : ∀ (v : Option Owned) (u : Path), shapeAt (v.bind fun a => a.at? [i]) u = shapeAt v (i :: u) := by
      intro v u
      cases v with
      | none => rfl
      | some a => exact congrArg (Option.map Owned.shape) (at_cons a i u).symm
    have tail := tags_of_shapes q (w.bind fun a => a.at? [i]) (z.bind fun a => a.at? [i]) (by
      intro u pre ne
      rw [below, below]
      exact same (i :: u) (List.cons_prefix_cons.mpr ⟨rfl, pre⟩) fun eq => ne (List.cons.inj eq).2)
    rw [tag, tail]

variable {σ : StateSetting} {m : String} {ty t : σ.Ty} {P : SPath} {lead : List RowStep} {i : Nat}

/-- The cells' type of the window at the end of a route. -/
theorem MeasureRoute.owned {T : Type} {sp : SourceStateParams σ} {tc : TypeCells T} {own : σ.Ty → Option T}
    (types : TypesMatch sp tc own) (route : MeasureRoute σ m ty P lead i t) :
    ∀ {b : T}, own ty = some b → ∃ v, own t = some v := by
  induction route with
  | here => exact fun h => ⟨_, h⟩
  | field atField _ ih =>
    intro b h
    obtain ⟨v, hv, _⟩ := types.fields _ _ _ _ _ h atField
    exact ih hv
  | payload variants index atField _ ih =>
    intro b h
    obtain ⟨v, hv, _⟩ := types.payloads _ _ _ _ _ _ _ _ h variants index atField
    exact ih hv

end Shapes

section Run

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior ms : List (Machine SourcePt)}
  {s : StrandId} {id : ActId} {g : SourceFn} {body : Body R.BodyTy} {p : SPt}
  {a mid : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}

/-- The descriptor words an arrival has after a list of acts, by the run up to it. -/
theorem windows_after (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (row : FnRow R w src g body)
    (hg : g ∈ (R.source src).fns) (trace : R.Traced src s id ms p a inputs) (within : ms <:+ m :: prior)
    (name : p.fn = g.name) {st : State (R.setting src)} (state : R.stateAt src p = some st)
    {acts : List (Act (R.setting src))}
    (listed : (p, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a mid inputs out) {v : SValuation} (given : out v)
    (cover : CoversUnder (R.setting src) (st.applyAll acts) mid v) :
    RowStart (knownOf R src g) body id (st.applyAll acts) mid ∧ EntryTypes (R.cells src) mid.entry body id ∧
      Physical R src g body id mid ∧ AtFormals (st.applyAll acts) v (Auxiliary R src body id mid.entry mid) := by
  obtain ⟨found, other, begins⟩ := traced_start h covered free so trace within hg name
  have sameBody := row.unique other
  subst found
  have initial := begins st state
  have types := traced_entry_types h covered free so trace within hg name row
  have past := traced_auxiliary h covered free so row hg
    (fun _ _ _ run name _ _ _ _ _ _ _ into state taken => row.run_windowCuts h.static hg run name into state taken)
    trace within name st state
  have entry := (unplaced_kept taken ⟨v, given⟩).2.1
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [List.append_nil] at formed
  have S := initial.acts h.laws formed (known_along h hg listed name).2 taken ⟨v, given⟩
  refine ⟨S, by rw [entry]; exact types, ?_, ?_⟩
  · exact physical_prefix h row initial types hg name listed taken (fun x hx raw => (past x hx raw).1) v given cover
  · rw [entry]
    exact auxiliary_prefix h row initial types rfl hg name listed taken (fun x hx raw => (past x hx raw).1)
      (fun x hx raw => (past x hx raw).2) v given cover

/-- Every arrival a run passed was reached by the run, and has the entry store of
its newest. -/
theorem over_passed (know : RunsKnown R src) (accepts : R.Accepts src) {L : List (Passage (R.setting src))}
    (over : TracedOver R src s id L ms p a inputs) :
    ∀ x ∈ L, R.Traced src s id x.machines x.point x.arrival x.inputs ∧ x.machines <:+ ms ∧
      x.arrival.entry = a.entry := by
  induction over with
  | entry ms p sig a into arrival at_ begins =>
    intro x mem
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨.entry ms p sig a into arrival at_ begins, List.suffix_refl _, rfl⟩
  | along L ms p q a b before after earlier step run ih =>
    have entry : b.entry = a.entry := by
      obtain ⟨acts, st, a', out, at_, taken, goes⟩ := FormsProof.arriving_of_step step
      obtain ⟨_, u, _, given, _⟩ := know.covered _ _ _ run
      obtain ⟨some_, second, _⟩ := goes_kept goes ⟨u, given⟩
      exact second.trans (unplaced_kept taken some_).2.1
    intro x mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨.along ms p q a b before after earlier.traced step run, List.suffix_refl _, rfl⟩
    · obtain ⟨trace, sub, same⟩ := ih x mem
      exact ⟨trace, sub, same.trans entry.symm⟩
  | returned L ms p q a b before after a1 args a2 earlier back ended ih =>
    have trace := Reader.Traced.returned ms p q a b before after a1 args a2 earlier.traced back ended
    have entry : b.entry = a.entry := by
      have fn := ReferencesSelect.return_fn know.reads back
      obtain ⟨_, _, _, into⟩ := RootsLive.return_into back
      obtain ⟨g, hg, name, _⟩ := RootsLive.in_function know.reads into (by intro no; cases no)
      exact (return_places know accepts back (traced_run trace) hg (fn.trans name)).1
    intro x mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨trace, List.suffix_refl _, rfl⟩
    · obtain ⟨trace, sub, same⟩ := ih x mem
      exact ⟨trace, sub, same.trans entry.symm⟩
  | later L m ms p a inputs earlier ih =>
    intro x mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨.later m ms p a inputs earlier.traced, List.suffix_refl _, rfl⟩
    · obtain ⟨trace, sub, same⟩ := ih x mem
      exact ⟨trace, sub.trans (List.suffix_cons _ _), same⟩
  | settles L m prior f a inputs earlier ready act settle valid took ih =>
    intro x mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨.settles m prior f a inputs earlier.traced ready act settle valid took, List.suffix_refl _, rfl⟩
    · obtain ⟨trace, sub, same⟩ := ih x mem
      exact ⟨trace, sub, same.trans settle.1.symm⟩

variable {d : FormalReads} {ty t : (R.setting src).Ty} {c : ChangedPlace} {k : String} {e : RowEntry}
  {lead : List RowStep} {i : Nat} {base : Place} {keys : List Place} {entry : Store}

private theorem isolated_safe (I : Isolated (R.setting src) body.row d ty c k e lead i t)
    (apart : ParameterWritesApart entry body id)
    (saved : entry.root? (.binding id (entryName d.parameter)) = some (.ref base keys)) :
    ParentSafe entry id body (base.below (lead.map RowStep.part)) := by
  rintro f hf cat y ⟨q, selected, over⟩
  refine isolated_parent (e := e) (z := base) (keys := keys) (j := i) apart (by rw [I.param]; exact saved) I.mem ?_ ?_
    ⟨q, WriteSource.entry_place hf cat selected, over⟩
  · rw [I.below, below_twice]
  · exact fun f hf cat name => I.alone f hf cat (name.trans I.param)

/-- Each word beside the slots of the window has the evidence that carries it
through a run, where the entry store leads there. -/
private theorem isolated_site (I : Isolated (R.setting src) body.row d ty c k e lead i t)
    (types : EntryTypes (R.cells src) entry body id) (apart : ParameterWritesApart entry body id)
    (saved : entry.root? (.binding id (entryName d.parameter)) = some (.ref base keys)) {b : R.BodyTy}
    {suffix : List (StepR R.BodyTy)} (param : (d.parameter, b, BindMode.ref) ∈ body.params)
    (path : PathTyped (R.cells src) b (lead.map RowStep.toStepR ++ .measure i :: suffix))
    (steps : TagSteps (R.setting src) false ty c.path (tagsTo (ownedAt entry base) (lead.map RowStep.part)) t)
    (there : (ownedAt entry (base.below (lead.map RowStep.part))).isSome = true) {j : Nat} (beside : j ≠ Layout.slots) :
    Nonempty (SupportSite (R.cells src) entry id body base (base.below (lead.map RowStep.part)) j) := by
  have fixed : ∀ x, base.root ≠ .constant x := by
    have write : base.below e.path.below ∈ writeEntryPlaces entry body id := by
      apply WriteSource.entry_place I.mem I.cat
      rw [I.param, saved, heldRowPlaces_ref]
      exact List.mem_cons_self
    exact types.mutableRoot (base.below e.path.below) write
  exact ⟨⟨d.parameter, b, ⟨keys, saved⟩, param, ⟨e, I.mem, I.param, I.cat⟩, fixed, ov_covers_below base _,
    fun _ addr fit => (I.route.active steps rfl there).window path addr fit, isolated_safe I apart saved, beside⟩⟩

private theorem steps_kept {st : State (R.setting src)} {A : ArrivalAt (R.setting src)}
    (S : RowStart (knownOf R src g) body id st A) (physical : Physical R src g body id A) {r : String}
    (known : (knownOf R src g).lookup r = some d)
    (saved : A.entry.root? (.binding id (entryName d.parameter)) = some (.ref base keys))
    (I : Isolated (R.setting src) body.row d ty c k e lead i t) :
    (∀ u, u <+: lead.map RowStep.part →
      FollowsProof.nodeAt (ownedAt A.store base) u = FollowsProof.nodeAt (ownedAt A.entry base) u) ∧
    ∀ j, Nonempty (SupportSite (R.cells src) A.entry id body base (base.below (lead.map RowStep.part)) j) →
      (ownedAt A.store base).bind (·.at? (lead.map RowStep.part ++ [j])) =
        ownedAt A.entry (base.below (lead.map RowStep.part ++ [j])) := by
  obtain ⟨parents, words⟩ := physical r d known base keys saved _ (ov_covers_below base (lead.map RowStep.part))
    (isolated_safe I S.apart saved)
  constructor
  · intro u pre
    have same := parents r d known base keys saved (base.below u) (ov_covers_below base u)
      (ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj _).mpr pre⟩)
    unfold FollowsProof.nodeAt
    rw [← ownedAt_suffix, ← ownedAt_suffix]
    exact same
  · rintro j ⟨site⟩
    have same := words j site
    rw [below_twice] at same
    rw [← ownedAt_suffix]
    exact same

/-- What two contents of one type hold at the window, given that each has the
entry's shapes on the way and the entry's descriptor words. -/
private theorem idle_of_entry (h : DescribePremises w permits src env start received)
    (I : Isolated (R.setting src) body.row d ty c k e lead i t) {b : R.BodyTy} (own : R.ownType src ty = some b)
    {o x : Owned} (left : (R.setting src).typed o ty = true) (right : (R.setting src).typed x ty = true)
    (site : TagSteps (R.setting src) false ty c.path (tagsTo (ownedAt entry base) (lead.map RowStep.part)) t →
      (ownedAt entry (base.below (lead.map RowStep.part))).isSome = true → ∀ j, j ≠ Layout.slots →
        Nonempty (SupportSite (R.cells src) entry id body base (base.below (lead.map RowStep.part)) j))
    (first : (∀ u, u <+: lead.map RowStep.part → shapeAt (some o) u = shapeAt (ownedAt entry base) u) ∧
      ∀ j, Nonempty (SupportSite (R.cells src) entry id body base (base.below (lead.map RowStep.part)) j) →
        o.at? (lead.map RowStep.part ++ [j]) = ownedAt entry (base.below (lead.map RowStep.part ++ [j])))
    (last : (∀ u, u <+: lead.map RowStep.part → shapeAt (some x) u = shapeAt (ownedAt entry base) u) ∧
      ∀ j, Nonempty (SupportSite (R.cells src) entry id body base (base.below (lead.map RowStep.part)) j) →
        x.at? (lead.map RowStep.part ++ [j]) = ownedAt entry (base.below (lead.map RowStep.part ++ [j])))
    (steps : TagSteps (R.setting src) false ty c.path (tagsTo (some o) (lead.map RowStep.part)) t) :
    IdleAt (R.setting src) k o x (lead.map RowStep.part) i t := by
  have tagsO := tags_of_shapes _ _ _ fun u pre _ => first.1 u pre
  have tagsX := tags_of_shapes _ _ _ fun u pre _ => last.1 u pre
  have walkO := walk_of_tags (idx := fun _ => none) h.laws steps I.route.static o (lead.map RowStep.part) left rfl
  have walkX := walk_of_tags (idx := fun _ => none) h.laws steps I.route.static x (lead.map RowStep.part) right
    (tagsO.trans tagsX.symm)
  obtain ⟨_, _, y, atO, typedO⟩ := StateProof.walk_reaches h.laws left walkO
  obtain ⟨_, _, z, atX, typedX⟩ := StateProof.walk_reaches h.laws right walkX
  have there : (ownedAt entry (base.below (lead.map RowStep.part))).isSome = true := by
    have same := first.1 _ (List.prefix_refl _)
    rw [shapeAt_some, atO] at same
    have same : (some y).map Owned.shape = (ownedAt entry (base.below (lead.map RowStep.part))).map Owned.shape :=
      same.trans (congrArg (Option.map Owned.shape) (ownedAt_suffix entry base (lead.map RowStep.part)).symm)
    cases held : ownedAt entry (base.below (lead.map RowStep.part)) with
    | some => rfl
    | none =>
      rw [held] at same
      cases same
  have sites := site (by rw [← tagsO]; exact steps) there
  have words : ∀ j, j ≠ Layout.slots →
      o.at? (lead.map RowStep.part ++ [j]) = x.at? (lead.map RowStep.part ++ [j]) := fun j ne =>
    (first.2 j (sites j ne)).trans (last.2 j (sites j ne)).symm
  refine ⟨fun a named => words i (I.route.beside named), ?_⟩
  intro element hp g ps hp' g' qs slotsO slotsX
  obtain ⟨_, places⟩ := h.places
  rcases places.steps.layout t with empty | layout
  · rw [empty, List.append_nil] at slotsO slotsX
    have same := (first.1 _ (List.prefix_refl _)).trans (last.1 _ (List.prefix_refl _)).symm
    rw [shapeAt_some, shapeAt_some, slotsO, slotsX] at same
    simp only [Option.map_some, Owned.shape, Option.some.injEq, Prod.mk.injEq] at same
    exact same.2.2
  rw [layout] at slotsO slotsX
  obtain ⟨v, ownV⟩ := I.route.owned h.types own
  obtain ⟨el, element⟩ := Option.isSome_iff_exists.mp element
  obtain ⟨_, _, cells⟩ := h.types.elements t el v ownV element
  have elem : ((R.cells src).elem v).isSome = true := by rw [cells]; rfl
  rw [h.typed t v ownV] at typedO typedX
  rw [rel_at?_append, atO, Option.bind_some] at slotsO
  rw [rel_at?_append, atX, Option.bind_some] at slotsX
  obtain ⟨_, _, n, capO, lenO⟩ := slots_by_cap typedO elem slotsO
  obtain ⟨_, _, n', capX, lenX⟩ := slots_by_cap typedX elem slotsX
  have cap := words Layout.cap (by decide)
  rw [rel_at?_append, rel_at?_append x, atO, atX, Option.bind_some, Option.bind_some, capO, capX] at cap
  cases cap
  exact lenO.trans lenX.symm

/-- **A measure the row names alone is unchanged from one arrival to another** of
an activation: at the listed word and in the number of slots. The first arrival
gives the parameter's version `o`, the second what the store holds. -/
theorem TypedWord.idle (h : DescribePremises w permits src env start received)
    {S1 S2 : State (R.setting src)} {A B : ArrivalAt (R.setting src)} {v : SValuation}
    (entries : B.entry = A.entry)
    (first : RowStart (knownOf R src g) body id S1 A) (types : EntryTypes (R.cells src) A.entry body id)
    (physicalA : Physical R src g body id A) (versions : AtFormals S1 v (Auxiliary R src body id A.entry A))
    (second : RowStart (knownOf R src g) body id S2 B) (physicalB : Physical R src g body id B)
    (cover : CoversUnder (R.setting src) S1 A v) (params : ∀ r d, S1.formal? r = some d → ParameterRoot S1 d)
    {r ver : String} (formal : S1.formal? r = some d) (root : S1.rootVer r = some ver)
    (cap : contentIn (evalAll (R.setting src) v S1) d.capture = some (.ref base keys)) {o x : Owned}
    (old : contentValue (evalAll (R.setting src) v S1) ver = some o)
    (actual : captureContents B.store (.ref base keys) = some x)
    (left : (R.setting src).typed o ty = true) (right : (R.setting src).typed x ty = true)
    (word : TypedWord R src body d ty c) : IdleWord (R.setting src) body.row d ty c o x := by
  obtain ⟨k, e, lead, i, t, b, suffix, I, param, own, path⟩ := word
  have known := first.formal formal
  have saved := (first.saved r d known).trans (captured h.laws cover formal root (params r d formal) cap)
  refine ⟨k, e, lead, i, t, I, idle_of_entry (entry := A.entry) (base := base) (id := id) h I own left right
    (fun steps there _ beside => isolated_site I types first.apart saved param path steps there beside) ?_ ?_⟩
  · obtain ⟨ver', _, held, root', _, cap', agree⟩ := versions r d formal
    cases Option.some.inj (root'.symm.trans root)
    cases Option.some.inj (cap'.symm.trans cap)
    rw [old] at agree
    have agree := agree ⟨e, I.mem, I.cat, I.param⟩
    obtain ⟨shapes, words⟩ := steps_kept first physicalA known saved I
    constructor
    · intro u pre
      have ne : u ≠ e.path.below := by
        rintro rfl
        have := pre.length_le
        rw [I.below, List.length_append, List.length_singleton] at this
        omega
      have below : u <+: e.path.below := by
        rw [I.below]
        exact pre.trans (List.prefix_append _ _)
      exact shape_of_nodes (((agree e (Or.inl fun _ _ _ _ => I.mem) I.param).2 base keys rfl u below ne).trans
        (shapes u pre))
    · intro j near
      let aux : RowEntry := ⟨.reads, ⟨d.parameter, (lead.map RowStep.part ++ [j]).map RowStep.field⟩⟩
      have auxPath : aux.path.below = lead.map RowStep.part ++ [j] := by
        simp [aux, RowPath.below, List.map_map, Function.comp_def, RowStep.part]
      have at_ := (agree aux (Or.inr (Or.inr ⟨base, keys, _, j, rfl, auxPath, near⟩)) rfl).1 aux.path.below
        (base.below aux.path.below) ⟨rfl, rfl⟩
      rw [auxPath] at at_
      have at_ : o.at? (lead.map RowStep.part ++ [j]) = ownedAt A.store (base.below (lead.map RowStep.part ++ [j])) := at_
      exact at_.trans ((ownedAt_suffix A.store base _).trans (words j near))
  · rw [← entries] at saved
    obtain ⟨shapes, words⟩ := steps_kept second physicalB known saved I
    have content : ownedAt B.store base = some x := actual
    rw [entries, content] at shapes words
    exact ⟨fun u pre => shape_of_nodes (shapes u pre), words⟩

end Run

end Kernel.ReferentVersions
