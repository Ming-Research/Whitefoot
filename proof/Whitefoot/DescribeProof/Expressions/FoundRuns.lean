module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeProof.Expressions.FoundForms
public import Whitefoot.StateProof.Fits

/-!
# Runs of elements formed at a place a walk has found (part L8, #2181)

A range step forms a reference to a run of elements, whose value is an input of the
state: what the store selects at the place the row found. The act is taken where that
value is the run the selector gives there.

- `formRange_taken`: a run of the storage a root's path leads to, or a part of a run.
- `slice_taken`: a run taken of what another reference refers to.
- `lengthOf_taken`: the length of a run a reference names.

What the store selects, and that each element holds a value of its type, are the row's
to give (`selects`, `captured`). For storage the selector gives `TakesSlots`.
For a part of another run, `selectionAt_run` gives the parent and the sublist
of its elements. Their physical paths can differ from those of the version.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-! ## The length of a run -/

theorem content_of_index {memo : List (String × Option Held)} {x : String} {z : Int}
    (index : contentIndex memo x = some z) : ∃ b s, contentIn memo x = some (.owned (.int b s z)) := by
  unfold contentIndex contentValue at index
  cases here : contentIn memo x with
  | none => rw [here] at index; cases index
  | some h =>
    rw [here] at index
    cases h with
    | owned w =>
      cases w with
      | int b s y => cases index; exact ⟨b, s, rfl⟩
      | _ => cases index
    | _ => cases index

theorem offsets_count (l u : Nat) : (offsets l u).length = u - l := by
  simp [offsets]

/-- The run of an interval has as many elements as its endpoints are apart. -/
theorem selected_count {memo : List (String × Option Held)} {b : Place} {ty : σ.Ty} {mode : RangeMode}
    {lo hi : String} {parent : Option String} {r : RunBase} {es : List Place}
    (run : SelectedRun σ memo b ty (.interval mode lo hi parent) r es) :
    ∃ l u, contentIndex memo lo = some l ∧ contentIndex memo hi = some u ∧ Int.ofNat es.length = u - l := by
  cases parent with
  | none =>
    obtain ⟨l, u, lower, upper, least, order, _, rfl⟩ := run
    refine ⟨l, u, lower, upper, ?_⟩
    rw [List.length_map, offsets_count]
    show ((u.toNat - l.toNat : Nat) : Int) = u - l
    omega
  | some x =>
    obtain ⟨_, es', _, l, u, _, _, lower, upper, least, order, most, rfl⟩ := run
    refine ⟨l, u, lower, upper, ?_⟩
    have most : u ≤ (es'.length : Int) := most
    rw [List.length_take, List.length_drop]
    show ((min (u.toNat - l.toNat) (es'.length - l.toNat) : Nat) : Int) = u - l
    omega

theorem lookup_renamed {f : String → Term} {x : String} :
    ∀ (xs : List String), x ∈ xs → (xs.map fun y => (y, f y)).lookup x = some (f x)
  | y :: ys, inside => by
    rw [List.map_cons, List.lookup_cons]
    by_cases same : x = y
    · subst same
      simp
    · have other : (x == y) = false := by simpa using same
      rw [other]
      exact lookup_renamed ys ((List.mem_cons.1 inside).resolve_left same)

/-- An integer's name, as a fact reads it, has the integer's value: a literal is its
constant. -/
theorem value_termOf {st : State σ} (well : st.WellFormed = true) {v : SValuation} {x : String} {b : Nat} {s : Bool}
    {z : Int} (isVal : st.isVal (st.canon x) = true)
    (content : contentIn (evalAll σ v st) (st.canon x) = some (.owned (.int b s z))) (entry now : Store)
    (history : σ.History) :
    evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.termOf x) = some (.int z) := by
  obtain ⟨n, sv, node, kind⟩ := isVal_iff.1 isVal
  obtain ⟨mem, called⟩ := node?_mem node
  have same : st.termOf n.name = st.termOf x := by
    unfold State.termOf
    rw [wf_canon well n mem, called]
  rw [← called] at content
  rw [← same, evalVal_termOf well mem kind content entry now history]
  rfl

/-- The extent an act carries, one endpoint less the other, has the difference
of their values. -/
theorem extent_value {st : State σ} (well : st.WellFormed = true) {v : SValuation} {lo hi : String} {l u : Int}
    (isLower : st.isVal (st.canon lo) = true) (isUpper : st.isVal (st.canon hi) = true)
    (lower : contentIndex (evalAll σ v st) (st.canon lo) = some l)
    (upper : contentIndex (evalAll σ v st) (st.canon hi) = some u) (entry now : Store) (history : σ.History) :
    evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history)
      (st.canonTerm (.sub (.name hi) (.name lo))) = some (u - l) := by
  obtain ⟨_, _, lower⟩ := content_of_index lower
  obtain ⟨_, _, upper⟩ := content_of_index upper
  have term : st.canonTerm (.sub (.name hi) (.name lo)) = .sub (st.termOf hi) (st.termOf lo) := by
    have renamed : ∀ x ∈ (Term.sub (.name hi) (.name lo)).names,
        Term.substMany ((Term.sub (.name hi) (.name lo)).names.map fun x => (x, st.termOf x)) (.name x) =
          st.termOf x := by
      intro x listed
      rw [Term.substMany, lookup_renamed _ listed]
    have names : ∀ x, x = hi ∨ x = lo → x ∈ (Term.sub (.name hi) (.name lo)).names := by
      intro x either
      have reads : (Term.sub (.name hi) (.name lo)).reads = [.name hi, .name lo] := by
        simp [Term.reads, Term.norm, Term.normAt, Term.formedReads]
      unfold Term.names
      rw [List.mem_eraseDups, reads]
      rcases either with rfl | rfl <;> simp [Term.root?]
    unfold State.canonTerm
    rw [Term.substMany, renamed hi (names hi (.inl rfl)), renamed lo (names lo (.inr rfl))]
  rw [term]
  unfold evalInt
  rw [evalVal, value_termOf well isUpper upper, value_termOf well isLower lower]
  rfl

/-! ## The value of a run -/

/-- An act that forms a run is taken where the run its name has as input lies where its
one selected target says, and the name then stands for the run. -/
theorem run_formed (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {v : SValuation} {act : Act σ}
    {name len : String} {ts : List RefTarget} {ty rty : σ.Ty} {e : Term}
    (performs : st.perform act = ((st.addValue name (.ref ts) ty).addValue len (.extent name) (σ.int 64 false)).addFact
      s!"{name}:formation" [] (.rel (.cmp .eq (.name len) e)) .formation)
    (formed : act.formedIn st = true) (fresh : st.fresh name = true) (freshLen : st.fresh len = true)
    (apart : name ≠ len) (refers : σ.referent ty = some rty) {t : RefTarget}
    (chosen : ts.find? (RefTarget.selected v (evalAll σ v st)) = some t) (isRun : t.capture.isRun = true)
    {r : RunBase} {es ks : List Place} (own : v.own name = some (.range r es ks))
    (fits : t.fits σ v (evalAll σ v st) st.tyOf (.range r es ks) = true)
    (counted : σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true) :
    NewNodesTaken σ st v act ∧
      contentIn (evalAll σ v (st.perform act)) ((st.perform act).canon name) = some (.range r es ks) ∧
      (st.perform act).isVal ((st.perform act).canon name) = true := by
  have next : (st.perform act).WellFormed = true := (StateProof.ValueActs.perform_wf transfersExtend laws well formed).2
  have new := (fresh_parts fresh).1
  have newLen : (st.addValue name (.ref ts) ty).has len = false := by
    cases there : (st.addValue name (.ref ts) ty).has len with
    | false => rfl
    | true =>
      rcases addValue_has there with same | old
      · exact absurd same.symm apart
      · rw [(fresh_parts freshLen).1] at old
        cases old
  have nodes : (st.perform act).nodes =
      ⟨len, .val (.extent name), σ.int 64 false⟩ :: ⟨name, .val (.ref ts), ty⟩ :: st.nodes := by
    rw [performs, addFact_nodes, addValue_new_nodes _ _ _ _ newLen, addValue_new_nodes _ _ _ _ new]
  have self : (st.perform act).canon name = name := by
    rw [performs, addFact_canon, addValue_canon, addValue_canon, canon_unaliased (fresh_alias fresh)]
  have inRange : inTypeRange σ (.range r es ks) ty = true := by
    unfold inTypeRange
    rw [(laws.referent_plain ty rty refers).1, (laws.referent_plain ty rty refers).2]
  have typed : typedHeld σ (.range r es ks) ty = true := by
    unfold typedHeld
    rw [inRange, Bool.true_and]
    show (σ.referent ty).isSome = true
    rw [refers]
    rfl
  unfold NewNodesTaken
  generalize st.perform act = T at next nodes self ⊢
  have sub : ∀ n ∈ st.nodes, n ∈ T.nodes := fun n inside => by
    rw [nodes]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)
  have mem : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ T.nodes := by
    rw [nodes]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have memLen : (⟨len, .val (.extent name), σ.int 64 false⟩ : SNode σ) ∈ T.nodes := by
    rw [nodes]
    exact List.mem_cons_self
  have older : ∀ y ∈ (⟨name, .val (.ref ts), ty⟩ : SNode σ).reads, st.has y = true := by
    intro y inside
    have order := (wf_parts next).2.1
    rw [nodes] at order
    obtain ⟨m, mem, same⟩ := (readsOlder_cons (readsOlder_cons order).2).1 y inside
    exact has_iff.2 ⟨m, mem, same⟩
  have content : contentIn (evalAll σ v T) name = some (.range r es ks) := by
    have gives : nodeContent σ v (evalAll σ v st) st.tyOf ⟨name, .val (.ref ts), ty⟩ = some (.range r es ks) := by
      unfold nodeContent
      dsimp only
      rw [chosen]
      dsimp only
      unfold RefTarget.given
      rw [ite_eq_left isRun, own]
      dsimp only
      rw [ite_eq_left fits]
    have at_ := node_content next v mem
    rw [evalNode_val rfl, nodeContent_congr v _ (fun y inside => content_cases v well next sub (.inl (older y inside)))
      (fun y inside => tyOf_cases well next sub (.inl (older y inside))), gives] at at_
    exact at_.trans (filter_some_of inRange)
  have length : contentIn (evalAll σ v T) len = some (.owned (.int 64 false (Int.ofNat es.length))) := by
    have gives : nodeContent σ v (evalAll σ v T) T.tyOf ⟨len, .val (.extent name), σ.int 64 false⟩ =
        some (.owned (.int 64 false (Int.ofNat es.length))) := by
      unfold nodeContent
      dsimp only
      rw [content]
      rfl
    have at_ := node_content next v memLen
    rw [evalNode_val rfl, gives] at at_
    exact at_.trans (filter_some_of (inTypeRange_of_typed laws counted))
  refine ⟨fun n inside unseen => ?_, by rw [self]; exact content, by
    rw [self]; exact isVal_of_node (wf_parts next).1 mem rfl⟩
  rw [nodes] at inside
  rcases List.mem_cons.1 inside with rfl | inside
  · rw [length]
    refine ⟨rfl, fun h' eq => ?_⟩
    cases eq
    exact typedHeld_of_typed laws counted
  · rcases List.mem_cons.1 inside with rfl | old
    · rw [content]
      refine ⟨rfl, fun h' eq => ?_⟩
      cases eq
      exact typed
    · rw [has_of_mem old] at unseen
      cases unseen

/-! ## A run of storage below a root -/

/-- A run formed below a root is taken where the root's path leads to the storage its
selector applies to and the run its name has as input is what the selector gives there. -/
theorem formRange_taken (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {name len root lo hi : String} {path : SPath} {ty : σ.Ty}
    {mode : RangeMode} {parent : Option String}
    (formed : (Act.formRange name len root path ty (.interval mode lo hi parent) (.sub (.name hi) (.name lo)) :
      Act σ).formedIn st = true) {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc) {target base el : σ.Ty}
    (refers : σ.referent ty = some target) (elements : σ.element target = some el)
    (type : st.versionType root path = some base) (element : σ.element base = some el)
    (holds : parent = none → ∃ w, σ.typed w base = true) {p b : Place} {source : Held} (at_ : a.place root = some p)
    (from_ : rootSource st a root = some source)
    (leads : ∀ ver, st.rootVer root = some ver →
      runBase σ st v a ver p source (path.canonical st.canon) = some b) {r : RunBase} {es ks : List Place}
    (selects : selectionAt tc a.store b base (contentIn (evalAll σ v st))
      (.interval mode (st.canon lo) (st.canon hi) (parent.map st.canon)) source.selectors = some (.range r es ks))
    (captured : captureTyped σ target (some mode) a.store b (.range r es ks) = true)
    (parentValid : ∀ x, parent = some x → validReferenceSource st a (evalAll σ v st) (st.canon x) true = true)
    (within : parent = none →
      leadsAlike σ st v a root path = true ∧ runInVersion σ st v a root (some (.range r es ks)) = true)
    (counted : σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true)
    (own : v.own name = some (.range r es ks)) (indexed : PathCounted σ st v path) :
    ActTaken σ st v a a (.formRange name len root path ty (.interval mode lo hi parent) (.sub (.name hi) (.name lo))) ∧
      contentIn (evalAll σ v (st.perform
          (.formRange name len root path ty (.interval mode lo hi parent) (.sub (.name hi) (.name lo)))))
        ((st.perform (.formRange name len root path ty (.interval mode lo hi parent)
          (.sub (.name hi) (.name lo)))).canon name) = some (.range r es ks) ∧
      (st.perform (.formRange name len root path ty (.interval mode lo hi parent) (.sub (.name hi) (.name lo)))).isVal
        ((st.perform (.formRange name len root path ty (.interval mode lo hi parent)
          (.sub (.name hi) (.name lo)))).canon name) = true := by
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨⟨fresh, freshLen⟩, apart⟩, range⟩, operands⟩, _⟩, _, ends⟩ := formed'
  obtain ⟨ver, t0, atVer, typeVer, pathType⟩ := versionType_spec type
  have here : ((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)) = some base := by
    rw [typeVer, Option.bind_some, pathTy_canonical]
    exact pathType
  have run : ∃ r' es' ks', (Held.range r es ks) = .range r' es' ks' ∧
      SelectedRun σ (evalAll σ v st) b base (.interval mode (st.canon lo) (st.canon hi) (parent.map st.canon)) r' es' :=
    selectionAt_run laws cells (fun h => holds (Option.map_eq_none_iff.mp h)) selects
  obtain ⟨_, _, _, same, run⟩ := run
  cases same
  obtain ⟨l, u, lower, upper, count⟩ := selected_count run
  have endpoints : st.isVal (st.canon lo) = true ∧ st.isVal (st.canon hi) = true := by
    have each := List.all_eq_true.1 operands
    constructor
    · exact each lo (by simp [Capture.operands, Capture.positions])
    · exact each hi (by simp [Capture.operands, Capture.positions])
  have extent := extent_value well endpoints.1 endpoints.2 lower upper a.entry a.store a.history
  -- The element types of the storage and of what the new reference refers to agree.
  obtain ⟨cell, inCells, sameEl⟩ : ∃ cell, tc.elem base = some cell ∧ σ.sameTy cell el = true := by
    unfold State.referenceRange at range
    rw [Bool.and_eq_true, cells, type, refers] at range
    simp only [Option.any_some, Option.bind_some, elements] at range
    obtain ⟨cell, stored, same⟩ := (Option.any_eq_true _ _).1 range.2
    split at stored
    · cases stored
    · exact ⟨cell, stored, same⟩
  have valid : (parent.map st.canon).all (fun x => validReferenceSource st a (evalAll σ v st) x true) = true := by
    cases parent with
    | none => rfl
    | some x => exact parentValid x rfl
  have ranged : rangeAt σ st v a name root path ty (.interval mode lo hi parent)
      (st.canonTerm (.sub (.name hi) (.name lo))) = true := by
    have based := leads ver atVer
    unfold rangeAt
    dsimp only [Id.run, pure, bind]
    simp only [cells, refers, elements, atVer, here, inCells, at_, Capture.canonical, Capture.parent?, Capture.mode?, valid,
      from_, based, selects, derefStep, own, sameEl, captured, extent, count, sameHeld, Held.same, Bool.not_true,
      Bool.false_eq_true, ite_false, Bool.and_true, beq_self_eq_true]
  obtain ⟨g, own', fits⟩ := rangeAt_fits (selector := .interval mode lo hi parent) laws covers atVer (fun none_ => by
      cases parent with
      | none => exact ends
      | some x => cases none_) (fun none_ bt type' => by
      rw [here] at type'
      cases type'
      exact holds none_) (fun none_ => (within none_).1) ranged
  rw [own] at own'
  cases own'
  obtain ⟨nodes, content, isVal⟩ := run_formed laws well (e := st.canonTerm (.sub (.name hi) (.name lo)))
    (ts := [⟨[], root, ver, path.canonical st.canon, (Capture.interval mode lo hi parent).canonical st.canon,
      st.projectionOf root, none, false, false, (st.formal? root).isNone⟩]) (by
      show st.formRange name len root path ty _ _ = _
      unfold State.formRange
      rw [atVer]) formed fresh freshLen (bne_iff_ne.1 apart) refers (List.find?_cons_of_pos rfl) rfl own fits counted
  refine ⟨⟨rfl, nodes, ranged, fun noRun => ?_, indexed⟩, content, isVal⟩
  refine ⟨⟨base, el, r, es, ks, type, element, ?_, own, ?_⟩, ?_⟩
  rotate_right
  · cases parent with
    | some x =>
      obtain ⟨parentBase, es', ks', _, _, held, _⟩ := run
      exact (noRun (st.canon x) parentBase es' ks' rfl held).elim
    | none =>
      rw [own]
      exact within rfl
  · rw [Option.bind_some, refers, Option.bind_some]
    exact elements
  · cases parent with
    | some x =>
      obtain ⟨parentBase, es', ks', _, _, held, _⟩ := run
      exact (noRun (st.canon x) parentBase es' ks' rfl held).elim
    | none =>
      intro e inside
      obtain ⟨b', es', select, rfl, rfl⟩ : ∃ b' es', selectorPlaces tc a.store b base (contentIn (evalAll σ v st))
          (.interval mode (st.canon lo) (st.canon hi) none) = some (.elems b' es') ∧ b' = r ∧ es' = es := by
        have selects' := selects
        unfold selectionAt at selects'
        split at selects'
        · next picks =>
          cases selects'
          exact ⟨_, _, picks, rfl, rfl⟩
        · cases selects'
      obtain ⟨_, kind, _, _, _, _, _, _, rfl, rfl⟩ := interval_run laws cells select
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 inside
      refine ⟨j, ?_⟩
      unfold RelSetting.slotPath
      rw [show σ.slotsPath base = [Layout.slots] from (laws.run_slots tc base cells).1 (.inl kind) (holds rfl)]
      rfl

/-! ## A run of what a reference refers to -/

/-- A run taken of what another reference refers to is taken where the run its name has
as input is what the endpoints select there: among the elements of a run, or among those
of the one place, a value whose elements the new reference's are. -/
theorem slice_taken (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} {name len ref lo hi : String} {ty : σ.Ty} {mode : RangeMode}
    (formed : (Act.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) : Act σ).formedIn st = true)
    {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc) {target : σ.Ty} (refers : σ.referent ty = some target)
    {t : RefTarget} (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (valid : referenceValid st a v ref = true) {r : RunBase} {es ks : List Place}
    (selects : runPartOf tc a.store ((st.tyOf (st.canon ref)).bind σ.referent) mode (contentIn (evalAll σ v st))
      (st.canon ref) (st.canon lo) (st.canon hi) = some (.range r es ks))
    (captured : captureTyped σ target (some mode) a.store r (.range r es ks) = true)
    (place : ∀ p ps, contentIn (evalAll σ v st) (st.canon ref) = some (.ref p ps) → ∃ base el,
      (st.tyOf (st.canon ref)).bind σ.referent = some base ∧ σ.element base = some el ∧ σ.element target = some el ∧
        ∃ w, σ.typed w base = true)
    (within : ∀ p ps, contentIn (evalAll σ v st) (st.canon ref) = some (.ref p ps) →
      runInVersion σ st v a t.root (some (.range r es ks)) = true)
    (counted : σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true)
    (own : v.own name = some (.range r es ks)) :
    ActTaken σ st v a a (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))) ∧
      contentIn (evalAll σ v (st.perform (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)))))
        ((st.perform (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)))).canon name) =
          some (.range r es ks) ∧
      (st.perform (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)))).isVal
        ((st.perform (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)))).canon name) = true := by
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, freshLen⟩, apart⟩, _⟩, endpoints⟩, _⟩, _⟩, _⟩, each⟩ := formed'
  have mem : t ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (one.symm ▸ List.mem_singleton.2 rfl : t ∈ _)).1
  obtain ⟨ver, atVer⟩ := Option.isSome_iff_exists.1 (each t mem).2
  obtain ⟨_, _, _, l, u, same, lower, upper, least, order, parts⟩ := runPartOf_parts laws cells selects
  cases same
  have count : Int.ofNat es.length = u - l := by
    rcases parts with ⟨_, es', _, _, most, rfl⟩ | ⟨_, _, rfl⟩
    · have most : u ≤ (es'.length : Int) := most
      rw [List.length_take, List.length_drop]
      show ((min (u.toNat - l.toNat) (es'.length - l.toNat) : Nat) : Int) = u - l
      omega
    · rw [List.length_map, offsets_count]
      show ((u.toNat - l.toNat : Nat) : Int) = u - l
      omega
  have extent := extent_value well (endpoints lo (by simp)) (endpoints hi (by simp)) lower upper a.entry a.store a.history
  have sliced : sliceAt σ st v a name ref mode lo hi ty (st.canonTerm (.sub (.name hi) (.name lo))) = true := by
    unfold sliceAt
    dsimp only
    rw [cells, Option.bind_some, selects, refers]
    dsimp only
    rw [valid, captured, own, extent, count]
    simp [sameHeld, Held.same]
  obtain ⟨g, own', fits⟩ := sliceAt_fits laws sliced
  rw [own] at own'
  cases own'
  obtain ⟨nodes, content, isVal⟩ := run_formed laws well (e := st.canonTerm (.sub (.name hi) (.name lo)))
    (ts := (st.targetsOf st.nodes.length ref).filterMap (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi)))
    (t := { t with ver, capture := .interval mode (st.canon lo) (st.canon hi) (some (st.canon ref)),
                    projection := st.projectionOf t.root })
    rfl formed fresh freshLen (bne_iff_ne.1 apart) refers (found_part (fun x y made => by
      unfold State.sliceTarget at made
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
      rfl) (by
      unfold State.sliceTarget
      rw [atVer, Option.map_some]) _ one) rfl own (fits _ mode rfl) counted
  refine ⟨⟨rfl, nodes, sliced, fun single => ?_⟩, content, isVal⟩
  rcases parts with ⟨_, es', whole, _⟩ | ⟨whole, _, spread⟩
  · exact absurd whole (single _ _ _)
  · obtain ⟨base, el, based, element, elements, holds⟩ := place _ _ whole
    refine ⟨⟨base, el, r, es, ks, based, element, ?_, own, fun e inside => ?_⟩, fun t' one' => ?_⟩
    rotate_right
    · obtain rfl : t = t' := (List.cons.inj (one.symm.trans one')).1
      rw [own]
      exact within _ _ whole
    · rw [Option.bind_some, refers, Option.bind_some]
      exact elements
    · have kind : tc.rangeKind base ≠ none := by
        unfold runPartOf at selects
        rw [whole, based] at selects
        simp only [Option.bind_eq_bind, Option.bind_some] at selects
        split at selects
        · next formed =>
          unfold selectionAt at formed
          split at formed
          · next picks => exact (interval_run laws cells picks).2.1
          · cases formed
        · cases selects
      rw [spread] at inside
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 inside
      refine ⟨j, ?_⟩
      unfold RelSetting.slotPath
      rw [show σ.slotsPath base = [Layout.slots] from (laws.run_slots tc base cells).1 (.inl kind) holds]
      rfl

/-! ## The length of a run a reference names -/

/-- The length of a run is taken where the reference value holds one, and its name then
stands for the number of the elements. -/
theorem lengthOf_taken (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} {name ref : String} (formed : (Act.lengthOf name ref : Act σ).formedIn st = true)
    (valid : referenceValid st a v ref = true) {r : RunBase} {es ks : List Place}
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range r es ks))
    (counted : σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true) :
    ActTaken σ st v a a (.lengthOf name ref) ∧
      contentIn (evalAll σ v (st.perform (.lengthOf name ref))) ((st.perform (.lengthOf name ref)).canon name) =
        some (.owned (.int 64 false (Int.ofNat es.length))) ∧
      (st.perform (.lengthOf name ref)).isVal ((st.perform (.lengthOf name ref)).canon name) = true := by
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨fresh, _⟩, _⟩, _⟩, _⟩ := formed'
  have new := (fresh_parts fresh).1
  have next : (st.addSame name (.extent (st.canon ref)) (σ.int 64 false)).WellFormed = true :=
    (StateProof.ValueActs.perform_wf transfersExtend laws well formed).2
  obtain ⟨spec, made⟩ := addSame_spec laws (wf_canon well) new (fresh_alias fresh) (fresh_ne_entry fresh)
    (.extent (st.canon ref)) (σ.int 64 false)
  have listed : ∀ k ∈ (st.addSame name (.extent (st.canon ref)) (σ.int 64 false)).nodes, k ∈ st.nodes ∨
      k = ⟨name, .val (.extent (st.canon ref)), σ.int 64 false⟩ := by
    intro k inside
    unfold State.addSame at inside
    split at inside
    · rw [aliased_nodes] at inside
      exact .inl inside
    · rw [addValue_new_nodes _ _ _ _ new] at inside
      rcases List.mem_cons.1 inside with same | old
      · exact .inr same
      · exact .inl old
  have performs : st.perform (.lengthOf name ref) = st.addSame name (.extent (st.canon ref)) (σ.int 64 false) := rfl
  have whole : contentIn (evalAll σ v (st.addSame name (.extent (st.canon ref)) (σ.int 64 false))) (st.canon ref) =
      some (.range r es ks) := by
    obtain ⟨k, inside, called⟩ := node_of_content held
    have same := content_sub v well next spec.sub k inside
    rw [called] at same
    exact same.trans held
  have shown : ∀ k, (⟨k, .val (.extent (st.canon ref)), σ.int 64 false⟩ : SNode σ) ∈
      (st.addSame name (.extent (st.canon ref)) (σ.int 64 false)).nodes →
      contentIn (evalAll σ v (st.addSame name (.extent (st.canon ref)) (σ.int 64 false))) k =
        some (.owned (.int 64 false (Int.ofNat es.length))) := by
    intro k inside
    have at_ := node_content next v inside
    rw [evalNode_val rfl] at at_
    unfold nodeContent at at_
    dsimp only at at_
    rw [whole] at at_
    exact at_.trans (filter_some_of (inTypeRange_of_typed laws counted))
  have content := shown _ made
  refine ⟨⟨rfl, fun n inside unseen => ?_, valid, ?_⟩, content, isVal_of_node (wf_parts next).1 made rfl⟩
  · rw [performs] at inside ⊢
    rcases listed n inside with old | rfl
    · rw [has_of_mem old] at unseen
      cases unseen
    · dsimp only
      rw [shown name inside]
      refine ⟨rfl, fun h eq => ?_⟩
      cases eq
      exact typedHeld_of_typed laws counted
  · show (contentIn (evalAll σ v (st.addSame name (.extent (st.canon ref)) (σ.int 64 false)))
      ((st.addSame name (.extent (st.canon ref)) (σ.int 64 false)).canon name)).isSome = true
    rw [content]
    rfl

end FormsProof

end Kernel
