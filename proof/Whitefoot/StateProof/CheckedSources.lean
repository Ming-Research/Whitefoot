module

public import Whitefoot.StateProof.CheckedOperands
public import Whitefoot.StateProof.ValuesFor
public import Whitefoot.StateProof.CallReads

/-!
# The physical source of a mapped contract measure

Both the point and the return map know a selected target in the original
state. Follow that selection into the state preparing the occurrence,
but use the version map specific to the requested store.
-/

@[expose] public section


namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {st b s : State σ} {v w : SValuation} {entry store : Store}
  {S : Bool → Store} {versions : String → Option String} {whole : Bool}
  {ref original : String} {q : Place} {ks : List Place} {ty : σ.Ty}

/-- The version and the physical path refer to the same root and store.
The path may start at a projection. -/
structure Chosen (s : State σ) (w : SValuation) (entry store : Store)
    (versions : String → Option String) (whole : Bool) (ref : String)
    (q : Place) (ks : List Place) (ty : σ.Ty) (tg : RefTarget) (p : Place) (base : σ.Ty) : Prop where
  place : w.place tg.root = some p
  operands : ∀ y ∈ tg.path.subscripts ++ tg.operands, s.has y = true
  reference : contentIn (evalAll σ w s) (s.canon ref) = some (.ref q ks)
  refTy : (s.tyOf (s.canon ref)).bind σ.referent = some ty
  projected : ∀ c, s.projectionOf tg.root = some c → (s.tyOf c).bind σ.referent = some base
  one : (s.targetsOf s.nodes.length ref).filter (RefTarget.selected w (evalAll σ w s)) = [tg]
  source : SourceAt (evalAll σ w s) s.tyOf store (s.projectionOf tg.root) p base ty tg (.ref q ks)
  version : ∀ ver, versions tg.root = some ver →
    VersionOf s (evalAll σ w s) entry store tg.root ver p whole ∧ s.tyOf ver = some base

theorem choose (C : Around st b s v w entry S)
    (targets : s.targetsOf s.nodes.length ref = st.targetsOf st.nodes.length original)
    (reference : contentIn (evalAll σ w s) (s.canon ref) = some (.ref q ks))
    (refTy : (s.tyOf (s.canon ref)).bind σ.referent = some ty)
    (selected : SelectedSource σ st v store original (.ref q ks) ty)
    (version : ∀ root ver0 p base, v.place root = some p → st.rootVer root = some ver0 →
      st.tyOf ver0 = some base → ∀ ver, versions root = some ver →
        VersionOf s (evalAll σ w s) entry store root ver p whole ∧ s.tyOf ver = some base) :
    ∃ tg p base, Chosen s w entry store versions whole ref q ks ty tg p base := by
  obtain ⟨tg, one, physical⟩ := selected
  have member : tg ∈ st.targetsOf st.nodes.length original := by
    have mem : tg ∈ (st.targetsOf st.nodes.length original).filter
        (RefTarget.selected v (evalAll σ v st)) := by rw [one]; exact List.mem_cons_self
    exact (List.mem_filter.1 mem).1
  obtain ⟨p, ver, base, place, current, decl, source⟩ := C.source member physical
  have projected : ∀ c, s.projectionOf tg.root = some c → (s.tyOf c).bind σ.referent = some base := by
    intro c projection
    rw [C.projectionOf] at projection
    obtain ⟨has, refers⟩ := C.base _ _ _ _ current decl projection
    rw [C.tyOf C.grow (Grow.refl s) has]
    exact refers
  refine ⟨tg, p, base, by rw [C.place]; exact place,
    fun y hy => C.has C.grow (C.path_has member y hy), reference, refTy, projected, ?_, source, version _ _ _ _ place current decl⟩
  rw [targets]
  refine Eq.trans ?_ one
  exact List.filter_congr (fun _ h => C.selected h)

/-- At a point, an entry occurrence reads the saved entry version.
Reading a renamed argument does not alter the target list. -/
theorem point_choice {a : ArrivalAt σ} {ev : String → Option String} {time : Bool}
    (C : PointReads.AroundPoint st s v a)
    (roots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement s (evalAll σ v s) a.entry a.store r ver p)
    (saved : PointReads.EntryVers st ev)
    (targets : s.targetsOf s.nodes.length ref = st.targetsOf st.nodes.length original)
    (reference : contentIn (evalAll σ v s) (s.canon ref) = some (.ref q ks))
    (refTy : (s.tyOf (s.canon ref)).bind σ.referent = some ty)
    (selected : SelectedSource σ st v (PointReads.legStore a time) original (.ref q ks) ty) :
    ∃ tg p base, Chosen s v a.entry (PointReads.legStore a time) (if time then ev else s.rootVer)
      time ref q ks ty tg p base := by
  refine choose C targets reference refTy selected ?_
  intro root ver0 p base place current decl ver hv
  apply PointReads.point_version (b := time) C roots place current decl
  cases time with
  | true =>
    obtain ⟨name, valid, same⟩ := saved root ver hv
    exact ⟨name, valid, same ver0 current⟩
  | false =>
    change s.rootVer root = some ver at hv
    rw [State.rootVer, C.grow.kept.roots] at hv
    exact Option.some.inj (hv.symm.trans current)

/-- The existence of a mapped leg excludes the no-target branch of
valuesFor. Recover the source from the original frame, then follow it
through the renamed argument and any earlier private operands. -/
theorem mapped_point_choice {a : ArrivalAt σ} {ev : String → Option String} {time : Bool}
    {t : State σ} {rs : List (RootEntry σ.toRelSetting)} {us : List ReadUse} {u : ReadUse}
    {m : ReadMap} {actual : String} {e : RootEntry σ.toRelSetting}
    (C : PointReads.AroundPoint st s v a)
    (roots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement s (evalAll σ v s) a.entry a.store r ver p)
    (saved : PointReads.EntryVers st ev) (well : t.WellFormed = true) (more : Grow t s)
    (sources : CountedSources σ st v (PointReads.overRoots a rs) us)
    (use : u ∈ us) (moment : u.selection = some time)
    (name : PointValues.NameValue st t v a rs m u.root ref) (mapped : u.mapped m = some actual)
    (lookup : (PointReads.overRoots a rs).lookup u.root = some e)
    (shape : e.held = .ref q ks) (refers : σ.referent e.ty = some ty) :
    ∃ tg p base, Chosen s v a.entry (PointReads.legStore a time) (if time then ev else s.rootVer)
      time ref q ks ty tg p base := by
  obtain ⟨r, ver, root, version, present, targets, absent⟩ := name.route
  have reads : st.readsTarget ver = true := by
    cases status : st.readsTarget ver with
    | true => rfl
    | false =>
      obtain ⟨cur, old⟩ := absent status
      obtain ⟨_, leg, _⟩ := mapped_selection moment mapped
      rw [cur, old, ite_self] at leg
      contradiction
  obtain ⟨e', ty', found, referent, selected⟩ := (sources.2 u use).2 time moment r ver root version reads
  rw [lookup] at found
  cases found
  rw [refers] at referent
  cases referent
  rw [shape] at selected
  obtain ⟨_, _, e0, _, _, _, found0, _, _, _, lookup0, sameHeld, sameTy, e1, lookup1, decl, content⟩ :=
    name.value
  rw [lookup] at found0
  cases found0
  rw [lookup0] at lookup1
  cases lookup1
  have fixed := canon_of_has C.wf' (more.has present)
  refine point_choice C roots saved ((PointReads.named_targets well C.wf' more present).trans targets) ?_ ?_ selected
  · rw [fixed]
    obtain ⟨node, mem, rfl⟩ := node_of_has present
    rw [content_sub v well C.wf' more.mem node mem, content, sameHeld, shape]
  · rw [fixed, more.tyOf C.wf' present, decl, sameTy, Option.bind_some, refers]

/-- At return, entry refers to the state immediately before the call.
The exit version is the one installed by the call's writes. -/
theorem return_choice {time : Bool}
    (C : Around st b s v w entry S) (valid : st.readsVal ref = true)
    (reference : contentIn (evalAll σ w s) (s.canon ref) = some (.ref q ks))
    (refTy : (s.tyOf (s.canon ref)).bind σ.referent = some ty)
    (selected : SelectedSource σ st v (S time) ref (.ref q ks) ty) :
    ∃ tg p base, Chosen s w entry (S time) (if time then st.rootVer else s.rootVer)
      false ref q ks ty tg p base := by
  refine choose C (C.targets C.grow (Grow.refl _) valid) reference refTy selected ?_
  intro root ver0 p base place current decl ver hv
  apply CallReads.call_version (a := time) C place current decl
  cases time with
  | true => exact hv
  | false =>
    change s.rootVer root = some ver at hv
    rw [State.rootVer, C.grow.kept.roots] at hv
    exact hv

/-- The return map starts with empty legs. A supplied parameter
therefore has a recorded target, and only the requested leg needs a
source. The entry version is the one from before callValued. -/
theorem mapped_return_choice {time : Bool} {actual : String} {u : ReadUse}
    {info : CallInfo σ} {t : State σ} {f : RelFrame σ.toRelSetting} {uses : List ReadUse}
    (C : Around st b s v w entry S)
    (site : State.madeByTransfer (info.site ++ " ") = false)
    (distinct : ((CallReads.callRefs st info).map (·.1)).Nodup)
    (member : (u.root, ref) ∈ CallReads.callRefs st info)
    (facts : CallReads.RefFacts st v f S uses u.root ref (.ref q ks) ty)
    (prior : Grow b t)
    (later : Grow ((CallReads.callRefs st info).foldl (CallReads.refStep st info)
      (t, CallReads.startMap st info)).1 s)
    (used : u ∈ uses) (moment : u.selection = some time)
    (mapped : u.mapped ((CallReads.callRefs st info).foldl (CallReads.refStep st info)
      (t, CallReads.startMap st info)).2 = some actual) :
    ∃ tg p base, Chosen s w entry (S time) (if time then st.rootVer else s.rootVer)
      false ref q ks ty tg p base := by
  have reads : st.readsTarget ref = true := by
    cases status : st.readsTarget ref with
    | true => rfl
    | false =>
      obtain ⟨cur, old⟩ := CallReads.refs_no_target C site facts.val status
        (CallReads.callRefs st info) t (CallReads.startMap st info) distinct member prior later
      obtain ⟨_, leg, _⟩ := mapped_selection moment mapped
      rw [cur, old] at leg
      cases time <;> cases leg
  rcases facts.leg time with idle | ⟨⟨_, _, _, run⟩, _⟩ | ⟨_, _, _, _, selected⟩
  · have asked : u ∈ reqs uses u.root time := mem_reqs.2 ⟨used, rfl, moment⟩
    rw [idle] at asked
    exact False.elim (List.not_mem_nil asked)
  · cases run
  · refine return_choice C facts.val ?_ ?_ (selected reads)
    · rw [C.canon C.grow (named_of_readsVal facts.val), C.content _ (has_of_isVal facts.val)]
      exact facts.held
    · rw [C.canon C.grow (named_of_readsVal facts.val),
        C.tyOf C.grow (Grow.refl s) (has_of_isVal facts.val)]
      exact facts.type

/-- A name used as a position at return has actual content. For a
selection use only its requested leg. A whole argument instead reads
the node that supplied the parameter, even after the call writes. -/
theorem return_mapped_content {info : CallInfo σ} {m : ReadMap} {uses : List ReadUse}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {before after : Store} {history : σ.History} {W : Owned}
    (well : st.WellFormed = true) (later : s.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ s.nodes) (keep : KeepsInputs st v w)
    (formed : CallReads.Formed info st) (args : ReturnArgs σ st info v params)
    (res : ResultEntry σ info result) (value : Holds1 s w info.result W info.resultTy)
    (names : m.name = (CallReads.startMap st info).name) (requests : m.requests = some uses)
    {u : ReadUse} (used : u ∈ uses) {y : String} (mapped : u.mapped m = some y)
    (available : u.available σ (returnFrame σ params result before after history) ∨
      u.CountAvailable σ (returnFrame σ params result before after history))
    {valid : σ.History} (agrees : u.Agrees σ m { returnFrame σ params result before after history with history := valid }
      (frameOf σ s (evalAll σ w s) entry after history))
    (selected : ∀ time, u.selection = some time → ∀ e ty,
      (returnFrame σ params result before after history).lookup u.root = some e →
      σ.referent e.ty = some ty → (∀ x, e.held ≠ .owned x) →
      Mapped s w (fun b => if b then before else after) m u.root e.held ty (fun _ _ => False)) :
    MappedContent σ s w (frameOf σ s (evalAll σ w s) entry after history) y := by
  have held : ∀ z U T, Holds1 s w z U T →
      MappedContent σ s w (frameOf σ s (evalAll σ w s) entry after history) z := by
    intro z U T h
    obtain ⟨e, lookup, content, typed⟩ := holds1_lookup later h entry after history
    refine ⟨e, lookup, ?_, ?_⟩
    · rw [typed]; exact Holds1.tyOf later h
    · rw [content]; exact h.content
  cases time : u.selection with
  | some b =>
    obtain ⟨e, T, lookup, referent, shape⟩ : ∃ e T,
        (returnFrame σ params result before after history).lookup u.root = some e ∧
        σ.referent e.ty = some T ∧ ∀ x, e.held ≠ .owned x := by
      rcases available with available | ⟨_, e, T, _, _, _, _, _, lookup, referent, _, _, run, _⟩
      · obtain ⟨e, T, _, lookup, _, referent, _, shape, _⟩ := available_selection time available
        refine ⟨e, T, lookup, referent, fun x hx => ?_⟩
        rw [hx] at shape
        exact shape
      · exact ⟨e, T, lookup, referent, fun x hx => by cases run.symm.trans hx⟩
    have leg := selected b time e T lookup referent shape
    obtain ⟨U, T', h⟩ := PointReads.mapped_holds requests used time mapped leg
    exact held y U T' h
  | none =>
    unfold ReadUse.Agrees at agrees
    rw [time, mapped] at agrees
    obtain ⟨e, _, lookup, _⟩ := agrees
    change (returnFrame σ params result before after history).lookup u.root = some e at lookup
    have key : (CallReads.callNames st info).lookup u.root = some y := by
      unfold ReadUse.mapped at mapped
      rw [time] at mapped
      change m.name u.root = some y at mapped
      rw [names] at mapped
      exact mapped
    unfold CallReads.callNames at key
    rw [List.lookup_cons] at key
    cases isResult : u.root == info.contract.result with
    | true =>
      rw [isResult] at key
      rw [← Option.some.inj key]
      exact held _ _ _ value
    | false =>
      have member : e ∈ result :: params := List.mem_of_find?_eq_some lookup
      have root : e.name = u.root := by simpa using List.find?_some lookup
      rcases List.mem_cons.1 member with eq | param
      · rw [eq, res.1] at root
        rw [root, beq_self_eq_true] at isResult
        contradiction
      rw [isResult] at key
      have arg : ((info.values ++ info.refs).map fun (p, x) => (p, st.canon x)).lookup u.root = some y := key
      obtain ⟨x, passed, _⟩ := CallReads.passed_of formed args param
      rw [CallReads.lookup_map_snd, ← root, passed.arg, Option.map_some] at arg
      obtain ⟨n, mem, name, sv, kind⟩ := isVal_mem (show st.isVal (st.canon x) = true from passed.val)
      have content : contentIn (evalAll σ w s) n.name = some e.held := by
        rw [content_sub w well later sub n mem, ← keep n mem, name]
        exact passed.held
      rw [← Option.some.inj arg, ← name]
      obtain ⟨_, _, _, _, actual⟩ := PointValues.mapped_value later (sub n mem) kind content entry after history
      exact actual

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting}

/-- The checked name has the actual part's type whenever the numerical
read succeeds. For an unprojected input this holds unconditionally. -/
def Realized (t : State σ) (v : SValuation) (f : RelFrame σ.toRelSetting) (b : Binding) : Prop :=
  Faithful f b ∧
  ((∃ x, b.base = .name x) ∨ (evalVal σ.toRelSetting f (.measure b.base b.label)).isSome = true →
    ∃ W ty, Holds1 t v b.checked W ty ∧ σ.typed W ty = true)

/-- A successful check witnesses the selected operand's existence,
even when the version has different contents outside the measure. -/
theorem realized_list {t : State σ} {v : SValuation} {f : RelFrame σ.toRelSetting}
    {bs : List Binding} (well : t.WellFormed = true) (ok : ∀ b ∈ bs, Realized t v f b) :
    Agrees f bs ∧ ∀ x ∈ suppliedNames t bs, ∃ W, contentValue (evalAll σ v t) x = some W := by
  refine ⟨fun b hb => (ok b hb).1, ?_⟩
  intro x hx
  obtain ⟨b, hb, found⟩ := List.mem_flatMap.1 hx
  cases h : b.base <;> rw [h] at found <;> try exact False.elim (List.not_mem_nil found)
  obtain ⟨W, _, held, _⟩ := (ok b hb).2 (.inl ⟨_, h⟩)
  rcases List.mem_cons.1 found with rfl | rest
  · exact ⟨W, contentValue_of held.content⟩
  rw [List.mem_singleton.1 rest]
  rcases scalarBase_cases t b.checked b.label with same | ⟨_, _, node, _⟩
  · rw [same]
    exact ⟨W, contentValue_of held.content⟩
  · obtain ⟨_, u, _, _, _, _, value, _⟩ := checkedMeasure_agrees well (v := v) node held.content
    exact ⟨u, value⟩

/-- Agreement in the supplied frame includes the case of an undefined
field. In that case a successful check would contradict the original
read, without needing any facts about inactive routes. -/
theorem Chosen.agrees (laws : StateLaws σ) {st s t : State σ} {v : SValuation}
    {entry now store : Store} {history : σ.History} {versions : String → Option String}
    {whole : Bool} {ref actual : String} {b : Binding} {suffix : SPath}
    {target : RefTarget} {p q : Place} {ks : List Place} {W : Owned} {src base ty : σ.Ty}
    (choice : Chosen st v entry store versions whole ref q ks base target p src)
    (well : st.WellFormed = true) (later : t.WellFormed = true) (more : Grow s t)
    (made : st.checkedBase versions ref actual suffix b.label = some (s, b.checked))
    (found : pathFrom actual b.base = some suffix)
    (named : st.isVal actual = true) (indices : suffix.subscripts.all st.isVal = true)
    (positions : ∀ i ∈ suffix.subscripts,
      MappedContent σ t v (frameOf σ t (evalAll σ v t) entry now history) i)
    (typeOf : st.tyOf actual = some base)
    (partType : pathTy σ base (suffix.canonical st.canon) = some ty)
    (absent : defaultHeld σ ty = none)
    (held : Holds1 t v actual W base) (typed : σ.typed W base = true)
    (chooses : v.choosesIn st) (stored : ownedAt store q = some W) :
    Realized t v (frameOf σ t (evalAll σ v t) entry now history) b := by
  suffices core : (evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
          (.measure (.name b.checked) b.label) =
        evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history) (.measure b.base b.label) ∧
      ((evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
          (.measure b.base b.label)).isSome = true →
        Kernel.typeOf σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history).tyOf
            (.measure (.name b.checked) b.label) =
          Kernel.typeOf σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history).tyOf (.measure b.base b.label))) ∧
      ((∃ x, b.base = .name x) ∨ (evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
          (.measure b.base b.label)).isSome = true →
        ∃ W ty, Holds1 t v b.checked W ty ∧ σ.typed W ty = true) from
    ⟨⟨core.1.1, core.1.2, pathFrom_normal _ _ found⟩, core.2⟩
  cases original : evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.measure b.base b.label) with
  | none =>
    refine ⟨⟨?_, fun h => by cases h⟩, ?_⟩
    · cases done : evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
          (.measure (.name b.checked) b.label) with
      | none => rfl
      | some z =>
        have someValue := checked_original laws made found well later more named indices typeOf partType absent done
        rw [original] at someValue
        contradiction
    · rintro (⟨x, hx⟩ | impossible)
      · rw [hx, pathFrom] at found
        split at found
        · next same =>
          cases found
          rw [hx, ← eq_of_beq same, held_number later held] at original
          obtain ⟨_, _, base', ty', sv, _, _, source, a, p, _⟩ := checkedBase_spec laws made
          have sameBase := Option.some.inj (a.symm.trans typeOf)
          subst base'
          have sameTy : base = ty' := Option.some.inj (show some base = some ty' from p)
          subst ty'
          obtain ⟨z, hz, _⟩ := laws.measure_present _ _ _ typed (measureSource_declared source)
          rw [hz] at original
          contradiction
        · contradiction
      · contradiction
  | some z =>
    obtain ⟨u, actualPart, fits, number, partOf⟩ := selected_occurrence laws well later more made found indices
      positions typeOf partType absent held typed (Option.isSome_iff_exists.2 ⟨z, original⟩)
      chooses choice.one choice.version choice.projected choice.place choice.operands
      choice.reference choice.refTy choice.source stored
    have same : Kernel.typeOf σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history).tyOf
          (.measure (.name b.checked) b.label) =
        Kernel.typeOf σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history).tyOf (.measure b.base b.label) := by
      rw [ReadMapProof.typeOf_measure, ReadMapProof.typeOf_measure,
        held_type later actualPart entry now history, partOf]
    exact ⟨⟨(held_number later actualPart entry now history b.label).trans (number.symm.trans original),
      fun _ => same⟩,
      fun _ => ⟨u, ty, actualPart, fits⟩⟩

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {t : State σ} {v : SValuation}
  {f g : RelFrame σ.toRelSetting} {m : ReadMap} {u : ReadUse} {time : Bool} {actual : String}

/-- A batch supplies the observation itself or the input inside a
single-target guard. An alternative with its own guard reads its own
batch slot. The time and root alone do not identify that slot. -/
inductive InputAt (t : State σ) (actual input : String) : Prop where
  | own (ty : σ.Ty) (same : actual = input)
      (node : ⟨actual, .val .own, ty⟩ ∈ t.nodes)
  | alternatives (ty : σ.Ty) (ts : List RefTarget) (same : actual = input)
      (node : ⟨actual, .val (.guarded ts none), ty⟩ ∈ t.nodes)
  | guarded (ty src : σ.Ty) (ts : List RefTarget)
      (node : ⟨actual, .val (.guarded ts (some input)), ty⟩ ∈ t.nodes)
      (source : ⟨input, .val .own, src⟩ ∈ t.nodes)

theorem InputAt.supplied {input : String} {h : Held}
    (origin : InputAt t actual input) (well : t.WellFormed = true)
    (content : contentIn (evalAll σ v t) actual = some h) :
    v.own input = some h := by
  cases origin with
  | own ty same node =>
    subst input
    exact val_content well node rfl content
  | alternatives ty ts same node =>
    subst input
    have got := val_content well node rfl content
    simp only [nodeContent] at got
    split at got
    · exact got
    · contradiction
  | guarded ty src ts node source =>
    have got := val_content well node rfl content
    simp only [nodeContent] at got
    split at got
    · exact val_content well source rfl got
    · contradiction

/-- A count is of a range, whose map has a length, so a read with no length
there is of a reference to one place. The agreement is asked under any history:
what it says of the lengths and the types depends on none. -/
theorem supplied_actual (well : t.WellFormed = true)
    (timeOf : u.selection = some time) (mapped : u.mapped m = some actual)
    (length : m.length u.root = none) (available : u.available σ f ∨ u.CountAvailable σ f)
    {valid : σ.History} (agrees : u.Agrees σ m { f with history := valid } g) (content : MappedContent σ t v g actual)
    (slot : ∃ input, (⟨input, u.root, time⟩ : ReadInput) ∈ m.inputs ∧ InputAt t actual input)
    (supply : ∀ i ∈ m.inputs, v.own i.name = i.content σ f) :
    ∃ e q ks W ty, f.lookup u.root = some e ∧ e.held = .ref q ks ∧ σ.referent e.ty = some ty ∧
      ownedAt (if time then f.entry else f.now) q = some W ∧
      Holds1 t v actual W ty ∧ σ.typed W ty = true := by
  obtain ⟨input, mem, origin⟩ := slot
  rcases available with available | ⟨_, e, _, _, _, _, _, _, lookup, _, _, _, run, _⟩
  case inr =>
    unfold ReadUse.Agrees at agrees
    rw [timeOf, mapped] at agrees
    obtain ⟨e', _, _, found, _, _, _, selection⟩ := agrees
    change f.lookup u.root = some e' at found
    cases lookup.symm.trans found
    unfold ReadUse.selectionAgrees at selection
    rw [run] at selection
    have yes := selection.2.1
    rw [length] at yes
    cases yes
  obtain ⟨e, ty, W, lookup, live, referent, stored, fits, _⟩ := available_selection timeOf available
  obtain ⟨other, root, decl, held⟩ := content
  have supplied := origin.supplied well held
  have installed := supply ⟨input, u.root, time⟩ mem
  have equal : other.held = .owned W := by
    have got : (⟨input, u.root, time⟩ : ReadInput).content σ f = some (.owned W) := by
      simp [ReadInput.content, lookup, live, referent, stored, guard]
    exact Option.some.inj (supplied.symm.trans (installed.trans got))
  unfold ReadUse.Agrees at agrees
  rw [timeOf, mapped] at agrees
  obtain ⟨e', ty', other', h1, _, h2, h3, selection⟩ := agrees
  change f.lookup u.root = some e' at h1
  rw [lookup] at h1
  cases h1
  rw [referent] at h2
  cases h2
  rw [root] at h3
  cases h3
  unfold ReadUse.selectionAgrees at selection
  cases shape : e.held with
  | owned _ => rw [shape] at fits; cases fits
  | range _ _ _ =>
    rw [shape] at selection
    have yes := selection.2.1
    rw [length] at yes
    cases yes
  | ref q ks =>
    rw [shape] at stored fits selection
    rw [equal] at held
    have val : t.isVal actual = true := by
      cases origin with
      | own _ _ node | alternatives _ _ _ node | guarded _ _ _ node _ =>
        exact isVal_of_node (wf_parts well).1 node rfl
    obtain ⟨n, hn, name, sv, kind⟩ := isVal_mem val
    have typeOf := tyOf_of_mem (wf_parts well).1 hn
    rw [name, decl, selection.2.1] at typeOf
    refine ⟨e, q, ks, W, ty, lookup, shape, referent, stored,
      ⟨⟨n, hn, name, (Option.some.inj typeOf).symm, sv, kind⟩, held⟩, ?_⟩
    unfold typedHeld at fits
    exact (Bool.and_eq_true_iff.1 fits).2

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof

variable {σ : StateSetting} {t s : State σ} {actual input : String}

theorem inputKey_spec (key : inputKey t actual = some input) : InputAt t actual input := by
  unfold inputKey at key
  split at key
  · next name ty found =>
    obtain ⟨mem, eq⟩ := node?_mem found
    change name = actual at eq
    subst name
    cases key
    exact .own ty rfl mem
  · next name ts ty found =>
    obtain ⟨mem, eq⟩ := node?_mem found
    change name = actual at eq
    subst name
    cases key
    exact .alternatives ty ts rfl mem
  · next name ts x ty found =>
    obtain ⟨mem, eq⟩ := node?_mem found
    change name = actual at eq
    subst name
    split at key
    · next inner src own =>
      obtain ⟨node, eq⟩ := node?_mem own
      change inner = x at eq
      subst inner
      cases key
      exact .guarded ty src ts mem node
    · contradiction
  · contradiction

theorem InputAt.grow (origin : InputAt t actual input) (grow : Grow t s) : InputAt s actual input := by
  cases origin with
  | own ty same node => exact .own ty same (grow.mem _ node)
  | alternatives ty ts same node => exact .alternatives ty ts same (grow.mem _ node)
  | guarded ty src ts node source => exact .guarded ty src ts (grow.mem _ node) (grow.mem _ source)

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {st s t : State σ} {v : SValuation}

/-- The frame of the larger state looks up the same binding and its
content still comes from the original node. -/
theorem mapped_grow {entry now : Store} {history : σ.History} {i : String}
    (well : st.WellFormed = true) (later : t.WellFormed = true) (grow : Grow st t)
    (mapped : MappedContent σ st v (frameOf σ st (evalAll σ v st) entry now history) i) :
    MappedContent σ t v (frameOf σ t (evalAll σ v t) entry now history) i := by
  obtain ⟨e, lookup, ty, content⟩ := mapped
  obtain ⟨n, mem, rfl⟩ := node_of_content content
  exact ⟨e, (lookup_sub v well later grow.mem entry now history n.name
    (.inl (has_of_mem mem))).symm.trans lookup,
    (grow.tyOf later (has_of_mem mem)).trans ty, (content_sub v well later grow.mem n mem).trans content⟩

/-- For a mapped occurrence only the lookup of its mapped name
depends on the extended frame. The source frame stays fixed. -/
theorem mapped_agreement_grow {entry now : Store} {history : σ.History}
    {m : ReadMap} {u : ReadUse} {f : RelFrame σ.toRelSetting} {i : String}
    (well : st.WellFormed = true) (later : t.WellFormed = true) (grow : Grow st t)
    (name : u.mapped m = some i)
    (mapped : MappedContent σ st v (frameOf σ st (evalAll σ v st) entry now history) i ∧
      u.Agrees σ m f (frameOf σ st (evalAll σ v st) entry now history)) :
    MappedContent σ t v (frameOf σ t (evalAll σ v t) entry now history) i ∧
      u.Agrees σ m f (frameOf σ t (evalAll σ v t) entry now history) := by
  refine ⟨mapped_grow well later grow mapped.1, ?_⟩
  obtain ⟨⟨_, _, _, content⟩, agrees⟩ := mapped
  obtain ⟨n, mem, eq⟩ := node_of_content content
  have has : st.has i = true := eq ▸ has_of_mem mem
  have lookup := lookup_sub v well later grow.mem entry now history i (.inl has)
  cases time : u.selection <;>
    simpa only [ReadUse.Agrees, time, name, lookup] using agrees

theorem mapped_positions {m : ReadMap} {path : SPath} {g : RelFrame σ.toRelSetting}
    (checked : mappedIndices m path = true)
    (mapped : ∀ dep ∈ m.requests.getD [], ∀ i, dep.mapped m = some i → MappedContent σ t v g i) :
    ∀ i ∈ path.subscripts, MappedContent σ t v g i := by
  intro i hi
  unfold mappedIndices at checked
  obtain ⟨dep, mem, same⟩ := List.any_eq_true.1 (List.all_eq_true.1 checked i hi)
  exact mapped dep mem i (beq_iff_eq.1 same)

/-- Invert a prepared occurrence using the common map guarantees.
The whole input remains available even though the replacement is typed
at the end of the suffix. -/
theorem prepared_actual (laws : StateLaws σ) {b : Binding} {m : ReadMap}
    {u : ReadUse} {entry : String → Option String} {f g : RelFrame σ.toRelSetting}
    (made : prepareOne st m entry u = some (s, b))
    (well : st.WellFormed = true) (later : t.WellFormed = true) (more : Grow s t)
    (available : u.available σ f ∨ u.CountAvailable σ f) {valid : σ.History}
    (mapped : ∀ y, u.mapped m = some y → MappedContent σ t v g y ∧ u.Agrees σ m { f with history := valid } g)
    (supply : ∀ i ∈ m.inputs, v.own i.name = i.content σ f) :
    ∃ moment ref actual path ty base e q ks W,
      u.selection = some moment ∧ m.name u.root = some ref ∧ u.mapped m = some actual ∧
      pathFrom actual b.base = some path ∧ st.isVal actual = true ∧ path.subscripts.all st.isVal = true ∧
      mappedIndices m path = true ∧
      st.tyOf actual = some base ∧ pathTy σ base (path.canonical st.canon) = some ty ∧
      defaultHeld σ ty = none ∧
      st.checkedBase (if moment then entry else st.rootVer) ref actual path b.label = some (s, b.checked) ∧
      f.lookup u.root = some e ∧ e.held = .ref q ks ∧ σ.referent e.ty = some base ∧
      ownedAt (if moment then f.entry else f.now) q = some W ∧
      Holds1 t v actual W base ∧ σ.typed W base = true := by
  obtain ⟨moment, ref, actual, path, ty, time, length, ⟨input, key, slot⟩, name, target, _, _,
    found, indices, positions, pathType, absent, checked⟩ := prepareOne_spec made
  have grow := (checkedBase_spec laws checked).1.trans more
  have origin := inputKey_spec key
  obtain ⟨content, agrees⟩ := mapped _ target
  obtain ⟨e, q, ks, W, base, lookup, shape, refers, stored, held, fits⟩ :=
    supplied_actual later time target length available agrees content
      ⟨input, slot, origin.grow grow⟩ supply
  have named : st.isVal actual = true := by
    cases origin with
    | own _ _ node | alternatives _ _ _ node | guarded _ _ _ node _ =>
      exact isVal_of_node (wf_parts well).1 node rfl
  have declared := (grow.tyOf later (has_of_isVal named)).symm.trans (Holds1.tyOf later held)
  rw [declared, Option.bind_some] at pathType
  exact ⟨moment, ref, actual, path, ty, base, e, q, ks, W, time, name, target, found, named,
    indices, positions, declared, pathType, absent, checked, lookup, shape, refers, stored, held, fits⟩

/-- Private operands extend the map without changing the evaluation
of its names, or the active facts or joins of the supplied frame. -/
theorem Prepared.keeps {m : ReadMap} {versions : String → Option String}
    {uses : List ReadUse} {bs : List Binding} (prepared : Prepared st m versions uses (t, bs))
    {a : ArrivalAt σ} (well : st.WellFormed = true) (later : t.WellFormed = true)
    (choices : v.choosesIn st) (facts : FactsHold σ st v a.entry a.store a.history) :
    v.choosesIn t ∧ FactsHold σ t v a.entry a.store a.history ∧
      ∀ x W, contentValue (evalAll σ v st) x = some W → contentValue (evalAll σ v t) x = some W := by
  have grow : Grow st t := prepared.1
  have same : t.facts = st.facts := prepared.2.1
  refine ⟨?_, factsHold_grow v well later grow.mem (a := a) facts ?_, ?_⟩
  · intro e he
    rw [grow.kept.joins] at he
    exact choices e he
  · intro fact hf
    exact Or.inl (same ▸ hf)
  · intro x W hx
    have held := contentValue_some hx
    obtain ⟨n, mem, rfl⟩ := node_of_content held
    exact contentValue_of ((content_sub v well later grow.mem n mem).trans held)

/-- For a selected reference, including a captured element, the same argument works at
both moments. The caller supplies the selected route for this use and
the mapped index values, independently of the private observation. -/
theorem prepared_occurrence (laws : StateLaws σ) {b : Binding} {m : ReadMap}
    {u : ReadUse} {versions : String → Option String} {f : RelFrame σ.toRelSetting}
    {entry now : Store} {history : σ.History}
    (made : prepareOne st m versions u = some (s, b))
    (well : st.WellFormed = true) (later : t.WellFormed = true) (more : Grow s t)
    {initial : State σ} (start : initial.WellFormed = true) (extension : Grow initial t)
    (available : u.available σ f ∨ u.CountAvailable σ f) {valid : σ.History}
    (mapped : ∀ y, u.mapped m = some y →
      MappedContent σ initial v (frameOf σ initial (evalAll σ v initial) entry now history) y ∧
      u.Agrees σ m { f with history := valid } (frameOf σ initial (evalAll σ v initial) entry now history))
    (supply : ∀ i ∈ m.inputs, v.own i.name = i.content σ f)
    (chooses : v.choosesIn st)
    (route : ∀ moment ref actual e q ks base, u.selection = some moment → m.name u.root = some ref →
      u.mapped m = some actual →
      f.lookup u.root = some e → e.held = .ref q ks → σ.referent e.ty = some base →
      ∃ whole target p src, Chosen st v entry (if moment then f.entry else f.now)
        (if moment then versions else st.rootVer) whole ref q ks base target p src)
    (dependencies : ∀ dep ∈ m.requests.getD [], ∀ i, dep.mapped m = some i →
      MappedContent σ initial v (frameOf σ initial (evalAll σ v initial) entry now history) i) :
    Realized t v (frameOf σ t (evalAll σ v t) entry now history) b := by
  obtain ⟨moment, ref, actual, path, ty, base, e, q, ks, W, time, name, targetName, found, named,
    indices, positions, declared, pathType, absent, checked, lookup, shape, refers, stored, held, fits⟩ :=
    prepared_actual laws made well later more available
      (fun y hy => mapped_agreement_grow start later extension hy (mapped y hy)) supply
  obtain ⟨_, _, _, _, selected⟩ := route moment ref actual e q ks base time name targetName lookup shape refers
  exact Chosen.agrees laws selected well later more checked found named indices
    (fun i hi => mapped_grow start later extension (mapped_positions positions dependencies i hi))
    declared pathType absent held fits chooses stored

/-- At a point the selected route comes from the original frame. Each
index uses the content already established for its own mapped request. -/
theorem point_occurrence (laws : StateLaws σ) {initial origin : State σ}
    {a : ArrivalAt σ} {rs : List (RootEntry σ.toRelSetting)} {us : List ReadUse}
    {u : ReadUse} {m : ReadMap} {ev : String → Option String} {b : Binding}
    (C : PointReads.AroundPoint origin st v a)
    (roots : ∀ r ver, origin.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement st (evalAll σ v st) a.entry a.store r ver p)
    (saved : PointReads.EntryVers origin ev)
    (sources : CountedSources σ origin v (PointReads.overRoots a rs) us)
    (start : initial.WellFormed = true) (prior : Grow initial st)
    (later : t.WellFormed = true) (more : Grow s t)
    (requests : m.requests = some us)
    (names : ∀ x y, m.name x = some y → PointValues.NameValue origin initial v a rs m x y)
    (mapped : ∀ dep ∈ us, ∀ y, dep.mapped m = some y →
      MappedContent σ initial v (frameOf σ initial (evalAll σ v initial) a.entry a.store a.history) y ∧
      dep.Agrees σ m (PointReads.overRoots a rs)
        (frameOf σ initial (evalAll σ v initial) a.entry a.store a.history))
    (supply : ∀ i ∈ m.inputs, v.own i.name = i.content σ (PointReads.overRoots a rs))
    (chooses : v.choosesIn st) (used : u ∈ us)
    (made : prepareOne st m ev u = some (s, b)) :
    Realized t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked⟩ := prepareOne_spec made
  have growth := prior.trans ((checkedBase_spec laws checked).1.trans more)
  refine prepared_occurrence laws made C.wf' later more start growth
    ((sources.2 u used).1.imp id And.left) (valid := a.history) (mapped u used) supply chooses ?_ ?_
  · intro moment ref actual e q ks base time name target lookup shape refers
    exact ⟨moment, mapped_point_choice C roots saved start prior sources used time
      (names _ _ name) target lookup shape refers⟩
  · rw [requests]
    exact fun dep hd i hi => (mapped dep hd i hi).1

open StateProof.CallReads in
/-- A mapped selection cannot be supplied by the result or a value
parameter. The initial map has no legs and only the reference fold
can install one for this root. -/
theorem return_route {origin baseState initial : State σ} {info : CallInfo σ}
    {entry before after : Store} {history : σ.History} {w : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result e : RootEntry σ.toRelSetting}
    {moment : Bool} {ref actual : String} {q : Place} {ks : List Place} {base : σ.Ty}
    {u : ReadUse} {m : ReadMap}
    (C : Around origin baseState st v w entry (fun a => if a then before else after))
    (formed : CallReads.Formed info origin) (args : ReturnArgs σ origin info v params)
    (resultName : result.name = info.contract.result)
    (sources : CallReadSources σ origin info v (returnFrame σ params result before after history))
    (prior : Grow baseState initial)
    (fold : (callRefs origin info).foldl (refStep origin info) (initial, startMap origin info) = (s, m))
    (more : Grow s st)
    (used : u ∈ info.returnClauses.flatMap fun p => p.1.readUses)
    (time : u.selection = some moment) (name : m.name u.root = some ref)
    (mapped : u.mapped m = some actual)
    (lookup : (returnFrame σ params result before after history).lookup u.root = some e)
    (shape : e.held = .ref q ks) (refers : σ.referent e.ty = some base) :
    ∃ tg p src, Chosen st w entry (if moment then before else after)
      (if moment then origin.rootVer else st.rootVer) false ref q ks base tg p src := by
  obtain ⟨_, names, _, _, _, keep, _⟩ := refs_grow origin info formed.site
    (callRefs origin info) initial (startMap origin info)
  rw [fold] at names keep
  have listed : u.root ∈ (callRefs origin info).map (·.1) := by
    refine Classical.byContradiction fun absent => ?_
    obtain ⟨cur, old, _⟩ := keep _ absent
    obtain ⟨_, leg, _⟩ := mapped_selection time mapped
    change m.deref u.root = none at cur
    change m.entryDeref u.root = none at old
    rw [cur, old, ite_self] at leg
    contradiction
  obtain ⟨⟨p, r⟩, member, same⟩ := List.mem_map.1 listed
  change p = u.root at same
  subst p
  have distinct : ((callRefs origin info).map (·.1)).Nodup := by
    unfold callRefs
    rw [List.map_map]
    exact nodup_right formed.keys
  have keys : ((callNames origin info).map (·.1)).Nodup := by
    unfold callNames
    rw [List.map_cons, List.nodup_cons, List.map_map]
    change info.contract.result ∉ (info.values ++ info.refs).map (·.1) ∧
      ((info.values ++ info.refs).map (·.1)).Nodup
    rw [List.map_append]
    exact ⟨formed.result, formed.keys⟩
  have listedName : (u.root, r) ∈ callNames origin info := by
    unfold callNames
    rw [List.map_append]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ member)
  change m.name = (startMap origin info).name at names
  rw [names] at name
  have sameRef : r = ref := Option.some.inj ((CallReads.lookup_of_mem keys listedName).symm.trans name)
  subst ref
  obtain ⟨⟨p, x⟩, hx, pair⟩ := List.mem_map.1 member
  rcases refFacts_of formed args resultName sources hx with idle | ⟨h, ty, facts⟩
  · have root : p = u.root := congrArg Prod.fst pair
    have asked : u ∈ reqs (info.returnClauses.flatMap fun a => a.1.readUses) p moment :=
      mem_reqs.2 ⟨used, root.symm, time⟩
    rw [idle] at asked
    exact False.elim (List.not_mem_nil asked)
  · have canonical := facts.canon C.wf
    change (p, origin.canon x) = (u.root, r) at pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    obtain ⟨e', found, held, tyEq⟩ := canonical.entry
    rw [lookup] at found
    cases found
    rw [shape] at held
    cases held
    rw [refers] at tyEq
    cases tyEq
    exact mapped_return_choice (actual := actual) C formed.site distinct member canonical prior
      (by rw [fold]; exact more) used time (by rw [fold]; exact mapped)

/-- At return the two legs share a batch, but the entry leg must
look up its version in the state preceding the writes. -/
theorem return_occurrence (laws : StateLaws σ)
    {origin baseState initial : State σ} {info : CallInfo σ}
    {entry before after : Store} {history : σ.History} {w : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {m : ReadMap} {u : ReadUse} {b : Binding} {mappedState : State σ}
    (C : Around origin baseState st v w entry (fun a => if a then before else after))
    (formed : CallReads.Formed info origin) (args : ReturnArgs σ origin info v params)
    (resultName : result.name = info.contract.result)
    (sources : CallReadSources σ origin info v (returnFrame σ params result before after history))
    (prior : Grow baseState initial)
    (fold : (CallReads.callRefs origin info).foldl (CallReads.refStep origin info)
      (initial, CallReads.startMap origin info) = (mappedState, m))
    (start : mappedState.WellFormed = true) (earlier : Grow mappedState st)
    (later : t.WellFormed = true) (more : Grow s t)
    {valid : σ.History}
    (mapped : ∀ dep ∈ info.returnClauses.flatMap (fun p => p.1.readUses), ∀ y, dep.mapped m = some y →
      MappedContent σ mappedState w (frameOf σ mappedState (evalAll σ w mappedState) entry after history) y ∧
      dep.Agrees σ m { returnFrame σ params result before after history with history := valid }
        (frameOf σ mappedState (evalAll σ w mappedState) entry after history))
    (supply : ∀ i ∈ m.inputs, w.own i.name = i.content σ (returnFrame σ params result before after history))
    (chooses : w.choosesIn st)
    (used : u ∈ info.returnClauses.flatMap fun p => p.1.readUses)
    (made : prepareOne st m origin.rootVer u = some (s, b)) :
    Realized t w (frameOf σ t (evalAll σ w t) entry after history) b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked⟩ := prepareOne_spec made
  have growth := earlier.trans ((checkedBase_spec laws checked).1.trans more)
  obtain ⟨⟨clause, tag⟩, member, requested⟩ := List.mem_flatMap.1 used
  refine prepared_occurrence laws made C.wf' later more start growth
    ((sources clause tag member u requested).imp And.left (·.2.2.2.1)) (mapped u used) supply chooses ?_ ?_
  · intro moment ref actual e q ks base time name target lookup shape refers
    exact ⟨false, return_route C formed args resultName sources prior fold earlier used time name
      target lookup shape refers⟩
  · have requests := (CallReads.refs_grow origin info formed.site (CallReads.callRefs origin info)
      initial (CallReads.startMap origin info)).2.2.1
    rw [fold] at requests
    change m.requests = some (info.returnClauses.flatMap fun p => p.1.readUses) at requests
    rw [requests]
    exact fun dep hd i hi => (mapped dep hd i hi).1

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st s t : State σ}

/-- A node's kind tests only names among its reads. Later operands cannot
repair a failed kind check when every read was already present. -/
private theorem earlier_kind (more : Grow s t) (later : t.WellFormed = true)
    (n : SNode σ) (reads : ∀ y ∈ n.reads, s.has y = true)
    (valid : kindOk t n = true) : kindOk s n = true := by
  have valEq : ∀ x, s.has x = true → s.isVal x = t.isVal x := by
    intro x h
    unfold State.isVal
    rw [more.node? later h]
  have verEq : ∀ x, s.has x = true → s.isVer x = t.isVer x := by
    intro x h
    unfold State.isVer
    rw [more.node? later h]
  obtain ⟨name, kind, ty⟩ := n
  cases kind with
  | ver v =>
    cases v with
    | value x =>
      have present := reads x List.mem_cons_self
      change (s.isVal x && (s.tyOf x).any (σ.sameTy ty)) = true
      rw [valEq x present, ← more.tyOf later present]
      exact valid
    | _ => rfl
  | val v =>
    cases v with
    | row r args =>
      change (args.all t.isVal && t.operandTypes r args) = true at valid
      change (args.all s.isVal && s.operandTypes r args) = true
      rw [Bool.and_eq_true, List.all_eq_true] at valid ⊢
      refine ⟨fun x hx => (valEq x (reads x hx)).trans (valid.1 x hx),
        operandTypes_mono ?_ valid.2⟩
      intro x hx
      rw [more.tyOf later (reads x hx)]
      exact fun _ h => h
    | construct tag fields =>
      change (fields.all fun f => t.isVal f.2) = true at valid
      change (fields.all fun f => s.isVal f.2) = true
      rw [List.all_eq_true] at valid ⊢
      change ∀ y ∈ fields.map (·.2), s.has y = true at reads
      exact fun f hf => (valEq _ (reads f.2 (List.mem_map.2 ⟨f, hf, rfl⟩))).trans (valid f hf)
    | read ver path =>
      have present := reads ver List.mem_cons_self
      change (s.isVer ver && ((s.tyOf ver).bind fun a => pathTy σ a path).any
        fun a => σ.sameTy a ty) = true
      rw [verEq ver present, ← more.tyOf later present]
      exact valid
    | refRead rs sel =>
      simp only [kindOk, List.all_eq_true] at valid ⊢
      intro r hr
      change ∀ y ∈ rs.flatMap RefRead.operands, s.has y = true at reads
      have present := reads r.version (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩)
      rw [verEq r.version present, ← more.tyOf later present]
      exact valid r hr
    | _ => rfl

/-- The initial state supplies facts, carried relations and formal names.
The final state bounds every intermediate node list and checks its reads. -/
theorem intermediate_well (start : st.WellFormed = true) (later : t.WellFormed = true)
    (prior : Grow st s) (more : Grow s t) (facts : t.facts = st.facts)
    (carried : s.carried = st.carried) : s.WellFormed = true := by
  have first := wellFormed_iff.1 start
  have last := wellFormed_iff.1 later
  have kept : NodesKept st s := by
    intro x n found
    have has := Growing.has_of_node? found
    rw [← more.node? later (prior.has has), (prior.trans more).node? later has, found]
  have clean : NoConst s := fun n hn => last.noConst n (more.mem n hn)
  have older : readsOlder s.nodes = true := by
    obtain ⟨new, nodes⟩ := more.nodes
    have h := last.older
    rw [nodes] at h
    exact readsOlder_suffix new h
  refine WF.wellFormed ⟨more.distinct last.nodup, older, clean, ?_, ?_, ?_,
    fun n hn => last.named n (more.mem n hn), ?_, ?_, ?_, ?_⟩
  · intro f hf
    have mem := more.facts f hf
    rw [facts] at mem
    exact (first.facts f mem).mono kept clean
  · intro rv hv
    rw [prior.kept.roots] at hv
    exact kept.isVer (first.rootsVer rv hv)
  · intro n hn
    exact earlier_kind more later n (fun y hy => Extend.has_iff.2 (readsOlder_mem _ older n hn y hy))
      (last.kinds n (more.mem n hn))
  · intro c hc
    rw [carried] at hc
    exact ⟨(first.carried c hc).1, readsValues_mono kept clean (first.carried c hc).2⟩
  · rw [prior.kept.known]
    exact first.knownNodup
  · intro a ha
    obtain ⟨new, eq, _⟩ := more.aliases
    have absent := last.aliases a (by rw [eq]; exact List.mem_append_right _ ha)
    exact has_false_iff.2 fun n hn => has_false_iff.1 absent n (more.mem n hn)
  · intro e he
    rw [prior.kept.known] at he
    rw [prior.kept.names]
    exact (first.known e he).mono kept

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing StateProof.PointReads

variable {σ : StateSetting} {st t : State σ} {v : SValuation}
  {m : ReadMap} {ev : String → Option String} {us : List ReadUse} {bs : List Binding}

/-- Every installed binding has a well-formed input state with the same
join choices. This argument applies also when a step reused all its nodes. -/
theorem Prepared.realized (laws : StateLaws σ) (prepared : Prepared st m ev us (t, bs))
    (start : st.WellFormed = true) (later : t.WellFormed = true) (choices : v.choosesIn st)
    {f : RelFrame σ.toRelSetting}
    (each : ∀ u ∈ us, ∀ before after : State σ, ∀ b, Grow st before →
      before.WellFormed = true → v.choosesIn before →
      prepareOne before m ev u = some (after, b) → Grow after t → Realized t v f b) :
    ∀ b ∈ bs, Realized t v f b := by
  intro b hb
  obtain ⟨u, used, before, after, prior, made, more, carried⟩ := prepared.2.2 b hb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked⟩ := prepareOne_spec made
  have growth := (checkedBase_spec laws checked).1.trans more
  have well := intermediate_well start later prior growth prepared.2.1 carried
  refine each u used before after b prior well ?_ made more
  intro e he
  rw [prior.kept.joins] at he
  exact choices e he

/-- Use the same frame, input batch and valuation as the ordinary point
map. No choice or content on a second arm is needed. -/
theorem point_bindings (laws : StateLaws σ) {parts : Bool} {origin : State σ} {xs : List String}
    {a : ArrivalAt σ} {rs : List (RootEntry σ.toRelSetting)}
    (well : origin.WellFormed = true) (saved : EntryVers origin ev)
    (frame : FrameOf origin a v rs)
    (present : ∀ x ∈ xs, ∀ r ver, origin.names.lookup x = some r → origin.rootVer r = some ver →
      ∃ e, (overRoots a rs).lookup x = some e)
    (sources : CountedSources σ origin v (overRoots a rs) us)
    (constants : us ≠ [] → ConstantsKept σ.toRelSetting a.entry a.store)
    {asked : List ReadUse} {raw : ReadMap}
    (cover : PointValues.RequestCover (σ := σ) (overRoots a rs) us asked)
    (values : origin.valuesFor xs ev (some asked) parts = (st, raw))
    (restore : m = { raw with requests := some us })
    (supply : ∀ x h, (m.batch σ (overRoots a rs)).lookup x = some h → v.own x = h)
    (choices : v.choosesIn origin) (prepared : Prepared st m ev us (t, bs))
    (later : t.WellFormed = true) :
    ∀ b ∈ bs, Realized t v (frameOf σ t (evalAll σ v t) a.entry a.store a.history) b := by
  obtain ⟨⟨initial, start, _⟩, names, mapped, _⟩ :=
    PointValues.values_of_requests laws well saved frame present sources constants cover values restore supply
  let empty : ReadMap := { requests := some asked, shadowed := fun y => (origin.names.lookup y).isSome, parts }
  have fold : xs.eraseDups.foldl (Extend.nameStep ev) (origin, empty) = (st, raw) :=
    (Extend.valuesFor_eq origin xs ev (some asked) parts).symm.trans values
  have inv : Extend.MapInv origin (origin, empty) ∧ Extend.NamesInv (origin, empty) :=
    ⟨Extend.MapInv.start (Extend.wellFormed_iff.1 well) rfl, fun _ _ h => nomatch h⟩
  have built := names_grow laws ev xs.eraseDups origin empty inv
  rw [fold] at built
  have inputs : InputsOf origin st m.inputs := by
    rw [restore]
    exact built.own origin (Grow.refl origin) (InputsOf.nil _ _)
  have supplied : ∀ i ∈ m.inputs, v.own i.name = i.content σ (overRoots a rs) :=
    fun i hi => supply _ _ (batch_lookup inputs _ hi)
  have selected : v.choosesIn st := by
    intro e he
    rw [initial.kept.joins] at he
    exact choices e he
  apply prepared.realized laws start later selected
  intro u used before after b prior valid current made more
  have grow := initial.trans prior
  have roots : ∀ r ver, origin.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement before (evalAll σ v before) a.entry a.store r ver p :=
    fun r ver hv p hp => rootAgreement_grow v well valid grow.mem grow.kept.entry
      (grow.kept.formal? r) (mem_of_lookup _ hv) (frame.roots r ver hv p hp)
  have versions : ∀ r ver, origin.rootVer r = some ver → ∀ p, v.place r = some p →
      VersionOf before (evalAll σ v before) a.entry a.store r ver p false :=
    fun r ver hv p hp => versionOf_of_agreement laws (roots r ver hv p hp)
  have around : AroundPoint origin before v a := by
    refine ⟨well, valid, grow, fun _ h => h, Nat.le_refl _, rfl, grow.kept.names, grow.kept.known,
      fun y hy => content_cases v well valid grow.mem (Or.inl hy), rfl, rfl, fun _ => rfl, versions, versions, ?_⟩
    intro r ver base c hv ht proj
    obtain ⟨_, formal, _⟩ := projection_formal proj
    obtain ⟨p, hp⟩ := frame.formals r ver hv (by rw [formal]; rfl)
    exact formal_base laws well (frame.roots r ver hv p hp) proj ht
  exact point_occurrence laws around roots saved sources start prior later more (m := m) (by rw [restore])
    names mapped supplied current used made

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {st s t : State σ} {v w : SValuation}

/-- The saved version need no longer be the root's current version.
Its own node and the entry operands of frozen subscripts suffice. -/
private theorem version_kept {entry store : Store} {root ver : String} {p : Place}
    (start : st.WellFormed = true) (later : t.WellFormed = true) (grow : Grow st t)
    (present : st.has ver = true)
    (version : VersionOf st (evalAll σ w st) entry store root ver p false) :
    VersionOf t (evalAll σ w t) entry store root ver p false := by
  unfold VersionOf at version ⊢
  rw [grow.kept.formal?]
  cases formal : st.formal? root with
  | none =>
    rw [formal] at version
    exact version.trans (content_cases w start later grow.mem (.inl present)).symm
  | some d =>
    rw [formal] at version
    have capture := has_of_isVal (wf_known start (root, d) (known_of_formal formal)).2
    have frozen : frozenIndex t entry (evalAll σ w t) d = frozenIndex st entry (evalAll σ w st) d := by
      apply frozenIndex_eq
      intro x _
      have stable : st.has (entryVerName x) = true ∨ t.has (entryVerName x) = false := by
        cases h : t.has (entryVerName x) with
        | false => exact .inr rfl
        | true => exact .inl (grow.kept.entry x h)
      exact ⟨tyOf_cases start later grow.mem stable, content_cases w start later grow.mem stable⟩
    simp only [observedEach, frozen, content_cases w start later grow.mem (.inl capture),
      grow.tyOf later present, contentValue_cases w start later grow.mem (.inl present)]
    exact version

private theorem around_kept {origin base : State σ} {entry : Store} {stores : Bool → Store}
    (C : Around origin base st v w entry stores) (later : s.WellFormed = true) (grow : Grow st s) :
    Around origin base s v w entry stores := by
  refine ⟨C.wf, later, C.grow.trans grow, C.sub, C.length, C.aliases, grow.kept.names.trans C.names,
    grow.kept.known.trans C.known, ?_, C.took, C.place, C.types, ?_, ?_, C.base⟩
  · intro y hy
    exact (content_cases w C.wf' later grow.mem (.inl (C.grow.has (has_of_sub C.sub hy)))).trans
      (C.content y hy)
  · intro r ver hv p hp
    have present : origin.has ver = true := has_of_isVer (wf_rootVer C.wf (r, ver) (mem_of_lookup _ hv))
    exact version_kept C.wf' later grow (C.grow.has (has_of_sub C.sub present)) (C.before r ver hv p hp)
  · intro r ver hv p hp
    have mem : (r, ver) ∈ st.roots := by
      rw [C.grow.kept.roots]
      exact mem_of_lookup _ hv
    exact version_kept C.wf' later grow (has_of_isVer (wf_rootVer C.wf' (r, ver) mem)) (C.after r ver hv p hp)

/-- The return batch remains the source of the actual typed observations
while the saved and current versions are carried through preparation. -/
theorem return_bindings (laws : StateLaws σ)
    {origin baseState initial : State σ} {info : CallInfo σ}
    {entry before after : Store} {history : σ.History} {w : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {m : ReadMap} {bs : List Binding}
    (C : Around origin baseState st v w entry (fun a => if a then before else after))
    (formed : CallReads.Formed info origin) (args : ReturnArgs σ origin info v params)
    (resultName : result.name = info.contract.result)
    (sources : CallReadSources σ origin info v (returnFrame σ params result before after history))
    (prior : Grow baseState initial)
    (fold : (CallReads.callRefs origin info).foldl (CallReads.refStep origin info)
      (initial, CallReads.startMap origin info) = (st, m))
    (start : st.WellFormed = true)
    (later : t.WellFormed = true)
    {valid : σ.History}
    (mapped : ∀ dep ∈ info.returnClauses.flatMap (fun p => p.1.readUses), ∀ y, dep.mapped m = some y →
      MappedContent σ st w (frameOf σ st (evalAll σ w st) entry after history) y ∧
      dep.Agrees σ m { returnFrame σ params result before after history with history := valid }
        (frameOf σ st (evalAll σ w st) entry after history))
    (supply : ∀ i ∈ m.inputs, w.own i.name = i.content σ (returnFrame σ params result before after history))
    (chooses : w.choosesIn st)
    (prepared : Prepared st m origin.rootVer (info.returnClauses.flatMap fun p => p.1.readUses) (t, bs)) :
    ∀ b ∈ bs, Realized t w (frameOf σ t (evalAll σ w t) entry after history) b := by
  apply prepared.realized laws start later chooses
  intro u used beforeRead afterRead b earlier valid current made more
  exact return_occurrence laws (around_kept C valid earlier) formed args resultName sources prior fold
    start earlier later more mapped supply current used made

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

/-- A mapped read keeps its original content. Unmapped constants remain
unshadowed because the enlarged state also checks every node name. -/
theorem agreement_after {σ : StateSetting} {t out : State σ} {m : ReadMap} {u : ReadUse}
    {v : SValuation} {f : RelFrame σ.toRelSetting} {entry now : Store} {hist : σ.History}
    (start : t.WellFormed = true) (later : out.WellFormed = true) (grow : Grow t out)
    (agrees : u.Agrees σ m f (frameOf σ t (evalAll σ v t) entry now hist))
    (mapped : ∀ y, u.mapped m = some y →
      MappedContent σ t v (frameOf σ t (evalAll σ v t) entry now hist) y) :
    u.Agrees σ m f (frameOf σ out (evalAll σ v out) entry now hist) := by
  cases target : u.mapped m with
  | some y =>
    exact (ContractMeasures.mapped_agreement_grow start later grow target ⟨mapped y target, agrees⟩).2
  | none =>
    unfold ReadUse.Agrees at agrees ⊢
    rw [target] at agrees ⊢
    cases time : u.selection with
    | some _ => rw [time] at agrees; exact agrees
    | none =>
      rw [time] at agrees
      have absent : out.has u.root = false := by
        apply Extend.has_false_iff.2
        intro n hn eq
        have free := (wf_parts later).2.2.1 n hn
        rw [eq] at free
        have constant : (σ.constant u.root).isSome = true := agrees.1
        rw [Option.isNone_iff_eq_none.1 free] at constant
        cases constant
      have same := lookup_sub v start later grow.mem entry now hist u.root (.inr absent)
      exact ⟨agrees.1, agrees.2.1, same.symm.trans agrees.2.2.1, agrees.2.2.2⟩

/-- The valuation of the ordinary return batch also realizes the checked
bindings. The names of the actual inputs remain in the ordinary map. -/
theorem batch_realized {σ : StateSetting} (laws : StateLaws σ) {st s t : State σ}
    {a a' : ArrivalAt σ} {info : CallInfo σ} {v w : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {m : ReadMap} {bs : List Binding}
    (formed : info.formedIn st = true) (returned : CallReturned σ st info v a a' params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (batch : CallReads.ReturnBatch st info a a' v w params result s m)
    (selected : ∀ u ∈ info.returnClauses.flatMap (fun p => p.1.readUses), ∀ b, u.selection = some b →
      ∀ e ty, (returnFrame σ params result a.store a'.store a'.history).lookup u.root = some e →
      σ.referent e.ty = some ty → (∀ x, e.held ≠ .owned x) →
      Mapped s w (fun b => if b then a.store else a'.store) m u.root e.held ty (fun _ _ => False))
    (covered : CoversUnder σ s a' w)
    (lookup : ∃ e, (frameOf σ s (evalAll σ w s) a'.entry a'.store a'.history).lookup info.result = some e ∧
      e.held = result.held ∧ e.ty = result.ty)
    (agrees : ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m
      (returnFrame σ params result a.store a'.store a'.history)
      (frameOf σ s (evalAll σ w s) a'.entry a'.store a'.history) info.contract c)
    (prepared : Prepared s m st.rootVer (info.returnClauses.flatMap fun p => p.1.readUses) (t, bs))
    (later : t.WellFormed = true) :
    let g := frameOf σ t (evalAll σ w t) a'.entry a'.store a'.history
    CoversUnder σ t a' w ∧ (∀ b ∈ bs, Realized t w g b) ∧
      (∃ e, g.lookup info.result = some e ∧ e.held = result.held ∧ e.ty = result.ty) ∧
      ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m
        (returnFrame σ params result a.store a'.store a'.history) g info.contract c := by
  have C := batch.around
  have grow : Grow s t := prepared.1
  have facts : t.facts = s.facts := prepared.2.1
  refine ⟨kept_covers C.wf' later grow.mem grow.kept (fun _ h => .inl (facts ▸ h)) covered, ?_⟩
  have sub : ∀ n ∈ st.nodes, n ∈ s.nodes := fun n hn => C.grow.mem n (C.sub n hn)
  have keep : KeepsInputs st v w := by
    intro n hn
    exact (C.content _ (has_of_mem hn)).symm.trans (content_sub w C.wf C.wf' sub n hn)
  obtain ⟨_, prior, fold⟩ := batch.fold
  obtain ⟨_, value⟩ := batch.value
  have ok := CallReads.formed_of formed
  have sources := returned.2.2.2.2.2.2.1
  have inputs : ∀ h, CountHistory σ info.contract (returnFrame σ params result a.store a'.store a'.history) h →
      ∀ dep ∈ info.returnClauses.flatMap (fun p => p.1.readUses), ∀ y, dep.mapped m = some y →
      MappedContent σ s w (frameOf σ s (evalAll σ w s) a'.entry a'.store a'.history) y ∧
      dep.Agrees σ m { returnFrame σ params result a.store a'.store a'.history with history := h }
        (frameOf σ s (evalAll σ w s) a'.entry a'.store a'.history) := by
    intro h revalidated dep used y mapped
    have agree := batch.agrees h revalidated dep used (Option.isSome_iff_exists.2 ⟨y, mapped⟩)
    obtain ⟨⟨clause, tag⟩, member, requested⟩ := List.mem_flatMap.1 used
    exact ⟨return_mapped_content C.wf C.wf' sub keep ok args res value batch.names batch.requests used
      mapped ((sources clause tag member dep requested).imp And.left (·.2.2.2.1)) agree (selected dep used), agree⟩
  obtain ⟨past, revalidated⟩ := countHistory_exists laws info.contract
    (returnFrame σ params result a.store a'.store a'.history)
  refine ⟨return_bindings laws C ok args res.1 sources prior fold C.wf' later (inputs past revalidated)
    batch.supply covered.2.2.1 prepared, ?_, ?_⟩
  · obtain ⟨n, mem, name, _⟩ := value.node
    have has : s.has info.result = true := name ▸ has_of_mem mem
    obtain ⟨e, found, held, typed⟩ := lookup
    exact ⟨e, (lookup_sub w C.wf' later grow.mem a'.entry a'.store a'.history info.result
      (.inl has)).symm.trans found, held, typed⟩
  · intro c member route avoid body checked h kept
    have original := agrees c member route avoid body checked h kept
    refine ⟨original.1, rfl, ?_⟩
    intro u used
    have allUses : u ∈ info.returnClauses.flatMap (fun p => p.1.readUses) :=
      List.mem_flatMap.2 ⟨c, member, used⟩
    exact agreement_after C.wf' later grow (original.2.2 u used)
      (fun y mapped => (inputs h kept u allUses y mapped).1)

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof

variable {σ : StateSetting} {a : ArrivalAt σ} {w : SValuation}
  {t : State σ} {m : ReadMap} {bs : List Binding}

private theorem addPost_covers {s : State σ} {id : String} {clause : Stated}
    {route : Option (String × String)}
    (agree : Agrees (frameOf σ t (evalAll σ w t) a.entry a.store a.history) bs)
    (same : s.nodes = t.nodes) (covered : CoversUnder σ s a w)
    (holds : ∀ body, clause.checkedValues σ m (route.toList.map Prod.fst) = some body →
      RouteSelected route (frameOf σ t (evalAll σ w t) a.entry a.store a.history) →
        Holds σ.toRelSetting (frameOf σ t (evalAll σ w t) a.entry a.store a.history) body) :
    (addPost s bs id clause m route).nodes = t.nodes ∧
      CoversUnder σ (addPost s bs id clause m route) a w := by
  unfold addPost
  cases checked : clause.checkedValues σ m (route.toList.map Prod.fst) with
  | none => exact ⟨same, covered⟩
  | some body =>
    exact ⟨(addRead_nodes_eq _ _ _ _ _ _).trans same,
      coversUnder_addRead covered (newFactHolds_call same fun active =>
        (stated_holds agree body).2 (holds body checked active))⟩

private theorem exit_names {st s : State σ} {info : CallInfo σ}
    {written mapped : Stated} {d : BackExit}
    (found : BackExit.atReturn st s info m written mapped = some d) :
    ∀ x ∈ d.names, s.isVal x = true := by
  unfold BackExit.atReturn at found
  obtain ⟨op, row, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨p, first, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨target, placed, front⟩, operands, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨before, entry, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨after, current, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨post, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, checked, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, nodes, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, type, found⟩ := Option.bind_eq_some_iff.mp found
  have eq : (⟨target, post, before, after, info.result, placed, front⟩ : BackExit) = d := Option.some.inj found
  subst d
  exact List.all_eq_true.1 (Bool.and_eq_true_iff.mp (of_guard_some nodes)).2

/-- The selected clause is needed only under its result tag. Preparing
a checked field does not require an inactive clause to have a value. -/
theorem posts_cover {info : CallInfo σ} {before batch : State σ}
    (checks : CheckedReturns before batch info m a w)
    (original : ReturnFactsHold info m (frameOf σ batch (evalAll σ w batch) a.entry a.store a.history))
    (grow : Grow batch t) (wf : batch.WellFormed = true) (later : t.WellFormed = true)
    (covered : CoversUnder σ t a w)
    (realized : ∀ b ∈ bs, Realized t w (frameOf σ t (evalAll σ w t) a.entry a.store a.history) b)
    (facts : ReturnFactsHold info m (frameOf σ t (evalAll σ w t) a.entry a.store a.history)) :
    (posts t before batch info m bs).nodes = t.nodes ∧ CoversUnder σ (posts t before batch info m bs) a w := by
  have agree : Agrees (frameOf σ t (evalAll σ w t) a.entry a.store a.history) bs :=
    fun b hb => (realized b hb).1
  unfold posts
  refine coversUnder_foldl t _ _ ?_ _ (coversUnder_foldl t _ _ ?_ t ⟨rfl, covered⟩)
  · intro s x hx h
    obtain ⟨c, k⟩ := x
    exact addPost_covers agree h.1 h.2 fun body checked _ =>
      facts.2 c (mem_of_mem_zipIdx hx) body checked
  · intro s x hx h
    obtain ⟨e, k⟩ := x
    have post := facts.1 e (mem_of_mem_zipIdx hx)
    have old := original.1 e (mem_of_mem_zipIdx hx)
    dsimp only
    cases hat : e.atResult info.contract.result with
    | mk body tag =>
      rw [hat] at post old
      dsimp only at post old
      unfold addEnsured
      split
      · next d found =>
        obtain ⟨rfl, ⟨mapped, checked, link⟩, _⟩ := checkedExit_some found
        have mem : (body, none) ∈ info.returnClauses := by
          rw [← hat]
          exact List.mem_append_left _ (List.mem_map_of_mem (mem_of_mem_zipIdx hx))
        obtain ⟨eq, z, read⟩ := checks body mem mapped d link (old mapped checked (by trivial))
        have holds := post mapped checked (by trivial)
        rw [eq] at holds
        have named := exit_names link
        have same : d.read σ (contentIn (evalAll σ w t)) t.tyOf =
            d.read σ (contentIn (evalAll σ w batch)) batch.tyOf := by
          apply BackExit.read_congr
          · intro x hx
            obtain ⟨n, hn, rfl⟩ := node_of_has (has_of_isVal (named x hx))
            exact content_sub w wf later grow.mem n hn
          · intro x hx
            obtain ⟨n, hn, rfl⟩ := node_of_has (has_of_isVal (named x hx))
            rw [tyOf_of_mem (wf_parts later).1 (grow.mem n hn), tyOf_of_mem (wf_parts wf).1 hn]
        refine ⟨?_, coversUnder_publishFact h.2 (newFactHolds_back h.1 (same.trans read) holds _)⟩
        unfold State.publishFact State.addFact
        split <;> exact h.1
      · exact addPost_covers agree h.1 h.2 post

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof

/-- Add both groups of return clauses under the valuation of the
original batch. Retain the checked observations for measure typing. -/
theorem batch_posts {σ : StateSetting} (means : ReadMapMeans) (laws : StateLaws σ) {st s t : State σ}
    {a a' : ArrivalAt σ} {info : CallInfo σ} {v w : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {m : ReadMap} {bs : List Binding}
    (formed : info.formedIn st = true) (returned : CallReturned σ st info v a a' params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (postconditions : PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (invariants : InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (batch : CallReads.ReturnBatch st info a a' v w params result s m)
    (selected : ∀ u ∈ info.returnClauses.flatMap (fun p => p.1.readUses), ∀ b, u.selection = some b →
      ∀ e ty, (returnFrame σ params result a.store a'.store a'.history).lookup u.root = some e →
      σ.referent e.ty = some ty → (∀ x, e.held ≠ .owned x) →
      Mapped s w (fun b => if b then a.store else a'.store) m u.root e.held ty (fun _ _ => False))
    (covered : CoversUnder σ s a' w)
    (lookup : ∃ e, (frameOf σ s (evalAll σ w s) a'.entry a'.store a'.history).lookup info.result = some e ∧
      e.held = result.held ∧ e.ty = result.ty)
    (agrees : ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m
      (returnFrame σ params result a.store a'.store a'.history)
      (frameOf σ s (evalAll σ w s) a'.entry a'.store a'.history) info.contract c)
    (checks : CheckedReturns st s info m a' w)
    (prepared : Prepared s m st.rootVer (info.returnClauses.flatMap fun p => p.1.readUses) (t, bs))
    (later : t.WellFormed = true) :
    (posts t st s info m bs).nodes = t.nodes ∧ CoversUnder σ (posts t st s info m bs) a' w ∧
      (∀ b ∈ bs, Realized t w (frameOf σ t (evalAll σ w t) a'.entry a'.store a'.history) b) ∧
      ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m
        (returnFrame σ params result a.store a'.store a'.history)
        (frameOf σ t (evalAll σ w t) a'.entry a'.store a'.history) info.contract c := by
  obtain ⟨more, realized, found, clauses⟩ :=
    batch_realized laws formed returned args res batch selected covered lookup agrees prepared later
  have facts := return_facts_hold (a := a) (a' := a') (w' := w) (t := t) (m := m)
    means laws formed res returned.2.2.2.2.2.2.1 postconditions invariants found clauses
  have original := return_facts_hold (a := a) (a' := a') (w' := w) (t := s) (m := m)
    means laws formed res returned.2.2.2.2.2.2.1 postconditions invariants lookup agrees
  obtain ⟨nodes, coverage⟩ := posts_cover checks original prepared.1 batch.around.wf' later more realized facts
  exact ⟨nodes, coverage, realized, clauses⟩

end Kernel.ContractMeasures
