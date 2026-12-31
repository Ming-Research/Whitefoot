module

public import Whitefoot.DescribeProof.Expressions.PlaceCuts
public import Whitefoot.DescribeProof.Expressions.MeasureActs

/-!
# What the source types of a measure a place ends in (part L8, #2200)

A place that ends in a measure names it by its last step, and its acts read the place of
the steps before it. `measure_selects` says that the setting has that measure as the row
reads it, at the type the place's own steps lead to from its root or its reference;
`pages_selects` says it of a page count, whose place is the one before the page selector.
`length_typed` says that the reading types the borrow of a run whose length is read, one
taken of another run included. `selected_run_typed` says the same of a run a selector names.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open RootTypes StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs FormsProof

/-- A place that ends in a measure is its base and the step that names the measure. -/
theorem measured_parts {prm : RowParams} {source : Source} {p b : Tree} {how : MeasureRead}
    (h : measured? prm source p = some (b, how)) :
    ∃ e o g, p.kids = b.kids ++ [e] ∧ e.kids = [.leaf o, .leaf g] ∧ prm.measure source e = some how := by
  unfold measured? at h
  obtain ⟨⟨base, s⟩, last, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, reads, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  unfold namedLast? at last
  split at last
  · next l hl =>
    split at last
    · next u v hk =>
      cases last
      obtain ⟨ks, e⟩ := List.getLast?_eq_some_iff.1 hl
      refine ⟨s, u, v, ?_, hk, reads⟩
      rw [Tree.kids, e, List.dropLast_concat]
    · cases last
  · cases last

/-- The last token of such a place is the measure's name. -/
theorem last_token {pr : String} {ks : List Tree} {e : Tree} {o g : Tok} (kids : e.kids = [.leaf o, .leaf g]) :
    (Tree.node pr (ks ++ [e])).tokens.getLast? = some g := by
  cases e with
  | leaf t => cases kids
  | node q l =>
    have kids : l = [.leaf o, .leaf g] := kids
    subst kids
    show (Tree.tokensList (ks ++ [.node q [.leaf o, .leaf g]])).getLast? = _
    rw [Tree.tokensList_append]
    show (Tree.tokensList ks ++ [o, g]).getLast? = _
    rw [List.getLast?_append]
    rfl

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- What the setting says of the last steps of a typed place, each a name, it says at the type
the steps before them lead to. -/
theorem base_selects (given : OperandPremises env start received m prior s f K fn rd q written) {b : Tree}
    {more : List Tree} (some_ : more ≠ []) (named : ∀ s ∈ more, ∃ o g, s.kids = [.leaf o, .leaf g])
    (mem : (q, written (placeExpr (.node "place" (b.kids ++ more)))) ∈ typedExprs fn) {name label : String}
    {act : Act (R.setting src)} {at_ : PlaceAt}
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (cut : FoundCut R src m prior s f fn rd q written b at_ (act :: later) st c out)
    (measuring : at_.measuring name label = some act) {ty : (R.setting src).Ty} (type : at_.TypeAt st ty)
    {C : (R.setting src).Ty → Prop} (ends : ∀ ty, StepsSelect (R.params src) (R.source src) (R.setting src) ty more → C ty) :
    C ty := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have typedPlace : (q, written (placeExpr (.node b.prod (b.kids ++ more)))) ∈ typedExprs fn := by
    rw [cut.is]
    exact mem
  have self_ : more.map written = more := by
    obtain ⟨mv, _, is, _⟩ := reading_scope prem.reads hf listed
    have own : ∀ s ∈ more, mv.written s = id s := fun s inside => written_words fun k mem => by
      obtain ⟨o, g, kids⟩ := named s inside
      rw [kids] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact ⟨_, rfl⟩
    rw [is]
    exact (List.map_congr_left own).trans (List.map_id _)
  have plain : (more.take 1).any isReferentStep = false := by
    cases more with
    | nil => rfl
    | cons e rest =>
      obtain ⟨o, g, kids⟩ := named e List.mem_cons_self
      have no : isReferentStep e = false := by
        unfold isReferentStep
        rw [kids]
      show (isReferentStep e || false) = false
      rw [no]
      rfl
  obtain ⟨name', fuel, acts, st0, b0, held, found, edge, placed, taken, is⟩ := cut.acts
  have edge1 := onEdge_after edge taken
  rw [← is] at edge1
  have as_ := reached_as found
  obtain ⟨wf, formed⟩ := edge1.formed prem.accepts prem.reads prem.laws
  have formed : act.formedIn st = true := by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  cases root : at_.root with
  | some u =>
    have type := type.1 u root
    obtain ⟨ver, at_ver⟩ : ∃ ver, st.rootVer u = some ver := by
      unfold State.versionType at type
      cases at_ver : st.rootVer u with
      | none =>
        rw [at_ver] at type
        cases type
      | some ver => exact ⟨ver, rfl⟩
    obtain ⟨base, typed⟩ := Writes.version_typed (wellFormed_iff.1 wf) at_ver
    rw [versionType_at wf at_ver typed] at type
    cases through : at_.through with
    | none =>
      obtain ⟨on, is_, selects⟩ := edge1.own_selects prem.accepts prem.reads prem.laws given.fn_ listed (.inl typedPlace) cut.walked.2
        found through root at_ver typed
      cases is_ plain
      rw [self_] at selects
      exact selects.ends some_ ends as_ type
    | some ref =>
      cases fuel with
      | zero =>
        unfold placeActs at found
        cases found
      | succ fuel =>
      obtain ⟨x, r, steps, kids', scope, ⟨_, _, _, none_, _⟩ | ⟨w, s1, rest, as, rfl, word, walk, _, root', _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, none_, _⟩⟩ := place_cases found
      · rw [through] at none_
        cases none_
      · obtain ⟨rootTy, _, known, _, selects⟩ := edge1.root_selects prem.accepts prem.reads prem.laws given.fn_ listed
          (.inl typedPlace) cut.walked.2 kids' scope
        have held_ := steps_as _ _ _ _ _ walk
        have first := (reached_held word held_).1
        have start_ : baseTy (R.setting src) rootTy r true = some base :=
          (known typedPlace u (root'.symm.trans root) ver at_ver).symm.trans typed
        rw [first] at selects
        obtain ⟨on, is_, selects⟩ := selects base start_
        cases is_ (fun no => by cases no)
        rw [ite_eq_left rfl, self_] at selects
        exact selects.ends some_ ends held_ type
      · rw [root] at none_
        cases none_
  | none =>
    obtain ⟨ref, rty, through, refers, leads⟩ := type.2 root
    rw [pathTy_canonical] at leads
    obtain ⟨refTy, selects⟩ : ∃ refTy, RefSelects (R.params src) (R.source src) (R.setting src) st ref
        (reachedSteps (b.kids.drop 1)) more at_.path refTy := by
      have selects := edge.ref_selects prem.accepts prem.reads prem.laws given.fn_ listed (.inl typedPlace) cut.walked.2 found through
      rw [self_, ← is] at selects
      exact selects
    rw [selects.type, Option.bind_some] at refers
    rcases selects.one with one | run
    · exact (one rty refers).ends some_ ends as_ leads
    · -- The measure of an element of a run: a run has no measure read by a path of its own.
      obtain ⟨_, ts, ty', node, some_, each⟩ := run
      simp only [PlaceAt.measuring, root, through, Option.map_some, Option.some.injEq] at measuring
      subst measuring
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      obtain ⟨_, reads_⟩ := Option.isSome_iff_exists.1 formed.1.2
      have starts := run_offset (wellFormed_iff.1 wf) node some_ each reads_
      cases path : at_.path with
      | nil =>
        rw [path] at starts
        cases starts
      | cons step tail =>
        rw [path] at starts leads as_
        cases step with
        | field _ => cases starts
        | payload _ _ => cases starts
        | index i =>
          rw [pathTy_cons] at leads
          obtain ⟨el, element, leads⟩ := Option.bind_eq_some_iff.1 leads
          have element : (R.setting src).element rty = some el := by simpa [pathTy] using element
          obtain ⟨_, rest, steps, _⟩ := steps_indexed as_
          have next := selects.element rty el i tail refers element path
          rw [steps] at next as_
          exact StepsSelectedOn.ends some_ ends next as_.2 leads

/-- The setting has the measure the row reads at the type the base's steps lead to. -/
theorem measure_selects (given : OperandPremises env start received m prior s f K fn rd q written) {ps : List Tree}
    {b : Tree} {how : MeasureRead} {t : Tok}
    (measure : measured? (R.params src) (R.source src) (.node "place" ps) = some (b, how))
    (mem : (q, written (placeExpr (.node "place" ps))) ∈ typedExprs fn)
    (last : (Tree.node "place" ps).tokens.getLast? = some t) {name : String} {act : Act (R.setting src)} {at_ : PlaceAt}
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (cut : FoundCut R src m prior s f fn rd q written b at_ (act :: later) st c out)
    (measuring : at_.measuring name t.text = some act) {ty : (R.setting src).Ty} (type : at_.TypeAt st ty) :
    MeasureSelects (R.setting src) ty t.text how := by
  obtain ⟨e, o, g, split_, kids, reads⟩ := measured_parts measure
  have split_ : ps = b.kids ++ [e] := split_
  subst split_
  have same : g = t := Option.some.inj ((last_token kids).symm.trans last)
  subst same
  exact base_selects given (List.cons_ne_nil _ _) (fun s inside => by
    rw [List.mem_singleton.1 inside]
    exact ⟨_, _, kids⟩) mem cut measuring type fun ty selects => (measure_ends kids reads ty selects).1

/-- The setting has the page count the row reads at the type of the container, which the steps
before the page selector lead to. -/
theorem pages_selects (given : OperandPremises env start received m prior s f K fn rd q written) {b sel e : Tree}
    {o d : Tok} {below : List Nat} {size : Nat} (selKids : sel.kids = [.leaf o, .leaf d]) (dot : o.text = ".")
    (paging : d.text = "pages") (measure : ∃ o' g, e.kids = [.leaf o', .leaf g] ∧
      (R.params src).measure (R.source src) e = some (.pages below size))
    (mem : (q, written (placeExpr (.node "place" (b.kids ++ [sel, e])))) ∈ typedExprs fn)
    {name label : String} {act : Act (R.setting src)} {at_ : PlaceAt}
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (cut : FoundCut R src m prior s f fn rd q written b at_ (act :: later) st c out)
    (measuring : at_.measuring name label = some act) {ty : (R.setting src).Ty} (type : at_.TypeAt st ty) :
    MeasureSelects (R.setting src) ty MeasureCell.pageCount.name (.pages below size) := by
  obtain ⟨o', g, kids, reads⟩ := measure
  exact base_selects given (List.cons_ne_nil _ _) (fun s inside => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact ⟨_, _, selKids⟩
    · exact ⟨_, _, kids⟩) mem cut measuring type fun ty selects => page_ends selKids dot paging kids reads ty selects

/-- The reading types the borrow of a run whose length a typed place reads. -/
theorem length_typed (given : OperandPremises env start received m prior s f K fn rd q written) {ps : List Tree}
    {b : Tree} {how : MeasureRead}
    (measure : measured? (R.params src) (R.source src) (.node "place" ps) = some (b, how))
    (mem : (q, written (placeExpr (.node "place" ps))) ∈ typedExprs fn) {run : RunBorrow} (borrow : runBorrow? b = some run)
    {name : String} {fuel : Nat} {e : Tree} {acts : List (Act (R.setting src))} {made : RunSource}
    (ran : runActs rd name fuel run e = some (acts, made)) : (q, written (borrowOf b)) ∈ typedExprs fn := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨mv, held_, back, _, _⟩ := reading_written prem.reads hf listed
  obtain ⟨bs, last, rfl, split_⟩ := measured_base measure
  subst split_
  obtain ⟨ends, _, base, _⟩ := run_borrow_parts borrow
  obtain ⟨front, whole⟩ := List.getLast?_eq_some_iff.1 ends
  have whole : bs = front ++ [run.step] := whole
  subst whole
  -- The run's base starts with a binding, as its acts say.
  obtain ⟨x, steps, rfl⟩ : ∃ x steps, front = .node "pbase" [.leaf x] :: steps := by
    cases fuel with
    | zero =>
      unfold runActs at ran
      cases ran
    | succ fuel =>
    obtain ⟨_, _, _, _, _, _, _, _, parts, _⟩ := run_cases ran
    have found := parts.base
    cases fuel with
    | zero =>
      unfold placeActs at found
      cases found
    | succ fuel =>
    obtain ⟨x, _, steps, kids, _⟩ := place_cases found
    rw [base] at kids
    have kids : (front ++ [run.step]).dropLast = .node "pbase" [.leaf x] :: steps := kids
    rw [List.dropLast_concat] at kids
    exact ⟨x, steps, kids⟩
  have ranged : hasNode run.step.kids "range_tail" = true := by
    obtain ⟨_, _, _, _, step, tail⟩ := run_step borrow
    unfold hasNode
    rw [step]
    exact List.any_eq_true.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some tail)), rfl⟩
  have source : mv.written (placeExpr (.node "place" (.node "pbase" [.leaf x] :: steps ++ [run.step] ++ [last]))) =
      placeExpr (mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [run.step] ++ [last]))) :=
    (written_expr (.node "atom" [.node "place" (.node "pbase" [.leaf x] :: steps ++ [run.step] ++ [last])])).trans
      (congrArg atomExpr (written_single _))
  rw [back, source] at mem
  have fit : Each Fit (mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [run.step] ++ [last]))) :=
    ((typed_fit prem.reads hf _ mem).kid
      (k := .node "atom" [mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [run.step] ++ [last]))])
      List.mem_cons_self).kid List.mem_cons_self
  obtain ⟨_, suffix, shape, _⟩ := place_shape (x := x) (steps := steps ++ [run.step] ++ [last]) held_ fit rfl
  obtain ⟨s0, fit0, le, he, all⟩ := typed_root prem.reads hf _ mem
  have within : mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [run.step])) ∈
      runsWithin (mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [run.step] ++ [last]))) := by
    rw [written_node (p := "place") (by decide) (by decide), written_node (p := "place") (by decide) (by decide)]
    refine mem_runsWithin.2 ⟨(Tree.node "pbase" [.leaf x] :: steps).length, ?_, ?_, ?_⟩
    · show _ < (List.map mv.written _).length
      rw [List.length_map, List.length_append, List.length_append]
      simp only [List.length_cons, List.length_nil]
      omega
    · show ((List.map mv.written ((Tree.node "pbase" [.leaf x] :: steps) ++ [run.step] ++ [last]))[(Tree.node "pbase" [.leaf x] :: steps).length]?).any _ = true
      rw [List.getElem?_map, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      show hasNode (mv.written run.step).kids "range_tail" = true
      rw [suffix_kids (suffix run.step (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))),
        has_written held_]
      exact ranged
    · show Tree.node "place" _ = .node "place" ((List.map mv.written _).take _)
      rw [← List.map_take, List.take_left' (by simp)]
  rw [back, written_borrow]
  exact all _ (run_typed fit0 le he (x := x) (steps := (steps ++ [run.step] ++ [last]).map mv.written)
    (by rw [shape] <;> rfl) within).1

/-- The map entries are selected of is the place before the last step. -/
theorem entries_base {key : Tree → Option KeyOffset} {p map set : Tree} (h : entriesBorrow? key p = some (map, set)) :
    map = .node p.prod p.kids.dropLast := by
  unfold entriesBorrow? at h
  obtain ⟨⟨map', step, set'⟩, last, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
    unfold placedLast? at last
    split at last
    · split at last
      · cases last
        rfl
      · cases last
    · cases last
  · cases h

/-- A place whose borrow has acts starts with a binding. -/
theorem borrowed_begins {σ : StateSetting} {rd : ActReads σ} {name : String} {fuel : Nat} {b : Tree}
    {made : List (Act σ) × String} (ran : atomActs rd name fuel (borrowAtom b) = some made) (plain : runBorrow? b = none) :
    ∃ x steps, b.kids = .node "pbase" [.leaf x] :: steps := by
  have begins : ∀ {fl : Nat} {nm : String} {p : Tree} {res : List (Act σ) × PlaceAt}, placeActs rd nm fl p = some res →
      ∃ x steps, p.kids = .node "pbase" [.leaf x] :: steps := by
    intro fl nm p res found
    cases fl with
    | zero =>
      unfold placeActs at found
      cases found
    | succ fl =>
      obtain ⟨x, _, steps, kids, _⟩ := place_cases found
      exact ⟨x, steps, kids⟩
  have kids : (borrowAtom b).kids = [.node "borrow_expr" [wordLeaf "&", b]] := rfl
  cases fuel with
  | zero =>
    unfold atomActs at ran
    cases ran
  | succ fuel =>
  unfold atomActs at ran
  simp only [kids, plain] at ran
  split at ran
  · next map set chosen =>
    obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.1 ran
    obtain ⟨x, steps, front⟩ := begins found
    obtain rfl := entries_base chosen
    have front : b.kids.dropLast = .node "pbase" [.leaf x] :: steps := front
    cases whole : b.kids with
    | nil =>
      rw [whole] at front
      cases front
    | cons k ks =>
      cases ks with
      | nil =>
        rw [whole] at front
        cases front
      | cons k' ks =>
        rw [whole, List.dropLast_cons_cons] at front
        injection front with head _
        exact ⟨x, k' :: ks, by rw [head]⟩
  · obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.1 ran
    exact begins found

/-- The reading types the borrow of a run a selector names, whose length a typed place reads. -/
theorem selected_run_typed (given : OperandPremises env start received m prior s f K fn rd q written) {ps : List Tree}
    {b : Tree} {how : MeasureRead}
    (measure : measured? (R.params src) (R.source src) (.node "place" ps) = some (b, how))
    (mem : (q, written (placeExpr (.node "place" ps))) ∈ typedExprs fn) {cells : Tree → Option SelectorCells}
    {d : DescriptorBorrow} (selects : descriptorBorrow? cells b = some d)
    (begins : ∃ x steps, b.kids = .node "pbase" [.leaf x] :: steps) : (q, written (borrowOf b)) ∈ typedExprs fn := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨mv, held_, back, _, _⟩ := reading_written prem.reads hf listed
  obtain ⟨last, o, g, parted, two, _⟩ := measured_parts measure
  obtain ⟨bs, last', rfl, split_⟩ := measured_base measure
  have same : last' = last := by
    have both : bs ++ [last'] = bs ++ [last] := split_.symm.trans parted
    exact List.cons.inj (List.append_cancel_left both) |>.1
  subst same
  subst split_
  obtain ⟨sel, ends, form⟩ := descriptor_step selects
  obtain ⟨front, whole⟩ := List.getLast?_eq_some_iff.1 ends
  have whole : bs = front ++ [sel] := whole
  subst whole
  obtain ⟨x, steps0, kids⟩ := begins
  have kids : front ++ [sel] = .node "pbase" [.leaf x] :: steps0 := kids
  obtain ⟨steps, rfl⟩ : ∃ steps, front = .node "pbase" [.leaf x] :: steps := by
    cases front with
    | nil =>
      have head : sel = .node "pbase" [.leaf x] := (List.cons.inj kids).1
      subst head
      rcases form with ⟨_, _, form, _⟩ | ⟨_, _, _, form⟩ <;> cases form
    | cons a rest => exact ⟨rest, by rw [(List.cons.inj kids).1]⟩
  clear kids
  have source : mv.written (placeExpr (.node "place" (.node "pbase" [.leaf x] :: steps ++ [sel] ++ [last']))) =
      placeExpr (mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [sel] ++ [last']))) :=
    (written_expr (.node "atom" [.node "place" (.node "pbase" [.leaf x] :: steps ++ [sel] ++ [last'])])).trans
      (congrArg atomExpr (written_single _))
  rw [back, source] at mem
  have fit : Each Fit (mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [sel] ++ [last']))) :=
    ((typed_fit prem.reads hf _ mem).kid
      (k := .node "atom" [mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [sel] ++ [last']))])
      List.mem_cons_self).kid List.mem_cons_self
  obtain ⟨_, suffix, shape, _⟩ := place_shape (x := x) (steps := steps ++ [sel] ++ [last']) held_ fit rfl
  obtain ⟨s0, fit0, le, he, all⟩ := typed_root prem.reads hf _ mem
  have selector : mayBeSelector (mv.written sel) = true := by
    have parts := suffix_kids (m := mv) (suffix sel (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
    unfold mayBeSelector
    rcases form with ⟨u, w, form, named⟩ | ⟨u, a, c, form⟩
    · rw [parts, form, List.map_cons, List.map_cons, List.map_nil, written_leaf, written_leaf]
      show (w.text == "all") = true
      rw [named]
      rfl
    · obtain ⟨as, atom_⟩ := node_of (q := "atom") (written_prod held_ (.node "atom" a)) (by decide)
      rw [parts, form, List.map_cons, List.map_cons, List.map_cons, List.map_nil, written_leaf, written_leaf, atom_]
      rfl
  have named : isNamedStep (mv.written last') = true := by
    have parts := suffix_kids (m := mv) (suffix last' (List.mem_append_right _ List.mem_cons_self))
    unfold isNamedStep
    rw [parts, two, List.map_cons, List.map_cons, List.map_nil, written_leaf, written_leaf]
  have within : mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [sel])) ∈
      selectedRuns (mv.written (.node "place" (.node "pbase" [.leaf x] :: steps ++ [sel] ++ [last']))) := by
    rw [written_node (p := "place") (by decide) (by decide), written_node (p := "place") (by decide) (by decide)]
    generalize Tree.node "pbase" [.leaf x] :: steps = before
    refine mem_selectedRuns.2 ⟨before.length, ?_, ?_, ?_, ?_⟩
    · show _ < (List.map mv.written _).length
      rw [List.length_map, List.length_append, List.length_append]
      simp only [List.length_cons, List.length_nil]
      omega
    · show ((List.map mv.written (before ++ [sel] ++ [last']))[before.length]?).any _ = true
      rw [List.getElem?_map, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact selector
    · show ((List.map mv.written (before ++ [sel] ++ [last']))[before.length + 1]?).any _ = true
      rw [List.getElem?_map, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact named
    · show Tree.node "place" _ = .node "place" ((List.map mv.written _).take _)
      rw [← List.map_take, List.take_left' (by simp)]
  rw [back, written_borrow]
  exact all _ (selected_typed fit0 le he (x := x) (steps := (steps ++ [sel] ++ [last']).map mv.written)
    (by rw [shape] <;> rfl) within).1

end DescribeProof
end Kernel
