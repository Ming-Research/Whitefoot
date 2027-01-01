module

public import Whitefoot.DescribeProof.Expressions.FoundBefore
public import Whitefoot.DescribeProof.Expressions.RunFormalRoots
public import Whitefoot.DescribeProof.Expressions.RunSlices

/-!
# Slicing storage below a reference (#2272)

A run of `r.part` or of `r[i..j][k]` is formed by a projection of the reference and a slice
of what the projection gives. The walk found the storage before the endpoints. It is carried
to the cut after them, where the reference's selected target names it
(`RunActsOf.of_projected`). The type of the storage is the one the steps lead to
(`projected_path_type`), and so is the one the range step is taken from, whether the base
starts at a binding or goes on from a range of its own (`RunActsOf.projected_cell`).
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

/-! ## The type below the reference -/

/-- A formed projection of the selected target has the type that the path leads to from what
the reference refers to. -/
theorem projected_path_type {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {v : SValuation} {s : Store}
    {idx : String → Option Int} {name ref : String} {path : SPath} {tr ty base : σ.Ty} {t : RefTarget} {h : Held} {p : Place}
    (formed : (Act.refPart name ref path tr).formedIn st = true) (nonempty : path ≠ [])
    (notCount : ty ≠ σ.int 64 false) (refers : σ.referent tr = some ty)
    (src : (st.tyOf (st.canon ref)).bind σ.referent = some base)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (at_ : targetAt σ st v s t h base = true)
    (sel : selectedPlace σ s idx base h (path.canonical st.canon) = some p) : pathTy σ base path = some ty := by
  have mem : t ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (show t ∈ (st.targetsOf st.nodes.length ref).filter
      (RefTarget.selected v (evalAll σ v st)) by rw [one]; exact List.mem_cons_self)).1
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, each⟩ := formed
  obtain ⟨raw, isRaw, placed⟩ := (Option.any_eq_true _ _).1
    (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each t mem)).2
  have fit := PartSourceTyped.of_target (path := path.canonical st.canon) laws src at_
    (fun nil => nonempty (StateProof.canonical_nil nil)) sel base src
  unfold State.partTarget at isRaw
  obtain ⟨_, _, eqRaw⟩ := Option.map_eq_some_iff.1 isRaw
  cases cap : t.capture with
  | plain =>
    rw [cap] at fit eqRaw
    dsimp only at eqRaw
    subst eqRaw
    obtain ⟨v0, rootTy, root, rootType, prefixTy⟩ := fit
    have ok : st.referencePath t.root (t.path ++ path) tr = true := placed
    obtain ⟨_, v1, _, _, _, _, _, root1, node, full, target, same⟩ := referencePath_spec ok
    obtain rfl := Option.some.inj (root.symm.trans root1)
    obtain rfl := Option.some.inj (rootType.symm.trans (tyOf_of_node? node))
    obtain rfl := laws.same_ty _ _ same
    obtain rfl := Option.some.inj (target.symm.trans refers)
    rw [RootTypes.pathTy_append, prefixTy] at full
    exact full
  | element par below =>
    rw [cap] at fit eqRaw
    dsimp only at eqRaw
    subst eqRaw
    obtain ⟨parentTy, sourceTy, prefixTy⟩ := fit
    unfold State.placeFormed at placed
    dsimp only at placed
    have full := HeldReferences.any_typed laws (Bool.and_eq_true_iff.mp placed).2 refers
    unfold State.placeTy at full
    dsimp only at full
    rw [sourceTy, Option.bind_some] at full
    split at full
    · exact False.elim (notCount (Option.some.inj full.symm))
    · rw [RootTypes.pathTy_append, prefixTy] at full
      exact full
  | _ =>
    rw [cap] at eqRaw
    dsimp only at eqRaw
    subst eqRaw
    unfold State.placeFormed at placed
    dsimp only at placed
    rw [Bool.and_eq_true] at placed
    exact HeldReferences.any_typed laws
      (HeldReferences.element_typed placed.2 rfl src (HeldReferences.selected_written laws sel)) refers

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
  {name x lo hi : String} {ty base : (R.setting src).Ty}
  {later : List (Act (R.setting src))} {tc : TypeCells (R.setting src).Ty} {z u : Int}

/-- The range step of a run below a reference is taken from the type that the steps lead to
from what the reference refers to. Where the base goes on from a range of its own, those are
the steps after the subscript of an element. -/
theorem RunActsOf.projected_cell (given : OperandPremises env start received m prior s f K fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form : List (Act (R.setting src))}
    {at1 : PlaceAt} {made : RunSource} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (through : at1.through = some x) {refTy first : (R.setting src).Ty}
    (range : RootTypes.HasRun ((st.applyAll bs).applyAll (ls ++ us)) x refTy → ∃ i tail, at1.path = .index i :: tail)
    (type : ((st.applyAll bs).applyAll (ls ++ us)).tyOf (((st.applyAll bs).applyAll (ls ++ us)).canon x) = some refTy)
    (refers : (R.setting src).referent refTy = some first)
    (leads : pathTy (R.setting src) first at1.path = some base)
    (cells : (R.setting src).rangeCells = some tc) :
    ∀ sub, (R.params src).subscript (R.source src) run.step = some sub → tc.subscript base = sub := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨baseTy, tc', mode, expr, cells', kind, _⟩ := source_cases parts.source
  obtain rfl := Option.some.inj (cells.symm.trans cells')
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  have quietBase : Formed.Rootless bs := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have quietEnds : Formed.Rootless (ls ++ us) := fun act inside => (List.mem_append.1 inside).elim
    ((Formed.walks_rootless rd fuel).atom _ _ _ parts.lower act) ((Formed.walks_rootless rd fuel).atom _ _ _ parts.upper act)
  have found := parts.base
  cases fuel with
  | zero => unfold placeActs at found; cases found
  | succ fuel =>
  obtain ⟨y, r, steps, kids, scope, ways⟩ := place_cases found
  rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, s0, rest, tail, rfl, word, walk, read, _, goes, _⟩ |
    ⟨above, s1, rest, run1, as, made1, tail, rfl, each, ranged, forms, runs, walk, eq, _, goes, _⟩
  · cases through.symm.trans none_
  · -- The reference is what a binding holds.
    have named : name ++ " reference" = x := Option.some.inj (goes.symm.trans through)
    subst named
    subst read
    have as_ := RootTypes.steps_as _ _ _ _ _ walk
    obtain ⟨one, more⟩ := RootTypes.formed_cons (a := .read (name ++ " reference") r [])
      (as := tail ++ ((ls ++ us) ++ (form ++ later))) formed
    obtain ⟨tr, tr', root, whole, value⟩ := RootTypes.value_read prem.laws (wellFormed_iff.1 wf) one
    have sameTy := Option.some.inj (show some tr = some tr' from whole)
    subst tr'
    have next := (transfersExtend _ (fun _ _ => false) prem.laws).2.1 _ _ wf one
    have quiet : Formed.Rootless (tail ++ (ls ++ us)) := fun act inside => (List.mem_append.1 inside).elim
      (fun own => quietBase act (List.mem_cons_of_mem _ own)) (quietEnds act)
    have whole : (st.perform (.read (name ++ " reference") r [])).actsFormed
        ((tail ++ (ls ++ us)) ++ (form ++ later)) = true := by
      rw [List.append_assoc]
      exact more
    have ok := (RootTypes.formed_append whole).1
    have kept := type_kept prem.laws next.2 ok quiet (x := name ++ " reference") value
    rw [State.applyAll_append] at kept
    have same : tr = refTy := Option.some.inj (kept.symm.trans type)
    subst same
    exact (edge.run_base_types prem.accepts prem.reads prem.laws given.fn_ listed is borrowed mem origin
      kids (into := true) ⟨(reached_held word as_).1, as_⟩ (base := first) (t := base)
      (fun B rooted => by rw [(rooted _ _ scope).1 _ root]; exact refers) leads expr cells kind).2
  · -- The reference is to a range of the same place, and a subscript selects its element.
    have named : name ++ " run" = x := Option.some.inj (goes.symm.trans through)
    subst named
    subst eq
    obtain ⟨formedBase, others⟩ := RootTypes.formed_append formed
    obtain ⟨formedEnds, _⟩ := RootTypes.formed_append others
    obtain ⟨formedRun, formedTail⟩ := RootTypes.formed_append formedBase
    have wf1 := wellFormed_iff.1 wf
    obtain ⟨ty1, type1, has⟩ := RootTypes.run_value prem.laws runs wf1 formedRun
    have has := has.keep (RootTypes.keeps_acts prem.laws (RootTypes.applyAll_wf prem.laws wf1 formedRun) formedTail)
    rw [← State.applyAll_append] at has
    have has := has.keep (RootTypes.keeps_acts prem.laws (RootTypes.applyAll_wf prem.laws wf1 formedBase) formedEnds)
    have same : ty1 = refTy := Option.some.inj (has.1.symm.trans type)
    subst same
    obtain ⟨i, rest1, path⟩ := range has
    have as_ := RootTypes.steps_as _ _ _ _ _ walk
    rw [path] at as_ leads
    obtain ⟨k, rest2, rfl, step⟩ := steps_indexed as_
    obtain ⟨mv, atoms, rfl, namesBound⟩ := reading_scope prem.reads hf listed
    obtain ⟨more, whole⟩ := run_whole prem.reads hf atoms is borrowed mem
    obtain ⟨_, based, prodStep, _⟩ := run_seen prem.reads hf atoms is borrowed mem
    have based : (q, atomExpr (mv.written (.node "atom" [run.base]))) ∈ typedExprs fn := by
      rw [← RootTypes.written_expr]
      exact based
    have typed : (q, placeExpr (mv.written run.base)) ∈ typedExprs fn := by
      rw [RootTypes.written_single] at based
      exact based
    have fit : RootTypes.Each RootTypes.Fit (mv.written run.base) :=
      ((RootTypes.typed_fit prem.reads hf _ typed).kid (k := .node "atom" [mv.written run.base]) List.mem_cons_self).kid
        List.mem_cons_self
    obtain ⟨own, suffix, baseW, free⟩ := RootTypes.place_shape atoms fit kids
    obtain ⟨here, _⟩ := namesBound _ _ free scope
    obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read prem.reads hf
    have prod : run.base.prod = "place" := congrArg Tree.prod own
    have isAbove : ∀ k' ∈ above, k'.prod = "psuffix" := fun k' inside =>
      suffix k' (List.mem_append_left _ inside)
    have isRun : s1.prod = "psuffix" := suffix s1 (List.mem_append_right _ List.mem_cons_self)
    have isNext : k.prod = "psuffix" :=
      suffix k (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have isRest : ∀ k' ∈ rest2, k'.prod = "psuffix" := fun k' inside =>
      suffix k' (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)))
    rw [prod] at forms runs type1
    have base1 : run1.base = .node "place" (.node "pbase" [.leaf y] :: above) := by
      rw [RootTypes.run_base forms]
      show Tree.node "place" ((Tree.node "pbase" [.leaf y] :: above) ++ [s1]).dropLast = _
      rw [List.dropLast_concat]
    obtain ⟨held', path', reach⟩ := RootTypes.run_below runs base1 each
    obtain ⟨run', forms'⟩ := RootTypes.run_written (q' := "place") atoms isRun forms
    have made_ : mv.written (.node "place" (.node "pbase" [.leaf y] :: (above ++ [s1]))) =
        .node "place" (.node "pbase" [.leaf y] :: (above.map mv.written ++ [mv.written s1])) := by
      rw [RootTypes.written_node (p := "place") (by decide) (by decide), List.map_cons, RootTypes.written_base,
        List.map_append] <;> rfl
    have borrow : (R.stateParams src).exprTy fn q (borrowOf (.node "place"
        (.node "pbase" [.leaf y] :: (above.map mv.written ++ [mv.written s1])))) = some ty1 := by
      rw [← made_, ← RootTypes.written_borrow, ← reading_types listed]
      exact type1
    have wholeKids : (Tree.node "place" ((mv.written run.base).kids ++ mv.written run.step :: more)).kids =
        .node "pbase" [.leaf y] :: (above.map mv.written ++ mv.written s1 :: mv.written k ::
          (rest2.map mv.written ++ mv.written run.step :: more)) := by
      show (mv.written run.base).kids ++ mv.written run.step :: more = _
      rw [baseW]
      show Tree.node "pbase" [.leaf y] :: ((above ++ s1 :: k :: rest2).map mv.written) ++ mv.written run.step :: more = _
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    obtain ⟨t', el', refers', element', _, selects⟩ := RootTypes.run_steps prem.reads prem.laws hf map whole (x := y)
      (above := above.map mv.written) (s := mv.written s1) (next := mv.written k)
      (more := rest2.map mv.written ++ mv.written run.step :: more) (path := path') (run := run') (i := i) wholeKids here
      (fun k' inside => by
        obtain ⟨k0, mem0, rfl⟩ := List.mem_map.1 inside
        exact (RootTypes.range_written atoms (isAbove k0 mem0)).trans (each k0 mem0))
      ((RootTypes.range_written atoms isRun).trans ranged) (reach.written atoms isAbove) forms'
      (step.written atoms isNext) borrow
    obtain rfl := Option.some.inj (refers.symm.trans refers')
    have leads : pathTy (R.setting src) el' rest1 = some base := by
      simp only [pathTy, element', Option.bind_some] at leads
      exact leads
    have below : RootTypes.Below rest2 false rest1 := ⟨(reached_own as_.2).1, as_.2⟩
    have asW := RootTypes.Below.written atoms isRest below
    intro sub cell
    obtain ⟨o, p, shape, run_⟩ := borrowed_shape borrowed
    obtain ⟨inside, o', others, d, stepKids, last⟩ := run_step run_
    have rangeStep : hasNode run.step.kids "range_tail" = true := by
      unfold hasNode
      rw [stepKids]
      exact List.any_eq_true.2
        ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some last)), rfl⟩
    have rangeW := (RootTypes.range_written atoms prodStep).trans rangeStep
    have kidsW : (mv.written run.step).kids = .leaf o' :: mv.written run.lo :: others.map mv.written := by
      rw [RootTypes.suffix_kids prodStep, stepKids, List.map_cons, List.map_cons, RootTypes.written_leaf]
    have cellW : (R.params src).subscript (R.source src) (mv.written run.step) = some sub := by
      have placed := ((origin.kid (u := .node "atom" [.node "borrow_expr" [o, p]])
        (by rw [shape]; exact List.mem_cons_self)).kid (u := .node "borrow_expr" [o, p]) List.mem_cons_self).kid
          (u := p) (List.mem_cons_of_mem _ List.mem_cons_self)
      exact (placed.cell prem.reads hf inside prodStep).trans cell
    have cut := steps_range kidsW rangeW (rest2.map mv.written) selects asW.2 leads sub cellW
    rw [ite_eq_left rangeW] at cut
    obtain ⟨tc2, cells2, same⟩ := cut
    obtain rfl := Option.some.inj (cells.symm.trans cells2)
    exact same

/-! ## The run -/

/-- A run whose storage the acts do not name below a root is sliced from the reference, or
from what the acts project of it where steps follow the reference. -/
theorem RunActsOf.sliced {σ : StateSetting} {rd : ActReads σ} {name lo hi : String} {fuel : Nat} {run : RunBorrow}
    {e : Tree} {bs ls us form : List (Act σ)} {at1 : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form) (place : made.place = none) :
    ∃ parent, made.parent = some parent ∧
      ((at1.path = [] ∧
          form = [.slice name (name ++ " length") parent made.mode lo hi ty (.sub (.name hi) (.name lo))]) ∨
        (at1.path ≠ [] ∧ at1.root = none ∧ ∃ tr, form = [.refPart ("%" ++ name ++ " base") parent at1.path tr,
          .slice name (name ++ " length") ("%" ++ name ++ " base") made.mode lo hi ty (.sub (.name hi) (.name lo))])) := by
  obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
  have forms := parts.forms
  cases forms with
  | known _ _ some_ => cases place.symm.trans some_
  | part parent _ from_ empty =>
    refine ⟨parent, from_, .inl ⟨?_, rfl⟩⟩
    rcases ways with ⟨_, nil, _⟩ | ⟨_, ⟨_, _, some_, _⟩ | ⟨_, _, _, _, _, _, some_⟩ | ⟨_, _, below, _⟩⟩
    · exact nil
    · cases place.symm.trans some_
    · cases place.symm.trans some_
    · exact below.symm.trans empty
  | below parent tr _ from_ steps _ =>
    rcases ways with ⟨_, _, nil, _⟩ | ⟨_, ⟨_, _, some_, _⟩ | ⟨_, _, _, _, _, _, some_⟩ | ⟨unknown, _, below, _⟩⟩
    · exact (steps nil).elim
    · cases place.symm.trans some_
    · cases place.symm.trans some_
    · rw [below] at steps ⊢
      exact ⟨parent, from_, .inr ⟨steps, unknown, tr, rfl⟩⟩

/-- The acts that form a run of a place below a reference are taken, and form the run the
row makes. -/
theorem RunActsOf.of_projected (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src)) (settles : PayloadsSettled R src f rd)
    (targets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    (versions : VersionsHeld R src m prior s f) (tagged : PartsTagged R src m prior s f)
    (slotted : SlicesSlotted R src m prior s f)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form : List (Act (R.setting src))}
    {at1 : PlaceAt} {made : RunSource} {above : List Tree} {h : Held}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {b c0 : ArrivalAt (R.setting src)} {held out0 : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (first : ActsTaken (R.setting src) st bs b c0 held out0)
    (below : belowSteps above = reachedSteps (run.base.kids.drop 1))
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h)
    (rowBase : ∃ recorded, InRow R src m prior s f recorded ((ls ++ us) ++ (form ++ later)) (st.applyAll bs) c0 out0)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 a out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) a out)
    (parent : made.parent = some x) (nonempty : at1.path ≠ []) (unknown : at1.root = none)
    {tr : (R.setting src).Ty}
    (shape : form = [.refPart ("%" ++ name ++ " base") x at1.path tr,
      .slice name (name ++ " length") ("%" ++ name ++ " base") made.mode lo hi ty (.sub (.name hi) (.name lo))])
    (stand : EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) a out)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) a v) :
    NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi a out h ∧
      ∀ result, z.toNat ≤ u.toNat →
        RunMade ((R.params src).subscript (R.source src) run.step) a.store z u h result →
          RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name result a out := by
  subst shape
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have goes := parent_through parts.source parent
  have cut := parts.through_ends given is borrowed mem origin edge placed first ends row parent
  obtain ⟨_, empties⟩ := parts.parent_cut given is borrowed mem origin edge placed first goes
  have quiet : Formed.Rootless bs := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have placedEnds := (placed.after first quiet).after ends fun act inside => (empties act inside).1
  have edge0 := onEdge_after edge first
  have edgeEnds : Kernel.OnEdge R src m prior s f
      (.refPart ("%" ++ name ++ " base") x at1.path tr ::
        .slice name (name ++ " length") ("%" ++ name ++ " base") made.mode lo hi ty (.sub (.name hi) (.name lo)) :: later)
      ((st.applyAll bs).applyAll (ls ++ us)) a out := onEdge_after edge0 ends
  obtain ⟨v0, holds0, covers0⟩ := input
  obtain ⟨kp, rfl⟩ : ∃ kp : KeyedPlace, h = kp.borrowed := by
    obtain ⟨_, _, _, _, _, w, hw, cw, _, _⟩ := operands_after given edge0 ends empties placedEnds holds0 covers0
    rcases says w hw cw with ⟨_, _, _, empty, _⟩ | ⟨kp, same, _⟩
    · exact (nonempty empty).elim
    · exact ⟨kp, same⟩
  -- The base is in use at its own cut, so the walk's steps lead to one place there.
  obtain ⟨wellStart, formedStart⟩ := edge.formed prem.accepts prem.reads prem.laws
  obtain ⟨typeBase, typedBase⟩ := made_typed prem.laws wellStart (RootTypes.formed_append formedStart).1 quiet
    ((place_made parts.base).2 x goes)
  obtain ⟨wellBase, formedBase⟩ := edge0.formed prem.accepts prem.reads prem.laws
  have useEnds := cut.use
  have use : at1.InUse (st.applyAll bs) ((ls ++ us) ++ ([.refPart ("%" ++ name ++ " base") x at1.path tr,
      .slice name (name ++ " length") ("%" ++ name ++ " base") made.mode lo hi ty (.sub (.name hi) (.name lo))] ++ later)) := by
    refine ⟨fun none_ => (Option.some_ne_none x (goes.symm.trans none_)).elim,
      useEnds.2.1.imp_right fun ⟨act, inside, rest⟩ => ⟨act, List.mem_append_right _ inside, rest⟩, fun none_ y goes' => ?_⟩
    have same : x = y := Option.some.inj (goes.symm.trans goes')
    rw [← same]
    exact placesKnown_before prem.laws wellBase (RootTypes.formed_append formedBase).1 typedBase (useEnds.2.2 none_ x goes)
  obtain ⟨basePlace, walked⟩ := base_walked given is borrowed mem origin
  have found : FoundCut R src m prior s f fn rd q written run.base at1
      ((ls ++ us) ++ ([.refPart ("%" ++ name ++ " base") x at1.path tr,
        .slice name (name ++ " length") ("%" ++ name ++ " base") made.mode lo hi ty (.sub (.name hi) (.name lo))] ++ later))
      (st.applyAll bs) c0 out0 :=
    ⟨basePlace, walked, ⟨name, fuel, bs, st, b, held, parts.base, edge, placed, first, rfl⟩, rowBase⟩
  -- What the reference has at the cut after the endpoints.
  have each : ∀ v, out v → CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) a v →
      ∃ g refTy start_, contentIn (evalAll (R.setting src) v ((st.applyAll bs).applyAll (ls ++ us)))
          (((st.applyAll bs).applyAll (ls ++ us)).canon x) = some g ∧
        ((st.applyAll bs).applyAll (ls ++ us)).tyOf (((st.applyAll bs).applyAll (ls ++ us)).canon x) = some refTy ∧
        (R.setting src).referent refTy = some start_ ∧
        RefKnown (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) a v x g start_ ∧
        selectedPlace (R.setting src) a.store
          (contentIndex (evalAll (R.setting src) v ((st.applyAll bs).applyAll (ls ++ us)))) start_ g
          (at1.path.canonical ((st.applyAll bs).applyAll (ls ++ us)).canon) = some kp.place ∧
        at1.Is ((st.applyAll bs).applyAll (ls ++ us)) a v kp.place := by
    intro v holds covers
    obtain ⟨_, _, _, _, _, w, hw, cw, _, after⟩ := operands_after given edge0 ends empties placedEnds holds covers
    rcases says w hw cw with ⟨_, _, _, empty, _⟩ | ⟨other, same, reached⟩
    · exact (nonempty empty).elim
    have eq : other = kp := by
      cases kp
      cases other
      unfold KeyedPlace.borrowed at same
      cases same
      rfl
    rw [eq, below] at reached
    obtain ⟨g, content, steps⟩ : ∃ g, contentIn (evalAll (R.setting src) w (st.applyAll bs)) ((st.applyAll bs).canon x) = some g ∧
        ((∃ p ks, g = .ref p ks ∧ StepsSay (R.params src) (R.source src) { place := p, keys := ks }
            (reachedSteps (run.base.kids.drop 1)) at1.path (st.applyAll bs) c0 w kp) ∨
          ∃ rb es ks, g = .range rb es ks ∧ ElementSays (R.params src) (R.source src) es ks
            (reachedSteps (run.base.kids.drop 1)) at1.path (st.applyAll bs) c0 w kp) := by
      rcases reached with ⟨_, none_, _⟩ | ⟨y, goes', ⟨p, ks, content, steps⟩ | ⟨rb, es, ks, content, steps⟩⟩
      · cases goes.symm.trans none_
      all_goals
        cases Option.some.inj (goes.symm.trans goes')
      · exact ⟨_, content, .inl ⟨p, ks, rfl, steps⟩⟩
      · exact ⟨_, content, .inr ⟨rb, es, ks, rfl, steps⟩⟩
    obtain ⟨refTy, start_, B⟩ := ref_base given targets measured settles P found goes use hw cw
      (fun empty => (nonempty empty).elim) reached content
    obtain ⟨selected, _⟩ := B.found prem.laws (kp := kp) steps
    have known : FormsProof.Known (st.applyAll bs) x := RootTypes.known_of_ty (st := st.applyAll bs) (x := x) B.type
    have has_ := has_of_tyOf B.type
    have contentEnds : contentIn (evalAll (R.setting src) v ((st.applyAll bs).applyAll (ls ++ us)))
        (((st.applyAll bs).applyAll (ls ++ us)).canon x) = some g := by
      rw [after.carried.names x known, after.carried.content has_]
      exact content
    have typeEnds : ((st.applyAll bs).applyAll (ls ++ us)).tyOf (((st.applyAll bs).applyAll (ls ++ us)).canon x) =
        some refTy := by
      rw [after.carried.names x known, after.carried.type has_]
      exact B.type
    have there := P.live.typed cut v holds covers g refTy start_ contentEnds typeEnds B.refers
    have selectedEnds := selected_kept after (fun y inside => by
      obtain ⟨_, offset, _⟩ := reached.offsets y inside
      exact tyOf_of_node (node_of_content offset)) there selected
    obtain ⟨_, here⟩ := selected_present prem.laws there selectedEnds
    obtain ⟨known, names⟩ := through_named given targets P cut (front := at1.path) (more := [])
      (List.append_nil _).symm nonempty holds covers contentEnds typeEnds B.refers selectedEnds here
    refine ⟨g, refTy, start_, contentEnds, typeEnds, B.refers, known, selectedEnds, ⟨fun r root => ?_, fun y goes' => ?_⟩⟩
    · rw [unknown] at root
      cases root
    · have same : x = y := Option.some.inj (goes.symm.trans goes')
      rw [← same]
      exact names.2 x rfl
  have walk : ∀ v, out v → CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) a v →
      Reached (R.params src) (R.source src) f.readAct at1 (belowSteps above) ((st.applyAll bs).applyAll (ls ++ us)) a v kp ∧
        at1.Is ((st.applyAll bs).applyAll (ls ++ us)) a v kp.place := fun v holds covers =>
    ⟨parts.projected_at_ends given is borrowed mem origin edge placed first says ends parent nonempty v holds covers,
      (each v holds covers).elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.2.2.2.2.2⟩
  -- The types of the storage and of the slice.
  obtain ⟨mv, atoms, back, types, _⟩ := reading_written prem.reads hf listed
  obtain ⟨target, cell, resultTy, element, ordinary⟩ := run_referent prem.reads hf atoms is borrowed
    (by rw [← back]; exact mem) ((types e).symm.trans parts.type)
  obtain ⟨_, tc, _, _, cells, _⟩ := source_cases parts.source
  obtain ⟨wellEnds, formedEnds⟩ := edgeEnds.formed prem.accepts prem.reads prem.laws
  obtain ⟨part, rest⟩ := RootTypes.formed_cons formedEnds
  obtain ⟨baseTy, refers, _, _, elems0⟩ := projected_slice_types prem.laws wellEnds part
    (RootTypes.formed_cons rest).1 cells resultTy element
  have notCount : baseTy ≠ (R.setting src).int 64 false := by
    intro eq
    rw [eq, prem.laws.int_no_element] at elems0
    cases elems0
  obtain ⟨g, refTy, start_, content, type, refers0, known, selected, _⟩ := each v0 holds0 covers0
  have leads : pathTy (R.setting src) start_ at1.path = some baseTy := by
    obtain ⟨_, one, resolves⟩ := known.selected
    exact projected_path_type prem.laws part nonempty notCount refers (by rw [type, Option.bind_some]; exact refers0) one
      resolves selected
  have there : ∀ t, (R.setting src).referent tr = some t → ReferentThere (R.setting src) a.store t kp.borrowed := by
    intro t refers1
    obtain rfl := Option.some.inj (refers.symm.trans refers1)
    exact HeldReferences.typed_selection prem.laws kp.keys selected (by rw [pathTy_canonical]; exact leads) known.there
  have tags : ∀ v, out v → CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) a v → ∀ t,
      (((st.applyAll bs).applyAll (ls ++ us)).targetsOf ((st.applyAll bs).applyAll (ls ++ us)).nodes.length x).filter
        (RefTarget.selected v (evalAll (R.setting src) v ((st.applyAll bs).applyAll (ls ++ us)))) = [t] →
      ∀ d, ((st.applyAll bs).applyAll (ls ++ us)).formal? t.root = some d →
        tagsAlike (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) v a t.root (some (.ref kp.place [])) = true := by
    intro v holds covers t one _ _
    obtain ⟨⟨t', one', leads'⟩, _⟩ := (walk v holds covers).2.2 x goes
    rw [one] at one'
    cases one'
    obtain ⟨among, chosen⟩ := List.mem_filter.1 (show t ∈
      (((st.applyAll bs).applyAll (ls ++ us)).targetsOf ((st.applyAll bs).applyAll (ls ++ us)).nodes.length x).filter
        (RefTarget.selected v (evalAll (R.setting src) v ((st.applyAll bs).applyAll (ls ++ us)))) by
          rw [one]; exact List.mem_cons_self)
    exact tagged edgeEnds v holds covers t among chosen kp.place leads'
  have whole : st.applyAll (bs ++ (ls ++ us)) = (st.applyAll bs).applyAll (ls ++ us) := State.applyAll_append _ _ _
  have facts := parts.projected_facts given targets P (parent := x) (kp := kp) (steps := belowSteps above) (later := later)
    (ref := "%" ++ name ++ " base") (len := name ++ " length") (mode := made.mode) (tr := tr)
    (by rw [List.append_assoc]; exact edge) (first.append ends) (by rw [whole]; exact cut) nonempty rfl cells resultTy element
    there (by rw [whole]; exact walk) (by rw [whole]; exact tags)
  dsimp only at facts
  rw [whole] at facts
  obtain ⟨mid, baseTy', took, refers', bound, kind, elems, at_⟩ := facts
  obtain rfl := Option.some.inj (refers.symm.trans refers')
  have same := parts.projected_cell given is borrowed mem origin edge goes (fun run_ => by
    rcases (walk v0 holds0 covers0).1 with ⟨_, none_, _⟩ | ⟨y, goes', ⟨p, ks, content', _⟩ |
      ⟨_, _, _, _, _, _, i, tail, _, _, _, path, _⟩⟩
    · cases goes.symm.trans none_
    · cases Option.some.inj (goes.symm.trans goes')
      cases Option.some.inj (content.symm.trans content')
      exact (run_holds_run wellEnds run_ known.selected).elim
    · exact ⟨i, tail, path⟩) type refers0 leads cells
  obtain ⟨_, _, words⟩ := ends_at_cut given is borrowed mem parts.lower parts.upper edge stand
  exact RunForm.storage_slice given versions slotted (pre := [.refPart ("%" ++ name ++ " base") x at1.path tr])
    (later := later) (len := name ++ " length") (ref := "%" ++ name ++ " base") (mode := made.mode) (p := kp.place)
    (ks := kp.keys) parts.forms edgeEnds took words bound cells kind elems resultTy element ordinary at_ same
    (P.captures cut.stands)

#print axioms projected_path_type
#print axioms RunActsOf.projected_cell
#print axioms RunActsOf.of_projected

end Kernel.DescribeProof
