module

public import Whitefoot.DescribeProof.Expressions.RunSlices
public import Whitefoot.DescribeProof.Expressions.SpotBases

/-!
# A run below a reference to one place strictly below a root (#2272)

Where the source fixes what the base's reference refers to as the end of a path below a root,
the act that forms the run names it below that root, by this path and the steps after the
reference (`RunActsOf.spotted`). `RunActsOf.of_spot` is what the walk of a run asks of this
act. At the base's cut the two paths together lead to the place found (`spot_base`). After
the endpoints an ordinary root still has its value (`DividedRootsHeld`), so the run is one of
that storage (`RunActsOf.of_storage`), and below a parameter's referent it is one of what the
parameter captured (`RunActsOf.of_captured`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend RootTypes

/-- The shape of a run's acts where the acts go to the place from a root they do not reach it
by. -/
theorem RunActsOf.spotted {σ : StateSetting} {rd : ActReads σ} {name lo hi : String} {fuel : Nat} {run : RunBorrow}
    {e : Tree} {bs ls us form : List (Act σ)} {at1 : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form) (none_ : made.parent = none)
    (nowhere : at1.root = none) {named : String × SPath} (place : made.place = some named) :
    ∃ x r s0 t0 rest tail rp baseTy tc mode, run.base.kids = .node "pbase" [.leaf x] :: s0 :: rest ∧
      List.lookup x.text rd.names = some r ∧ s0.kids = [.leaf t0] ∧ RootTypes.Below (s0 :: rest) true at1.path ∧
      reachedSteps (run.base.kids.drop 1) = rest ∧ belowSteps (run.base.kids.drop 1) = rest ∧
      belowSteps (reachedSteps (run.base.kids.drop 1)) = rest ∧ rd.referent r = none ∧ rd.place r = some rp ∧
      at1.referent = some rp ∧ rp.run = false ∧ rp.path.contains (.index "*") = false ∧
      at1.through = some (name ++ " reference") ∧ bs = .read (name ++ " reference") r [] :: tail ∧
      rd.exprTy (.node "expr" [.node "atom" [run.base]]) = some baseTy ∧ σ.rangeCells = some tc ∧
      tc.rangeKind baseTy = some mode ∧
      form = [.formRange name (name ++ " length") rp.root (rp.path ++ at1.path) ty (.interval mode lo hi none)
        (.sub (.name hi) (.name lo))] := by
  obtain ⟨baseTy, tc, mode, exprTy, cells, kind, isMode, ways⟩ := source_cases parts.source
  obtain ⟨rp, refers, plain, off, goesTo⟩ : ∃ rp, at1.referent = some rp ∧ rp.path.contains (.index "*") = false ∧
      rp.run = false ∧ made.place = some (rp.root, rp.path ++ at1.path) := by
    rcases ways with ⟨_, _, _, ⟨_, _, parent⟩, _⟩ | ⟨_, ⟨_, root, _, _⟩ | ⟨_, _, rp, refers, plain, off, goesTo⟩ |
      ⟨_, _, _, _, _, parent⟩⟩
    · cases none_.symm.trans parent
    · cases nowhere.symm.trans root
    · exact ⟨rp, refers, plain, off, goesTo⟩
    · cases none_.symm.trans parent
  have isForm : form = [.formRange name (name ++ " length") rp.root (rp.path ++ at1.path) ty (.interval mode lo hi none)
      (.sub (.name hi) (.name lo))] := by
    have forms := parts.forms
    cases forms with
    | known root' path' place' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (place'.symm.trans goesTo))
      rw [none_, isMode]
    | part _ no _ _ => cases no.symm.trans place
    | below _ _ no _ _ _ => cases no.symm.trans place
  have found := parts.base
  cases fuel with
  | zero =>
    unfold placeActs at found
    cases found
  | succ fuel =>
    obtain ⟨x, r, steps, kids, scope, ⟨_, _, root, _, _⟩ | ⟨t, s, rest, tail, is_, word, walk, reads, root, goes, known⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, known⟩⟩ := place_cases found
    · cases nowhere.symm.trans root
    · have as_ := RootTypes.steps_as _ _ _ _ _ walk
      obtain ⟨first, steps_⟩ := reached_held word as_
      have steps_ : reachedSteps (run.base.kids.drop 1) = rest := by
        rw [kids, is_]
        exact steps_
      refine ⟨x, r, s, t, rest, tail, rp, baseTy, tc, mode, by rw [kids, is_], scope, word, ⟨first, as_⟩, steps_, ?_, ?_,
        root.symm.trans nowhere, known.symm.trans refers, refers, off, plain, goes, reads, exprTy, cells, kind, isForm⟩
      · have referent : (isReferentStep s || false) = true := first
        rw [Bool.or_false] at referent
        rw [kids, is_]
        show (if isReferentStep s = true then rest else s :: rest) = rest
        exact ite_eq_left referent
      · rw [steps_]
        exact below_own as_
    · obtain ⟨_, _, is_⟩ := Option.map_eq_some_iff.1 (known.symm.trans refers)
      rw [← is_] at off
      cases off

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The acts that form a run of a place through a reference to a place strictly below a root
are taken, and form the run the row makes. -/
theorem RunActsOf.of_spot (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src)) (settles : PayloadsSettled R src f rd)
    (runTargets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    (divided : DividedRootsHeld R src m prior s f) (versions : VersionsHeld R src m prior s f) {h : Held}
    {name lo hi : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form later : List (Act (R.setting src))} {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0) {above : List Tree}
    (of_ : above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1))
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h)
    (rowBase : ∃ recorded, InRow R src m prior s f recorded ((ls ++ us) ++ (form ++ later)) (st.applyAll bs) c0 out0)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out)
    {z u : Int} (stand : EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v)
    (none_ : made.parent = none) (nowhere : at1.root = none) {named : String × SPath} (place : made.place = some named) :
    NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi c out h ∧
      ∀ r, z.toNat ≤ u.toNat → RunMade ((R.params src).subscript (R.source src) run.step) c.store z u h r →
        RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name r c out := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have empties : EmptiesAll rd.names (ls ++ us) := fun act inside => (List.mem_append.1 inside).elim
    ((operands_empty rd fuel).atom _ _ _ parts.lower act) ((operands_empty rd fuel).atom _ _ _ parts.upper act)
  obtain ⟨x, r, s0, t0, rest, tail, rp, baseTy, tc, mode, kids, scope, word, as_, steps, belowWhole, belowOwn, unknown, known,
    fixes, one, plain, goes, reads, exprTy, cells, kind, isForm⟩ := parts.spotted none_ nowhere place
  have below : belowSteps above = rest := by
    rcases of_ with rfl | rfl
    · exact belowWhole
    · exact belowOwn
  subst isForm
  have fixed := spot_fixed (listed_wild listed) known plain
  have edge0 := onEdge_after edge base
  have edgeT := onEdge_after edge0 ends
  have rootless0 : Formed.Rootless bs := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have placedT := (placed.after base rootless0).after ends fun act mem => (empties act mem).1
  obtain ⟨tl, tu, words⟩ := ends_at_cut given is borrowed mem parts.lower parts.upper edge stand
  obtain ⟨isPlace, walked⟩ := base_walked given is borrowed mem origin
  -- The source types the run's base as the steps after the reference lead.
  have typeAt : ∀ {X tr t : (R.setting src).Ty}, st.rootTyOf r = some tr → (R.setting src).referent tr = some X →
      pathTy (R.setting src) X at1.path = some t → baseTy = t ∧
        ∀ sub, (R.params src).subscript (R.source src) run.step = some sub → tc.subscript t = sub := by
    intro X tr t root refers leads
    exact edge.run_base_types prem.accepts prem.reads prem.laws given.fn_ listed is borrowed mem origin kids (into := true)
      as_ (base := X) (t := t) (fun B rooted => by rw [(rooted _ _ scope).1 _ root]; exact refers) leads exprTy cells kind
  have ordinary : at1.path = [] → ∀ tr, st.rootTyOf r = some tr →
      (R.setting src).referent tr ≠ some ((R.setting src).int 64 false) := by
    intro empty tr root refers
    have same := (typeAt root refers ((congrArg (pathTy (R.setting src) _) empty).trans rfl)).1
    rw [same, prem.laws.int_no_range tc 64 false cells] at kind
    cases kind
  have found := fun u (hu : out0 u) (cu : CoversUnder (R.setting src) (st.applyAll bs) c0 u) =>
    spot_base given measured settles runTargets P isPlace walked kids scope word parts.base reads goes unknown known nowhere
      fixes one plain steps edge placed base rowBase ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
      (ActPath.UsedIn.after (fun a mem => parts.ends_quiet a mem _) (ActPath.UsedIn.head rfl)) ordinary hu cu
      below (says u hu cu)
  have offsetsOf : ∀ {S : State (R.setting src)} {u : SValuation},
      (∀ y ∈ SPath.subscripts at1.path, OffsetTyped S u y) →
        ∀ y ∈ SPath.subscripts (rp.path ++ at1.path), OffsetTyped S u y := by
    intro S u offsets y inside
    rw [subscripts_append, fixed, List.nil_append] at inside
    exact offsets y inside
  have based : ∀ ver base t, ((st.applyAll bs).applyAll (ls ++ us)).rootVer rp.root = some ver →
      ((st.applyAll bs).applyAll (ls ++ us)).tyOf ver = some base →
        pathTy (R.setting src) base (rp.path ++ at1.path) = some t → baseTy = t ∧
          ∀ sub, (R.params src).subscript (R.source src) run.step = some sub → tc.subscript t = sub := by
    intro ver base1 t version type leads
    obtain ⟨v, hv, cv⟩ := input
    obtain ⟨_, _, _, formals, _, u, hu, cu, _, after⟩ := operands_after given edge0 ends empties placedT hv cv
    obtain ⟨p0, _, _, _, _, _, _, _, _, _, _, _, root, refers, A, _⟩ := found u hu cu
    have version0 := version_after after A.placed (fun own => by
      obtain ⟨_, row⟩ := row
      obtain ⟨p1, W, at_p1, here⟩ := divided row ((formals rp.root).trans own) v hv cv
      have same : p1 = p0 := Option.some.inj (at_p1.symm.trans (by rw [after.carried.place]; exact A.placed))
      rw [← same]
      exact ⟨W, here⟩) A.version
    have sameVer := Option.some.inj (version.symm.trans version0)
    subst sameVer
    have sameTy := Option.some.inj (type.symm.trans
      ((after.carried.type (after.carried.version A.version)).trans A.type))
    subst sameTy
    rw [RootTypes.pathTy_append, A.leads, Option.bind_some] at leads
    exact typeAt root refers leads
  cases formal : ((st.applyAll bs).applyAll (ls ++ us)).formal? rp.root with
  | none =>
    refine parts.of_storage given is borrowed mem edgeT placedT words input (fun v holds covers => ?_) based cells kind
    obtain ⟨_, row⟩ := row
    obtain ⟨p1, W1, at_p1, here1⟩ := divided row formal v holds covers
    obtain ⟨_, _, _, formals, _, u, hu, cu, _, after⟩ := operands_after given edge0 ends empties placedT holds covers
    obtain ⟨p0, ver, base0, X, source, q0, w, more, t, part, ks, _, _, _, A, here, walk, there, typed, offsets, is_, bare, _⟩ :=
      found u hu cu
    have own0 := (formals rp.root).symm.trans formal
    have same : p1 = p0 := Option.some.inj (at_p1.symm.trans (by rw [after.carried.place]; exact A.placed))
    subst same
    obtain ⟨W, k, whole, at_, walk0, part0⟩ := A.walk fixed own0 here
    have same : W = W1 := Option.some.inj (whole.symm.trans (owned_filled after.store here1))
    subst same
    have isH : h = .ref ⟨p1.root, p1.path ++ (k ++ more)⟩ [] := by
      rw [is_, bare own0, at_]
      show Held.ref ⟨p1.root, (p1.path ++ k) ++ more⟩ [] = _
      rw [List.append_assoc]
    rw [isH]
    exact ⟨p1, ver, base0, t, W, part, k ++ more, storage_kept after (formals rp.root) own0 A.placed here1 A.version A.type
      (FormsProof.walk_join (walk0 _) part0 walk) (by rw [rel_at?_append, part0, Option.bind_some]; exact there) typed
      (offsetsOf offsets)⟩
  | some d =>
    have one_ := (RootTypes.formed_cons (edgeT.formed prem.accepts prem.reads prem.laws).2).1
    obtain ⟨t, type⟩ := Option.isSome_iff_exists.1 (place_captured rfl one_).1
    have formal0 : (st.applyAll bs).formal? rp.root = some d := by
      have formed := (RootTypes.formed_append (edge0.formed prem.accepts prem.reads prem.laws).2).1
      exact (BindingKeys.formal_after prem.laws rp.root (edge0.formed prem.accepts prem.reads prem.laws).1 formed
        fun act mem => (empties act mem).1).symm.trans formal
    have before : ∀ u, out0 u → CoversUnder (R.setting src) (st.applyAll bs) c0 u → ∃ e,
        formalPlace (R.setting src) (st.applyAll bs) u c0 rp.root (rp.path ++ at1.path) = some e ∧
          (∀ source, c0.capture d = some source → h = .ref e source.selectors) ∧
            ∀ y ∈ SPath.subscripts (rp.path ++ at1.path), OffsetTyped (st.applyAll bs) u y := by
      intro u hu cu
      obtain ⟨p0, ver, base0, X, source, q0, w, more, t, part, ks, _, _, _, A, here, walk, there, typed, offsets, is_, _,
        keys⟩ := found u hu cu
      refine ⟨⟨q0.root, q0.path ++ more⟩, ?_, fun source' capture => ?_, offsetsOf offsets⟩
      · unfold formalPlace
        simp only [formal0, A.version, A.type, A.passed d formal0, Option.bind_eq_bind, Option.bind_some]
        rw [canonical_join, canonical_self rp.path fun y inside => by
          rw [fixed] at inside
          cases inside]
        exact selected_join A.selected A.leads (selected_of_walk (ks := []) here ((walk_renamed at1.path w X).trans walk))
          (owned_of_get (get_part (ownedAt_get here) there))
      · have same := Option.some.inj ((A.passed d formal0).symm.trans capture)
        rw [is_, keys d formal0, same]
    exact parts.of_captured given versions is borrowed mem edgeT words input type
      (fun _ holds covers => formal_kept given P edge0 ends empties placedT row rfl formal type before holds covers) based
      cells kind

end Kernel.DescribeProof
