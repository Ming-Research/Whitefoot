module

public import Whitefoot.DescribeProof.Expressions.RunExact
public import Whitefoot.DescribeProof.Expressions.RunHeld
public import Whitefoot.DescribeProof.Expressions.RunsNamed

/-!
# The base of a subrange whose storage the code knows (#2272)

The act that divides a run a reference holds is made after the run's endpoints, which can
move other bindings. Where the code knows the root and the path of the storage, that act
asks that the path leads to the run's base there, even where no element is selected
(`RunActsOf.starts`). The row goes to the run through the reference alone, so the reference was
read of a binding and its run starts at a fixed place (`MadeCut.run_named`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend KnownReferents

/-- The acts of a place that is the whole of what its reference holds, where the row reads
it as a run, are one read of the reference. -/
theorem base_bound {σ : StateSetting} {rd : ActReads σ} {name ref : String} {fuel : Nat} {p : Tree} {acts : List (Act σ)}
    {at_ : PlaceAt} {above : List Tree} (found : placeActs rd name fuel p = some (acts, at_)) (bare : at_.path = [])
    (through : at_.through = some ref) (says : above = p.kids.drop 1 ∨ above = reachedSteps (p.kids.drop 1))
    (steps : above ≠ [] ∧ belowSteps above = []) :
    ∃ x r, List.lookup x rd.names = some r ∧ acts = [.read ref r []] ∧ at_.referent = rd.place r := by
  cases fuel with
  | zero =>
    unfold placeActs at found
    cases found
  | succ fuel =>
    obtain ⟨x, r, all, kids, scope, ways⟩ := place_cases found
    rw [kids] at says
    have says : above = all ∨ above = reachedSteps all := says
    rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, _, _, as, _, _, gives, is, _, goes, known⟩ |
      ⟨front, s, rest, _, as, _, bs, split_, _, range, _, _, gives, _⟩
    · cases none_.symm.trans through
    · rw [bare] at gives
      obtain ⟨_, rfl⟩ := steps_none gives
      have named := Option.some.inj (goes.symm.trans through)
      rw [named] at is
      exact ⟨x.text, r, scope, is, known⟩
    · exfalso
      rw [bare] at gives
      obtain ⟨rfl, _⟩ := steps_none gives
      rcases says with rfl | rfl
      · rw [split_] at steps
        cases front with
        | nil =>
          have last : (if isReferentStep s then [] else [s]) = ([] : List Tree) := steps.2
          split at last
          · next referent =>
            unfold isReferentStep at referent
            split at referent
            · next t eq =>
              rw [eq] at range
              simp [hasNode, Tree.prod] at range
            · cases referent
          · cases last
        | cons a front =>
          have last : (if isReferentStep a then front ++ [s] else a :: (front ++ [s])) = ([] : List Tree) := steps.2
          split at last
          · simp at last
          · cases last
      · rw [split_, reached_ranged range (fun _ inside => by cases inside)] at steps
        exact steps.1 rfl

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- At the cut after both endpoints of a subrange, where the code knows the root and the
path of the storage, that path leads to the base of the run divided, and the reference is
valid by its own name. -/
theorem RunActsOf.starts (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) (live : ReferencesLive R src m prior s f fn rd q written)
    (captures : CapturesKept R src m prior s f rd) (parameters : ParametersHeld R src m prior s f rd)
    {name lo hi x : String} {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form later : List (Act (R.setting src))}
    {at1 : PlaceAt} {ty target el : (R.setting src).Ty} {made : RunSource} {above : List Tree}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    {T : State (R.setting src)} {c : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (cut : ThroughCut R src m prior s f fn rd q written run.base at1 x [] (form ++ later) T c out)
    (bare : at1.path = []) (says : above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1))
    (steps : above ≠ [] ∧ belowSteps above = []) (from_ : made.parent = some x) {rb : RunBase} {es ks : List Place}
    (parent : ParentAt T c out x rb es ks) (refers : (R.setting src).referent ty = some target)
    (elements : (R.setting src).element target = some el) (input : ∃ v, out v ∧ CoversUnder (R.setting src) T c v)
    {root : String} {path : SPath} (place : made.place = some (root, path)) :
    ∃ base p source, T.versionType root path = some base ∧ (R.setting src).element base = some el ∧
      c.place root = some p ∧ rootSource T c root = some source ∧
      ∀ v, out v → CoversUnder (R.setting src) T c v →
        PathCounted (R.setting src) T v path ∧
        validReferenceSource T c (evalAll (R.setting src) v T) (T.canon x) true = true ∧
        ∀ ver, T.rootVer root = some ver →
          runBase (R.setting src) T v c ver p source (path.canonical T.canon) = some rb.toPlace := by
  obtain ⟨_, _, H⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  -- The act that forms the run, and the path it names.
  obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
  rcases ways with ⟨_, _, _, _, places⟩ | ⟨_, ⟨_, _, _, none_⟩ | ⟨_, none_, _⟩ | ⟨_, none_, _⟩⟩
  rotate_left
  · cases none_.symm.trans from_
  · cases none_.symm.trans from_
  · cases none_.symm.trans place
  obtain ⟨rp, referent, plain, rfl, rfl⟩ := places root path place
  have forms := parts.forms
  obtain ⟨act, rfl, acts, divides⟩ : ∃ act, form = [act] ∧ act.place? = some ⟨.root rp.root, rp.path⟩ ∧
      act = .formRange name (name ++ " length") rp.root rp.path ty (.interval made.mode lo hi (some x))
        (.sub (.name hi) (.name lo)) := by
    cases forms with
    | known root' path' place' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (place'.symm.trans place))
      exact ⟨_, rfl, rfl, by rw [from_]⟩
    | part _ none_ _ _ => cases none_.symm.trans place
    | below _ _ none_ _ _ _ => cases none_.symm.trans place
  obtain ⟨wellT, formedT⟩ := cut.stands.edge.formed H.accepts H.reads H.laws
  have wfT := wellFormed_iff.1 wellT
  have one : act.formedIn T = true := (RootTypes.formed_cons (as := later) formedT).1
  rw [divides] at one
  obtain ⟨base, type, elem⟩ := formed_elements H.laws one refers elements
  -- Where the reference is given.
  have endPlaced := cut.placed
  obtain ⟨between, st1, c1, mid, start_, eqT, taken⟩ := cut.given
  subst eqT
  obtain ⟨name1, fuel1, init, giver, rest, ops, found, main, _, left, st0, b0, held0, edge0, placed0, taken0, same0⟩ :=
    start_.last
  obtain ⟨x0, r, scope, single, bound⟩ := base_bound found bare cut.through says steps
  obtain ⟨rfl, rfl, rfl⟩ : init = [] ∧ giver = .read x r [] ∧ rest = [] := by
    cases init with
    | nil =>
      obtain ⟨is, none_⟩ := List.cons.inj (show giver :: rest = [_] from single)
      exact ⟨rfl, is, none_⟩
    | cons i is =>
      obtain ⟨_, none_⟩ := List.cons.inj (show i :: ((is ++ [giver]) ++ rest) = [_] from single)
      simp at none_
  have star := listed_wild listed r rp (bound.symm.trans referent)
  have fixed : rp.path.subscripts = [] := no_subscripts star plain
  have canonical : rp.path.canonical (st1.applyAll between).canon = rp.path := canonical_plain _ fixed
  have known := read_known_root H.reads hf listed (bound.symm.trans referent)
  obtain ⟨well0, formed0⟩ := edge0.formed H.accepts H.reads H.laws
  have reads : (Act.read x r [] : Act (R.setting src)).formedIn st0 = true := (RootTypes.formed_cons formed0).1
  have own := (edge0.named H.accepts H.reads H.laws given.fn_ listed scope).1
  obtain ⟨ver0, _, version0, _⟩ := PassedLive.read_version reads
  have heldBy : PassedLive.HeldBy st1 ver0 (st1.canon x) := by
    rw [same0]
    exact PassedLive.read_heldBy H.laws (wellFormed_iff.1 well0) reads own version0
  have madeCut : MadeCut R src m prior s f fn rd q written run.base at1 x [] (ops ++ ([act] ++ later)) st1 c1 mid :=
    ⟨start_.cut.is, start_.cut.walked, cut.through, name1, fuel1, [] ++ [.read x r []], st0, b0, held0, found,
      ⟨_, List.mem_cons_self, main⟩, by
        have left : ops = between ++ [] := left
        rw [left]
        exact edge0, placed0, taken0, same0⟩
  have edge1 : OnEdge R src m prior s f (between ++ ([act] ++ later)) st1 c1 mid := by
    simpa only [List.append_nil] using start_.cut.stands.edge
  have empties : EmptiesAll rd.names between := fun a mem =>
    start_.cut.stands.empties a (by rw [List.append_nil]; exact mem)
  obtain ⟨refTy, typed1⟩ := start_.cut.typed given
  have has1 := has_of_tyOf typed1
  have known1 : FormsProof.Known st1 x := RootTypes.known_of_ty (st := st1) (x := x) typed1
  obtain ⟨wf1, good, _, rootsTyped⟩ := edge_fixed given edge1 [] _ rfl
  have proj : (fixesOf R src fn).passedRun rp.root = st1.projectionOf rp.root := passedRun_state wf1 good rp.root
  obtain ⟨_, _, map⟩ := RootTypes.map_read H.reads hf
  -- At each admitted valuation.
  have each : ∀ v, out v → CoversUnder (R.setting src) (st1.applyAll between) c v → ∃ p source,
      c.place rp.root = some p ∧ rootSource (st1.applyAll between) c rp.root = some source ∧
        validReferenceSource (st1.applyAll between) c (evalAll (R.setting src) v (st1.applyAll between))
          ((st1.applyAll between).canon x) true = true ∧
        ∀ ver, (st1.applyAll between).rootVer rp.root = some ver →
          runBase (R.setting src) (st1.applyAll between) v c ver p source rp.path = some rb.toPlace := by
    intro v holds covers
    obtain ⟨_, formedB, _, formals, _, u, hu, cu, _, after⟩ :=
      operands_after given edge1 taken empties endPlaced holds covers
    have names := after.carried.names x known1
    have content := parent.content v holds covers
    have stands := live.runs cut bare v holds covers rb es ks content
    have content1 := content
    rw [names, after.carried.content has1] at content1
    obtain ⟨refTo, refers1⟩ := live.refers start_.cut bare u hu cu _ refTy content1 typed1
    have selected := (live.selected start_ u hu cu _ refTy refTo content1 typed1 refers1).1
    have exact1 : ExactRun (rootsOf R src fn) (fixesOf R src fn).passedRun st1 rp.root rp.path (st1.canon x) := by
      rcases madeCut.run_named given targets referent plain hu cu content1 with ⟨root', path', exact0⟩ | count
      · have moved : ExactRun (rootsOf R src fn) (fixesOf R src fn).passedRun (st1.applyAll between) root' path'
            ((st1.applyAll between).canon x) := by
          rw [names]
          exact exact0.kept (RootTypes.keeps_acts H.laws wf1 formedB).nodes
        obtain ⟨rootSame, pathSame⟩ := moved.place wfT one
        rw [rootSame, pathSame, canonical] at exact0
        exact exact0
      · exact (KnownReferents.Count.no_run wf1 count selected).elim
    obtain ⟨t, p, ver, baseTy, parent', only, is, stand, version, ofType, leads⟩ :=
      KnownReferents.ExactRun.selected H.laws wf1 cu exact1 (fun _ _ ht hu => RootTyped.one map.toMapGiven known ht hu)
        proj rootsTyped content1 selected
    obtain ⟨verT, versionT, _⟩ := after.typed rp.root ver baseTy version ofType
    have placeT : c.place rp.root = some p := by
      rw [← covers.2.1, after.carried.place]
      exact stand.place
    have valid : formalValid (st1.applyAll between) c rp.root = true := by
      cases formal : (st1.applyAll between).formal? rp.root with
      | none =>
        unfold formalValid
        rw [formal]
        rfl
      | some d =>
        exact (parameters cut.stands (List.mem_append_left _ (List.mem_singleton_self act)) acts
          (by rw [formal]; rfl) v holds covers).1
    obtain ⟨source, source_, alike⟩ := source_stands (T := st1.applyAll between) (b := c) cu stand version (formals rp.root)
      placeT (fun d h formal captured => by
        rw [captures cut.stands v holds covers rp.root d (by rw [versionT]; rfl) ((formals rp.root).trans formal),
          after.carried.content (Iterations.has_of_content captured)]
        exact captured) valid
    have based := start_kept after (T := st1.applyAll between) version ofType (by rw [is]; exact fixed) leads
      (stands.there t ((filter_carried after.carried known1 has1).trans only)) alike
    rw [is] at based
    have hasT := has_of_sub after.carried.adds.nodes has1
    refine ⟨p, source, placeT, source_, valid_by_name wellT (live.valid cut v holds covers)
      (by rw [names]; exact heldBy.later after.carried.adds.nodes) stands.named
      (by rw [names]; exact canon_of_has wellT hasT), based⟩
  obtain ⟨v0, holds0, covers0⟩ := input
  obtain ⟨p, source, placed, source_, _⟩ := each v0 holds0 covers0
  refine ⟨base, p, source, type, elem, placed, source_, fun v holds covers => ?_⟩
  obtain ⟨p', source', placed', source_', valid, based⟩ := each v holds covers
  obtain rfl := Option.some.inj (placed.symm.trans placed')
  obtain rfl := Option.some.inj (source_.symm.trans source_')
  refine ⟨fun y mem => ?_, valid, ?_⟩
  · rw [canonical, fixed] at mem
    cases mem
  · rw [canonical]
    exact based

end Kernel.DescribeProof
