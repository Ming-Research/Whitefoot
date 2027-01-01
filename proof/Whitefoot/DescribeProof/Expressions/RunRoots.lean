module

public import Whitefoot.DescribeProof.Expressions.PlaceCuts
public import Whitefoot.DescribeProof.Expressions.PlacePremises
public import Whitefoot.DescribeProof.Expressions.RunBounds
public import Whitefoot.DescribeProof.Expressions.RunHeld
public import Whitefoot.DescribeProof.Expressions.RunTypes

/-!
# A run of the storage of an ordinary root, whole (#2272)

`RunActsOf.of_root` is what the walk of a run asks of the acts that form it, where the run
is taken of a place that no reference leads to. The walk found the place before the
endpoints were evaluated, and the act that forms the run comes after them. The root still
has its value there (`DividedRootsHeld`), so the path leads to the place found
(`DirectAt`), from the same version. The upper endpoint is at most the length the storage
has, by the judgment of the act itself.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend RootTypes

/-- The steps of a place reached with no reference, or the ones the walk of a run is given
of it, are the ones below its root. -/
theorem below_own {steps : List Tree} {path : SPath} (as_ : StepsAs steps path) : belowSteps steps = steps := by
  cases steps with
  | nil => rfl
  | cons k rest =>
    have first : (isReferentStep k || false) = false := (reached_own as_).1
    rw [Bool.or_false] at first
    show (if isReferentStep k = true then rest else k :: rest) = k :: rest
    rw [first] <;> rfl

/-- What the cut after a run's endpoints has of the storage at the end of `path` below the
ordinary root `r`, where the walk found the base `h` of the run. -/
structure DirectAt {σ : StateSetting} (act : ActId) (r : String) (path : SPath) (T : State σ) (a : ArrivalAt σ)
    (v : SValuation) (h : Held) (ver : String) (base t : σ.Ty) (w part : Owned) (more : Path) : Prop where
  found : h = .ref ⟨(Place.binding act r).root, (Place.binding act r).path ++ more⟩ []
  own : T.formal? r = none
  placed : v.place r = some (Place.binding act r)
  here : ownedAt a.store (Place.binding act r) = some w
  version : T.rootVer r = some ver
  type : T.tyOf ver = some base
  walk : walkPath σ (offsetAt σ T v) w base path = some (more, t)
  there : w.at? more = some part
  typed : σ.typed part t = true
  offsets : ∀ y ∈ SPath.subscripts path, OffsetTyped T v y

/-- Its path leads to the place found. -/
theorem DirectAt.leads {σ : StateSetting} {act : ActId} {r : String} {path : SPath} {T : State σ} {a : ArrivalAt σ}
    {v : SValuation} {h : Held} {ver : String} {base t : σ.Ty} {w part : Owned} {more : Path}
    (at_ : DirectAt act r path T a v h ver base t w part more) :
    ∀ ver', T.rootVer r = some ver' → runBase σ T v a ver' (Place.binding act r) (.ref (Place.binding act r) [])
      (path.canonical T.canon) = some ⟨(Place.binding act r).root, (Place.binding act r).path ++ more⟩ := by
  intro ver' version
  obtain rfl := Option.some.inj (at_.version.symm.trans version)
  have walk : walkPath σ (contentIndex (evalAll σ v T)) w base (path.canonical T.canon) = some (more, t) := by
    rw [walk_renamed]
    exact at_.walk
  unfold runBase
  by_cases bare : (path.canonical T.canon).isEmpty = true
  · rw [List.isEmpty_iff.1 bare] at walk ⊢
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    obtain ⟨rfl, _⟩ := walk
    rw [List.append_nil]
    rfl
  · rw [ite_eq_right bare, at_.type, Option.bind_some]
    exact selected_of_walk at_.here walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The cut after the endpoints has all this where the root still has its value. -/
theorem direct_at (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src)) (settles : PayloadsSettled R src f rd)
    {p : Tree} {at_ : PlaceAt} {name : String} {fuel : Nat} {bs rest later : List (Act (R.setting src))}
    (walked : WalkedOn R src f fn rd q written p) (found : placeActs rd name fuel p = some (bs, at_))
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ (rest ++ later)) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) (base : ActsTaken (R.setting src) st bs b c0 held out0)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) rest c0 c out0 out) (empties : EmptiesAll rd.names rest)
    {h : Held} {above : List Tree} (of_ : above = p.kids.drop 1 ∨ above = reachedSteps (p.kids.drop 1))
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at_ above (st.applyAll bs) c0 v h)
    (direct : at_.through = none) {r : String} (root : at_.root = some r)
    (version : (((st.applyAll bs).applyAll rest).rootVer r).isSome = true)
    (use : ∃ act ∈ later, act.place? = some ⟨.root r, at_.path⟩) {v : SValuation} (holds : out v)
    (covers : CoversUnder (R.setting src) ((st.applyAll bs).applyAll rest) c v)
    (there : ∃ p w, v.place r = some p ∧ ownedAt c.store p = some w) :
    ∃ ver base t w part more, DirectAt f.readAct r at_.path ((st.applyAll bs).applyAll rest) c v h ver base t w part more := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have rootless0 : Formed.Rootless bs := (Formed.walks_rootless rd fuel).place _ _ _ found
  have rootless1 : Formed.Rootless rest := fun act mem => (empties act mem).1
  have placed0 := placed.after base rootless0
  have placed1 := placed0.after ends rootless1
  have edge0 := onEdge_after edge base
  obtain ⟨_, _, _, formals, _, u, hu, cu, _, after⟩ :=
    operands_after given edge0 ends empties placed1 holds covers
  obtain ⟨x, scope⟩ := direct_root found direct root
  have own := (edge0.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1
  have place : v.place r = some (Place.binding f.readAct r) := by
    rw [covers.2.1]
    exact placed1 v holds covers x r scope
  obtain ⟨p0, w, at_place, here⟩ := there
  obtain rfl := Option.some.inj (place.symm.trans at_place)
  -- The root has the version that it had where the place was found.
  have same : ((st.applyAll bs).applyAll rest).rootVer r = (st.applyAll bs).rootVer r := by
    rcases after.roots r with same | ⟨gone, _, _⟩
    · exact same
    · have some_ := owned_root here
      rw [gone] at some_
      cases some_
  -- What the walk found there, and its steps.
  obtain ⟨kp, is, reached⟩ := (says u hu cu).resolve_left (by
    rintro ⟨_, _, goes, _⟩
    rw [direct] at goes
    cases goes)
  have as_ := reached_as found
  have steps : belowSteps above = reachedSteps (p.kids.drop 1) := by
    rcases of_ with rfl | rfl
    · cases fuel with
      | zero =>
        unfold placeActs at found
        cases found
      | succ fuel =>
        obtain ⟨_, _, steps, kids, _, ⟨_, walk, _⟩ | ⟨_, _, _, _, _, _, _, _, _, goes, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, goes, _⟩⟩ := place_cases found
        · rw [kids]
          show belowSteps steps = reachedSteps steps
          have own_ := steps_as _ _ _ _ _ walk
          rw [below_own own_, (reached_own own_).2]
        · rw [direct] at goes
          cases goes
        · rw [direct] at goes
          cases goes
    · exact below_own as_
  rw [steps] at reached
  have inUse : at_.InUse (st.applyAll bs) (rest ++ later) := by
    obtain ⟨act, mem, goes⟩ := use
    refine ⟨fun _ r' root' => ?_, .inr ⟨act, List.mem_append_right _ mem, ⟨.root r, at_.path⟩, ?_, [], ?_⟩,
      fun none_ => ?_⟩
    · rw [root] at root'
      cases root'
      rw [← same]
      exact version
    · unfold PlaceAt.paths
      rw [root]
      exact List.mem_append_left _ (List.mem_singleton_self _)
    · rw [List.append_nil]
      exact goes
    · rw [root] at none_
      cases none_
  obtain ⟨ver, baseTy, B⟩ := own_base_at given measured settles walked
    ⟨name, fuel, bs, st, b, held, found, edge, placed, base, rfl⟩ direct r root inUse u hu cu kp reached w
    (owned_filled after.store here)
  obtain ⟨keys, more, place_, _, row, offsets⟩ : StepsSay (R.params src) (R.source src)
      { place := Place.binding f.readAct r } (reachedSteps (p.kids.drop 1)) at_.path (st.applyAll bs) c0 u kp := by
    rcases reached with ⟨r', _, root', says⟩ | ⟨_, goes, _⟩
    · rw [root] at root'
      cases root'
      exact says
    · rw [direct] at goes
      cases goes
  obtain ⟨t, part, walk, there, typed⟩ := B.selects.walk prem.laws B.typed (row w (ownedAt_get B.here)) B.leads B.holds
  have known : ∀ y ∈ SPath.subscripts at_.path, ∃ ty, (st.applyAll bs).tyOf ((st.applyAll bs).canon y) = some ty :=
    fun y mem => by
      obtain ⟨_, content, _⟩ := offsets y mem
      exact tyOf_of_node (node_of_content content)
  have index : ∀ y ∈ SPath.subscripts at_.path, offsetAt (R.setting src) ((st.applyAll bs).applyAll rest) v y =
      offsetAt (R.setting src) (st.applyAll bs) u y := by
    intro y mem
    obtain ⟨ty, typed⟩ := known y mem
    unfold offsetAt
    rw [after.carried.names y (RootTypes.known_of_ty typed)]
    exact after.carried.index (has_of_tyOf typed)
  refine ⟨ver, baseTy, t, w, part, more, {
    found := ?_
    own := (formals r).trans own
    placed := place
    here
    version := same.trans B.version
    type := (after.carried.type (after.carried.version B.version)).trans B.type
    walk := (walkPath_congr w baseTy at_.path index).trans walk
    there
    typed
    offsets := fun y mem => ?_ }⟩
  · rw [is]
    unfold KeyedPlace.borrowed
    rw [place_, keys]
  · obtain ⟨z, content, valued⟩ := offsets y mem
    obtain ⟨ty, typedY⟩ := known y mem
    have names := after.carried.names y (RootTypes.known_of_ty typedY)
    have has_ := has_of_tyOf typedY
    refine ⟨z, ?_, fun h' t' content' type' => ?_⟩
    · rw [names, after.carried.content has_]
      exact content
    · rw [names, after.carried.content has_] at content'
      rw [names, after.carried.type has_] at type'
      exact valued h' t' content' type'

/-- The acts that form a run of a place no reference leads to are taken, and form the run
the row makes. -/
theorem RunActsOf.of_root (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src)) (settles : PayloadsSettled R src f rd)
    (divided : DividedRootsHeld R src m prior s f) {h : Held}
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
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out)
    {z u : Int} (stand : EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v)
    (direct : at1.through = none) :
    NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi c out h ∧
      ∀ r, z.toNat ≤ u.toNat → RunMade ((R.params src).subscript (R.source src) run.step) c.store z u h r →
        RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name r c out := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨_, walked⟩ := base_walked given is borrowed mem origin
  have empties : EmptiesAll rd.names (ls ++ us) := fun act inside => (List.mem_append.1 inside).elim
    ((operands_empty rd fuel).atom _ _ _ parts.lower act) ((operands_empty rd fuel).atom _ _ _ parts.upper act)
  -- The place the acts reach.
  obtain ⟨x, root, steps, kids, scope, as_, known⟩ : ∃ x root steps, run.base.kids = .node "pbase" [.leaf x] :: steps ∧
      List.lookup x.text rd.names = some root ∧ StepsAs steps at1.path ∧ at1.root = some root := by
    have found := parts.base
    cases fuel with
    | zero =>
      unfold placeActs at found
      cases found
    | succ fuel =>
      obtain ⟨x, r, steps, kids, scope, ⟨_, walk, root', _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, goes, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, goes, _⟩⟩ := place_cases found
      · exact ⟨x, r, steps, kids, scope, steps_as _ _ _ _ _ walk, root'⟩
      · rw [direct] at goes
        cases goes
      · rw [direct] at goes
        cases goes
  -- The act that forms the run.
  obtain ⟨baseTy, tc, mode, exprTy, cells, kind, isMode, ways⟩ := source_cases parts.source
  obtain ⟨place, none_⟩ : made.place = some (root, at1.path) ∧ made.parent = none := by
    rcases ways with ⟨_, _, _, ⟨_, goes, _⟩, _⟩ | ⟨_, ⟨r, root', place, none_⟩ | ⟨root', _⟩ | ⟨root', _⟩⟩
    · rw [direct] at goes
      cases goes
    · rw [known] at root'
      cases root'
      exact ⟨place, none_⟩
    · rw [known] at root'
      cases root'
    · rw [known] at root'
      cases root'
  have isForm : form = [.formRange name (name ++ " length") root at1.path ty (.interval mode lo hi none)
      (.sub (.name hi) (.name lo))] := by
    have forms := parts.forms
    cases forms with
    | known root' path' place' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (place'.symm.trans place))
      rw [none_, isMode]
    | part _ no _ _ => cases no.symm.trans place
    | below _ _ no _ _ _ => cases no.symm.trans place
  subst isForm
  have edge0 := onEdge_after edge base
  have edgeT := onEdge_after edge0 ends
  have rootless0 : Formed.Rootless bs := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have placedT := (placed.after base rootless0).after ends fun act mem => (empties act mem).1
  obtain ⟨tl, tu, words⟩ := ends_at_cut given is borrowed mem parts.lower parts.upper edge stand
  have at_ : ∀ v, out v → CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v →
      ∃ ver base t w part more, DirectAt f.readAct root at1.path ((st.applyAll bs).applyAll (ls ++ us)) c v h ver base t w
        part more := by
    intro v holds covers
    obtain ⟨_, row⟩ := row
    have formals := (edgeT.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1
    have one := (RootTypes.formed_cons (edgeT.formed prem.accepts prem.reads prem.laws).2).1
    obtain ⟨_, type⟩ := Option.isSome_iff_exists.1 (place_captured rfl one).1
    obtain ⟨_, _, version, _⟩ := versionType_spec type
    exact direct_at given measured settles walked parts.base edge placed base ends empties of_ says direct known
      (by rw [version]; rfl) ⟨_, List.mem_cons_self, rfl⟩ holds covers (divided row formals v holds covers)
  obtain ⟨v0, holds0, covers0⟩ := input
  obtain ⟨ver, base0, t, w, part, more, A⟩ := at_ v0 holds0 covers0
  obtain ⟨T, eqT⟩ : ∃ T, T = (st.applyAll bs).applyAll (ls ++ us) := ⟨_, rfl⟩
  rw [← eqT] at edgeT placedT words at_ covers0 A ⊢
  refine ⟨⟨[], _, none, c, out, rfl, rfl, fun _ mem => (by cases mem), .nil _ _ _, fun rb es keys bad => ?_⟩,
    fun result order step => ?_⟩
  · rw [A.found] at bad
    cases bad
  -- The types.
  obtain ⟨wellT, formedT⟩ := edgeT.formed prem.accepts prem.reads prem.laws
  have one := (RootTypes.formed_cons formedT).1
  obtain ⟨mv, atoms, back, types, _⟩ := reading_written prem.reads hf listed
  obtain ⟨target, el, refers, elements, ordinary⟩ := run_referent prem.reads hf atoms is borrowed
    (by rw [← back]; exact mem) ((types e).symm.trans parts.type)
  have leads := Writes.walk_type A.walk
  have type : T.versionType root at1.path = some t := (versionType_at wellT A.version A.type at1.path).trans leads
  obtain ⟨t', type', element⟩ := formed_elements prem.laws one refers elements
  obtain rfl := Option.some.inj (type.symm.trans type')
  obtain ⟨sameTy, cell⟩ := edgeT.run_base_types prem.accepts prem.reads prem.laws given.fn_ listed is borrowed mem origin
    kids scope as_ A.version A.type leads exprTy cells kind
  subst sameTy
  -- The storage, with its length.
  obtain ⟨least, ordered, counted⟩ := words.count prem.reads prem.laws ⟨v0, holds0, covers0⟩ order step
  have stored : c.store.get? ⟨(Place.binding f.readAct root).root, (Place.binding f.readAct root).path ++ more⟩ =
      some (.owned part) := get_part (ownedAt_get A.here) A.there
  have judged := root_interval_judged prem.accepts edgeT
  have cut : JudgedCut R src m prior s f rd [] (.formRange name (name ++ " length") root at1.path ty
      (.interval mode lo hi none) (.sub (.name hi) (.name lo)) :: later) T c out T c out (.root root) at1.path T [] c out := {
    is := rfl
    edge := edgeT
    taken := .nil _ _ _
    empties := .nil
    known := fun y mem => by
      obtain ⟨_, content, _⟩ := A.offsets y mem
      exact tyOf_of_node (node_of_content content)
    own := fun _ bad => by cases bad
    use := ⟨[], _, later, [], rfl, by rw [List.append_nil]; rfl⟩ }
  obtain ⟨v1, holds1, covers1, folds, _, _, long⟩ :=
    own_judged given cut placedT A.own holds0 covers0 A.placed A.here A.version A.type A.walk A.there
  obtain ⟨_, lengthAt, _⟩ := interval_upper_asked judged
  obtain ⟨whole, long⟩ := long (by rw [lengthAt]; rfl)
  obtain ⟨_, upper, upperTyped⟩ := words.values v1 holds1 covers1
  have storage : Storage tc c.store ⟨(Place.binding f.readAct root).root, (Place.binding f.readAct root).path ++ more⟩
      baseTy el mode u part :=
    Storage.of_judged prem.laws prem.sound folds judged ⟨upper, tu, words.upper, upperTyped⟩ kind element stored A.typed rfl
      whole fun n => long n A.typed
  have placeC : c.place root = some (Place.binding f.readAct root) := by
    rw [← covers0.2.1]
    exact A.placed
  have from_ : rootSource T c root = some (.ref (Place.binding f.readAct root) []) := by
    unfold rootSource
    rw [A.own]
    dsimp only
    rw [placeC]
    rfl
  have made' : RunMade (some (tc.subscript baseTy)) c.store z u
      (.ref ⟨(Place.binding f.readAct root).root, (Place.binding f.readAct root).path ++ more⟩
        (Held.ref (Place.binding f.readAct root) []).selectors) result := by
    rw [A.found] at step
    obtain ⟨sub, h', c', isSub, rest⟩ := step
    obtain rfl := cell sub isSub
    exact ⟨_, h', c', rfl, rest⟩
  exact RunForm.finish parts.forms (pre := []) rfl (.nil _ _ _)
    (root_run prem.laws wellT cells one refers elements ordinary type storage placeC from_ least ordered made' counted
      (fun v holds covers => by
        obtain ⟨_, _, _, _, _, _, B⟩ := at_ v holds covers
        exact counted_offsets prem.laws prem.reads.lengths B.offsets)
      (fun _ _ _ => ordinary_run_version A.own at1.path result)
      fun v holds covers => by
        obtain ⟨_, _, _, _, _, _, B⟩ := at_ v holds covers
        have same := B.found.symm.trans A.found
        injection same with same _
        refine ⟨⟨(words.values v holds covers).1.1, (words.values v holds covers).2.1⟩, fun ver' version' => ?_⟩
        rw [← same]
        exact B.leads ver' version')

end Kernel.DescribeProof
