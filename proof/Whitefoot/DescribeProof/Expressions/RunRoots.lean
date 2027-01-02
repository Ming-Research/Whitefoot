module

public import Whitefoot.DescribeProof.Expressions.PlaceCuts
public import Whitefoot.DescribeProof.Expressions.PlacePremises
public import Whitefoot.DescribeProof.Expressions.RunBounds
public import Whitefoot.DescribeProof.Expressions.RunHeld
public import Whitefoot.DescribeProof.Expressions.RunTypes

/-!
# A run of the storage of an ordinary root, whole (#2272)

`RunActsOf.of_storage` is what the walk of a run asks of the act that forms it, where the run
is taken of storage below an ordinary root. The walk found the place before the endpoints
were evaluated, and the act comes after them. The root still has its value there
(`DividedRootsHeld`), so the path leads to the place found (`storage_after`), from the same
version. The upper endpoint is at most the length the storage has, by the judgment of the act
itself. `RunActsOf.of_root` is this for a place that no reference leads to.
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
ordinary root `r`, which is at `p0`, where the walk found the base `h` of the run. -/
structure StorageAt {σ : StateSetting} (p0 : Place) (r : String) (path : SPath) (T : State σ) (a : ArrivalAt σ)
    (v : SValuation) (h : Held) (ver : String) (base t : σ.Ty) (w part : Owned) (more : Path) : Prop where
  found : h = .ref ⟨p0.root, p0.path ++ more⟩ []
  own : T.formal? r = none
  placed : v.place r = some p0
  here : ownedAt a.store p0 = some w
  version : T.rootVer r = some ver
  type : T.tyOf ver = some base
  walk : walkPath σ (offsetAt σ T v) w base path = some (more, t)
  there : w.at? more = some part
  typed : σ.typed part t = true
  offsets : ∀ y ∈ SPath.subscripts path, OffsetTyped T v y

/-- Its path leads to the place found. -/
theorem StorageAt.leads {σ : StateSetting} {p0 : Place} {r : String} {path : SPath} {T : State σ} {a : ArrivalAt σ}
    {v : SValuation} {h : Held} {ver : String} {base t : σ.Ty} {w part : Owned} {more : Path}
    (at_ : StorageAt p0 r path T a v h ver base t w part more) :
    ∀ ver', T.rootVer r = some ver' → runBase σ T v a ver' p0 (.ref p0 []) (path.canonical T.canon) =
      some ⟨p0.root, p0.path ++ more⟩ := by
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

/-- Storage below an ordinary root is there after the acts of operands, where the root still
has its value. -/
theorem storage_kept {act : ActId} {σ : StateSetting} {S T : State σ} {a c : ArrivalAt σ}
    {u v : SValuation} (after : AfterTaken act S T a.store c.store u v) {r : String}
    (formals : T.formal? r = S.formal? r) (own : S.formal? r = none) {p0 : Place} (place : u.place r = some p0)
    {w : Owned} (here : ownedAt c.store p0 = some w) {ver : String} {base : σ.Ty}
    (version : S.rootVer r = some ver) (type : S.tyOf ver = some base) {path : SPath} {more : Path} {t : σ.Ty}
    {part : Owned} (walk : walkPath σ (offsetAt σ S u) w base path = some (more, t)) (there : w.at? more = some part)
    (typed : σ.typed part t = true) (offsets : ∀ y ∈ SPath.subscripts path, OffsetTyped S u y) :
    StorageAt p0 r path T c v (.ref ⟨p0.root, p0.path ++ more⟩ []) ver base t w part more := by
  -- The root has the version that it had where the place was found.
  have same : T.rootVer r = S.rootVer r := by
    rcases after.roots r with same | ⟨gone, _, at_⟩
    · exact same
    · obtain rfl := Option.some.inj (place.symm.trans at_)
      have some_ := owned_root here
      rw [gone] at some_
      cases some_
  have known : ∀ y ∈ SPath.subscripts path, ∃ ty, S.tyOf (S.canon y) = some ty := fun y mem => by
    obtain ⟨_, content, _⟩ := offsets y mem
    exact tyOf_of_node (node_of_content content)
  have index : ∀ y ∈ SPath.subscripts path, offsetAt σ T v y = offsetAt σ S u y := by
    intro y mem
    obtain ⟨ty, typed⟩ := known y mem
    unfold offsetAt
    rw [after.carried.names y (RootTypes.known_of_ty typed)]
    exact after.carried.index (has_of_tyOf typed)
  refine {
    found := rfl
    own := formals.trans own
    placed := by
      rw [after.carried.place]
      exact place
    here
    version := same.trans version
    type := (after.carried.type (after.carried.version version)).trans type
    walk := (walkPath_congr w base path index).trans walk
    there
    typed
    offsets := fun y mem => ?_ }
  obtain ⟨z, content, valued⟩ := offsets y mem
  obtain ⟨ty, typedY⟩ := known y mem
  have names := after.carried.names y (RootTypes.known_of_ty typedY)
  have has_ := has_of_tyOf typedY
  refine ⟨z, ?_, fun h' t' content' type' => ?_⟩
  · rw [names, after.carried.content has_]
    exact content
  · rw [names, after.carried.content has_] at content'
    rw [names, after.carried.type has_] at type'
    exact valued h' t' content' type'

/-- So is the storage that the walk of a row found there. -/
theorem storage_after {act : ActId} {σ : StateSetting} (laws : StateLaws σ) {prm : RowParams} {source : Source}
    {S T : State σ} {a c : ArrivalAt σ} {u v : SValuation} (after : AfterTaken act S T a.store c.store u v)
    {r : String} (formals : T.formal? r = S.formal? r) (own : S.formal? r = none) {p0 : Place}
    (place : u.place r = some p0) {w : Owned} (here : ownedAt c.store p0 = some w) {ver : String} {base : σ.Ty}
    (version : S.rootVer r = some ver) (type : S.tyOf ver = some base) (typed : σ.typed w base = true)
    {steps : List Tree} {path : SPath} (selects : StepsSelected prm source σ base steps)
    (leads : (pathTy σ base path).isSome = true) (holds : StepsHold σ (offsetAt σ S u) w base path) {more : Path}
    (row : RowLeads prm source (offsetAt σ S u) w steps path more)
    (offsets : ∀ y ∈ SPath.subscripts path, OffsetTyped S u y) :
    ∃ t part, StorageAt p0 r path T c v (.ref ⟨p0.root, p0.path ++ more⟩ []) ver base t w part more := by
  obtain ⟨t, part, walk, there, typed⟩ := selects.walk laws typed row leads holds
  exact ⟨t, part, storage_kept after formals own place here version type walk there typed offsets⟩

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- Evaluating the endpoints gives no payload step an enum or a variant. -/
theorem RunActsOf.ends_quiet {σ : StateSetting} {rd : ActReads σ} {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form : List (Act σ)} {q : PlaceAt} {lo hi : String} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs q ls lo us hi ty made form) :
    ∀ a ∈ ls ++ us, ∀ base, a.opensPayload base = false := fun a mem base =>
  (Formed.argument_append ((Formed.argument_walks rd fuel).atom _ _ _ parts.lower)
    ((Formed.argument_walks rd fuel).atom _ _ _ parts.upper)).quiet base a mem

/-- The cut after the endpoints has all this where the root still has its value. -/
theorem direct_at (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src)) (settles : PayloadsSettled R src f rd)
    {p : Tree} {at_ : PlaceAt} {name : String} {fuel : Nat} {bs rest later : List (Act (R.setting src))}
    (walked : WalkedOn R src f fn rd q written p) (found : placeActs rd name fuel p = some (bs, at_))
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ (rest ++ later)) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) (base : ActsTaken (R.setting src) st bs b c0 held out0)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) rest c0 c out0 out) (empties : EmptiesAll rd.names rest)
    (quiet : ∀ a ∈ rest, ∀ base, a.opensPayload base = false) {h : Held} {above : List Tree}
    (of_ : above = p.kids.drop 1 ∨ above = reachedSteps (p.kids.drop 1))
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at_ above (st.applyAll bs) c0 v h)
    (direct : at_.through = none) {r : String} (root : at_.root = some r)
    (version : (((st.applyAll bs).applyAll rest).rootVer r).isSome = true)
    (use : (⟨.root r, at_.path⟩ : ActPath).UsedIn later) {v : SValuation} (holds : out v)
    (covers : CoversUnder (R.setting src) ((st.applyAll bs).applyAll rest) c v)
    (there : ∃ p w, v.place r = some p ∧ ownedAt c.store p = some w) :
    ∃ ver base t w part more, StorageAt (Place.binding f.readAct r) r at_.path ((st.applyAll bs).applyAll rest) c v h ver
      base t w part more := by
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
    refine ⟨fun _ r' root' => ?_, .inr ⟨⟨.root r, at_.path⟩, ?_, use.after fun a mem => quiet a mem _⟩,
      fun none_ => ?_⟩
    · rw [root] at root'
      cases root'
      rw [← same]
      exact version
    · unfold PlaceAt.paths
      rw [root]
      exact List.mem_append_left _ (List.mem_singleton_self _)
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
  obtain ⟨t, part, A⟩ := storage_after prem.laws after (formals r) own (by rw [← after.carried.place]; exact place) here
    B.version B.type B.typed B.selects B.leads B.holds (row w (ownedAt_get B.here)) offsets
  rw [is]
  unfold KeyedPlace.borrowed
  rw [place_, keys]
  exact ⟨ver, baseTy, t, w, part, more, A⟩

/-- The act that forms a run of storage below an ordinary root is taken, and forms the run
the row makes, where the cut before it has the storage the walk found at the end of `path`, of the type the
source gives the run's base (`based`). -/
theorem RunActsOf.of_storage (given : OperandPremises env start received m prior s f K fn rd q written) {h : Held}
    {name lo hi root : String} {fuel : Nat} {run : RunBorrow} {e : Tree} {mode : RangeMode}
    {bs ls us later : List (Act (R.setting src))} {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource} {path : SPath}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made [.formRange name (name ++ " length") root path ty
      (.interval mode lo hi none) (.sub (.name hi) (.name lo))])
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn)
    {T : State (R.setting src)} {c : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (edgeT : Kernel.OnEdge R src m prior s f ([.formRange name (name ++ " length") root path ty
      (.interval mode lo hi none) (.sub (.name hi) (.name lo))] ++ later) T c out)
    (placedT : NamesPlaced rd.names f.readAct T c out)
    {z u : Int} {tl tu : (R.setting src).Ty} (words : RunEnds T c out lo hi z u tl tu)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) T c v)
    (at_ : ∀ v, out v → CoversUnder (R.setting src) T c v →
      ∃ p0 ver base t w part more, StorageAt p0 root path T c v h ver base t w part more)
    {baseTy : (R.setting src).Ty} {tc : TypeCells (R.setting src).Ty}
    (based : ∀ ver base t, T.rootVer root = some ver → T.tyOf ver = some base →
      pathTy (R.setting src) base path = some t →
        baseTy = t ∧ ∀ sub, (R.params src).subscript (R.source src) run.step = some sub → tc.subscript t = sub)
    (cells : (R.setting src).rangeCells = some tc) (kind : tc.rangeKind baseTy = some mode) :
    NamedOf T [.formRange name (name ++ " length") root path ty (.interval mode lo hi none)
        (.sub (.name hi) (.name lo))] lo hi c out h ∧
      ∀ r, z.toNat ≤ u.toNat → RunMade ((R.params src).subscript (R.source src) run.step) c.store z u h r →
        RunFormed T [.formRange name (name ++ " length") root path ty (.interval mode lo hi none)
          (.sub (.name hi) (.name lo))] name r c out := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨v0, holds0, covers0⟩ := input
  obtain ⟨p0, ver, base0, t, w, part, more, A⟩ := at_ v0 holds0 covers0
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
  have type : T.versionType root path = some t := (versionType_at wellT A.version A.type path).trans leads
  obtain ⟨t', type', element⟩ := formed_elements prem.laws one refers elements
  obtain rfl := Option.some.inj (type.symm.trans type')
  obtain ⟨sameTy, cell⟩ := based ver base0 t A.version A.type leads
  subst sameTy
  -- The storage, with its length.
  obtain ⟨least, ordered, counted⟩ := words.count prem.reads prem.laws ⟨v0, holds0, covers0⟩ order step
  have stored : c.store.get? ⟨p0.root, p0.path ++ more⟩ = some (.owned part) := get_part (ownedAt_get A.here) A.there
  have judged := root_interval_judged prem.accepts edgeT
  have cut : JudgedCut R src m prior s f rd [] (.formRange name (name ++ " length") root path ty
      (.interval mode lo hi none) (.sub (.name hi) (.name lo)) :: later) T c out T c out (.root root) path T [] c out := {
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
  have storage : Storage tc c.store ⟨p0.root, p0.path ++ more⟩ baseTy el mode u part :=
    Storage.of_judged prem.laws prem.sound folds judged ⟨upper, tu, words.upper, upperTyped⟩ kind element stored A.typed rfl
      whole fun n => long n A.typed
  have placeC : c.place root = some p0 := by
    rw [← covers0.2.1]
    exact A.placed
  have from_ : rootSource T c root = some (.ref p0 []) := by
    unfold rootSource
    rw [A.own]
    dsimp only
    rw [placeC]
    rfl
  have made' : RunMade (some (tc.subscript baseTy)) c.store z u
      (.ref ⟨p0.root, p0.path ++ more⟩ (Held.ref p0 []).selectors) result := by
    rw [A.found] at step
    obtain ⟨sub, h', c', isSub, rest⟩ := step
    obtain rfl := cell sub isSub
    exact ⟨_, h', c', rfl, rest⟩
  exact RunForm.finish parts.forms (pre := []) rfl (.nil _ _ _)
    (root_run prem.laws wellT cells one refers elements ordinary type storage placeC from_ least ordered made' counted
      (fun v holds covers => by
        obtain ⟨_, _, _, _, _, _, _, B⟩ := at_ v holds covers
        exact counted_offsets prem.laws prem.reads.lengths B.offsets)
      (fun _ _ _ => ordinary_run_version A.own path result)
      fun v holds covers => by
        obtain ⟨p1, _, _, _, _, _, _, B⟩ := at_ v holds covers
        obtain rfl : p0 = p1 := Option.some.inj (placeC.symm.trans (by rw [← covers.2.1]; exact B.placed))
        have same := B.found.symm.trans A.found
        injection same with same _
        refine ⟨⟨(words.values v holds covers).1.1, (words.values v holds covers).2.1⟩, fun ver' version' => ?_⟩
        rw [← same]
        exact B.leads ver' version')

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
      ∃ p0 ver base t w part more, StorageAt p0 root at1.path ((st.applyAll bs).applyAll (ls ++ us)) c v h ver base t w
        part more := by
    intro v holds covers
    obtain ⟨_, row⟩ := row
    have formals := (edgeT.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1
    have one := (RootTypes.formed_cons (edgeT.formed prem.accepts prem.reads prem.laws).2).1
    obtain ⟨_, type⟩ := Option.isSome_iff_exists.1 (place_captured rfl one).1
    obtain ⟨_, _, version, _⟩ := versionType_spec type
    exact ⟨_, direct_at given measured settles walked parts.base edge placed base ends empties parts.ends_quiet of_ says
      direct known (by rw [version]; rfl) (ActPath.UsedIn.head rfl) holds covers (divided row formals v holds covers)⟩
  exact parts.of_storage given is borrowed mem edgeT placedT words input at_
    (fun _ _ _ version type leads => edgeT.run_base_types prem.accepts prem.reads prem.laws given.fn_ listed is borrowed
      mem origin kids (into := false) ⟨(reached_own as_).1, as_⟩
      (fun _ rooted => (rooted _ _ scope).1 _ (rootTyOf_some version type)) leads exprTy cells kind) cells kind

end Kernel.DescribeProof
