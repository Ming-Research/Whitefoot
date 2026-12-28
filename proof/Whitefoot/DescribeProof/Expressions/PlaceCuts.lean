import Whitefoot.DescribeProof.Expressions.AfterTaken
import Whitefoot.DescribeProof.Expressions.PlacesJoined
import Whitefoot.DescribeProof.Expressions.PlaceTypes
import Whitefoot.DescribeProof.Expressions.PlaceViews
import Whitefoot.ChapterSettingProof.CountWords
import Whitefoot.DescribeProof.Transfers

/-!
# The cuts where the steps of a place are judged (part L8, #2200)

Acceptance judges a step of a place at the last act that gives the place before it, or the
step's own offset. The walk of a place says what it found after all the acts of the place.
Between the two an operand may take a binding (`AfterTaken`). Here what the later cut has
of a place below an ordinary root is taken back to the earlier one, and what was judged
there holds of the value found:

- `OnEdge.folds`: on an edge the stores hold the named constants as the setting folds them;
- `place_captured`: an act formed at a place finds a type at its path and values at its
  offsets, so the part before each step has both (`OnEdge.own_leads`);
- `own_based`: the judgments of a place below an ordinary root read the value the walk found;
- `own_index`, `own_payload`: so a subscript is below the length of what it selects in, and
  a payload step names the variant the enum has;
- `own_base`: what the walk of a place takes of an ordinary root.
-/

namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend DescribeProof

variable {σ : StateSetting}

/-! ## Lists of acts -/

theorem last_such {α : Type} (P : α → Bool) : ∀ (xs : List α), (∃ x ∈ xs, P x = true) →
    ∃ init last rest, xs = init ++ [last] ++ rest ∧ P last = true ∧ ∀ b ∈ rest, P b = false
  | [], h => by
    obtain ⟨_, mem, _⟩ := h
    cases mem
  | x :: xs, h => by
    by_cases later : ∃ y ∈ xs, P y = true
    · obtain ⟨init, last, rest, same, is, quiet⟩ := last_such P xs later
      exact ⟨x :: init, last, rest, by rw [same] <;> rfl, is, quiet⟩
    · obtain ⟨y, mem, is⟩ := h
      rcases List.mem_cons.1 mem with same | mem
      · subst same
        refine ⟨[], y, xs, rfl, is, fun b inside => ?_⟩
        cases given : P b with
        | false => rfl
        | true => exact absurd ⟨b, inside, given⟩ later
      · exact absurd ⟨y, mem, is⟩ later

/-- Where some of the acts give one of the names and none after them does, the names are
evaluated within those acts. -/
theorem evaluating_within {names : List String} {pre acts post : List (Act σ)}
    (made : ∃ n ∈ names, ∃ act ∈ acts, act.gives n = true) (quiet : ∀ b ∈ post, ∀ n ∈ names, b.gives n = false) :
    ∃ done rest, acts = done ++ rest ∧ evaluating names (pre ++ (acts ++ post)) = pre ++ done ∧
      ∀ b ∈ rest, ∀ n ∈ names, b.gives n = false := by
  obtain ⟨n, inside, act, mem, gives⟩ := made
  obtain ⟨init, last, rest, same, is, none_⟩ := last_such (fun a : Act σ => names.any a.gives) acts
    ⟨act, mem, List.any_eq_true.2 ⟨n, inside, gives⟩⟩
  have quietRest : ∀ b ∈ rest, ∀ n ∈ names, b.gives n = false := by
    intro b hb n hn
    have no : names.any b.gives = false := none_ b hb
    rw [List.any_eq_false] at no
    simpa using no n hn
  refine ⟨init ++ [last], rest, same, ?_, quietRest⟩
  have cut := evaluating_append (init := pre ++ init) (rest := rest ++ post) (last := last) is fun b hb =>
    (List.mem_append.1 hb).elim (quietRest b) (quiet b)
  rw [same, show pre ++ (init ++ [last] ++ rest ++ post) = pre ++ init ++ [last] ++ (rest ++ post) by
    simp only [List.append_assoc], cut, List.append_assoc]

theorem subscripts_append (a b : SPath) : SPath.subscripts (a ++ b) = SPath.subscripts a ++ SPath.subscripts b := by
  unfold SPath.subscripts
  exact List.filterMap_append

/-- What the acts have made has a type. -/
theorem made_typed (laws : StateLaws σ) {n : String} {acts : List (Act σ)} {st : State σ} (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (rootless : Formed.Rootless acts) (h : Makes acts n) :
    ∃ ty, (st.applyAll acts).tyOf ((st.applyAll acts).canon n) = some ty := by
  obtain ⟨act, mem, main⟩ := h
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have both := formed.2
  simp only [State.actsFormed, Bool.and_eq_true] at both
  have wf1 := acts_wellFormed laws wf formed.1
  obtain ⟨ty, typed⟩ := main_typed laws wf1 main both.1
  refine ⟨ty, ?_⟩
  rw [State.applyAll_append]
  exact type_kept laws (st := (st.applyAll xs).perform act) (acts := ys)
    ((transfersExtend σ (fun _ _ => false) laws).2.1 _ act wf1 both.1).2 both.2
    (fun x inside => rootless x (List.mem_append_right _ (List.mem_cons_of_mem _ inside))) typed

/-! ## What a formed act has at its place -/

/-- An act formed at a place below a root finds a type at its path and values at its
offsets. -/
theorem place_captured {st : State σ} {act : Act σ} {r : String} {p : SPath}
    (place : act.place? = some ⟨.root r, p⟩) (formed : act.formedIn st = true) :
    (st.versionType r p).isSome = true ∧ p.subscripts.all st.readsVal = true := by
  have capture : ∀ {r p}, st.capturePath r p = true →
      (st.versionType r p).isSome = true ∧ p.subscripts.all st.readsVal = true := fun h => by
    unfold State.capturePath at h
    exact Bool.and_eq_true_iff.1 h
  have some_ : ∀ {ty : Option σ.Ty} {g : σ.Ty → Bool}, ty.any g = true → ty.isSome = true := by
    intro ty g h
    cases ty with
    | none => cases h
    | some _ => rfl
  cases act with
  | read name root path =>
    simp only [Act.place?, Option.some.injEq, ActPath.mk.injEq, PathBase.root.injEq] at place
    obtain ⟨rfl, rfl⟩ := place
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact capture formed.1.2
  | measureAt name root path m =>
    simp only [Act.place?, Option.some.injEq, ActPath.mk.injEq, PathBase.root.injEq] at place
    obtain ⟨rfl, rfl⟩ := place
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact capture formed.1.2
  | form name root path ty extent =>
    simp only [Act.place?, Option.some.injEq, ActPath.mk.injEq, PathBase.root.injEq] at place
    obtain ⟨rfl, rfl⟩ := place
    simp only [Act.formedIn, State.referencePath, Bool.and_eq_true] at formed
    exact ⟨some_ formed.1.2.2, formed.1.2.1⟩
  | formRange name len root path ty sel e =>
    simp only [Act.place?, Option.some.injEq, ActPath.mk.injEq, PathBase.root.injEq] at place
    obtain ⟨rfl, rfl⟩ := place
    simp only [Act.formedIn, State.referenceRange, Bool.and_eq_true] at formed
    refine ⟨?_, formed.1.1.1.2.1⟩
    have typed := formed.1.1.1.2.2
    cases type : st.versionType root path with
    | none => simp [type] at typed
    | some _ => rfl
  | write root path w ver =>
    simp only [Act.place?, Option.some.injEq, ActPath.mk.injEq, PathBase.root.injEq] at place
    obtain ⟨rfl, rfl⟩ := place
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact capture formed.1.1.1.1.2
  | _ => simp [Act.place?] at place

/-- The type at a path of a root's version. -/
theorem versionType_at {st : State σ} (well : st.WellFormed = true) {r ver : String} (at_ : st.rootVer r = some ver)
    {base : σ.Ty} (type : st.tyOf ver = some base) (path : SPath) : st.versionType r path = pathTy σ base path := by
  have is := root_isVer (wellFormed_iff.1 well) at_
  unfold State.versionType
  rw [at_, Option.bind_some]
  unfold State.isVer at is
  unfold State.tyOf at type
  cases node : st.node? ver with
  | none =>
    rw [node] at is
    cases is
  | some n =>
    obtain ⟨name, kind, t⟩ := n
    rw [node] at is type
    have type : t = base := Option.some.inj type
    subst type
    cases kind with
    | val _ => cases is
    | ver _ => rfl

end FormsProof

namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend RootTypes

section Edge

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {fn : SourceFn} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {held : SValuation → Prop}

/-! ## The named constants on an edge -/

/-- Where an edge starts the stores hold the named constants as the setting folds them. -/
theorem _root_.Kernel.EdgeFrom.folds (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (origin : EdgeFrom R src m prior s f st a held) : StoresFold a := by
  cases origin with
  | point _ _ state stands =>
    exact (taken_covers covered R src accepts reads laws sound (acts := []) rfl state (standing_run stands)
      (.nil _ _ _)).2.1
  | called _ before _ _ _ _ _ _ _ _ _ into state stands taken =>
    obtain ⟨_, formed, _⟩ := call_continues_of_reads accepts reads laws into state
    exact constantsInStore_stores
      (taken_covers covered R src accepts reads laws sound formed state (standing_run stands) taken).2.1 rfl rfl

/-- So they do at each cut of an edge that a run reaches. -/
theorem _root_.Kernel.OnEdge.folds {acts : List (Act (R.setting src))} (covered : StepStaysCovered)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesSound (R.setting src) (R.derives src)) (edge : OnEdge R src m prior s f acts st a held)
    (some_ : ∃ v, held v) : StoresFold a := by
  obtain ⟨_, _, _, _, _, _, _, origin, taken⟩ := edge
  obtain ⟨v, holds⟩ := some_
  obtain ⟨_, entry, constants⟩ := acts_keepConstants taken holds
  exact storesFold_kept (origin.folds covered accepts reads laws sound) entry constants

/-! ## The type of a place's root -/

/-- A root that a typed place starts from is that of a binding of the function. -/
theorem typed_root (reads : R.Reads src) (hf : fn ∈ (R.source src).fns) {pt : SourcePt} {tree : Tree}
    {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn pt)
    {p : Tree} {x : Tok} {steps more : List Tree} {r : String}
    (typed : (q, written (placeExpr (.node p.prod (p.kids ++ more)))) ∈ typedExprs fn)
    (kids : p.kids = .node "pbase" [.leaf x] :: steps) (scope : List.lookup x.text rd.names = some r) :
    r ∈ bindingRoots fn := by
  obtain ⟨mv, atoms, rfl, namesBound, _⟩ := reading_scope reads hf listed
  have whole : (Tree.node p.prod (p.kids ++ more)).kids = .node "pbase" [.leaf x] :: (steps ++ more) := by
    show p.kids ++ more = _
    rw [kids, List.cons_append]
  have typed : (q, placeExpr (mv.written (.node p.prod (p.kids ++ more)))) ∈ typedExprs fn := by
    rw [show mv.written (placeExpr (.node p.prod (p.kids ++ more))) =
        placeExpr (mv.written (.node p.prod (p.kids ++ more))) from
      (written_expr (.node "atom" [.node p.prod (p.kids ++ more)])).trans (congrArg atomExpr (written_single _))] at typed
    exact typed
  have fit : Each Fit (mv.written (.node p.prod (p.kids ++ more))) :=
    ((typed_fit reads hf _ typed).kid (k := .node "atom" [mv.written (.node p.prod (p.kids ++ more))])
      List.mem_cons_self).kid List.mem_cons_self
  obtain ⟨_, _, _, word⟩ := place_shape atoms fit whole
  exact (namesBound _ _ word scope).2

/-- The versions a binding has on an edge have one type. -/
theorem _root_.Kernel.OnEdge.binding_type (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (found : (R.source src).fn? f.point.fn = some fn)
    {xs ys : List (Act (R.setting src))} (edge : OnEdge R src m prior s f (xs ++ ys) st a held) {r : String}
    (bound : r ∈ bindingRoots fn) :
    ∃ t, (∀ ver, st.rootVer r = some ver → st.tyOf ver = t) ∧
      ∀ ver, (st.applyAll xs).rootVer r = some ver → (st.applyAll xs).tyOf ver = t := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
  have named : (SPt.of f.point).fn = fn.name := (eq_of_beq (by have is := List.find?_some found; exact is)).symm
  have one := (coded R src accepts reads laws hf).along _ st0 _ before ((xs ++ ys) ++ after) transfer named
    (List.append_assoc _ _ _)
  have two := (coded R src accepts reads laws hf).along _ st0 _ (before ++ xs) (ys ++ after) transfer named
    (by simp only [List.append_assoc])
  rw [State.applyAll_append] at two
  exact ⟨rootTy r, fun ver at_ => (roots_typed reads hf map.toMapGiven one.1 one.2).bindings r bound ver at_,
    fun ver at_ => (roots_typed reads hf map.toMapGiven two.1 two.2).bindings r bound ver at_⟩

/-- A place reached with no reference, that the reading types nowhere, has no steps. -/
theorem bare_path {rd : ActReads (R.setting src)} {name : String} {fuel : Nat} {p : Tree}
    {acts : List (Act (R.setting src))} {at_ : PlaceAt} (gives : placeActs rd name fuel p = some (acts, at_))
    (direct : at_.through = none) {more : List Tree} (bare : barePlace (.node p.prod (p.kids ++ more)) = true) :
    at_.path = [] := by
  cases fuel with
  | zero =>
    unfold placeActs at gives
    cases gives
  | succ fuel =>
    obtain ⟨x, r, steps, kids, _, ⟨_, walk, _⟩ | ⟨_, _, _, _, _, _, _, _, _, goes, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, goes, _⟩⟩ := place_cases gives
    · have as_ := steps_as _ _ _ _ _ walk
      have none_ := bare_steps kids bare
      cases steps with
      | nil =>
        cases path : at_.path with
        | nil => rfl
        | cons _ _ =>
          rw [path] at as_
          exact False.elim as_
      | cons k rest =>
        cases path : at_.path with
        | nil => rfl
        | cons step tail =>
          rw [path] at as_
          have first : ((k :: rest).take 1).any isReferentStep = false := by
            show (isReferentStep k || false) = false
            rw [Bool.or_false, step_no_referent as_.1]
          rw [first, ite_eq_right (by decide)] at none_
          cases none_
    · rw [direct] at goes
      cases goes
    · rw [direct] at goes
      cases goes

/-- Where a later act goes to a place below an ordinary root, the type of the root's version
has the path. -/
theorem _root_.Kernel.OnEdge.own_leads (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (found : (R.source src).fn? f.point.fn = some fn)
    {later : List (Act (R.setting src))} (edge : OnEdge R src m prior s f later st a held) {tree : Tree}
    {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {p : Tree} (on : WalkedOn fn q written p) {name : String} {fuel' : Nat} {as : List (Act (R.setting src))}
    {at_ : PlaceAt} (gives : placeActs rd name fuel' p = some (as, at_)) (direct : at_.through = none) {r : String}
    (root : at_.root = some r)
    (use : at_.path = [] ∨ ∃ act ∈ later, ∃ more, act.place? = some ⟨.root r, at_.path ++ more⟩) {ver : String}
    (at_ver : st.rootVer r = some ver) {base : (R.setting src).Ty} (type : st.tyOf ver = some base) :
    (pathTy (R.setting src) base at_.path).isSome = true := by
  rcases use with empty | ⟨act, mem, more, place⟩
  · rw [empty]
    rfl
  obtain ⟨more', typed | bare⟩ := on
  case inr =>
    rw [bare_path gives direct bare]
    rfl
  obtain ⟨wf, formed⟩ := edge.formed accepts reads laws
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem mem
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have next := formed.2
  simp only [State.actsFormed, Bool.and_eq_true] at next
  obtain ⟨kind, _⟩ := place_captured place next.1
  obtain ⟨s', kind⟩ := Option.isSome_iff_exists.1 kind
  obtain ⟨ver', t, at', type', leads⟩ := versionType_spec kind
  have bound : r ∈ bindingRoots fn := by
    cases fuel' with
    | zero =>
      unfold placeActs at gives
      cases gives
    | succ fuel' =>
      obtain ⟨x, r', steps, kids, scope, ⟨_, _, root', _⟩ | ⟨_, _, _, _, _, _, _, _, _, goes, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, goes, _⟩⟩ := place_cases gives
      · rw [root] at root'
        cases root'
        exact typed_root reads (List.mem_of_find?_eq_some found) listed typed kids scope
      · rw [direct] at goes
        cases goes
      · rw [direct] at goes
        cases goes
  obtain ⟨u, here, there⟩ := edge.binding_type accepts reads laws found bound
  have same : some t = some base := type'.symm.trans ((there ver' at').trans ((here ver at_ver).symm.trans type))
  cases same
  rw [pathTy_append] at leads
  obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.1 leads
  rw [first] <;> rfl

end Edge

/-! ## The value a judgment reads -/

section Judged

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The judgments of a place below an ordinary root read, at a cut `S` of the edge, the value
the store has at the place after the acts of operands `rest`, where a later act goes to the
place or on from it. -/
theorem own_based (given : OperandPremises env start received m prior s f K fn rd q written)
    (inside : PartsInside (R.setting src)) {rest later : List (Act (R.setting src))} {S T : State (R.setting src)}
    {c1 c : ArrivalAt (R.setting src)} {mid out : SValuation → Prop} (edge : OnEdge R src m prior s f (rest ++ later) S c1 mid)
    (taken : ActsTaken (R.setting src) S rest c1 c mid out) (empties : EmptiesAll rd.names rest) (is : T = S.applyAll rest)
    (placed : NamesPlaced rd.names f.readAct T c out) {x r : String} (scope : List.lookup x rd.names = some r)
    {front : SPath} (known : ∀ y ∈ SPath.subscripts front, ∃ ty, S.tyOf (S.canon y) = some ty)
    (use : ∃ l1 act l2 more, later = l1 ++ act :: l2 ∧ act.place? = some ⟨.root r, front ++ more⟩) {v : SValuation}
    (holds : out v) (covers : CoversUnder (R.setting src) T c v) {w : Owned}
    (here : ownedAt c.store (Place.binding f.readAct r) = some w) {ver : String} (at_ver : T.rootVer r = some ver)
    {base : (R.setting src).Ty} (type : T.tyOf ver = some base) {d : Path} {t : (R.setting src).Ty} {U : Owned}
    (walk : walkPath (R.setting src) (offsetAt (R.setting src) T v) w base front = some (d, t)) (there : w.at? d = some U) :
    ∃ v1, mid v1 ∧ CoversUnder (R.setting src) S c1 v1 ∧ StoresFold c1 ∧ S.WellFormed = true ∧
      AfterTaken f.readAct S T c1.store c.store v1 v ∧ S.formal? r = none ∧
        PlaceBased (R.setting src) S c1 v1 ⟨.root r, front⟩ U t := by
  subst is
  obtain ⟨wit, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  obtain ⟨wf, formed⟩ := edge.formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have rootless : Formed.Rootless rest := fun act mem => (empties act mem).1
  have own := edge.named h.accepts h.reads h.laws given.fn_ listed scope
  have stay := places_stay taken rootless ⟨v, holds, covers⟩
  have placed1 : NamesPlaced rd.names f.readAct S c1 mid := by
    intro _ _ _ x' r' scope'
    rw [← stay]
    exact placed v holds covers x' r' scope'
  obtain ⟨v1, holds1, covers1, after⟩ := after_taken h.laws taken empties wf formed.1 (fun pre post split_ x' r' scope' => by
    subst split_
    have formed0 := formed.1
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed0
    rw [BindingKeys.formal_after h.laws r' wf formed0.1 fun act mem => rootless act (List.mem_append_left _ mem)]
    exact (edge.named h.accepts h.reads h.laws given.fn_ listed scope').1) placed1 v holds covers
  have at1 : S.rootVer r = some ver := by
    rcases after.roots r with same | ⟨gone, _, _⟩
    · rw [← same]
      exact at_ver
    · have some_ := owned_root here
      rw [gone] at some_
      cases some_
  have type1 : S.tyOf ver = some base := (after.carried.type (after.carried.version at1)).symm.trans type
  have here1 : ownedAt c1.store (Place.binding f.readAct r) = some w :=
    (owned_emptied after.store (owned_root here)).symm.trans here
  have index : ∀ y ∈ SPath.subscripts front, contentIndex (evalAll (R.setting src) v1 S) (S.canon y) =
      offsetAt (R.setting src) (S.applyAll rest) v y := by
    intro y mem
    obtain ⟨ty, typed⟩ := known y mem
    unfold offsetAt
    rw [after.carried.names y (RootTypes.known_of_ty typed)]
    exact (after.carried.index (has_of_tyOf typed)).symm
  have walk1 : walkPath (R.setting src) (contentIndex (evalAll (R.setting src) v1 S)) w base (front.canonical S.canon) =
      some (d, t) := by
    rw [walk_renamed, walkPath_congr w base front index]
    exact walk
  have place1 : v1.place r = some (Place.binding f.readAct r) := by
    rw [covers1.2.1]
    exact placed1 v1 holds1 covers1 x r scope
  have selected := selected_of_walk (ks := []) here1 walk1
  have got := get_part (ownedAt_get here1) there
  have named := own_placed h.laws inside covers1 own.1 at1 type1 place1 selected (owned_of_get got)
  obtain ⟨l1, act, l2, more, rfl, place⟩ := use
  have next := formed.2
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at next
  have using_ := next.2
  simp only [State.actsFormed, Bool.and_eq_true] at using_
  have captured := place_captured place using_.1
  have offsets : (SPath.subscripts front).all S.readsVal = true := List.all_eq_true.2 fun y mem => by
    obtain ⟨ty, typed⟩ := known y mem
    have at_ := List.all_eq_true.1 captured.2 y (by
      rw [subscripts_append]
      exact List.mem_append_left _ mem)
    rw [← State.applyAll_append, readsVal_acts h.laws wf typed (by
      rw [FormsProof.actsFormed_append, Bool.and_eq_true]
      exact ⟨formed.1, next.1⟩)] at at_
    exact at_
  have leads : S.versionType r front = some t := (versionType_at wf at1 type1 front).trans (walk_type walk)
  have capture : S.capturePath r front = true := by
    unfold State.capturePath
    rw [leads, offsets]
    rfl
  refine ⟨v1, holds1, covers1, edge.folds given.covered h.accepts h.reads h.laws h.sound ⟨v1, holds1⟩, wf, after, own.1, ?_⟩
  exact based_root h.laws wf (edge.runs_listed h.accepts h.reads h.laws given.fn_) covers1
    (q := { root := some r, path := front }) rfl
    (fun name fresh => by simp only [Act.formedIn, fresh, capture, own.1, Option.all_none, Bool.and_self]) got
    ⟨fun r' same => by
      have same : some r = some r' := same
      cases same
      exact named, fun none_ => by
      have none_ : some r = none := none_
      cases none_⟩
    ⟨fun r' same d formal => by
      have same : some r = some r' := same
      cases same
      rw [own.1] at formal
      cases formal, fun none_ => by
      have none_ : some r = none := none_
      cases none_⟩ leads

/-- The offset of a subscript of a place below an ordinary root is below the length of the
value it selects in. -/
theorem own_index (given : OperandPremises env start received m prior s f K fn rd q written)
    (inside : PartsInside (R.setting src)) (counts : CountWords (R.setting src)) {p : Tree} {name : String} {fuel : Nat}
    {acts later : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    (direct : at_.through = none) {r : String} (root : at_.root = some r) {st0 T : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : OnEdge R src m prior s f (acts ++ later) st0 b held) (is : T = st0.applyAll acts)
    (taken : ActsTaken (R.setting src) st0 acts b c held out) (placed : NamesPlaced rd.names f.readAct T c out)
    (use : ∃ act ∈ later, ∃ more, act.place? = some ⟨.root r, at_.path ++ more⟩) {v : SValuation} (holds : out v)
    (covers : CoversUnder (R.setting src) T c v) (offsets : ∀ y ∈ SPath.subscripts at_.path, OffsetTyped T v y)
    {w : Owned} (here : ownedAt c.store (Place.binding f.readAct r) = some w) {ver : String}
    (at_ver : T.rootVer r = some ver) {base : (R.setting src).Ty} (type : T.tyOf ver = some base)
    (typed : (R.setting src).typed w base = true) (leads : (pathTy (R.setting src) base at_.path).isSome = true)
    {front tail : SPath} {i : String} (split_ : at_.path = front ++ .index i :: tail) {d : Path} {t : (R.setting src).Ty}
    {U : Owned} (walk : walkPath (R.setting src) (offsetAt (R.setting src) T v) w base front = some (d, t))
    (there : w.at? d = some U) : StepHolds (R.setting src) (offsetAt (R.setting src) T v) U t (.index i) := by
  obtain ⟨wit, permits, h⟩ := given.premises
  have whole : at_.path = (front ++ [.index i]) ++ tail := by rw [split_, List.append_assoc] <;> rfl
  have among : ∀ y ∈ SPath.subscripts (front ++ [.index i]), y ∈ SPath.subscripts at_.path := fun y mem => by
    rw [whole, subscripts_append]
    exact List.mem_append_left _ mem
  have last : i ∈ SPath.subscripts (front ++ [.index i]) := by
    rw [subscripts_append]
    exact List.mem_append_right _ List.mem_cons_self
  intro z index
  obtain ⟨z', content, valued⟩ := offsets i (among i last)
  have same : z' = z := by
    unfold offsetAt contentIndex contentValue at index
    rw [content] at index
    exact Option.some.inj index
  subst same
  obtain ⟨ti, typeI⟩ := tyOf_of_node (node_of_content content)
  have typedI : typedHeld (R.setting src) (.owned (.int 64 false z')) ti = true := valued _ _ content typeI
  refine ⟨counts.counts z' ti (typedHeld_owned typedI), fun n measure => ?_⟩
  obtain ⟨act, mem, more, place⟩ := use
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem mem
  have place : act.place? = some ⟨.root r, front ++ .index i :: (tail ++ more)⟩ := by
    rw [place, split_, List.append_assoc] <;> rfl
  obtain ⟨wf0, formed⟩ := edge.formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at formed
  have rootless : Formed.Rootless acts := (Formed.walks_rootless rd fuel).place _ _ _ found
  have wf1 : (st0.applyAll acts).WellFormed = true := acts_wellFormed h.laws wf0 formed.1
  have made := (place_made found).1
  have namesIs : (⟨.root r, front ++ .index i :: (tail ++ more)⟩ : ActPath).namesTo (front.length + 1) =
      SPath.subscripts (front ++ [.index i]) := by
    have cut : (front ++ SStep.index i :: (tail ++ more)).take (front.length + 1) = front ++ [.index i] := by
      rw [show front ++ SStep.index i :: (tail ++ more) = (front ++ [.index i]) ++ (tail ++ more) by simp,
        List.take_left' (by simp)]
    unfold ActPath.namesTo
    show [] ++ SPath.subscripts ((front ++ SStep.index i :: (tail ++ more)).take (front.length + 1)) = _
    rw [cut, List.nil_append]
  have edge' := edge
  obtain ⟨st00, a0, before, after, inputs, transfer, start_, _, _⟩ := edge'
  obtain ⟨done, rest, cutActs, cutIs, quiet⟩ := evaluating_within (names := SPath.subscripts (front ++ [.index i]))
    (pre := before) (acts := acts) (post := l1) (by
      obtain ⟨one, inActs, main⟩ := made i (among i last)
      exact ⟨i, last, one, inActs, main_gives main⟩)
    (fun x hx n' hn => not_given h.laws wf1 formed.2.1 (Makes.known h.laws wf0 formed.1 (made n' (among n' hn))) x hx)
  subst cutActs
  have judged := h.accepts.states
  unfold stateRejections at judged
  simp only [List.append_eq_nil_iff] at judged
  obtain ⟨len, long, asked⟩ := subscript_at judged.1.1.1.1.1.1.1.2 (pre := before ++ ((done ++ rest) ++ l1))
    (post := l2 ++ after) (p := SPt.of f.point) (st := st00) (act := act)
    (by simpa only [List.append_assoc, List.cons_append] using transfer) place
  rw [namesIs, cutIs, State.applyAll_append, ← start_] at long
  have formedDone := formed.1
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formedDone
  have inDone : ∀ y ∈ SPath.subscripts (front ++ [.index i]), Makes done y := fun y hy => by
    obtain ⟨one, inActs, main⟩ := made y (among y hy)
    rcases List.mem_append.1 inActs with inside_ | outside_
    · exact ⟨one, inside_, main⟩
    · have no := quiet one outside_ y hy
      rw [main_gives main] at no
      cases no
  have rootless1 : Formed.Rootless done := fun x mem => rootless x (List.mem_append_left _ mem)
  have typedAt : ∀ y ∈ SPath.subscripts (front ++ [.index i]),
      ∃ ty, (st0.applyAll done).tyOf ((st0.applyAll done).canon y) = some ty := fun y hy =>
    made_typed h.laws wf0 formedDone.1 rootless1 (inDone y hy)
  obtain ⟨c1, mid, first, second⟩ := taken_split done taken
  have edge1 : OnEdge R src m prior s f (rest ++ (l1 ++ act :: l2)) (st0.applyAll done) c1 mid :=
    onEdge_after (by rw [← List.append_assoc]; exact edge) first
  have empties : EmptiesAll rd.names rest := fun x mem =>
    (operands_empty rd fuel).place _ _ _ found x (List.mem_append_right _ mem)
  obtain ⟨x, scope⟩ := direct_root found direct root
  obtain ⟨v1, _, covers1, folds, _, later, own, based⟩ := own_based given inside edge1 second empties
    (is.trans (State.applyAll_append _ _ _)) placed scope (front := front) (fun y hy => typedAt y (by
      rw [subscripts_append]
      exact List.mem_append_left _ hy)) ⟨l1, act, l2, .index i :: (tail ++ more), rfl, place⟩ holds covers here at_ver type
    walk there
  have typedU : (R.setting src).typed U t = true := h.laws.parts _ w base front d t U typed walk there
  have noInt : ∀ b' s' z'', U ≠ .int b' s' z'' := by
    intro b' s' z'' same
    subst same
    have int := h.reads.integers _ _ _ _ typedU
    rw [split_, pathTy_append, walk_type walk, Option.bind_some, int] at leads
    simp [pathTy, h.laws.int_no_element] at leads
  have offset : OperandHolds (R.setting src) (st0.applyAll done) v1 i (.owned (.int 64 false z')) := by
    obtain ⟨t1, type1⟩ := typedAt i last
    have has_ := has_of_tyOf type1
    have canon := later.carried.names i (RootTypes.known_of_ty type1)
    rw [canon] at content typeI
    refine ⟨(later.carried.content has_).symm.trans content, ti, (later.carried.type has_).symm.trans typeI, typedI⟩
  have below := based.bound h.laws h.sound folds typedU noInt (.inr (by
    unfold State.startsInRun
    dsimp only
    rw [unprojected own]
    rfl)) offset measure (madeName_of (by decide)) (madeName_of (by decide)) long asked
  exact of_decide_eq_true below

variable (R src f rd) in
/-- Where an act goes to a place with a payload step after the place's own acts, the acts
from the last that can say which variant the enum has [REF-1] to the end of the place's are
those of operands: none writes a part of a root or gives one a new value. -/
def PayloadsSettled : Prop :=
  ∀ {name fuel p acts at_ before later after st00}, placeActs rd name fuel p = some (acts, at_) →
    (SPt.of f.point, some st00, before ++ (acts ++ later) ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
      ∀ {base front u g tail}, (⟨base, at_.path⟩ : ActPath) ∈ at_.paths → at_.path = front ++ .payload u g :: tail →
        (∃ act ∈ later, ∃ more, act.place? = some ⟨base, at_.path ++ more⟩) →
          ∃ l1 act l2 more done rest, later = l1 ++ act :: l2 ∧ act.place? = some ⟨base, at_.path ++ more⟩ ∧
            before ++ acts = done ++ rest ∧
              (⟨base, at_.path ++ more⟩ : ActPath).settled front.length (before ++ (acts ++ l1)) = done ∧
                EmptiesAll rd.names rest

/-- A payload step of a place below an ordinary root names the variant the enum has. -/
theorem own_payload (given : OperandPremises env start received m prior s f K fn rd q written)
    (inside : PartsInside (R.setting src)) (settles : PayloadsSettled R src f rd) {p : Tree} {name : String} {fuel : Nat}
    {acts later : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    (direct : at_.through = none) {r : String} (root : at_.root = some r) {st0 T : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : OnEdge R src m prior s f (acts ++ later) st0 b held) (is : T = st0.applyAll acts)
    (taken : ActsTaken (R.setting src) st0 acts b c held out) (placed : NamesPlaced rd.names f.readAct T c out)
    (use : ∃ act ∈ later, ∃ more, act.place? = some ⟨.root r, at_.path ++ more⟩) {v : SValuation} (holds : out v)
    (covers : CoversUnder (R.setting src) T c v)
    {w : Owned} (here : ownedAt c.store (Place.binding f.readAct r) = some w) {ver : String}
    (at_ver : T.rootVer r = some ver) {base : (R.setting src).Ty} (type : T.tyOf ver = some base)
    (typed : (R.setting src).typed w base = true)
    {front tail : SPath} {u g : String} (split_ : at_.path = front ++ .payload u g :: tail) {d : Path}
    {t : (R.setting src).Ty} {U : Owned}
    (walk : walkPath (R.setting src) (offsetAt (R.setting src) T v) w base front = some (d, t))
    (there : w.at? d = some U) : StepHolds (R.setting src) (offsetAt (R.setting src) T v) U t (.payload u g) := by
  obtain ⟨wit, permits, h⟩ := given.premises
  obtain ⟨st00, a0, before, after, inputs, transfer, start_, origin, first⟩ := edge
  subst start_
  obtain ⟨l1, act, l2, more, done, rest, rfl, place, cut, cutIs, empties⟩ := settles found transfer (base := .root r)
    (by
      unfold PlaceAt.paths
      rw [root]
      exact List.mem_append_left _ (List.mem_singleton_self _)) split_ use
  have pathIs : at_.path ++ more = front ++ .payload u g :: (tail ++ more) := by
    rw [split_, List.append_assoc] <;> rfl
  rw [pathIs] at place cutIs
  have edge0 : OnEdge R src m prior s f (acts ++ (l1 ++ act :: l2)) (st00.applyAll before) b held :=
    ⟨st00, a0, before, after, inputs, transfer, rfl, origin, first⟩
  obtain ⟨wf0, formed⟩ := edge0.formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have rootless : Formed.Rootless acts := (Formed.walks_rootless rd fuel).place _ _ _ found
  -- What comes after the cut gives none of the names before the step.
  obtain ⟨rest', whole', quiet⟩ := settled_split (⟨.root r, front ++ .payload u g :: (tail ++ more)⟩ : ActPath) front.length
    (before ++ (acts ++ l1))
  have restIs : rest' = rest ++ l1 := by
    rw [cutIs, ← List.append_assoc, cut, List.append_assoc] at whole'
    exact (List.append_cancel_left whole').symm
  have namesIs : (⟨.root r, front ++ .payload u g :: (tail ++ more)⟩ : ActPath).namesTo front.length =
      SPath.subscripts front := by
    unfold ActPath.namesTo
    show [] ++ SPath.subscripts ((front ++ SStep.payload u g :: (tail ++ more)).take front.length) = _
    rw [List.take_left, List.nil_append]
  have known : ∀ y ∈ SPath.subscripts front,
      ∃ ty, (st00.applyAll done).tyOf ((st00.applyAll done).canon y) = some ty := by
    intro y hy
    obtain ⟨one, inActs, main⟩ := (place_made found).1 y (by
      rw [split_, subscripts_append]
      exact List.mem_append_left _ hy)
    have not_after : one ∉ rest := fun outside => by
      have no := (quiet one (by rw [restIs]; exact List.mem_append_left _ outside)).1
      rw [namesIs, List.any_eq_false] at no
      exact no y hy (main_gives main)
    rcases List.append_eq_append_iff.1 cut with ⟨own, doneIs, actsIs⟩ | ⟨_, _, restHas⟩
    · subst doneIs
      subst actsIs
      rw [State.applyAll_append]
      have formedOwn := formed.1
      rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formedOwn
      exact made_typed h.laws wf0 formedOwn.1 (fun x mem => rootless x (List.mem_append_left _ mem))
        ⟨one, (List.mem_append.1 inActs).resolve_right not_after, main⟩
    · exact absurd (by rw [restHas]; exact List.mem_append_right _ inActs) not_after
  have along := first.append taken
  rw [cut] at along
  obtain ⟨c1, mid, first1, second⟩ := taken_split done along
  have edge1 : OnEdge R src m prior s f (rest ++ (l1 ++ act :: l2)) (st00.applyAll done) c1 mid :=
    ⟨st00, a0, done, after, inputs, by
      have same : before ++ (acts ++ (l1 ++ act :: l2)) = done ++ (rest ++ (l1 ++ act :: l2)) := by
        rw [← List.append_assoc, cut, List.append_assoc]
      rw [← same]
      exact transfer, rfl, origin, first1⟩
  obtain ⟨x, scope⟩ := direct_root found direct root
  obtain ⟨v1, _, _, folds, _, _, _, based⟩ := own_based given inside edge1 second empties
    (by rw [is, ← State.applyAll_append, cut, State.applyAll_append]) placed scope (front := front) known
    ⟨l1, act, l2, .payload u g :: (tail ++ more), rfl, place⟩ holds covers here at_ver type walk there
  have judged := h.accepts.states
  unfold stateRejections at judged
  simp only [List.append_eq_nil_iff] at judged
  obtain ⟨view, enum, ty, bound, asked⟩ := payload_at judged.1.1.1.1.1.1.2 (pre := before ++ (acts ++ l1))
    (post := l2 ++ after) (p := SPt.of f.point) (st := st00) (act := act)
    (by simpa only [List.append_assoc, List.cons_append] using transfer) place
  rw [cutIs] at bound
  exact based.variant h.laws h.sound folds (h.laws.parts _ w base front d t U typed walk there) bound asked

/-- What acceptance settled of the steps of a place below an ordinary root holds where a
later act goes to the place. -/
theorem own_holds (given : OperandPremises env start received m prior s f K fn rd q written)
    (inside : PartsInside (R.setting src)) (counts : CountWords (R.setting src)) (settles : PayloadsSettled R src f rd)
    {p : Tree} {name : String} {fuel : Nat}
    {acts later : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    (direct : at_.through = none) {r : String} (root : at_.root = some r) {st0 T : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : OnEdge R src m prior s f (acts ++ later) st0 b held) (is : T = st0.applyAll acts)
    (taken : ActsTaken (R.setting src) st0 acts b c held out) (placed : NamesPlaced rd.names f.readAct T c out)
    (use : at_.path = [] ∨ ∃ act ∈ later, ∃ more, act.place? = some ⟨.root r, at_.path ++ more⟩) {v : SValuation}
    (holds : out v) (covers : CoversUnder (R.setting src) T c v)
    (offsets : ∀ y ∈ SPath.subscripts at_.path, OffsetTyped T v y)
    {w : Owned} (here : ownedAt c.store (Place.binding f.readAct r) = some w) {ver : String}
    (at_ver : T.rootVer r = some ver) {base : (R.setting src).Ty} (type : T.tyOf ver = some base)
    (typed : (R.setting src).typed w base = true) (leads : (pathTy (R.setting src) base at_.path).isSome = true) :
    StepsHold (R.setting src) (offsetAt (R.setting src) T v) w base at_.path := by
  intro front step tail split_ d t U walk there
  have use : ∃ act ∈ later, ∃ more, act.place? = some ⟨.root r, at_.path ++ more⟩ := use.resolve_left fun empty => by
    rw [split_] at empty
    exact absurd empty (by simp)
  cases step with
  | field g => trivial
  | payload u g =>
    exact own_payload given inside settles found direct root edge is taken placed use holds covers here at_ver type typed
      split_ walk there
  | index i =>
    exact own_index given inside counts found direct root edge is taken placed use holds covers offsets here at_ver type
      typed leads split_ walk there

/-- Where a later act uses a place found with no reference, one goes to it by its root. -/
theorem _root_.Kernel.PlaceAt.InUse.direct {σ : StateSetting} {at_ : PlaceAt} {st : State σ} {later : List (Act σ)}
    (use : at_.InUse st later) (direct : at_.through = none) {r : String} (root : at_.root = some r) :
    at_.path = [] ∨ ∃ act ∈ later, ∃ more, act.place? = some ⟨.root r, at_.path ++ more⟩ := by
  refine use.2.1.imp id fun ⟨act, mem, ⟨base, path⟩, among, more, place⟩ => ⟨act, mem, more, ?_⟩
  obtain ⟨same, by_root, by_ref⟩ := paths_path among
  have same : path = at_.path := same
  subst same
  cases base with
  | root r' =>
    have known := by_root r' rfl
    rw [root] at known
    cases known
    exact place
  | through ref =>
    have known := by_ref ref rfl
    rw [direct] at known
    cases known

/-- What the cut where a place was found has of an ordinary root that holds a value of its
own, where a later act uses the place. -/
theorem own_base (given : OperandPremises env start received m prior s f K fn rd q written)
    (inside : PartsInside (R.setting src)) (counts : CountWords (R.setting src)) (settles : PayloadsSettled R src f rd)
    {p : Tree} {at_ : PlaceAt} {later : List (Act (R.setting src))} {st : State (R.setting src)}
    {c : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (cut : FoundCut R src m prior s f fn rd q written p at_ later st c out) (direct : at_.through = none) (r : String)
    (root : at_.root = some r) (use : at_.InUse st later) (v : SValuation) (holds : out v)
    (covers : CoversUnder (R.setting src) st c v) (kp : KeyedPlace)
    (reached : Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v kp) (w : Owned)
    (here : ownedAt c.store (Place.binding f.readAct r) = some w) :
    ∃ ver base, OwnBase (R.setting src) (R.params src) (R.source src) f.readAct r (reachedSteps (p.kids.drop 1))
      at_.path st c v ver base w := by
  obtain ⟨wit, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  obtain ⟨name, fuel, acts, st0, b, held, found, edge, placed, taken, is⟩ := cut.acts
  have edge1 : OnEdge R src m prior s f later st c out := by
    rw [is]
    exact onEdge_after edge taken
  have placed1 : NamesPlaced rd.names f.readAct st c out := by
    rw [is]
    exact placed.after taken ((Formed.walks_rootless rd fuel).place _ _ _ found)
  obtain ⟨x, scope⟩ := direct_root found direct root
  have own := edge1.named h.accepts h.reads h.laws given.fn_ listed scope
  obtain ⟨ver, at_ver⟩ := Option.isSome_iff_exists.1 (use.1 direct r root)
  obtain ⟨base, type⟩ := Writes.version_typed (wellFormed_iff.1 (edge1.formed h.accepts h.reads h.laws).1) at_ver
  have place := placed1 v holds covers x r scope
  have typed := (own_version_typed covers own.1 at_ver place (ownedAt_get here)).2 base type
  have used := use.direct direct root
  have leads := edge1.own_leads h.accepts h.reads h.laws given.fn_ listed cut.walked found direct root used at_ver type
  have offsets : ∀ y ∈ SPath.subscripts at_.path, OffsetTyped st v y := by
    rcases reached with ⟨_, _, _, says⟩ | ⟨ref, goes, _⟩
    · obtain ⟨_, _, _, _, _, offsets⟩ := says
      exact offsets
    · rw [direct] at goes
      cases goes
  exact ⟨ver, base, {
    own := own.1
    direct := own.2
    version := at_ver
    type
    placed := by
      rw [covers.2.1]
      exact place
    here
    typed
    selects := edge1.own_selects h.accepts h.reads h.laws given.fn_ listed cut.walked found direct root at_ver type
    leads
    holds := own_holds given inside counts settles found direct root edge is taken placed1 used holds covers offsets here
      at_ver type typed leads }⟩

end Judged

end DescribeProof

end Kernel
