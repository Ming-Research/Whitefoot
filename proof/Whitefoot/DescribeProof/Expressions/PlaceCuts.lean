module

public import Whitefoot.DescribeProof.Expressions.AfterTaken
public import Whitefoot.DescribeProof.Expressions.FoundBefore
public import Whitefoot.DescribeProof.Expressions.ListedRuns
public import Whitefoot.DescribeProof.Expressions.OffsetReads
public import Whitefoot.DescribeProof.Expressions.PlacesJoined
public import Whitefoot.DescribeProof.Expressions.PlaceTypes
public import Whitefoot.DescribeProof.Expressions.PlaceViews
public import Whitefoot.DescribeProof.Transfers

/-!
# The cuts where the steps of a place are judged (part L8, #2200)

Acceptance judges a step of a place at the last act that gives the place before it, or the
step's own offset. The walk of a place says what it found after all the acts of the place.
Between the two an operand may take a binding (`AfterTaken`). Here what the later cut has
of a place below an ordinary root is taken back to the earlier one, and what was judged
there holds of the value found:

- `OnEdge.folds`: on an edge the stores hold the named constants as the setting folds them;
- `place_captured`: an act formed at a place below a root finds a type at its path and
  values at its offsets;
- `own_based`: the judgments of a place below an ordinary root read the value the walk found;
- `own_index`, `own_payload`: so a subscript is below the length of what it selects in, and
  a payload step names the variant the enum has;
- `own_base`: what the walk of a place takes of an ordinary root.
-/

@[expose] public section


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

/-- What the acts have made has a type. -/
theorem made_typed (laws : StateLaws σ) {n : String} {acts : List (Act σ)} {st : State σ} (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (rootless : Formed.Rootless acts) (h : DescribeProof.ActsMake acts n) :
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
theorem _root_.Kernel.EdgeFrom.folds (covered : RunsCovered) (accepts : R.Accepts src) (reads : R.Reads src)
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
theorem _root_.Kernel.OnEdge.folds {acts : List (Act (R.setting src))} (covered : RunsCovered)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesSound (R.setting src) (R.derives src)) (edge : OnEdge R src m prior s f acts st a held)
    (some_ : ∃ v, held v) : StoresFold a := by
  obtain ⟨_, _, _, _, _, _, _, origin, taken⟩ := edge
  obtain ⟨v, holds⟩ := some_
  obtain ⟨_, entry, constants⟩ := acts_keepConstants taken holds
  exact storesFold_kept (origin.folds covered accepts reads laws sound) entry constants

end Edge

/-! ## The value a judgment reads -/

section Judged

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The acts of operands `rest` after a cut `S` of the edge leave what `AfterTaken` says. -/
theorem operands_after (given : OperandPremises env start received m prior s f K fn rd q written)
    {rest later : List (Act (R.setting src))} {S : State (R.setting src)}
    {c1 c : ArrivalAt (R.setting src)} {mid out : SValuation → Prop} (edge : OnEdge R src m prior s f (rest ++ later) S c1 mid)
    (taken : ActsTaken (R.setting src) S rest c1 c mid out) (empties : EmptiesAll rd.names rest)
    (placed : NamesPlaced rd.names f.readAct (S.applyAll rest) c out) {v : SValuation}
    (holds : out v) (covers : CoversUnder (R.setting src) (S.applyAll rest) c v) :
    S.WellFormed = true ∧ S.actsFormed rest = true ∧ (S.applyAll rest).actsFormed later = true ∧
      (∀ r, (S.applyAll rest).formal? r = S.formal? r) ∧ (∀ d, c.capture d = c1.capture d) ∧
      ∃ v1, mid v1 ∧ CoversUnder (R.setting src) S c1 v1 ∧ StoresFold c1 ∧
        AfterTaken f.readAct S (S.applyAll rest) c1.store c.store v1 v := by
  obtain ⟨wit, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  obtain ⟨wf, formed⟩ := edge.formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have rootless : Formed.Rootless rest := fun act mem => (empties act mem).1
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
  refine ⟨wf, formed.1, formed.2, fun r => BindingKeys.formal_after h.laws r wf formed.1 rootless, fun d => ?_, v1, holds1, covers1,
    edge.folds given.covered h.accepts h.reads h.laws h.sound ⟨v1, holds1⟩, after⟩
  unfold ArrivalAt.capture
  rw [stay, (acts_keepConstants taken holds).2.1]

/-- The value at a place a root's path names is what a judgment of the place reads there,
where a later act goes to the place or on from it. The offsets of its steps then have values. -/
theorem root_based (given : OperandPremises env start received m prior s f K fn rd q written)
    {rest later : List (Act (R.setting src))} {S : State (R.setting src)} {c1 : ArrivalAt (R.setting src)}
    {mid : SValuation → Prop} (edge : OnEdge R src m prior s f (rest ++ later) S c1 mid) {v1 : SValuation}
    (covers1 : CoversUnder (R.setting src) S c1 v1) {r : String} {front : SPath}
    (known : ∀ y ∈ SPath.subscripts front, ∃ ty, S.tyOf (S.canon y) = some ty)
    (use : ∃ l1 act l2 more, later = l1 ++ act :: l2 ∧ act.place? = some ⟨.root r, front ++ more⟩) {p : Place}
    {t : (R.setting src).Ty} {U : Owned} (named : placeUnder (R.setting src) S v1 r front = some p)
    (got : ownedAt c1.store p = some U) (leads : S.versionType r front = some t)
    (starts : ∀ d, S.formal? r = some d → d.mode.isNone = true ∨ ∃ i tail, front = .index i :: tail)
    (reads : ∀ d, S.formal? r = some d → FormalReadAt (R.setting src) S v1 c1 r front p U d) :
    PlaceBased (R.setting src) S c1 v1 ⟨.root r, front⟩ U t ∧ (SPath.subscripts front).all S.readsVal = true := by
  obtain ⟨wit, permits, h⟩ := given.premises
  obtain ⟨wf, formed⟩ := edge.formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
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
  have capture : S.capturePath r front = true := by
    unfold State.capturePath
    rw [leads, offsets]
    rfl
  have begins : ((S.formal? r).all fun d => d.mode.isNone || match front with
      | .index _ :: _ => true
      | _ => false) = true := by
    cases formal : S.formal? r with
    | none => rfl
    | some d =>
      show (d.mode.isNone || _) = true
      rcases starts d formal with plain | ⟨i, tail, rfl⟩
      · rw [plain, Bool.true_or]
      · exact Bool.or_true _
  refine ⟨based_root h.laws wf (edge.runs_listed h.accepts h.reads h.laws given.fn_) covers1
    (q := { root := some r, path := front }) rfl
    (fun name fresh => ?_) (ownedAt_get got) ⟨fun r' same => ?_, fun none_ => ?_⟩ ⟨fun r' same d formal => ?_, fun none_ => ?_⟩ leads, offsets⟩
  · show (S.fresh name && S.capturePath r front && _) = true
    rw [fresh, capture]
    exact begins
  · have same : some r = some r' := same
    cases same
    exact named
  · exact absurd (none_ : some r = none) (by simp)
  · have same : some r = some r' := same
    cases same
    exact reads d formal
  · exact absurd (none_ : some r = none) (by simp)

variable (R src m prior s f rd) in
/-- A cut `S` of the edge where acceptance judges a step of a place that the acts `acts` from
`st0` give: the acts `rest` of operands lead on from it to `T`, where the place has been found,
the offsets of the steps `front` before the one judged are made, as is the reference the place
is reached through, and a later act goes to the place by `base`. -/
structure JudgedCut (acts later : List (Act (R.setting src))) (st0 : State (R.setting src))
    (b : ArrivalAt (R.setting src)) (held : SValuation → Prop) (T : State (R.setting src))
    (c : ArrivalAt (R.setting src)) (out : SValuation → Prop) (base : PathBase) (front : SPath)
    (S : State (R.setting src)) (rest : List (Act (R.setting src))) (c1 : ArrivalAt (R.setting src))
    (mid : SValuation → Prop) : Prop where
  is : T = S.applyAll rest
  edge : OnEdge R src m prior s f (rest ++ later) S c1 mid
  taken : ActsTaken (R.setting src) S rest c1 c mid out
  empties : EmptiesAll rd.names rest
  known : ∀ y ∈ SPath.subscripts front, ∃ ty, S.tyOf (S.canon y) = some ty
  own : ∀ ref, base = .through ref → ∃ first, acts = first ++ rest ∧ ActsMake first ref ∧ S = st0.applyAll first ∧
    ActsTaken (R.setting src) st0 first b c1 held mid
  use : ∃ l1 act l2 more, later = l1 ++ act :: l2 ∧ act.place? = some ⟨base, front ++ more⟩

/-- What a judgment at the cut `S` reads at a place: the value `U` of type `t`, or a value of
that type with the length of `U`, where it asks the length. -/
def Judged (σ : StateSetting) (act : ActId) (S T : State σ) (c1 c : ArrivalAt σ) (v : SValuation)
    (mid : SValuation → Prop) (base : PathBase) (front : SPath) (U : Owned) (t : σ.Ty) : Prop :=
  ∃ v1, mid v1 ∧ CoversUnder σ S c1 v1 ∧ StoresFold c1 ∧ AfterTaken act S T c1.store c.store v1 v ∧
    ((S.bindPlace ⟨base, front⟩).isSome = true → PlaceBased σ S c1 v1 ⟨base, front⟩ U t) ∧
      ((S.lengthAt ⟨base, front⟩).isSome = true → (front ≠ [] ∨ S.startsInRun base = false) ∧
        ∀ n, σ.typed U t = true → σ.measure t "len" U = some n → LengthBased σ S c1 v1 ⟨base, front⟩ n t)

/-- The judgments of a place below a root that holds a value of its own read the value the
store has at the place. -/
theorem own_judged (given : OperandPremises env start received m prior s f K fn rd q written)
    {acts later : List (Act (R.setting src))} {st0 S T : State (R.setting src)}
    {b c1 c : ArrivalAt (R.setting src)} {held mid out : SValuation → Prop} {rest : List (Act (R.setting src))}
    {r : String} {front : SPath}
    (cut : JudgedCut R src m prior s f rd acts later st0 b held T c out (.root r) front S rest c1 mid)
    (placed : NamesPlaced rd.names f.readAct T c out) (own : T.formal? r = none) {v : SValuation}
    (holds : out v) (covers : CoversUnder (R.setting src) T c v) {p0 : Place} (at_place : v.place r = some p0) {w : Owned}
    (here : ownedAt c.store p0 = some w) {ver : String} (at_ver : T.rootVer r = some ver)
    {base : (R.setting src).Ty} (type : T.tyOf ver = some base) {d : Path} {t : (R.setting src).Ty} {U : Owned}
    (walk : walkPath (R.setting src) (offsetAt (R.setting src) T v) w base front = some (d, t)) (there : w.at? d = some U) :
    Judged (R.setting src) f.readAct S T c1 c v mid (.root r) front U t := by
  obtain ⟨wit, permits, h⟩ := given.premises
  obtain ⟨rfl, edge, taken, empties, known, _, use⟩ := cut
  obtain ⟨wf, _, _, formals, _, v1, holds1, covers1, folds, after⟩ := operands_after given edge taken empties placed holds covers
  have own1 : S.formal? r = none := (formals r).symm.trans own
  have place1 : v1.place r = some p0 := by
    rw [← after.carried.place]
    exact at_place
  have at1 : S.rootVer r = some ver := by
    rcases after.roots r with same | ⟨gone, _, at_⟩
    · rw [← same]
      exact at_ver
    · rw [place1] at at_
      cases at_
      have some_ := owned_root here
      rw [gone] at some_
      cases some_
  have type1 : S.tyOf ver = some base := (after.carried.type (after.carried.version at1)).symm.trans type
  have here1 : ownedAt c1.store p0 = some w := owned_filled after.store here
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
  have selected := selected_of_walk (ks := []) here1 walk1
  have got := owned_of_get (get_part (ownedAt_get here1) there)
  have named := own_placed h.laws covers1 own1 at1 type1 place1 selected got
  have leads := (versionType_at wf at1 type1 front).trans (Writes.walk_type walk)
  obtain ⟨based, subs⟩ := root_based given edge covers1 known use named got leads
    (fun d formal => by rw [own1] at formal; cases formal) fun d formal => by rw [own1] at formal; cases formal
  refine ⟨v1, holds1, covers1, folds, after, fun _ => based, fun _ => ⟨.inr ?_, fun n typedU long =>
    length_root h.laws wf covers1 based typedU long subs leads fun unread => ?_⟩⟩
  · unfold State.startsInRun
    dsimp only
    rw [unprojected own1]
    rfl
  · rw [versionRead_none front own1] at unread
    cases unread

/-- The ways an act goes to a place, each with the steps its path has before the place's own.
An act names the place below its root or through its reference with no such step. Where the
source fixes the reference to one place below a root, which no subscript leads to, an act can
also go there from that root. -/
inductive ActsAt (at_ : PlaceAt) : PathBase → SPath → Prop
  | own {base : PathBase} (among : (⟨base, at_.path⟩ : ActPath) ∈ at_.paths) : ActsAt at_ base []
  | spot {rp : ReferentPlace} (nowhere : at_.root = none) (known : at_.referent = some rp) (one : rp.run = false)
      (fixed : SPath.subscripts rp.path = []) : ActsAt at_ (.root rp.root) rp.path

theorem ActsAt.fixed {at_ : PlaceAt} {base : PathBase} {pre : SPath} (way : ActsAt at_ base pre) :
    SPath.subscripts pre = [] := by
  cases way with
  | own _ => rfl
  | spot _ _ _ fixed => exact fixed

theorem ActsAt.through {at_ : PlaceAt} {base : PathBase} {pre : SPath} (way : ActsAt at_ base pre) {ref : String}
    (goes : base = .through ref) : at_.through = some ref := by
  cases way with
  | own among => exact (paths_path among).2.2 ref goes
  | spot _ _ _ _ => cases goes

/-- The subscripts up to a step of the place, on a way to it, are the place's own. -/
theorem ActsAt.among {at_ : PlaceAt} {base : PathBase} {pre front before tail : SPath} (way : ActsAt at_ base pre)
    (split_ : at_.path = front ++ tail) (is : before = pre ++ front) :
    ∀ y ∈ SPath.subscripts before, y ∈ SPath.subscripts at_.path := by
  intro y mem
  rw [is, subscripts_append, way.fixed, List.nil_append] at mem
  rw [split_, subscripts_append]
  exact List.mem_append_left _ mem

/-- The offset of a subscript of a place is below the length of the value it selects in,
where the judgment reads that value. The act goes by `way` to the place, and by `front` to
the value. -/
theorem step_index (given : OperandPremises env start received m prior s f K fn rd q written)
    {p : Tree} {name : String} {fuel : Nat}
    {acts later : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    {base : PathBase} {pre own front tail : SPath} (way : ActsAt at_ base pre) {st0 T : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : OnEdge R src m prior s f (acts ++ later) st0 b held) (is : T = st0.applyAll acts)
    (taken : ActsTaken (R.setting src) st0 acts b c held out)
    (use : ∃ act ∈ later, ∃ more, act.place? = some ⟨base, (pre ++ at_.path) ++ more⟩) {v : SValuation}
    (offsets : ∀ y ∈ SPath.subscripts at_.path, OffsetTyped T v y)
    {i : String} (split_ : at_.path = own ++ .index i :: tail) (isFront : front = pre ++ own) {t : (R.setting src).Ty}
    {U : Owned} (typedU : (R.setting src).typed U t = true)
    (judges : ∀ {S rest c1 mid}, JudgedCut R src m prior s f rd acts later st0 b held T c out base front S rest c1 mid →
      Judged (R.setting src) f.readAct S T c1 c v mid base front U t) :
    StepHolds (R.setting src) (offsetAt (R.setting src) T v) U t (.index i) := by
  obtain ⟨wit, permits, h⟩ := given.premises
  have whole : at_.path = (own ++ [.index i]) ++ tail := by rw [split_, List.append_assoc] <;> rfl
  have among : ∀ y ∈ SPath.subscripts (front ++ [.index i]), y ∈ SPath.subscripts at_.path :=
    way.among whole (by rw [isFront, List.append_assoc])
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
  refine ⟨h.laws.count_words.counts z' ti (typedHeld_owned typedI), fun n measure => ?_⟩
  obtain ⟨act, mem, more, place⟩ := use
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem mem
  have place : act.place? = some ⟨base, front ++ .index i :: (tail ++ more)⟩ := by
    rw [place, split_, isFront]
    simp only [List.append_assoc, List.cons_append]
  obtain ⟨wf0, formed⟩ := edge.formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at formed
  have rootless : Formed.Rootless acts := (Formed.walks_rootless rd fuel).place _ _ _ found
  have wf1 : (st0.applyAll acts).WellFormed = true := acts_wellFormed h.laws wf0 formed.1
  have namesIs : (⟨base, front ++ .index i :: (tail ++ more)⟩ : ActPath).namesTo (front.length + 1) =
      baseNames base ++ SPath.subscripts (front ++ [.index i]) := by
    have cut := names_upto base (front ++ [.index i]) (tail ++ more)
    rw [show front ++ SStep.index i :: (tail ++ more) = (front ++ [.index i]) ++ (tail ++ more) by simp]
    rw [show front.length + 1 = (front ++ [SStep.index i]).length by simp]
    exact cut
  -- Every name the judged step reads is made by the place's acts.
  have made : ∀ y ∈ baseNames base ++ SPath.subscripts (front ++ [.index i]),
      ActsMake acts y := by
    intro y hy
    rcases List.mem_append.1 hy with is_ref | is_offset
    · cases base with
      | root _ => exact absurd is_ref List.not_mem_nil
      | through ref =>
        obtain rfl := List.mem_singleton.1 is_ref
        exact (place_made found).2 _ (way.through rfl)
    · exact (place_made found).1 y (among y is_offset)
  have lastName := List.mem_append_right (baseNames base) last
  have edge' := edge
  obtain ⟨st00, a0, before, after, inputs, transfer, start_, _, _⟩ := edge'
  obtain ⟨done, rest, cutActs, cutIs, quiet⟩ := evaluating_within
    (names := baseNames base ++ SPath.subscripts (front ++ [.index i]))
    (pre := before) (acts := acts) (post := l1) (by
      obtain ⟨one, inActs, main⟩ := made i lastName
      exact ⟨i, lastName, one, inActs, main_gives main⟩)
    (fun x hx n' hn => not_given h.laws wf1 formed.2.1 (ActsMake.known h.laws wf0 formed.1 (made n' hn)) x hx)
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
  have inDone : ∀ y ∈ baseNames base ++ SPath.subscripts (front ++ [.index i]),
      ActsMake done y := fun y hy => by
    obtain ⟨one, inActs, main⟩ := made y hy
    rcases List.mem_append.1 inActs with inside_ | outside_
    · exact ⟨one, inside_, main⟩
    · have no := quiet one outside_ y hy
      rw [main_gives main] at no
      cases no
  have rootless1 : Formed.Rootless done := fun x mem => rootless x (List.mem_append_left _ mem)
  have typedAt : ∀ y ∈ SPath.subscripts (front ++ [.index i]),
      ∃ ty, (st0.applyAll done).tyOf ((st0.applyAll done).canon y) = some ty := fun y hy =>
    made_typed h.laws wf0 formedDone.1 rootless1 (inDone y (List.mem_append_right _ hy))
  obtain ⟨c1, mid, first, second⟩ := taken_split done taken
  have cut : JudgedCut R src m prior s f rd (done ++ rest) (l1 ++ act :: l2) st0 b held T c out base front
      (st0.applyAll done) rest c1 mid := {
    is := is.trans (State.applyAll_append _ _ _)
    edge := onEdge_after (by rw [← List.append_assoc]; exact edge) first
    taken := second
    empties := fun x mem => (operands_empty rd fuel).place _ _ _ found x (List.mem_append_right _ mem)
    known := fun y hy => typedAt y (by
      rw [subscripts_append]
      exact List.mem_append_left _ hy)
    own := fun ref goes => ⟨done, rfl, inDone ref (by
      subst goes
      exact List.mem_append_left _ (List.mem_singleton_self _)), rfl, first⟩
    use := ⟨l1, act, l2, .index i :: (tail ++ more), rfl, place⟩ }
  obtain ⟨v1, _, _, folds, later, _, lengths⟩ := judges cut
  obtain ⟨wholeAt, based⟩ := lengths (by rw [long]; rfl)
  have offset : OperandHolds (R.setting src) (st0.applyAll done) v1 i (.owned (.int 64 false z')) := by
    obtain ⟨t1, type1⟩ := typedAt i last
    have has_ := has_of_tyOf type1
    have canon := later.carried.names i (RootTypes.known_of_ty type1)
    rw [canon] at content typeI
    exact ⟨(later.carried.content has_).symm.trans content, ti, (later.carried.type has_).symm.trans typeI, typedI⟩
  have below := (based n typedU measure).bound h.laws h.sound folds
    (fun b' s' z'' typed => h.laws.count_words.unmeasured b' s' z'' t "len" typed) wholeAt offset
    (madeName_of (by decide)) (madeName_of (by decide)) long asked
  exact of_decide_eq_true below

variable (R src f rd) in
/-- Where an act goes to a place with a payload step after the place's own acts, and none
between them can say which variant the enum has [REF-1], the acts from the last that can to
the end of the place's are those of operands: none writes a part of a root or gives one a
new value. It holds on each way an act goes to the place (`ActsAt`), for the payload steps
of the place itself. Of a use after an arm it says nothing, since the arm can be what gives
the variant. -/
def PayloadsSettled : Prop :=
  ∀ {name fuel p acts at_ before between act later after st00}, placeActs rd name fuel p = some (acts, at_) →
    (SPt.of f.point, some st00, before ++ (acts ++ (between ++ act :: later)) ++ after) ∈
      (R.symbolic src).transfers (R.derives src) →
      ∀ {base pre front u g tail more}, ActsAt at_ base pre → at_.path = front ++ .payload u g :: tail →
        (∀ a ∈ between, a.opensPayload base = false) → act.place? = some ⟨base, (pre ++ at_.path) ++ more⟩ →
          ∃ done rest, before ++ acts = done ++ rest ∧
            (⟨base, (pre ++ at_.path) ++ more⟩ : ActPath).settled (pre ++ front).length (before ++ (acts ++ between)) =
              done ∧ EmptiesAll rd.names rest

/-- A payload step of a place names the variant the enum has, where the judgment reads the
enum. -/
theorem step_payload (given : OperandPremises env start received m prior s f K fn rd q written)
    (settles : PayloadsSettled R src f rd) {p : Tree} {name : String} {fuel : Nat}
    {acts later : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    {base : PathBase} {pre own front tail : SPath} (way : ActsAt at_ base pre) {st0 T : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : OnEdge R src m prior s f (acts ++ later) st0 b held) (is : T = st0.applyAll acts)
    (taken : ActsTaken (R.setting src) st0 acts b c held out)
    (use : (⟨base, pre ++ at_.path⟩ : ActPath).UsedIn later) {v : SValuation}
    {u g : String} (split_ : at_.path = own ++ .payload u g :: tail) (isFront : front = pre ++ own)
    {t : (R.setting src).Ty} {U : Owned} (typedU : (R.setting src).typed U t = true)
    (judges : ∀ {S rest c1 mid}, JudgedCut R src m prior s f rd acts later st0 b held T c out base front S rest c1 mid →
      Judged (R.setting src) f.readAct S T c1 c v mid base front U t) :
    StepHolds (R.setting src) (offsetAt (R.setting src) T v) U t (.payload u g) := by
  obtain ⟨wit, permits, h⟩ := given.premises
  obtain ⟨st00, a0, before, after, inputs, transfer, start_, origin, first⟩ := edge
  subst start_
  obtain ⟨l1, act, l2, more, rfl, between, place⟩ := use
  have place : act.place? = some ⟨base, (pre ++ at_.path) ++ more⟩ := place
  obtain ⟨done, rest, cut, cutIs, empties⟩ := settles found transfer way split_ between place
  have pathIs : (pre ++ at_.path) ++ more = front ++ .payload u g :: (tail ++ more) := by
    rw [split_, isFront]
    simp only [List.append_assoc, List.cons_append]
  rw [pathIs] at place cutIs
  rw [← isFront] at cutIs
  have edge0 : OnEdge R src m prior s f (acts ++ (l1 ++ act :: l2)) (st00.applyAll before) b held :=
    ⟨st00, a0, before, after, inputs, transfer, rfl, origin, first⟩
  obtain ⟨wf0, formed⟩ := edge0.formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have rootless : Formed.Rootless acts := (Formed.walks_rootless rd fuel).place _ _ _ found
  -- What comes after the cut gives none of the names before the step.
  obtain ⟨rest', whole', quiet⟩ := settled_split (⟨base, front ++ .payload u g :: (tail ++ more)⟩ : ActPath) front.length
    (before ++ (acts ++ l1))
  have restIs : rest' = rest ++ l1 := by
    rw [cutIs, ← List.append_assoc, cut, List.append_assoc] at whole'
    exact (List.append_cancel_left whole').symm
  have silent : ∀ one ∈ rest, ∀ y ∈ baseNames base ++ SPath.subscripts front,
      one.gives y = false := by
    intro one outside y hy
    have no := (quiet one (by rw [restIs]; exact List.mem_append_left _ outside)).1
    rw [names_upto, List.any_eq_false] at no
    exact Bool.eq_false_iff.2 (no y hy)
  -- So a name the place's acts make is made before the cut, which is then among them.
  have within : ∀ y ∈ baseNames base ++ SPath.subscripts front, ActsMake acts y →
      ∃ own, done = before ++ own ∧ acts = own ++ rest ∧ ActsMake own y := by
    rintro y hy ⟨one, inActs, main⟩
    have not_after : one ∉ rest := fun outside => by
      have no := silent one outside y hy
      rw [main_gives main] at no
      cases no
    rcases List.append_eq_append_iff.1 cut with ⟨own, doneIs, actsIs⟩ | ⟨_, _, restHas⟩
    · refine ⟨own, doneIs, actsIs, one, ?_, main⟩
      rw [actsIs] at inActs
      exact (List.mem_append.1 inActs).resolve_right not_after
    · exact absurd (by rw [restHas]; exact List.mem_append_right _ inActs) not_after
  have known : ∀ y ∈ SPath.subscripts front,
      ∃ ty, (st00.applyAll done).tyOf ((st00.applyAll done).canon y) = some ty := by
    intro y hy
    obtain ⟨own, doneIs, actsIs, makes⟩ := within y (List.mem_append_right _ hy) ((place_made found).1 y
      (way.among split_ isFront y hy))
    rw [doneIs, State.applyAll_append]
    have formedOwn := formed.1
    rw [actsIs, FormsProof.actsFormed_append, Bool.and_eq_true] at formedOwn
    exact made_typed h.laws wf0 formedOwn.1 (fun x mem => rootless x (by
      rw [actsIs]
      exact List.mem_append_left _ mem)) makes
  have split2 : ∃ c1 mid, ActsTaken (R.setting src) st00 done a0 c1 inputs mid ∧
      ActsTaken (R.setting src) (st00.applyAll done) rest c1 c mid out ∧
        ∀ own, done = before ++ own → acts = own ++ rest → ActsTaken (R.setting src) (st00.applyAll before) own b c1 held mid := by
    rcases List.append_eq_append_iff.1 cut with ⟨own, doneIs, actsIs⟩ | ⟨more', beforeIs, restIs'⟩
    · have taken := taken
      rw [actsIs] at taken
      obtain ⟨c1, mid, one, two⟩ := taken_split own taken
      refine ⟨c1, mid, by rw [doneIs]; exact first.append one, by rw [doneIs, State.applyAll_append]; exact two,
        fun own' doneIs' _ => ?_⟩
      rw [doneIs] at doneIs'
      rw [← List.append_cancel_left doneIs']
      exact one
    · have first := first
      rw [beforeIs] at first
      obtain ⟨c1, mid, one, two⟩ := taken_split done first
      refine ⟨c1, mid, one, ?_, fun own doneIs' _ => ?_⟩
      · rw [restIs']
        refine two.append ?_
        rw [← State.applyAll_append, ← beforeIs]
        exact taken
      · have len1 := congrArg List.length doneIs'
        have len2 := congrArg List.length beforeIs
        simp only [List.length_append] at len1 len2
        have none1 : own = [] := List.eq_nil_of_length_eq_zero (by omega)
        have none2 : more' = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst none1
        subst none2
        rw [List.append_nil] at beforeIs
        subst beforeIs
        rw [List.append_nil] at doneIs'
        cases two
        exact .nil _ _ _
  obtain ⟨c1, mid, first1, second, owns⟩ := split2
  have edge1 : OnEdge R src m prior s f (rest ++ (l1 ++ act :: l2)) (st00.applyAll done) c1 mid :=
    ⟨st00, a0, done, after, inputs, by
      have same : before ++ (acts ++ (l1 ++ act :: l2)) = done ++ (rest ++ (l1 ++ act :: l2)) := by
        rw [← List.append_assoc, cut, List.append_assoc]
      rw [← same]
      exact transfer, rfl, origin, first1⟩
  have judged := h.accepts.states
  unfold stateRejections at judged
  simp only [List.append_eq_nil_iff] at judged
  obtain ⟨view, enum, ty, bound, asked⟩ := payload_at judged.1.1.1.1.1.1.2 (pre := before ++ (acts ++ l1))
    (post := l2 ++ after) (p := SPt.of f.point) (st := st00) (act := act)
    (by simpa only [List.append_assoc, List.cons_append] using transfer) place
  rw [cutIs] at bound
  have cut1 : JudgedCut R src m prior s f rd acts (l1 ++ act :: l2) (st00.applyAll before) b held T c out base front
      (st00.applyAll done) rest c1 mid := {
    is := by rw [is, ← State.applyAll_append, cut, State.applyAll_append]
    edge := edge1
    taken := second
    empties
    known
    own := fun ref goes => by
      subst goes
      obtain ⟨own, doneIs, actsIs, makes⟩ := within ref (List.mem_append_left _ (List.mem_singleton_self _))
        ((place_made found).2 _ (way.through rfl))
      exact ⟨own, actsIs, makes, by rw [doneIs, State.applyAll_append], owns own doneIs actsIs⟩
    use := ⟨l1, act, l2, .payload u g :: (tail ++ more), rfl, place⟩ }
  obtain ⟨v1, _, _, folds, _, based, _⟩ := judges cut1
  exact (based (by rw [bound]; rfl)).variant h.laws h.sound folds typedU bound asked

/-- What acceptance settled of the steps of a place below a root that holds a value of its
own holds where a later act goes to the place by the root. -/
theorem own_holds (given : OperandPremises env start received m prior s f K fn rd q written)
    (settles : PayloadsSettled R src f rd)
    {p : Tree} {name : String} {fuel : Nat}
    {acts later : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    {r : String} (root : at_.root = some r) {st0 T : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : OnEdge R src m prior s f (acts ++ later) st0 b held) (is : T = st0.applyAll acts)
    (taken : ActsTaken (R.setting src) st0 acts b c held out) (placed : NamesPlaced rd.names f.readAct T c out)
    (use : at_.path = [] ∨ (⟨.root r, at_.path⟩ : ActPath).UsedIn later)
    (own : T.formal? r = none) {v : SValuation}
    (holds : out v) (covers : CoversUnder (R.setting src) T c v)
    (offsets : ∀ y ∈ SPath.subscripts at_.path, OffsetTyped T v y) {p0 : Place} (at_place : v.place r = some p0)
    {w : Owned} (here : ownedAt c.store p0 = some w) {ver : String}
    (at_ver : T.rootVer r = some ver) {base : (R.setting src).Ty} (type : T.tyOf ver = some base)
    (typed : (R.setting src).typed w base = true) :
    StepsHold (R.setting src) (offsetAt (R.setting src) T v) w base at_.path := by
  obtain ⟨wit, permits, h⟩ := given.premises
  intro front step tail split_ d t U walk there
  have use : (⟨.root r, at_.path⟩ : ActPath).UsedIn later := use.resolve_left fun empty => by
    rw [split_] at empty
    exact absurd empty (by simp)
  have reach : (⟨.root r, at_.path⟩ : ActPath) ∈ at_.paths := by
    unfold PlaceAt.paths
    rw [root]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  have typedU : (R.setting src).typed U t = true := h.laws.parts _ w base front d t U typed walk there
  cases step with
  | field g => trivial
  | payload u g =>
    exact step_payload given settles found (front := front) (.own reach) edge is taken use split_
      (List.nil_append _).symm typedU fun cut =>
      own_judged given cut placed own holds covers at_place here at_ver type walk there
  | index i =>
    exact step_index given found (front := front) (.own reach) edge is taken use.one offsets split_
      (List.nil_append _).symm typedU fun cut =>
      own_judged given cut placed own holds covers at_place here at_ver type walk there

/-- Where a later act uses a place found with no reference, one goes to it by its root. -/
theorem _root_.Kernel.PlaceAt.InUse.direct {σ : StateSetting} {at_ : PlaceAt} {st : State σ} {later : List (Act σ)}
    (use : at_.InUse st later) (direct : at_.through = none) {r : String} (root : at_.root = some r) :
    at_.path = [] ∨ (⟨.root r, at_.path⟩ : ActPath).UsedIn later := by
  refine use.2.1.imp id fun ⟨⟨base, path⟩, among, used⟩ => ?_
  obtain ⟨same, by_root, by_ref⟩ := paths_path among
  have same : path = at_.path := same
  subst same
  cases base with
  | root r' =>
    have known := by_root r' rfl
    rw [root] at known
    cases known
    exact used
  | through ref =>
    have known := by_ref ref rfl
    rw [direct] at known
    cases known

/-- A step the rows read as a measure is no field to them (#2154, `PlacesRead.measures`). -/
def MeasuredSteps (prm : RowParams) (source : Source) : Prop :=
  ∀ s how, prm.measure source s = some how → prm.step source s = none

/-- What the cut where a place was found has of an ordinary root that holds a value of its
own, where a later act uses the place. -/
theorem own_base_at (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src))
    (settles : PayloadsSettled R src f rd)
    {p : Tree} {at_ : PlaceAt} {later : List (Act (R.setting src))} {st : State (R.setting src)}
    {c : ArrivalAt (R.setting src)} {out : SValuation → Prop} (walkedOn : WalkedOn R src f fn rd q written p)
    (cutActs : ∃ name fuel acts st0 b held, placeActs rd name fuel p = some (acts, at_) ∧
      OnEdge R src m prior s f (acts ++ later) st0 b held ∧ NamesPlaced rd.names f.readAct st0 b held ∧
        ActsTaken (R.setting src) st0 acts b c held out ∧ st = st0.applyAll acts)
    (direct : at_.through = none) (r : String)
    (root : at_.root = some r) (use : at_.InUse st later) (v : SValuation) (holds : out v)
    (covers : CoversUnder (R.setting src) st c v) (kp : KeyedPlace)
    (reached : Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v kp) (w : Owned)
    (here : ownedAt c.store (Place.binding f.readAct r) = some w) :
    ∃ ver base, OwnBase (R.setting src) (R.params src) (R.source src) f.readAct r (reachedSteps (p.kids.drop 1))
      at_.path st c v ver base w := by
  obtain ⟨wit, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  obtain ⟨name, fuel, acts, st0, b, held, found, edge, placed, taken, is⟩ := cutActs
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
  obtain ⟨more, row, offsets⟩ : ∃ more, RowLeads (R.params src) (R.source src) (offsetAt (R.setting src) st v) w
      (reachedSteps (p.kids.drop 1)) at_.path more ∧ ∀ y ∈ SPath.subscripts at_.path, OffsetTyped st v y := by
    rcases reached with ⟨r', _, root', says⟩ | ⟨ref, goes, _⟩
    · rw [root] at root'
      cases root'
      obtain ⟨_, more, _, _, row, offsets⟩ := says
      exact ⟨more, row w (ownedAt_get here), offsets⟩
    · rw [direct] at goes
      cases goes
  obtain ⟨_, walked⟩ := walkedOn.1
  obtain ⟨_, _, selects⟩ := edge1.own_selects h.accepts h.reads h.laws given.fn_ listed walked walkedOn.2 found direct root at_ver type
  have selects : StepsSelected _ _ _ _ _ := ⟨_, selects⟩
  have settled := own_holds given settles found root edge is taken placed1 used own.1 holds covers offsets
    (by rw [covers.2.1]; exact place) here at_ver type typed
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
    selects
    leads := selects.leads h.laws measured h.laws.count_words.slotted typed row settled
    holds := settled }⟩

/-- So it has at the cut of a row that found the place. -/
theorem own_base (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src))
    (settles : PayloadsSettled R src f rd)
    {p : Tree} {at_ : PlaceAt} {later : List (Act (R.setting src))} {st : State (R.setting src)}
    {c : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (cut : FoundCut R src m prior s f fn rd q written p at_ later st c out) (direct : at_.through = none) (r : String)
    (root : at_.root = some r) (use : at_.InUse st later) (v : SValuation) (holds : out v)
    (covers : CoversUnder (R.setting src) st c v) (kp : KeyedPlace)
    (reached : Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v kp) (w : Owned)
    (here : ownedAt c.store (Place.binding f.readAct r) = some w) :
    ∃ ver base, OwnBase (R.setting src) (R.params src) (R.source src) f.readAct r (reachedSteps (p.kids.drop 1))
      at_.path st c v ver base w :=
  own_base_at given measured settles cut.walked cut.acts direct r root use v holds covers kp reached w here

end Judged

end DescribeProof

end Kernel
