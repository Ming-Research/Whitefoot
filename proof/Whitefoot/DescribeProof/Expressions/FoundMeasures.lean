module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeProof.Expressions.FoundPlaces
public import Whitefoot.DescribeProof.RootTypes.Values
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.Measures

/-!
# A measure read at a place a walk has found (part L8, #2181)

A measure of a place is read of a value the act gives a private name: the value a read
of the place gives, or, where the contract of a parameter names the measure and not the
place, the version's own part there (`State.readMeasured`). `measured_done` takes the
measure of such a value: its name then has the measure of what the private name stands
for. `measure_at_given` takes the measure below a root.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds
open DescribeProof.RootTypes (measuredName_apart)

variable {σ : StateSetting}

/-! ## The private name -/

theorem startsWith_apart {x p : String} {c d : Char} {cs ds : List Char} (of_ : x.toList = c :: cs)
    (pre : p.toList = d :: ds) (apart : d ≠ c) : x.startsWith p = false := by
  cases starts : x.startsWith p with
  | false => rfl
  | true =>
    rw [String.startsWith_string_iff, of_, pre] at starts
    obtain ⟨_, same⟩ := starts
    exact absurd (List.cons.inj same).1 apart

/-- The private name a measure's value has is new to the state. -/
theorem measured_fresh (laws : StateLaws σ) (st : State σ) (name : String) :
    st.fresh (st.measuredName name) = true := by
  obtain ⟨new, _⟩ := measuredName_apart laws st name
  obtain ⟨s, starts⟩ := unused_begins st ("measured " ++ name) [name]
  have starts : (st.measuredName name).toList = ("measured " ++ name).toList ++ s := starts
  rw [String.toList_append, show "measured ".toList = 'm' :: ['e', 'a', 's', 'u', 'r', 'e', 'd', ' '] by decide,
    List.cons_append, List.cons_append] at starts
  unfold State.fresh State.madeByTransfer
  rw [new.new, new.free, new.noConst,
    startsWith_apart starts (show "entry ".toList = 'e' :: ['n', 't', 'r', 'y', ' '] by decide) (by decide),
    startsWith_apart starts (show "v ".toList = 'v' :: [' '] by decide) (by decide),
    startsWith_apart starts (show "&".toList = '&' :: [] by decide) (by decide),
    startsWith_apart starts (show "K ".toList = 'K' :: [' '] by decide) (by decide),
    startsWith_apart starts (show "exit ".toList = 'e' :: ['x', 'i', 't', ' '] by decide) (by decide),
    startsWith_apart starts
      (show (State.alternateReadName "v ").toList = 'r' :: ['e', 'a', 'd', ' ', 'v', ' '] by decide) (by decide)]
  rfl

/-! ## The measure of a named value -/

/-- After a value is named `x`, its measure is taken: the name of the measure has the
measure of the value, and no other node is new but the value's own. `counts` says that an
integer of the range of `u64` is a value of that type. -/
theorem measured_done (laws : StateLaws σ)
    (counts : ∀ z : Int, inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true →
      σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {st W : State σ} (wellW : W.WellFormed = true) {v : SValuation} {x name m : String} (named : ReadNamed st x W)
    (new : W.has name = false) (free : W.aliases.lookup name = none) (notEntry : ∀ y, name ≠ entryVerName y)
    {n : SNode σ} {u : Owned} (mem : n ∈ W.nodes) (called : n.name = W.canon x)
    (content : contentIn (evalAll σ v W) n.name = some (.owned u)) (typed : σ.typed u n.ty = true)
    (measured : σ.hasMeasure n.ty m = true) (next : (W.measureOf name x m).WellFormed = true) :
    (∀ k ∈ (W.measureOf name x m).nodes, st.has k.name = false →
      (contentIn (evalAll σ v (W.measureOf name x m)) k.name).isSome = true ∧
        ∀ h, contentIn (evalAll σ v (W.measureOf name x m)) k.name = some h → typedHeld σ h k.ty = true) ∧
    MeasuredSourceTyped (W.measureOf name x m) v (W.canon x) ∧
    ∃ z, σ.measure n.ty m u = some z ∧
      contentIn (evalAll σ v (W.measureOf name x m)) ((W.measureOf name x m).canon name) =
        some (.owned (.int 64 false z)) ∧
      (W.measureOf name x m).isVal ((W.measureOf name x m).canon name) = true := by
  obtain ⟨z, value, range⟩ := laws.measure_present n.ty m u typed measured
  have type : W.tyOf (W.canon x) = some n.ty := by
    rw [← called]
    exact tyOf_of_mem (wf_parts wellW).1 mem
  have spec := addSame_spec laws (wf_canon wellW) new free notEntry (.measure (W.canon x) m) (σ.int 64 false)
  have facts : RelsAdded (W.addSame name (.measure (W.canon x) m) (σ.int 64 false))
      (σ.fullMeasureFacts n.ty m (.name (W.canon x))
        (.name ((W.addSame name (.measure (W.canon x) m) (σ.int 64 false)).canon name))).zipIdx .measure
      (W.measureOf name x m) := by
    unfold State.measureOf
    dsimp only
    rw [type]
    exact foldl_relsAdded (src := .measure) (fun s r i => ⟨_, rfl⟩) _ _
  have listed : ∀ k ∈ (W.addSame name (.measure (W.canon x) m) (σ.int 64 false)).nodes, k ∈ W.nodes ∨
      k = ⟨name, .val (.measure (W.canon x) m), σ.int 64 false⟩ := by
    intro k inside
    unfold State.addSame at inside
    split at inside
    · rw [aliased_nodes] at inside
      exact .inl inside
    · rw [addValue_new_nodes _ _ _ _ new] at inside
      rcases List.mem_cons.1 inside with same | old
      · exact .inr same
      · exact .inl old
  generalize W.addSame name (.measure (W.canon x) m) (σ.int 64 false) = S at spec facts listed
  generalize W.measureOf name x m = T at next facts ⊢
  obtain ⟨spec, made⟩ := spec
  have older : ∀ k ∈ W.nodes, k ∈ T.nodes := fun k inside => by
    rw [facts.nodes]
    exact spec.sub k inside
  have canon : T.canon name = S.canon name := canon_of_aliases facts.aliases name
  rw [← canon, ← called, ← facts.nodes] at made
  have there : contentIn (evalAll σ v T) n.name = some (.owned u) := by
    rw [content_sub v wellW next older n mem]
    exact content
  have shown : ∀ k, (⟨k, .val (.measure n.name m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes →
      contentIn (evalAll σ v T) k = some (.owned (.int 64 false z)) := fun k inside =>
    measureNode_content (wellFormed_iff.1 next) inside (tyOf_of_mem (wf_parts next).1 (older n mem)) there value range
  have source : MeasuredSourceTyped T v (W.canon x) := by
    constructor
    · rcases named.value with absent | ⟨k, inside, eq, sv, kind⟩
      · exact absurd called (absent n mem)
      · rw [← eq]
        exact isVal_of_node (wf_parts next).1 (older k inside) kind
    · intro k inside eq c hc
      have one := node_unique next inside (older n mem) (eq.trans called.symm)
      subst k
      rw [there] at hc
      cases hc
      exact typed
  refine ⟨fun k inside unseen => ?_, source, z, value, shown _ made, isVal_of_node (wf_parts next).1 made rfl⟩
  rw [facts.nodes] at inside
  rcases listed k inside with old | rfl
  · have own : k.name = x := by
      rcases named.nodes k old with before | own
      · rw [has_of_mem before] at unseen
        cases unseen
      · exact own
    have one : k = n := node_unique wellW old mem (by
      rw [called, own]
      exact (named.self ⟨k, old, own⟩).symm)
    subst one
    rw [there]
    refine ⟨rfl, fun h eq => ?_⟩
    cases eq
    exact typedHeld_of_typed laws typed
  · dsimp only
    rw [shown name (by rw [called, facts.nodes]; exact inside)]
    refine ⟨rfl, fun h eq => ?_⟩
    cases eq
    exact typedHeld_of_typed laws (counts z range)

/-! ## A measure below a root -/

/-- The value of the version `ver` of a root along a path below it. -/
def rootPart (st : State σ) (root : String) (path : SPath) (ver : String) : SVal :=
  match st.projectionOf root with
  | none => .read ver (path.canonical st.canon)
  | some ref => .slot ver (st.rangeSource root ref) (path.canonical st.canon)

/-- Where the state knows only the measure of a place, the measured value is the part of
the root's version there. -/
theorem measured_private (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {x root ver m : String}
    {path : SPath} {ty : σ.Ty} (new : st.has x = false) (free : st.aliases.lookup x = none)
    (at_ : st.rootVer root = some ver) (type : (st.tyOf ver).bind (fun t => pathTy σ t path) = some ty)
    (unread : st.versionRead root path = false) (known : st.measureKnown root path m = true) :
    ∃ n ∈ (st.readMeasured x root path m).nodes, n.name = (st.readMeasured x root path m).canon x ∧ n.ty = ty ∧
      n.kind = .val (rootPart st root path ver) := by
  have is_ : st.readMeasured x root path m =
      match st.nodes.find? fun n => decide (n.kind = .val (rootPart st root path ver)) && σ.sameTy ty n.ty with
      | some n => st.alias x n.name
      | none => st.addNode x (.val (rootPart st root path ver)) ty := by
    unfold State.readMeasured
    rw [unread, known, at_]
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [type]
    rfl
  rw [is_]
  split
  · next n found =>
    have same := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at same
    have mem := List.mem_of_find?_eq_some found
    have apart : x ≠ n.name := fun eq => by
      rw [eq, has_of_mem mem] at new
      cases new
    exact ⟨n, by rw [alias_nodes]; exact mem, (alias_canon_self new apart (wf_canon well n mem)).symm,
      (laws.same_ty _ _ same.2).symm, same.1⟩
  · refine ⟨⟨x, .val (rootPart st root path ver), ty⟩, ?_, ?_, rfl, rfl⟩
    · rw [addNode_nodes _ _ _ _ new]
      exact List.mem_cons_self
    · rw [addNode_canon]
      exact (canon_unaliased free).symm

/-- What the part of a root's version at the path holds, where the state knows only its
measure `m` there: a value of the part's type with the measure the value `u` has. -/
def MeasureHeld (st : State σ) (v : SValuation) (root : String) (path : SPath) (m : String) (u : Owned) : Prop :=
  st.versionRead root path = false → st.measureKnown root path m = true → ∀ ver ty,
    st.rootVer root = some ver → st.versionType root path = some ty →
    ∃ V, nodeContent σ v (evalAll σ v st) st.tyOf ⟨"", .val (rootPart st root path ver), ty⟩ = some (.owned V) ∧
      σ.typed V ty = true ∧ σ.measure ty m V = σ.measure ty m u

/-- Where the state knows only the measure of a place, the value the measure is read of has
the measure of what the store holds there. -/
theorem private_held (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {v : SValuation}
    {x root ver m : String} {path : SPath} {ty : σ.Ty} {u : Owned} (new : st.has x = false)
    (free : st.aliases.lookup x = none) (named : ReadNamed st x (st.readMeasured x root path m))
    (wellW : (st.readMeasured x root path m).WellFormed = true)
    (subs : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.has y = true) (at_ : st.rootVer root = some ver)
    (type : st.versionType root path = some ty) (unread : st.versionRead root path = false)
    (known : st.measureKnown root path m = true) (held : MeasureHeld st v root path m u) :
    ∃ n V, n ∈ (st.readMeasured x root path m).nodes ∧ n.name = (st.readMeasured x root path m).canon x ∧ n.ty = ty ∧
      contentIn (evalAll σ v (st.readMeasured x root path m)) n.name = some (.owned V) ∧ σ.typed V ty = true ∧
      σ.measure ty m V = σ.measure ty m u := by
  have pathType : (st.tyOf ver).bind (fun t => pathTy σ t path) = some ty := by
    obtain ⟨ver', base, at', typeVer, pathType⟩ := versionType_spec type
    rw [at_] at at'
    cases at'
    rw [typeVer]
    exact pathType
  obtain ⟨n, mem, called, ofType, kind⟩ := measured_private laws well new free at_ pathType unread known
  obtain ⟨V, holds, typedV, same⟩ := held unread known ver ty at_ type
  refine ⟨n, V, mem, called, ofType, ?_, typedV, same⟩
  refine (holds1_of_node wellW mem kind ?_ (by rw [ofType]; exact inTypeRange_of_typed laws typedV)).content
  have each : ∀ y ∈ n.reads, st.has y = true := by
    intro y inside
    unfold SNode.reads at inside
    rw [kind] at inside
    have hasVer : st.has ver = true := StateProof.has_of_isVer (root_isVer (wellFormed_iff.1 well) at_)
    unfold rootPart at inside
    cases projection : st.projectionOf root with
    | none =>
      rw [projection] at inside
      have listed : y ∈ ver :: SPath.subscripts (path.canonical st.canon) := inside
      rcases List.mem_cons.1 listed with rfl | listed
      · exact hasVer
      · exact subs y listed
    | some ref =>
      rw [projection] at inside
      have hasRef : st.has ref = true :=
        StateProof.has_of_isVal (projectionOf_isVal (wellFormed_iff.1 well) projection)
      have source : st.rangeSource root ref = ⟨root, ref, some ref, []⟩ := by
        unfold State.rangeSource
        rw [projection, canon_of_has well hasRef]
      dsimp only at inside
      rw [source] at inside
      have listed : y ∈ ver :: ref :: ref :: SPath.subscripts (path.canonical st.canon) := inside
      simp only [List.mem_cons] at listed
      rcases listed with same | same | same | listed
      · rw [same]; exact hasVer
      · rw [same]; exact hasRef
      · rw [same]; exact hasRef
      · exact subs y listed
  rw [nodeContent_congr v n (fun y inside => content_cases v well wellW named.spec.sub (.inl (each y inside)))
    (fun y inside => tyOf_cases well wellW named.spec.sub (.inl (each y inside)))]
  obtain ⟨nm, k, t⟩ := n
  cases kind
  cases ofType
  refine Eq.trans ?_ holds
  unfold rootPart
  cases st.projectionOf root <;> rfl

/-- A measure below a root is taken and names the measure of what the store holds at the
place, as `root_read_given` takes the read of the place. -/
theorem measure_at_given (laws : StateLaws σ)
    (counts : ∀ z : Int, inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true →
      σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} {name root m : String} {path : SPath}
    (formed : (Act.measureAt name root path m : Act σ).formedIn st = true) (covers : CoversUnder σ st a v) {q : Place}
    {u : Owned} {ty : σ.Ty} (place : placeUnder σ st v root path = some q) (got : a.store.get? q = some (.owned u))
    (type : st.versionType root path = some ty) (typed : σ.typed u ty = true) (measured : σ.hasMeasure ty m = true)
    (valid : formalValid st a root = true)
    (below : ∀ d, st.formal? root = some d → FormalReadAt σ st v a root path q u d)
    (held : MeasureHeld st v root path m u)
    (input : (st.formal? root).isSome = true → st.versionRead root path = false → st.measureKnown root path m = false →
      v.own (st.measuredName name) = some (.owned u)) :
    ActTaken σ st v a a (.measureAt name root path m) ∧
      ∃ z, σ.measure ty m u = some z ∧
        contentIn (evalAll σ v (st.perform (.measureAt name root path m)))
          ((st.perform (.measureAt name root path m)).canon name) = some (.owned (.int 64 false z)) ∧
        (st.perform (.measureAt name root path m)).isVal ((st.perform (.measureAt name root path m)).canon name) =
          true := by
  have next : ((st.readMeasured (st.measuredName name) root path m).measureOf name (st.measuredName name) m).WellFormed =
      true := (StateProof.ValueActs.perform_wf transfersExtend laws well formed).2
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨fresh, capture⟩, range⟩ := formed'
  have xfresh := measured_fresh laws st name
  obtain ⟨xname, apart⟩ := measuredName_apart laws st name
  have readFormed : (Act.read (st.measuredName name) root path : Act σ).formedIn st = true := by
    simp only [Act.formedIn, Bool.and_eq_true]
    exact ⟨⟨xfresh, capture⟩, range⟩
  have named := readMeasured_named laws (readable_of_wf well) xname.new xname.free (measuredName_ne_entry st name) root path m
  have wellW : (st.readMeasured (st.measuredName name) root path m).WellFormed = true :=
    (readMeasured_wf laws (wellFormed_iff.1 well) (root := root) xname
      (subscripts_has (capturePath_subscripts capture)) m).2.wellFormed
  obtain ⟨ver, base, at_, typeVer, pathType⟩ := versionType_spec type
  -- The private name stands for a value of the place's type with the measure of `u`.
  obtain ⟨n, V, mem, called, ofType, content, typedV, same⟩ :
      ∃ n V, n ∈ (st.readMeasured (st.measuredName name) root path m).nodes ∧
        n.name = (st.readMeasured (st.measuredName name) root path m).canon (st.measuredName name) ∧ n.ty = ty ∧
        contentIn (evalAll σ v (st.readMeasured (st.measuredName name) root path m)) n.name = some (.owned V) ∧
        σ.typed V ty = true ∧ σ.measure ty m V = σ.measure ty m u := by
    by_cases reads : (st.versionRead root path || !st.measureKnown root path m) = true
    · have is_ : st.readMeasured (st.measuredName name) root path m = st.readPlace (st.measuredName name) root path := by
        unfold State.readMeasured
        rw [ite_eq_left reads]
      obtain ⟨_, content, isVal⟩ := root_read_given laws well readFormed covers place got type below
        fun formal unread => input formal unread (by simpa [unread] using reads)
      obtain ⟨n, mem, called, ofType, _, _⟩ := readPlace_found laws (readable_of_wf well) xname.new xname.free at_
        (by rw [typeVer]; exact pathType)
      rw [is_]
      exact ⟨n, u, mem, called, ofType, by rw [called]; exact content, typed, rfl⟩
    · obtain ⟨unread, known⟩ : st.versionRead root path = false ∧ st.measureKnown root path m = true := by
        cases one : st.versionRead root path <;> cases two : st.measureKnown root path m <;> simp [one, two] at reads ⊢
      exact private_held laws well xname.new xname.free named wellW (subscripts_has (capturePath_subscripts capture)) at_
        type unread known held
  subst ofType
  obtain ⟨nodes, source, z, value, content', isVal⟩ := measured_done laws counts wellW named (named.has apart (fresh_parts fresh).1)
    ((named.aliases name apart).trans (fresh_alias fresh)) (fresh_ne_entry fresh) mem called content typedV measured next
  refine ⟨⟨rfl, nodes, valid, ?_, ?_, source⟩, z, by rw [← same]; exact value, content', isVal⟩
  · cases formal : st.formal? root with
    | none => rw [versionRead_none path formal]; rfl
    | some d =>
      by_cases known : st.versionRead root path = true
      · rw [known]; rfl
      · have unread : st.versionRead root path = false := by simpa using known
        cases unknown : st.measureKnown root path m with
        | true => simp
        | false =>
        obtain ⟨_, _, _, _, leads⟩ := below d formal
        rw [Bool.or_eq_true]
        refine .inr ?_
        unfold independentRead
        dsimp only
        rw [leads, Option.bind_some, got, input (by rw [formal]; rfl) unread unknown, valid, type]
        simp only [Bool.true_and, Option.any_some, typedHeld, typed, Bool.and_true, sameHeld, Held.same, decide_true]
        exact inTypeRange_of_typed laws typed
  · show (contentIn (evalAll σ v ((st.readMeasured (st.measuredName name) root path m).measureOf name
      (st.measuredName name) m)) (((st.readMeasured (st.measuredName name) root path m).measureOf name
      (st.measuredName name) m).canon name)).isSome = true
    rw [content']
    rfl

end FormsProof

end Kernel
