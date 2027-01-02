module

public import Whitefoot.DescribeProof.Expressions.FormalVersions
public import Whitefoot.DescribeProof.Expressions.FormedTargets
public import Whitefoot.DescribeProof.Expressions.PlaceThrough
public import Whitefoot.DescribeProof.Expressions.ProjectedCuts
public import Whitefoot.DescribeProof.Expressions.RunBounds
public import Whitefoot.DescribeProof.Expressions.StrictPoints
public import Whitefoot.DescribeProof.Expressions.RunTypes
public import Whitefoot.DescribeProof.Expressions.RunVersions
public import Whitefoot.DescribeProof.Expressions.RunsNamed
public import Whitefoot.DescribeProof.Returns.Shown

/-!
# Slicing storage through a reference (#2272)

The slice's own judgment sees the reference after any projection. At that point the
selected target is a single place. Its length view therefore measures storage even
when the reference has alternatives.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
  {name len ref lo hi : String} {mode : RangeMode} {ty base el : (R.setting src).Ty}
  {later : List (Act (R.setting src))} {p : Place} {ks : List Place} {tc : TypeCells (R.setting src).Ty}
  {z u : Int} {tl tu : (R.setting src).Ty}

/-- A selected storage reference at the cut immediately before the slice. -/
structure SliceAt {σ : StateSetting} (S : State σ) (c : ArrivalAt σ) (v : SValuation)
    (x : String) (b : Place) (keys : List Place) (t : σ.Ty) : Prop where
  content : contentIn (evalAll σ v S) (S.canon x) = some (.ref b keys)
  known : RefKnown σ S c v x (.ref b keys) t
  place : ({ root := none, through := some x, path := [] } : PlaceAt).Is S c v b

/-- The count in a map's table is an integer. Storage with an element type
has a length, so its reference cannot name that count at either cut. -/
private theorem storage_not_number {σ : StateSetting} (laws : StateLaws σ) {t e : σ.Ty}
    (element : σ.element t = some e) {h : Held} {S : Store} (there : ReferentThere σ S t h)
    (w : EntriesWord) (number : HoldsNumber S h w) : False := by
  obtain ⟨rfl, table⟩ := number
  obtain ⟨x, found, typed⟩ := there
  have same := Option.some.inj ((show ownedAt S w.place = some x from found).symm.trans (number_stored table))
  subst x
  have fit := typed_of_typedHeld (show typedHeld σ (.owned w.value) t = true from typed)
  obtain ⟨_, long, _⟩ := laws.measure_present t "len" w.value fit (laws.element_len t e element)
  cases (laws.count_words.unmeasured _ _ _ t "len" fit).symm.trans long

/-- A bare reference has already been given before the endpoints. Recover
its selection at the later cut, even when the endpoints consume bindings. -/
theorem SliceAt.bare (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    {tree : Tree} {at_ : PlaceAt} (cut : ThroughCut R src m prior s f fn rd q written tree at_ ref [] later st a out)
    (empty : at_.path = []) {v : SValuation} (holds : out v) (covers : CoversUnder (R.setting src) st a v)
    (content : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.ref p ks))
    (type : st.tyOf (st.canon ref) = some ty) (refers : (R.setting src).referent ty = some base)
    (element : (R.setting src).element base = some el) : SliceAt st a v ref p ks base := by
  obtain ⟨_, _, prem⟩ := given.premises
  have there := P.live.typed cut v holds covers _ _ _ content type refers
  obtain ⟨x, found, _⟩ := there
  have got : ownedAt a.store p = some x := found
  have known := through_operand given targets P cut holds covers content type refers
    ⟨p, List.mem_singleton_self _, owned_root got⟩
    fun _ before _ => storage_not_number prem.laws element before
  refine ⟨content, known, ⟨fun r bad => absurd (show none = some r from bad) (by simp), fun y goes => ?_⟩⟩
  have eq : some ref = some y := goes
  cases eq
  have well := (cut.stands.edge.formed prem.accepts prem.reads prem.laws).1
  refine is_through prem.laws well covers content type refers known.valid known.selected known.kept known.there
    known.paths rfl got (fun t one => through_alike P cut (front := []) (more := []) empty holds covers
      content type refers known rfl got one) fun t one other => ?_
  exact ⟨P.alike.address cut (front := []) (more := []) empty v holds covers _ _ _ t p x content type refers one other
    (fun _ => storage_not_number prem.laws element known.there) rfl got, known.within t one other⟩

/-- With no steps below the reference, both ways the row can return the
base give exactly the operand of the slice. In the place case the value
present after the endpoints was present at the walk, so the empty path
cannot have contributed any physical suffix. -/
theorem RunActsOf.bare_at_ends (given : OperandPremises env start received m prior s f K fn rd q written)
    (live : ReferencesLive R src m prior s f fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form : List (Act (R.setting src))}
    {at1 : PlaceAt} {made : RunSource} {above : List Tree} {h : Held}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {b c0 : ArrivalAt (R.setting src)} {held out0 : SValuation → Prop}
    (edge : OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (first : ActsTaken (R.setting src) st bs b c0 held out0)
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 a out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) a out)
    (parent : made.parent = some ref) (empty : at1.path = []) :
    let T := (st.applyAll bs).applyAll (ls ++ us)
    ∀ v, out v → CoversUnder (R.setting src) T a v →
      contentIn (evalAll (R.setting src) v T) (T.canon ref) = some h := by
  intro T v holds covers
  have goes := parent_through parts.source parent
  have cut := parts.through_ends given is borrowed mem origin edge placed first ends row parent
  obtain ⟨_, empties⟩ := parts.parent_cut given is borrowed mem origin edge placed first goes
  have quiet := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have last := (placed.after first quiet).after ends fun act inside => (empties act inside).1
  obtain ⟨_, _, _, _, _, u, before, cover, _, after⟩ :=
    operands_after given (onEdge_after edge first) ends empties last holds covers
  have keep : ∀ val, contentIn (evalAll (R.setting src) u (st.applyAll bs)) ((st.applyAll bs).canon ref) = some val →
      contentIn (evalAll (R.setting src) v T) (T.canon ref) = some val := by
    intro val content
    obtain ⟨_, node, called⟩ := node_of_content content
    have present : (st.applyAll bs).has ((st.applyAll bs).canon ref) = true := by
      rw [← called]
      exact has_of_mem node
    unfold T
    rw [after.carried.names ref (known_of_content content), after.carried.content present]
    exact content
  rcases says u before cover with ⟨_, _, through, _, content⟩ | ⟨kp, rfl, reached⟩
  · cases Option.some.inj (through.symm.trans goes)
    exact keep _ content
  rcases reached with ⟨_, direct, _⟩ | ⟨x, through, heldAt⟩
  · cases direct.symm.trans goes
  cases Option.some.inj (through.symm.trans goes)
  rcases heldAt with ⟨p0, keys, content, same, more, place, _, walk, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, path, _⟩
  · have value := keep _ content
    obtain ⟨tr, type⟩ := cut.typed given
    obtain ⟨t, refers⟩ := live.refers cut empty v holds covers _ _ value type
    obtain ⟨w, here, _⟩ := live.typed cut v holds covers _ _ t value type refers
    have got := owned_filled after.store (show ownedAt a.store p0 = some w from here)
    have leads := walk w (ownedAt_get got)
    rw [empty] at leads
    have nil : more = [] := by
      generalize belowSteps above = steps at leads
      cases steps with
      | nil => exact (show [] = ([] : SPath) ∧ more = [] from leads).2
      | cons step rest =>
        obtain ⟨_, _, _, _, bad, _⟩ := leads
        cases bad
    unfold KeyedPlace.borrowed
    rw [place, same, nil, List.append_nil]
    exact value
  · cases empty.symm.trans path

/-- A non-range target forces the check of the operand's referent,
even before choosing a valuation of the projected state. -/
private theorem slice_referent {σ : StateSetting} {S : State σ} {tr : σ.Ty} {t : RefTarget}
    (formed : (Act.slice name len ref mode lo hi tr (.sub (.name hi) (.name lo))).formedIn S = true)
    (member : t ∈ S.targetsOf S.nodes.length ref) (single : t.capture.isRun = false) :
    ∃ b, (S.tyOf (S.canon ref)).bind σ.referent = some b := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have ok := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed.2 t member)).1
  unfold State.sliceFormed at ok
  cases modeEq : t.capture.mode? with
  | some m => simp [Capture.isRun, modeEq] at single
  | none =>
    rw [modeEq] at ok
    obtain ⟨b, bound, _⟩ := (Option.any_eq_true _ _).1 ok
    exact ⟨b, bound⟩

/-- For a slice of a single place the formation check compares the
element of the storage cell with that of the resulting reference. -/
theorem slice_elements {σ : StateSetting} (laws : StateLaws σ) {S : State σ}
    {tr b target cell : σ.Ty} {tc : TypeCells σ.Ty} {t : RefTarget}
    (formed : (Act.slice name len ref mode lo hi tr (.sub (.name hi) (.name lo))).formedIn S = true)
    (member : t ∈ S.targetsOf S.nodes.length ref) (single : t.capture.isRun = false)
    (type : (S.tyOf (S.canon ref)).bind σ.referent = some b)
    (cells : σ.rangeCells = some tc)
    (refers : σ.referent tr = some target) (element : σ.element target = some cell) :
    tc.rangeKind b = some mode ∧ σ.element b = some cell := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have ok := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed.2 t member)).1
  unfold State.sliceFormed at ok
  have none_ : t.capture.mode? = none := by
    cases modeEq : t.capture.mode? with
    | none => rfl
    | some m => simp [Capture.isRun, modeEq] at single
  rw [none_, type, cells] at ok
  dsimp only [Option.any_some] at ok
  obtain ⟨kind, elementAt⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨el', stored, same⟩ := (Option.any_eq_true _ _).1 elementAt
  rw [refers, Option.bind_some, element] at same
  obtain rfl : el' = cell := laws.same_ty _ _ same
  have ranged : tc.rangeKind b = some mode := eq_of_beq kind
  exact ⟨ranged, laws.range_element tc b _ target cells (.inr (by rw [ranged]; simp)) stored element⟩

/-- A projection followed by a slice produces at least one target,
all single places. Recover the storage type and element from the two
formation checks, without assuming the projection has been executed. -/
theorem projected_slice_types {σ : StateSetting} (laws : StateLaws σ) {S : State σ}
    (well : S.WellFormed = true) {parent : String} {path : SPath} {tr ty target el : σ.Ty}
    (part : (Act.refPart ref parent path tr).formedIn S = true)
    (formed : (Act.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))).formedIn
      (S.perform (.refPart ref parent path tr)) = true)
    {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc)
    (refers : σ.referent ty = some target) (element : σ.element target = some el) :
    let T := S.perform (.refPart ref parent path tr)
    ∃ b, σ.referent tr = some b ∧ (T.tyOf (T.canon ref)).bind σ.referent = some b ∧
      tc.rangeKind b = some mode ∧ σ.element b = some el := by
  let T := S.perform (.refPart ref parent path tr)
  obtain ⟨source, singles⟩ := KnownReferents.FixedSource.part part
  have after := (RootTypes.perform_wf laws (wellFormed_iff.mp well) part).wellFormed
  obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil _ source.nonempty
  have member : t ∈ T.targetsOf T.nodes.length ref := by
    rw [produced_targets after source.node]
    exact mem
  obtain ⟨b, bound⟩ := slice_referent formed member (singles t mem)
  refine ⟨b, ?_, bound, slice_elements laws formed member (singles t mem) bound cells refers element⟩
  unfold State.tyOf at bound
  rw [source.canon, source.node] at bound
  exact bound

/-- Endpoints can consume a binding but preserve the walk that supplied
a nonempty projection. The bare-reference alternative has no such steps. -/
theorem projected_walk {S : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {v w : SValuation} {at_ : PlaceAt} {above : List Tree} {kp : KeyedPlace}
    (after : AfterTaken f.readAct S st c.store a.store v w)
    (steps : at_.path ≠ [])
    (says : BaseSays (R.params src) (R.source src) f.readAct at_ above S c v kp.borrowed) :
    Reached (R.params src) (R.source src) f.readAct at_ (belowSteps above) st a w kp := by
  have on : ReadOn S c.store v st a.store w := by
    refine ⟨after.store, ?_, ?_⟩
    · intro x h content
      obtain ⟨_, node, called⟩ := node_of_content content
      have present : S.has (S.canon x) = true := by
        rw [← called]
        exact has_of_mem node
      rw [after.carried.names x (known_of_content content), after.carried.content present]
      exact content
    · intro x t type
      rw [after.carried.names x (RootTypes.known_of_ty type), after.carried.type (has_of_tyOf type)]
      exact type
  rcases BaseSays.later (c := a) on says with ⟨_, _, _, empty, _⟩ | ⟨other, same, reached⟩
  · exact (steps empty).elim
  cases kp
  cases other
  unfold KeyedPlace.borrowed at same
  cases same
  exact reached

/-- Recover the walk from the actual base and endpoint executions at
the cut where the projected reference is about to be formed. -/
theorem RunActsOf.projected_at_ends (given : OperandPremises env start received m prior s f K fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form : List (Act (R.setting src))}
    {at1 : PlaceAt} {made : RunSource} {above : List Tree} {kp : KeyedPlace}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {b c0 : ArrivalAt (R.setting src)} {held out0 : SValuation → Prop}
    (edge : OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (first : ActsTaken (R.setting src) st bs b c0 held out0)
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v kp.borrowed)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 a out0 out)
    (parent : made.parent = some ref) (steps : at1.path ≠ []) :
    let T := (st.applyAll bs).applyAll (ls ++ us)
    ∀ v, out v → CoversUnder (R.setting src) T a v →
      Reached (R.params src) (R.source src) f.readAct at1 (belowSteps above) T a v kp := by
  intro T v holds covers
  have goes := parent_through parts.source parent
  obtain ⟨_, empties⟩ := parts.parent_cut given is borrowed mem origin edge placed first goes
  have quiet := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have last := (placed.after first quiet).after ends fun act inside => (empties act inside).1
  obtain ⟨_, _, _, _, _, u, before, cover, _, after⟩ :=
    operands_after given (onEdge_after edge first) ends empties last holds covers
  exact projected_walk (R := R) (src := src) (f := f) (c := c0) (a := a) (kp := kp) (above := above)
    after steps (says u before cover)

/-- Execute the projection before the slice. The selected parent gives
the projection and the keys, even for a target reached through an element.
Only a formal root needs a comparison of the tags above the storage. -/
theorem projected_slice_taken (given : OperandPremises env start received m prior s f K fn rd q written)
    {at_ : PlaceAt} {parent : String} {tr : (R.setting src).Ty} {kp : KeyedPlace} {steps : List Tree}
    (edge : OnEdge R src m prior s f (.refPart ref parent at_.path tr :: later) st a out)
    (through : at_.through = some parent) (nonempty : at_.path ≠ [])
    (walk : ∀ v, out v → CoversUnder (R.setting src) st a v →
      Reached (R.params src) (R.source src) f.readAct at_ steps st a v kp ∧ at_.Is st a v kp.place)
    (tags : ∀ v, out v → CoversUnder (R.setting src) st a v → ∀ t,
      (st.targetsOf st.nodes.length parent).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
      ∀ d, st.formal? t.root = some d →
        tagsAlike (R.setting src) st v a t.root (some (.ref kp.place [])) = true) :
    let T := st.perform (.refPart ref parent at_.path tr)
    ∃ mid, ActsTaken (R.setting src) st [.refPart ref parent at_.path tr] a a out mid ∧
      ∀ w, mid w → contentIn (evalAll (R.setting src) w T) (T.canon ref) = some kp.borrowed := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  let part : PlaceAt := {root := none, through := some parent, path := at_.path}
  refine place_formed prem.laws wf (q := part) (name := ref) (ty := tr) (p := kp.place) (keys := kp.keys)
    rfl (RootTypes.formed_cons formed).1 ?_
  intro v holds covers
  obtain ⟨reached, named⟩ := walk v holds covers
  have source := named.2 parent through
  have keys := reached.keys
  unfold PlaceAt.Keys at keys
  rw [through] at keys
  refine .inl ⟨⟨fun _ bad => (by cases bad), ?_⟩,
    counted_offsets prem.laws prem.reads.lengths reached.offsets, fun _ bad => (by cases bad), ?_⟩
  · intro x eq
    have same : parent = x := Option.some.inj (show some parent = some x from eq)
    subst x
    exact source
  intro _ x eq
  have same : parent = x := Option.some.inj (show some parent = some x from eq)
  subst x
  obtain ⟨⟨t, one, found⟩, valid, _⟩ := source
  refine ⟨valid, keys, ?_⟩
  intro u mem selected
  have inside : u ∈ (st.targetsOf st.nodes.length parent).filter
      (RefTarget.selected v (evalAll (R.setting src) v st)) := List.mem_filter.2 ⟨mem, selected⟩
  rw [one] at inside
  have equal : u = t := List.mem_singleton.1 inside
  subst u
  have recorded := given.projects_at edge parent _ mem
  refine ⟨fun single _ => recorded single, fun empty => (nonempty (List.append_eq_nil_iff.mp empty).2).elim,
    fun _ input => formed_part_keys wf one (fun single _ => recorded single) keys input, ?_⟩
  intro b lands
  obtain rfl := Option.some.inj (found.symm.trans lands)
  cases formal : st.formal? t.root with
  | none => simp [tagsAlike, formal]
  | some d => exact tags v holds covers _ one d formal

/-- At a nonempty projection the source contains at least one place.
For a temporary, recover its paths from its producer on this same edge.
For a binding the holder itself supplies a root spot. -/
theorem projected_slice_paths (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    {tree : Tree} {at_ : PlaceAt} {parent : String} {tr : (R.setting src).Ty}
    (cut : ThroughCut R src m prior s f fn rd q written tree at_ parent []
      (.refPart ref parent at_.path tr :: .slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) :: later)
      st a out)
    (steps : at_.path ≠ []) (refers : (R.setting src).referent tr = some base)
    {mid : SValuation → Prop} (taken : ActsTaken (R.setting src) st [.refPart ref parent at_.path tr] a a out mid)
    {w : SValuation} (holds : mid w) :
    let T := st.perform (.refPart ref parent at_.path tr)
    CoversUnder (R.setting src) T a w →
    contentIn (evalAll (R.setting src) w T) (T.canon ref) = some (.ref p ks) →
    (ParentDescent st a out parent at_.path (.ref p ks) →
      SelectedSource (R.setting src) T w a.store ref (.ref p ks) base) ∧
    (∃ t, (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll (R.setting src) w T)) = [t] ∧
      throughPlace (R.setting src) T w a.store ref t [] = some p) ∧
    TargetKept (R.setting src) T w ref ∧ SpotPaths (R.setting src) T w a ref (.ref p ks) base ∧
    ∀ t, (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll (R.setting src) w T)) = [t] →
      t.capture ≠ .plain → heldWithin (R.setting src) T w t (t.capture.source (T.canon ref)) = true := by
  intro T covers value
  obtain ⟨_, _, prem⟩ := given.premises
  have edge := cut.stands.edge
  rw [List.nil_append] at edge
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  obtain ⟨part, rest⟩ := RootTypes.formed_cons formed
  have slice := (RootTypes.formed_cons rest).1
  have after := (RootTypes.perform_wf prem.laws (wellFormed_iff.mp wf) part).wellFormed
  obtain ⟨node, singles⟩ := KnownReferents.FixedSource.part part
  have typed : (T.tyOf (T.canon ref)).bind (R.setting src).referent = some base := by
    unfold State.tyOf
    rw [node.canon, node.node]
    exact refers
  obtain ⟨t, single⟩ := List.exists_mem_of_ne_nil _ node.nonempty
  have member : t ∈ T.targetsOf T.nodes.length ref := by
    rw [produced_targets (T := T) after node.node]
    exact single
  have notCount := RunOrigins.slice_not_count prem.laws slice member (singles t single) typed
  have selects : BindingSelects st a out parent := by
    intro v admitted before g rt b content type refer known valid holders
    exact P.live.held _ _ _ _ edge v admitted before parent g rt b content type refer known valid holders
  suffices origin : ∃ part, (T.targetsOf T.nodes.length ref).filter
      (RefTarget.selected w (evalAll (R.setting src) w T)) = [part] ∧
      InputsKept T part.cond ∧ (ParentDescent st a out parent
        (at_.path.canonical st.canon) (.ref p ks) →
        targetAt (R.setting src) T w a.store part (.ref p ks) base = true) ∧
      (part.capture ≠ .plain → heldWithin (R.setting src) T w part (part.capture.source (T.canon ref)) = true) ∧
      ProjectedAddress T w ref part (.ref p ks) ∧ RunOrigins T w a part.root (.ref p ks) base by
    obtain ⟨actual, one, kept, hit, inside, address, _, _, _, _, paths⟩ := origin
    refine ⟨fun proper => ⟨actual, one, hit proper.canonical⟩, ⟨actual, one, ?_⟩, ?_, ?_, ?_⟩
    · have selected := (List.mem_filter.mp (show actual ∈ (T.targetsOf T.nodes.length ref).filter
          (RefTarget.selected w (evalAll (R.setting src) w T)) by rw [one]; exact List.mem_cons_self)).2
      refine through_ways selected value typed rfl ?_ ?_
      · rw [show SPath.canonical [] T.canon = [] from rfl, List.append_nil, List.append_nil]
        exact address p ks rfl
      · by_cases plain : actual.capture = .plain
        · exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr plain))
        · exact Bool.or_eq_true_iff.mpr (.inr (inside plain))
    · intro y picked
      obtain rfl := (List.cons.inj (one.symm.trans picked)).1
      exact kept
    · intro y picked
      obtain rfl := (List.cons.inj (one.symm.trans picked)).1
      exact paths
    · intro y picked
      obtain rfl := (List.cons.inj (one.symm.trans picked)).1
      exact inside
  refine RunOrigins.projected_part prem.laws wf part steps notCount (given.projects_at edge parent)
    selects (from_one taken w holds) covers value refers ?_
  intro v admitted before valid places source ver current g rt b content type refer picked occupied
  by_cases empty : st.holdersOf parent = []
  · have still : ∃ e ∈ heldPlaces g, (a.store.root? e.root).isSome = true := by
      obtain ⟨e, mem⟩ := occupied
      obtain ⟨x, found, fit⟩ := P.live.typed cut v admitted before g rt b content type refer
      refine ⟨e, mem, ?_⟩
      cases g with
      | owned => cases mem
      | ref y keys =>
        have equal : e = y := List.mem_singleton.mp mem
        subst e
        exact owned_root (show ownedAt a.store y = some x from found)
      | range rb es keys =>
        obtain ⟨_, _, _, _, all⟩ := fit
        obtain ⟨_, got, _⟩ := all e mem
        exact owned_root got
    have known := through_known given targets P cut admitted before content type refer still
      (fun nil => (steps nil).elim)
    obtain ⟨rootTy, rootType⟩ := tyOf_of_has (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ current)))
    exact ⟨⟨ver, rootTy, current, rootType, known.paths empty source picked⟩, .inr ⟨known.selected, known.kept⟩⟩
  obtain ⟨_, _, ready, _⟩ := given.run_operands_at edge admitted before
  exact ⟨RunOrigins.held prem.laws wf ready.plain valid empty places content type refer picked current, .inl empty⟩

/-- The actual lookup distinguishes an unoccupied binding from an
unplaced name, independently of the validity test. -/
theorem projected_lookup (roots : RootsPlaced R src m prior s f a)
    (own : referentBinding ref = none)
    (absent : a.store.root? (.binding f.readAct ref) = none) :
    a.place ref = some (Place.binding f.readAct ref) ∧ (a.place ref).bind a.store.get? = none := by
  have placed := ((roots ref).resolve_right fun other => other.1 own).trans (FormsProof.reading_place own)
  refine ⟨placed, ?_⟩
  rw [placed]
  exact absent

/-- The fresh projection uses the binding of this activation, not an
opened state. Its temporary status and the actual store lookup together
give the validity check performed by the following slice. -/
theorem projected_valid {parent : String} {path : SPath} {tr : (R.setting src).Ty}
    (wf : st.WellFormed = true) (formed : (Act.refPart ref parent path tr).formedIn st = true)
    (roots : RootsPlaced R src m prior s f a) (own : referentBinding ref = none)
    (absent : a.store.root? (.binding f.readAct ref) = none) {w : SValuation} :
    let T := st.perform (.refPart ref parent path tr)
    contentIn (evalAll (R.setting src) w T) (T.canon ref) = some (.ref p ks) →
    referenceValid T a w ref = true := by
  intro T value
  have empty : ((a.place ref).bind a.store.get?).isNone = true := by
    rw [(projected_lookup roots own absent).2]
    rfl
  unfold referenceValid
  rw [Bool.or_eq_true]
  have temporary : T.temporaryReference (T.canon ref) = true := projected_temporary wf formed
  exact .inr (by rw [temporary, empty, value]; rfl)

/-- At a point, retain the prefix from the standing arrival. A binding
can witness liveness at the projection itself. A temporary instead
needs its producer in this same prefix. -/
def PointProjection (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (parent : String) (act : Act (R.setting src)) : Prop :=
  ∃ S inputs pre post, R.stateAt src (SPt.of f.point) = some S ∧
    R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs ∧
    (SPt.of f.point, some S, (pre ++ [act]) ++ post) ∈ (R.symbolic src).transfers (R.derives src) ∧
    st = S.applyAll pre ∧ ActsTaken (R.setting src) S pre (R.reading src m prior s f) a inputs out ∧
    (st.holdersOf parent ≠ [] ∨ LiveInput S (R.reading src m prior s f) inputs pre a out parent)

/-- The continuation needs only a held input at a cut on this edge.
The transfer from that input includes any intervening inner range. -/
def HeldDescent (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (parent : String) : Prop :=
  (∀ acts S b inputs x, OnEdge R src m prior s f acts S b inputs →
    acts ≠ [] → S.holdersOf x ≠ [] → S.placesKnown x = true → StrictInput S b inputs x) →
    st.placesKnown parent = true → StrictInput st a out parent

/-- A binding supplies the parent on a point edge. Retain the
continuation case separately because its initial valuation comes
from the call, not the standing arrival. -/
theorem projection_origin {parent : String} {act : Act (R.setting src)}
    (edge : OnEdge R src m prior s f (act :: later) st a out) (held : st.holdersOf parent ≠ []) :
    PointProjection R src m prior s f st a out parent act ∨
      ∃ pt before info after, SymCode.into (R.symbolic src) pt =
        .continuation (SPt.of f.point) before info after ∧ info.refs = [] ∧
        HeldDescent R src m prior s f st a out parent := by
  have descent : HeldDescent R src m prior s f st a out parent := fun h =>
    h _ _ _ _ _ edge (List.cons_ne_nil _ _) held
  obtain ⟨S, entry, pre, post, inputs, listed, eq, origin, taken⟩ := edge
  cases origin with
  | point _ _ state stands =>
    refine .inl ⟨_, _, pre, later ++ post, state, stands, ?_, eq, taken, .inl held⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using listed
  | called pt before after info _ _ _ _ _ _ _ into _ _ _ _ _ empty =>
    exact .inr ⟨pt, before, info, after, into, empty, descent⟩

/-- Selection of the freshly made projection is checked after refPart,
with no intervening actions. In particular this covers a single index
into a held range without inferring strict descent from coverage. -/
theorem PointProjection.selected (given : OperandPremises env start received m prior s f K fn rd q written)
    {parent : String} {path : SPath} {tr : (R.setting src).Ty}
    (point : PointProjection R src m prior s f st a out parent (.refPart ref parent path tr))
    (wf : st.WellFormed = true) (formed : (Act.refPart ref parent path tr).formedIn st = true)
    (refers : (R.setting src).referent tr = some base)
    {mid : SValuation → Prop} (taken : ActsTaken (R.setting src) st [.refPart ref parent path tr] a a out mid)
    {w : SValuation} (holds : mid w) :
    let T := st.perform (.refPart ref parent path tr)
    T.placesKnown ref = true → CoversUnder (R.setting src) T a w →
    contentIn (evalAll (R.setting src) w T) (T.canon ref) = some (.ref p ks) →
    SelectedSource (R.setting src) T w a.store ref (.ref p ks) base := by
  obtain ⟨S, inputs, pre, post, state, stands, listed, rfl, first, parentLive⟩ := point
  intro T places covers value
  let act : Act (R.setting src) := .refPart ref parent path tr
  have same : S.applyAll (pre ++ [act]) = T := by rw [State.applyAll_append]; rfl
  have node := (KnownReferents.FixedSource.part formed).1
  have typ : T.tyOf (T.canon ref) = some tr := by rw [node.canon]; exact tyOf_of_node? node.node
  have live : LiveReference S (R.reading src m prior s f) inputs (pre ++ [act]) a mid w ref := by
    refine .made pre [] act a a a out mid mid w ref (.ref p ks) first taken rfl ?_ ?_ ?_ ?_ (.nil _ _ _)
    · rw [same, node.canon]
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      exact (fresh_name formed.1.1.1.1.1).new
    · rw [same, node.canon]
      exact has_of_mem (node?_mem node.node).1
    · intro x mem v admitted before
      have eq : x = parent := List.mem_singleton.mp mem
      subst x
      rcases parentLive with holders | live
      · obtain ⟨_, fresh, took⟩ := prepare_one taken v admitted before
        exact .held _ _ _ _ _ (PassedLive.holder_valid_of (PassedLive.parent_valid mem fresh took)
          (canon_of_has wf (PassedLive.parent_known formed mem)) holders) holders
      · exact live v admitted before
    · rw [same]
      exact value
  have selected := (given.selects s f.readAct _ _ _ stands S _ (pre ++ [act]) post listed state rfl
    a mid (first.append taken) w holds (by rw [same]; exact covers)).1 ref (.ref p ks) tr base
    (by rw [same]; exact value) (by rw [same]; exact typ) refers (by rw [same]; exact places) live
  rw [same] at selected
  exact selected.1

/-- Assemble the reference and place at the slice cut from the actual
projection, with its own valuation and the same store as the parent. -/
theorem SliceAt.projected (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    {tree : Tree} {at_ : PlaceAt} {parent : String} {tr : (R.setting src).Ty}
    (cut : ThroughCut R src m prior s f fn rd q written tree at_ parent []
      (.refPart ref parent at_.path tr :: .slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) :: later)
      st a out)
    (steps : at_.path ≠ []) (refers : (R.setting src).referent tr = some base)
    {mid : SValuation → Prop} (taken : ActsTaken (R.setting src) st [.refPart ref parent at_.path tr] a a out mid)
    (reserved : ref = "%" ++ name ++ " base")
    (there : ReferentThere (R.setting src) a.store base (.ref p ks)) {w : SValuation} (holds : mid w) :
    let T := st.perform (.refPart ref parent at_.path tr)
    CoversUnder (R.setting src) T a w →
    contentIn (evalAll (R.setting src) w T) (T.canon ref) = some (.ref p ks) →
    (PointProjection R src m prior s f st a out parent (.refPart ref parent at_.path tr) ∨
      ParentDescent st a out parent at_.path (.ref p ks)) →
    SliceAt T a w ref p ks base := by
  intro T covers value proper
  obtain ⟨_, _, prem⟩ := given.premises
  have edge := cut.stands.edge
  rw [List.nil_append] at edge
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  have part := (RootTypes.formed_cons formed).1
  have roots : RootsPlaced R src m prior s f a := by
    obtain ⟨_, _, _, noneTaken, row⟩ := cut.stands.row
    cases noneTaken
    obtain ⟨v, hv, pre⟩ := (acts_back taken ⟨w, holds, covers⟩).1
    exact row.2.2 v hv pre
  have absent := given.projected_at_slice name (projected_next edge taken) roots rfl ⟨w, holds, covers⟩
  have own : referentBinding ref = none := by rw [reserved]; exact (projected_binding name).2
  have valid := projected_valid wf part roots own (by rw [reserved]; exact absent) value
  obtain ⟨selects, place, kept, paths, inside⟩ :=
    projected_slice_paths given targets P cut steps refers taken holds covers value
  have picked : SelectedSource (R.setting src) T w a.store ref (.ref p ks) base := by
    rcases proper with point | strict
    · have slice := (RootTypes.formed_cons (RootTypes.formed_cons formed).2).1
      simp only [Act.formedIn, Bool.and_eq_true] at slice
      exact point.selected given wf part refers taken holds slice.1.2 covers value
    · exact selects strict
  refine ⟨value, ⟨valid, there, picked, kept, fun _ => paths, inside⟩,
    ⟨fun _ bad => (by cases bad), ?_⟩⟩
  intro x eq
  have same := Option.some.inj (show some ref = some x from eq)
  subst x
  refine ⟨place, valid, ?_⟩
  intro _ h rt b content type refer
  obtain ⟨t, one, hit⟩ := picked
  have node := (KnownReferents.FixedSource.part part).1
  have typed : T.tyOf (T.canon ref) = some tr := by
    rw [node.canon]
    exact tyOf_of_node? node.node
  cases Option.some.inj (value.symm.trans content)
  cases Option.some.inj (typed.symm.trans type)
  cases Option.some.inj (refers.symm.trans refer)
  exact ⟨t, one, hit, kept t one, fun y mem => ⟨spot_present there y mem, paths t one y mem⟩⟩

/-- Read the storage type from the reference at the endpoint cut. One
covered valuation suffices to recover the element check, which applies
to all the other valuations of the same symbolic state. -/
theorem bare_slice_facts (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    {tree : Tree} {at_ : PlaceAt}
    (cut : ThroughCut R src m prior s f fn rd q written tree at_ ref []
      (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) :: later) st a out)
    (empty : at_.path = []) (input : ∃ v, out v ∧ CoversUnder (R.setting src) st a v)
    (content : ∀ v, out v → CoversUnder (R.setting src) st a v →
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.ref p ks))
    (cells : (R.setting src).rangeCells = some tc)
    {target : (R.setting src).Ty} (refers : (R.setting src).referent ty = some target)
    (element : (R.setting src).element target = some el) :
    ∃ b, (st.tyOf (st.canon ref)).bind (R.setting src).referent = some b ∧
      tc.rangeKind b = some mode ∧ (R.setting src).element b = some el ∧
      ∀ v, out v → CoversUnder (R.setting src) st a v → SliceAt st a v ref p ks b := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨v, holds, covers⟩ := input
  obtain ⟨tr, type⟩ := cut.typed given
  obtain ⟨b, baseType⟩ := P.live.refers cut empty v holds covers _ tr (content v holds covers) type
  have bound : (st.tyOf (st.canon ref)).bind (R.setting src).referent = some b := by
    rw [type, Option.bind_some, baseType]
  obtain ⟨t, one, single⟩ := cut.target given P.live holds covers (content v holds covers) type baseType
  have among : t ∈ (st.targetsOf st.nodes.length ref).filter
      (RefTarget.selected v (evalAll (R.setting src) v st)) := by
    rw [one]
    exact List.mem_singleton_self _
  have formed := (cut.stands.edge.formed prem.accepts prem.reads prem.laws).2
  rw [List.nil_append] at formed
  obtain ⟨kind, elems⟩ := slice_elements prem.laws (RootTypes.formed_cons formed).1
    (List.mem_filter.1 among).1 (single p ks rfl) bound cells refers element
  exact ⟨b, bound, kind, elems, fun w hw cw =>
    SliceAt.bare given targets P cut empty hw cw (content w hw cw) type baseType elems⟩

/-- The length check observes the selected target's version. Only a
plain path can answer with the length alone. A saved entries count
cannot serve as the storage of a slice. -/
theorem SliceAt.observed {σ : StateSetting} (laws : StateLaws σ) {S : State σ}
    (well : S.WellFormed = true) {c : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ S c v)
    {b : σ.Ty} (at_ : SliceAt S c v ref p ks b) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (binds : (S.bindMeasured ⟨.through ref, []⟩ "len").isSome = true) :
    (t.capture = .plain → t.path.subscripts.all S.readsVal = true) ∧
      (S.versionRead t.root t.path = true ∨
        t.capture = .plain ∧ S.measureKnown t.root t.path "len" = true) := by
  obtain ⟨m, ty, selection, reads, allowed, read⟩ : ∃ m ty selection reads,
      (m = none ∨ m = some "len") ∧ S.refReads ref [] m = some (ty, selection, reads) := by
    cases whole : S.refReads ref [] with
    | some val =>
      obtain ⟨ty, sel, rs⟩ := val
      exact ⟨none, ty, sel, rs, .inl rfl, whole⟩
    | none =>
      cases measured : S.refReads ref [] (some "len") with
      | none => exact (no_length_read laws binds whole measured).elim
      | some val =>
        obtain ⟨ty, sel, rs⟩ := val
        exact ⟨some "len", ty, sel, rs, .inr rfl, measured⟩
  obtain ⟨cond, _, chosen⟩ := readTargets_selected well covers.2.2.1 one (at_.known.kept t one)
  obtain ⟨r, listed, target, _⟩ := reads_chosen read chosen
  obtain ⟨origin, atTarget⟩ := (refReads_parts read).2 r listed
  rw [target] at atTarget
  dsimp only [State.refReadAt, State.refReadVersion] at atTarget
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.1 atTarget
  split at checked
  · next plain =>
    have plain : t.capture = .plain := by simpa using plain
    obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.1 checked
    obtain ⟨_, guard_, _⟩ := Option.bind_eq_some_iff.1 checked
    have checks := of_guard_some guard_
    have nil : SPath.canonical [] S.canon = [] := rfl
    simp only [nil, List.append_nil, Bool.and_eq_true, Bool.or_eq_true] at checks
    obtain ⟨⟨_, vals⟩, known⟩ := checks
    constructor
    · intro _
      refine List.all_eq_true.2 fun x hx => ?_
      have val := List.all_eq_true.1 vals x hx
      unfold State.readsVal
      rw [canon_of_has well (StateProof.has_of_isVal val)]
      exact val
    · rcases known with full | measured
      · exact .inl full
      · rcases allowed with rfl | rfl
        · cases measured
        · exact .inr ⟨plain, measured⟩
  · next other =>
    have other : t.capture ≠ .plain := by simpa using other
    have no := heldWithin_ordinary (at_.known.within t one other)
    obtain ⟨_, guard_, _⟩ := Option.bind_eq_some_iff.1 checked
    have checks := of_guard_some guard_
    obtain ⟨_, known⟩ := Bool.and_eq_true_iff.1 checks
    refine ⟨fun eq => (other eq).elim, .inl ?_⟩
    rcases Bool.or_eq_true_iff.1 known with full | special
    · exact full
    · exact False.elim (Bool.false_ne_true (no.symm.trans (Bool.and_eq_true_iff.1 special).2))

/-- The version of a parameter's referent has the run a slice makes, where the store's tags
above the storage are the version's (`PartsTagged`). Below a plain target the version has
at the target's path a value of the storage's type, whose length the slice is judged
against. Any other target is read from the version whole, so the version has there what the
store has. No case requires the current binding. -/
theorem SliceAt.slots {σ : StateSetting} (laws : StateLaws σ) {S : State σ}
    (well : S.WellFormed = true) {c : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ S c v)
    {b el : σ.Ty} (A : SliceAt S c v ref p ks b) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (tagged : tagsAlike σ S v c t.root (some (.ref p [])) = true)
    {d : FormalReads} (formal : S.formal? t.root = some d)
    (version : SliceVersion S v t.root d) (caps : SavedPlaces.Captured S v c)
    {derives : State σ → Obligation → Bool}
    (judged : judgeRange derives S "" [] (.interval mode lo hi (some ref)) = [])
    {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc) {w : Owned}
    (storage : Storage tc c.store p b el mode u w) {result : Held}
    (made : RunMade (some (tc.subscript b)) c.store z u (.ref p ks) result) (least : 0 ≤ u) :
    runInVersion σ S v c t.root (some result) = true := by
  obtain ⟨tg, only, resolves⟩ := A.known.selected
  rw [one] at only
  cases only
  obtain ⟨q, ver, baseTy, here, current, _, typed, source⟩ := sourceAt_of_targetAt (v' := v)
    (memo := evalAll σ v S) (tyOf := S.tyOf) resolves (fun _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have among : t ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) := by
    rw [one]
    exact List.mem_singleton_self _
  obtain ⟨view, length, _⟩ := interval_upper_asked judged
  change S.lengthAt ⟨.through ref, []⟩ = some view at length
  have whole := single_length (List.mem_filter.1 among).1 source.ref_kind (by rw [length]; rfl)
  obtain ⟨_, _, bound, _⟩ := lengthAt_whole length (.inr whole)
  obtain ⟨reads, observed⟩ := A.observed laws well covers one (by rw [bound]; rfl)
  have ok := targetsOf_ok (wellFormed_iff.mp well) _ _ t (List.mem_filter.1 among).1
  have fixed := canonical_self (f := S.canon) t.path (fun y hy => canon_of_has well (ok.path y hy))
  obtain ⟨_, chosen, leads⟩ := A.place.names.2 rfl ref rfl
  rw [one] at chosen
  cases chosen
  have owned : ownedAt c.store p = some w := by unfold ownedAt; rw [storage.stored]
  by_cases plain : t.capture = .plain
  rotate_left
  · have known : S.versionRead t.root t.path = true := observed.resolve_right fun h => plain h.1
    rcases Writes.throughPlace_at leads with ⟨yes, _⟩ | ⟨_, within, k, address⟩
    · exact (plain (beq_iff_eq.1 yes)).elim
    rw [source_canon well A.content] at address
    obtain ⟨address, part⟩ := rangeAddress_spec address
    obtain ⟨V, value, atV⟩ := saved_held laws well covers
      (fun y mem => (List.mem_append.1 mem).elim (ok.path y) (ok.operands y)) A.content resolves plain
      (heldWithin_ordinary within) known owned address
    have lands : LandsFrom (S.projectionOf t.root) (v.place t.root)
        ((S.projectionOf t.root).bind (contentIn (evalAll σ v S))) p k := by
      obtain ⟨_, lands, _⟩ := Writes.address_parts address
      exact lands
    have part : ((S.rootVer t.root).bind (contentValue (evalAll σ v S))).any (·.partAt k) = true := part
    rw [value] at part
    have part : V.partAt k = true := part
    rw [current, Option.bind_some] at value
    have stands : NamedPlaces.Stands (some V) k := SavedPlaces.stands_of_present (fun _ same => by
      cases same
      exact partAt_unmapped part) (Option.isSome_iff_exists.2 ⟨w, atV⟩)
    have tags := SavedPlaces.tags_kept laws covers current formal tagged List.mem_cons_self lands
    have stored : (ownedOf (rootContent S c t.root)).bind (·.at? k) = some w := by
      rw [SavedPlaces.root_storeView covers caps current, StateProof.SavedInput.landed_content lands]
      exact owned
    refine made_run_version laws covers cells storage.ranges storage.element made current value lands stands atV
      storage.typed (fun n long => ?_) fun j _ => ?_
    · have most := storage.within n long
      omega
    · rw [value] at tags
      refine LedAlike.tags_append tags ?_
      rw [stored]
      show NamedPlaces.TagsKept (some w) (V.at? k) _
      rw [atV]
      exact LedAlike.slot_tags laws storage.typed storage.typed storage.element j
  have captured : c.capture d = contentIn (evalAll σ v S) d.capture :=
    (caps _ _ d (mem_of_lookup _ current) formal).symm
  have under : placeUnder σ S v t.root t.path = some p := by
    unfold placeUnder
    rw [fixed]
    rcases Writes.throughPlace_at leads with ⟨_, atPath⟩ | ⟨bad, _⟩
    · change placeAtPath σ S v t.root (t.path ++ []) = some p at atPath
      rw [List.append_nil] at atPath
      exact atPath
    · simp [plain] at bad
  rcases source with ⟨_, ⟨ty', path, same⟩, parent, atParent, selected⟩ | ⟨saved, _⟩ |
    ⟨_, other, _⟩ | ⟨_, _, _, _, element, _⟩
  rotate_left
  · rw [plain] at saved
    cases saved
  · exact (other plain).elim
  · rw [plain] at element
    cases element
  have pathType : pathTy σ baseTy t.path = some b := path.trans (congrArg some (laws.same_ty _ _ same).symm)
  obtain ⟨q', h, _, located, content, _, entry⟩ := HeldReferences.formal_captured covers (mem_of_lookup _ current) formal
  rw [covers.2.1, located] at here
  have eqPlace := Option.some.inj here
  subst q'
  have fromParent : selectedPlace σ c.store (contentIndex (evalAll σ v S)) baseTy h t.path = some p := by
    rw [projection_of_formal formal] at atParent
    cases mode' : d.mode with
    | some m =>
      rw [mode'] at atParent
      have atParent : contentIn (evalAll σ v S) d.capture = some parent := atParent
      cases Option.some.inj (content.symm.trans atParent)
      exact selected
    | none =>
      rw [mode'] at atParent entry
      have par : some (Held.ref q []) = some parent := atParent
      cases par
      cases h with
      | owned => cases entry
      | range => simp [captureTyped] at entry
      | ref q0 keys =>
        simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at entry
        cases entry.1.2
        exact selected
  have actual : formalPlace σ S v c t.root t.path = some p := by
    unfold formalPlace
    simp only [formal, current, Option.bind_some, typed, captured, content, Option.bind_eq_bind, fixed]
    exact fromParent
  obtain ⟨V, W, x, k, part⟩ := version_part laws well covers formal current typed pathType version captured
    (fun _ _ => .inr ⟨tagged, storage.typed⟩) (reads plain) under actual owned
  refine part.run laws covers current cells storage.ranges storage.element made least ?_
  intro n long
  rcases observed with read | ⟨_, known⟩
  · rw [part.read read] at long
    exact storage.within n long
  · obtain ⟨n', measured, _⟩ := laws.measure_present b "len" w storage.typed (laws.element_len b el storage.element)
    cases Option.some.inj ((part.measured known n' measured).symm.trans long)
    exact storage.within _ measured

theorem SliceAt.storage (given : OperandPremises env start received m prior s f K fn rd q written)
    (versions : VersionsHeld R src m prior s f)
    (edge : OnEdge R src m prior s f (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) :: later) st a out)
    (words : RunEnds st a out lo hi z u tl tu)
    (type : (st.tyOf (st.canon ref)).bind (R.setting src).referent = some base)
    (kind : tc.rangeKind base = some mode) (element : (R.setting src).element base = some el)
    {v : SValuation} (holds : out v) (covers : CoversUnder (R.setting src) st a v)
    (at_ : SliceAt st a v ref p ks base) :
    ∃ w, Storage tc a.store p base el mode u w := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨well, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  have checked := (RootTypes.formed_cons formed).1
  simp only [Act.formedIn, Bool.and_eq_true] at checked
  have known : st.placesKnown ref = true := checked.1.2
  obtain ⟨t, one, resolves⟩ := at_.known.selected
  obtain ⟨_, _, _, _, _, _, _, source⟩ := sourceAt_of_targetAt (v' := v)
    (memo := evalAll (R.setting src) v st) (tyOf := st.tyOf) resolves (fun _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have among : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) := by
    rw [one]
    exact List.mem_singleton_self _
  have mem := (List.mem_filter.1 among).1
  have judged := slice_interval_judged prem.accepts edge
  obtain ⟨view, length, _⟩ := interval_upper_asked judged
  change st.lengthAt ⟨.through ref, []⟩ = some view at length
  have whole := single_length mem source.ref_kind (by rw [length]; rfl)
  obtain ⟨_, _, bound, _⟩ := lengthAt_whole length (.inr whole)
  obtain ⟨w, found, fits⟩ := at_.known.there
  have got := ownedAt_get (show ownedAt a.store p = some w from found)
  have typed := typed_of_typedHeld (show typedHeld (R.setting src) (.owned w) base = true from fits)
  have upper := (words.values v holds covers).2
  refine ⟨w, Storage.of_judged prem.laws prem.sound
    (edge.folds given.covered prem.accepts prem.reads prem.laws prem.sound ⟨v, holds⟩) judged
    ⟨upper.1, tu, words.upper, upper.2⟩ kind element got typed rfl (.inr whole) ?_⟩
  intro n long
  have version : VersionTyped st v t.root := read_version_typed covers fun d formal => by
    obtain ⟨ver, ty', _, current, atVer, value, read⟩ := (versions edge v holds covers t.root d formal).content
    intro ver' ty'' current' atVer'
    cases Option.some.inj (current.symm.trans current')
    cases Option.some.inj (atVer.symm.trans atVer')
    rw [value]
    exact read
  have runs := edge.runs_listed prem.accepts prem.reads prem.laws given.fn_
  obtain ⟨_, one', leads⟩ := at_.place.names.2 rfl ref rfl
  rw [one] at one'
  cases one'
  refine length_through prem.laws well runs covers at_.content type one resolves (at_.known.kept _ one)
    (path := []) leads got version rfl typed long ?_ (by rw [bound]; rfl)
  intro reads
  refine based_through prem.laws well runs covers (q := { root := none, through := some ref, path := [] }) rfl rfl
    (fun _ fresh => through_formed reads known fresh) got at_.place.names ?_ (by rw [type]; rfl)
  refine reads_at prem.laws covers at_.place got (fun _ _ bad => by cases bad) ?_
  intro _ x h tr b eq content tyOf refers
  cases eq
  rw [at_.content] at content
  cases content
  rw [tyOf, Option.bind_some, refers] at type
  cases type
  exact ⟨at_.known.there, fun _ _ => ⟨at_.known.selected, at_.known.kept⟩⟩

/-- At the final slice the capture belongs to the same valuation as
the selected target, including when a projection supplied that target. -/
def SliceCaptures {σ : StateSetting} (S : State σ) (a : ArrivalAt σ) (out : SValuation → Prop) : Prop :=
  ∀ v, out v → CoversUnder σ S a v → ∀ r d, (S.rootVer r).isSome = true → S.formal? r = some d →
    a.capture d = contentIn (evalAll σ v S) d.capture

/-- The optional projection only adds a value. The old capture is
already present at the earlier cut, so evaluating it commutes with the
fresh inputs of the projection. -/
theorem SliceCaptures.after {σ : StateSetting} (laws : StateLaws σ) {S : State σ} {a : ArrivalAt σ}
    {before mid : SValuation → Prop} {pre : List (Act σ)}
    (captures : SliceCaptures S a before) (well : S.WellFormed = true)
    (formed : S.actsFormed pre = true) (still : ∀ act ∈ pre, steady act = true)
    (taken : ActsTaken σ S pre a a before mid) : SliceCaptures (S.applyAll pre) a mid := by
  intro w holds covers r d current formal
  obtain ⟨v, prior, covered, kept⟩ := later_of_acts laws taken well formed still w holds covers
  rw [kept.quiet.formal?] at formal
  rw [kept.quiet.rootVer] at current
  obtain ⟨_, root⟩ := Option.isSome_iff_exists.mp current
  obtain ⟨_, _, _, _, content, _⟩ := HeldReferences.formal_captured covered (mem_of_lookup _ root) formal
  rw [kept.content (Iterations.has_of_content content)]
  exact captures v prior covered r d current formal

theorem RunForm.still {σ : StateSetting} {rd : ActReads σ} {run : RunBorrow} {made : RunSource}
    {ty : σ.Ty} {form : List (Act σ)} (forms : RunForm rd name run made lo hi ty form) :
    ∀ act ∈ form, steady act = true := by
  cases forms <;> intro act mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  · subst act; rfl
  · subst act; rfl
  · rcases mem with rfl | rfl <;> rfl

/-- The last act is common to a bare slice and one following a projection. -/
theorem slice_storage_named (given : OperandPremises env start received m prior s f K fn rd q written)
    (versions : VersionsHeld R src m prior s f) (tagged : PartsTagged R src m prior s f)
    (edge : OnEdge R src m prior s f (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) :: later) st a out)
    (words : RunEnds st a out lo hi z u tl tu) (input : ∃ v, out v ∧ CoversUnder (R.setting src) st a v)
    (type : (st.tyOf (st.canon ref)).bind (R.setting src).referent = some base)
    (cells : (R.setting src).rangeCells = some tc)
    (kind : tc.rangeKind base = some mode) (element : (R.setting src).element base = some el)
    {target : (R.setting src).Ty} (refers : (R.setting src).referent ty = some target)
    (elements : (R.setting src).element target = some el) (ordinary : (R.setting src).entryElement target = none)
    (at_ : ∀ v, out v → CoversUnder (R.setting src) st a v → SliceAt st a v ref p ks base)
    {result : Held} (order : z.toNat ≤ u.toNat)
    (made : RunMade (some (tc.subscript base)) a.store z u (.ref p ks) result)
    (captures : SliceCaptures st a out) :
    RunNamed st (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))) name result a out := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨well, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  obtain ⟨least, ordered, counted⟩ := words.count prem.reads prem.laws input order made
  obtain ⟨v0, holds0, covers0⟩ := input
  obtain ⟨_, storage⟩ := (at_ v0 holds0 covers0).storage given versions edge words type kind element holds0 covers0
  refine slice_run prem.laws well cells (RootTypes.formed_cons formed).1 refers elements ordinary type storage
    least ordered made counted ?_
  intro v holds covers
  have A := at_ v holds covers
  obtain ⟨t, one, _⟩ := A.known.selected
  have ends := words.values v holds covers
  refine ⟨⟨ends.1.1, ends.2.1⟩, A.content, A.known.valid, t, one, ?_⟩
  cases formal : st.formal? t.root with
  | none => exact (ordinary_run_version (v := v) (a := a) formal [] result).2
  | some d =>
    obtain ⟨among, chosen⟩ := List.mem_filter.1 (show t ∈ (st.targetsOf st.nodes.length ref).filter
      (RefTarget.selected v (evalAll (R.setting src) v st)) by rw [one]; exact List.mem_singleton_self _)
    obtain ⟨_, one', leads⟩ := A.place.names.2 rfl ref rfl
    rw [one] at one'
    cases one'
    exact A.slots prem.laws well covers one (tagged .slice edge v holds covers t among chosen p leads) formal
      (versions edge v holds covers t.root d formal)
      (fun r _ d' mem formal' => (captures v holds covers r d' (ExitProof.lookup_isSome_of_mem mem) formal').symm)
      (slice_interval_judged prem.accepts edge) cells storage made (Int.le_trans least ordered)

/-- Both forms end with the same slice. Transport the endpoint words over
the optional projection and use the judgment in the state it leaves. -/
theorem RunForm.storage_slice (given : OperandPremises env start received m prior s f K fn rd q written)
    (versions : VersionsHeld R src m prior s f) (tagged : PartsTagged R src m prior s f)
    {pre : List (Act (R.setting src))} {run : RunBorrow} {source : RunSource}
    (forms : RunForm rd name run source lo hi ty
      (pre ++ [.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))]))
    (edge : OnEdge R src m prior s f
      (pre ++ (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) :: later)) st a out)
    {mid : SValuation → Prop} (projection : ActsTaken (R.setting src) st pre a a out mid)
    (words : RunEnds st a out lo hi z u tl tu)
    (type : ((st.applyAll pre).tyOf ((st.applyAll pre).canon ref)).bind (R.setting src).referent = some base)
    (cells : (R.setting src).rangeCells = some tc)
    (kind : tc.rangeKind base = some mode) (element : (R.setting src).element base = some el)
    {target : (R.setting src).Ty} (refers : (R.setting src).referent ty = some target)
    (elements : (R.setting src).element target = some el) (ordinary : (R.setting src).entryElement target = none)
    (at_ : ∀ v, mid v → CoversUnder (R.setting src) (st.applyAll pre) a v →
      SliceAt (st.applyAll pre) a v ref p ks base)
    (same : ∀ sub, (R.params src).subscript (R.source src) run.step = some sub → tc.subscript base = sub)
    (captures : SliceCaptures st a out) :
    NamedOf st (pre ++ [.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))]) lo hi a out (.ref p ks) ∧
    ∀ result, z.toNat ≤ u.toNat → RunMade ((R.params src).subscript (R.source src) run.step) a.store z u (.ref p ks) result →
      RunFormed st (pre ++ [.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))]) name result a out := by
  have quiet : Formed.Rootless pre := fun act mem => forms.rootless act (List.mem_append_left _ mem)
  refine ⟨⟨pre, .slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)), some ref, a, mid,
    rfl, rfl, quiet, projection, fun _ _ _ bad => by cases bad⟩, ?_⟩
  intro result order made
  obtain ⟨sub, hd, cp, isSub, rest⟩ := made
  obtain rfl := same sub isSub
  have runMade : RunMade (some (tc.subscript base)) a.store z u (.ref p ks) result :=
    ⟨_, hd, cp, rfl, rest⟩
  refine forms.finish (pre := pre) rfl projection ?_
  by_cases input : ∃ v, mid v ∧ CoversUnder (R.setting src) (st.applyAll pre) a v
  · obtain ⟨_, _, prem⟩ := given.premises
    obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
    have ok := (RootTypes.formed_append formed).1
    have lower := type_kept prem.laws wf ok quiet words.lower
    have upper := type_kept prem.laws wf ok quiet words.upper
    have kept := captures.after prem.laws wf ok
      (fun act mem => forms.still act (List.mem_append_left _ mem)) projection
    refine slice_storage_named given versions tagged (onEdge_after edge projection) ⟨lower, upper, ?_⟩ input type cells
      kind element refers elements ordinary at_ order runMade kept
    intro v holds covers
    obtain ⟨⟨l, _, lt, lv⟩, h, _, ht, hv⟩ := words.after prem.laws projection wf ok quiet v holds covers
    cases Option.some.inj (lt.symm.trans lower)
    cases Option.some.inj (ht.symm.trans upper)
    exact ⟨⟨l, lv⟩, h, hv⟩
  · refine ⟨FromAct (st.applyAll pre) (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))) a a mid,
      .cons _ _ _ _ a _ _ _ (fun v holds covers => (input ⟨v, holds, covers⟩).elim) (.nil _ _ _), ?_⟩
    rintro w ⟨v, _, holds, covers, _⟩
    exact (input ⟨v, holds, covers⟩).elim

open RootTypes

/-- A run that a place formed earlier is live where a later act divides it, and descends
strictly to its elements where the references that bindings hold do. Each of these follows
the runs of the place back to the one that divides what a binding holds or storage. -/
private theorem nested_run (given : OperandPremises env start received m prior s f K fn rd q written) :
    ∀ (fuel : Nat) {ref pr : String} {run : RunBorrow} {body : Tree} {source : RunSource} {x : Tok}
      {above rest : List Tree} {step : Tree} {acts suffix later : List (Act (R.setting src))}
      {act : Act (R.setting src)} {st : State (R.setting src)} {a b c : ArrivalAt (R.setting src)}
      {held out mid : SValuation → Prop},
      RunStart pr x above step rest → hasNode step.kids "range_tail" = true →
      runBorrow? (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step])) = some run →
      runActs rd ref fuel run body = some (acts, source) →
      Kernel.OnEdge R src m prior s f ((acts ++ suffix) ++ act :: later) st b held →
      ActsTaken (R.setting src) st (acts ++ suffix) b a held out →
      ActsTaken (R.setting src) (st.applyAll (acts ++ suffix)) [act] a c out mid → ref ∈ act.divides →
      (∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll (acts ++ suffix)) a v) →
      (∀ y ∈ suffix, y.mayEnd = false) → Formed.ArgumentActs suffix →
      HeldDescent R src m prior s f (st.applyAll (acts ++ suffix)) a out ref ∧
        ∀ S0 entry pre0 inputs, st = S0.applyAll pre0 → ActsTaken (R.setting src) S0 pre0 entry b inputs held →
          LiveInput S0 entry inputs (pre0 ++ (acts ++ suffix)) a out ref := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
  intro ref pr run body source x above rest step acts suffix later act st a b c held out mid start range borrowed
    ran edge before used divides input safe ops
  cases fuel with
  | zero => unfold runActs at ran; cases ran
  | succ fuel =>
  obtain ⟨bs, at1, ls, _, us, _, _, form, parts, rfl⟩ := run_cases ran
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  rw [List.append_assoc (bs ++ ls ++ us) form suffix] at edge before used input ⊢
  rw [List.append_assoc (bs ++ ls ++ us), List.append_assoc form] at edge
  rw [State.applyAll_append st (bs ++ ls ++ us)] at input used ⊢
  obtain ⟨d, vals, first, remaining⟩ := taken_split (bs ++ ls ++ us) before
  obtain ⟨_, _, made, suffixTaken⟩ := taken_split form remaining
  have atForm := (acts_back remaining input).1
  have here := onEdge_after edge first
  rw [← List.append_assoc form] at here
  obtain ⟨wf, formed⟩ := here.formed prem.accepts prem.reads prem.laws
  have ok := (RootTypes.formed_append formed).1
  have formOk := (RootTypes.formed_append ok).1
  have origin : ∀ parent, source.parent = some parent →
      (st.applyAll (bs ++ ls ++ us)).holdersOf parent ≠ [] ∨
        HeldDescent R src m prior s f (st.applyAll (bs ++ ls ++ us)) d vals parent ∧
          ∀ S0 entry pre0 inputs, st = S0.applyAll pre0 → ActsTaken (R.setting src) S0 pre0 entry b inputs held →
            LiveInput S0 entry inputs (pre0 ++ (bs ++ ls ++ us)) d vals parent := by
    intro parent from_
    by_cases empty : (st.applyAll (bs ++ ls ++ us)).holdersOf parent = []
    case neg => exact .inl empty
    have through := parent_through parts.source from_
    have found := parts.base
    cases fuel with
    | zero => unfold placeActs at found; cases found
    | succ fuel =>
    obtain ⟨y, r, steps, kids, scope, ways⟩ := place_cases found
    rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, _, _, tail, _, _, _, read, _, goes, _⟩ |
      ⟨above1, step1, rest1, run1, acts1, made1, tail, rfl, each, range1, borrowed1, ran1, _, eq, _, goes, _⟩
    · cases through.symm.trans none_
    · rw [Option.some.inj (goes.symm.trans through)] at read
      have own := (edge.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1
      exact (parts.inner_held given from_ ⟨r, tail ++ ls ++ us, own, by rw [read]; rfl⟩ edge first made atForm
        empty).elim
    refine .inr ?_
    have named : ref ++ " run" = parent := Option.some.inj (goes.symm.trans through)
    rw [named] at ran1
    obtain ⟨tr, target, type, refers⟩ := parts.forms.parent_referent prem.laws from_ formOk made atForm empty
    obtain ⟨one, others, formEq, divided⟩ := parts.forms.divides_first from_
    have evals := parts.operand_acts
    have split_ : bs ++ ls ++ us = acts1 ++ (tail ++ ls ++ us) := by
      rw [eq]
      simp only [List.append_assoc]
    have cut : form ++ (suffix ++ act :: later) = one :: (others ++ (suffix ++ act :: later)) := by
      rw [formEq]
      rfl
    rw [cut, split_] at edge
    rw [formEq] at made
    obtain ⟨_, _, divides1, _⟩ := taken_split [one] (ys := others) made
    rw [split_] at first divides1 atForm type empty evals ⊢
    obtain ⟨v, holds, covers⟩ := atForm
    have quiet := run_unended given ran1 edge first evals divided holds covers type refers empty
    exact ih fuel (by omega) (RunStart.of_place parts.base kids each) range1 borrowed1 ran1 edge first divides1 divided
      ⟨v, holds, covers⟩ quiet fun y inside => evals y (List.mem_append_right _ inside)
  constructor
  · intro strict _
    obtain ⟨v, hv, _⟩ := input
    have still := (unended_arrival suffixTaken ops safe ⟨v, hv⟩).2
    refine parts.forms.strict_after prem.laws wf ok remaining still ?_
    intro parent from_
    have known := parts.forms.parent_known from_ formOk
    rcases origin parent from_ with holders | ⟨descent, _⟩
    · refine strict _ _ _ _ parent here ?_ holders known
      obtain ⟨_, _, split, _⟩ := parts.forms.divides_first from_
      rw [split]
      exact List.cons_ne_nil _ _
    · exact descent strict known
  · intro S0 entry pre0 inputs same begun
    subst same
    rw [← State.applyAll_append S0 pre0 (bs ++ ls ++ us)] at wf ok remaining used
    rw [← List.append_assoc pre0]
    refine parts.forms.live_input prem.laws (begun.append first) wf ok remaining safe ?_ used divides
    intro parent from_
    rw [State.applyAll_append]
    exact (origin parent from_).imp_right fun found => found.2 S0 entry pre0 inputs rfl begun

/-- For a nested range on an ordinary edge, retain the actual prefix
through the inner formation and the remaining outer operands. -/
private theorem nested_point (given : OperandPremises env start received m prior s f K fn rd q written)
    {fuel : Nat} {run : RunBorrow} {body : Tree} {acts suffix : List (Act (R.setting src))}
    {source : RunSource} {act : Act (R.setting src)} {b c : ArrivalAt (R.setting src)}
    {held mid : SValuation → Prop} {pr : String} {x : Tok} {above rest : List Tree} {step : Tree}
    (start : RunStart pr x above step rest) (range : hasNode step.kids "range_tail" = true)
    (borrowed : runBorrow? (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step])) = some run)
    (ran : runActs rd ref fuel run body = some (acts, source))
    (edge : Kernel.OnEdge R src m prior s f ((acts ++ suffix) ++ act :: later) st b held)
    (before : ActsTaken (R.setting src) st (acts ++ suffix) b a held out)
    (used : ActsTaken (R.setting src) (st.applyAll (acts ++ suffix)) [act] a c out mid)
    (divides : ref ∈ act.divides)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll (acts ++ suffix)) a v)
    (safe : ∀ y ∈ suffix, y.mayEnd = false) (ops : Formed.ArgumentActs suffix) :
    PointProjection R src m prior s f (st.applyAll (acts ++ suffix)) a out ref act ∨
      ∃ pt args info tail, SymCode.into (R.symbolic src) pt =
        .continuation (SPt.of f.point) args info tail ∧ info.refs = [] ∧
        HeldDescent R src m prior s f (st.applyAll (acts ++ suffix)) a out ref := by
  obtain ⟨descent, live⟩ :=
    nested_run given fuel start range borrowed ran edge before used divides input safe ops
  obtain ⟨S0, entry, pre, post, ins, listed, eq, origin, startTaken⟩ := edge
  have alive := live S0 entry pre ins eq startTaken
  cases origin with
  | called pt args tail info _ _ _ _ _ _ _ into _ _ _ _ _ empty =>
    exact .inr ⟨pt, args, info, tail, into, empty, descent⟩
  | point _ _ state stands =>
    subst eq
    refine .inl ⟨_, _, pre ++ (acts ++ suffix), later ++ post, state, stands, ?_,
      (State.applyAll_append _ _ _).symm, startTaken.append before, .inr alive⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using listed

/-- Identify the projection's parent before trying to resolve the
projected target. A read at the start cannot become an unheld
temporary during endpoint evaluation. The other source route has
an actual nested run, with its own formation before the suffix. -/
theorem RunActsOf.projection_cases (given : OperandPremises env start received m prior s f K fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form : List (Act (R.setting src))}
    {at1 : PlaceAt} {made : RunSource} {parent : String} {tr : (R.setting src).Ty}
    {b : ArrivalAt (R.setting src)} {held mid : SValuation → Prop}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (through : at1.through = some parent)
    (edge : Kernel.OnEdge R src m prior s f
      ((bs ++ (ls ++ us)) ++ .refPart ref parent at1.path tr :: later) st b held)
    (before : ActsTaken (R.setting src) st (bs ++ (ls ++ us)) b a held out)
    (part : ActsTaken (R.setting src) (st.applyAll (bs ++ (ls ++ us))) [.refPart ref parent at1.path tr] a a out mid)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll (bs ++ (ls ++ us))) a v) :
    let T := st.applyAll (bs ++ (ls ++ us))
    PointProjection R src m prior s f T a out parent (.refPart ref parent at1.path tr) ∨
      ∃ pt args info tail, SymCode.into (R.symbolic src) pt =
        .continuation (SPt.of f.point) args info tail ∧ info.refs = [] ∧
        HeldDescent R src m prior s f T a out parent := by
  intro T
  obtain ⟨_, _, prem⟩ := given.premises
  have evals : Formed.ArgumentActs (bs ++ (ls ++ us)) := by
    rw [← List.append_assoc]
    exact parts.operand_acts
  obtain ⟨v, holds, covers⟩ := input
  obtain ⟨_, _, took⟩ := prepare_one part v holds covers
  obtain ⟨_, _, _, _, _, _, foundPlace, _⟩ := id took
  obtain ⟨_, _, _, typed⟩ := through_read_held foundPlace
  obtain ⟨_, type, refers⟩ := Option.bind_eq_some_iff.mp typed
  have found := parts.base
  cases fuel with
  | zero => unfold placeActs at found; cases found
  | succ fuel =>
    obtain ⟨_, r, _, kids, scope, ways⟩ := place_cases found
    rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, _, _, tail, _, _, _, read, _, goes, _⟩ |
      ⟨_, _, _, _, acts, _, suffix, rfl, each, range, borrowed, ran, _, eq, _, goes, _⟩
    · cases through.symm.trans none_
    · rw [Option.some.inj (goes.symm.trans through)] at read
      obtain ⟨_, _, listed⟩ := given.reads
      have own := (edge.named prem.accepts prem.reads prem.laws given.fn_ listed scope).1
      have initial : FirstRead st (bs ++ (ls ++ us)) parent :=
        ⟨r, tail ++ (ls ++ us), own, by rw [read]; rfl⟩
      have holders := given.divided_held (ref := parent) edge before evals initial List.mem_cons_self
        holds covers type refers
      exact projection_origin (onEdge_after edge before) holders
    · rw [Option.some.inj (goes.symm.trans through)] at ran
      by_cases empty : T.holdersOf parent = []
      case neg => exact projection_origin (onEdge_after edge before) empty
      unfold T at empty ⊢
      rw [eq, List.append_assoc acts suffix (ls ++ us)] at edge before part covers evals type empty ⊢
      exact nested_point given (RunStart.of_place parts.base kids each) range borrowed ran edge before part
        List.mem_cons_self ⟨v, holds, covers⟩
        (run_unended given ran edge before evals List.mem_cons_self holds covers type refers empty)
        (fun y mem => evals y (List.mem_append_right _ mem))

/-- A physical slot has two more path steps than its storage. A
subrange only drops elements and advances the logical start. -/
theorem RunMade.strict_elements {sub : Option Subscript} {store : Store} {source : Held}
    {rb : RunBase} {es : List Place}
    (made : RunMade sub store z u source (.range rb es ks))
    (prior : ∀ b whole keys, source = .range b whole keys → ∀ e ∈ whole, b.toPlace ≠ e) :
    ∀ e ∈ es, rb.toPlace ≠ e := by
  cases source with
  | owned => exact False.elim made
  | range b whole keys =>
    obtain ⟨_, eq⟩ := made
    cases eq
    intro e mem
    exact prior b whole _ rfl e (List.mem_of_mem_drop (List.mem_of_mem_take mem))
  | ref q keys =>
    obtain ⟨cell, hd, cp, _, _, _, eq⟩ := made
    cases eq
    intro e mem
    unfold slotPlaces at mem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
    intro same
    have longer : q.path.length = (q.path ++ Layout.slotPath (cell.slot hd.toNat cp.toNat j)).length :=
      congrArg (fun place : Place => place.path.length) same
    simp [Layout.slotPath] at longer

/-- When the continuation projects a field or continues beyond the
first index, selection already descends strictly along that path. -/
theorem ParentDescent.of_path {σ : StateSetting} {S : State σ} {c : ArrivalAt σ}
    {inputs : SValuation → Prop} {path : SPath} {result : Held}
    (more : ∀ i, path ≠ [.index i]) : ParentDescent S c inputs ref path result := by
  intro _ _ _ _ _ _ _ _ _ _ _ i eq
  exact False.elim (more i eq)

/-- Use the actual base and endpoint prefix to take the projection and
identify its storage at every output valuation. Only a continuation
needs a separate strictness argument for a single range index. -/
theorem RunActsOf.projected_facts (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form : List (Act (R.setting src))}
    {at1 : PlaceAt} {made : RunSource} {parent : String} {tr target : (R.setting src).Ty}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop} {kp : KeyedPlace} {steps : List Tree}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (edge : Kernel.OnEdge R src m prior s f
      ((bs ++ (ls ++ us)) ++ .refPart ref parent at1.path tr ::
        .slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) :: later) st b held)
    (before : ActsTaken (R.setting src) st (bs ++ (ls ++ us)) b a held out)
    (cut : ThroughCut R src m prior s f fn rd q written run.base at1 parent []
      (.refPart ref parent at1.path tr :: .slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) :: later)
      (st.applyAll (bs ++ (ls ++ us))) a out)
    (nonempty : at1.path ≠ []) (reserved : ref = "%" ++ name ++ " base")
    (cells : (R.setting src).rangeCells = some tc)
    (refers : (R.setting src).referent ty = some target) (element : (R.setting src).element target = some el)
    (there : ∀ t, (R.setting src).referent tr = some t → ReferentThere (R.setting src) a.store t kp.borrowed)
    (walk : let S := st.applyAll (bs ++ (ls ++ us))
      ∀ v, out v → CoversUnder (R.setting src) S a v →
        Reached (R.params src) (R.source src) f.readAct at1 steps S a v kp ∧ at1.Is S a v kp.place)
    (tags : let S := st.applyAll (bs ++ (ls ++ us))
      ∀ v, out v → CoversUnder (R.setting src) S a v → ∀ t,
        (S.targetsOf S.nodes.length parent).filter (RefTarget.selected v (evalAll (R.setting src) v S)) = [t] →
        ∀ d, S.formal? t.root = some d →
          tagsAlike (R.setting src) S v a t.root (some (.ref kp.place [])) = true) :
    let S := st.applyAll (bs ++ (ls ++ us))
    let T := S.perform (.refPart ref parent at1.path tr)
    ∃ mid baseTy, ActsTaken (R.setting src) S [.refPart ref parent at1.path tr] a a out mid ∧
      (R.setting src).referent tr = some baseTy ∧ (T.tyOf (T.canon ref)).bind (R.setting src).referent = some baseTy ∧
      tc.rangeKind baseTy = some mode ∧ (R.setting src).element baseTy = some el ∧
      ∀ w, mid w → CoversUnder (R.setting src) T a w → SliceAt T a w ref kp.place kp.keys baseTy := by
  intro S T
  obtain ⟨_, _, prem⟩ := given.premises
  have next := onEdge_after edge before
  obtain ⟨wf, formed⟩ := next.formed prem.accepts prem.reads prem.laws
  obtain ⟨part, rest⟩ := RootTypes.formed_cons formed
  obtain ⟨baseTy, source, bound, kind, elems⟩ :=
    projected_slice_types prem.laws wf part (RootTypes.formed_cons rest).1 cells refers element
  obtain ⟨mid, took, value⟩ := projected_slice_taken given next cut.through nonempty walk tags
  refine ⟨mid, baseTy, took, source, bound, kind, elems, ?_⟩
  intro w holds covers
  refine SliceAt.projected given targets P cut nonempty source took reserved (there _ source)
    holds covers (value w holds) ?_
  refine (parts.projection_cases given cut.through edge before took
    (acts_back took ⟨w, holds, covers⟩).1).imp_right ?_
  rintro ⟨_, _, _, _, _, _, descend⟩
  by_cases one : ∃ i, at1.path = [.index i]
  · have input := descend (by
      intro acts U c ins x atEdge ne heldHere known v hv cv _ g got type
      cases acts with
      | nil => exact (ne rfl).elim
      | cons act rest =>
        obtain ⟨_, _, ready, _⟩ := given.run_operands_at atEdge hv cv
        have bindings := given.strict_at given.strict_point atEdge v hv cv
        exact bindings.held prem.laws (atEdge.formed prem.accepts prem.reads prem.laws).1
          ready.plain heldHere known got type)
    simp only [Act.formedIn, Bool.and_eq_true] at part
    exact ParentDescent.of_strict fun v hv cv valid g _ _ got type refers _ =>
      input part.1.2 v hv cv valid g got (by rw [type, Option.bind_some, refers]; rfl)
  · exact ParentDescent.of_path fun i eq => one ⟨i, eq⟩

/-- A bare slice through a binding starts with a single read. Its type
at the endpoint cut is still the source binding's type, so the row
uses the subscript cell of that very storage. -/
theorem RunActsOf.bare_cell (given : OperandPremises env start received m prior s f K fn rd q written)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form : List (Act (R.setting src))}
    {at1 : PlaceAt} {made : RunSource} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (through : at1.through = some ref) (empty : at1.path = []) (single : let T := (st.applyAll bs).applyAll (ls ++ us)
      ∃ t ∈ T.targetsOf T.nodes.length ref, t.capture.isRun = false)
    (cells : (R.setting src).rangeCells = some tc)
    (type : let T := (st.applyAll bs).applyAll (ls ++ us)
            (T.tyOf (T.canon ref)).bind (R.setting src).referent = some base) :
    ∀ sub, (R.params src).subscript (R.source src) run.step = some sub → tc.subscript base = sub := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  obtain ⟨x, r, steps, kids, scope, below, read⟩ : ∃ x r steps,
      run.base.kids = .node "pbase" [.leaf x] :: steps ∧ List.lookup x.text rd.names = some r ∧
      Below steps true [] ∧ bs = [.read ref r []] := by
    have found := parts.base
    cases fuel with
    | zero => unfold placeActs at found; cases found
    | succ fuel =>
      obtain ⟨x, r, steps, kids, scope, ways⟩ := place_cases found
      rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, s0, rest, tail, rfl, word, walk, read, _, goes, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, ran, walk, eq, _, goes, _⟩
      · cases through.symm.trans none_
      · rw [empty] at walk
        obtain ⟨rfl, rfl⟩ := steps_none walk
        have steps := steps_as _ _ _ _ _ walk
        rw [Option.some.inj (goes.symm.trans through)] at read
        exact ⟨x, r, [s0], kids, scope, ⟨(reached_held word steps).1, steps⟩, read⟩
      · rw [empty] at walk
        obtain ⟨_, rfl⟩ := steps_none walk
        rw [List.append_nil] at eq
        rw [← eq, Option.some.inj (goes.symm.trans through)] at ran
        obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
        rw [← List.append_assoc] at formed
        obtain ⟨t, mem, off⟩ := single
        rw [← State.applyAll_append] at mem
        cases (run_targets prem.laws ran wf (formed_append formed).1 t mem).symm.trans off
  obtain ⟨baseTy, tc', mode', expr, cells', kind, _⟩ := source_cases parts.source
  have same := Option.some.inj (cells'.symm.trans cells)
  subst tc'
  have empties : EmptiesAll rd.names (ls ++ us) := fun act inside => (List.mem_append.1 inside).elim
    ((operands_empty rd fuel).atom _ _ _ parts.lower act) ((operands_empty rd fuel).atom _ _ _ parts.upper act)
  have quiet : Formed.Rootless (ls ++ us) := fun act inside => (empties act inside).1
  subst bs
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  obtain ⟨one, rest⟩ := RootTypes.formed_cons (a := .read ref r []) (as := (ls ++ us) ++ (form ++ later)) formed
  obtain ⟨tr, tr', root, leads, value⟩ := RootTypes.value_read prem.laws (wellFormed_iff.1 wf) one
  have sameTy := Option.some.inj (show some tr = some tr' from leads)
  subst tr'
  have next := (transfersExtend _ (fun _ _ => false) prem.laws).2.1 _ _ wf one
  have kept := type_kept prem.laws next.2 (RootTypes.formed_append (xs := ls ++ us) rest).1 quiet (x := ref) value
  have refers : (R.setting src).referent tr = some base := by
    change (((st.perform (.read ref r [])).applyAll (ls ++ us)).tyOf
      (((st.perform (.read ref r [])).applyAll (ls ++ us)).canon ref)).bind (R.setting src).referent = some base at type
    rw [kept] at type
    exact type
  obtain ⟨_, cell⟩ := edge.run_base_types prem.accepts prem.reads prem.laws given.fn_ listed is borrowed mem origin
    kids below (base := base) (t := base) (fun B rooted => by rw [(rooted _ _ scope).1 _ root]; exact refers)
    rfl expr cells kind
  exact cell

/-- An act that forms a run at a place below a root divides no run where the base is a
reference that holds one place: what it divides is what a reference names, all of whose
targets are runs, and such a reference selects one that is none. -/
theorem RunActsOf.undivided (given : OperandPremises env start received m prior s f K fn rd q written)
    (live : ReferencesLive R src m prior s f fn rd q written) {h : Held} {fuel : Nat}
    {run : RunBorrow} {e : Tree} {bs ls us form : List (Act (R.setting src))} {at1 : PlaceAt} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {b c0 c : ArrivalAt (R.setting src)} {held out0 : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0) {above : List Tree}
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v)
    (single : ∀ rb es ks, h ≠ .range rb es ks) {named : String × SPath} (place : made.place = some named) :
    made.parent = none := by
  cases from_ : made.parent with
  | none => rfl
  | some ref =>
  exfalso
  obtain ⟨_, _, prem⟩ := given.premises
  have empty : at1.path = [] := by
    obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
    rcases ways with ⟨_, nil, _⟩ | ⟨_, ⟨_, _, _, none_⟩ | ⟨_, none_, _⟩ | ⟨_, absent, _⟩⟩
    · exact nil
    · cases none_.symm.trans from_
    · cases none_.symm.trans from_
    · cases absent.symm.trans place
  have cut := parts.through_ends given is borrowed mem origin edge placed base ends row from_
  have content := parts.bare_at_ends given live is borrowed mem origin edge placed base says ends row from_ empty
  obtain ⟨v, hv, cv⟩ := input
  obtain ⟨tr, type⟩ := cut.typed given
  obtain ⟨t, refers⟩ := live.refers cut empty v hv cv _ _ (content v hv cv) type
  obtain ⟨p0, keys, rfl⟩ : ∃ p0 keys, h = .ref p0 keys := by
    obtain ⟨_, _, there⟩ := live.typed cut v hv cv _ _ _ (content v hv cv) type refers
    cases h with
    | ref p0 keys => exact ⟨p0, keys, rfl⟩
    | owned _ => exact there.elim
    | range rb es keys => exact absurd rfl (single rb es keys)
  obtain ⟨tg, only, off⟩ := cut.target given live hv cv (content v hv cv) type refers
  let T := (st.applyAll bs).applyAll (ls ++ us)
  have chosen : tg ∈ (T.targetsOf T.nodes.length ref).filter
      (RefTarget.selected v (evalAll (R.setting src) v T)) := by
    unfold T
    rw [only]
    exact List.mem_singleton_self _
  have among := (List.mem_filter.1 chosen).1
  have formed := (RootTypes.formed_append
    ((onEdge_after (onEdge_after edge base) ends).formed prem.accepts prem.reads prem.laws).2).1
  have forms := parts.forms
  cases forms with
  | known root path _ =>
    rw [from_] at formed
    have one := (RootTypes.formed_cons formed).1
    simp only [Act.formedIn, Bool.and_eq_true] at one
    have each := List.all_eq_true.1 one.2.2.2 tg among
    simp only [Bool.and_eq_true, beq_iff_eq] at each
    have no := off _ _ rfl
    unfold Capture.isRun at no
    rw [each.1.1.2] at no
    cases no
  | part _ absent _ _ => cases absent.symm.trans place
  | below _ _ absent _ _ _ => cases absent.symm.trans place

/-- A slice directly after a reference read is taken, and forms the run the row makes. -/
theorem RunActsOf.of_bare (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    (versions : VersionsHeld R src m prior s f) (tagged : PartsTagged R src m prior s f)
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us form : List (Act (R.setting src))}
    {at1 : PlaceAt} {made : RunSource} {above : List Tree} {h : Held}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {b c0 : ArrivalAt (R.setting src)} {held out0 : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (first : ActsTaken (R.setting src) st bs b c0 held out0)
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 a out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) a out)
    (parent : made.parent = some ref) (empty : at1.path = [])
    (shape : form = [.slice name len ref made.mode lo hi ty (.sub (.name hi) (.name lo))])
    (single : ∀ rb es keys, h ≠ .range rb es keys)
    (stand : EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) a out)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) a v) :
    NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi a out h ∧
      ∀ result, z.toNat ≤ u.toNat →
        RunMade ((R.params src).subscript (R.source src) run.step) a.store z u h result →
          RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name result a out := by
  subst form
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have cut := parts.through_ends given is borrowed mem origin edge placed first ends row parent
  have content := parts.bare_at_ends given P.live is borrowed mem origin edge placed first says ends row parent empty
  obtain ⟨v, hv, cv⟩ := input
  obtain ⟨tr, type⟩ := cut.typed given
  obtain ⟨t, refers⟩ := P.live.refers cut empty v hv cv _ _ (content v hv cv) type
  obtain ⟨p0, keys, rfl⟩ : ∃ p0 keys, h = .ref p0 keys := by
    obtain ⟨_, _, there⟩ := P.live.typed cut v hv cv _ _ _ (content v hv cv) type refers
    cases h with
    | ref p0 keys => exact ⟨p0, keys, rfl⟩
    | owned _ => exact there.elim
    | range rb es keys => exact absurd rfl (single rb es keys)
  obtain ⟨mv, atoms, back, types, _⟩ := reading_written prem.reads hf listed
  obtain ⟨target, cell, resultTy, element, ordinary⟩ := run_referent prem.reads hf atoms is borrowed
    (by rw [← back]; exact mem) ((types e).symm.trans parts.type)
  obtain ⟨_, tc, _, _, cells, _⟩ := source_cases parts.source
  obtain ⟨baseTy, bound, kind, elems, at_⟩ := bare_slice_facts given targets P cut empty ⟨v, hv, cv⟩ content
    cells resultTy element
  obtain ⟨tg, only, off⟩ := cut.target given P.live hv cv (content v hv cv) type refers
  let T := (st.applyAll bs).applyAll (ls ++ us)
  have among : tg ∈ (T.targetsOf T.nodes.length ref).filter
      (RefTarget.selected v (evalAll (R.setting src) v T)) := by
    unfold T
    rw [only]
    exact List.mem_singleton_self _
  have same := parts.bare_cell given is borrowed mem origin edge (parent_through parts.source parent) empty
    ⟨tg, (List.mem_filter.1 among).1, off _ _ rfl⟩ cells bound
  obtain ⟨_, _, words⟩ := ends_at_cut given is borrowed mem parts.lower parts.upper edge stand
  have final := onEdge_after (onEdge_after edge first) ends
  exact RunForm.storage_slice given versions tagged (pre := []) (later := later) (len := len)
    (ref := ref) (mode := made.mode) parts.forms final (.nil _ _ _) words bound cells kind elems
    resultTy element ordinary at_ same (P.captures cut.stands)

#print axioms projected_apart
#print axioms OperandPremises.projected_at_slice
#print axioms RunActsOf.inner_held
#print axioms RunForm.live_input
#print axioms StrictBindings.at_entry
#print axioms StrictBindings.held
#print axioms StrictBindings.after
#print axioms StrictBindings.makes
#print axioms StrictReady.advance
#print axioms StrictReady.along
#print axioms OperandPremises.strict_at
#print axioms StrictBindings.atHeader
#print axioms StrictBindings.atJoin
#print axioms StrictRun.argument
#print axioms StrictRun.edge_entry
#print axioms RunForm.strict_after
#print axioms RunActsOf.projection_cases
#print axioms StrictRun.interval
#print axioms StrictRun.slice
#print axioms RunMade.strict_elements
#print axioms RunActsOf.projected_facts
#print axioms PointProjection.selected
#print axioms SliceAt.projected

end Kernel.DescribeProof
