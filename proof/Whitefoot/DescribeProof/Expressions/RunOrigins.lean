module

public import Whitefoot.DescribeProof.Expressions.RunTaken
public import Whitefoot.DescribeProof.HeldReferences.Given
public import Whitefoot.DescribeProof.HeldReferences.Parameters
public import Whitefoot.DescribeProof.HeldReferences.Settle
public import Whitefoot.DescribeProof.KnownReferents.FixedSources
public import Whitefoot.DescribeProof.RootTypes.Evaluated
public import Whitefoot.StateProof.Header.SavedPaths

/-!
# Paths to the elements of a newly formed interval (#2272)

Fix the selected root before considering individual slots. A storage
interval extends a path by one slot. A subrange keeps its parent's
base, selectors and the paths of just the elements retained.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof HeldReferences StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {root : String} {ty : σ.Ty} {h : Held}

/-- Each physical element is distinct from the base, even when the
range has just one element. Coverage alone permits equality. -/
def StrictRun (h : Held) : Prop :=
  ∀ b es keys, h = .range b es keys → ∀ e ∈ es, b.toPlace ≠ e

theorem StrictRun.slots {base tr : Option σ.Ty} (slots : TakesSlots σ base tr (some h)) :
    StrictRun h := by
  obtain ⟨t, _, b, es, ks, _, _, _, shape, each⟩ := slots
  obtain rfl := Option.some.inj shape
  intro rb ps keys eq
  cases eq
  intro p mem
  obtain ⟨j, rfl⟩ := each p mem
  intro same
  have longer : b.path.length = (b.path ++ (σ.slotsPath t ++ [j])).length :=
    congrArg (fun place : Place => place.path.length) same
  simp only [List.length_append, List.length_cons, List.length_nil] at longer
  omega

theorem StrictRun.part {b : RunBase} {es keys kept : List Place} {l u : Int}
    (source : StrictRun (.range b es keys))
    (slots : kept = (es.drop l.toNat).take (u.toNat - l.toNat)) (selectors : List Place) :
    StrictRun (.range (b.advance l.toNat) kept selectors) := by
  subst kept
  intro rb ps ks eq
  cases eq
  intro p mem
  exact source b es _ rfl p (List.mem_of_mem_drop (List.mem_of_mem_take mem))

/-- A direct interval records slot evidence. A parented interval
takes its places from the actual input, before the new name exists. -/
theorem StrictRun.interval (laws : StateLaws σ)
    {name len lo hi : String} {parent : Option String} {path : SPath} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    (taken : ActTaken σ st v a a (.formRange name len root path tr (.interval mode lo hi parent) e))
    (value : v.own name = some h)
    (prior : ∀ ref, parent = some ref → ∀ g,
      contentIn (evalAll σ v st) (st.canon ref) = some g → StrictRun g) : StrictRun h := by
  cases parent with
  | none =>
    obtain ⟨_, _, _, slots, _⟩ := taken
    obtain ⟨slots, _, _⟩ := slots (fun _ _ _ _ impossible => by cases impossible)
    rw [value] at slots
    exact StrictRun.slots slots
  | some ref =>
    obtain ⟨_, _, range, _⟩ := taken
    obtain ⟨_, _, _, _, _, _, result, cells, _, _, _, _, _, selection, val, _⟩ := rangeAt_parts range
    have eq := Option.some.inj (val.symm.trans value)
    subst result
    obtain ⟨b, es, ks, rfl, parentBase, whole, keys, l, u, content, rfl, _, _, _, _, _, slots⟩ :=
      selectionAt_run (memo := evalAll σ v st) laws cells (fun none_ => by cases none_) selection
    exact StrictRun.part (l := l) (u := u) (prior ref rfl _ content) slots ks

theorem StrictRun.slice (laws : StateLaws σ)
    {name len ref lo hi : String} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    (taken : ActTaken σ st v a a (.slice name len ref mode lo hi tr e))
    (value : v.own name = some h)
    (prior : ∀ g, contentIn (evalAll σ v st) (st.canon ref) = some g → StrictRun g) :
    StrictRun h := by
  obtain ⟨_, _, sliced, slots⟩ := taken
  unfold sliceAt at sliced
  dsimp only at sliced
  split at sliced
  · next target b es ks _ run =>
    obtain ⟨tc, cells, run⟩ := Option.bind_eq_some_iff.1 run
    simp only [Bool.and_eq_true] at sliced
    have eq := Option.some.inj (value.symm.trans (sameHeld_eq sliced.1.2))
    subst h
    obtain ⟨b', es', ks', l, u, same, _, _, _, _, source⟩ := runPartOf_parts laws cells run
    obtain ⟨baseEq, slotsEq, keysEq⟩ := Held.range.inj same
    subst b'
    subst es'
    subst ks'
    rcases source with ⟨parentBase, whole, content, rfl, _, sublist⟩ | ⟨content, _⟩
    · exact StrictRun.part (l := l) (u := u) (prior _ content) sublist ks
    · have physical := (slots (by
        intro r ps keys bad
        rw [content] at bad
        cases bad)).1
      rw [value] at physical
      exact StrictRun.slots physical
  · cases sliced

def RunOrigins (st : State σ) (v : SValuation) (a : ArrivalAt σ) (root : String)
    (h : Held) (ty : σ.Ty) : Prop :=
  ∃ ver base, st.rootVer root = some ver ∧ st.tyOf ver = some base ∧
    ∀ x ∈ h.typedPlaces ty, ∃ u ∈ rootSpots σ st v a root, LedFrom σ a.store u.1 u.2 x.1 x.2

/-- A binding of the selected root itself. -/
theorem RunOrigins.ordinary {ver : String} {p : Place} {keys : List Place}
    (own : st.formal? root = none) (place : a.place root = some p)
    (current : st.rootVer root = some ver) (type : st.tyOf ver = some ty) :
    RunOrigins st v a root (.ref p keys) ty := by
  refine ⟨ver, ty, current, type, ?_⟩
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  unfold rootSpots
  refine ⟨(p, ty), List.mem_append_left _ ?_, ledFrom_self _ _ _⟩
  simp [own, place, current, type]

/-- A binding that still holds the reference. Knowledge of its target
and validity of the binding are checked independently. -/
theorem RunOrigins.binding {r ver version : String} {base tr : σ.Ty} {p : Place} {t : RefTarget}
    (current : st.rootVer t.root = some version) (type : st.tyOf version = some base)
    (binding : st.rootVer r = some ver) (place : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    (known : st.placesKnown ver = true) (content : contentIn (evalAll σ v st) ver = some h)
    (typed : st.tyOf ver = some tr) (refers : σ.referent tr = some ty)
    (one : (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) = [t]) :
    RunOrigins st v a t.root h ty := by
  refine ⟨version, base, current, type, ?_⟩
  intro x mem
  refine ⟨x, ?_, ledFrom_self _ _ _⟩
  unfold rootSpots
  apply List.mem_append_right
  refine List.mem_flatMap.2 ⟨(r, ver), StateProof.mem_of_lookup _ binding, ?_⟩
  simp [content, typed, refers, one, place, valid, known, mem]

theorem RunOrigins.later {T : State σ} {w : SValuation} (from_ : RunOrigins st v a root h ty)
    (after : Later st T v w) : RunOrigins T w a root h ty := by
  obtain ⟨ver, base, current, type, paths⟩ := from_
  refine ⟨ver, base, by rw [after.quiet.rootVer, current], (after.type (after.version current)).trans type, ?_⟩
  rw [rootSpots_later after]
  exact paths

theorem RunOrigins.project (laws : StateLaws σ) {p q : Place} {ks keys : List Place}
    {idx : String → Option Int} {path : SPath} {base : σ.Ty}
    (from_ : RunOrigins st v a root (.ref p ks) base)
    (selected : selectedPlace σ a.store idx base (.ref p ks) path = some q)
    (typed : pathTy σ base path = some ty) : RunOrigins st v a root (.ref q keys) ty := by
  obtain ⟨ver, start, current, type, paths⟩ := from_
  obtain ⟨u, mem, leads⟩ := paths (p, base) List.mem_cons_self
  refine ⟨ver, start, current, type, ?_⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨u, mem, ledFrom_trans leads (ledFrom_walk selected typed laws)⟩

theorem RunOrigins.slots {base tr : σ.Ty} {b : RunBase} {es keys ks : List Place}
    (from_ : RunOrigins st v a root (.ref b.toPlace keys) base)
    (refers : σ.referent tr = some ty)
    (taken : TakesSlots σ (some base) (some tr) (some (.range b es ks))) :
    RunOrigins st v a root (.range b es ks) ty := by
  obtain ⟨_, el, _, _, _, eq, elem, result, held, slots⟩ := taken
  cases eq
  cases held
  simp only [Option.bind_some, refers] at result
  obtain ⟨ver, start, current, type, paths⟩ := from_
  obtain ⟨u, mem, leads⟩ := paths (b.toPlace, base) List.mem_cons_self
  refine ⟨ver, start, current, type, ?_⟩
  intro x hx
  rw [Held.typedPlaces, result] at hx
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨k, rfl⟩ := slots p hp
  refine ⟨u, mem, ledFrom_trans leads ?_⟩
  refine ⟨σ.toRelSetting.slotPath base k, rfl, ?_⟩
  simpa only [List.append_nil] using
    (TypeLeads.cons (σ := σ) (tags := tagsAt a.store b.toPlace) (ty := base)
      (σ.toRelSetting.slotPath base k) [] el el (.slot k el elem) (.nil _ _))

theorem RunOrigins.part {sub : Option Subscript} {b : RunBase} {es keys : List Place} {z u : Int}
    (from_ : RunOrigins st v a root (.range b es keys) ty)
    (made : RunMade sub a.store z u (.range b es keys) h) :
    h = .range (b.advance z.toNat) ((es.drop z.toNat).take (u.toNat - z.toNat)) keys ∧ RunOrigins st v a root h ty := by
  obtain ⟨_, rfl⟩ := made_part made
  obtain ⟨ver, start, current, type, paths⟩ := from_
  refine ⟨rfl, ver, start, current, type, ?_⟩
  intro x hx
  apply paths
  have sublist : ((es.drop z.toNat).take (u.toNat - z.toNat)).Sublist es :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  rw [Held.typedPlaces] at hx ⊢
  obtain ⟨el, he, hy⟩ := List.mem_flatMap.1 hx
  exact List.mem_flatMap.2 ⟨el, he, (sublist.map _).subset hy⟩

/-- Both interval producers describe the retained slots by a list
equation. Lift it with the advanced base and original selectors, even for an empty list. -/
theorem RunOrigins.subrange {b : RunBase} {whole es ks : List Place} {l u : Int}
    (from_ : RunOrigins st v a root (.range b whole ks) ty)
    (bound : u ≤ Int.ofNat whole.length)
    (slots : es = (whole.drop l.toNat).take (u.toNat - l.toNat)) :
    RunOrigins st v a root (.range (b.advance l.toNat) es ks) ty := by
  change u ≤ (whole.length : Int) at bound
  have made : RunMade none a.store l u (.range b whole ks) (.range (b.advance l.toNat) es ks) :=
    ⟨by omega, congrArg (fun xs => Held.range (b.advance l.toNat) xs ks) slots⟩
  exact (from_.part made).2

/-- Input and output of a single interval producer at the cut. -/
def IntervalInput (st : State σ) (act : Act σ) (a c : ArrivalAt σ) (inputs : SValuation → Prop)
    (w : SValuation) (name : String) (h : Held) : Prop :=
    c = a ∧ ∃ v, ∃ batch : List (String × Option Held), inputs v ∧ CoversUnder σ st a v ∧
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧
      ActTaken σ st (v.supply batch) a a act ∧ Later st (st.perform act) (v.supply batch) w ∧
      (v.supply batch).own name = some h

/-- Recover the supplied valuation of the producer from the output
constraint. The output need only agree on values, not on its own
assignment to the freshly allocated name. -/
private theorem supplied_interval (laws : StateLaws σ) (wf : st.WellFormed = true)
    {act : Act σ} {name : String} {tr : σ.Ty} {ts : List RefTarget}
    {c : ArrivalAt σ} {inputs : SValuation → Prop} {w : SValuation}
    (formed : act.formedIn st = true) (quiet : act.quiet = true) (named : naming act = true)
    (source : KnownReferents.FixedSource (st.perform act) name tr ts)
    (runs : ∀ t ∈ ts, t.capture.isRun = true)
    (made : FromAct st act a c inputs w) (covered : CoversUnder σ (st.perform act) c w)
    (content : contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some h) :
    IntervalInput st act a c inputs w name h := by
  obtain ⟨v, batch, admitted, before, fresh, taken, output⟩ := made
  have same := HeldReferences.quiet_same quiet taken
  subst c
  have supplied := coversUnder_supply batch fresh before
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) act formed quiet
  have wf' := wellFormed_iff.2 well
  refine ⟨rfl, v, batch, admitted, before, fresh, taken, ⟨wf, wf', q, ?_, output.1,
    covered.1.trans supplied.1.symm, covered.2.1.trans supplied.2.1.symm⟩, ?_⟩
  · intro y known
    unfold State.canon
    rw [FormsProof.act_names laws wf formed named known]
  · have val : (st.perform act).isVal name = true := isVal_iff.2 ⟨_, _, source.node, rfl⟩
    rw [source.canon, ← output.2 name val] at content
    have result := val_content wf' (node?_mem source.node).1 rfl content
    unfold nodeContent at result
    dsimp only at result
    split at result
    · next t found =>
      have run := runs t (List.mem_of_find?_eq_some found)
      unfold RefTarget.given at result
      rw [ite_eq_left run] at result
      split at result
      · next b es ks own =>
        split at result
        · exact own.trans result
        · cases result
      · cases result
    · cases result

theorem IntervalInput.formRange (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name len lo hi : String} {path : SPath} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    {parent : Option String} {c : ArrivalAt σ} {inputs : SValuation → Prop} {w : SValuation}
    (formed : (Act.formRange name len root path tr (.interval mode lo hi parent) e).formedIn st = true)
    (made : FromAct st (.formRange name len root path tr (.interval mode lo hi parent) e) a c inputs w)
    (covered : CoversUnder σ (st.perform (.formRange name len root path tr (.interval mode lo hi parent) e)) c w)
    (content : let T := st.perform (.formRange name len root path tr (.interval mode lo hi parent) e);
               contentIn (evalAll σ w T) (T.canon name) = some h) :
    IntervalInput st (.formRange name len root path tr (.interval mode lo hi parent) e) a c inputs w name h := by
  obtain ⟨_, _, source⟩ := KnownReferents.FixedSource.interval formed
  refine supplied_interval laws wf formed rfl rfl source ?_ made covered content
  intro t mem
  rw [List.mem_singleton.1 mem]
  rfl

theorem IntervalInput.slice (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name len ref lo hi : String} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    {c : ArrivalAt σ} {inputs : SValuation → Prop} {w : SValuation}
    (formed : (Act.slice name len ref mode lo hi tr e).formedIn st = true)
    (made : FromAct st (.slice name len ref mode lo hi tr e) a c inputs w)
    (covered : CoversUnder σ (st.perform (.slice name len ref mode lo hi tr e)) c w)
    (content : let T := st.perform (.slice name len ref mode lo hi tr e);
               contentIn (evalAll σ w T) (T.canon name) = some h) :
    IntervalInput st (.slice name len ref mode lo hi tr e) a c inputs w name h := by
  refine supplied_interval laws wf formed rfl rfl (KnownReferents.FixedSource.slice formed) ?_ made covered content
  intro t mem
  obtain ⟨parent, _, part⟩ := List.mem_filterMap.1 mem
  unfold State.sliceTarget at part
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 part
  rfl

theorem produced_targets {T : State σ} {name : String} {ts : List RefTarget} {tr : σ.Ty}
    (well : T.WellFormed = true) (node : T.node? name = some ⟨name, .val (.ref ts), tr⟩) :
    T.targetsOf T.nodes.length name = ts := by
  have mem := (node?_mem node).1
  have self : T.canon name = name := canon_of_has well (has_of_mem mem)
  cases list : T.nodes with
  | nil => rw [list] at mem; cases mem
  | cons n rest =>
    change T.targetsVia (fun _ => true) (rest.length + 1) name = _
    rw [State.targetsVia, self, node]
    rfl

/-- The retained parameter version names the entry target. The
validity guard comes from reading the source of this formation. -/
theorem RunOrigins.formal (laws : StateLaws σ) (entry : HasEntry st)
    (cover : CoversUnder σ st a v) {ver : String} {d : FormalReads}
    (current : st.rootVer root = some ver) (type : st.tyOf ver = some ty)
    (formal : st.formal? root = some d) (rooted : st.formalsRooted = true)
    (kept : st.passedKept root = true) (src : rootSource st a root = some h) :
    RunOrigins st v a root h ty := by
  unfold State.passedKept at kept
  rw [formal] at kept
  have bound : st.rootVer d.parameter = some (entryVerName d.parameter) := beq_iff_eq.1 kept
  unfold rootSource at src
  rw [formal] at src
  dsimp only at src
  obtain ⟨p, place, src⟩ := Option.bind_eq_some_iff.1 src
  obtain ⟨_, guardOk, saved⟩ := Option.bind_eq_some_iff.1 src
  have live : σ.refValid a.history p.root = true := of_guard_some guardOk
  have capture := (capture_held cover rooted (mem_of_lookup _ current) formal).trans saved
  obtain ⟨_, _, _, _, recorded, value, _⟩ := formal_captured cover (mem_of_lookup _ current) formal
  cases recorded.symm.trans capture
  obtain ⟨wf, sig, hf, nodes, known⟩ := entry
  obtain ⟨places, refers⟩ := capture_types_of_entry laws hf wf cover nodes known root ver d ty current formal type
  obtain ⟨x, tr, hp, rfl, rfl⟩ := entry_observed_of_mem hf (known _ (known_of_formal formal))
  obtain ⟨_, ref⟩ := Option.isSome_iff_exists.1 (show (σ.referent tr).isSome = true from
    ((params_apart hf).2.2 _ hp).2)
  have param : (⟨entryVerName x, .ver (.value ("&" ++ x)), tr⟩ : SNode σ) ∈ st.nodes :=
    nodes _ (entryRoots_node_of hf hp (by simp [paramNodes, ref]))
  have node : (⟨"&" ++ x, .val (.ref [paramTarget σ sig x]), tr⟩ : SNode σ) ∈ st.nodes :=
    nodes _ (entryRoots_node_of hf hp (by simp [paramNodes, ref, paramRef, paramTarget]))
  have nodup := (wellFormed_iff.1 wf).nodup
  have typed : st.tyOf (entryVerName x) = some tr := tyOf_of_mem nodup param
  change (st.tyOf (entryVerName x)).bind σ.referent = some ty at refers
  rw [typed] at refers
  refine RunOrigins.binding (t := paramTarget σ sig x) current type bound place live places value typed refers ?_
  change (st.targetsOf st.nodes.length (entryVerName x)).filter _ = _
  rw [(passes_on wf param (.inr (.inl rfl))).1, produced_targets wf (node?_of_mem nodup node)]
  rfl

/-- A path starting in a range first selects one of its typed
elements. Only the suffix is relative to that element. -/
theorem RunOrigins.select (laws : StateLaws σ) {idx : String → Option Int} {path : SPath}
    {base : σ.Ty} {q : Place} {keys : List Place}
    (origin : RunOrigins st v a root h base)
    (selected : selectedPlace σ a.store idx base h path = some q)
    (typed : pathTy σ base path = some ty) : RunOrigins st v a root (.ref q keys) ty := by
  cases h with
  | owned => cases selected
  | ref => exact origin.project laws selected typed
  | range b es ks =>
    cases path with
    | nil => cases selected
    | cons step rest =>
      cases step with
      | field | payload => cases selected
      | index i =>
        obtain ⟨_, el, e, _, _, elem, atIndex, below⟩ :=
          SavedPaths.selected_element a.store idx base b es ks i rest selected
        rw [pathTy, elem, Option.bind_some] at typed
        rw [← SavedPaths.selected_one a.store idx el e []] at below
        obtain ⟨ver, start, current, type, paths⟩ := origin
        have member : (e, el) ∈ (Held.range b es ks).typedPlaces (σ := σ) base := by
          simp only [Held.typedPlaces, elem, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact List.mem_map.2 ⟨e, List.mem_of_getElem? atIndex, rfl⟩
        obtain ⟨u, mem, led⟩ := paths _ member
        refine ⟨ver, start, current, type, ?_⟩
        intro x hx
        obtain rfl := List.mem_singleton.1 hx
        exact ⟨u, mem, ledFrom_trans led (ledFrom_walk below typed laws)⟩

theorem RunOrigins.root_target {name len : String} {tr : σ.Ty} {e : Term} {path : SPath} {sel : Capture}
    (formed : (Act.formRange name len root path tr sel e).formedIn st = true)
    {w : SValuation} (after : Later st (st.perform (.formRange name len root path tr sel e)) v w)
    (from_ : RunOrigins st v a root h ty) :
    let T := st.perform (.formRange name len root path tr sel e)
    ∃ t, (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t] ∧
      t.root = root ∧ t.path = path.canonical st.canon ∧ T.rootVer t.root = some t.ver ∧
      RunOrigins T w a t.root h ty := by
  obtain ⟨ver, _, current, _⟩ := id from_
  let t : RefTarget := ⟨[], root, ver, path.canonical st.canon, sel.canonical st.canon,
    st.projectionOf root, none, false, false, (st.formal? root).isNone⟩
  obtain ⟨v0, version, source⟩ := KnownReferents.FixedSource.interval formed
  have equal := Option.some.inj (version.symm.trans current)
  subst v0
  have node : (st.perform (.formRange name len root path tr sel e)).node? name =
      some ⟨name, .val (.ref [t]), tr⟩ := source.node
  refine ⟨t, ?_, rfl, rfl, ?_, from_.later after⟩
  · rw [produced_targets after.after node]
    rfl
  · exact (after.quiet.rootVer root).trans current

/-- Reconstruct a storage interval from the taking of its
producer. The capture, rather than the first element, identifies the
physical base. This works also when the slot list is empty. -/
theorem RunOrigins.direct_taken (laws : StateLaws σ)
    {name len lo hi : String} {path : SPath} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    {w : SValuation}
    (entry : HasEntry st)
    (formed : (Act.formRange name len root path tr (.interval mode lo hi none) e).formedIn st = true)
    {c : ArrivalAt σ} {inputs : SValuation → Prop}
    (made : FromAct st (.formRange name len root path tr (.interval mode lo hi none) e) a c inputs w)
    (covered : CoversUnder σ (st.perform (.formRange name len root path tr (.interval mode lo hi none) e)) c w)
    (content : let T := st.perform (.formRange name len root path tr (.interval mode lo hi none) e);
               contentIn (evalAll σ w T) (T.canon name) = some h)
    (refers : σ.referent tr = some ty) :
    let T := st.perform (.formRange name len root path tr (.interval mode lo hi none) e)
    ∃ t, (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t] ∧
      t.root = root ∧ t.path = path.canonical st.canon ∧ T.rootVer t.root = some t.ver ∧
      RunOrigins T w c t.root h ty := by
  obtain ⟨sameArrival, v, batch, _, before, fresh, taken, after, value⟩ :=
    IntervalInput.formRange laws entry.1 formed made covered content
  subst c
  obtain ⟨_, _, range, slots, _⟩ := taken
  obtain ⟨slots, _, _⟩ := slots (fun _ _ _ _ impossible => by cases impossible)
  rw [value] at slots
  obtain ⟨base, _, b, es, ks, type, _, _, shape, _⟩ := id slots
  have held : h = .range b es ks := Option.some.inj shape
  subst h
  rw [type] at slots
  obtain ⟨ver, start, current, typed, walk⟩ := versionType_spec type
  obtain ⟨_, ver', _, p, source, q, result, _, current', _, place, src, found, _, val,
    _, _, _, _, capture⟩ := rangeAt_parts range
  have same : ver' = ver := Option.some.inj (current'.symm.trans current)
  subst ver'
  have resultEq := Option.some.inj (val.symm.trans value)
  subst result
  simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at capture
  have baseEq : q = b.toPlace := capture.1.1.1.2
  subst q
  have cover := coversUnder_supply batch fresh before
  have initial : RunOrigins st (v.supply batch) a root source start ∧
      (path = [] → ∃ keys, source = .ref p keys) := by
    cases kind : st.formal? root with
    | none =>
      obtain rfl : Held.ref p = source := Option.some.inj (by simpa only [rootSource, kind, place, Option.map_some] using src)
      exact ⟨RunOrigins.ordinary kind place current typed, fun _ => ⟨[], rfl⟩⟩
    | some d =>
      have checks := formed
      simp only [Act.formedIn, Bool.and_eq_true] at checks
      have cond : ((st.formal? root).isNone || st.formalsRooted &&
          ((st.projectionOf root).isNone || !path.isEmpty)) = true := checks.2.2
      simp only [kind, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at cond
      refine ⟨RunOrigins.formal laws entry cover current typed kind cond.1 checks.2.1 src, ?_⟩
      intro empty
      have mode : d.mode = none := by
        have test := cond.2
        rw [projection_of_formal kind, empty] at test
        cases eq : d.mode with
        | none => rfl
        | some m => simp [eq] at test
      obtain ⟨q, held, _, loc, contentAt, _, captured⟩ := formal_captured cover (mem_of_lookup _ current) kind
      have locEq := Option.some.inj (loc.symm.trans place)
      subst q
      have cap := (capture_held cover cond.1 (mem_of_lookup _ current) kind).symm.trans contentAt
      unfold rootSource at src
      rw [kind] at src
      dsimp only at src
      obtain ⟨_, _, src⟩ := Option.bind_eq_some_iff.1 src
      obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.1 src
      have eq := Option.some.inj (saved.symm.trans cap)
      subst source
      rw [mode] at captured
      cases held with
      | owned => cases captured
      | range => simp [captureTyped] at captured
      | ref r keys =>
        simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
        obtain rfl := captured.1.2
        exact ⟨keys, rfl⟩
  have selected : selectedPlace σ a.store (contentIndex (evalAll σ (v.supply batch) st)) start source
      (path.canonical st.canon) = some b.toPlace := by
    unfold runBase at found
    cases hp : path.canonical st.canon with
    | nil =>
      obtain ⟨keys, eq⟩ := initial.2 (StateProof.canonical_nil hp)
      rw [eq]
      simpa [hp, selectedPlace] using found
    | cons x xs => simpa [hp, typed] using found
  have pathType : pathTy σ start (path.canonical st.canon) = some base := by
    rw [ValueActs.pathTy_canonical]
    exact walk
  have storage := initial.1.select laws (keys := []) selected pathType
  exact RunOrigins.root_target formed after (storage.slots refers slots)

/-- A parented interval takes its selectors from the earlier range,
even if the root itself has different selectors. -/
theorem RunOrigins.parent_taken (laws : StateLaws σ)
    {name len lo hi ref : String} {path : SPath} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    {w : SValuation}
    (formed : (Act.formRange name len root path tr (.interval mode lo hi (some ref)) e).formedIn st = true)
    (taken : ActTaken σ st v a a (.formRange name len root path tr (.interval mode lo hi (some ref)) e))
    (after : Later st (st.perform (.formRange name len root path tr (.interval mode lo hi (some ref)) e)) v w)
    (value : v.own name = some h)
    (parent : ∀ b es ks, contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks) →
      RunOrigins st v a root (.range b es ks) ty) :
    let T := st.perform (.formRange name len root path tr (.interval mode lo hi (some ref)) e)
    ∃ t, (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t] ∧
      t.root = root ∧ t.path = path.canonical st.canon ∧ T.rootVer t.root = some t.ver ∧
      RunOrigins T w a t.root h ty := by
  refine RunOrigins.root_target formed after ?_
  obtain ⟨_, _, range, _⟩ := taken
  obtain ⟨_, _, _, _, _, _, result, cells, _, _, _, _, _, selection, val, _⟩ := rangeAt_parts range
  have eq := Option.some.inj (val.symm.trans value)
  subst result
  obtain ⟨b, es, ks, rfl, parentBase, whole, keys, l, u, content, rfl, _, _, _, _, bound, slots⟩ :=
    selectionAt_run (memo := evalAll σ v st) laws cells (fun none_ => by cases none_) selection
  have same : ks = keys := by
    simp only [Capture.canonical, Option.map_some, selectionAt, content] at selection
    split at selection
    · exact (Held.range.inj (Option.some.inj selection)).2.2.symm
    · cases selection
  subst ks
  exact (parent parentBase whole keys content).subrange (l := l) bound slots

/-- A singleton result reflects a singleton input only when projection
keeps every target. Two parents mapping to the same target still count twice. -/
private theorem singleton_parent {ts : List RefTarget} {f : RefTarget → Option RefTarget} {t : RefTarget}
    (total : ∀ x ∈ ts, ∃ y, f x = some y ∧ y.root = x.root)
    (one : ts.filterMap f = [t]) : ∃ x, ts = [x] ∧ f x = some t ∧ t.root = x.root := by
  cases ts with
  | nil => cases one
  | cons x xs =>
    obtain ⟨y, eq, root⟩ := total x List.mem_cons_self
    rw [List.filterMap_cons_some eq] at one
    obtain ⟨rfl, empty⟩ := List.cons.inj one
    cases xs with
    | nil => exact ⟨x, rfl, eq, root⟩
    | cons z zs =>
      obtain ⟨_, kept, _⟩ := total z (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [List.filterMap_cons_some kept] at empty
      cases empty

/-- Recover the selected parent at the earlier valuation from the
unique selection at the producing cut. -/
theorem RunOrigins.slice_parent {name len ref lo hi : String} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    {w : SValuation} {t : RefTarget}
    (formed : (Act.slice name len ref mode lo hi tr e).formedIn st = true)
    (after : Later st (st.perform (.slice name len ref mode lo hi tr e)) v w)
    (one : let T := st.perform (.slice name len ref mode lo hi tr e);
      (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t]) :
    ∃ parent, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [parent] ∧
      t.root = parent.root ∧ t.path = parent.path := by
  let T := st.perform (.slice name len ref mode lo hi tr e)
  let f := st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi)
  let ts := st.targetsOf st.nodes.length ref
  let g := RefTarget.selected w (evalAll σ w T)
  have total := (KnownReferents.slice_roots formed).total
  have targets := produced_targets after.after (KnownReferents.FixedSource.slice formed).node
  have same : ∀ x ∈ ts, ∀ y, f x = some y → g y = g x := by
    intro x _ y eq
    unfold f State.sliceTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    rfl
  change (T.targetsOf T.nodes.length name).filter g = [t] at one
  rw [targets, filter_changed same] at one
  obtain ⟨parent, selected, part, root⟩ := singleton_parent
    (ts := ts.filter g) (f := f) (fun x mem => total x (List.mem_filter.1 mem).1) one
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have has_ : st.has (st.canon ref) = true := has_of_isVal formed.1.1.1.1.1.2
  obtain ⟨_, type⟩ := tyOf_of_has has_
  have known : Known st ref := RootTypes.known_of_ty (st := st) (x := ref) type
  have kept := filter_later after known has_
  rw [targets_later after known has_] at kept
  refine ⟨parent, kept.symm.trans selected, root, ?_⟩
  unfold f State.sliceTarget at part
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 part
  rfl

/-- Selection after a slice retains the chosen parent's root even
when the parent has several possible targets. The current version is
read at this cut, independently of the parent's earlier version. -/
theorem RunOrigins.slice_target {name len ref lo hi : String} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    (formed : (Act.slice name len ref mode lo hi tr e).formedIn st = true)
    {w : SValuation} (after : Later st (st.perform (.slice name len ref mode lo hi tr e)) v w)
    {parent : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [parent])
    (from_ : RunOrigins st v a parent.root h ty) :
    let T := st.perform (.slice name len ref mode lo hi tr e)
    ∃ t, (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t] ∧
      t.root = parent.root ∧ t.path = parent.path ∧ T.rootVer t.root = some t.ver ∧ RunOrigins T w a t.root h ty := by
  let T := st.perform (.slice name len ref mode lo hi tr e)
  let f := st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi)
  let ts := st.targetsOf st.nodes.length ref
  have targets := produced_targets after.after (KnownReferents.FixedSource.slice formed).node
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨_, read⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have has_ : st.has (st.canon ref) = true := has_of_isVal read
  obtain ⟨_, type⟩ := tyOf_of_has has_
  have known : Known st ref := RootTypes.known_of_ty (st := st) (x := ref) type
  have kept := filter_later after known has_
  rw [targets_later after known has_, one] at kept
  let g := RefTarget.selected w (evalAll σ w T)
  have selected : ts.filter g = [parent] := kept
  have same : ∀ x ∈ ts, ∀ y, f x = some y → g y = g x := by
    intro x _ y eq
    unfold f State.sliceTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    rfl
  obtain ⟨ver, _, current, _⟩ := id from_
  let t : RefTarget := { parent with
    ver
    capture := Capture.interval mode (st.canon lo) (st.canon hi) (some (st.canon ref))
    projection := st.projectionOf parent.root }
  have part : f parent = some t := by
    unfold f State.sliceTarget
    rw [current]
    rfl
  refine ⟨t, ?_, rfl, rfl, ?_, from_.later after⟩
  · change (T.targetsOf T.nodes.length name).filter g = [t]
    rw [targets, filter_changed same, selected, List.filterMap_cons_some part]
    rfl
  · exact (after.quiet.rootVer parent.root).trans current

/-- Only the earlier operand needs an origin. The taken slice gives
the ordered sublist of a range, or the physical slots of storage. -/
theorem RunOrigins.slice_taken (laws : StateLaws σ)
    {name len ref lo hi : String} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    {w : SValuation} {parent : RefTarget}
    (formed : (Act.slice name len ref mode lo hi tr e).formedIn st = true)
    (taken : ActTaken σ st v a a (.slice name len ref mode lo hi tr e))
    (after : Later st (st.perform (.slice name len ref mode lo hi tr e)) v w)
    (value : v.own name = some h) (refers : σ.referent tr = some ty)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [parent])
    (range : ∀ b es ks, contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks) →
      RunOrigins st v a parent.root (.range b es ks) ty)
    (storage : ∀ p ks base, contentIn (evalAll σ v st) (st.canon ref) = some (.ref p ks) →
      (st.tyOf (st.canon ref)).bind σ.referent = some base →
      RunOrigins st v a parent.root (.ref p ks) base) :
    let T := st.perform (.slice name len ref mode lo hi tr e)
    ∃ t, (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t] ∧
      t.root = parent.root ∧ t.path = parent.path ∧ T.rootVer t.root = some t.ver ∧ RunOrigins T w a t.root h ty := by
  refine RunOrigins.slice_target formed after one ?_
  obtain ⟨_, _, sliced, slots⟩ := taken
  unfold sliceAt at sliced
  dsimp only at sliced
  split at sliced
  · next target b es ks _ run =>
    obtain ⟨tc, cells, run⟩ := Option.bind_eq_some_iff.1 run
    simp only [Bool.and_eq_true] at sliced
    have eq := Option.some.inj (value.symm.trans (sameHeld_eq sliced.1.2))
    subst h
    obtain ⟨b', es', ks', l, u, same, _, _, _, _, source⟩ := runPartOf_parts laws cells run
    obtain ⟨baseEq, slotsEq, keysEq⟩ := Held.range.inj same
    subst b'
    subst es'
    subst ks'
    rcases source with ⟨parentBase, whole, content, rfl, bound, sublist⟩ | ⟨content, _⟩
    · exact (range parentBase whole ks content).subrange (l := l) bound sublist
    · have takenSlots := (slots (by
        intro r ps keys bad
        rw [content] at bad
        cases bad)).1
      rw [value] at takenSlots
      obtain ⟨base, _, _, _, _, type, _⟩ := id takenSlots
      rw [type] at takenSlots
      exact (storage _ _ _ content type).slots refers takenSlots
  · cases sliced

/-- Use the unique target requested at the cut, without choosing a
different holder root for each element. -/
theorem RunOrigins.at_selected {ref : String} {made t : RefTarget}
    (selected : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [made])
    (from_ : RunOrigins st v a made.root h ty)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) :
    ∀ x ∈ h.typedPlaces ty, ∃ ver base, st.rootVer t.root = some ver ∧ st.tyOf ver = some base ∧
      ∃ u ∈ rootSpots σ st v a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2 := by
  obtain rfl := (List.cons.inj (selected.symm.trans one)).1
  obtain ⟨ver, base, current, type, paths⟩ := from_
  exact fun x mem => ⟨ver, base, current, type, paths x mem⟩

end Kernel.DescribeProof
