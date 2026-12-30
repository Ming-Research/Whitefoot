import Whitefoot.DescribeProof.Expressions.RunTaken
import Whitefoot.DescribeProof.HeldReferences.Given
import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# Paths to the elements of a newly formed interval (#2272)

Fix the selected root before considering individual slots. A storage
interval extends a path by one slot. A subrange keeps its parent's
base, selectors and the paths of just the elements retained.
-/

namespace Kernel.DescribeProof

open FormsProof HeldReferences StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {root : String} {ty : σ.Ty} {h : Held}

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
    h = .range b ((es.drop z.toNat).take (u.toNat - z.toNat)) keys ∧ RunOrigins st v a root h ty := by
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

private theorem produced_targets {T : State σ} {name : String} {ts : List RefTarget} {tr : σ.Ty}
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
    st.projectionOf root, none, false, false⟩
  have node : (st.perform (.formRange name len root path tr sel e)).node? name =
      some ⟨name, .val (.ref [t]), tr⟩ := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    show (st.formRange name len root path tr sel (st.canonTerm e)).node? name = _
    unfold State.formRange
    rw [current]
    exact RootTypes.node_formed (fresh_name formed.1.1.1.1.1.1)
      (bne_iff_ne.1 formed.1.1.1.1.2) _ _ _ _ _ _ _ _
  refine ⟨t, ?_, rfl, rfl, ?_, from_.later after⟩
  · rw [produced_targets after.after node]
    rfl
  · exact (after.quiet.rootVer root).trans current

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
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, read⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have node : T.node? name = some ⟨name, .val (.ref (ts.filterMap f)), tr⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  have targets := produced_targets after.after node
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
  let t := { parent with ver, capture := Capture.interval mode (st.canon lo) (st.canon hi) (some (st.canon ref)),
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
