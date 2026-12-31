module

public import Whitefoot.DescribeProof.Expressions.Entries
public import Whitefoot.DescribeProof.Expressions.StaysFound

/-!
# References formed at a place a walk has found (part L8, #2181)

A borrow of a place forms a reference to it, below a root the code knows or below what
another reference refers to. Its value is computed from the state's own path, in the
version of the root the path is read in. Where that path leads to the place the row
found, the value refers to the place.

- `form_taken`: a reference formed below a root.
- `refPart_taken`: one formed below what a reference refers to.
- `number_form`: one to the length of selected entries, formed below the selection.

What such a reference refers to is a place, whose value the store may hold or not. The
path of a root with no step leads to the root's own place whatever is there, and the
value formed there still reads the version, so there its content is asked for.

Each also says the key sets the reference carries, and that the act is taken exactly
where they are those [REF-2] gives: those its root's paths are selected through
(`rootKeys`), or those of the reference it is formed through.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-! ## The content of a reference value -/

/-- An act that adds one reference value is taken where the value's definition gives it
a content in the state before, and its name then has that content and stands for it. -/
theorem reference_added (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {v : SValuation}
    {act : Act σ} {name : String} {sv : SVal} {ty rty : σ.Ty} (performs : st.perform act = st.addValue name sv ty)
    (formed : act.formedIn st = true) (fresh : st.fresh name = true) (refers : σ.referent ty = some rty) {h : Held}
    (reference : ∀ w, h ≠ .owned w)
    (gives : nodeContent σ v (evalAll σ v st) st.tyOf ⟨name, .val sv, ty⟩ = some h) :
    NewNodesTaken σ st v act ∧
      contentIn (evalAll σ v (st.perform act)) ((st.perform act).canon name) = some h ∧
      contentIn (evalAll σ v (st.perform act)) name = some h ∧
      (st.perform act).isVal ((st.perform act).canon name) = true := by
  have next : (st.perform act).WellFormed = true :=
    wellFormed_iff.2 (perform_addsWF laws (wellFormed_iff.1 well) _ formed).2
  have new := (fresh_parts fresh).1
  have self : (st.addValue name sv ty).canon name = name := addValue_canon_self (fresh_alias fresh) sv ty
  have nodes := addValue_new_nodes st name sv ty new
  have inRange : inTypeRange σ h ty = true := by
    unfold inTypeRange
    rw [(laws.referent_plain ty rty refers).1, (laws.referent_plain ty rty refers).2]
  have typed : typedHeld σ h ty = true := by
    unfold typedHeld
    rw [inRange, Bool.true_and]
    cases h with
    | owned w => exact absurd rfl (reference w)
    | _ =>
      show (σ.referent ty).isSome = true
      rw [refers]
      rfl
  rw [performs] at next ⊢
  have older : ∀ y ∈ (⟨name, .val sv, ty⟩ : SNode σ).reads, st.has y = true := by
    intro y inside
    have order := (wf_parts next).2.1
    rw [nodes] at order
    obtain ⟨m, mem, same⟩ := (readsOlder_cons order).1 y inside
    exact has_iff.2 ⟨m, mem, same⟩
  have sub : ∀ n ∈ st.nodes, n ∈ (st.addValue name sv ty).nodes := (addValue_keeps st name sv ty).1
  have mem : (⟨name, .val sv, ty⟩ : SNode σ) ∈ (st.addValue name sv ty).nodes := by
    rw [nodes]
    exact List.mem_cons_self
  have content : contentIn (evalAll σ v (st.addValue name sv ty)) name = some h := by
    have at_ := node_content next v mem
    rw [evalNode_val rfl, nodeContent_congr v _ (fun y inside => content_cases v well next sub (.inl (older y inside)))
      (fun y inside => tyOf_cases well next sub (.inl (older y inside))), gives] at at_
    exact at_.trans (filter_some_of inRange)
  refine ⟨fun n inside unseen => ?_, by rw [self]; exact content, content,
    by rw [self]; exact isVal_of_node (wf_parts next).1 mem rfl⟩
  rw [performs, nodes] at inside
  rcases List.mem_cons.1 inside with rfl | old
  · rw [performs]
    refine ⟨by rw [content]; rfl, fun h' eq => ?_⟩
    rw [content] at eq
    cases eq
    exact typed
  · rw [has_of_mem old] at unseen
    cases unseen

/-- The version a root has is a node with a type. -/
theorem version_typed {st : State σ} (well : st.WellFormed = true) {root ver : String}
    (at_ : st.rootVer root = some ver) : ∃ ty, st.tyOf ver = some ty := by
  have version := root_isVer (wellFormed_iff.1 well) at_
  unfold State.isVer at version
  cases node : st.node? ver with
  | none => rw [node] at version; cases version
  | some n => exact ⟨n.ty, by unfold State.tyOf; rw [node]; rfl⟩

/-- The key sets a reference with a path of its own below a root is given: those of the
capture its root's paths are selected through, or where there is none those its name has
as input. -/
def keysHeld (projection : Option String) (memo : List (String × Option Held)) (own : Option Held) : List Place :=
  ((match projection with
    | some ref => contentIn memo ref
    | none => own).map Held.selectors).getD []

theorem keysHeld_eq {projection : Option String} {memo : List (String × Option Held)} {own : Option Held}
    {keys : List Place}
    (read : ∀ ref, projection = some ref → ((contentIn memo ref).map Held.selectors).getD [] = keys)
    (input : (own.map Held.selectors).getD [] = keys) : keysHeld projection memo own = keys := by
  cases projection with
  | none => exact input
  | some ref => exact read ref rfl

/-- A target with a path of its own gives a reference to the place the path leads to. -/
theorem plain_given {st : State σ} (well : st.WellFormed = true) {v : SValuation} {t : RefTarget} {p : Place}
    (plain : t.capture = .plain) (at_ : st.rootVer t.root = some t.ver)
    (recorded : t.projection = st.projectionOf t.root)
    (whole : t.path = [] → st.projectionOf t.root = none →
      ∃ V ty, contentValue (evalAll σ v st) t.ver = some V ∧ st.tyOf t.ver = some ty)
    (place : placeAtPath σ st v t.root t.path = some p) (name : String) :
    t.given σ v (evalAll σ v st) st.tyOf name =
      some (.ref p (keysHeld t.projection (evalAll σ v st) (v.own name))) := by
  have index : intIn (evalAll σ v st) = contentIndex (evalAll σ v st) := funext (intIn_index _)
  unfold RefTarget.given keysHeld
  simp only [plain, Capture.isRun, Capture.mode?, Option.isSome_none, Capture.isSaved, Bool.false_eq_true, ite_false,
    bne_self_eq_false]
  unfold placeAtPath at place
  cases here : v.place t.root with
  | none => rw [here] at place; cases place
  | some p0 =>
    rw [here, at_] at place
    dsimp only at place
    cases projection : st.projectionOf t.root with
    | some ref =>
      rw [recorded, projection]
      rw [projection] at place
      dsimp only at place ⊢
      obtain ⟨r, address, same⟩ := Option.map_eq_some_iff.1 place
      have has_ : st.has ref = true := StateProof.has_of_isVal (projectionOf_isVal (wellFormed_iff.1 well) projection)
      unfold rangeAddress State.rangeSource at address
      simp only [canon_of_has well has_, projection, here, at_, Option.bind_some] at address
      obtain ⟨r', address, kept⟩ := Option.bind_eq_some_iff.1 address
      split at kept
      · cases kept
        rw [address, Option.map_some, same]
      · cases kept
    | none =>
      rw [recorded, projection]
      rw [projection] at place
      dsimp only at place ⊢
      split at place
      · next empty =>
        have empty : t.path = [] := List.isEmpty_iff.1 empty
        obtain ⟨V, ty, value, typed⟩ := whole empty projection
        cases Option.some.inj place
        rw [value, typed, empty]
        dsimp only
        rw [walkPath, Option.map_some, List.append_nil]
      · cases content : contentIn (evalAll σ v st) t.ver with
        | none => rw [content] at place; cases place
        | some h =>
          cases h with
          | owned V =>
            cases typed : st.tyOf t.ver with
            | none => rw [content, typed] at place; cases place
            | some ty =>
              rw [content, typed, index] at place
              dsimp only at place
              obtain ⟨⟨q, el⟩, walk, place⟩ := Option.bind_eq_some_iff.1 place
              dsimp only at place
              split at place
              · have value : contentValue (evalAll σ v st) t.ver = some V := by
                  unfold contentValue
                  rw [content]
                cases Option.some.inj place
                rw [value]
                dsimp only
                rw [walk]
                rfl
              · cases place
          | ref _ _ => rw [content] at place; cases place
          | range _ _ _ => rw [content] at place; cases place

/-- A target below an element of a run gives a reference to the place its path leads to
from the element. -/
theorem element_given {st : State σ} (well : st.WellFormed = true) {v : SValuation} {t : RefTarget} {p : Place}
    {parent : String} {below : SPath} (element : t.capture = .element parent below) (has_ : st.has parent = true)
    (at_ : st.rootVer t.root = some t.ver) (recorded : t.projection = st.projectionOf t.root)
    (place : (rangeAddress σ st v (st.rangeSource t.root parent) below).map Prod.fst = some p) (name : String) :
    t.given σ v (evalAll σ v st) st.tyOf name =
      some (.ref p (((contentIn (evalAll σ v st) parent).map Held.selectors).getD [])) := by
  obtain ⟨r, address, same⟩ := Option.map_eq_some_iff.1 place
  unfold rangeAddress State.rangeSource at address
  simp only [canon_of_has well has_, at_, Option.bind_some] at address
  obtain ⟨r', address, kept⟩ := Option.bind_eq_some_iff.1 address
  split at kept
  · cases kept
    unfold RefTarget.given
    have other : (Capture.element parent below != .plain) = true := by simp
    simp only [element, Capture.isRun, Capture.mode?, Option.isSome_none, Capture.isSaved, Bool.false_eq_true, ite_false,
      other, ite_true, Capture.source, Capture.below, recorded]
    rw [address]
    subst p
    rfl
  · cases kept

/-! ## Below a root -/

/-- A reference formed below a root whose path leads to a place names the place, and the
act is taken exactly where the reference carries the root's key sets. -/
theorem form_taken (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    {name root : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.form name root path ty none : Act σ).formedIn st = true) {p : Place}
    (place : placeUnder σ st v root path = some p) (valid : formalValid st a root = true)
    (alike : leadsAlike σ st v a root path = true)
    (whole : path = [] → st.projectionOf root = none →
      ∃ V, (st.rootVer root).bind (contentValue (evalAll σ v st)) = some V)
    (tags : tagsAlike σ st v a root (some (.ref p [])) = true) (counted : PathCounted σ st v path) :
    (ActTaken σ st v a a (.form name root path ty none) ↔
        keysHeld (st.projectionOf root) (evalAll σ v st) (v.own name) = rootKeys st a root) ∧
      contentIn (evalAll σ v (st.perform (.form name root path ty none)))
          ((st.perform (.form name root path ty none)).canon name) =
        some (.ref p (keysHeld (st.projectionOf root) (evalAll σ v st) (v.own name))) ∧
      (st.perform (.form name root path ty none)).isVal ((st.perform (.form name root path ty none)).canon name) =
        true := by
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨fresh, leads⟩, _⟩ := formed'
  unfold State.referencePath at leads
  rw [Bool.and_eq_true, Option.any_eq_true] at leads
  obtain ⟨_, selected, type, same⟩ := leads
  obtain ⟨rty, refers, _⟩ := (Option.any_eq_true _ _).1 same
  unfold State.versionType at type
  cases at_ : st.rootVer root with
  | none => rw [at_] at type; cases type
  | some ver =>
    rw [at_, Option.bind_some] at type
    obtain ⟨base, typed⟩ := version_typed well at_
    let target : RefTarget :=
      { cond := [], root, ver, path := path.canonical st.canon, projection := st.projectionOf root }
    have performs : st.perform (.form name root path ty none) = st.addValue name (.ref [target]) ty := by
      show st.formRef name root path ty none = _
      unfold State.formRef
      rw [at_]
    have given_ := plain_given (t := target) (p := p) well rfl at_ rfl (fun empty none_ => by
      obtain ⟨V, value⟩ := whole (List.map_eq_nil_iff.1 empty) none_
      rw [at_, Option.bind_some] at value
      exact ⟨V, base, value, typed⟩) place name
    obtain ⟨nodes, content, direct, isVal⟩ := reference_added (v := v)
      (h := .ref p (keysHeld (st.projectionOf root) (evalAll σ v st) (v.own name))) laws well performs formed fresh
      refers
      (fun _ eq => by cases eq) (by
        unfold nodeContent
        dsimp only
        have chosen : target.selected v (evalAll σ v st) = true := rfl
        rw [List.find?_cons_of_pos chosen]
        exact given_)
    have extent : extentAt σ st v a root path ty none = true := by
      simp [extentAt, alike, place]
    refine ⟨⟨fun taken => ?_, fun same => ⟨rfl, nodes, valid, extent, rfl,
      (congrArg (Option.map Held.selectors) direct).trans (congrArg some same), by rw [place]; exact tags, counted⟩⟩,
      content, isVal⟩
    obtain ⟨_, _, _, _, _, keyed, _⟩ := taken
    rw [direct] at keyed
    exact Option.some.inj keyed

/-! ## Below another reference's referent -/

/-- The first target selected of those made of others is made of the one selected. -/
theorem found_part {f : RefTarget → Option RefTarget} {chosen : RefTarget → Bool}
    (keeps : ∀ t u, f t = some u → chosen u = chosen t) {t u : RefTarget} (part : f t = some u) :
    ∀ ts : List RefTarget, ts.filter chosen = [t] → (ts.filterMap f).find? chosen = some u
  | [], one => by cases one
  | x :: ts, one => by
    cases here : chosen x with
    | true =>
      rw [List.filter_cons_of_pos here] at one
      cases (List.cons.inj one).1
      rw [List.filterMap_cons_some part, List.find?_cons_of_pos ((keeps _ _ part).trans here)]
    | false =>
      rw [List.filter_cons_of_neg (by simp [here])] at one
      cases made : f x with
      | none =>
        rw [List.filterMap_cons_none made]
        exact found_part keeps part ts one
      | some y =>
        rw [List.filterMap_cons_some made, List.find?_cons_of_neg (by simp [keeps _ _ made, here])]
        exact found_part keeps part ts one

/-- The target below the element at `path` of the run `ref`, one of whose targets `t` is. -/
def elementPart (st : State σ) (ref : String) (path : SPath) (ver : String) (t : RefTarget) : RefTarget :=
  let entriesLength := (t.entriesLength && path.isEmpty) || t.capture.isRun &&
    ((st.tyOf ref).bind σ.referent).any (fun ty => σ.entriesLength ty path)
  { t with ver, capture := .element ref path, projection := st.projectionOf t.root, entriesLength }

/-- The key sets a reference formed below what `ref` refers to is given, `t` being the
target `ref` has: those of a target with a path of its own (`keysHeld`), those of the run
an element was selected from, and otherwise those of `ref` itself. -/
def partKeys (st : State σ) (memo : List (String × Option Held)) (ref : String) (own : Option Held) (t : RefTarget) :
    List Place :=
  match t.capture with
  | .plain => keysHeld (st.projectionOf t.root) memo own
  | other => ((contentIn memo (other.source ref)).map Held.selectors).getD []

/-- A path without a step, as that of a reference to the length itself, has no subscript. -/
theorem counted_nil {st : State σ} {v : SValuation} : PathCounted σ st v [] := by
  intro x mem
  cases (show x ∈ ([] : List String) from mem)

/-- Nor has the step to a field, as that from a selection to its length. -/
theorem counted_field {st : State σ} {v : SValuation} (n : String) : PathCounted σ st v [.field n] := by
  intro x mem
  cases (show x ∈ ([] : List String) from mem)

private theorem part_given_taken (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} {name ref : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true) {p : Place} {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (place : throughReadPlace σ st v a.store ref t path = some p) (valid : referenceValid st a v ref = true)
    {u : RefTarget} {out : List Place} (made : st.partTarget (st.canon ref) (path.canonical st.canon) t = some u)
    (given_ : u.given σ v (evalAll σ v st) st.tyOf name =
      some (.ref p out))
    {keys : List Place} (held : (contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors = some keys)
    (tags : throughPlace σ st v a.store ref t path = some p → tagsAlike σ st v a t.root (some (.ref p [])) = true)
    (counted : PathCounted σ st v path) :
    (ActTaken σ st v a a (.refPart name ref path ty) ↔
        out = keys) ∧
      contentIn (evalAll σ v (st.perform (.refPart name ref path ty)))
          ((st.perform (.refPart name ref path ty)).canon name) =
        some (.ref p out) ∧
      (st.perform (.refPart name ref path ty)).isVal ((st.perform (.refPart name ref path ty)).canon name) =
        true := by
  have mem : t ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (one.symm ▸ List.mem_singleton.2 rfl : t ∈ _)).1
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨fresh, _⟩, _⟩, _⟩, _⟩, parts⟩ := formed'
  obtain ⟨part, _, fits⟩ := (Option.any_eq_true _ _).1 (parts t mem).2
  obtain ⟨rty, refers⟩ : ∃ rty, σ.referent ty = some rty := by
    unfold State.placeFormed at fits
    split at fits
    · unfold State.referencePath at fits
      rw [Bool.and_eq_true, Option.any_eq_true] at fits
      obtain ⟨_, _, _, same⟩ := fits
      obtain ⟨rty, refers, _⟩ := (Option.any_eq_true _ _).1 same
      exact ⟨rty, refers⟩
    · rw [Bool.and_eq_true, Option.any_eq_true] at fits
      obtain ⟨_, _, _, same⟩ := fits
      obtain ⟨rty, refers, _⟩ := (Option.any_eq_true _ _).1 same
      exact ⟨rty, refers⟩
    · cases fits
  obtain ⟨nodes, content, direct, isVal⟩ := reference_added (v := v)
    (h := .ref p out)
    (sv := .ref ((st.targetsOf st.nodes.length ref).filterMap (st.partTarget (st.canon ref) (path.canonical st.canon))))
    laws well rfl formed fresh refers (fun _ eq => by cases eq) (by
      unfold nodeContent
      dsimp only
      rw [found_part (fun x y made => ?_) made _ one]
      · exact given_
      · unfold State.partTarget at made
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
        cases x.capture <;> rfl)
  refine ⟨⟨fun taken => ?_, fun same => ⟨rfl, nodes, valid, t, p, one, place,
    (congrArg (Option.map Held.selectors) direct).trans ((congrArg some same).trans held.symm), tags, counted⟩⟩, content,
    isVal⟩
  obtain ⟨_, _, _, _, _, _, _, keyed, _⟩ := taken
  rw [direct, held] at keyed
  exact Option.some.inj keyed

/-- A target below an element whose version has no address there, but has the number of
a selection, gives a reference to the number. -/
private theorem number_given {st : State σ} {v : SValuation} {u : RefTarget} {parent : String} {below : SPath}
    {w : EntriesWord} (element : u.capture = .element parent below)
    (leads : ∀ r, RangeSource.address ⟨u.root, parent, u.projection, []⟩ σ (contentIndex (evalAll σ v st))
      (v.place u.root) (u.projection.bind (contentIn (evalAll σ v st))) (contentIn (evalAll σ v st) parent)
      (st.tyOf parent) (contentValue (evalAll σ v st) u.ver) below = some r →
        r.1 = w.place ∧ (contentValue (evalAll σ v st) u.ver).bind (·.at? r.2) = some w.value)
    (number : RangeSource.number ⟨u.root, parent, u.projection, []⟩ σ (v.place u.root)
      (u.projection.bind (contentIn (evalAll σ v st))) (contentIn (evalAll σ v st) parent) (st.tyOf parent)
      (st.tyOf u.ver) (contentValue (evalAll σ v st) u.ver) below u.path = some w) (name : String) :
    u.given σ v (evalAll σ v st) st.tyOf name = some w.held := by
  unfold RefTarget.given
  have other : (Capture.element parent below != .plain) = true := by simp
  simp only [element, Capture.isRun, Capture.mode?, Option.isSome_none, Capture.isSaved, Bool.false_eq_true, ite_false,
    other, ite_true, Capture.source, Capture.below]
  split
  · next r address =>
    simp only [(leads r address).1, number_keys number, EntriesWord.held]
  · exact congrArg (Option.map EntriesWord.held) number

/-- Formation only needs the selected source and physical lookup.
The join record used to read through a temporary is independent. -/
theorem number_form_at (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} {name ref ver : String} {path : SPath} {ty : σ.Ty} {t : RefTarget} {w : EntriesWord}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (valid : referenceValid st a v ref = true) (other : t.capture ≠ .plain)
    (recorded : t.capture.isRun = false → t.capture.isSaved = false → t.projection = st.projectionOf t.root)
    (n : NumberAt st v a.store ref t path ver w)
    (counted : PathCounted σ st v path) :
    ActTaken σ st v a a (.refPart name ref path ty) ∧
      contentIn (evalAll σ v (st.perform (.refPart name ref path ty)))
        ((st.perform (.refPart name ref path ty)).canon name) = some w.held ∧
      (st.perform (.refPart name ref path ty)).isVal ((st.perform (.refPart name ref path ty)).canon name) = true := by
  obtain ⟨mem, chosen⟩ := List.mem_filter.1 (one.symm ▸ List.mem_singleton.2 rfl :
    t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))
  obtain ⟨h, _, held, _, _, keys⟩ := n.physical
  have carried : (contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors = some w.keys := by
    rw [held, Option.map_some, keys]
  obtain ⟨u, made, given_⟩ : ∃ u, st.partTarget (st.canon ref) (path.canonical st.canon) t = some u ∧
      u.given σ v (evalAll σ v st) st.tyOf name = some w.held := by
    obtain ⟨leads, number⟩ := n.source
    cases capture : t.capture with
    | plain => exact absurd capture other
    | element parent below =>
      have has_ : st.has parent = true := (targetsOf_ok (wellFormed_iff.1 well) _ _ t mem).operands parent (by
        unfold RefTarget.operands
        rw [capture]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))
      have source := recorded (by rw [capture]; rfl) (by rw [capture]; rfl)
      refine ⟨{ t with ver, capture := .element parent (below ++ path.canonical st.canon) }, ?_, ?_⟩
      · simp only [State.partTarget, n.version, Option.map_some, capture] <;> rfl
      · simp only [capture, Capture.source, Capture.below, State.rangeSource, canon_of_has well has_, ← source]
          at leads number
        exact number_given rfl leads number name
    | _ =>
      refine ⟨elementPart st (st.canon ref) (path.canonical st.canon) ver t, ?_, ?_⟩
      · simp only [State.partTarget, elementPart, n.version, Option.map_some, capture] <;> rfl
      · simp only [capture, Capture.source, Capture.below, List.nil_append, State.rangeSource, n.canonical]
          at leads number
        exact number_given (parent := st.canon ref) rfl leads number name
  obtain ⟨taken, content, isVal⟩ := part_given_taken laws well formed one (n.place chosen) valid made given_ carried
    (fun leads => nomatch n.immutable.symm.trans leads) counted
  exact ⟨taken.2 rfl, content, isVal⟩

/-- A reference to the length of selected entries, formed below the selection or below
another reference to its length, refers to the map's number and has the key sets of the
selection, though two selections have the same length. -/
theorem number_form (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} {name ref ver : String} {path : SPath} {ty : σ.Ty} {t : RefTarget} {w : EntriesWord}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true) (found : NumberFound st a v ref path t ver w)
    (counted : PathCounted σ st v path) :
    ActTaken σ st v a a (.refPart name ref path ty) ∧
      contentIn (evalAll σ v (st.perform (.refPart name ref path ty)))
        ((st.perform (.refPart name ref path ty)).canon name) = some w.held ∧
      (st.perform (.refPart name ref path ty)).isVal ((st.perform (.refPart name ref path ty)).canon name) = true := by
  exact number_form_at laws well formed found.one found.valid found.other found.recorded found.number counted

/-- A reference formed below what another refers to, whose one target leads to a place,
names the place, and the act is taken exactly where the reference carries the other's
key sets. -/
theorem refPart_taken (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} {name ref : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true) {p : Place} {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (place : throughPlace σ st v a.store ref t path = some p) (valid : referenceValid st a v ref = true)
    (recorded : t.capture.isRun = false → t.capture.isSaved = false → t.projection = st.projectionOf t.root)
    (operands : ∀ y ∈ t.operands, st.has y = true)
    (whole : t.path ++ path = [] → st.projectionOf t.root = none →
      ∃ V, (st.rootVer t.root).bind (contentValue (evalAll σ v st)) = some V)
    (tags : tagsAlike σ st v a t.root (some (.ref p [])) = true)
    {keys : List Place} (held : (contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors = some keys)
    (counted : PathCounted σ st v path) :
    (ActTaken σ st v a a (.refPart name ref path ty) ↔
        partKeys st (evalAll σ v st) (st.canon ref) (v.own name) t = keys) ∧
      contentIn (evalAll σ v (st.perform (.refPart name ref path ty)))
          ((st.perform (.refPart name ref path ty)).canon name) =
        some (.ref p (partKeys st (evalAll σ v st) (st.canon ref) (v.own name) t)) ∧
      (st.perform (.refPart name ref path ty)).isVal ((st.perform (.refPart name ref path ty)).canon name) =
        true := by
  have reads := formed
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at reads
  have hasRef : st.has (st.canon ref) = true := StateProof.has_of_isVal reads.1.1.1.1.2
  have mem : t ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (one.symm ▸ List.mem_singleton.2 rfl : t ∈ _)).1
  obtain ⟨_, made, _⟩ := (Option.any_eq_true _ _).1 (reads.2 t mem).2
  unfold State.partTarget at made
  obtain ⟨ver, at_, _⟩ := Option.map_eq_some_iff.1 made
  -- The part's own place is what the target's path and the reference's lead to.
  obtain ⟨u, made, given_⟩ : ∃ u, st.partTarget (st.canon ref) (path.canonical st.canon) t = some u ∧
      u.given σ v (evalAll σ v st) st.tyOf name =
        some (.ref p (partKeys st (evalAll σ v st) (st.canon ref) (v.own name) t)) := by
    unfold throughPlace at place
    obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
    obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
    obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
    obtain ⟨p1, _, place⟩ := Option.bind_eq_some_iff.1 place
    have leads : (if (t.capture == .plain) = true then
          placeAtPath σ st v t.root (t.path ++ path.canonical st.canon)
        else (rangeAddress σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
          (t.capture.below ++ path.canonical st.canon)).map Prod.fst) = some p := by
      dsimp only at place
      by_cases own : (t.capture == .plain) = true
      · rw [ite_eq_left own] at place ⊢
        obtain ⟨q, leads, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨_, same, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
        have same : p1 = q := of_guard_some same
        rw [leads, ← same]
        exact place
      · rw [ite_eq_right own] at place ⊢
        obtain ⟨q, leads, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨_, same, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
        have same : p1 = q := of_guard_some same
        rw [leads, ← same]
        exact place
    have fallback : ∀ path', (t.capture == .plain) = false → t.capture.source (st.canon ref) = st.canon ref →
        t.capture.below ++ path.canonical st.canon = path' →
          (elementPart st (st.canon ref) path' ver t).given σ v (evalAll σ v st) st.tyOf name =
            some (.ref p (((contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors).getD [])) := by
      intro path' other source below
      rw [other] at leads
      simp only [Bool.false_eq_true, ite_false, source, below] at leads
      exact element_given (t := elementPart st (st.canon ref) path' ver t) well rfl hasRef at_ rfl leads name
    have made_ : ∀ w, (match t.capture with
        | .plain => { t with ver, path := t.path ++ path.canonical st.canon }
        | .element parent below => { t with ver, capture := .element parent (below ++ path.canonical st.canon) }
        | _ => elementPart st (st.canon ref) (path.canonical st.canon) ver t : RefTarget) = w →
        st.partTarget (st.canon ref) (path.canonical st.canon) t = some w := by
      intro w shape
      unfold State.partTarget
      rw [at_, Option.map_some, ← shape]
      unfold elementPart
      cases t.capture <;> rfl
    cases capture : t.capture with
    | plain =>
      refine ⟨{ t with ver, path := t.path ++ path.canonical st.canon }, made_ _ (by rw [capture]), ?_⟩
      have own : (t.capture == .plain) = true := by rw [capture]; simp
      rw [own] at leads
      simp only [ite_true] at leads
      have root := recorded (by rw [capture]; rfl) (by rw [capture]; rfl)
      refine (plain_given (t := { t with ver, path := t.path ++ path.canonical st.canon }) well capture at_ root
        (fun empty none_ => ?_) leads name).trans
        (congrArg (fun ks => some (Held.ref p ks)) (by
          show keysHeld t.projection _ _ = _
          unfold partKeys
          rw [capture, root]))
      obtain ⟨V, value⟩ := whole (by
        have ends := List.append_eq_nil_iff.1 empty
        rw [ends.1, List.nil_append]
        exact List.map_eq_nil_iff.1 ends.2) none_
      rw [at_, Option.bind_some] at value
      obtain ⟨base, typed⟩ := version_typed well at_
      exact ⟨V, base, value, typed⟩
    | element parent below =>
      refine ⟨{ t with ver, capture := .element parent (below ++ path.canonical st.canon) }, made_ _ (by rw [capture]), ?_⟩
      have other : (t.capture == .plain) = false := by rw [capture]; simp
      rw [other, capture] at leads
      simp only [Bool.false_eq_true, ite_false, Capture.source, Capture.below] at leads
      exact (element_given
        (t := { t with ver, capture := .element parent (below ++ path.canonical st.canon) }) well rfl
        (operands parent (by
          unfold RefTarget.operands
          rw [capture]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))) at_
        (recorded (by rw [capture]; rfl) (by rw [capture]; rfl)) leads name).trans
          (congrArg (fun ks => some (Held.ref p ks)) (by
            unfold partKeys
            rw [capture]
            rfl))
    | _ =>
      exact ⟨_, made_ _ rfl, by
        rw [capture]
        exact (fallback _ (by rw [capture]; simp) (by rw [capture]; rfl) (by rw [capture]; rfl)).trans
          (congrArg (fun ks => some (Held.ref p ks)) (by
            simp only [partKeys, capture, Capture.source]))⟩
  exact part_given_taken laws well formed one (throughReadPlace_of place) valid made given_ held (fun _ => tags) counted

end FormsProof

end Kernel
