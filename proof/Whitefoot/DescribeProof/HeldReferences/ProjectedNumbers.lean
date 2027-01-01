module

public import Whitefoot.DescribeProof.HeldReferences.Numbers
public import Whitefoot.DescribeProof.Expressions.FoundForms
public import Whitefoot.DescribeProof.HeldReferences.Given

/-! # A length taken from the capture of a range parameter

A projection stores the selected elements in order. The table is in the
physical map. This distinction matters even when the projection is empty.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs ClauseReads

variable {σ : StateSetting} {st : State σ} {v : SValuation} {s : Store}
  {tg : RefTarget} {u : σ.Ty} {m : Place} {es ks : List Place} {w : EntriesWord}

theorem view_count {g : Held} {path : SPath} (view : EntriesWord.ofView σ u g path = some w) :
    ∃ xs, g = .range ⟨w.map, true⟩ xs w.keys ∧ w.count = xs.length ∧ w.count < 2 ^ 64 ∧
      σ.entriesLength u path = true := by
  unfold EntriesWord.ofView at view
  obtain ⟨_, declared, view⟩ := Option.bind_eq_some_iff.mp view
  split at view
  · obtain ⟨_, bound, view⟩ := Option.bind_eq_some_iff.mp view
    cases Option.some.inj view
    exact ⟨_, rfl, rfl, of_guard_some bound, of_guard_some declared⟩
  · cases view

variable {g : Held} {c ver : String}

/-- Both the first arrival and a back edge may have a fresh version.
The count of its slots, including vacant ones, suffices for placement. -/
theorem projected_placed (laws : StateLaws σ) {l : HeaderLoc} {a : Owned}
    (view : EntriesWord.ofView σ u g [.field "len"] = some w)
    (size : a.partCount = w.count) (root : tg.root = l.root) (proj : tg.projection = some c)
    (length : tg.entriesLength = true) (exact_ : l.entriesLength = true)
    (path : tg.path = []) (empty : l.path = []) (apart : g.holds w.place = false) :
    tg.placed σ l (some w.map) (some g) (some u) (some a) (some (σ.int 64 false)) w.place = true := by
  obtain ⟨xs, rfl, _, _, _⟩ := view_count view
  simp [RefTarget.placed, length, root, proj, path, empty, exact_, RangeSource.numberFor, RangeSource.numberAtMap,
    EntriesWord.saved, view, size, laws.same_ty_refl, guard, Held.selectors, EntriesWord.held, apart]

theorem projected_physical (view : EntriesWord.ofView σ u g [.field "len"] = some w)
    (table : (ownedAt s w.map).any w.inMap = true) (apart : g.holds w.place = false) :
    numberAt σ s true true g (some u) w.held w.place w.map = true := by
  have over : w.map.covers w.place = true := ov_covers_below _ _
  simp [numberAt, over, EntriesWord.saved, view, table, guard, EntriesWord.held, apart]

/-- The view itself and a saved reference to its length are the two
sources of an element capture. -/
theorem projected_element (laws : StateLaws σ) {par : String} {below : SPath}
    (view : EntriesWord.ofView σ u g [.field "len"] = some w)
    (table : (ownedAt s w.map).any w.inMap = true)
    (place : v.place tg.root = some w.map) (root : st.rootVer tg.root = some ver)
    (version : st.isVer ver = true) (base : st.tyOf ver = some u)
    (proj : st.projectionOf tg.root = some c) (parent : contentIn (evalAll σ v st) c = some g)
    (length : tg.entriesLength = true) (path : tg.path = []) (element : tg.capture = .element par below)
    (origin : (below = [.field "len"] ∧ (st.tyOf par).bind σ.referent = some u ∧
        contentIn (evalAll σ v st) par = some g) ∨
      (below = [] ∧ (st.tyOf par).bind σ.referent = some (σ.int 64 false) ∧
        contentIn (evalAll σ v st) par = some w.held)) (apart : g.holds w.place = false) :
    targetAt σ st v s tg w.held (σ.int 64 false) = true := by
  have check := projected_physical view table apart
  obtain ⟨xs, rfl, size, _, _⟩ := view_count view
  have slots : (projectRange s xs).partCount = w.count := (projectRange_count s xs).trans size.symm
  rcases origin with ⟨rfl, ht, hg⟩ | ⟨rfl, ht, hg⟩ <;>
    simp [targetAt, place, root, version, base, parentIn, proj, parent, path, element, length, ht, hg,
      Capture.isSaved, State.rangeSource, RangeSource.stored, captureContents, RangeSource.number,
      RangeSource.numberUnder, RangeSource.numberFor, RangeSource.numberAtMap, EntriesWord.saved, view,
      slots, guard, laws.same_ty_refl, check, pathTy, EntriesWord.held, apart] at check ⊢

/-- A saved target no longer needs the name of the original selection. -/
theorem projected_saved (laws : StateLaws σ) {l : HeaderLoc}
    (view : EntriesWord.ofView σ u g [.field "len"] = some w)
    (table : (ownedAt s w.map).any w.inMap = true)
    (place : v.place tg.root = some w.map) (root : st.rootVer tg.root = some ver)
    (version : st.isVer ver = true) (base : st.tyOf ver = some u)
    (proj : st.projectionOf tg.root = some c) (parent : contentIn (evalAll σ v st) c = some g)
    (length : tg.entriesLength = true) (path : tg.path = []) (saved : tg.capture = .saved l)
    (single : l.mode = none) (apart : g.holds w.place = false) :
    targetAt σ st v s tg w.held (σ.int 64 false) = true := by
  have check := projected_physical view table apart
  simpa [targetAt, place, root, version, base, parentIn, proj, parent, path, saved, length, Capture.isSaved,
    Capture.isRun, Capture.mode?, single, laws.same_ty_refl, pathTy, EntriesWord.held] using check

/-- Filtering the new node keeps precisely the part of the one selected
parent. This also works for a borrow with an empty path from a saved scalar. -/
theorem selected_part (laws : StateLaws σ) (wf : st.WellFormed = true) {name ref : String}
    {path : SPath} {ty rty : σ.Ty} {part : RefTarget}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (made : st.partTarget (st.canon ref) (path.canonical st.canon) tg = some part)
    (at_ : targetAt σ st v s part g rty = true) :
    let next := st.perform (.refPart name ref path ty)
    (next.targetsOf next.nodes.length (next.canon name)).filter (RefTarget.selected v (evalAll σ v next)) = [part] ∧
      targetAt σ next v s part g rty = true := by
  obtain ⟨quiet, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed rfl
  have wt := well.wellFormed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨fresh, read⟩, subs⟩, _⟩, _⟩, _⟩ := formed
  let ts := (st.targetsOf st.nodes.length ref).filterMap (st.partTarget (st.canon ref) (path.canonical st.canon))
  let next := st.perform (.refPart name ref path ty)
  have node : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ next.nodes := by
    change _ ∈ (st.addValue name (.ref ts) ty).nodes
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self
  have ok := partTarget_ok (wellFormed_iff.mp wf) read subs
  have changed : ∀ x ∈ st.targetsOf st.nodes.length ref, ∀ y,
      st.partTarget (st.canon ref) (path.canonical st.canon) x = some y →
        y.selected v (evalAll σ v st) = x.selected v (evalAll σ v st) := by
    intro x _ y eq
    unfold State.partTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    split <;> rfl
  have active : ts.filter (RefTarget.selected v (evalAll σ v st)) = [part] := by
    unfold ts
    rw [filter_changed changed, one, List.filterMap_cons_some made]
    rfl
  have mem := (List.mem_filter.mp (show part ∈ ts.filter (RefTarget.selected v (evalAll σ v st)) by
    rw [active]; exact List.mem_cons_self)).1
  have alike := target_alike wf wf wt (fun _ h => h) quiet.adds.nodes (fun _ => rfl) quiet.formal?
    (fun _ _ => rfl) (ok part mem) (fun _ => rfl) (fun k b hk hb => ⟨k, by
      unfold State.rootVer; rw [quiet.roots]; exact hk, by
      rw [tyOf_cases wf wt quiet.adds.nodes (.inl (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ hk))))]
      exact hb⟩) at_
  refine ⟨?_, (alike.at_ _ _ _).trans at_⟩
  rw [canon_of_has wt (has_of_mem node), ReadKey.targetsOf_node wt node]
  exact (List.filter_congr fun x hx => selected_alike wf wf wt (fun _ h => h) quiet.adds.nodes
    (fun _ _ => rfl) rfl (ok x hx)).trans active

theorem run_view_at {ref : String}
    (at_ : NumberAt st v s ref tg [.field "len"] ver w) (run : tg.capture.isRun = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, true⟩ es ks)) :
    ∃ ty, (st.tyOf (st.canon ref)).bind σ.referent = some ty ∧
      EntriesWord.ofView σ ty (.range ⟨m, true⟩ es ks) [.field "len"] = some w := by
  have src : tg.capture.source (st.canon ref) = st.canon ref ∧ tg.capture.below = [] := by
    cases cap : tg.capture <;> try exact ⟨rfl, rfl⟩
    rw [cap] at run
    cases run
  have number := at_.source.2
  dsimp only [State.rangeSource] at number
  rw [src.1, src.2, at_.canonical, held] at number
  exact (FormsProof.number_range (path := [.field "len"]) rfl number).2

theorem run_view {ref : String} {a : ArrivalAt σ}
    (found : NumberFound st a v ref [.field "len"] tg ver w) (run : tg.capture.isRun = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, true⟩ es ks)) :
    ∃ ty, (st.tyOf (st.canon ref)).bind σ.referent = some ty ∧
      EntriesWord.ofView σ ty (.range ⟨m, true⟩ es ks) [.field "len"] = some w := by
  exact run_view_at found.number run held

theorem projected_borrow_at (laws : StateLaws σ) (wf : st.WellFormed = true)
    {a : ArrivalAt σ} {name ref : String} {ty : σ.Ty}
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (valid : referenceValid st a v ref = true)
    (at_ : NumberAt st v a.store ref tg [.field "len"] ver w)
    (run : tg.capture.isRun = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, true⟩ es ks))
    (place : v.place tg.root = some w.map) (base : st.tyOf ver = (st.tyOf (st.canon ref)).bind σ.referent)
    (proj : st.projectionOf tg.root = some c) (parent : contentIn (evalAll σ v st) c = some (.range ⟨m, true⟩ es ks))
    (path : tg.path = []) (apart : (Held.range ⟨m, true⟩ es ks).holds w.place = false) :
    let act := Act.refPart (σ := σ) name ref [.field "len"] ty
    let next := st.perform act
    ActTaken σ st v a a act ∧ contentIn (evalAll σ v next) (next.canon name) = some w.held ∧
      SelectsLength next v a.store (next.canon name) w.place w.keys (σ.int 64 false) ∧
      ReferentThere σ a.store (σ.int 64 false) w.held ∧
      ∀ t ∈ (next.targetsOf next.nodes.length (next.canon name)).filter (RefTarget.selected v (evalAll σ v next)),
        t.path = [] ∧ t.root = tg.root ∧ t.projection = st.projectionOf tg.root := by
  obtain ⟨u, type, view⟩ := run_view_at at_ run held
  rw [type] at base
  obtain ⟨taken, content, _⟩ := FormsProof.number_form_at laws wf formed one valid
    (by intro plain; rw [plain] at run; cases run) (fun no => absurd run (by simp [no]))
    at_ (FormsProof.counted_field _)
  let part := FormsProof.elementPart st (st.canon ref) [.field "len"] ver tg
  have root := at_.version
  have made : st.partTarget (st.canon ref) [.field "len"] tg = some part := by
    unfold part FormsProof.elementPart
    unfold State.partTarget
    rw [root, Option.map_some]
    cases cap : tg.capture <;> try rfl
    all_goals rw [cap] at run; cases run
  have declared : σ.entriesLength u [.field "len"] = true := by
    unfold EntriesWord.ofView at view
    obtain ⟨_, test, _⟩ := Option.bind_eq_some_iff.mp view
    exact of_guard_some test
  have length : part.entriesLength = true := by
    simp [part, FormsProof.elementPart, run, type, declared]
  have hit := projected_element laws view at_.table place root
    (wf_rootVer wf _ (mem_of_lookup _ root)) base proj parent (tg := part) length path
    (par := st.canon ref) (below := [.field "len"]) rfl (.inl ⟨rfl, type, held⟩) apart
  obtain ⟨one, good⟩ := selected_part laws wf formed one made hit
  have other : part.capture ≠ .plain := by change Capture.element (st.canon ref) [.field "len"] ≠ .plain; nofun
  refine ⟨taken, content, ⟨part, one, length, other, good⟩, length_typed laws length other hit, ?_⟩
  intro t mem
  rw [one, List.mem_singleton] at mem
  subst t
  exact ⟨path, rfl, rfl⟩

/-- Borrowing the length of a projected selection. The binding that
supplied it need not have the same name as the formal. -/
theorem projected_borrow (laws : StateLaws σ) (wf : st.WellFormed = true)
    {a : ArrivalAt σ} {name ref : String} {ty : σ.Ty}
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (found : NumberFound st a v ref [.field "len"] tg ver w)
    (run : tg.capture.isRun = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, true⟩ es ks))
    (place : v.place tg.root = some w.map) (base : st.tyOf ver = (st.tyOf (st.canon ref)).bind σ.referent)
    (proj : st.projectionOf tg.root = some c) (parent : contentIn (evalAll σ v st) c = some (.range ⟨m, true⟩ es ks))
    (path : tg.path = []) (apart : (Held.range ⟨m, true⟩ es ks).holds w.place = false) :
    let act := Act.refPart (σ := σ) name ref [.field "len"] ty
    let next := st.perform act
    ActTaken σ st v a a act ∧ contentIn (evalAll σ v next) (next.canon name) = some w.held ∧
      SelectsLength next v a.store (next.canon name) w.place w.keys (σ.int 64 false) ∧
      ReferentThere σ a.store (σ.int 64 false) w.held := by
  obtain ⟨taken, value, sel, there, _⟩ := projected_borrow_at laws wf formed found.one found.valid
    found.number run held place base proj parent path apart
  exact ⟨taken, value, sel, there⟩

/-- Recover the original view from a projected target. This uses the
capture of the formal, even if the holder used to borrow it has changed. A map at or
below one of the elements has a table of its own there, and is no view of the formal. -/
theorem projected_view (proj : st.projectionOf tg.root = some c) (path : tg.path = [])
    (length : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (outside : ∀ g, contentIn (evalAll σ v st) c = some g → ∀ y ∈ heldPlaces g, y.covers w.map = false)
    (hit : targetAt σ st v s tg w.held (σ.int 64 false) = true) :
    ∃ ver u g, v.place tg.root = some w.map ∧ st.rootVer tg.root = some ver ∧ st.isVer ver = true ∧
      st.tyOf ver = some u ∧ contentIn (evalAll σ v st) c = some g ∧
      EntriesWord.ofView σ u g [.field "len"] = some w ∧ (ownedAt s w.map).any w.inMap = true ∧
      g.holds w.place = false := by
  obtain ⟨p, k, b, hp, hr, hv, ht, source⟩ := sourceAt_of_targetAt (v' := v)
    (memo := evalAll σ v st) (tyOf := st.tyOf) hit (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  unfold EntriesWord.held at source
  rcases source with ⟨plain, _⟩ | ⟨_, _, no, _⟩ | ⟨_, _, _, _, par, hb, check⟩ | ⟨_, _, _, _, _, no, _⟩
  · exact absurd plain other
  · cases length.symm.trans no
  rotate_left
  · cases length.symm.trans no
  rw [proj] at hb check
  rw [path] at check
  have test : numberAt σ s true true par (some b) w.held w.place p = true := check
  have own : (EntriesWord.saved σ (some p) (some par) (some b) w.held).any
      (fun u => u.held == w.held && (ownedAt s u.map).any u.inMap) = true := by
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).2 with own | below
    · exact own
    cases par with
    | owned _ => cases below
    | ref _ _ => cases below
    | range b' es keys =>
      obtain ⟨⟨r, x, el⟩, _, hit⟩ := List.any_eq_true.mp below
      obtain ⟨u, saved, _⟩ := (Option.any_eq_true _ _).mp hit
      obtain ⟨i, e, r, rfl, slot, at_⟩ := Kernel.WaysKept.MapPaths.part_below saved
      rw [at_] at saved
      obtain ⟨map, same, _⟩ := Kernel.WaysKept.MapPaths.saved_at saved
      obtain rfl := Kernel.WaysKept.MapPaths.held_inj same
      have no := outside _ hb e (List.mem_of_getElem? slot)
      rw [map] at no
      exact absurd (covers_append e r) (Bool.eq_false_iff.mp no)
  obtain ⟨z, saved, valid⟩ := (Option.any_eq_true _ _).mp own
  have apart := Kernel.WaysKept.MapPaths.saved_apart saved
  obtain ⟨mapeq, same, _⟩ := Kernel.WaysKept.MapPaths.saved_at saved
  obtain rfl := Kernel.WaysKept.MapPaths.held_inj same
  subst p
  refine ⟨k, b, par, hp, hr, hv, ht, hb, ?_, (Bool.and_eq_true_iff.mp valid).2, apart⟩
  unfold EntriesWord.saved at saved
  obtain ⟨_, e, saved⟩ := Option.bind_eq_some_iff.mp saved
  cases e
  obtain ⟨_, e, saved⟩ := Option.bind_eq_some_iff.mp saved
  cases e
  obtain ⟨_, view, saved⟩ := Option.bind_eq_some_iff.mp saved
  obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp saved
  exact view.trans saved

/-- Reborrowing a length through an empty path. A saved choice changes
the source of the element capture. An existing element keeps its source. -/
theorem projected_alias_at (laws : StateLaws σ) (wf : st.WellFormed = true)
    {a : ArrivalAt σ} {name ref : String} {ty : σ.Ty}
    (formed : (Act.refPart name ref [] ty : Act σ).formedIn st = true)
    (chosen : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (valid : referenceValid st a v ref = true) (nonplain : tg.capture ≠ .plain)
    (recorded : tg.capture.isRun = false → tg.capture.isSaved = false → tg.projection = st.projectionOf tg.root)
    (number : NumberAt st v a.store ref tg [] ver w)
    (type : (st.tyOf (st.canon ref)).bind σ.referent = some (σ.int 64 false))
    (proj : st.projectionOf tg.root = some c) (path : tg.path = []) (length : tg.entriesLength = true)
    (outside : ∀ g, contentIn (evalAll σ v st) c = some g → ∀ y ∈ heldPlaces g, y.covers w.map = false)
    (hit : targetAt σ st v a.store tg w.held (σ.int 64 false) = true) :
    let act := Act.refPart (σ := σ) name ref [] ty
    let next := st.perform act
    ActTaken σ st v a a act ∧ contentIn (evalAll σ v next) (next.canon name) = some w.held ∧
      SelectsLength next v a.store (next.canon name) w.place w.keys (σ.int 64 false) ∧
        ∀ t ∈ (next.targetsOf next.nodes.length (next.canon name)).filter (RefTarget.selected v (evalAll σ v next)),
          t.path = [] ∧ t.root = tg.root ∧ t.projection = st.projectionOf tg.root := by
  obtain ⟨taken, content, _⟩ := FormsProof.number_form_at laws wf formed chosen valid nonplain recorded number FormsProof.counted_nil
  have held := FormsProof.NumberRef.content (st := st) (v := v) (s := a.store) (ref := ref) (w := w)
    ⟨tg, ver, chosen, nonplain, by simp [RefTarget.writable, length], number⟩
  obtain ⟨k, b, par, hp, hr, hv, ht, hb, view, table, apart⟩ := projected_view proj path length nonplain outside hit
  refine ⟨taken, content, ?_⟩
  have give : ∀ part, st.partTarget (st.canon ref) [] tg = some part → part.entriesLength = true →
      part.capture ≠ .plain → targetAt σ st v a.store part w.held (σ.int 64 false) = true →
      let next := st.perform (.refPart name ref [] ty)
      SelectsLength next v a.store (next.canon name) w.place w.keys (σ.int 64 false) ∧
        ∀ t ∈ (next.targetsOf next.nodes.length (next.canon name)).filter (RefTarget.selected v (evalAll σ v next)),
          t.path = [] ∧ t.root = tg.root ∧ t.projection = st.projectionOf tg.root := by
    intro part made mark other ok
    obtain ⟨one, good⟩ := selected_part laws wf formed chosen made ok
    refine ⟨⟨part, one, mark, other, good⟩, fun t mem => ?_⟩
    rw [one, List.mem_singleton] at mem
    subst t
    unfold State.partTarget at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
    cases cap : tg.capture
    case plain => exact absurd cap nonplain
    case element => exact ⟨path, rfl, recorded (by rw [cap]; rfl) (by rw [cap]; rfl)⟩
    all_goals exact ⟨path, rfl, rfl⟩
  cases cap : tg.capture with
  | plain => exact absurd cap nonplain
  | element parent below =>
    refine give { tg with ver := k } ?_ length nonplain hit
    simp [State.partTarget, hr, cap]
  | saved l =>
    let part := FormsProof.elementPart st (st.canon ref) [] k tg
    have mark : part.entriesLength = true := by simp [part, FormsProof.elementPart, length]
    refine give part ?_ mark (by change Capture.element (st.canon ref) [] ≠ .plain; nofun) ?_
    · simp only [State.partTarget, hr, Option.map_some, cap, part, FormsProof.elementPart]
    · exact projected_element laws view table hp hr hv ht proj hb mark path (par := st.canon ref)
        (below := []) rfl (.inr ⟨rfl, type, held⟩) apart
  | _ => simp [targetAt, hp, hr, hv, ht, proj, parentIn, hb, cap, Capture.isSaved, EntriesWord.held] at hit

theorem projected_alias (laws : StateLaws σ) (wf : st.WellFormed = true)
    {a : ArrivalAt σ} {name ref : String} {ty : σ.Ty}
    (formed : (Act.refPart name ref [] ty : Act σ).formedIn st = true)
    (found : NumberFound st a v ref [] tg ver w)
    (type : (st.tyOf (st.canon ref)).bind σ.referent = some (σ.int 64 false))
    (proj : st.projectionOf tg.root = some c) (path : tg.path = []) (length : tg.entriesLength = true)
    (outside : ∀ g, contentIn (evalAll σ v st) c = some g → ∀ y ∈ heldPlaces g, y.covers w.map = false)
    (hit : targetAt σ st v a.store tg w.held (σ.int 64 false) = true) :
    let act := Act.refPart (σ := σ) name ref [] ty
    let next := st.perform act
    ActTaken σ st v a a act ∧ contentIn (evalAll σ v next) (next.canon name) = some w.held ∧
      SelectsLength next v a.store (next.canon name) w.place w.keys (σ.int 64 false) := by
  obtain ⟨taken, value, sel, _⟩ := projected_alias_at laws wf formed found.one found.valid found.other
    found.recorded found.number type proj path length outside hit
  exact ⟨taken, value, sel⟩

end Kernel.DescribeProof.HeldReferences
