module

public import Whitefoot.RowActsStatements
public import Whitefoot.StateProof.Beside
public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.Extend.Acts
public import Whitefoot.StateProof.Bounds.Places

/-!
# The read of a moved part (part L8, #2122)

The row of a move of a part takes the part out of its owner, where the acts
read it. `read_taken` is that act: a read of an owned place of a root that is
no formal is taken, whose value is what the arrival's store holds there.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-- What a version holds along the path of a place is what the store holds at
the place, with the type the path gives. -/
theorem version_holds (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (covers : CoversUnder σ st a v) {root ver : String} {path : SPath} {q : Place} {u : Owned} {ty el : σ.Ty}
    (plain : st.formal? root = none) (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (leads : pathTy σ ty (path.canonical st.canon) = some el) (place : placeUnder σ st v root path = some q)
    (got : a.store.get? q = some (.owned u)) :
    readContent σ (evalAll σ v st) st.tyOf ver (path.canonical st.canon) = some (.owned u) ∧ σ.typed u el = true ∧
      holderValid a root = true := by
  obtain ⟨_, places, _, roots, _⟩ := covers
  obtain ⟨p, here, agrees⟩ := roots (root, ver) (StateProof.mem_of_lookup _ at_)
  dsimp only at here agrees
  unfold RootAgreement at agrees
  rw [plain] at agrees
  obtain ⟨content, fits, _⟩ := agrees
  have projection : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [plain]
    rfl
  have here' : v.place root = some p := by rw [places]; exact here
  rw [placeUnder_eq, here', at_] at place
  dsimp only at place
  rw [projection] at place
  dsimp only at place
  suffices h : ∃ V r tr, a.store.get? p = some (.owned V) ∧
      walkPath σ (contentIndex (evalAll σ v st)) V ty (path.canonical st.canon) = some (r, tr) ∧ V.at? r = some u by
    obtain ⟨V, r, tr, held, walk, part⟩ := h
    have fit := fits _ _ held typed
    unfold typedHeld at fit
    rw [Bool.and_eq_true] at fit
    have same := Writes.walk_type walk
    rw [leads] at same
    cases same
    refine ⟨readContent_of (contentValue_of (by rw [← content]; exact held)) typed walk part,
      laws.parts _ _ _ _ _ _ _ fit.2 walk part, ?_⟩
    unfold holderValid
    rw [here]
    simp only [Option.all_some, held, Held.targets, Option.isNone_none, Bool.true_or]
  by_cases whole : (path.canonical st.canon).isEmpty = true
  · rw [ite_eq_left whole] at place
    cases place
    rw [List.isEmpty_iff.1 whole]
    exact ⟨u, [], ty, got, rfl, by simp [Owned.at?]⟩
  · rw [ite_eq_right whole, typed] at place
    cases value : contentIn (evalAll σ v st) ver with
    | none => simp [value] at place
    | some held =>
      cases held with
      | owned V =>
        rw [value] at place
        dsimp only at place
        rw [intIn_eq] at place
        cases walk : walkPath σ (contentIndex (evalAll σ v st)) V ty (path.canonical st.canon) with
        | none => simp [walk] at place
        | some found =>
          obtain ⟨r, tr⟩ := found
          rw [walk, Option.bind_some] at place
          dsimp only at place
          split at place
          · cases place
            rw [value] at content
            obtain ⟨W, top, inside⟩ := rel_get?_owned got
            obtain ⟨W', top', inside'⟩ := rel_get?_owned (path := p.path) (r := p.root) content
            rw [top] at top'
            cases top'
            rw [rel_at?_append, inside'] at inside
            exact ⟨V, r, tr, content, walk, inside⟩
          · cases place
      | _ => simp [value] at place

/-- A read of an owned place of a root that is no formal is taken, and its
value is what the store holds there. -/
theorem read_taken (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    {name root : String} {path : SPath} (formed : (Act.read name root path : Act σ).formedIn st = true)
    (covers : CoversUnder σ st a v) (plain : st.formal? root = none) {q : Place} {u : Owned}
    (place : placeUnder σ st v root path = some q) (got : a.store.get? q = some (.owned u)) :
    ActTaken σ st v a a (.read name root path) ∧
      contentIn (evalAll σ v (st.perform (.read name root path)))
        ((st.perform (.read name root path)).canon name) = some (.owned u) ∧
      (st.perform (.read name root path)).isVal ((st.perform (.read name root path)).canon name) = true ∧
      ∃ t, (st.perform (.read name root path)).tyOf ((st.perform (.read name root path)).canon name) = some t ∧
        typedHeld σ (.owned u) t = true := by
  have next : (st.readPlace name root path).WellFormed = true :=
    wellFormed_iff.2 (perform_addsWF laws (wellFormed_iff.1 well) _ formed).2
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨fresh, capture⟩, _⟩ := formed
  have subscripts := capturePath_subscripts capture
  unfold State.capturePath State.versionType at capture
  rw [Bool.and_eq_true] at capture
  cases at_ : st.rootVer root with
  | none => rw [at_] at capture; simp at capture
  | some ver =>
    rw [at_, Option.bind_some] at capture
    cases node : st.node? ver with
    | none => rw [node] at capture; simp at capture
    | some n =>
      obtain ⟨nm, kind, ty⟩ := n
      rw [node] at capture
      cases kind with
      | val _ => simp at capture
      | ver k =>
        obtain ⟨el, leads⟩ := Option.isSome_iff_exists.1 capture.1
        have typed : st.tyOf ver = some ty := by
          unfold State.tyOf
          rw [node]
          rfl
        have leads' : pathTy σ ty (path.canonical st.canon) = some el := by
          rw [pathTy_canonical]
          exact leads
        obtain ⟨content, fits, holder⟩ := version_holds laws covers plain at_ typed leads' place got
        have readable := readable_of_wf well
        have new := (fresh_parts fresh).1
        have named := readPlace_named laws readable new (fresh_alias fresh) (fresh_ne_entry fresh) root path
        obtain ⟨m, mem, called, ofType, value, found⟩ := readPlace_found laws readable new (fresh_alias fresh) at_
          (by rw [typed]; exact leads)
        have known := versionRead_none path plain
        have projection : st.projectionOf root = none := by
          unfold State.projectionOf
          rw [plain]
          rfl
        have reads : HoldsRead (st.readPlace name root path) ver (path.canonical st.canon) m := by
          rcases found with ⟨no, _⟩ | ⟨_, ⟨_, reads⟩ | ⟨_, some_, _⟩⟩
          · rw [known] at no
            cases no
          · exact reads
          · rw [projection] at some_
            cases some_
        have subs : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.has y = true := by
          intro y inside
          rw [subscripts_canonical] at inside
          obtain ⟨z, written, rfl⟩ := List.mem_map.1 inside
          exact StateProof.has_of_isVal (List.all_eq_true.1 subscripts z written)
        have content' : readContent σ (evalAll σ v (st.readPlace name root path)) (st.readPlace name root path).tyOf ver
            (path.canonical st.canon) = some (.owned u) := by
          rw [readContent_sub v well next named.spec.sub (has_of_node? node) subs]
          exact content
        have holds := (holdsRead_value laws next mem value reads content' (by
          rw [ofType]
          exact inTypeRange_of_typed laws fits)).content
        refine ⟨⟨rfl, fun x inside unseen => ?_, ?_, holder, by rw [known]; rfl, ?_, ?_⟩, ?_, ?_, el, ?_, ?_⟩
        · have own : x.name = name := by
            rcases named.nodes x inside with old | own
            · rw [has_of_mem old] at unseen
              cases unseen
            · exact own
          have one : x = m := node_unique next inside mem (by
            rw [called, own]
            exact (named.self ⟨x, inside, own⟩).symm)
          subst one
          refine ⟨Option.isSome_iff_exists.2 ⟨_, holds⟩, fun h eq => ?_⟩
          have same := holds.symm.trans eq
          cases same
          unfold typedHeld
          rw [ofType, Bool.and_eq_true]
          exact ⟨inTypeRange_of_typed laws fits, fits⟩
        · unfold formalValid
          rw [plain]
          rfl
        · show (contentIn (evalAll σ v (st.readPlace name root path)) ((st.readPlace name root path).canon name)).isSome = true
          rw [← called, holds]
          rfl
        · exact named_owned laws next mem called holds (by rw [ofType]; exact fits)
        · show contentIn (evalAll σ v (st.readPlace name root path)) ((st.readPlace name root path).canon name) = _
          rw [← called]
          exact holds
        · show (st.readPlace name root path).isVal ((st.readPlace name root path).canon name) = true
          rw [← called]
          unfold State.isVal
          rw [node?_of_mem (wf_parts next).1 mem]
          obtain ⟨_, kind, _⟩ := m
          obtain ⟨_, rfl⟩ := value
          rfl
        · show (st.readPlace name root path).tyOf ((st.readPlace name root path).canon name) = some el
          rw [← called, tyOf_of_mem (wf_parts next).1 mem, ofType]
        · unfold typedHeld
          rw [Bool.and_eq_true]
          exact ⟨inTypeRange_of_typed laws fits, fits⟩

theorem holds_typed (laws : StateLaws σ) {w : Owned} {ty : σ.Ty} (h : σ.typed w ty = true) :
    typedHeld σ (.owned w) ty = true := by
  unfold typedHeld
  rw [Bool.and_eq_true]
  exact ⟨inTypeRange_of_typed laws h, h⟩

theorem owned_under {s : Store} {r : Root} {path : Path} {v : Owned} {h : Held} (root : s.root? r = some (.owned v))
    (got : s.get? ⟨r, path⟩ = some h) : ∃ u, h = .owned u := by
  cases path with
  | nil => exact ⟨v, Option.some.inj ((show s.root? r = some h from got).symm.trans root)⟩
  | cons i rest =>
    simp only [Store.get?, root] at got
    obtain ⟨u, _, eq⟩ := Option.map_eq_some_iff.1 got
    exact ⟨u, eq.symm⟩

/-- The place of a whole root that is no formal is the root's. -/
theorem whole_place {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {root : String}
    {p : Place} (plain : st.formal? root = none) (known : (st.rootVer root).isSome = true)
    (at_ : a.place root = some p) : placeUnder σ st v root [] = some p := by
  obtain ⟨_, places, _⟩ := covers
  have projection : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [plain]
    rfl
  obtain ⟨ver, some_⟩ := Option.isSome_iff_exists.1 known
  have here : v.place root = some p := by rw [places]; exact at_
  rw [placeUnder_eq, here, some_]
  dsimp only
  rw [projection]
  rfl

/-- A path that is not the root's own leads below it. -/
theorem walk_inner {idx : String → Option Int} {w : Owned} {ty ty' : σ.Ty} {path : SPath} {q : Path}
    (walk : walkPath σ idx w ty path = some (q, ty')) (steps : path ≠ []) : q ≠ [] := by
  cases path with
  | nil => exact (steps rfl).elim
  | cons step rest =>
    cases step with
    | field f =>
      simp only [walkPath] at walk
      split at walk
      · split at walk
        · obtain ⟨⟨_, _⟩, _, same⟩ := Option.map_eq_some_iff.1 walk
          cases same
          exact List.cons_ne_nil _ _
        · split at walk
          · cases walk
            exact List.cons_ne_nil _ _
          · cases walk
      · cases walk
    | payload vn f =>
      simp only [walkPath] at walk
      split at walk
      · split at walk
        · split at walk
          · obtain ⟨⟨_, _⟩, _, same⟩ := Option.map_eq_some_iff.1 walk
            cases same
            exact List.cons_ne_nil _ _
          · split at walk
            · cases walk
              exact List.cons_ne_nil _ _
            · cases walk
        · cases walk
      · cases walk
    | index x =>
      simp only [walkPath] at walk
      split at walk
      · split at walk
        · split at walk
          · obtain ⟨⟨_, _⟩, _, same⟩ := Option.map_eq_some_iff.1 walk
            cases same
            simp [RelSetting.slotPath]
          · split at walk
            · cases walk
              simp [RelSetting.slotPath]
            · cases walk
        · cases walk
      · cases walk

/-- The place of a proper part of a root that is no formal is not a whole
binding. -/
theorem part_inner {st : State σ} {v : SValuation} {root : String} {path : SPath} {q : Place}
    (plain : st.formal? root = none) (steps : path ≠ []) (place : placeUnder σ st v root path = some q) :
    q.path ≠ [] := by
  have some_ : (path.canonical st.canon).isEmpty = false := by
    cases path with
    | nil => exact (steps rfl).elim
    | cons t rest => cases t <;> rfl
  have projection : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [plain]
    rfl
  rw [placeUnder_eq] at place
  cases here : v.place root with
  | none =>
    rw [here] at place
    cases place
  | some p =>
    cases at_ : st.rootVer root with
    | none =>
      rw [here, at_] at place
      cases place
    | some ver =>
      rw [here, at_] at place
      dsimp only at place
      rw [projection] at place
      dsimp only at place
      rw [ite_eq_right (by rw [some_]; exact Bool.false_ne_true)] at place
      split at place
      · obtain ⟨⟨r, tr⟩, walk, place⟩ := Option.bind_eq_some_iff.1 place
        dsimp only at place
        split at place
        · cases place
          have inner : path.canonical st.canon ≠ [] := fun none_ => by
            rw [none_] at some_
            cases some_
          exact fun none_ => walk_inner walk inner (List.append_eq_nil_iff.1 none_).2
        · cases place
      · cases place

/-- What a store holds at a proper part of a root that is no formal is an owned
value, in the binding of a root of the state. -/
theorem part_owned {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {root : String}
    {path : SPath} {q : Place} {h : Held} (plain : st.formal? root = none) (steps : path ≠ [])
    (place : placeUnder σ st v root path = some q) (got : a.store.get? q = some h) :
    (∃ u, h = .owned u) ∧ ∃ r ∈ st.roots, r.1 = root ∧ ∃ p, a.place r.1 = some p ∧ p.root = q.root := by
  obtain ⟨_, places, _, roots, _⟩ := covers
  have some_ : (path.canonical st.canon).isEmpty = false := by
    cases path with
    | nil => exact (steps rfl).elim
    | cons t rest => cases t <;> rfl
  have projection : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [plain]
    rfl
  cases at_ : st.rootVer root with
  | none =>
    rw [placeUnder_eq, at_] at place
    cases here : v.place root with
    | none =>
      rw [here] at place
      cases place
    | some _ =>
      rw [here] at place
      cases place
  | some ver =>
    have mem := StateProof.mem_of_lookup _ at_
    obtain ⟨p, here, agrees⟩ := roots (root, ver) mem
    dsimp only at here agrees
    unfold RootAgreement at agrees
    rw [plain] at agrees
    have here' : v.place root = some p := by rw [places]; exact here
    rw [placeUnder_eq, here', at_] at place
    dsimp only at place
    rw [projection] at place
    dsimp only at place
    rw [ite_eq_right (by rw [some_]; exact Bool.false_ne_true)] at place
    split at place
    · rename_i w ty value _
      obtain ⟨⟨r, tr⟩, _, place⟩ := Option.bind_eq_some_iff.1 place
      dsimp only at place
      split at place
      · cases place
        obtain ⟨W, top, _⟩ := rel_get?_owned (r := p.root) (path := p.path) (agrees.1.trans value)
        exact ⟨owned_under top got, _, mem, rfl, p, here, rfl⟩
      · cases place
    · cases place

/-- After the read of an owned place its name has the value the store holds
there, a value of the name's type. -/
theorem read_value (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a b : ArrivalAt σ}
    {prior : SValuation → Prop} {name root : String} {path : SPath}
    (formed : (Act.read name root path : Act σ).formedIn st = true) (plain : st.formal? root = none) {q : Place}
    {u : Owned} (place : ∀ v, prior v → CoversUnder σ st a v → placeUnder σ st v root path = some q)
    (got : a.store.get? q = some (.owned u)) {w : SValuation}
    (from_ : FromAct st (.read name root path) a b prior w) :
    contentIn (evalAll σ w (st.perform (.read name root path)))
      ((st.perform (.read name root path)).canon name) = some (.owned u) ∧
      ValueTyped (st.perform (.read name root path)) w name := by
  obtain ⟨v, batch, holds, covers, fresh, _, _, same⟩ := from_
  have projection : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [plain]
    rfl
  have place' : placeUnder σ st (v.supply batch) root path = some q := by
    have before := place v holds covers
    rw [placeUnder_eq, projection] at before ⊢
    rw [evalAll_supply v st batch fresh]
    exact before
  obtain ⟨_, value, isVal, t, type, typed⟩ := read_taken laws well formed (coversUnder_supply batch fresh covers) plain place' got
  rw [← same _ isVal]
  refine ⟨value, fun h t' content type' => ?_⟩
  rw [← same _ isVal, value] at content
  rw [type] at type'
  cases content
  cases type'
  exact typed

end FormsProof

end Kernel
