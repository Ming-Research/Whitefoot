module

public import Whitefoot.DescribeProof.Expressions.PartReads
public import Whitefoot.DescribeProof.Expressions.StoresLeft
public import Whitefoot.DescribeProof.RootsFrom
public import Whitefoot.StateProof.Header.SavedPaths

/-!
# A reference after a subscript has been taken (part L8, #2200)

A walk can form a run and then take the value of a binding for a subscript after it, as the
second row of `use_both(at: &v[s.lo..s.hi][s.k], part: move s.part)` does. Taking it writes
the binding, so the run is held by no root and made by no act since the last write. What it
was found to be where it was formed still holds after the acts of the subscript
(`AfterTaken`), where the storage it lies in is still there:

- it selects the same target, which leads to the same places (`source_after`);
- its input at a join is kept (`kept_after`);
- it lies within the places its target names (`within_after`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs DescribeProof.Formed

variable {σ : StateSetting}

/-! ## One state, two stores -/

theorem covers_root {p q : Place} (h : p.covers q = true) : q.root = p.root := (covers_iff.1 h).1

theorem owned_root {s : Store} {p : Place} {w : Owned} (h : ownedAt s p = some w) : (s.root? p.root).isSome = true := by
  have got := ownedAt_get h
  unfold Store.get? at got
  cases at_ : s.root? p.root with
  | some _ => rfl
  | none =>
    rw [at_] at got
    revert got
    cases p.path <;> intro got <;> cases got

theorem owned_emptied {s u : Store} (h : Emptied s u) {p : Place} (there : (u.root? p.root).isSome = true) :
    ownedAt u p = ownedAt s p := by
  have same : u.get? p = s.get? p := h.same there p.path
  unfold ownedAt
  rw [same]

/-- The tag at every prefix of a path to an element still present is unchanged.
Only the store root of the element needs to survive the operand acts. -/
theorem led_emptied {s u : Store} (h : Emptied s u) {p x : Place} {ty el : σ.Ty}
    (way : LedFrom σ s p ty x el) (there : (ownedAt u x).isSome = true) :
    LedFrom σ u p ty x el := by
  obtain ⟨path, rfl, steps⟩ := way
  obtain ⟨w, value⟩ := Option.isSome_iff_exists.mp there
  have root : (u.root? p.root).isSome = true := owned_root (p := p.below path) value
  have tags : tagsAt u p = tagsAt s p := by
    funext q
    unfold tagsAt tagAt
    rw [owned_emptied h (p := p.below q) root]
  exact ⟨path, rfl, by rw [tags]; exact steps⟩

/-- A place selected from a value or a reference is selected there still, where its root
holds a value. -/
theorem selected_emptied {s u : Store} (h : Emptied s u) {idx : String → Option Int} {ty : σ.Ty} {g : Held}
    {path : SPath} {q : Place} (place : selectedPlace σ s idx ty g path = some q)
    (there : (u.root? q.root).isSome = true) : selectedPlace σ u idx ty g path = some q := by
  have under : ∀ {p : Place} {el : σ.Ty} {tail : SPath}, (if tail.isEmpty then some p else
      (ownedAt s p).bind fun w => (walkPath σ idx w el tail).bind fun r => some (⟨p.root, p.path ++ r.1⟩ : Place)) =
        some q → (if tail.isEmpty then some p else
      (ownedAt u p).bind fun w => (walkPath σ idx w el tail).bind fun r => some (⟨p.root, p.path ++ r.1⟩ : Place)) =
        some q := by
    intro p el tail place
    by_cases bare : tail.isEmpty = true
    · rw [ite_eq_left bare] at place ⊢
      exact place
    · rw [ite_eq_right bare] at place ⊢
      obtain ⟨w, here, place⟩ := Option.bind_eq_some_iff.1 place
      obtain ⟨r, walk, place⟩ := Option.bind_eq_some_iff.1 place
      have root : p.root = q.root := by
        rw [← Option.some.inj place]
      refine Option.bind_eq_some_iff.2 ⟨w, ?_, Option.bind_eq_some_iff.2 ⟨r, walk, place⟩⟩
      rw [owned_emptied h (by rw [root]; exact there)]
      exact here
  cases g with
  | owned _ => simp [selectedPlace] at place
  | ref p ks =>
    unfold selectedPlace at place ⊢
    exact under place
  | range b es ks =>
    cases path with
    | nil => simp [selectedPlace] at place
    | cons step rest =>
      cases step with
      | field _ => simp [selectedPlace] at place
      | payload _ _ => simp [selectedPlace] at place
      | index x =>
        unfold selectedPlace at place ⊢
        obtain ⟨z, index, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨low, guarded, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨el, element, place⟩ := Option.bind_eq_some_iff.1 place
        refine Option.bind_eq_some_iff.2 ⟨z, index, Option.bind_eq_some_iff.2 ⟨low, guarded,
          Option.bind_eq_some_iff.2 ⟨el, element, ?_⟩⟩⟩
        split at place
        · simp only
          exact under place
        · cases place

theorem selected_nil (s u : Store) (idx : String → Option Int) (ty : σ.Ty) (g : Held) :
    selectedPlace σ u idx ty g [] = selectedPlace σ s idx ty g [] := by
  cases g <;> rfl

/-- What a target's path names has the root of each place the reference holds. -/
theorem source_known {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {S : Store}
    {proj : Option String} {p : Place} {baseTy target : σ.Ty} {t : RefTarget} {h : Held}
    (ordinary : t.capture ≠ .plain → t.entriesLength = false) (source : SourceAt memo tyOf S proj p baseTy target t h) {e : Place} (mem : e ∈ heldPlaces h) :
    ∃ parent q0, parentIn memo proj p = some parent ∧ q0.root = e.root ∧
      (KnownAt σ memo S p baseTy parent t.path q0 ∨
        selectedPlace σ S (contentIndex memo) baseTy parent t.path = some q0) := by
  cases h with
  | owned _ => exact source.elim
  | ref q ks =>
    obtain rfl : e = q := List.mem_singleton.1 mem
    rcases source with ⟨_, _, parent, at_, selected⟩ | ⟨_, _, _, parent, at_, ⟨q0, known, covers⟩, _⟩ | ⟨number, other, _⟩ |
      ⟨par, below, held, ty, _, _, _, _, _, selected, more⟩
    · exact ⟨parent, e, at_, rfl, .inr selected⟩
    · exact ⟨parent, q0, at_, (covers_root covers).symm, .inl known⟩
    · rw [ordinary other] at number
      cases number
    · rcases more with ⟨b, es, ks', rfl, ⟨_, _, parent, at_, ⟨q0, known, covers⟩, _, each⟩, _⟩ |
        ⟨q', ks', rfl, parent, at_, ⟨q0, known, covers⟩, _⟩
      · refine ⟨parent, q0, at_, ?_, .inl known⟩
        rcases SavedPaths.selected_covers selected with ⟨_, _, is, _⟩ | ⟨_, _, _, x, is, inside, above⟩
        · cases is
        · cases is
          rw [covers_root above, covers_root (each x inside).1, covers_root covers]
      · refine ⟨parent, q0, at_, ?_, .inl known⟩
        rcases SavedPaths.selected_covers selected with ⟨_, _, is, above⟩ | ⟨_, _, _, _, is, _⟩
        · cases is
          rw [covers_root above, covers_root covers]
        · cases is
  | range b es ks =>
    obtain ⟨_, _, _, parent, at_, ⟨q0, known, covers⟩, _, each⟩ := source
    exact ⟨parent, q0, at_, by rw [covers_root (each e mem).1, covers_root covers], .inl known⟩

/-- A target leads to what a reference holds in the store some roots have been taken from,
where a place the reference holds has a root there. -/
theorem targetAt_emptied {st : State σ} {v : SValuation} {s u : Store} (h : Emptied s u) {t : RefTarget} {g : Held}
    {ty : σ.Ty} (ordinary : t.capture ≠ .plain → t.entriesLength = false) (at_ : targetAt σ st v s t g ty = true) {e : Place} (mem : e ∈ heldPlaces g)
    (there : (u.root? e.root).isSome = true) : targetAt σ st v u t g ty = true := by
  obtain ⟨p, ver, baseTy, hp, hr, hv, hty, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) at_ (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  obtain ⟨parent, q0, hpar, root, known⟩ := source_known ordinary source mem
  have hbase : selectedPlace σ u (contentIndex (evalAll σ v st)) baseTy parent t.path =
      selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent t.path := by
    have go : ∀ {q}, selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent t.path = some q →
        q.root = e.root → selectedPlace σ u (contentIndex (evalAll σ v st)) baseTy parent t.path =
          selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent t.path := fun selected same => by
      rw [selected, selected_emptied h selected (by rw [same]; exact there)]
    rcases known with (⟨nil, _⟩ | ⟨_, selected⟩) | selected
    · rw [nil]
      exact selected_nil s u _ _ _
    · exact go selected root
    · exact go selected root
  have same : targetAt σ st v u t g ty = targetAt σ st v s t g ty := by
    cases g with
    | owned _ => cases mem
    | range b es ks =>
      obtain ⟨_, _, _, _, _, _, _, each⟩ := source
      have hb : ownedAt u b = ownedAt s b := owned_emptied h (by rw [← covers_root (each e mem).1]; exact there)
      unfold targetAt
      simp only [hp, hr, hv, hty, hpar, hbase, hb]
    | ref q ks =>
      obtain rfl : e = q := List.mem_singleton.1 mem
      rcases source with ⟨plain, _⟩ | ⟨saved, _, ordinary, _⟩ | ⟨number, other, _⟩ |
        ⟨par, below, held, srcTy, capture, ordinary, content, refers, _, selected, more⟩
      · have self : (Capture.plain == Capture.plain) = true := rfl
        unfold targetAt
        simp only [hp, hr, hv, hty, hpar, hbase, plain, self, ↓reduceIte]
      · cases capture : t.capture with
        | saved l =>
          unfold targetAt
          simp only [hp, hr, hv, hty, hpar, hbase, capture, ordinary, Bool.false_eq_true, ↓reduceIte]
        | _ =>
          rw [capture] at saved
          cases saved
      · rw [ordinary other] at number
        cases number
      · have hbelow : selectedPlace σ u (contentIndex (evalAll σ v st)) srcTy held below =
            selectedPlace σ s (contentIndex (evalAll σ v st)) srcTy held below := by
          rw [selected, selected_emptied h selected there]
        rcases more with ⟨b, es, ks', rfl, ⟨_, _, _, _, _, _, each⟩, _⟩ | ⟨q', ks', rfl, _⟩
        · have hb : ownedAt u b = ownedAt s b := by
            rcases SavedPaths.selected_covers selected with ⟨_, _, is, _⟩ | ⟨_, _, _, x, is, inside, above⟩
            · cases is
            · cases is
              refine owned_emptied h ?_
              rw [← covers_root (each x inside).1, ← covers_root above]
              exact there
          unfold targetAt
          simp only [hp, hr, hv, hty, hpar, hbase, capture, content, refers, hbelow, hb, ordinary, Bool.false_eq_true, ↓reduceIte]
        · unfold targetAt
          simp only [hp, hr, hv, hty, hpar, hbase, capture, content, refers, hbelow, ordinary, Bool.false_eq_true, ↓reduceIte]
  rw [same]
  exact at_

/-- Each place a reference holds is of the storage of its target's root, where that is no
parameter's referent. -/
theorem target_root {st : State σ} {v : SValuation} {s : Store} {t : RefTarget} {g : Held} {ty : σ.Ty}
    (ordinary : t.capture ≠ .plain → t.entriesLength = false)
    (at_ : targetAt σ st v s t g ty = true) {e : Place} (mem : e ∈ heldPlaces g) (own : st.formal? t.root = none)
    {p : Place} (place : v.place t.root = some p) : e.root = p.root := by
  obtain ⟨p', ver, baseTy, hp, _, _, _, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) at_ (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  rw [place] at hp
  cases hp
  obtain ⟨parent, q0, hpar, root, known⟩ := source_known ordinary source mem
  rw [unprojected own] at hpar
  obtain rfl : Held.ref p [] = parent := Option.some.inj hpar
  have selected : selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy (.ref p []) t.path = some q0 :=
    known.elim (fun known => known.selected) id
  rcases SavedPaths.selected_covers selected with ⟨_, _, is, above⟩ | ⟨_, _, _, _, is, _⟩
  · cases is
    rw [← root, covers_root above]
  · cases is

/-! ## The state after the acts of operands -/

/-- What the acts of operands leave of a state and its store: every value, each root's
version but of the roots they took, which had a value of their own, and each version's
type. -/
structure AfterTaken (act : ActId) (S T : State σ) (a b : Store) (v w : SValuation) : Prop where
  carried : Carried S T v w
  store : Emptied a b
  typed : ∀ r k ty, S.rootVer r = some k → S.tyOf k = some ty → ∃ k', T.rootVer r = some k' ∧ T.tyOf k' = some ty
  roots : ∀ r, T.rootVer r = S.rootVer r ∨
    (b.root? (Place.binding act r).root = none ∧ S.formal? r = none ∧ v.place r = some (Place.binding act r))

theorem steady_of {act : Act σ} (still : rooting act = false) :
    DescribeProof.RootsMade.keepsRoots act = true ∧ naming act = true := by
  cases act <;> first | exact ⟨rfl, rfl⟩ | (cases still; done)

theorem quiet_of {act : Act σ} (still : rooting act = false) (leaves : leavesStore act = true) : act.quiet = true := by
  cases act <;> first | rfl | (cases still; done) | (cases leaves; done)

/-- The acts of operands leave the state so. -/
theorem after_taken (laws : StateLaws σ) {names : List (String × String)} {act : ActId} {st : State σ}
    {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out)
    (each : EmptiesAll names acts) (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (own : ∀ pre post, acts = pre ++ post → ∀ x r, List.lookup x names = some r → (st.applyAll pre).formal? r = none)
    (placed_ : NamesPlaced names act st a prior) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      ∃ v, prior v ∧ CoversUnder σ st a v ∧ AfterTaken act st (st.applyAll acts) a.store b.store v w := by
  induction acts generalizing st a prior with
  | nil =>
    cases taken
    exact fun w holds covers => ⟨w, holds, covers, ⟨wf, wf, (Quiet.refl _).adds, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩,
      .refl _, fun _ k _ at_ type => ⟨k, at_, type⟩, fun _ => .inl rfl⟩
  | cons one acts ih =>
    obtain ⟨a', mid, head, rest⟩ := taken_split [one] taken
    change ActsTaken σ (st.perform one) acts a' b mid out at rest
    intro w holds covers
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨still, how⟩ := each one List.mem_cons_self
    obtain ⟨keeps, named⟩ := steady_of still
    have next := perform_addsWF laws (wellFormed_iff.1 wf) one formed.1
    have wf' : (st.perform one).WellFormed = true := wellFormed_iff.2 next.2
    have known_ : (st.perform one).known = st.known := (DescribeProof.RootsMade.act_from laws wf formed.1 keeps).known
    have formals : ∀ r, (st.perform one).formal? r = st.formal? r := fun r => by
      rw [Iterations.formal?_known wf', Iterations.formal?_known wf, known_]
    have each' : EmptiesAll names acts := fun x mem => each x (List.mem_cons_of_mem _ mem)
    have own' : ∀ pre post, acts = pre ++ post → ∀ x r, List.lookup x names = some r →
        ((st.perform one).applyAll pre).formal? r = none :=
      fun pre post eq => own (one :: pre) post (by rw [eq]; rfl)
    have unplaced_ : ∀ r, placed one ≠ some r := fun r =>
      FormsProof.unplaced (rootless_one still) r one List.mem_cons_self
    have placed' : NamesPlaced names act (st.perform one) a' mid := by
      intro u from_ _
      obtain ⟨v, holds, before, _⟩ := fromAct_keeps (from_one head u from_)
      obtain ⟨_, _, step⟩ := prepare_one head v holds before
      have same : ∀ r, a'.place r = a.place r := fun r => (act_keeps step).2.2 r (unplaced_ r)
      obtain ⟨bindings, constants⟩ := placed_ v holds before
      exact ⟨fun x r scope => (same r).trans (bindings x r scope), fun c => (same _).trans (constants c)⟩
    obtain ⟨u, from_, covers', after⟩ := ih rest each' wf' formed.2 own' placed' w holds covers
    obtain ⟨v, holds', before, inputs⟩ := fromAct_keeps (from_one head u from_)
    obtain ⟨batch, fresh, step⟩ := prepare_one head v holds' before
    obtain ⟨_, took, place⟩ := act_keeps step
    have place_ : u.place = v.place := by
      rw [covers'.2.1, before.2.1]
      exact funext fun r => place r (unplaced_ r)
    have carried : Carried st ((st.perform one).applyAll acts) v w := by
      refine ⟨wf, after.carried.after, next.1.trans after.carried.adds, after.carried.known.trans known_, fun y known => ?_,
        fun n mem => ?_, ?_, after.carried.place.trans place_⟩
      · have same := act_names laws wf formed.1 named known
        have known' : Known (st.perform one) y := by
          rcases known with known | known
          · exact .inl (has_of_sub next.1.nodes known)
          · exact .inr (by rw [same]; exact known)
        have canon : (st.perform one).canon y = st.canon y := by
          unfold State.canon
          rw [same]
        exact (after.carried.names y known').trans canon
      · have mem' := next.1.nodes n mem
        rw [inputs n mem, ← content_sub u wf wf' next.1.nodes n mem, after.carried.inputs n mem',
          content_sub w wf wf' next.1.nodes n mem]
      · rw [after.carried.took, covers'.1, took, before.1]
    have first : Emptied a.store a'.store ∧
        (∀ r k ty, st.rootVer r = some k → st.tyOf k = some ty →
          ∃ k', (st.perform one).rootVer r = some k' ∧ (st.perform one).tyOf k' = some ty) ∧
        ∀ r, (st.perform one).rootVer r = st.rootVer r ∨
          (a'.store.root? (Place.binding act r).root = none ∧ st.formal? r = none ∧
            v.place r = some (Place.binding act r)) := by
      rcases how with leaves | ⟨x, root, ver, scope, rfl⟩
      · have quiet := (perform_quiet laws (wellFormed_iff.1 wf) one formed.1 (quiet_of still leaves)).1
        refine ⟨?_, fun r k ty at_ type => ⟨k, by rw [quiet.rootVer]; exact at_, ?_⟩, fun r => .inl (quiet.rootVer r)⟩
        · rw [act_store step leaves (Rootless.within (rootless_one still) one List.mem_cons_self)]
          exact .refl _
        · rw [tyOf_cases wf wf' next.1.nodes (.inl (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ at_))))]
          exact type
      · have whole : st.formal? root = none := own [] _ rfl x root scope
        have placeRoot : a.place root = some (Place.binding act root) := (placed_ v holds' before).1 x root scope
        obtain ⟨p, h, _, at_, gives, put, _⟩ := step
        have known : (st.rootVer root).isSome = true := by
          rw [placeUnder_eq] at at_
          cases here_ : st.rootVer root with
          | some _ => rfl
          | none =>
            rw [here_] at at_
            split at at_
            · rename_i one two
              cases two
            · cases at_
        have where_ := whole_place (coversUnder_supply batch fresh before) whole known placeRoot
        rw [where_] at at_
        cases at_
        have none_ : h = none := gives
        subst none_
        have put : some (a.store.setRoot (Place.binding act root).root none) = some a'.store := put
        have store : a'.store = a.store.setRoot (Place.binding act root).root none := (Option.some.inj put).symm
        obtain ⟨old, old_⟩ := Option.isSome_iff_exists.1 known
        obtain ⟨ty, type⟩ := Writes.version_typed (wellFormed_iff.1 wf) old_
        obtain ⟨k, shape, _⟩ := Writes.write_shape (ver := ver) old_ type ([] : SPath) .consumed
        have performed : st.perform (.write root [] .consumed ver) = (st.addNode ver (.ver k) ty).setRoot root ver := shape
        have self : (st.perform (.write root [] .consumed ver)).rootVer root = some ver := by
          rw [performed]
          exact setRoot_rootVer_self _ _ _
        have others : ∀ r, r ≠ root → (st.perform (.write root [] .consumed ver)).rootVer r = st.rootVer r := by
          intro r other
          rw [performed, setRoot_rootVer_ne _ _ other, addNode_rootVer]
        have new : st.fresh ver = true := by
          cases new : st.fresh ver with
          | true => rfl
          | false =>
            have parts := formed.1
            simp [Act.formedIn, new] at parts
        have added : (⟨ver, .ver k, ty⟩ : SNode σ) ∈ (st.perform (.write root [] .consumed ver)).nodes := by
          rw [performed, setRoot_nodes, addNode_nodes _ _ _ _ (fresh_parts new).1]
          exact List.mem_cons_self
        refine ⟨by rw [store]; exact .take _ _, fun r k' ty' at_ type' => ?_, fun r => ?_⟩
        · by_cases same : r = root
          · subst same
            rw [old_] at at_
            cases at_
            rw [type] at type'
            cases type'
            exact ⟨ver, self, Extend.tyOf_of_node? (node?_of_mem (wf_parts wf').1 added)⟩
          · refine ⟨k', by rw [others r same]; exact at_, ?_⟩
            rw [tyOf_cases wf wf' next.1.nodes (.inl (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ at_))))]
            exact type'
        · by_cases same : r = root
          · subst same
            refine .inr ⟨by rw [store]; exact Store.root?_setRoot_self _ _ _, whole, ?_⟩
            rw [before.2.1]
            exact placeRoot
          · exact .inl (others r same)
    obtain ⟨store, typed, roots⟩ := first
    refine ⟨v, holds', before, carried, store.trans after.store, fun r k ty at_ type => ?_, fun r => ?_⟩
    · obtain ⟨k1, at1, type1⟩ := typed r k ty at_ type
      exact after.typed r k1 ty at1 type1
    · rcases after.roots r with same | ⟨gone, own_, at_⟩
      · rcases roots r with same' | ⟨gone, own_, at_⟩
        · exact .inl (same.trans same')
        · refine .inr ⟨?_, own_, at_⟩
          rcases after.store.roots (Place.binding act r).root with kept | gone'
          · rw [kept]
            exact gone
          · exact gone'
      · exact .inr ⟨gone, by rw [← formals r]; exact own_, by rw [← place_]; exact at_⟩

namespace AfterTaken

variable {act : ActId} {S T : State σ} {a b : Store} {v w : SValuation}

/-- The reference selects the target it did, which leads to the places it holds. -/
theorem source_after (h : AfterTaken act S T a b v w) {ref : String} (known : Known S ref)
    (has_ : S.has (S.canon ref) = true) {held : Held} {ty : σ.Ty} (selected : SelectedSource σ S v a ref held ty)
    (ordinary : ∀ t, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t] →
      t.capture ≠ .plain → t.entriesLength = false)
    {e : Place} (mem : e ∈ heldPlaces held) (there : (b.root? e.root).isSome = true) :
    SelectedSource σ T w b ref held ty := by
  have before : ∀ n, S.targetsOf n (S.canon ref) = S.targetsOf n ref := fun n =>
    targets_canon n (canon_of_has h.carried.before has_)
  have after : ∀ n, T.targetsOf n (S.canon ref) = T.targetsOf n ref := fun n => by
    rw [← h.carried.names ref known]
    exact targets_canon n (by rw [h.carried.names ref known]; exact h.carried.self has_)
  have back : ∀ t, (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [t] →
      t.capture ≠ .plain → t.entriesLength = false := fun t one => ordinary t (by rw [← filter_carried h.carried known has_]; exact one)
  have moved : SelectedSource σ T w a (S.canon ref) held ty := by
    refine ClauseReads.selected_move h.carried.before h.carried.before h.carried.after (fun _ inside => inside)
      h.carried.adds.nodes rfl h.carried.known h.carried.inputs h.carried.took h.carried.place has_
      (fun t _ k ty' at_ type => h.typed t.root k ty' at_ type) (u := v) ?_
    unfold SelectedSource at selected ⊢
    rw [before]
    exact selected
  unfold SelectedSource at moved ⊢
  rw [after] at moved
  obtain ⟨t, one, leads⟩ := moved
  exact ⟨t, one, targetAt_emptied h.store (back t one) leads mem there⟩

/-- Its input at a join is kept. -/
theorem kept_after (h : AfterTaken act S T a b v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true)
    (kept : TargetKept σ S v ref) : TargetKept σ T w ref := by
  intro t one
  rw [filter_carried h.carried known has_] at one
  have before := kept t one
  unfold InputsKept at before ⊢
  rw [h.carried.adds.joins]
  exact before

/-- The root of its target still has the version it had. -/
theorem root_after (h : AfterTaken act S T a b v w) {t : RefTarget}
    (ordinary : t.capture ≠ .plain → t.entriesLength = false) {held : Held} {ty : σ.Ty}
    (leads : targetAt σ S v a t held ty = true) {e : Place} (mem : e ∈ heldPlaces held)
    (there : (b.root? e.root).isSome = true) : T.rootVer t.root = S.rootVer t.root := by
  rcases h.roots t.root with same | ⟨gone, own, at_⟩
  · exact same
  · rw [target_root ordinary leads mem own at_, gone] at there
    cases there

/-- It lies within what its target names. -/
theorem within_after (h : AfterTaken act S T a b v w) {t : RefTarget} {held : Held} {ty : σ.Ty}
    (leads : targetAt σ S v a t held ty = true) {e : Place} (mem : e ∈ heldPlaces held)
    (there : (b.root? e.root).isSome = true) {x : String} (has_ : S.has x = true)
    (within : heldWithin σ S v t x = true) : heldWithin σ T w t x = true := by
  rw [heldWithin_carried h.carried has_ t (h.root_after (fun _ => heldWithin_ordinary within) leads mem there)]
  exact within

end AfterTaken

end FormsProof

end Kernel
