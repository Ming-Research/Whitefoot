module

public import Whitefoot.DescribeProof.BindingEntry
public import Whitefoot.DescribeProof.CalleeEnds.Derived
public import Whitefoot.DescribeProof.ClauseReads.AtState
public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.DescribeProof.Expressions.Arguments
public import Whitefoot.DescribeProof.HeldReferences.Read

/-!
# A binding's actual is entered as its formal is (FN-4, REL-6, #2267)

An accepted binding derives, in the state of the formal's entry, what one call
of the actual on the formal's parameters owes. An activation that enters the
formal at an arrival hands the same values to the actual, each to the parameter
at the same position (`Follows`). So the actual's requirements and the type
invariants of its parameters hold at the arrival that follows
(`BoundActual.entered`), by the lemmas that serve a direct call
(`EntryFrame.arrival_clauses`). No premise says that the actual meets its
formal: the binding's judgment gives it.
-/

@[expose] public section


namespace Kernel.BoundActual

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs DescribeProof ClauseReads

variable {σ : StateSetting}

/-! ## What the name of an argument reads -/

/-- The name `x` stands for the version `ver` as it is: it has its type, and
the targets of a reference it holds. -/
structure Reads (st : State σ) (x ver : String) : Prop where
  value : st.has (st.canon x) = true
  version : st.has ver = true
  type : st.tyOf (st.canon x) = st.tyOf ver
  targets : st.targetsOf st.nodes.length (st.canon x) = st.targetsOf st.nodes.length ver

theorem Reads.step (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name root : String}
    (formed : (Act.read name root [] : Act σ).formedIn st = true) {x ver : String} (reads : Reads st x ver) :
    Reads (st.perform (.read name root [])) x ver := by
  have quiet := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have wT := quiet.2.wellFormed
  have sub := quiet.1.adds.nodes
  have same := canon_step laws wf formed reads.value
  refine ⟨?_, quiet.1.adds.kept.has reads.version, ?_, ?_⟩
  · rw [same]
    exact quiet.1.adds.kept.has reads.value
  · rw [same]
    exact (tyOf_cases wf wT sub (.inl reads.value)).trans
      (reads.type.trans (tyOf_cases wf wT sub (.inl reads.version)).symm)
  · rw [same]
    exact (targets_in wf wT sub reads.value).trans (reads.targets.trans (targets_in wf wT sub reads.version).symm)

/-- The read of a whole root of the function's own names its version. -/
theorem read_reads (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name root ver : String}
    (formed : (Act.read name root [] : Act σ).formedIn st = true) (own : st.formal? root = none)
    (at_ : st.rootVer root = some ver) : Reads (st.perform (.read name root [])) name ver := by
  have quiet := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have wT := quiet.2.wellFormed
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨fresh, captured⟩, _⟩ := formed'
  unfold State.capturePath at captured
  rw [Bool.and_eq_true] at captured
  obtain ⟨ty, hs⟩ := Option.isSome_iff_exists.1 captured.1
  obtain ⟨ver', t, hr, ht, hp⟩ := versionType_spec hs
  obtain rfl := Option.some.inj (at_.symm.trans hr)
  obtain ⟨n, mem, named, typed, _, kinds⟩ := readPlace_found laws (readable_of_wf wf) (fresh_parts fresh).1
    (fresh_alias fresh) hr (ty := ty) (path := []) (by rw [ht]; exact hp)
  change n ∈ (st.perform (.read name root [])).nodes at mem
  change n.name = (st.perform (.read name root [])).canon name at named
  have reads : HoldsRead (st.perform (.read name root [])) ver [] n := by
    rcases kinds with ⟨no, _⟩ | ⟨_, ⟨_, reads⟩ | ⟨ref, projects, _⟩⟩
    · rw [versionRead_none [] own] at no
      cases no
    · exact reads
    · unfold State.projectionOf at projects
      rw [own] at projects
      cases projects
  refine ⟨?_, quiet.1.adds.kept.has (has_of_isVer (root_isVer (wellFormed_iff.1 wf) at_)), ?_, ?_⟩
  · rw [← named]
    exact StateProof.has_of_mem mem
  · rw [← named, StateProof.tyOf_of_mem (wf_parts wT).1 mem, typed, quiet.1.adds.kept.tyOf t ht]
    exact hp.symm
  · rw [← named]
    exact ReadKey.targets_read wT mem reads

/-- After reads of whole roots of the function's own, each name stands for its
root's version. -/
theorem reads_all (laws : StateLaws σ) : ∀ (xs : List (String × String)) {st : State σ}, st.WellFormed = true →
    st.actsFormed (xs.map fun x => .read x.1 x.2 []) = true → (∀ x ∈ xs, st.formal? x.2 = none) →
    (∀ x ver, Reads st x ver → Reads (st.applyAll (xs.map fun x => .read x.1 x.2 [])) x ver) ∧
      ∀ x ∈ xs, ∀ ver, st.rootVer x.2 = some ver → Reads (st.applyAll (xs.map fun x => .read x.1 x.2 [])) x.1 ver
  | [], _, _, _, _ => ⟨fun _ _ h => h, fun _ h => nomatch h⟩
  | (name, root) :: xs, st, wf, formed, own => by
    have formed : ((Act.read name root [] : Act σ).formedIn st &&
        (st.perform (.read name root [])).actsFormed (xs.map fun x => .read x.1 x.2 [])) = true := formed
    obtain ⟨first, others⟩ := Bool.and_eq_true_iff.1 formed
    have quiet := perform_quiet laws (wellFormed_iff.1 wf) _ first rfl
    obtain ⟨old, new⟩ := reads_all laws xs quiet.2.wellFormed others fun x mem => by
      rw [quiet.1.formal? x.2]
      exact own x (List.mem_cons_of_mem _ mem)
    refine ⟨fun x ver reads => old x ver (reads.step laws wf first), fun x mem ver at_ => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact old _ _ (read_reads laws wf first (own _ List.mem_cons_self) at_)
    · exact new x mem ver ((quiet.1.rootVer x.2).trans at_)

/-- Each argument of the call stands for the version the formal's entry has of
its parameter. -/
theorem argument_reads (laws : StateLaws σ) {b : BoundActual σ} (formed : b.formal.formed = true)
    (acts : (stateAtEntry σ b.formal).actsFormed b.acts = true) {p : String × σ.Ty × Bool} {y : String} {i : Nat}
    (mem : ((p, y), i) ∈ b.pairs) : Reads b.called (b.argument i) (entryVerName p.1) := by
  have quiet := raw_entry_state laws formed
  have reads : b.acts = (b.pairs.map fun x => (b.argument x.2, x.1.1.1)).map fun x => Act.read x.1 x.2 [] := by
    unfold BoundActual.acts
    rw [List.map_map]
    exact List.map_congr_left fun ⟨⟨⟨_, _⟩, _⟩, _⟩ _ => rfl
  unfold BoundActual.called
  rw [reads] at acts ⊢
  have own : ∀ x ∈ b.pairs.map (fun x => (b.argument x.2, x.1.1.1)), (stateAtEntry σ b.formal).formal? x.2 = none := by
    intro x mem
    obtain ⟨⟨⟨⟨z, ty, isRef⟩, other⟩, j⟩, listed, rfl⟩ := List.mem_map.1 mem
    rw [quiet.1.formal?]
    exact formal?_of_name (entryRoots_names_param formed (pair_formal listed))
  refine (reads_all laws _ quiet.2.wellFormed acts own).2 (b.argument i, p.1)
    (List.mem_map.2 ⟨((p, y), i), mem, rfl⟩) _ ?_
  obtain ⟨x, ty, isRef⟩ := p
  exact (quiet.1.rootVer x).trans (entryRoots_rootVer_param formed (pair_formal mem))

/-- An argument that holds a reference selects what the store names by it. -/
theorem argument_selected (laws : StateLaws σ) {b : BoundActual σ}
    (acts : (stateAtEntry σ b.formal).actsFormed b.acts = true) {a : ArrivalAt σ}
    (arrival : BindingArrival σ b.formal a) {v : SValuation} (covers : CoversUnder σ b.called a v)
    (quiet : QuietWF (entryRoots σ b.formal) b.called) {x : String} {ty rty : σ.Ty} {y : String} {i : Nat}
    (mem : (((x, ty, true), y), i) ∈ b.pairs) (referent : σ.referent ty = some rty) {p : Place} {h : Held}
    (place : a.place x = some p) (held : a.store.get? p = some h) :
    SelectedSource σ b.called v a.store (b.argument i) h rty := by
  have formed := arrival.1
  have param := pair_formal mem
  have roots := entryRoots_wellFormed laws formed
  have wT := quiet.2.wellFormed
  have sub := quiet.1.adds.nodes
  have node : (⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩ : SNode σ) ∈ (entryRoots σ b.formal).nodes :=
    entryRoots_node_of formed param (by simp [paramNodes, referent])
  have node' : (⟨"&" ++ x, .val (paramRef σ b.formal x), ty⟩ : SNode σ) ∈ (entryRoots σ b.formal).nodes :=
    entryRoots_node_of formed param (by simp [paramNodes, referent])
  have node'' : (⟨entryVerName (referentName x), .ver .base, rty⟩ : SNode σ) ∈ (entryRoots σ b.formal).nodes :=
    entryRoots_node_of formed param (by simp [paramNodes, referent])
  obtain ⟨p', h', place', held', _, _, refs⟩ := arrival.2.2.2.1 x ty true param
  obtain rfl := Option.some.inj (place.symm.trans place')
  obtain rfl := Option.some.inj (held.symm.trans held')
  obtain ⟨_, q, rty', led, referent', captured⟩ := refs rfl
  obtain rfl := Option.some.inj (referent.symm.trans referent')
  have reads := argument_reads laws formed acts mem
  have own : b.called.formal? x = none := by
    rw [quiet.1.formal?]
    exact formal?_of_name (entryRoots_names_param formed param)
  have root : (x, entryVerName x) ∈ b.called.roots := by
    rw [quiet.1.roots]
    exact entryRoots_root_param formed param
  have whole : contentIn (evalAll σ v b.called) (entryVerName x) = some h :=
    (HeldReferences.ordinary_held covers root own place).1.symm.trans held
  have whole' : contentIn (evalAll σ v (entryRoots σ b.formal)) (entryVerName x) = some h :=
    (content_sub v roots wT sub _ node).symm.trans whole
  have content' : contentIn (evalAll σ v (entryRoots σ b.formal)) ("&" ++ x) = some h :=
    (StateProof.entry_content laws formed v node).symm.trans whole'
  have content : contentIn (evalAll σ v b.called) ("&" ++ x) = some h :=
    (content_sub v roots wT sub _ node').trans content'
  have version : b.called.rootVer (referentName x) = some (entryVerName (referentName x)) :=
    (quiet.1.rootVer _).trans (entryRoots_rootVer_ref formed param)
  refine ⟨paramTarget σ b.formal x, ?_, paramTarget_at (by rw [covers.2.1]; exact led) version
    (root_isVer quiet.2 version) ((tyOf_cases roots wT sub (.inl (StateProof.has_of_mem node''))).trans
      (entry_tyOf laws formed node'')) (laws.same_ty_refl rty)
    (param_projection ((quiet.1.formal? _).trans (entry_formal formed param).2)) content captured _⟩
  rw [← CallReads.targetsOf_canon (Growing.canon_of_has wT reads.value), reads.targets,
    targets_in roots wT sub (x := entryVerName x) (StateProof.has_of_mem node), entry_ref_targets formed param referent]
  simp [RefTarget.selected, paramTarget, SValuation.holds, choiceHolds]

/-! ## The call's arguments, by position -/

/-- A parameter of the actual is passed the formal's parameter at one position. -/
theorem pair_unique {b : BoundActual σ} (once : b.declared.params.Nodup) {p p' : String × σ.Ty × Bool} {y : String}
    {i i' : Nat} (one : ((p, y), i) ∈ b.pairs) (other : ((p', y), i') ∈ b.pairs) : p = p' ∧ i = i' := by
  have first : (b.formal.params.zip b.declared.params)[i]? = some (p, y) := List.mk_mem_zipIdx_iff_getElem?.1 one
  have second : (b.formal.params.zip b.declared.params)[i']? = some (p', y) := List.mk_mem_zipIdx_iff_getElem?.1 other
  have at_ := (List.getElem?_zip_eq_some.1 first).2
  have at' := (List.getElem?_zip_eq_some.1 second).2
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 at_
  obtain rfl := (List.Nodup.getElem?_inj lt once).mp (at_.trans at'.symm)
  exact ⟨congrArg Prod.fst (Option.some.inj (first.symm.trans second)), rfl⟩

theorem value_pair {b : BoundActual σ} {y z : String} (passed : b.call.values.lookup y = some z) :
    ∃ p i, ((p, y), i) ∈ b.pairs ∧ z = b.argument i ∧ p.2.2 = false := by
  obtain ⟨⟨⟨p, y'⟩, i⟩, mem, is⟩ := List.mem_filterMap.1 (StateProof.mem_of_lookup _ passed)
  dsimp only at is
  cases flag : p.2.2 with
  | true =>
    rw [flag] at is
    cases is
  | false =>
    rw [flag] at is
    cases is
    exact ⟨p, i, mem, rfl, flag⟩

theorem ref_pair {b : BoundActual σ} {y z : String} (passed : b.call.refs.lookup y = some z) :
    ∃ p i, ((p, y), i) ∈ b.pairs ∧ z = b.argument i ∧ p.2.2 = true := by
  obtain ⟨⟨⟨p, y'⟩, i⟩, mem, is⟩ := List.mem_filterMap.1 (StateProof.mem_of_lookup _ passed)
  dsimp only at is
  cases flag : p.2.2 with
  | false =>
    rw [flag] at is
    cases is
  | true =>
    rw [flag] at is
    cases is
    exact ⟨p, i, mem, rfl, flag⟩

/-! ## The arrival that follows -/

/-- The arrival `a'` enters the actual with what `a` enters the formal with:
each parameter holds the value of the formal's parameter at its position, a
reference leads where that one does, and the two stores agree at what the
references name and at the constants. -/
structure Follows (b : BoundActual σ) (a a' : ArrivalAt σ) : Prop where
  same : a'.entry = a'.store
  placed : ∀ p y i, ((p, y), i) ∈ b.pairs → ∀ q h, a.place p.1 = some q → a.store.get? q = some h →
    ∃ q', a'.place y = some q' ∧ a'.store.get? q' = some h ∧
      (p.2.2 = true → σ.refValid a.history q.root = true → σ.refValid a'.history q'.root = true)
  referents : ∀ p y i, ((p, y), i) ∈ b.pairs → p.2.2 = true → a'.place (referentName y) = a.place (referentName p.1)
  kept : ∀ p y i, ((p, y), i) ∈ b.pairs → ∀ q h, a.place p.1 = some q → a.store.get? q = some h →
    ∀ r ∈ heldPlaces h, a.store.get? r = a'.store.get? r
  constants : ∀ x ty k, σ.constant x = some (ty, k) →
    a.store.get? ⟨.constant x, []⟩ = a'.store.get? ⟨.constant x, []⟩

/-- What the arrival's store holds of a parameter; the default is never read. -/
def heldOf (a : ArrivalAt σ) (x : String) : Held :=
  ((a.place x).bind a.store.get?).getD (.ref ⟨.constant "", []⟩ [])

theorem declared_once {b : BoundActual σ} (unread : b.unread = none)
    (names : b.declared.params = b.declared.contract.params) : b.declared.params.Nodup := by
  obtain ⟨_, _, _, call, _⟩ := read_formed unread
  unfold CallInfo.formedIn at call
  have parts := (Bool.and_eq_true_iff.1 call).1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, once⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := parts
  rw [names]
  exact of_decide_eq_true once

/-- The state at the call covers an arrival of the formal's entry, and what the
call passes is what the store holds of the formal's parameters, each of its
type. -/
theorem arguments (laws : StateLaws σ) {b : BoundActual σ} (unread : b.unread = none)
    (names : b.declared.params = b.declared.contract.params) {a : ArrivalAt σ} (arrival : BindingArrival σ b.formal a) :
    ∃ v params, CoversUnder σ b.called a v ∧ QuietWF (entryRoots σ b.formal) b.called ∧
      ReturnArgs σ b.called b.call v params ∧
      ∀ e ∈ params, ∃ p i q, ((p, e.name), i) ∈ b.pairs ∧ a.place p.1 = some q ∧
        a.store.get? q = some e.held ∧ e.ty = p.2.1 := by
  obtain ⟨_, formed, acts, call, _⟩ := read_formed unread
  obtain ⟨v, covers, quiet, stands⟩ := called_covers laws acts arrival
  have wf := quiet.2.wellFormed
  have args : b.call.argumentsFormed b.called = true := by
    unfold CallInfo.formedIn at call
    exact (Bool.and_eq_true_iff.1 call).1
  have once := declared_once unread names
  have passes : ∀ p y i, ((p, y), i) ∈ b.pairs → ∃ q h, a.place p.1 = some q ∧ a.store.get? q = some h ∧
      heldOf a p.1 = h ∧ h.targets.isSome = p.2.2 := by
    rintro ⟨x, ty, isRef⟩ y i mem
    obtain ⟨q, h, place, held, _, owned, refs⟩ := arrival.2.2.2.1 x ty isRef (pair_formal mem)
    refine ⟨q, h, place, held, ?_, ?_⟩
    · show ((a.place x).bind a.store.get?).getD _ = h
      rw [place, Option.bind_some, held]
      rfl
    · cases isRef with
      | false =>
        obtain ⟨w, rfl⟩ := owned rfl
        rfl
      | true =>
        obtain ⟨_, _, _, _, _, captured⟩ := refs rfl
        cases h with
        | owned w => cases captured
        | ref _ _ => rfl
        | range _ _ _ => rfl
  -- What the call passes is what the store holds of the formal's parameters.
  obtain ⟨params, returns, mem⟩ := Arguments.return_args (σ := σ) (st := b.called) (v := v) (info := b.call) laws
    (ps := b.pairs.map fun x => (x.1.2, [], b.argument x.2, x.1.1.2.2))
    (hs := b.pairs.map fun x => heldOf a x.1.1.1)
    (by rw [List.filterMap_map]; exact congrArg (b.pairs.filterMap ·) (funext fun ⟨⟨_, _⟩, _⟩ => rfl))
    (by rw [List.filterMap_map]; exact congrArg (b.pairs.filterMap ·) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)) args
    (by rw [List.length_map, List.length_map])
    (fun p h mem => by
      rw [List.zip_map'] at mem
      obtain ⟨⟨⟨p, y⟩, i⟩, listed, is⟩ := List.mem_map.1 mem
      cases is
      obtain ⟨q, h, place, held, is, _⟩ := passes p y i listed
      obtain ⟨content, _, t, type, typed⟩ := stands p y i listed q h place held
      refine ⟨t, type, ?_, ?_⟩
      · show contentIn (evalAll σ v b.called) (b.called.canon (b.argument i)) = some (heldOf a p.1)
        rw [is]
        exact content
      · show typedHeld σ (heldOf a p.1) t = true
        rw [is]
        exact typed)
    (fun p h mem => by
      rw [List.zip_map'] at mem
      obtain ⟨⟨⟨p, y⟩, i⟩, listed, is⟩ := List.mem_map.1 mem
      cases is
      obtain ⟨_, _, _, _, is, kind⟩ := passes p y i listed
      show (heldOf a p.1).targets.isSome = p.2.2
      rw [is]
      exact kind)
  have each : ∀ e ∈ params, ∃ p i q, ((p, e.name), i) ∈ b.pairs ∧ a.place p.1 = some q ∧
      a.store.get? q = some e.held ∧ e.ty = p.2.1 := by
    intro e he
    have one := mem e he
    rw [List.map_map, List.zip_map'] at one
    obtain ⟨⟨⟨p, y⟩, i⟩, listed, is⟩ := List.mem_map.1 one
    have named : y = e.name := congrArg Prod.fst is
    have same : heldOf a p.1 = e.held := congrArg Prod.snd is
    subst named
    obtain ⟨q, h, place, held, is, _⟩ := passes p _ i listed
    have same : h = e.held := is.symm.trans same
    refine ⟨p, i, q, listed, place, by rw [← same]; exact held, ?_⟩
    obtain ⟨z, g⟩ := (EntryFrame.given args returns).2 e he
    have argument : z = b.argument i := by
      have passed := g.passed
      unfold CallInfo.passed at passed
      cases value : b.call.values.lookup e.name with
      | some z' =>
        rw [value] at passed
        obtain ⟨p', i', mem', is, _⟩ := value_pair value
        rw [(pair_unique once listed mem').2, ← is]
        exact (Option.some.inj (show some z' = some z from passed)).symm
      | none =>
        rw [value] at passed
        obtain ⟨p', i', mem', is, _⟩ := ref_pair (show b.call.refs.lookup e.name = some z from passed)
        rw [(pair_unique once listed mem').2, ← is]
    have reads := argument_reads laws formed acts listed
    have type := g.type
    rw [argument, reads.type] at type
    obtain ⟨x, ty, isRef⟩ := p
    have node : ∃ k, (⟨entryVerName x, .ver k, ty⟩ : SNode σ) ∈ (entryRoots σ b.formal).nodes := by
      have param := pair_formal listed
      cases isRef with
      | false => exact ⟨_, entryRoots_node_of formed param (n := ⟨entryVerName x, .ver .base, ty⟩) (by simp [paramNodes])⟩
      | true =>
        obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.1 ((params_apart formed).2.2 _ param).2
        exact ⟨_, entryRoots_node_of formed param (n := ⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩)
          (by simp [paramNodes, hrty])⟩
    obtain ⟨k, node⟩ := node
    have typed : b.called.tyOf (entryVerName x) = some ty :=
      (tyOf_cases (entryRoots_wellFormed laws formed) wf quiet.1.adds.nodes (.inl (StateProof.has_of_mem node))).trans
        (entry_tyOf laws formed node)
    exact Option.some.inj (type.symm.trans typed)
  exact ⟨v, params, covers, quiet, returns, each⟩

/-- **What an accepted binding gives at the entry of its actual.** Where an
arrival enters the formal, one that follows it enters the actual with each
parameter as its declaration says, its requirements met and its parameters'
type invariants held. `names` and `ranges` say that the two declarations are
read from one signature, parameter by parameter. -/
theorem entered (laws : StateLaws σ) (read : EntryFrame.Read σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) {b : BoundActual σ} (unread : b.unread = none)
    (before : callRejection derives (some (stateAtEntry σ b.formal)) b.acts b.call = none)
    (names : b.declared.params = b.declared.contract.params) {next : EntrySig σ}
    (entered : EntryFrame.Entered next b.call)
    (ranges : ∀ p y i, ((p, y), i) ∈ b.pairs → next.ranges.lookup y = b.formal.ranges.lookup p.1)
    {a a' : ArrivalAt σ} (arrival : BindingArrival σ b.formal a) (follows : Follows b a a') (folds : StoresFold a)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (counted : ∀ p h, a.store.get? p = some h → h.counted) :
    ParametersGiven σ next a' ∧
      (∀ s ∈ next.contract.requires, Holds σ.toRelSetting (entryFrame σ next a') s) ∧
      InvariantsAtEntry σ next a' := by
  obtain ⟨_, formed, acts, call, _⟩ := read_formed unread
  obtain ⟨v, params, covers, quiet, returns, each⟩ := arguments laws unread names arrival
  have wf := quiet.2.wellFormed
  have args : b.call.argumentsFormed b.called = true := by
    unfold CallInfo.formedIn at call
    exact (Bool.and_eq_true_iff.1 call).1
  have once := declared_once unread names
  have arrived : EntryFrame.Arrived params next a' := by
    refine ⟨follows.same, fun e he => ?_, fun e he rty referent => ?_⟩
    · obtain ⟨⟨x, ty, isRef⟩, i, q, listed, place, held, type⟩ := each e he
      obtain ⟨q', place', held', valid⟩ := follows.placed _ _ _ listed q _ place held
      refine ⟨q', place', held', fun refers => ?_⟩
      have param := pair_formal listed
      have kind : (σ.referent ty).isSome = isRef := ((params_apart formed).2.2 _ param).2
      have type : e.ty = ty := type
      have isTrue : isRef = true := by
        rw [← kind, ← type]
        exact refers
      obtain ⟨p, h, atP, _, _, _, refs⟩ := arrival.2.2.2.1 x ty isRef param
      obtain rfl := Option.some.inj (place.symm.trans atP)
      exact valid isTrue (refs isTrue).1
    · obtain ⟨⟨x, ty, isRef⟩, i, q, listed, place, held, type⟩ := each e he
      have param := pair_formal listed
      have kind : (σ.referent ty).isSome = isRef := ((params_apart formed).2.2 _ param).2
      have type : e.ty = ty := type
      rw [type] at referent
      have isTrue : isRef = true := by
        rw [← kind, referent]
        rfl
      obtain ⟨p, h, atP, got, _, _, refs⟩ := arrival.2.2.2.1 x ty isRef param
      obtain rfl := Option.some.inj (place.symm.trans atP)
      obtain rfl := Option.some.inj (held.symm.trans got)
      obtain ⟨_, r, rty', led, referent', captured⟩ := refs isTrue
      obtain rfl := Option.some.inj (referent.symm.trans referent')
      refine ⟨r, (follows.referents _ _ _ listed isTrue).trans led, ?_⟩
      rw [ranges _ _ _ listed]
      rw [arrival.2.1] at captured
      exact EntryFrame.captured_agree (fun r hr => follows.kept _ _ _ listed q _ place held r hr) captured
  have apart : b.called.bindingsApart (b.called.names.map (·.1)) = true := by
    unfold State.bindingsApart
    refine List.all_eq_true.2 fun t ht => ?_
    obtain ⟨x, hx, rfl⟩ := mem_valueReads ht
    obtain ⟨⟨z, r⟩, hz, is⟩ := List.mem_map.1 hx
    have is : z = x := is
    subst is
    rw [quiet.1.names, (entryRoots_shape formed).names] at hz
    obtain ⟨q, hq, is⟩ := List.mem_map.1 hz
    have is : q.1 = z := congrArg Prod.fst is
    subst is
    exact ((params_apart formed).2.2 q (List.mem_reverse.1 hq)).1
  have derived : rejectAt (stateDerivation σ derives) (callArgView b.called b.call).1 b.call.site
      (b.call.owed (callArgView b.called b.call).2) = none := by
    have h := before
    simp only [callRejection] at h
    exact h
  exact ⟨EntryFrame.parameters_given args returns entered arrived, EntryFrame.clauses_split entered.formed
    (EntryFrame.arrival_clauses laws read sound wf covers folds stand apart args entered derived returns arrived
      (fun e he r hr => by
        obtain ⟨p, i, q, listed, place, held, _⟩ := each e he
        exact follows.kept p _ i listed q _ place held r hr)
      follows.constants
      (fun e he r rty refs referent _ => by
        obtain ⟨p, i, q, listed, place, held, type⟩ := each e he
        obtain ⟨p', i', mem', is, isRef⟩ := ref_pair refs
        obtain ⟨rfl, rfl⟩ := pair_unique once listed mem'
        subst is
        obtain ⟨x, ty, ref⟩ := p
        have isRef : ref = true := isRef
        subst isRef
        exact argument_selected laws acts arrival covers quiet listed (by rw [← show e.ty = ty from type]; exact referent)
          place held)
      fun e he => by
        obtain ⟨_, _, q, _, _, held, _⟩ := each e he
        exact counted q _ held)⟩

end Kernel.BoundActual
