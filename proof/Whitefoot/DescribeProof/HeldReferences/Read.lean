module

public import Whitefoot.DescribeProof.HeldReferences.Named

/-!
# The names of values that an act reads or adds

A reference is the content of a whole root, since no part of a value is one [TYPE-8]. So a
read that names a reference names what its root's version holds, and selects the target that
version does (`named_read`).

An act that gives a reference a name adds other nodes beside it: a run's length, the state
an atomic statement opens, and what the fact of a formation measures. None of them is a
reference whose places the state knows (`new_tracked`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs ReferencesSelect ClauseReads

variable {σ : StateSetting}

/-- What a path selects for some step is no reference. -/
theorem path_no_referent (laws : StateLaws σ) : ∀ {path : SPath} {ty el : σ.Ty}, pathTy σ ty path = some el →
    path ≠ [] → σ.referent el = none
  | [], _, _, _, ne => absurd rfl ne
  | s :: rest, ty, el, h, _ => by
    by_cases e : rest = []
    · subst e
      cases s with
      | field f =>
        simp only [pathTy] at h
        obtain ⟨⟨i, t⟩, part, eq⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl : t = el := Option.some.inj eq
        exact laws.part_plain ty t (.inl ⟨f, i, part⟩)
      | payload vn f =>
        simp only [pathTy] at h
        obtain ⟨⟨i, t⟩, part, eq⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl : t = el := Option.some.inj eq
        exact laws.part_plain ty t (.inr (.inl ⟨vn, f, i, part⟩))
      | index i =>
        simp only [pathTy] at h
        obtain ⟨t, part, eq⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl : t = el := Option.some.inj eq
        exact laws.part_plain ty t (.inr (.inr part))
    · rw [pathTy_cons] at h
      obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact path_no_referent laws h e

/-- The kinds of value nodes that are no reference whose places the state knows. -/
def Silent : NodeKind → Prop
  | .val .own | .val (.slot ..) | .val (.extent _) | .val (.measure ..) => True
  | _ => False

theorem unknown_of_silent {T : State σ} (wT : T.WellFormed = true) {n : SNode σ} (mem : n ∈ T.nodes)
    (silent : Silent n.kind) : T.placesKnown n.name = false := by
  unfold State.placesKnown
  cases T.nodes.length with
  | zero => rfl
  | succ k =>
    unfold State.targetsKnown
    rw [canon_of_has wT (has_of_mem mem), node?_of_mem (wellFormed_iff.1 wT).nodup mem]
    obtain ⟨name, kind, ty⟩ := n
    dsimp only at silent ⊢
    cases kind with
    | ver _ => cases silent
    | val sv => cases sv <;> first | rfl | cases silent

theorem tracked_unknown {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {x : String}
    (none_ : st.placesKnown x = false) : Tracked σ st v s A x := by
  intro _ _ _ _ _ _ known
  rw [none_] at known
  cases known

/-! ## A read of a root -/

/-- The version of a root that holds a reference whose places the state knows is an
ordinary root's, and its binding holds the reference. -/
theorem version_held {S : State σ} {u : SValuation} {a : ArrivalAt σ} {A : Place → σ.Ty → Prop} (cover : CoversUnder σ S a u)
    {track : String → Prop} (al : AliveWith σ S u a A track) {root ver : String} (hr : S.rootVer root = some ver) {ty rty : σ.Ty} (ht : S.tyOf ver = some ty)
    (ref : σ.referent ty = some rty) (known : S.placesKnown ver = true) {h : Held}
    (content : contentIn (evalAll σ u S) ver = some h) :
    S.formal? root = none ∧ h.targets.isSome = true ∧ ∃ p, a.place root = some p ∧ a.store.get? p = some h := by
  have mem := mem_of_lookup _ hr
  have some_ : (σ.referent ty).isSome = true := by rw [ref]; rfl
  cases formal : S.formal? root with
  | some d =>
    rw [al.clean root ver ty mem (.inl (by rw [formal]; rfl)) ht some_] at known
    cases known
  | none =>
    obtain ⟨p, at_, _⟩ := cover.2.2.2.1 (root, ver) mem
    refine ⟨rfl, ?_, p, at_, (ordinary_held cover mem formal at_).1.trans content⟩
    cases h with
    | owned x => exact absurd content (al.refers root ver ty mem ht some_ known x)
    | ref _ _ => rfl
    | range _ _ _ => rfl

theorem read_source_version (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name root : String} {path : SPath}
    (formed : (Act.read name root path : Act σ).formedIn S = true) {u w : SValuation}
    (output : ActOutput S (.read name root path) u w) :
    let T := S.perform (.read name root path)
    let x := T.canon name
    (T.has x = true ∧ T.isVal x = true) ∧ ∀ h t ty, contentIn (evalAll σ w T) x = some h → T.tyOf x = some t →
      σ.referent t = some ty → T.placesKnown x = true →
      ∃ ver, S.rootVer root = some ver ∧
        contentIn (evalAll σ u S) ver = some h ∧ S.tyOf ver = some t ∧ S.placesKnown ver = true ∧
        T.targetsOf T.nodes.length x = T.targetsOf T.nodes.length ver := by
  dsimp only
  have wf := wellFormed_iff.1 wS
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨fresh, captured⟩, _⟩ := formed'
  unfold State.capturePath at captured
  rw [Bool.and_eq_true] at captured
  obtain ⟨ty, hs⟩ := Option.isSome_iff_exists.1 captured.1
  obtain ⟨ver, t, hr, ht, hp⟩ := versionType_spec hs
  obtain ⟨n, mem, named, typed0, ⟨sv, isVal⟩, kinds⟩ := readPlace_found laws (readable_of_wf wS) (fresh_parts fresh).1
    (fresh_alias fresh) hr (by rw [ht]; exact hp)
  change n ∈ (S.perform (.read name root path)).nodes at mem
  change n.name = (S.perform (.read name root path)).canon name at named
  obtain ⟨q, wT'⟩ := perform_quiet laws wf _ formed rfl
  have wT := wT'.wellFormed
  rw [← named]
  refine ⟨⟨has_of_mem mem, isVal_iff.2 ⟨n, sv, node?_of_mem (wf_parts wT).1 mem, isVal⟩⟩, ?_⟩
  intro h t' ty' content typed ref known
  obtain rfl : t' = ty := (Option.some.inj ((tyOf_of_mem (wf_parts wT).1 mem).symm.trans typed)).symm.trans typed0
  have whole : path = [] := by
    by_cases e : path = []
    · exact e
    · rw [path_no_referent laws hp e] at ref
      cases ref
  subst whole
  obtain rfl : t = t' := Option.some.inj hp
  rcases kinds with ⟨_, _, kind⟩ | ⟨_, ⟨_, reads⟩ | ⟨_, _, kind⟩⟩
  · rw [unknown_of_silent wT mem (by rw [kind]; exact trivial)] at known
    cases known
  · have reads : HoldsRead (S.perform (.read name root [])) ver [] n := reads
    obtain ⟨targets, places, contentV⟩ :
        (S.perform (.read name root [])).targetsOf (S.perform (.read name root [])).nodes.length n.name =
          (S.perform (.read name root [])).targetsOf (S.perform (.read name root [])).nodes.length ver ∧
        (S.perform (.read name root [])).placesKnown n.name = (S.perform (.read name root [])).placesKnown ver ∧
        contentIn (evalAll σ w (S.perform (.read name root []))) ver = some h := by
      rcases reads.whole_cases rfl with kind | ⟨m, memV, nameV, kind⟩
      · have value := val_content wT mem kind content
        unfold nodeContent at value
        rw [kind] at value
        obtain ⟨nm, k, tn⟩ := n
        dsimp only at kind
        subst kind
        obtain ⟨targets, places⟩ := passes_on wT mem (.inl rfl)
        exact ⟨targets, places, value⟩
      · have value := node_content wT w memV
        unfold evalNode nodeContent at value
        rw [kind] at value
        obtain ⟨nm, k, tm⟩ := m
        dsimp only at kind nameV
        subst kind
        subst nameV
        obtain ⟨targets, places⟩ := passes_on wT memV (.inr (.inl rfl))
        exact ⟨targets.symm, places.symm, value.trans content⟩
    have hasV : S.has ver = true := has_of_isVer (root_isVer wf hr)
    rw [places] at known
    have knownS := (known_in wS wT q.adds.nodes hasV).symm.trans known
    have contentS := (content_kept wS wT q.adds.nodes output.1 hasV).symm.trans contentV
    exact ⟨ver, hr, contentS, ht, knownS, targets⟩
  · rw [unknown_of_silent wT mem (by rw [kind]; exact trivial)] at known
    cases known

theorem read_origin (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name root : String} {path : SPath}
    (formed : (Act.read name root path : Act σ).formedIn S = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S u a A track)
    (taken : ActTaken σ S u a b (.read name root path)) (output : ActOutput S (.read name root path) u w) :
    let T := S.perform (.read name root path)
    let x := T.canon name
    (T.has x = true ∧ T.isVal x = true) ∧ ∀ h t ty, contentIn (evalAll σ w T) x = some h → T.tyOf x = some t →
      σ.referent t = some ty → T.placesKnown x = true →
      ∃ ver p, S.rootVer root = some ver ∧ a.place root = some p ∧ σ.refValid a.history p.root = true ∧
        contentIn (evalAll σ u S) ver = some h ∧ S.tyOf ver = some t ∧ S.placesKnown ver = true ∧
        T.targetsOf T.nodes.length x = T.targetsOf T.nodes.length ver := by
  obtain ⟨has, source⟩ := read_source_version laws wS formed output
  refine ⟨has, ?_⟩
  intro h t ty content typed ref known
  obtain ⟨ver, hr, contentS, ht, knownS, targets⟩ := source h t ty content typed ref known
  obtain ⟨_, _, _, holder, _⟩ := id taken
  obtain ⟨_, refers, p, at_, held⟩ := version_held cover al hr ht ref knownS contentS
  have valid : σ.refValid a.history p.root = true := by
    simp only [holderValid, at_, Option.all_some, held] at holder
    cases targets' : h.targets with
    | none =>
      rw [targets'] at refers
      cases refers
    | some _ =>
      rw [targets'] at holder
      exact holder
  exact ⟨ver, p, hr, at_, valid, contentS, ht, knownS, targets⟩

theorem named_read (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name root : String} {path : SPath}
    (formed : (Act.read name root path : Act σ).formedIn S = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A)
    (taken : ActTaken σ S u a b (.read name root path)) (output : ActOutput S (.read name root path) u w)
    (coverT : CoversUnder σ (S.perform (.read name root path)) b w) :
    Follows σ (S.perform (.read name root path)) w a.store (Reached σ a.store A)
      ((S.perform (.read name root path)).canon name) := by
  obtain ⟨⟨has, isVal⟩, origin⟩ := read_origin laws wS formed cover al taken output
  refine ⟨⟨has, fun _ _ _ _ => ?_⟩, ?_⟩
  · rw [← output.2 _ isVal]
    exact taken.2.2.2.2.2.1
  intro h t ty content typed ref known
  obtain ⟨ver, p, hr, at_, valid, value, typeV, knownV, targets⟩ := origin h t ty content typed ref known
  have hasV := has_of_isVer (root_isVer (wellFormed_iff.1 wS) hr)
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wS) _ formed rfl
  have after := alive_quiet laws wS formed rfl cover al taken output coverT
  have tracked := after.2 ver hasV
    (fun _ _ ev e => nomatch (e : (none : Option (InvEv Place Root)) = some ev))
    (al.held root ver p (mem_of_lookup _ hr) at_ valid)
  have store : b.store = a.store := by rw [quiet_same rfl taken]
  rw [store] at tracked
  obtain ⟨tg, one, settled⟩ := tracked h t ty
    ((content_kept wS well.wellFormed q.adds.nodes output.1 hasV).trans value)
    ((tyOf_cases wS well.wellFormed q.adds.nodes (.inl hasV)).trans typeV) ref
    ((known_in wS well.wellFormed q.adds.nodes hasV).trans knownV)
  exact ⟨tg, by rw [targets]; exact one, settled⟩

/-! ## The nodes an act adds -/

theorem addValue_mem {st : State σ} {name : String} {sv : SVal} {ty : σ.Ty} {n : SNode σ}
    (mem : n ∈ (st.addValue name sv ty).nodes) : n ∈ st.nodes ∨ n = ⟨name, .val sv, ty⟩ := by
  cases has : st.has name with
  | true =>
    unfold State.addValue at mem
    rw [ite_eq_left has] at mem
    exact .inl mem
  | false =>
    rw [addValue_new_nodes _ _ _ _ has] at mem
    exact (List.mem_cons.1 mem).symm

theorem readVer_mem {st : State σ} {name ver : String} {path : SPath} {n : SNode σ}
    (mem : n ∈ (st.readVer name ver path).nodes) : n ∈ st.nodes ∨ (n.name = name ∧ ∃ ty,
      ((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)) = some ty ∧
        n = ⟨name, .val (.read ver (path.canonical st.canon)), ty⟩) := by
  rw [readVer_eq] at mem
  split at mem
  · exact .inl mem
  · next ty typed =>
    split at mem
    · rw [addTypeFacts_nodes, alias_nodes] at mem
      exact .inl mem
    · rcases addValue_mem mem with old | rfl
      · exact .inl old
      · exact .inr ⟨rfl, ty, typed, rfl⟩

/-- A node a read of a root adds, which says nothing of a reference's places or reads the
root's version. -/
theorem readPlace_mem {st : State σ} {name root : String} {path : SPath} {n : SNode σ}
    (mem : n ∈ (st.readPlace name root path).nodes) : n ∈ st.nodes ∨ (n.name = name ∧ (Silent n.kind ∨ ∃ ver ty,
      st.rootVer root = some ver ∧ ((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)) = some ty ∧
        n = ⟨name, .val (.read ver (path.canonical st.canon)), ty⟩)) := by
  unfold State.readPlace at mem
  split at mem
  · unfold State.readInto at mem
    split at mem
    · next ver hr =>
      split at mem
      · rcases readVer_mem mem with old | ⟨named, ty, typed, eq⟩
        · exact .inl old
        · exact .inr ⟨named, .inr ⟨ver, ty, hr, typed, eq⟩⟩
      · split at mem
        · rcases addValue_mem mem with old | rfl
          · exact .inl old
          · exact .inr ⟨rfl, .inl trivial⟩
        · exact .inl mem
    · exact .inl mem
  · split at mem
    · rcases addValue_mem mem with old | rfl
      · exact .inl old
      · exact .inr ⟨rfl, .inl trivial⟩
    · exact .inl mem

/-- A node the formation of a reference adds beside the reference's own. -/
theorem formRef_mem {st : State σ} {name root : String} {path : SPath} {t : σ.Ty} {extent : Option Term} {n : SNode σ}
    (mem : n ∈ (st.formRef name root path t extent).nodes) : n ∈ st.nodes ∨ n.name = name ∨ Silent n.kind ∨
      ∃ ver ts e x ty, extent = some e ∧ st.rootVer root = some ver ∧
        (((st.addValue name (.ref ts) t).tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)) = some ty ∧
        n = ⟨x, .val (.read ver (path.canonical st.canon)), ty⟩ := by
  have added : ∀ {ts : List RefTarget} {m : SNode σ}, m ∈ (st.addValue name (.ref ts) t).nodes → m ∈ st.nodes ∨
      m.name = name := fun mem => (addValue_mem mem).imp id fun e => by rw [e]
  unfold State.formRef at mem
  split at mem
  · next ver hr =>
    dsimp only at mem
    split at mem
    · next e =>
      rw [addFact_nodes] at mem
      unfold State.measureRead at mem
      dsimp only at mem
      have older : n ∈ ((st.addValue name (.ref [⟨[], root, ver, path.canonical st.canon, .plain,
            st.projectionOf root, none, false, false⟩]) t).readPlace (st.formationTarget name) root path).nodes →
          n ∈ st.nodes ∨ n.name = name ∨ Silent n.kind ∨ ∃ ver ts e' x ty, some e = some e' ∧ st.rootVer root = some ver ∧
            (((st.addValue name (.ref ts) t).tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)) = some ty ∧
            n = ⟨x, .val (.read ver (path.canonical st.canon)), ty⟩ := by
        intro mem
        rcases readPlace_mem mem with old | ⟨_, silent | ⟨ver', ty, hr', typed, eq⟩⟩
        · exact (added old).imp id .inl
        · exact .inr (.inr (.inl silent))
        · have canon : (st.addValue name (.ref [⟨[], root, ver, path.canonical st.canon, .plain,
              st.projectionOf root, none, false, false⟩]) t).canon = st.canon :=
            funext fun y => addValue_canon st name _ t y
          rw [canon] at typed eq
          have hr' : st.rootVer root = some ver' := by
            unfold State.rootVer at hr' ⊢
            rwa [addValue_roots] at hr'
          exact .inr (.inr (.inr ⟨ver', _, e, _, ty, rfl, hr', typed, eq⟩))
      split at mem
      · rw [foldl_preserves State.nodes] at mem
        rotate_left
        · intro s x
          obtain ⟨f, i⟩ := x
          exact addFact_nodes _ _ _ _ _
        rcases addValue_mem mem with old | rfl
        · exact older old
        · exact .inr (.inr (.inl trivial))
      · exact older mem
    · exact (added mem).imp id .inl
  · exact .inl mem

/-- A node the opening of an object's state adds. -/
theorem atomicEntry_mem {st : State σ} {root ver site : String} {ty : σ.Ty} {n : SNode σ}
    (new : st.has ver = false) (mem : n ∈ (st.atomicEntry root ver ty site).nodes) : n ∈ st.nodes ∨
      n = ⟨ver, .ver .base, ty⟩ ∨ Silent n.kind ∨ ∃ x ty', n = ⟨x, .val (.read ver []), ty'⟩ := by
  unfold State.atomicEntry at mem
  dsimp only at mem
  rw [foldl_preserves State.nodes] at mem
  rotate_left
  · intro s x
    obtain ⟨c, i⟩ := x
    dsimp only
    split
    · exact addRead_nodes_eq _ _ _ _ _ _
    · rfl
  have older : n ∈ (st.addNode ver (.ver .base) ty).nodes → n ∈ st.nodes ∨ n = ⟨ver, .ver .base, ty⟩ := fun mem => by
    rw [addNode_nodes _ _ _ _ new] at mem
    exact (List.mem_cons.1 mem).symm
  unfold State.readInto at mem
  split at mem
  · next ver' hr =>
    obtain rfl : ver = ver' := by
      have here : State.rootVer { (st.addNode ver (.ver .base) ty).setRoot root ver with
          known := ((st.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) } root = some ver := by
        show List.lookup root ((root, ver) :: _) = some ver
        rw [List.lookup_cons, beq_self_eq_true]
      exact Option.some.inj (here.symm.trans hr)
    split at mem
    · rcases readVer_mem mem with old | ⟨_, ty', _, eq⟩
      · exact (older old).imp id .inl
      · exact .inr (.inr (.inr ⟨_, ty', eq⟩))
    · split at mem
      · rcases addValue_mem mem with old | rfl
        · exact (older old).imp id .inl
        · exact .inr (.inr (.inl trivial))
      · exact (older mem).imp id .inl
  · exact (older mem).imp id .inl

/-! ## The names an act adds -/

/-- A run whose length is measured of a whole root is of no reference: the root holds a
value that has a length. -/
theorem extent_unheld {S : State σ} {u : SValuation} {a : ArrivalAt σ} {A : Place → σ.Ty → Prop} (cover : CoversUnder σ S a u)
    {track : String → Prop} (al : AliveWith σ S u a A track) {root ver : String} {t : σ.Ty} {e : Term} (extent : extentAt σ S u a root [] t (some e) = true)
    (hr : S.rootVer root = some ver) {ty rty : σ.Ty} (ht : S.tyOf ver = some ty) (ref : σ.referent ty = some rty)
    (known : S.placesKnown ver = true) {h : Held} (content : contentIn (evalAll σ u S) ver = some h) : False := by
  obtain ⟨formal, refers, p, at_, held⟩ := version_held cover al hr ht ref known content
  obtain ⟨_, q, x, _, _, under, _, owned, _⟩ := extentAt_spec extent
  have proj : S.projectionOf root = none := by
    unfold State.projectionOf
    rw [formal]
    rfl
  have here : placeUnder σ S u root [] = some p := by
    have placed : u.place root = some p := by rw [cover.2.1]; exact at_
    show placeAtPath σ S u root [] = some p
    unfold placeAtPath
    rw [placed, hr]
    dsimp only
    rw [proj]
    rfl
  obtain rfl := Option.some.inj (here.symm.trans under)
  obtain rfl := Option.some.inj (held.symm.trans owned)
  cases refers

def NewReference (S : State σ) (act : Act σ) (w : SValuation) (x : String) : Prop :=
  (∃ name, act.makesReference? = some name ∧ x = (S.perform act).canon name) ∨
  ∀ h t ty, contentIn (evalAll σ w (S.perform act)) x = some h → (S.perform act).tyOf x = some t →
    σ.referent t = some ty → (S.perform act).placesKnown x = true → False

/-- Beside the name an act gives a reference, no name that it adds is of a reference whose
places the state knows. -/
<<<<<<< c4db7158200fd03e77ec813a350f0d7917c48979
theorem new_reference (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {act : Act σ}
    (formed : act.formedIn S = true) (gives : act.givesReference = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A) (taken : ActTaken σ S u a b act)
    (output : ActOutput S act u w)
    {x : String} (old : S.has x = false) (new : (S.perform act).has x = true) :
    NewReference S act w x := by
=======
theorem new_trackedWith (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {act : Act σ}
    (formed : act.formedIn S = true) (gives : act.givesReference = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} {tr : String → Prop} (al : AliveWith σ S u a A tr) (taken : ActTaken σ S u a b act)
    (output : ActOutput S act u w)
    {out : String → Prop} (ordinary : ∀ x, Inactive (S.perform act) w x → out x)
    (made : ∀ name, act.makesReference? = some name → out ((S.perform act).canon name))
    {x : String} (old : S.has x = false) (new : (S.perform act).has x = true) : out x := by
>>>>>>> de7dcff8b2
  have wf := wellFormed_iff.1 wS
  obtain ⟨adds, wT'⟩ := perform_addsWF laws wf _ formed
  have wT := wT'.wellFormed
  obtain ⟨n, mem, rfl⟩ := node_of_has new
  have notOld : n ∉ S.nodes := fun mem => by
    rw [has_of_mem mem] at old
    cases old
<<<<<<< c4db7158200fd03e77ec813a350f0d7917c48979
  have own : ∀ name, act.makesReference? = some name → n.name = name → NewReference S act w n.name := by
    intro name makes eq
    exact .inl ⟨name, makes, by rw [← eq, canon_of_has wT new]⟩
  have unknownName : (S.perform act).placesKnown n.name = false → NewReference S act w n.name :=
    fun no => .inr fun _ _ _ _ _ _ known => Bool.noConfusion (no.symm.trans known)
  have silent : Silent n.kind → NewReference S act w n.name := fun k =>
    unknownName (unknown_of_silent wT mem k)
  have run : ∀ {name len : String} {ts : List RefTarget} {t : σ.Ty}, act.makesReference? = some name →
      n ∈ ((S.addValue name (.ref ts) t).addValue len (.extent name) (σ.int 64 false)).nodes →
      NewReference S act w n.name := by
=======
  have own : ∀ name, act.makesReference? = some name → n.name = name → out n.name := by
    intro name makes eq
    have t := made name makes
    rw [← eq, canon_of_has wT new] at t
    exact t
  have silent : Silent n.kind → out n.name := fun k =>
    ordinary _ (inactive_unknown (unknown_of_silent wT mem k))
  have run : ∀ {name len : String} {ts : List RefTarget} {t : σ.Ty}, act.makesReference? = some name →
      n ∈ ((S.addValue name (.ref ts) t).addValue len (.extent name) (σ.int 64 false)).nodes →
      out n.name := by
>>>>>>> de7dcff8b2
    intro name len ts t makes mem
    rcases addValue_mem mem with mem | eq
    · rcases addValue_mem mem with mem | eq
      · exact absurd mem notOld
      · exact own name makes (by rw [eq])
    · exact silent (by rw [eq]; exact trivial)
  cases act with
  | read name root path =>
    rcases readPlace_mem mem with mem | ⟨eq, _⟩
    · exact absurd mem notOld
    · exact own name rfl eq
  | refPart name ref path t =>
    rcases addValue_mem mem with mem | eq
    · exact absurd mem notOld
    · exact own name rfl (by rw [eq])
  | slice name len ref mode lo hi t e =>
    have mem : n ∈ (S.slice name len ref mode lo hi t (S.canonTerm e)).nodes := mem
    unfold State.slice at mem
    dsimp only at mem
    rw [addFact_nodes] at mem
    exact run rfl mem
  | entries name len map set t e =>
    have mem : n ∈ (S.selectEntries name len map set t (S.canonTerm e)).nodes := mem
    unfold State.selectEntries at mem
    dsimp only at mem
    rw [addFact_nodes] at mem
    exact run rfl mem
  | formRange name len root path t sel e =>
    have mem : n ∈ (S.formRange name len root path t sel (S.canonTerm e)).nodes := mem
    unfold State.formRange at mem
    split at mem
    · exact absurd mem notOld
    · dsimp only at mem
      rw [addFact_nodes] at mem
      exact run rfl mem
  | atomic root ver ty site =>
    have fresh : S.has ver = false := by
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      exact (fresh_name formed.1.1.1.1).new
    have base : (⟨ver, .ver .base, ty⟩ : SNode σ) ∈ (S.perform (.atomic root ver ty site)).nodes := by
      have grown : JoinStages.Grows
          { (S.addNode ver (.ver .base) ty).setRoot root ver with
            known := ((S.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }
          (S.perform (.atomic root ver ty site)) := by
        show JoinStages.Grows _ (S.atomicEntry root ver ty site)
        unfold State.atomicEntry
        dsimp only
        refine (JoinStages.readInto_grows _ _ _ _).trans (JoinStages.foldl_grows (fun s a => ?_) _ _)
        obtain ⟨c, i⟩ := a
        dsimp only
        split
        · exact JoinStages.addRead_grows _ _ _ _ _ _
        · exact JoinStages.Grows.refl _
      exact grown.nodes.subset (List.mem_of_find?_eq_some (addNode_node?_self S ver (.ver .base) ty fresh))
    have unknown := unknown_of_kind wT base trivial
    rcases atomicEntry_mem fresh mem with mem | eq | k | ⟨x, ty', eq⟩
    · exact absurd mem notOld
    · subst eq
<<<<<<< c4db7158200fd03e77ec813a350f0d7917c48979
      exact unknownName unknown
    · exact silent k
    · subst eq
      exact unknownName ((passes_on wT mem (.inl rfl)).2.trans unknown)
=======
      exact ordinary _ (inactive_unknown unknown)
    · exact silent k
    · subst eq
      exact ordinary _ (inactive_unknown ((passes_on wT mem (.inl rfl)).2.trans unknown))
>>>>>>> de7dcff8b2
  | form name root path t extent =>
    rcases formRef_mem mem with mem | eq | k | ⟨ver, ts, e, x, ty, some_, hr, typed, eq⟩
    · exact absurd mem notOld
    · exact own name rfl eq
    · exact silent k
    · subst some_
      have hasV : S.has ver = true := has_of_isVer (root_isVer wf hr)
      obtain ⟨tv, ht⟩ := tyOf_of_has hasV
      have typeV := (tyOf_cases wS wT adds.nodes (.inl hasV)).trans ht
      have typed : pathTy σ tv path = some ty := by
        have fresh : VersionName S name := by
          simp only [Act.formedIn, Bool.and_eq_true] at formed
          exact fresh_name formed.1.1
        have same : (S.addValue name (.ref ts) t).tyOf ver = S.tyOf ver := by
          unfold State.tyOf State.node?
          rw [addValue_new_nodes _ _ _ _ fresh.new, List.find?_cons_of_neg]
          intro eq
          have eq : name = ver := eq_of_beq eq
          rw [← eq, fresh.new] at hasV
          cases hasV
        rw [same, ht, Option.bind_some, pathTy_canonical] at typed
        exact typed
      subst eq
<<<<<<< c4db7158200fd03e77ec813a350f0d7917c48979
      right
=======
      apply ordinary
>>>>>>> de7dcff8b2
      intro h t' rty content typeN ref known
      obtain rfl : t' = ty := (Option.some.inj ((tyOf_of_mem (wf_parts wT).1 mem).symm.trans typeN)).symm
      have whole : path = [] := by
        by_cases e : path = []
        · exact e
        · rw [path_no_referent laws typed e] at ref
          cases ref
      subst whole
      obtain rfl : tv = t' := Option.some.inj typed
      have value := val_content wT mem rfl content
      unfold nodeContent at value
      rw [(passes_on wT mem (.inl rfl)).2] at known
      obtain ⟨_, _, _, ext, _⟩ := taken
      exact (extent_unheld cover al ext hr ht ref ((known_in wS wT adds.nodes hasV).symm.trans known)
        ((content_kept wS wT adds.nodes output.1 hasV).symm.trans value)).elim
  | _ => cases gives

theorem new_tracked (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {act : Act σ}
    (formed : act.formedIn S = true) (gives : act.givesReference = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A) (taken : ActTaken σ S u a b act)
    (output : ActOutput S act u w) {s : Store} {B : Place → σ.Ty → Prop}
    (made : ∀ name, act.makesReference? = some name → Tracked σ (S.perform act) w s B ((S.perform act).canon name))
    {x : String} (old : S.has x = false) (new : (S.perform act).has x = true) : Tracked σ (S.perform act) w s B x := by
<<<<<<< c4db7158200fd03e77ec813a350f0d7917c48979
  rcases new_reference laws wS formed gives cover al taken output old new with ⟨name, makes, rfl⟩ | impossible
  · exact made name makes
  · intro h t ty content type ref known
    exact (impossible h t ty content type ref known).elim
=======
  exact new_trackedWith laws wS formed gives cover al taken output
    (out := Tracked σ (S.perform act) w s B) (fun _ => Inactive.tracked) made old new
>>>>>>> de7dcff8b2

end HeldReferences
end DescribeProof
end Kernel
