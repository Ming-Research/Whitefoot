import Whitefoot.DescribeProof.Expressions.LaterUses
import Whitefoot.DescribeProof.Forms.AtomicFacts
import Whitefoot.DescribeProof.Forms.AtomicParameters
import Whitefoot.DescribeProof.Forms.AtomicStore
import Whitefoot.DescribeProof.Forms.MovedRead

/-!
# The acts that open an atomic block are taken (part L8, #2123)

The entry places the object's state and gives its version what the store
holds (`atomic_taken`). The reference formed of the whole state names that
place and depends on no key set (`opened_formed`). The binding then puts the
reference at its own place (`binding_taken`). Each says what the arrival has
to give. `StoreRootApart` moves over the walk of the handle by `apart_moved`,
since the walk places no root and makes no formal.
-/

namespace Kernel.FormsProof

open StateProof StateProof.Growing DescribeProof.OwnWriteTyped

variable {σ : StateSetting} {st t : State σ} {root ver site : String} {ty : σ.Ty}
  {a : ArrivalAt σ} {v : SValuation}

/-- A store root that no root of a state reads under is one that no root of a
later state does, where the roots have the names of earlier ones and the
formals are the same. -/
theorem apart_moved {T : State σ} {b : ArrivalAt σ} {r : Root} (apart : StoreRootApart st a r) (roots : RootsFrom st T)
    (formals : ∀ x, T.formal? x = st.formal? x) (place : b.place = a.place) (entry : b.entry = a.entry) :
    StoreRootApart T b r := by
  refine List.all_eq_true.2 fun ⟨x, u⟩ mem => ?_
  obtain ⟨⟨x', old⟩, before, eq⟩ := roots (x, u) mem
  change x' = x at eq
  subst x'
  have here := List.all_eq_true.1 (show st.roots.all _ = true from apart) (x, old) before
  dsimp only at here ⊢
  rw [formals, place]
  unfold ArrivalAt.capture at here ⊢
  rw [place, entry]
  exact here

/-- The entry of an atomic statement's block is taken where the object's state is
of its type and meets the invariants the type carries. -/
theorem atomic_taken (laws : StateLaws σ) (well : Extend.WF st)
    (formed : (Act.atomic root ver ty site : Act σ).formedIn st = true) (cover : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) {p : Place} (path : p.path = []) (apart : StoreRootApart st a p.root) {w : Owned}
    (read : a.store.get? p = some (.owned w)) (typed : typedHeld σ (.owned w) ty = true)
    (constants : ConstantsKept σ.toRelSetting a.entry a.store) {old : σ.History}
    (meets : ∀ k ∈ σ.carries ty, Holds σ.toRelSetting
      (binderFrame σ a.store old (σ.carriedClause k).1 p.root w ty) (σ.carriedClause k).2) :
    ActTaken σ st (v.supply [(ver, some (.owned w))]) a (placeState a root p) (.atomic root ver ty site) := by
  have after := (DescribeProof.RootTypes.perform_wf laws well formed).wellFormed
  have shape := atomic_shape well.wellFormed formed
  obtain ⟨_, base, nodes⟩ := atomic_nodes well.wellFormed formed v typed
  have checks : (st.fresh ver && st.placementFresh root && !st.has (versionReadName ver []) &&
      (st.aliases.lookup (versionReadName ver [])).isNone &&
      (σ.carries ty).all fun c => (State.atomicInvariant? σ ty (versionReadName ver []) c).isSome) = true := formed
  simp only [Bool.and_eq_true] at checks
  have fresh := (placementFresh_parts checks.1.1.1.2).2.1
  refine ⟨p, ⟨ite_eq_left rfl, apart⟩, read.trans base.symm, rfl, rfl, fun r ne => ite_eq_right ne, fun _ _ => rfl,
    fun _ _ _ _ => rfl, nodes, atomic_store laws well.wellFormed after shape fresh rooted cover read typed,
    atomic_facts laws well.wellFormed after formed v typed constants meets, ?_, path⟩
  refine List.all_eq_true.2 fun ⟨r, u⟩ _ => ?_
  refine (Option.all_eq_true _ _).2 fun q _ => (Option.all_eq_true _ _).2 fun held _ => ?_
  show (held.targets.isNone || σ.refValid a.history q.root == σ.refValid a.history q.root) = true
  rw [beq_self_eq_true, Bool.or_true]

/-- The reference to the whole state names the place of the state, and carries no
key set, as no reference leads to an ordinary root. -/
theorem opened_formed (laws : StateLaws σ) (well : t.WellFormed = true) (shape : AtomicShape st t root ver ty) {p : Place}
    {w : Owned} (place : a.place root = some p) (read : a.store.get? p = some (.owned w)) {name : String} {rty : σ.Ty}
    (formed : (Act.form name root [] rty none : Act σ).formedIn t = true) (prior : SValuation → Prop) :
    ∃ last, ActsTaken σ t [.form name root [] rty none] a a prior last ∧
      ∀ u, last u → contentIn (evalAll σ u (t.perform (.form name root [] rty none)))
        ((t.perform (.form name root [] rty none)).canon name) = some (.ref p []) := by
  have new : t.fresh name = true := by
    have formed := formed
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.1
  have version : t.rootVer root = some ver := by
    show t.roots.lookup root = some ver
    rw [shape.roots]
    simp [List.lookup]
  have projection : t.projectionOf root = none := by
    unfold State.projectionOf
    rw [shape.own]
    rfl
  have keys : rootKeys t a root = [] := by
    unfold rootKeys rootSource
    simp only [shape.own, place]
    rfl
  refine act_named (fun x => x = some (.ref p [])) fun v _ covers => ?_
  have value : (t.rootVer root).bind (contentValue (evalAll σ v t)) = some w := by
    obtain ⟨q, at_, agree⟩ := covers.2.2.2.1 (root, ver) (by rw [shape.roots]; exact List.mem_cons_self)
    obtain rfl := Option.some.inj (place.symm.trans at_)
    unfold RootAgreement at agree
    dsimp only at agree
    rw [shape.own] at agree
    dsimp only at agree
    have got : contentIn (evalAll σ v t) ver = some (.owned w) := agree.1.symm.trans read
    rw [version]
    show contentValue (evalAll σ v t) ver = some w
    simp only [contentValue, got]
  have given_ := fun (batch : List (String × Option Held)) (fresh : ∀ n ∈ t.nodes, batch.lookup n.name = none) =>
    form_taken (a := a) (v := v.supply batch) laws well formed (p := p)
      (by rw [placeUnder_supply fresh]; exact whole_place covers shape.own (by rw [version]; rfl) place)
      (by unfold formalValid; rw [shape.own]; rfl) (by unfold leadsAlike; rw [shape.own]; rfl)
      (by rw [evalAll_supply v t batch fresh]; exact fun _ _ => ⟨w, value⟩)
  refine ⟨⟨[(name, some (.ref p []))], own_fresh new _,
      (given_ [(name, some (.ref p []))] (own_fresh new _)).1.2 ?_⟩,
    fun batch fresh taken => ?_⟩
  · rw [keys]
    exact keysHeld_eq (fun ref eq => by rw [projection] at eq; cases eq)
      (congrArg (fun own => (Option.map Held.selectors own).getD []) (own_given v name _))
  · obtain ⟨iff_, content, isVal⟩ := given_ batch fresh
    exact ⟨content.trans (congrArg (fun ks => some (Held.ref p ks)) ((iff_.1 taken).trans keys)), isVal⟩

/-- A binding is taken where its place is apart from every root's and the store
after it holds the value there. -/
theorem binding_taken (laws : StateLaws σ) {y x : String} (well : Extend.WF st)
    (formed : (Act.declare y root x ver : Act σ).formedIn st = true) (cover : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) {p : Place} {h : Held} (at_ : a.place root = some p)
    (content : contentIn (evalAll σ v st) (st.canon x) = some h)
    (typed : ∀ ty, st.tyOf (st.canon x) = some ty → typedHeld σ h ty = true) (path : p.path = [])
    (constant : p.root.isConstant = false) (free : FreshPlacement st a p) {b : ArrivalAt σ}
    (put : a.store.put p (some h) = some b.store) (entry : b.entry = a.entry) (place : b.place = a.place)
    (took : b.took = a.took) (after : historyAfter st a b p (some h) (.write p) = true) :
    ActTaken σ st v a b (.declare y root x ver) := by
  have fresh : (st.fresh ver && st.placementFresh root && st.readsVal x) = true := formed
  simp only [Bool.and_eq_true] at fresh
  have new : ∀ r ∈ st.roots, r.1 ≠ root := by
    have gone : st.roots.lookup root = none := (placementFresh_parts fresh.1.2).1
    intro r mem e
    have off := List.lookup_eq_none_iff.mp gone r mem
    simp [e] at off
  have unnamed : st.has ver = false := (Extend.fresh_name fresh.1.1).new
  obtain ⟨ty, hty, nodes, roots, _, _, hknown, names⟩ := declare_state formed
  have wf' := (DescribeProof.RootTypes.perform_wf laws well formed).wellFormed
  have older : ∀ z, st.has z = true → (st.perform (.declare y root x ver)).tyOf z = st.tyOf z := fun z hz =>
    tyOf_older nodes fun e => by
      have e : ver = z := e
      rw [← e, unnamed] at hz
      cases hz
  have stored : StoreTyped σ (st.perform (.declare y root x ver)) b := by
    refine storeTyped_of fun r u mem => ⟨Growing.wf_rootVer wf' _ mem, ?_⟩
    rw [roots] at mem
    rcases List.mem_cons.1 mem with eq | mem
    · cases eq
      have none_ : (st.perform (.declare y root x ver)).formal? root = none := by
        rw [formal?_eq, names]
        simp
      unfold RootTyped
      rw [none_]
      intro p' g ty' hp hg ht
      rw [place, at_] at hp
      obtain rfl := Option.some.inj hp
      rw [get?_put_self put] at hg
      obtain rfl := Option.some.inj hg
      obtain rfl := Option.some.inj ((tyOf_newest nodes).symm.trans ht)
      exact typed ty hty
    · obtain ⟨mem, _⟩ := List.mem_filter.1 mem
      have has := has_of_isVer (Growing.wf_rootVer well.wellFormed _ mem)
      exact typed_moved (declared_formal? hknown names (new _ mem)) (older u has)
        (fun d hd z hz => older _ (Writes.parameters_held cover rooted mem hd z (List.mem_cons_of_mem _ hz)).1)
        (typed_kept laws cover rooted (except := fun _ => false) (readsKept_fresh cover free put _) entry place mem rfl)
  rw [← content] at put after
  exact ⟨p, by rw [place]; exact at_, put, entry, took, fun _ _ => by rw [place],
    DescribeProof.OwnWriteTaken.kept_constants put constant, free, stored, after, path⟩

end Kernel.FormsProof
