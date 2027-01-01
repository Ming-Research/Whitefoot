module

public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Writes
public import Whitefoot.SyntaxProof.ReferentOperand

/-!
# A body's constants get their roots at its entry

On the way to its first point a body reads each constant it names once
(`bodyConstants`). Such a read is taken where the store holds the constant's
value at its own storage (`constant_taken`), and it changes nothing of the
arrival. So after the reads (`constants_taken`) the state has the roots, names
and known references it had before them and the constants' roots, each at the
version of its constant (`EntryLike`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace ConstantsPlaced

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs FormsProof

variable {σ : StateSetting}

/-- A name given to the read of a root adds that name's node alone. -/
theorem readInto_named (laws : StateLaws σ) {st : State σ} (readable : Readable st) {name : String}
    (new : st.has name = false) (unaliased : st.aliases.lookup name = none) (plain : ∀ x, name ≠ entryVerName x)
    (root : String) (path : SPath) : ReadNamed st name (st.readInto name root path) := by
  unfold State.readInto
  cases st.rootVer root with
  | none => exact readNamed_refl new unaliased
  | some ver =>
    dsimp only
    cases st.projectionOf root with
    | none => exact readVer_named laws readable new unaliased plain ver path
    | some ref =>
      dsimp only
      cases (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
      | none => exact readNamed_refl new unaliased
      | some ty => exact readNamed_addValue new unaliased plain _ _

/-- The read of a constant is taken where the store holds the constant's value
and the valuation gives that value to the constant's version. -/
theorem constant_taken (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name k : String}
    (formed : (Act.constant name k : Act σ).formedIn st = true) {ty : σ.Ty} {folded : Option Int}
    (known : σ.constant k = some (ty, folded)) {w : Owned} (typed : typedHeld σ (.owned w) ty = true)
    (int : ∀ z, folded = some z → ∃ b s, w = .int b s z) {a : ArrivalAt σ} {v : SValuation}
    (place : a.place (State.constRootName k) = some { root := .constant k, path := [] })
    (there : a.store.get? { root := .constant k, path := [] } = some (.owned w))
    (base : v.base (State.constVersion k) = some w) : ActTaken σ st v a a (.constant name k) := by
  refine ⟨rfl, ?_, _, w, ty, folded, ⟨place, rfl⟩, there, base, known, typed, int⟩
  have wfT := (perform_wf transfersExtend laws wf formed).2
  have formed' : (st.fresh name && st.constantFormed k) = true := formed
  rw [Bool.and_eq_true] at formed'
  obtain ⟨fresh, usable⟩ := formed'
  obtain ⟨ty', folded', known', _, unentered, root, node⟩ := constantFormed_spec usable
  rw [known] at known'
  cases known'
  have hS := constRoot_spec laws wf known root node
  have wfS := (constRoot_wf laws (wellFormed_iff.1 wf) usable).2.wellFormed
  have hB : BoundSpec k name ((st.constRoot k).readInto name (State.constRootName k) [])
      (st.perform (.constant name k)) := constRead_spec st name k
  have formal : (st.constRoot k).formal? (State.constRootName k) = none := by
    cases is : (st.constRoot k).formal? (State.constRootName k) with
    | none => rfl
    | some d =>
      have listed := known_of_formal is
      rw [hS.known] at listed
      have entered := has_of_isVer (wf_known wf _ listed).1
      rw [unentered] at entered
      cases entered
  have read : (st.constRoot k).readInto name (State.constRootName k) [] =
      (st.constRoot k).readVer name (State.constVersion k) [] := by
    have projected : (st.constRoot k).projectionOf (State.constRootName k) = none := by
      unfold State.projectionOf
      rw [formal]
      rfl
    unfold State.readInto
    rw [hS.root]
    dsimp only
    rw [projected]
  rw [read] at hB
  unfold NewNodesTaken
  generalize st.perform (.constant name k) = T at wfT hB ⊢
  generalize st.constRoot k = S at hS hB wfS
  have apart : name ≠ State.constVersion k := by
    intro same
    have made := (fresh_parts fresh).2.2.1
    rw [same, constVersion_made] at made
    cases made
  have new : S.has name = false := by
    cases has : S.has name with
    | false => rfl
    | true =>
      obtain ⟨n, mem, called⟩ := node_of_has has
      rcases hS.nodes n mem with old | is
      · have here := has_of_mem old
        rw [called, (fresh_parts fresh).1] at here
        cases here
      · rw [is] at called
        exact absurd called.symm apart
  have unaliased : S.aliases.lookup name = none := by
    rw [hS.aliases]
    exact fresh_alias fresh
  have readable := readable_of_wf wfS
  have named := readVer_named laws readable new unaliased (fresh_ne_entry fresh) (State.constVersion k) []
  have type : (S.tyOf (State.constVersion k)).bind (fun t => pathTy σ t (SPath.canonical [] S.canon)) = some ty := by
    rw [tyOf_of_mem hS.distinct hS.node]
    rfl
  obtain ⟨x, memx, calledx, typex, _, holds⟩ := readVer_found laws readable new unaliased type
  have inT : ∀ n ∈ (S.readVer name (State.constVersion k) []).nodes, n ∈ T.nodes := fun n mem => by
    rw [hB.nodes]
    exact mem
  have versionT := inT _ (named.spec.sub _ hS.node)
  have version : contentIn (evalAll σ v T) (State.constVersion k) = some (.owned w) := by
    have shown := node_content wfT v versionT
    rw [show evalNode σ v (evalAll σ v T) T.tyOf ⟨State.constVersion k, .ver .base, ty⟩ =
      (v.base (State.constVersion k)).map Held.owned from rfl, base] at shown
    exact shown
  have content : contentIn (evalAll σ v T) x.name = some (.owned w) := by
    rcases holds.whole_cases rfl with here | ⟨m, mem, calledm, kind⟩
    · rw [node_content wfT v (inT x memx), evalNode_val here]
      have shown : nodeContent σ v (evalAll σ v T) T.tyOf x = some (.owned w) := by
        obtain ⟨nm, kind, t⟩ := x
        cases here
        exact version
      rw [shown]
      refine filter_some_of ?_
      rw [typex]
      exact inTypeRange_of_typedHeld typed
    · have one := node?_of_mem (wf_parts wfT).1 (inT m mem)
      have two := node?_of_mem (wf_parts wfT).1 versionT
      rw [calledm] at one
      have same : some m = some (⟨State.constVersion k, .ver .base, ty⟩ : SNode σ) := one.symm.trans two
      cases same
      cases kind
  intro n mem isNew
  rw [hB.nodes] at mem
  have gives : contentIn (evalAll σ v T) n.name = some (.owned w) ∧ n.ty = ty := by
    rcases named.nodes n mem with old | called
    · rcases hS.nodes n old with older | is
      · rw [has_of_mem older] at isNew
        cases isNew
      · subst is
        exact ⟨version, rfl⟩
    · have same : n.name = x.name := by rw [calledx, named.self ⟨n, mem, called⟩, called]
      have one := node?_of_mem (wf_parts wfT).1 (inT n mem)
      have two := node?_of_mem (wf_parts wfT).1 (inT x memx)
      rw [same] at one
      obtain rfl := Option.some.inj (one.symm.trans two)
      exact ⟨content, typex⟩
  rw [gives.1, gives.2]
  exact ⟨rfl, fun h is => by cases is; exact typed⟩

/-- A state that has the names and the known references of the state `base`, and as roots
those of `base` and constants' ones, a constant's version being the version of its root. -/
structure EntryLike (base st : State σ) : Prop where
  wf : WF st
  known : st.known = base.known
  names : st.names = base.names
  roots : ∀ q ∈ st.roots, q ∈ base.roots ∨ ∃ c, q.1 = State.constRootName c
  versions : ∀ c ty, (⟨State.constVersion c, .ver .base, ty⟩ : SNode σ) ∈ st.nodes →
    st.rootVer (State.constRootName c) = some (State.constVersion c)

theorem constVersion_inj {c k : String} (same : State.constVersion c = State.constVersion k) : c = k := by
  have same := congrArg String.toList same
  rw [State.constVersion, State.constVersion, String.toList_append, String.toList_append] at same
  exact String.toList_injective (List.append_cancel_left same)

theorem constRootName_inj {c k : String} (same : State.constRootName c = State.constRootName k) : c = k := by
  have same := congrArg constantOfRoot same
  rw [constantOfRoot_name, constantOfRoot_name] at same
  exact Option.some.inj same

/-- The roots at a function's entry hold no constant's version. -/
theorem entry_versions {sig : EntrySig σ} (formed : sig.formed = true) {c : String} {ty : σ.Ty}
    (mem : (⟨State.constVersion c, .ver .base, ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes) : False := by
  rw [(entryRoots_shape formed).nodes] at mem
  obtain ⟨⟨x, t, isRef⟩, _, mem⟩ := List.mem_flatMap.1 mem
  cases isRef with
  | false =>
    have is := congrArg SNode.name (List.mem_singleton.1 mem)
    exact constVersion_ne_entry c x is
  | true =>
    unfold paramNodes at mem
    dsimp only at mem
    split at mem
    · rcases List.mem_cons.1 mem with is | mem
      · cases congrArg SNode.kind is
      · rcases List.mem_cons.1 mem with is | mem
        · cases congrArg SNode.kind is
        · exact constVersion_ne_entry c (referentName x) (congrArg SNode.name (List.mem_singleton.1 mem))
    · cases mem

theorem entryLike_quiet {sig : EntrySig σ} (formed : sig.formed = true) {st : State σ}
    (like : QuietWF (entryRoots σ sig) st) : EntryLike (entryRoots σ sig) st := by
  refine ⟨like.2, like.1.known, like.1.names, fun q mem => .inl (like.1.roots ▸ mem), fun c ty mem => ?_⟩
  rcases like.1.versions _ mem _ rfl with old | ⟨_, is, _⟩
  · exact (entry_versions formed old).elim
  · cases is

theorem entryLike_measures (laws : StateLaws σ) {base st : State σ} (like : EntryLike base st) :
    EntryLike base st.readMeasures := by
  have more := readMeasures_more laws like.wf
  have quiet := more.quiet
  refine ⟨more.wf, quiet.known.trans like.known, quiet.names.trans like.names,
    fun q mem => like.roots q (quiet.roots ▸ mem), fun c ty mem => ?_⟩
  rw [HeaderSummary.rootVer_of_roots quiet.roots]
  rcases quiet.versions _ mem _ rfl with old | ⟨_, is, _⟩
  · exact like.versions c ty old
  · cases is

/-- A constant's root is no parameter's referent there. -/
theorem EntryLike.constant_own {sig : EntrySig σ} (formed : sig.formed = true) {st : State σ}
    (like : EntryLike (entryRoots σ sig) st) (c : String) : st.formal? (State.constRootName c) = none := by
  cases is : st.formal? (State.constRootName c) with
  | none => rfl
  | some d =>
    have listed := known_of_formal is
    rw [like.known, (entryRoots_shape formed).known] at listed
    obtain ⟨p, _, same⟩ := List.mem_map.1 listed
    have root := congrArg constantOfRoot (Prod.mk.inj same).1
    rw [constantOfRoot_referentName, constantOfRoot_name] at root
    cases root

theorem entryLike_constant (laws : StateLaws σ) {base st : State σ} (like : EntryLike base st) {name k : String}
    (formed : (Act.constant name k : Act σ).formedIn st = true) : EntryLike base (st.perform (.constant name k)) := by
  have wf := like.wf.wellFormed
  have wfT := (perform_wf transfersExtend laws wf formed).2
  have formed' : (st.fresh name && st.constantFormed k) = true := formed
  rw [Bool.and_eq_true] at formed'
  obtain ⟨fresh, usable⟩ := formed'
  obtain ⟨ty, folded, known, _, _, root, node⟩ := constantFormed_spec usable
  have made := constRoot_spec laws wf known root node
  have grown : JoinStages.Grows (st.constRoot k) (st.perform (.constant name k)) := RootTypes.constant_grows st name k
  have here : (st.perform (.constant name k)).rootVer (State.constRootName k) = some (State.constVersion k) :=
    (HeaderSummary.rootVer_of_roots grown.roots _).trans made.root
  refine ⟨wellFormed_iff.1 wfT, (grown.known.trans made.known).trans like.known,
    (grown.names.trans made.names).trans like.names, fun q mem => ?_, fun c t mem => ?_⟩
  · rw [grown.roots] at mem
    rcases made.roots q mem with old | new
    · exact like.roots q old
    · exact .inr ⟨k, by rw [new]⟩
  · by_cases same : c = k
    · rw [same]
      exact here
    · rw [show (st.perform (.constant name k)).rootVer (State.constRootName c) =
        st.rootVer (State.constRootName c) from RootTypes.constant_other st name k fun is => same (constRootName_inj is)]
      have inRoot : (⟨State.constVersion c, .ver .base, t⟩ : SNode σ) ∈ (st.constRoot k).nodes := by
        have spec : BoundSpec k name ((st.constRoot k).readInto name (State.constRootName k) [])
            (st.perform (.constant name k)) := constRead_spec st name k
        have wfS := (constRoot_wf laws like.wf usable).2.wellFormed
        rw [spec.nodes] at mem
        have quiet := readInto_named laws (readable_of_wf wfS) (name := name) ?_ ?_ (fresh_ne_entry fresh)
          (State.constRootName k) []
        · rcases quiet.nodes _ mem with old | called
          · exact old
          · have plain := (fresh_parts fresh).2.2.1
            rw [← called, constVersion_made] at plain
            cases plain
        · cases has : (st.constRoot k).has name with
          | false => rfl
          | true =>
            obtain ⟨n, there, called⟩ := node_of_has has
            rcases made.nodes n there with old | is
            · have old := has_of_mem old
              rw [called, (fresh_parts fresh).1] at old
              cases old
            · have plain := (fresh_parts fresh).2.2.1
              rw [← called, is, constVersion_made] at plain
              cases plain
        · rw [made.aliases]
          exact fresh_alias fresh
      rcases made.nodes _ inRoot with old | is
      · exact like.versions c t old
      · exact absurd (constVersion_inj (congrArg SNode.name is)) same

/-- Where a store holds the value of each constant, the reads that give the constants their
roots are taken and leave the arrival as it is. -/
theorem constants_taken (laws : StateLaws σ) {sig : EntrySig σ} (signed : sig.formed = true) {a : ArrivalAt σ}
    (place : ∀ c, a.place (State.constRootName c) = some { root := .constant c, path := [] })
    (stored : ∀ k ty folded, σ.constant k = some (ty, folded) → ∃ w, typedHeld σ (.owned w) ty = true ∧
      (∀ z, folded = some z → ∃ b s, w = .int b s z) ∧
        a.store.get? { root := .constant k, path := [] } = some (.owned w)) (called : String → String) :
    ∀ (ks : List String) (st : State σ) (prior : SValuation → Prop), EntryLike (entryRoots σ sig) st →
      st.actsFormed (ks.map fun k => .constant (called k) k) = true →
      EntryLike (entryRoots σ sig) (st.applyAll (ks.map fun k => .constant (called k) k)) ∧
        ∃ out, ActsTaken σ st (ks.map fun k => .constant (called k) k) a a prior out
  | [], st, prior, like, _ => ⟨like, prior, .nil st a prior⟩
  | k :: ks, st, prior, like, formed => by
    have formed : ((Act.constant (called k) k : Act σ).formedIn st &&
        (st.perform (.constant (called k) k)).actsFormed (ks.map fun k => .constant (called k) k)) = true := formed
    rw [Bool.and_eq_true] at formed
    have wf := like.wf.wellFormed
    obtain ⟨more, out, taken⟩ := constants_taken laws signed place stored called ks _
      (FromAct st (.constant (called k) k) a a prior) (entryLike_constant laws like formed.1) formed.2
    refine ⟨more, out, .cons _ _ _ _ _ _ _ _ (fun v _ covers => ?_) taken⟩
    have one : ((st.fresh (called k)) && st.constantFormed k) = true := formed.1
    rw [Bool.and_eq_true] at one
    obtain ⟨ty, folded, known, _, _, root, node⟩ := constantFormed_spec one.2
    obtain ⟨w, typed, int, there⟩ := stored k ty folded known
    have build := fun (v : SValuation) (base : v.base (State.constVersion k) = some w) =>
      constant_taken laws wf formed.1 known typed int (place k) there base
    rcases node with ⟨absent, _⟩ | ⟨nm, t, node, _⟩
    · have new : st.has (State.constVersion k) = false := by
        unfold State.has
        rw [absent]
        rfl
      exact ⟨[(State.constVersion k, some (.owned w))], Writes.supply_fresh new _,
        build _ (StateProof.supply_base v (by simp [List.lookup]))⟩
    · refine ⟨[], fun _ _ => rfl, build _ ?_⟩
      obtain ⟨mem, name⟩ := node?_mem node
      have name : nm = State.constVersion k := name
      subst name
      obtain ⟨p, at_, agrees⟩ := covers.2.2.2.1 _
        (StateProof.mem_of_lookup _ (like.versions k t mem))
      rw [place k] at at_
      cases at_
      unfold RootAgreement at agrees
      rw [like.constant_own signed] at agrees
      have content := node_content wf v mem
      have same : a.store.get? { root := .constant k, path := [] } =
        contentIn (evalAll σ v st) (State.constVersion k) := agrees.1
      rw [there] at same
      rw [show contentIn (evalAll σ v st) (State.constVersion k) =
        (v.base (State.constVersion k)).map Held.owned from content] at same
      cases base : v.base (State.constVersion k) with
      | none =>
        rw [base] at same
        cases same
      | some u =>
        rw [base] at same
        show v.base (State.constVersion k) = some w
        rw [base]
        injection same with same
        injection same with same
        rw [same]

end ConstantsPlaced
end DescribeProof
end Kernel
