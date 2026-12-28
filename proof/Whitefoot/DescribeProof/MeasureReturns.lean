import Whitefoot.DescribeProof.MeasurePrefixes
import Whitefoot.DescribeProof.ReferentVersions.HeaderValues

/-! # The caller's versions at the actual return valuation -/

namespace Kernel.StateProof

open Kernel.StateProof.CallWrites ReferentVersions Growing Extend Writes

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a b : ArrivalAt σ}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {row : List RowEntry} {v u : SValuation}

/-- Only physical places under a parameter's row are compared. -/
structure ReturnCuts (row : List RowEntry) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (a b : ArrivalAt σ) : Prop where
  apart : ∀ r d h, st.formal? r = some d → a.capture d = some h →
    ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ∀ cut z, CutPath e h cut z → ∀ p, OtherAt st info v a.store r p → p.overlaps z = false
  changed : ∀ r d h old ty, st.formal? r = some d → a.capture d = some h →
    st.rootVer r = some old → st.tyOf old = some ty →
    (callWritten σ st info).rootVer r ≠ some old → ReferentThere σ b.store ty h ∧
    ∀ w, contentValue (evalAll σ v st) old = some w → ∀ p, PathAt st info v a.store r p →
      ∃ q, TypedCut σ row d ty h w b.store q ∧ q <+: p
  window : ∀ op, σ.rowOp info.callee = some op → ∀ t ∈ (tableCall st info op).targets,
    ∀ d h, st.formal? t.src.root = some d → a.capture d = some h →
      ∀ p q, t.place v (evalAll σ v st) = some (p, q) → BelowCut row d h p q

theorem call_written_bases (laws : StateLaws σ) (wf : st.WellFormed = true)
    (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ row a.store)) (cuts : ReturnCuts row st info v a b)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (folded : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) (callWritten σ st info)) :
    AtFormals (callWritten σ st info) u (ValueAt σ row b.store) := by
  intro r d atEnd
  have inv := folded.inv
  have formal := (JoinCovered.formal_same wf inv.wf.wellFormed inv.rooted.known r).symm.trans atEnd
  obtain ⟨old, ty, h, root, type, capture, value⟩ := before.current laws cover formal
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, old) (mem_of_lookup _ root)
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨c, t, F⟩ := Iterations.formalParts_of laws agree
  have eq := Option.some.inj (F.capture.symm.trans capture)
  subst c
  have eq := Option.some.inj (F.verTy.symm.trans type)
  subst t
  have cap := captured laws cover formal root (parameter_root rooted formal root) capture
  obtain ⟨last, ver⟩ := Option.isSome_iff_exists.mp (folded.rooted r (by rw [root]; rfl))
  have nodes := inv.rooted.adds.nodes
  obtain ⟨entry, held⟩ := wf_known wf (r, d) (known_of_formal formal)
  have same : evalAll σ u st = evalAll σ v st := by
    rw [supply]
    exact evalAll_supply v st _ newInputs_fresh
  refine ⟨last, _, _, ver, (tyOf_cases wf inv.wf.wellFormed nodes (.inl (has_of_isVer entry))).trans F.entryTy,
    (content_cases u wf inv.wf.wellFormed nodes (.inl (has_of_isVal held))).trans (by rw [same]; exact capture), ?_⟩
  obtain ⟨_, others⟩ := call_fold_at wf supply folded root ver
  refine call_version_at laws wf rooted cover returned supply folded formal cap root ver value ?_
    (range_of_capture (d := d) F.held) ?_
  · rw [others]
    exact cuts.apart _ _ _ formal cap
  intro ne
  apply cuts.changed _ _ _ _ _ formal cap root type
  intro unchanged
  have eq := Option.some.inj (ver.symm.trans unchanged)
  subst last
  apply ne
  rw [content_cases u wf inv.wf.wellFormed nodes
    (.inl (has_of_isVer (wf_rootVer wf (r, old) (mem_of_lookup _ root)))), same]

private theorem stored_nodes (site : String) (c : TableCall) (xs : List (Nat × TableTarget)) (S : State σ) :
    ∀ n ∈ S.nodes, n ∈ (xs.foldl (storedStep site c) S).nodes := by
  induction xs generalizing S with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro n mem
    refine ih _ n ?_
    unfold storedStep
    split
    · split
      · exact addNode_keeps _ _ _ _ n mem
      · exact mem
    · exact mem

/-- Follow one root through all the stored nodes. The predicate is
evaluated in the final graph, even when several targets share a root. -/
private theorem stored_fold {site : String} {c : TableCall} {S T : State σ} {r old : String} {ty : σ.Ty}
    (xs : List (Nat × TableTarget)) (sub : ∀ x ∈ xs, x ∈ c.windows)
    (final : xs.foldl (storedStep site c) S = T) (wf : T.WellFormed = true)
    (P : String → Prop) (step : ∀ k t, (k, t) ∈ c.windows → r = t.src.root → ∀ prev name,
      T.node? name = some ⟨name, .ver (.stored prev c k t), ty⟩ → P prev → P name)
    (root : S.rootVer r = some old) (type : S.tyOf old = some ty) (prior : P old) :
    ∃ ver, T.rootVer r = some ver ∧ P ver := by
  induction xs generalizing S old with
  | nil =>
    change S = T at final
    subst T
    exact ⟨_, root, prior⟩
  | cons x xs ih =>
    obtain ⟨k, t⟩ := x
    have member := sub (k, t) List.mem_cons_self
    have tail : ∀ y ∈ xs, y ∈ c.windows := fun y hy => sub y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons] at final
    have inside : ∀ n ∈ (storedStep site c S (k, t)).nodes, n ∈ T.nodes := by
      rw [← final]
      exact stored_nodes site c xs _
    unfold storedStep at final inside
    dsimp only at final inside
    cases hv : S.rootVer t.src.root with
    | none =>
      rw [hv] at final
      exact ih tail final root type prior
    | some prev =>
      rw [hv] at final inside
      dsimp only at final inside
      cases ht : S.tyOf prev with
      | none =>
        rw [ht] at final
        exact ih tail final root type prior
      | some tTy =>
        rw [ht] at final inside
        dsimp only at final inside
        obtain ⟨_, fresh, _⟩ := unused_apart S s!"{site} row {k}" []
        generalize S.unused s!"{site} row {k}" = name at fresh final inside
        let kind := NodeKind.ver (.stored prev c k t)
        by_cases eq : r = t.src.root
        · rw [eq] at root
          have e := Option.some.inj (hv.symm.trans root)
          subst old
          have e := Option.some.inj (ht.symm.trans type)
          subst tTy
          refine ih tail final (by rw [eq]; exact setRoot_rootVer_self _ _ _)
            (show (S.addNode name kind ty).tyOf name = some ty from
              Extend.tyOf_of_node? (addNode_node?_self S name kind ty fresh)) ?_
          refine step k t member eq prev name ?_ prior
          have mem : (⟨name, kind, ty⟩ : SNode σ) ∈ (S.addNode name kind ty).nodes := by
            rw [addNode_nodes S name kind ty fresh]
            exact List.mem_cons_self
          exact node?_of_mem (wf_parts wf).1 (inside _ mem)
        · have ne : old ≠ name := by
            intro h
            rw [← h, has_of_tyOf type] at fresh
            contradiction
          refine ih tail final ?_ ((addNode_tyOf_ne S name kind tTy ne).trans type) prior
          rw [setRoot_rootVer_ne _ _ eq]
          unfold State.rootVer
          rw [addNode_roots]
          exact root

private theorem windows_before {op : String} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (ValueAt σ row a.store)) (cuts : ReturnCuts row st info v a b)
    (table : σ.rowOp info.callee = some op) :
    ∀ t ∈ (tableCall st info op).targets, ∀ p q, t.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) t.before).bind (·.at? q) = ownedAt a.store p := by
  intro t member p q hit
  obtain ⟨_, _, _, _, _, root, shape⟩ := tableTarget_spec member
  have ver : st.rootVer t.src.root = some t.before := by rw [shape]; exact root
  cases formal : st.formal? t.src.root with
  | some d =>
    obtain ⟨old, _, h, first, _, cap, value⟩ := before.current laws cover formal
    have eq := Option.some.inj (first.symm.trans ver)
    subst old
    have held := captured laws cover formal ver (parameter_root rooted formal ver) cap
    exact value.window (cuts.window op table t member d h formal held p q hit)
  | none =>
    obtain ⟨_, type⟩ := tyOf_of_has (has_of_isVer (wf_rootVer wf (t.src.root, t.before) (mem_of_lookup _ ver)))
    obtain ⟨z, placed, same, _⟩ := ordinary_at cover formal ver type
    have projection : t.src.projection = none := by
      rw [shape] at formal ⊢
      change st.formal? t.target.root = none at formal
      change st.projectionOf t.target.root = none
      simp [State.projectionOf, formal]
    unfold TableTarget.place at hit
    split at hit
    · split at hit
      · obtain ⟨q', path, eq⟩ := Option.map_eq_some_iff.mp hit
        cases eq
        rw [cover.2.1, placed] at path
        have land := path_plain (ks := []) projection path
        simp only [placeOf, Option.some.injEq] at land
        rw [← land, contentValue_eq, ← same, ← ownedAt_eq, ownedAt_suffix]
      · cases hit
    · cases hit

theorem call_valued_bases (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (args : ReturnArgs σ st info v params) (returned : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ row a.store)) (cuts : ReturnCuts row st info v a b)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (folded : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) (callWritten σ st info)) :
    AtFormals (callValued σ st info) u (ValueAt σ row b.store) := by
  have rooted : st.formalsRooted = true := by
    cases hr : st.formalsRooted with
    | true => rfl
    | false => simp [CallInfo.formedIn, CallInfo.argumentsFormed, hr] at formed
  have written := call_written_bases laws wf rooted cover returned before cuts supply folded
  cases table : σ.rowOp info.callee with
  | none => simpa only [callValued, table] using written
  | some op =>
    have windows := windows_before laws wf rooted cover before cuts table
    have inv := callValued_inv laws (wellFormed_iff.mp wf) (callFormed_of formed)
    have mid := folded.inv.wf.wellFormed
    have last := inv.wf.wellFormed
    have nodes := callValued_nodes st info
    intro r d after
    have formal := (JoinCovered.formal_same wf last inv.rooted.known r).symm.trans after
    have known := (JoinCovered.formal_same wf mid folded.inv.rooted.known r).trans formal
    obtain ⟨ver, ty, h, found, entry, cap, value⟩ := written r d known
    obtain ⟨old, root, equal, _⟩ := folded.ver r ver found
    obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, old) (mem_of_lookup _ root)
    dsimp only at agree
    unfold RootAgreement at agree
    rw [formal] at agree
    obtain ⟨_, _, F⟩ := Iterations.formalParts_of laws agree
    have sub := folded.inv.rooted.adds.nodes
    have type := equal.trans ((tyOf_cases wf mid sub (.inl (has_of_isVer F.isVer))).trans
      (F.verTy.trans (F.entryTy.symm.trans ((tyOf_cases wf mid sub (.inl (has_of_isVer F.isEntry))).symm.trans entry))))
    have held := has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2
    have original := cap
    rw [content_cases u wf mid sub (.inl held), supply, evalAll_supply v st _ newInputs_fresh] at original
    have physical := captured laws cover formal root (parameter_root rooted formal root) original
    let P := fun name => ValueAt σ row b.store r d ty h (contentValue (evalAll σ u (callValued σ st info)) name)
    have prior : P ver := by
      unfold P
      rw [contentValue_cases u mid last nodes (.inl (has_of_tyOf type))]
      exact value
    have step : ∀ k t, (k, t) ∈ (tableCall st info op).windows → r = t.src.root → ∀ prev name,
        (callValued σ st info).node? name = some ⟨name, .ver (.stored prev (tableCall st info op) k t), ty⟩ →
        P prev → P name := by
      intro k t member eq prev name node val
      exact stored_version_at laws wf formed args returned table windows member supply node val
        (cuts.window op table t (windows_targets member) d h (by rw [← eq]; exact formal) physical)
    obtain ⟨name, root', result'⟩ := stored_fold (site := info.site) (c := tableCall st info op) (S := callWritten σ st info) (tableCall st info op).windows
      (fun _ hx => hx) (by simp only [callValued, table]) last P step found type prior
    have has := has_of_isVal (wf_known mid (r, d) (known_of_formal known)).2
    exact ⟨name, ty, h, root', (tyOf_cases mid last nodes (.inl (has_of_tyOf entry))).trans entry,
      (content_cases u mid last nodes (.inl has)).trans cap, result'⟩

/-- The raw continuation, its roots and its selected clause inputs
all use the witness of the very same return. -/
theorem call_selection_at {prior : SValuation → Prop} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (input : prior v) (covered : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store b.store b.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store b.store b.history))
    (before : AtFormals st v (ValueAt σ row a.store)) (cuts : ReturnCuts row st info v a b) :
    let raw := callContinuation σ st info
    ∃ w, FromCall st info a b result.held prior w ∧ CoversUnder σ raw b w ∧
      AtFormals raw w (ValueAt σ row b.store) ∧ VersionsTyped raw w ∧
      ∀ c ∈ info.returnClauses, ∀ x ∈ c.1.readUses, ∀ tag y, x.selection = some tag →
        x.mapped (callReadMap σ st info).2 = some y → (callReadMap σ st info).2.length x.root = none →
        ∃ z ty, Holds1 raw w y z ty ∧ typedHeld σ (.owned z) ty = true := by
  obtain ⟨w, from_, raw, ⟨_, _, _, _, keeps, _, supply, folded, _⟩, selected⟩ :=
    call_inputs laws wf formed input covered returned args res posts invs
  have valued := call_valued_bases laws wf formed covered args returned before cuts supply folded
  have inv := callValued_inv laws (wellFormed_iff.mp wf) (callFormed_of formed)
  obtain ⟨quiet, final⟩ := callContinuation_quiet laws (wellFormed_iff.mp wf) formed
  have values := valued.kept inv.wf.wellFormed final.wellFormed quiet.adds.nodes quiet.roots quiet.known keeps
  exact ⟨w, from_, raw, values, (raw_bases laws raw values).2, selected⟩

end Kernel.StateProof
