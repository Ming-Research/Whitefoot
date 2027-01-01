module

public import Whitefoot.DescribeProof.ReferentVersions.CallSeparation
public import Whitefoot.DescribeProof.ReferentVersions.Stored

/-! # The caller's versions at the actual return valuation -/

@[expose] public section


namespace Kernel.StateProof

open Kernel.StateProof.CallWrites ReferentVersions Growing Extend Writes

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a b : ArrivalAt σ}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {row : List RowEntry} {alive : String → Prop} {v u : SValuation}

/-- Window operands under a formal have a common cut in the caller's row
at argument evaluation, independently of whether the call returns. -/
def WindowCuts (row : List RowEntry) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (a : ArrivalAt σ) : Prop :=
  ∀ op, σ.rowOp info.callee = some op → ∀ t ∈ (tableCall st info op).targets,
    ∀ d h, st.formal? t.src.root = some d → a.capture d = some h →
      ∀ p q, t.place v (evalAll σ v st) = some (p, q) → BelowCut row d h p q

/-- Only physical places under a parameter's row are compared. A parameter that is
not followed needs nothing, nor one whose version the call did not change. -/
structure ReturnCuts (row : List RowEntry) (alive : String → Prop) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (a b : ArrivalAt σ) : Prop where
  apart : ∀ r d h, st.formal? r = some d → a.capture d = some h →
    ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ∀ cut z, CutPath e h cut z → ∀ p, OtherAt st info v a.store r p → p.overlaps z = false
  changed : ∀ r d h old new ty, st.formal? r = some d → Tracked row alive r d → a.capture d = some h →
    st.rootVer r = some old → st.tyOf old = some ty → (callWritten σ st info).rootVer r = some new →
    contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old → ReferentThere σ b.store ty h ∧
    ∀ w, contentValue (evalAll σ v st) old = some w → ∀ p, PathAt st info v a.store r p →
      ∃ q, TypedCut σ row d ty h w b.store q ∧ q <+: p
  window : WindowCuts row st info v a

theorem call_written_bases (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ row alive a.store)) (cuts : ReturnCuts row alive st info v a b)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (folded : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) (callWritten σ st info)) :
    AtFormals (callWritten σ st info) u (ValueAt σ row alive b.store) := by
  have same : evalAll σ u st = evalAll σ v st := by
    rw [supply]
    exact evalAll_supply v st _ newInputs_fresh
  have keeps : KeepsInputs st v u := by
    intro n _
    rw [same]
  have inputs : CallInputs st info b u := by
    intro n mem fresh old start src reg kind
    rw [supply]
    exact newInputs_own folded.inv.wf v mem fresh kind
  refine before.regions laws wf formed cover returned keeps (by subst u; rfl)
    (by subst u; rfl) inputs ⟨cuts.apart, ?_⟩
  intro r d h old last ty formal tracked cap root ver entry ne
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, old) (mem_of_lookup _ root)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨_, t, F⟩ := Iterations.formalParts_of laws agree
  have eq := Option.some.inj (F.entryTy.symm.trans entry)
  subst t
  exact cuts.changed _ _ _ _ _ _ formal tracked cap root F.verTy ver (by rw [← supply]; exact ne)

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

/-- Agreement needed at the physical operand of an operation. -/
def MatchesWindows (row : List RowEntry) (s : Store)
    (P : String → FormalReads → σ.Ty → Held → Option Owned → Prop) : Prop :=
  ∀ r d ty h x, P r d ty h x → ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → AgreesAt s e h x

variable {P Q : String → FormalReads → σ.Ty → Held → Option Owned → Prop}

/-- Before a call, the version each table target reads agrees with the store
at the window the target selects. -/
theorem windows_before {op : String} (laws : StateLaws σ)
    (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v)
    (before : AtFormals st v P) (agree : MatchesWindows row a.store P)
    (below : WindowCuts row st info v a)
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
    exact (below op table t member d h formal held p q hit).window (agree _ _ _ _ _ value)
  | none =>
    obtain ⟨z, placed, agreed⟩ := cover.2.2.2.1 (t.src.root, t.before) (mem_of_lookup _ ver)
    unfold RootAgreement at agreed
    dsimp only at placed agreed
    rw [formal] at agreed
    have same := agreed.1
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

theorem windows_before_of_cuts {op : String} (laws : StateLaws σ)
    (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (ValueAt σ row alive a.store)) (cuts : WindowCuts row st info v a)
    (table : σ.rowOp info.callee = some op) :
    ∀ t ∈ (tableCall st info op).targets, ∀ p q, t.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) t.before).bind (·.at? q) = ownedAt a.store p :=
  windows_before laws rooted cover before (fun _ _ _ _ _ x => x.agrees) cuts table

theorem stored_formals (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (args : ReturnArgs σ st info v params) (returned : CallReturned σ st info v a b params result)
    (before : AtFormals st v P) (agree : MatchesWindows row a.store P)
    (below : WindowCuts row st info v a)
    (written : AtFormals (callWritten σ st info) u Q) (matchesAfter : MatchesWindows row b.store Q)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (folded : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) (callWritten σ st info)) :
    AtFormals (callValued σ st info) u Q := by
  have rooted := call_rooted formed
  cases table : σ.rowOp info.callee with
  | none => simpa only [callValued, table] using written
  | some op =>
    have windows := windows_before laws rooted cover before agree below table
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
    let Holds := fun name => Q r d ty h (contentValue (evalAll σ u (callValued σ st info)) name)
    have prior : Holds ver := by
      unfold Holds
      rw [contentValue_cases u mid last nodes (.inl (has_of_tyOf type))]
      exact value
    have step : ∀ k t, (k, t) ∈ (tableCall st info op).windows → r = t.src.root → ∀ prev name,
        (callValued σ st info).node? name = some ⟨name, .ver (.stored prev (tableCall st info op) k t), ty⟩ →
        Holds prev → Holds name := by
      intro k t member eq prev name node val
      have same := stored_same laws wf formed args returned table windows member supply node fun p q chosen =>
        (below op table t (windows_targets member) d h (by rw [← eq]; exact formal) physical p q chosen).window
          (matchesAfter r d ty h _ val)
      change Q r d ty h (contentValue (evalAll σ u (callValued σ st info)) name)
      rw [contentValue_eq, same, ← contentValue_eq]
      exact val
    obtain ⟨name, root', result'⟩ := stored_fold (site := info.site) (c := tableCall st info op) (S := callWritten σ st info) (tableCall st info op).windows
      (fun _ hx => hx) (by simp only [callValued, table]) last Holds step found type prior
    have has := has_of_isVal (wf_known mid (r, d) (known_of_formal known)).2
    exact ⟨name, ty, h, root', (tyOf_cases mid last nodes (.inl (has_of_tyOf entry))).trans entry,
      (content_cases u mid last nodes (.inl has)).trans cap, result'⟩

theorem call_valued_bases (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (args : ReturnArgs σ st info v params) (returned : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ row alive a.store)) (cuts : ReturnCuts row alive st info v a b)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (folded : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) (callWritten σ st info)) :
    AtFormals (callValued σ st info) u (ValueAt σ row alive b.store) := by
  have written := call_written_bases laws wf formed cover returned before cuts supply folded
  exact stored_formals laws wf formed cover args returned before (fun _ _ _ _ _ x => x.agrees)
    cuts.window written (fun _ _ _ _ _ x => x.agrees) supply folded

end Kernel.StateProof
