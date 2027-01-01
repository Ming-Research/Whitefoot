module

public import Whitefoot.DescribeProof.Expressions.BindingKeys
public import Whitefoot.DescribeProof.Expressions.PlacePremises
public import Whitefoot.DescribeProof.KnownReferents.FixedSources
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.RootKeys.AtRead

/-!
# A known run at the producing read (#2272)

The canonical node at a read of a fixed whole binding is the original
formal capture, including after copies. No use after the cut is needed.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend KnownReferents

/-- At the cut keep the same complete target list as at the read.
The intervening operands need not keep the original holder valid. -/
theorem fixed_targets {σ : StateSetting} (laws : StateLaws σ) {st : State σ}
    (wf : WF st) {r ref ver x : String} {ty : σ.Ty} {ts : List RefTarget}
    (fixed : FixedValue st ver x ty ts) (own : st.formal? r = none) (version : st.rootVer r = some ver)
    {rest : List (Act σ)} (formed : st.actsFormed (.read ref r [] :: rest) = true) :
    let T := st.applyAll (.read ref r [] :: rest)
    T.canon ref = x ∧ T.node? x = some ⟨x, .val (.ref ts), ty⟩ ∧
      T.targetsOf T.nodes.length x = ts ∧ T.targetsOf T.nodes.length ref = ts := by
  intro T
  obtain ⟨one, more⟩ := RootTypes.formed_cons formed
  obtain ⟨canon, node, _⟩ := fixed.read laws wf one own version
  have wt := RootTypes.perform_wf laws wf one
  have keeps := RootTypes.keeps_acts laws wt more
  have named : RootTypes.valueTy (st.perform (.read ref r [])) ref = some ty := by
    unfold RootTypes.valueTy State.tyOf
    rw [canon, node]
    rfl
  have same : T.canon ref = x := (keeps.names.canon (RootTypes.known_of_ty named)).trans canon
  have final : T.node? x = some ⟨x, .val (.ref ts), ty⟩ := keeps.nodes _ _ node
  have well : WF T := RootTypes.applyAll_wf laws wf formed
  have targets : ∀ r, T.canon r = x → T.targetsOf T.nodes.length r = ts := by
    intro r alias
    have mem := (node?_mem final).1
    cases eq : T.nodes with
    | nil => rw [eq] at mem; cases mem
    | cons =>
      rw [List.length_cons, State.targetsOf, State.targetsVia, alias, final]
      rfl
  exact ⟨same, final, targets x (node_alias well final), targets ref same⟩

private theorem fixed_run {σ : StateSetting} (laws : StateLaws σ) {st : State σ}
    {F : KnownReferents.Fixes} (wf : WF st) (good : KnownReferents.Good F st) {r root ref ver : String}
    (points : F.refers r root) (own : st.formal? r = none) (version : st.rootVer r = some ver)
    {rest : List (Act σ)} (formed : st.actsFormed (.read ref r [] :: rest) = true)
    (roots : Formed.Rootless (.read ref r [] :: rest))
    {v : SValuation} {rb es ks}
    (value : let T := st.applyAll (.read ref r [] :: rest)
      contentIn (evalAll σ v T) (T.canon ref) = some (.range rb es ks)) :
    let T := st.applyAll (.read ref r [] :: rest)
    T.startsInRun (.root root) = true ∧ runElements T (evalAll σ v T) (.root root) = some es := by
  intro T
  obtain ⟨_, x, t, ty, n1, n2, _, _, cond, choice, capture, source⟩ := good.held r root ver points version
  have fixed : FixedValue st ver x ty [t] := ⟨n1, n2, by simp⟩
  obtain ⟨same, final, targets, _⟩ := fixed_targets laws wf fixed own version formed
  have well : WF T := RootTypes.applyAll_wf laws wf formed
  change contentIn (evalAll σ v T) (T.canon ref) = some (.range rb es ks) at value
  rw [same] at value
  have notPlain : t.capture ≠ .plain :=
    fun eq => plain_not_range well.wellFormed final cond choice eq value _ _ _ rfl
  obtain ⟨d, found, mode, run⟩ : ∃ d, F.known.lookup root = some d ∧ d.mode.isSome = true ∧
      t.capture.isRun = true := by
    unfold Fixes.capture at capture
    cases e : F.known.lookup root with
    | none =>
      rw [e] at capture
      exact False.elim (notPlain capture)
    | some d =>
      rw [e, Option.bind_some] at capture
      cases k : d.mode with
      | none =>
        rw [k] at capture
        exact False.elim (notPlain capture)
      | some m =>
        rw [k] at capture
        exact ⟨d, rfl, by simp [k], by rw [capture]; rfl⟩
  obtain ⟨d', found', name⟩ := source run
  cases Option.some.inj (found.symm.trans found')
  have formal : T.formal? root = some d :=
    (BindingKeys.formal_after laws root wf.wellFormed formed roots).trans
      (by rw [formal_known wf, good.known, found])
  have projection : T.projectionOf root = some x := by
    unfold State.projectionOf
    rw [formal]
    simp [mode, name, guard]
  constructor
  · change (T.projectionOf root).any (fun ref => (T.targetsOf T.nodes.length ref).any (·.capture.isRun)) = true
    rw [projection, Option.any_some, targets, List.any_cons, run, Bool.true_or]
  · simp [runElements, formal, name, value]

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The known-root case of RunsHeld, at any prefix containing the producing read. -/
theorem known_run (given : OperandPremises env start received m prior s f K fn rd q written)
    {p at_ ref after later st c out root}
    (cut : MadeCut R src m prior s f fn rd q written p at_ ref after later st c out)
    (known : at_.root = some root) (v : SValuation) (admit : out v)
    (covers : CoversUnder (R.setting src) st c v) (rb es ks)
    (value : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range rb es ks)) :
    st.startsInRun (.root root) = true ∧ runElements st (evalAll (R.setting src) v st) (.root root) = some es := by
  obtain ⟨_, _, H⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  obtain ⟨name, fuel, done, S, b, held, found, makes, edge, placed, taken, rfl⟩ := cut.acts
  obtain ⟨x, r, scope, how⟩ := BindingKeys.shape found known
  rcases how with ⟨plain, _⟩ | ⟨y, tail, through, refers, eq⟩
  · cases plain.symm.trans cut.through
  have sameName := Option.some.inj (through.symm.trans cut.through)
  subst ref
  cases done with
  | nil =>
    obtain ⟨_, mem, _⟩ := makes
    cases mem
  | cons act rest =>
    have firstAct := (List.cons.inj eq).1
    subst act
    have own := (edge.based H.accepts H.reads H.laws given.based scope).1
    have formed := (RootTypes.formed_append (edge.formed H.accepts H.reads H.laws).2).1
    have roots : Formed.Rootless (.read y r [] :: rest) :=
      fun a ha => Formed.place_rootless found a (List.mem_append_left _ ha)
    have capture : S.capturePath r [] = true := by
      have one := (RootTypes.formed_cons formed).1
      simp only [Act.formedIn, Bool.and_eq_true] at one
      exact one.1.2
    obtain ⟨ver, version⟩ := version_of_captured capture
    obtain ⟨initial, _, pre, post, _, transfer, rfl, _, ran⟩ := edge
    rw [List.append_assoc] at transfer
    have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
    have ident : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
    let remaining := ((Act.read y r [] :: rest) ++ (after ++ later)) ++ post
    have atPrefix := good_along (G := sourceFixes (R.stateParams src)) H.accepts H.reads H.laws
      (source_sound H.accepts H.reads H.laws) (source_walks R src H.accepts H.reads H.laws) hf
      (SPt.of f.point) initial (pre ++ remaining)
    obtain ⟨wf, good⟩ := atPrefix pre remaining transfer ident rfl
    rcases RootKeys.reading listed refers with points | ⟨guard, rfl⟩
    · exact fixed_run H.laws wf good points own version formed roots value
    obtain ⟨u, holds, first⟩ := (FormsProof.acts_back taken ⟨v, admit, covers⟩).1
    obtain ⟨h, get, _, read⟩ := BindingKeys.read_before H.laws wf.wellFormed formed own version
      (fun a ha => roots a (List.mem_cons_of_mem _ ha)) (placed.base given.based holds first scope) taken admit covers
    have same := Option.some.inj (read.symm.trans value)
    subst h
    have binds := RootKeys.guard_transfer H.accepts H.reads given.fn_ guard transfer
    have all := transfers_formed R src H.accepts H.reads _ _ _ transfer
    obtain ⟨_, _, entry, _, atEntry, _⟩ := RootTypes.part_placed R src H.accepts H.reads H.laws hf
    have formal := known_param H.reads hf entry (RootTypes.entry_formed atEntry entry)
    have plain : ∀ xs ys, pre ++ remaining = xs ++ ys →
        (initial.applyAll xs).formal? (referentName r) = none := by
      intro xs ys splitAt
      obtain ⟨wt, gt⟩ := atPrefix xs ys transfer ident splitAt
      rw [formal_known wt, gt.known]
      obtain ⟨_, _, _, _, z, _, _, rfl⟩ := guard
      cases lookup : (sourceFixes (R.stateParams src) fn).known.lookup
          (referentName (binderName z (f.point.pos ++ [0]))) with
      | none => rfl
      | some d => exact absurd rfl (KnownReferents.state_apart H.reads hf formal z _ _ (mem_of_lookup _ lookup))
    have startWF := (atPrefix [] (pre ++ remaining) transfer ident rfl).1
    have stored := RootKeys.stored_at first own version
    rw [placed.base given.based holds first scope, Option.bind_some, get] at stored
    exact False.elim ((binds.noKeys H.laws startWF plain (post := remaining) rfl all ran ver version u holds _ stored).2 rb es ks rfl)

end Kernel.DescribeProof
