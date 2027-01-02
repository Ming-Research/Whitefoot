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

/-- A binding that an atomic guard reads holds, as long as there is content to read, a
reference with one plain target and no key set: the row's first acts declare it, and no later
act of the edge replaces what it refers to. -/
theorem guard_read (given : OperandPremises env start received m prior s f K fn rd q written)
    {acts : List (Act (R.setting src))} {S : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {r ver : String} (guard : RootKeys.GuardBinding fn f.point r)
    (edge : OnEdge R src m prior s f acts S b held) (version : S.rootVer r = some ver) {v : SValuation}
    (holds : held v) {h : Held} (content : contentIn (evalAll (R.setting src) v S) ver = some h) :
    h.selectors = [] ∧ (∀ rb es ks, h ≠ .range rb es ks) ∧
      ∃ x ty t, FixedValue S ver x ty [t] ∧ t.capture = .plain := by
  obtain ⟨_, _, H⟩ := given.premises
  obtain ⟨initial, _, pre, post, _, transfer, rfl, _, ran⟩ := edge
  rw [List.append_assoc] at transfer
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have ident : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
  have atPrefix := good_along (G := sourceFixes (R.params src) (R.source src) (R.stateParams src)) H.accepts H.reads H.laws
    (source_sound H.accepts H.reads H.laws) (source_walks R src H.accepts H.reads H.laws) hf
    (SPt.of f.point) initial (pre ++ (acts ++ post))
  have binds := RootKeys.guard_transfer H.accepts H.reads given.fn_ guard transfer
  have all := transfers_formed R src H.accepts H.reads _ _ _ transfer
  obtain ⟨_, _, entry, _, atEntry, _⟩ := RootTypes.part_placed R src H.accepts H.reads H.laws hf
  have formal := known_param H.reads hf entry (RootTypes.entry_formed atEntry entry)
  have plain : ∀ xs ys, pre ++ (acts ++ post) = xs ++ ys →
      (initial.applyAll xs).formal? (referentName r) = none := by
    intro xs ys splitAt
    obtain ⟨wt, gt⟩ := atPrefix xs ys transfer ident splitAt
    rw [formal_known wt, gt.known]
    obtain ⟨_, _, _, _, z, _, _, rfl⟩ := guard
    cases lookup : (sourceFixes (R.params src) (R.source src) (R.stateParams src) fn).known.lookup
        (referentName (binderName z (f.point.pos ++ [0]))) with
    | none => rfl
    | some d => exact absurd rfl (KnownReferents.state_apart H.reads hf formal z _ _ (mem_of_lookup _ lookup))
  have startWF := (atPrefix [] (pre ++ (acts ++ post)) transfer ident rfl).1
  exact binds.noKeys H.laws startWF plain (post := acts ++ post) rfl all ran ver version v holds h content

/-- Where the acts know the root a reference refers to, a run it refers to starts there, at any prefix containing the producing read. -/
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
    have own := (edge.named H.accepts H.reads H.laws given.fn_ listed scope).1
    have formed := (RootTypes.formed_append (edge.formed H.accepts H.reads H.laws).2).1
    have roots : Formed.Rootless (.read y r [] :: rest) :=
      fun a ha => Formed.place_rootless found a (List.mem_append_left _ ha)
    have capture : S.capturePath r [] = true := by
      have one := (RootTypes.formed_cons formed).1
      simp only [Act.formedIn, Bool.and_eq_true] at one
      exact one.1.2
    obtain ⟨ver, version⟩ := version_of_captured capture
    have onEdge := edge
    obtain ⟨initial, _, pre, post, _, transfer, rfl, _, _⟩ := edge
    rw [List.append_assoc] at transfer
    have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
    have ident : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
    let remaining := ((Act.read y r [] :: rest) ++ (after ++ later)) ++ post
    have atPrefix := good_along (G := sourceFixes (R.params src) (R.source src) (R.stateParams src)) H.accepts H.reads H.laws
      (source_sound H.accepts H.reads H.laws) (source_walks R src H.accepts H.reads H.laws) hf
      (SPt.of f.point) initial (pre ++ remaining)
    obtain ⟨wf, good⟩ := atPrefix pre remaining transfer ident rfl
    rcases RootKeys.reading listed refers with points | ⟨guard, rfl⟩
    · exact fixed_run H.laws wf good points own version formed roots value
    obtain ⟨u, holds, first⟩ := (FormsProof.acts_back taken ⟨v, admit, covers⟩).1
    obtain ⟨h, get, _, read⟩ := BindingKeys.read_before H.laws wf.wellFormed formed own version
      (fun a ha => roots a (List.mem_cons_of_mem _ ha)) (placed u holds first x r scope) taken admit covers
    have same := Option.some.inj (read.symm.trans value)
    subst h
    have stored := RootKeys.stored_at first own version
    rw [placed u holds first x r scope, Option.bind_some, get] at stored
    exact False.elim ((guard_read given guard onEdge version holds stored).2.1 rb es ks rfl)

/-- A place that the acts know beside no root is of a run they form, or is the one their
reading gives the binding they read first. -/
theorem referent_shape {σ : StateSetting} {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree}
    {acts : List (Act σ)} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    (nowhere : at_.root = none) {rp : ReferentPlace} (known : at_.referent = some rp) :
    rp.run = true ∨ ∃ x r ref rest, List.lookup x rd.names = some r ∧ at_.through = some ref ∧
      rd.referent r = none ∧ rd.place r = some rp ∧ acts = .read ref r [] :: rest := by
  cases fuel with
  | zero => unfold placeActs at found; cases found
  | succ fuel =>
    unfold placeActs at found
    split at found
    · next x steps _ =>
      obtain ⟨r, scope, found⟩ := Option.bind_eq_some_iff.1 found
      dsimp only at found
      split at found
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        cases found
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 known
        exact .inl rfl
      · split at found
        · split at found
          · obtain ⟨⟨as, path⟩, _, found⟩ := Option.map_eq_some_iff.1 found
            cases found
            exact .inr ⟨x.text, r, _, as, scope, rfl, nowhere, known, rfl⟩
          · obtain ⟨_, _, found⟩ := Option.map_eq_some_iff.1 found
            cases found
            cases nowhere
        · cases found
          cases nowhere
    · cases found

/-- The place a row's reading gives a binding it knows no root of is the source's. -/
theorem part_reading {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {w : Tree → Tree} {r : String}
    {rp : ReferentPlace} (listed : (tree, rd, fuel, q, w) ∈ rowReads prm sp src f pt)
    (nowhere : rd.referent r = none) (place : rd.place r = some rp) :
    selectedReferent (prm.storage src) f pt.pos r = some rp ∧ referentAt f pt.pos r = none := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · next s hs =>
    dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact ⟨place, nowhere⟩
    rcases List.mem_append.1 listed with listed | listed
    · obtain ⟨_, _, is⟩ := List.mem_map.1 listed
      cases is
      exact ⟨place, nowhere⟩
    split at listed
    · cases List.mem_singleton.1 listed
      change (if (boundIn s.stmt 0 (pt.pos ++ [0])).any (·.2 == r) then some (referentName r)
        else referentAt f pt.pos r) = none at nowhere
      change (if (boundIn s.stmt 0 (pt.pos ++ [0])).any (·.2 == r) then some { root := referentName r }
        else selectedReferent (prm.storage src) f pt.pos r) = some rp at place
      split at nowhere
      · cases nowhere
      · next other =>
        rw [ite_eq_right other] at place
        exact ⟨place, nowhere⟩
    · cases listed

/-- Where the acts know the place within a root that a reference refers to and its every
subscript, and the reference refers to the elements of a run, that place is of a run: a
reference to any other fixed place keeps a target that is no run, through copies, calls,
joins and loops. -/
theorem known_place (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) {p at_ ref after later st c out rp}
    (cut : MadeCut R src m prior s f fn rd q written p at_ ref after later st c out)
    (nowhere : at_.root = none) (known : at_.referent = some rp) (named : rp.path.contains (.index "*") = false)
    (v : SValuation) (admit : out v) (covers : CoversUnder (R.setting src) st c v) (rb es ks)
    (value : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range rb es ks)) : rp.run = true := by
  obtain ⟨_, _, H⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  obtain ⟨name, fuel, done, S, b, held, found, makes, edge, placed, taken, rfl⟩ := cut.acts
  rcases referent_shape found nowhere known with run | ⟨x, r, y, tail, scope, through, root, place, eq⟩
  · exact run
  cases off : rp.run with
  | true => rfl
  | false =>
    exfalso
    have sameName := Option.some.inj (through.symm.trans cut.through)
    subst ref
    cases done with
    | nil =>
      obtain ⟨_, mem, _⟩ := makes
      cases mem
    | cons act rest =>
      have firstAct := (List.cons.inj eq).1
      subst act
      have own := (edge.named H.accepts H.reads H.laws given.fn_ listed scope).1
      have formed := (RootTypes.formed_append (edge.formed H.accepts H.reads H.laws).2).1
      have capture : S.capturePath r [] = true := by
        have one := (RootTypes.formed_cons formed).1
        simp only [Act.formedIn, Bool.and_eq_true] at one
        exact one.1.2
      obtain ⟨ver, version⟩ := version_of_captured capture
      obtain ⟨initial, _, pre, post, _, transfer, rfl, _, _⟩ := edge
      rw [List.append_assoc] at transfer
      have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
      have ident : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
      obtain ⟨wf, good⟩ := good_along
        (G := sourceFixes (R.params src) (R.source src) (R.stateParams src)) H.accepts H.reads H.laws
        (source_sound H.accepts H.reads H.laws) (source_walks R src H.accepts H.reads H.laws) hf
        (SPt.of f.point) initial _ pre _ transfer ident rfl
      obtain ⟨selected, unknown⟩ := part_reading listed root place
      have spot : SpotOf ((R.params src).storage (R.source src)) fn r rp.root rp.path :=
        selected_spot selected off named unknown
      obtain ⟨z, ty, ts, fixed, plain⟩ := (good.parts r _ _ ver spot version).2.off
      obtain ⟨_, _, _, all⟩ := fixed_targets H.laws wf fixed own version formed
      obtain ⟨t, mem, run⟩ := targets cut v admit covers rb es ks value
      rw [all] at mem
      rw [plain t mem] at run
      cases run

end Kernel.DescribeProof
