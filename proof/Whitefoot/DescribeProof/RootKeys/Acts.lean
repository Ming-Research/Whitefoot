module

public import Whitefoot.DescribeProof.KnownReferents.Transfers
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.StateProof.Edges

/-!
# Key sets at the declaration of a reference and through later acts

The parameter's entry version has the content of the reference passed in,
even when the current history no longer lets us use it. Reading the key sets
from that version makes the invariant independent of history. At a use,
`keys_eq` connects this reading to the one guarded by validity.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootKeys

open StateProof StateProof.Growing StateProof.ValueActs KnownReferents
open StateProof.Extend hiding Plain

variable {σ : StateSetting} {F : KnownReferents.Fixes} {st T : State σ} {v w : SValuation}
  {a b c : ArrivalAt σ} {r R ver : String}

def keys (F : KnownReferents.Fixes) (st : State σ) (v : SValuation) (R : String) : List Place :=
  match F.known.lookup R with
  | none => []
  | some d => ((contentIn (evalAll σ v st) (entryVerName d.parameter)).map Held.selectors).getD []

def Carries (F : KnownReferents.Fixes) (st : State σ) (v : SValuation) : Prop :=
  ∀ r R ver, F.refers r R → st.rootVer r = some ver →
    ∀ h, contentIn (evalAll σ v st) ver = some h → h.selectors = keys F st v R

theorem ordinary (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (hr : F.Whole r) : st.formal? r = none := by
  rw [formal_known wf, g.known]
  cases found : F.known.lookup r with
  | none => rfl
  | some d => exact absurd hr (S.apart _ (lookup_some_mem found))

theorem version_has (wf : WF st) (hv : st.rootVer r = some ver) : st.has ver = true :=
  has_of_isVer (wf_rootVer wf.wellFormed _ (mem_of_lookup _ hv))

theorem keys_eq (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (cover : CoversUnder σ st a v)
    (hr : F.refers r R) (valid : formalValid st a R = true) : keys F st v R = rootKeys st a R := by
  unfold keys rootKeys rootSource
  unfold formalValid at valid
  rw [formal_known wf, g.known] at valid ⊢
  cases found : F.known.lookup R with
  | none => cases a.place R <;> rfl
  | some d =>
    have passed := S.passes r R d hr (lookup_some_mem found)
    have hv := g.passed d.parameter passed
    obtain ⟨p, place, agree⟩ := cover.2.2.2.1 _ (mem_of_lookup _ hv)
    change a.place d.parameter = some p at place
    change RootAgreement st _ _ _ d.parameter (entryVerName d.parameter) p at agree
    unfold RootAgreement at agree
    rw [ordinary S wf g (S.whole _ passed)] at agree
    have entry := (agree.2.2 (version_has wf hv)).1
    have live : σ.refValid a.history p.root = true := by simpa [found, place] using valid
    simp [ArrivalAt.capture, place, live, entry, guard]

/-- An ordinary binding's version reads the place assigned to it. -/
theorem stored_at (cover : CoversUnder σ st a v) (plain : st.formal? r = none)
    (hv : st.rootVer r = some ver) :
    contentIn (evalAll σ v st) ver = (a.place r).bind a.store.get? := by
  obtain ⟨p, place, agree⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ hv)
  change a.place r = some p at place
  change RootAgreement st _ _ _ r ver p at agree
  unfold RootAgreement at agree
  rw [plain] at agree
  rw [place]
  exact agree.1.symm

theorem stored (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (cover : CoversUnder σ st a v)
    (hr : F.Whole r) (hv : st.rootVer r = some ver) :
    contentIn (evalAll σ v st) ver = (a.place r).bind a.store.get? :=
  stored_at cover (ordinary S wf g hr) hv

/-- Two covered readings of the same store agree on all the references
that both states name, including the parameters that supplied their keys.
This applies to a join even when the valuations make different choices. -/
theorem same_store (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (cover : CoversUnder σ st a v)
    (wt : WF T) (gt : KnownReferents.Good F T) (after : CoversUnder σ T b w)
    (places : b.place = a.place) (store : b.store = a.store)
    (old : ∀ r, F.Whole r → (T.rootVer r).isSome = true → (st.rootVer r).isSome = true)
    (held : Carries F st v) : Carries F T w := by
  have equal : ∀ {y x z}, F.Whole y → st.rootVer y = some x → T.rootVer y = some z →
      contentIn (evalAll σ w T) z = contentIn (evalAll σ v st) x := by
    intro y x z whole hx hz
    rw [stored S wt gt after whole hz, stored S wf g cover whole hx, places, store]
  intro r R z hr hz h content
  have whole : F.Whole r := F.whole_of hr
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (old r whole (by rw [hz]; rfl))
  rw [equal whole hx hz] at content
  rw [held r R x hr hx h content]
  unfold keys
  cases found : F.known.lookup R with
  | none => rfl
  | some d =>
    have passed := S.passes r R d hr (lookup_some_mem found)
    dsimp only
    rw [equal (S.whole _ passed) (g.passed _ passed) (gt.passed _ passed)]

/-- The uses of an old version need just this equality, including across a
transfer that retains only the entering nodes of a loop. -/
def Kept (st : State σ) (v : SValuation) (T : State σ) (w : SValuation) : Prop :=
  ∀ x, st.has x = true → contentIn (evalAll σ w T) x = contentIn (evalAll σ v st) x

theorem kept_of_sub (wf : WF st) (wt : WF T) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    (keeps : KeepsInputs st v w) : Kept st v T w :=
  fun _ => FormsProof.content_carried wf.wellFormed wt.wellFormed sub keeps

theorem keys_kept (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (kept : Kept st v T w)
    (hr : F.refers r R) : keys F T w R = keys F st v R := by
  unfold keys
  cases found : F.known.lookup R with
  | none => rfl
  | some d =>
    have hv := g.passed d.parameter (S.passes r R d hr (lookup_some_mem found))
    dsimp only
    rw [kept _ (version_has wf hv)]

theorem carry_old (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (held : Carries F st v)
    (kept : Kept st v T w) (hr : F.refers r R) (hv : st.rootVer r = some ver)
    {h : Held} (content : contentIn (evalAll σ w T) ver = some h) : h.selectors = keys F T w R := by
  rw [keys_kept S wf g kept hr]
  rw [kept _ (version_has wf hv)] at content
  exact held r R ver hr hv h content

variable {act : Act σ} {prior : SValuation → Prop}

theorem kept_act (laws : StateLaws σ) (wf : WF st) (formed : act.formedIn st = true)
    (from_ : FromAct st act a b prior w) :
    ∃ v, prior v ∧ CoversUnder σ st a v ∧ Kept st v (st.perform act) w := by
  obtain ⟨v, h, cover, keeps⟩ := FormsProof.fromAct_keeps from_
  obtain ⟨adds, wt⟩ := perform_addsWF laws wf act formed
  exact ⟨v, h, cover, kept_of_sub wf wt adds.nodes keeps⟩

def At (F : KnownReferents.Fixes) (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) : Prop :=
  ∀ v, prior v → CoversUnder σ st a v → Carries F st v

theorem calm_keeps (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) (calm : Calm F act) (formed : act.formedIn st = true) :
    At F (st.perform act) b (FromAct st act a b prior) := by
  intro w from_ _ r R ver hr hv h content
  obtain ⟨v, hprior, cover, kept⟩ := kept_act laws wf formed from_
  refine carry_old S wf g (held v hprior cover) kept hr ?_ content
  cases plain : Formed.lets act with
  | false => exact ((calm_same laws wf g calm formed plain).roots r (F.whole_of hr)).symm.trans hv
  | true =>
    obtain ⟨root, rfl⟩ : ∃ root, act = .leave root := by
      cases act <;> simp [Formed.lets] at plain ⊢
    have mem : (r, ver) ∈ st.roots.filter (·.1 != root) := mem_of_lookup _ hv
    have ne : r ≠ root := bne_iff_ne.1 (List.mem_filter.1 mem).2
    exact (lookup_filter_ne root r ne st.roots).symm.trans hv

/-- A direct formation has the selectors required of it by the act. -/
theorem formed_selectors {name : String} {ty : σ.Ty}
    (formed : (Act.form name R [] ty none).formedIn st = true)
    (from_ : FromAct st (.form name R [] ty none) a b prior w)
    {h : Held} (content : contentIn (evalAll σ w (st.perform (.form name R [] ty none))) name = some h) :
    h.selectors = rootKeys st a R ∧ formalValid st a R = true := by
  obtain ⟨_, _, _, _, _, taken, _, output⟩ := from_
  obtain ⟨_, _, valid, _, _, selected⟩ := taken
  obtain ⟨_, _, node, _⟩ := formed_ref formed
  have val : (st.perform (.form name R [] ty none)).isVal name = true := by
    simp [State.isVal, node]
  rw [output name val, content] at selected
  exact ⟨Option.some.inj selected.1, valid⟩

theorem formed_keys (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    {name : String} {ty : σ.Ty} (hr : F.refers r R)
    (formed : (Act.form name R [] ty none).formedIn st = true)
    (from_ : FromAct st (.form name R [] ty none) a b prior w)
    {h : Held} (content : contentIn (evalAll σ w (st.perform (.form name R [] ty none))) name = some h) :
    h.selectors = keys F (st.perform (.form name R [] ty none)) w R := by
  obtain ⟨v, _, cover, kept⟩ := kept_act laws wf formed from_
  obtain ⟨selected, valid⟩ := formed_selectors formed from_ content
  rw [keys_kept S wf g kept hr, keys_eq S wf g cover hr valid, selected]

/-- A whole read names the same value node as the reference it copies. -/
theorem copied_keys (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) {name y : String} (hy : F.refers y R)
    (formed : (Act.read name y [] : Act σ).formedIn st = true)
    (from_ : FromAct st (.read name y []) a b prior w) {h : Held}
    (content : contentIn (evalAll σ w (st.perform (.read name y [])))
      ((st.perform (.read name y [])).canon name) = some h) :
    h.selectors = keys F (st.perform (.read name y [])) w R := by
  obtain ⟨v, hprior, cover, kept⟩ := kept_act laws wf formed from_
  obtain ⟨vy, hv⟩ : ∃ vy, st.rootVer y = some vy := by
    have captured := formed
    simp only [Act.formedIn, Bool.and_eq_true] at captured
    have path := captured.1.2
    unfold State.capturePath State.versionType at path
    cases at_ : st.rootVer y with
    | none => simp [at_] at path
    | some vy => exact ⟨vy, rfl⟩
  obtain ⟨_, x, t, ty, node, value, _⟩ := g.held y R vy hy hv
  have same := (read_ref laws wf formed (ordinary S wf g (F.whole_of hy)) hv node value).1
  have eq : contentIn (evalAll σ v st) vy = contentIn (evalAll σ v st) x :=
    node_content wf.wellFormed v (node_of_node? node).1
  rw [same, kept x (Growing.has_of_node? value), ← eq] at content
  rw [keys_kept S wf g kept hy]
  exact held v hprior cover y R vy hy hv h content

theorem installed (laws : StateLaws σ) (wf : WF st) {x name : String}
    (formed : (Act.declare x r name ver : Act σ).formedIn st = true)
    (kept : Kept st v (st.perform (.declare x r name ver)) w) :
    contentIn (evalAll σ w (st.perform (.declare x r name ver))) ver =
      contentIn (evalAll σ v st) (st.canon name) := by
  obtain ⟨ty, _, nodes, _⟩ := declare_state formed
  let T := st.perform (.declare x r name ver)
  have mem : (⟨ver, .ver (.value (st.canon name)), ty⟩ : SNode σ) ∈ T.nodes := by
    unfold T
    rw [nodes]
    exact List.mem_cons_self
  have value : contentIn (evalAll σ w T) ver = contentIn (evalAll σ w T) (st.canon name) :=
    node_content (RootTypes.perform_wf laws wf formed).wellFormed w mem
  have has : st.has (st.canon name) = true :=
    has_of_isVal (show st.isVal (st.canon name) = true from (Bool.and_eq_true_iff.1 formed).2)
  exact value.trans (kept _ has)

/-- A declaration installs its operand as a new version. -/
theorem declare_keeps (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) {x name : String}
    (formed : (Act.declare x r name ver : Act σ).formedIn st = true)
    (made : ∀ v, prior v → ∀ R, F.refers r R → ∀ h, contentIn (evalAll σ v st) (st.canon name) = some h →
      h.selectors = keys F st v R) :
    At F (st.perform (.declare x r name ver)) b (FromAct st (.declare x r name ver) a b prior) := by
  intro w from_ _ y R z hy hz h content
  obtain ⟨v, hprior, cover, kept⟩ := kept_act laws wf formed from_
  obtain ⟨_, _, _, roots, _⟩ := declare_state formed
  unfold State.rootVer at hz
  rw [roots, List.lookup_cons] at hz
  by_cases same : y = r
  · subst y
    rw [beq_self_eq_true] at hz
    have eq : ver = z := Option.some.inj hz
    subst z
    rw [installed laws wf formed kept] at content
    rw [keys_kept S wf g kept hy]
    exact made v hprior R hy h content
  · rw [beq_eq_false_iff_ne.2 same, lookup_filter_ne r y same] at hz
    exact carry_old S wf g (held v hprior cover) kept hy hz content

theorem pair_keeps (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) {d : Act σ} (calm : Calm F act) (pair : Pair F act d)
    (formed : act.formedIn st = true) (decl : d.formedIn (st.perform act) = true) :
    At F ((st.perform act).perform d) c (FromAct (st.perform act) d b c (FromAct st act a b prior)) := by
  obtain ⟨x, r, name, ver, rfl, _, _, kind⟩ := pair
  refine declare_keeps laws S (RootTypes.perform_wf laws wf formed) (calm_good laws S wf g calm formed)
    (calm_keeps laws S wf g held calm formed) decl ?_
  intro w from_ R hr h content
  rcases kind with ⟨root, ty, rfl, _, only⟩ | ⟨y, rfl, _, via⟩
  · cases only R hr
    rw [(formed_ref formed).choose_spec.1] at content
    exact formed_keys laws S wf g hr formed from_ content
  · exact copied_keys laws S wf g held (via R hr) formed from_ content

theorem along_from (laws : StateLaws σ) (S : F.Sound) {ok : String → Prop} {acts : List (Act σ)}
    (walk : KnownReferents.WalksFrom F ok acts) :
    ∀ {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop},
      WF st → KnownReferents.Good F st → (∀ x, ok x → OffRuns st x) → At F st a prior → st.actsFormed acts = true →
      ∀ pre post, acts = pre ++ post → ActsTaken σ st pre a b prior out → At F (st.applyAll pre) b out := by
  induction walk with
  | nil =>
    intro st a b prior out _ _ _ held _ pre post eq taken
    cases (List.append_eq_nil_iff.1 eq.symm).1
    cases taken
    exact held
  | @calm ok act acts calm _ ih =>
    intro st a b prior out wf g given held formed pre post eq taken
    cases pre with
    | nil => cases taken; exact held
    | cons head pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      obtain ⟨_, _, from_, tail⟩ := FormsProof.taken_cons taken
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (act.formedIn st && (st.perform act).actsFormed acts) = true from formed)
      exact ih (RootTypes.perform_wf laws wf h1) (calm_good laws S wf g calm h1)
        (fun x h => h.elim (fun makes => makes_off laws S wf g makes h1) fun old => (given x old).act laws wf h1)
        (fun w admit => calm_keeps laws S wf g held calm h1 w (from_ w admit)) h2 pre post rest tail
  | @pair ok act d acts calm pair _ ih =>
    intro st a b prior out wf g given held formed pre post eq taken
    cases pre with
    | nil => cases taken; exact held
    | cons head pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      obtain ⟨h1, more⟩ := Bool.and_eq_true_iff.1
        (show (act.formedIn st && (st.perform act).actsFormed (d :: acts)) = true from formed)
      obtain ⟨_, _, from_, tail⟩ := FormsProof.taken_cons taken
      cases pre with
      | nil =>
        cases tail
        exact fun w admit => calm_keeps laws S wf g held calm h1 w (from_ w admit)
      | cons next pre =>
        obtain ⟨rfl, last⟩ := List.cons.inj rest
        obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1
          (show (d.formedIn (st.perform act) && ((st.perform act).perform d).actsFormed acts) = true from more)
        obtain ⟨_, _, from', final⟩ := FormsProof.taken_cons tail
        exact ih (RootTypes.perform_wf laws (RootTypes.perform_wf laws wf h1) h2)
          (pair_good laws S wf g calm pair h1 h2)
          (fun x h => (h.elim (fun makes => makes_off laws S wf g makes h1) fun old => (given x old).act laws wf h1).act
            laws (RootTypes.perform_wf laws wf h1) h2)
          (fun w admit => pair_keeps laws S wf g held calm pair h1 h2 w (FormsProof.fromAct_mono from_ (from' w admit)))
          h3 pre post last final
  | @part ok x r name ver acts _ version apart made _ ih =>
    intro st a b prior out wf g given held formed pre post eq taken
    cases pre with
    | nil => cases taken; exact held
    | cons head pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      obtain ⟨_, _, from_, tail⟩ := FormsProof.taken_cons taken
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
        (show ((Act.declare x r name ver).formedIn st && (st.perform (.declare x r name ver)).actsFormed acts) = true
          from formed)
      exact ih (RootTypes.perform_wf laws wf h1) (part_good laws wf g version apart (given name made) h1)
        (fun y old => (given y old).act laws wf h1)
        (fun w admit => declare_keeps laws S wf g held h1 (fun _ _ R hr => absurd hr (apart R)) w (from_ w admit))
        h2 pre post rest tail
  | @run ok x r name ver before acts first _ version apart off _ _ ih0 ih =>
    intro st a b prior out wf g given held formed pre post eq taken
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨h0, formed⟩ := formed
    rcases cut_around eq with ⟨rest, eq⟩ | ⟨more, rfl, last⟩
    · exact ih0 wf g given held h0 pre rest eq taken
    obtain ⟨mid, inner, one, two⟩ := FormsProof.taken_split before taken
    obtain ⟨wf1, g1⟩ := first.good laws S wf g given h0 before [] (List.append_nil _).symm
    have held1 := ih0 wf g given held h0 before [] (List.append_nil _).symm one
    obtain ⟨_, _, from_, tail⟩ := FormsProof.taken_cons two
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
      (show ((Act.declare x r name ver).formedIn (st.applyAll before) &&
        ((st.applyAll before).perform (.declare x r name ver)).actsFormed acts) = true from formed)
    rw [RootTypes.applyAll_append]
    exact ih (RootTypes.perform_wf laws wf1 h1) (run_good laws wf1 g1 version apart off h1)
      (fun y h => (h.elim (made_off laws S (first.good laws S wf g given h0) h0) fun old =>
        (given y old).acts laws wf h0).act laws wf1 h1)
      (fun w admit => declare_keeps laws S wf1 g1 held1 h1 (fun _ _ R hr => absurd hr (apart R)) w (from_ w admit))
      h2 more post last tail

/-- A prefix may stop between the borrow or copy and its declaration. -/
theorem along (laws : StateLaws σ) (S : F.Sound) {acts : List (Act σ)} (walk : KnownReferents.Walks F acts)
    {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop} (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) (formed : st.actsFormed acts = true) (pre post : List (Act σ)) (eq : acts = pre ++ post)
    (taken : ActsTaken σ st pre a b prior out) : At F (st.applyAll pre) b out :=
  along_from laws S walk wf g (fun _ => False.elim) held formed pre post eq taken

end Kernel.DescribeProof.RootKeys
