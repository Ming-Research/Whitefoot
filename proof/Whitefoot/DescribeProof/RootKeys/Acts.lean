module

public import Whitefoot.DescribeProof.KnownReferents.Transfers
public import Whitefoot.DescribeProof.RootTypes.Writes
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.StateProof.Edges

/-!
# Key sets at the declaration of a reference and through later acts

The parameter's entry version has the content of the reference passed in,
even when the current history no longer lets us use it. Reading the key sets
from that version makes the invariant independent of history. At a use,
`keys_eq` connects this reading to the one guarded by validity. A reference to
a place below a root has the key sets a reference to the whole of it has, so the
invariant is of the bindings that refer to either (`Fixes.Under`).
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
  ∀ r R ver, F.Under r R → st.rootVer r = some ver →
    ∀ h, contentIn (evalAll σ v st) ver = some h → h.selectors = keys F st v R

theorem ordinary (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (hr : F.Whole r) : st.formal? r = none := by
  rw [formal_known wf, g.known]
  cases found : F.known.lookup r with
  | none => rfl
  | some d => exact absurd hr (S.apart _ (lookup_some_mem found))

theorem version_has (wf : WF st) (hv : st.rootVer r = some ver) : st.has ver = true :=
  has_of_isVer (wf_rootVer wf.wellFormed _ (mem_of_lookup _ hv))

theorem keys_eq (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (cover : CoversUnder σ st a v)
    (hr : F.Under r R) (valid : formalValid st a R = true) : keys F st v R = rootKeys st a R := by
  unfold keys rootKeys rootSource
  unfold formalValid at valid
  rw [formal_known wf, g.known] at valid ⊢
  cases found : F.known.lookup R with
  | none => cases a.place R <;> rfl
  | some d =>
    have passed := hr.passes S (lookup_some_mem found)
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
  have whole : F.Whole r := hr.whole
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (old r whole (by rw [hz]; rfl))
  rw [equal whole hx hz] at content
  rw [held r R x hr hx h content]
  unfold keys
  cases found : F.known.lookup R with
  | none => rfl
  | some d =>
    have passed := hr.passes S (lookup_some_mem found)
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
    (hr : F.Under r R) : keys F T w R = keys F st v R := by
  unfold keys
  cases found : F.known.lookup R with
  | none => rfl
  | some d =>
    have hv := g.passed d.parameter (hr.passes S (lookup_some_mem found))
    dsimp only
    rw [kept _ (version_has wf hv)]

theorem carry_old (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (held : Carries F st v)
    (kept : Kept st v T w) (hr : F.Under r R) (hv : st.rootVer r = some ver)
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

/-- A valuation after some acts comes from one before them that gives each value there the
same content. -/
theorem kept_back (laws : StateLaws σ) :
    ∀ {acts : List (Act σ)} {st : State σ} {a c : ArrivalAt σ} {held out : SValuation → Prop},
      WF st → st.actsFormed acts = true → ActsTaken σ st acts a c held out →
    ∀ v, out v → CoversUnder σ (st.applyAll acts) c v →
      ∃ u, held u ∧ CoversUnder σ st a u ∧ Kept st u (st.applyAll acts) v
  | [], _, _, _, _, _, _, _, taken, v, holds, covers => by
    cases taken
    exact ⟨v, holds, covers, fun _ _ => rfl⟩
  | act :: acts, st, _, _, _, _, wf, formed, taken, v, holds, covers => by
    obtain ⟨one, more⟩ := RootTypes.formed_cons formed
    obtain ⟨_, _, leads, tail⟩ := FormsProof.taken_cons taken
    obtain ⟨w, from_, _, after⟩ := kept_back laws (RootTypes.perform_wf laws wf one) more tail v holds covers
    obtain ⟨u, before, first, keeps⟩ := kept_act laws wf one (leads w from_)
    refine ⟨u, before, first, fun x known => ?_⟩
    exact (after x (has_of_sub (perform_addsWF laws wf act one).1.nodes known)).trans (keeps x known)

def At (F : KnownReferents.Fixes) (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) : Prop :=
  ∀ v, prior v → CoversUnder σ st a v → Carries F st v

theorem calm_keeps (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) (calm : Calm F act) (formed : act.formedIn st = true) :
    At F (st.perform act) b (FromAct st act a b prior) := by
  intro w from_ _ r R ver hr hv h content
  obtain ⟨v, hprior, cover, kept⟩ := kept_act laws wf formed from_
  refine carry_old S wf g (held v hprior cover) kept hr ?_ content
  cases plain : Formed.lets act with
  | false => exact ((calm_same laws wf g calm formed plain).roots r hr.whole).symm.trans hv
  | true =>
    obtain ⟨root, rfl⟩ : ∃ root, act = .leave root := by
      cases act <;> simp [Formed.lets] at plain ⊢
    have mem : (r, ver) ∈ st.roots.filter (·.1 != root) := mem_of_lookup _ hv
    have ne : r ≠ root := bne_iff_ne.1 (List.mem_filter.1 mem).2
    exact (lookup_filter_ne root r ne st.roots).symm.trans hv

/-- A direct formation has the selectors required of it by the act, whatever the path. -/
theorem formed_selectors {name : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.form name R path ty none).formedIn st = true)
    (from_ : FromAct st (.form name R path ty none) a b prior w)
    {h : Held} (content : contentIn (evalAll σ w (st.perform (.form name R path ty none))) name = some h) :
    h.selectors = rootKeys st a R ∧ formalValid st a R = true := by
  obtain ⟨_, _, _, _, _, taken, _, output⟩ := from_
  obtain ⟨_, _, valid, _, _, selected⟩ := taken
  obtain ⟨_, _, node, _⟩ := formed_ref formed
  have val : (st.perform (.form name R path ty none)).isVal name = true := by
    simp [State.isVal, node]
  rw [output name val, content] at selected
  exact ⟨Option.some.inj selected.1, valid⟩

theorem formed_keys (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    {name : String} {path : SPath} {ty : σ.Ty} (hr : F.Under r R)
    (formed : (Act.form name R path ty none).formedIn st = true)
    (from_ : FromAct st (.form name R path ty none) a b prior w)
    {h : Held} (content : contentIn (evalAll σ w (st.perform (.form name R path ty none))) name = some h) :
    h.selectors = keys F (st.perform (.form name R path ty none)) w R := by
  obtain ⟨v, _, cover, kept⟩ := kept_act laws wf formed from_
  obtain ⟨selected, valid⟩ := formed_selectors formed from_ content
  rw [keys_kept S wf g kept hr, keys_eq S wf g cover hr valid, selected]

/-- A whole read names the same value node as the reference it copies. -/
theorem copied_keys (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) {name y : String} (hy : F.Under y R)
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
  obtain ⟨x, _, _, node, value, _⟩ := g.under hy hv
  have same := (read_ref laws wf formed (ordinary S wf g hy.whole) hv node value).1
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
    (made : ∀ v, prior v → CoversUnder σ st a v → ∀ R, F.Under r R → ∀ h, contentIn (evalAll σ v st) (st.canon name) = some h →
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
    exact made v hprior cover R hy h content
  · rw [beq_eq_false_iff_ne.2 same, lookup_filter_ne r y same] at hz
    exact carry_old S wf g (held v hprior cover) kept hy hz content

theorem pair_keeps (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) {d : Act σ} (calm : Calm F act) (pair : Pair F act d)
    (formed : act.formedIn st = true) (decl : d.formedIn (st.perform act) = true) :
    At F ((st.perform act).perform d) c (FromAct (st.perform act) d b c (FromAct st act a b prior)) := by
  obtain ⟨x, r, name, ver, rfl, _, notPart, kind⟩ := pair
  refine declare_keeps laws S (RootTypes.perform_wf laws wf formed) (calm_good laws S wf g calm formed)
    (calm_keeps laws S wf g held calm formed) decl ?_
  intro w from_ _ R under h content
  have hr : F.refers r R := under.resolve_right fun ⟨path, spot⟩ => notPart.1 ⟨R, path, spot⟩
  rcases kind with ⟨root, ty, rfl, _, only⟩ | ⟨y, rfl, _, via⟩
  · cases only R hr
    rw [(formed_ref formed).choose_spec.1] at content
    exact formed_keys laws S wf g (.inl hr) formed from_ content
  · exact copied_keys laws S wf g held (.inl (via R hr)) formed from_ content

/-! ## The key sets of a reference to a fixed place

The acts form such a reference of the root, whose key sets it takes, or below another
reference, whose key sets it keeps. -/

/-- The value `name` has is a reference whose key sets are those of `R`. -/
def Keyed (F : KnownReferents.Fixes) (st : State σ) (v : SValuation) (name R : String) : Prop :=
  (∃ ty, RootTypes.valueTy st name = some ty) ∧
    ∀ h, contentIn (evalAll σ v st) (st.canon name) = some h → h.selectors = keys F st v R

theorem Keyed.kept (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st) (under : F.Under r R)
    (keeps : RootTypes.Keeps st T) (kept : Kept st v T w) {name : String} (h : Keyed F st v name R) :
    Keyed F T w name R := by
  obtain ⟨⟨ty, named⟩, keyed⟩ := h
  refine ⟨⟨ty, keeps.value named⟩, fun h content => ?_⟩
  rw [keeps.names.canon (RootTypes.known_of_ty named), kept _ (has_of_tyOf named)] at content
  rw [keys_kept S wf g kept under]
  exact keyed h content

/-- The acts before the last one, and what the last one leads to. -/
theorem taken_last {as : List (Act σ)} {out : SValuation → Prop} (taken : ActsTaken σ st (as ++ [act]) a b prior out) :
    ∃ c mid, ActsTaken σ st as a c prior mid ∧ ∀ w, out w → FromAct (st.applyAll as) act c b mid w := by
  obtain ⟨c, mid, one, two⟩ := FormsProof.taken_split as taken
  obtain ⟨_, _, from_, tail⟩ := FormsProof.taken_cons two
  cases tail
  exact ⟨c, mid, one, from_⟩

/-- A reference below another has the key sets of the other. -/
theorem part_keyed (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (under : F.Under r R) {name x : String} {path : SPath} {ty : σ.Ty}
    (keyed : ∀ u, prior u → CoversUnder σ st a u → Keyed F st u x R)
    (formed : (Act.refPart name x path ty : Act σ).formedIn st = true)
    (from_ : FromAct st (.refPart name x path ty) a b prior w) :
    Keyed F (st.perform (.refPart name x path ty)) w name R := by
  obtain ⟨canon, node, _⟩ := part_value formed
  refine ⟨⟨ty, ?_⟩, fun h content => ?_⟩
  · unfold RootTypes.valueTy
    rw [canon]
    exact Extend.tyOf_of_node? node
  rw [canon] at content
  obtain ⟨u, batch, hprior, cover, fresh, taken, keeps, output⟩ := from_
  obtain ⟨_, _, _, _, _, _, _, selected, _⟩ := taken
  have val : (st.perform (.refPart name x path ty)).isVal name = true := by
    simp [State.isVal, node]
  rw [output name val, content, evalAll_supply u st batch fresh] at selected
  obtain ⟨h0, above, same⟩ := Option.map_eq_some_iff.1 (selected.symm.trans (Option.map_some ..))
  have inputs : KeepsInputs st u w := fun n mem => by
    rw [← keeps n mem, evalAll_supply u st batch fresh]
  obtain ⟨adds, wt⟩ := perform_addsWF laws wf _ formed
  rw [keys_kept S wf g (kept_of_sub wf wt adds.nodes inputs) under, ← same]
  exact (keyed u hprior cover).2 h0 above

/-- A copy of a binding that refers below `R` has the key sets of `R`. -/
theorem copied_keyed (laws : StateLaws σ) (S : F.Sound) (wf : WF st) (g : KnownReferents.Good F st)
    (held : At F st a prior) {name y : String} (under : F.Under y R)
    (formed : (Act.read name y [] : Act σ).formedIn st = true)
    (from_ : FromAct st (.read name y []) a b prior w) : Keyed F (st.perform (.read name y [])) w name R := by
  obtain ⟨vy, hv⟩ := read_version formed
  obtain ⟨_, ty, _, node, value, _⟩ := g.under under hv
  obtain ⟨canon, there⟩ := read_ref laws wf formed (ordinary S wf g under.whole) hv node value
  refine ⟨⟨ty, ?_⟩, fun h content => copied_keys laws S wf g held under formed from_ content⟩
  unfold RootTypes.valueTy
  rw [canon]
  exact Extend.tyOf_of_node? there

/-- Where the invariant holds after each part of the acts, a name they give a reference to a
fixed place has the key sets of its root. -/
theorem _root_.Kernel.DescribeProof.KnownReferents.SpotMade.keyed (laws : StateLaws σ) (S : F.Sound) {as : List (Act σ)}
    {name : String} {path : SPath} (made : SpotMade F as name R path) :
    ∀ {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop},
      F.Under r R → WF st → KnownReferents.Good F st → st.actsFormed as = true → ActsTaken σ st as a b prior out →
      (∀ pre post, as = pre ++ post → WF (st.applyAll pre) ∧ KnownReferents.Good F (st.applyAll pre)) →
      (∀ pre post c mid, as = pre ++ post → ActsTaken σ st pre a c prior mid → At F (st.applyAll pre) c mid) →
      ∀ w, out w → CoversUnder σ (st.applyAll as) b w → Keyed F (st.applyAll as) w name R := by
  induction made with
  | @later as name R path bs _ ih =>
    intro st a b prior out under wf g hf taken good held w admit cover
    obtain ⟨f1, f2⟩ := RootTypes.formed_append hf
    obtain ⟨c, mid, one, two⟩ := FormsProof.taken_split as taken
    obtain ⟨w1, g1⟩ := good as bs rfl
    rw [RootTypes.applyAll_append] at cover ⊢
    obtain ⟨u, before, first, kept⟩ := kept_back laws w1 f2 two w admit cover
    exact (ih under wf g f1 one (fun pre post e => good pre (post ++ bs) (by rw [e, List.append_assoc]))
      (fun pre post c mid e => held pre (post ++ bs) c mid (by rw [e, List.append_assoc])) u before first).kept S w1 g1 under
        (RootTypes.keeps_acts laws w1 f2) kept
  | @form as name R path ty _ =>
    intro st a b prior out under _ _ hf taken good _ w admit _
    obtain ⟨_, f2⟩ := RootTypes.formed_append hf
    have last := RootTypes.formed_one f2
    obtain ⟨_, _, _, from_⟩ := taken_last taken
    obtain ⟨w1, g1⟩ := good as _ rfl
    rw [RootTypes.applyAll_append]
    show Keyed F ((st.applyAll as).perform (.form name R path ty none)) w name R
    obtain ⟨_, canon, node, _⟩ := formed_ref last
    refine ⟨⟨ty, ?_⟩, fun h content => ?_⟩
    · unfold RootTypes.valueTy
      rw [canon]
      exact Extend.tyOf_of_node? node
    · rw [canon] at content
      exact formed_keys laws S w1 g1 under last (from_ w admit) content
  | @copy as name y R path spot =>
    intro st a b prior out _ _ _ hf taken good held w admit _
    obtain ⟨_, f2⟩ := RootTypes.formed_append hf
    obtain ⟨c, mid, one, from_⟩ := taken_last taken
    obtain ⟨w1, g1⟩ := good as _ rfl
    rw [RootTypes.applyAll_append]
    exact copied_keyed laws S w1 g1 (held as _ c mid rfl one) (.inr ⟨path, spot⟩) (RootTypes.formed_one f2) (from_ w admit)
  | @whole pre post name x y R path ty refers _ =>
    intro st a b prior out under _ _ hf taken good held w admit _
    obtain ⟨f1, f2⟩ := RootTypes.formed_append hf
    obtain ⟨_, p2⟩ := RootTypes.formed_append f1
    obtain ⟨read, rest⟩ := RootTypes.formed_cons p2
    obtain ⟨c, mid, one, from_⟩ := taken_last taken
    obtain ⟨c0, m0, first, second⟩ := FormsProof.taken_split pre one
    obtain ⟨_, _, copied, tail⟩ := FormsProof.taken_cons second
    obtain ⟨w0, g0⟩ := good pre (.read x y [] :: post ++ [.refPart name x path ty]) (by rw [List.append_assoc])
    have next := good (pre ++ [.read x y []]) (post ++ [.refPart name x path ty]) (by simp)
    rw [RootTypes.applyAll_append] at next
    obtain ⟨w1, g1⟩ : WF ((st.applyAll pre).perform (.read x y [])) ∧
      KnownReferents.Good F ((st.applyAll pre).perform (.read x y [])) := next
    obtain ⟨w2, g2⟩ := good (pre ++ .read x y [] :: post) _ rfl
    have at0 := held pre (.read x y [] :: post ++ [.refPart name x path ty]) c0 m0 (by rw [List.append_assoc]) first
    have all : st.applyAll (pre ++ .read x y [] :: post) = ((st.applyAll pre).perform (.read x y [])).applyAll post := by
      rw [RootTypes.applyAll_append]
      rfl
    rw [RootTypes.applyAll_append]
    refine part_keyed laws S w2 g2 under (fun u before covers => ?_) (RootTypes.formed_one f2) (from_ w admit)
    rw [all] at covers ⊢
    obtain ⟨u0, before0, _, kept⟩ := kept_back laws w1 rest tail u before covers
    exact (copied_keyed laws S w0 g0 at0 (.inl refers) read (copied u0 before0)).kept S w1 g1 under
      (RootTypes.keeps_acts laws w1 rest) kept
  | @further as name x R front path ty _ _ ih =>
    intro st a b prior out under wf g hf taken good held w admit _
    obtain ⟨f1, f2⟩ := RootTypes.formed_append hf
    obtain ⟨c, mid, one, from_⟩ := taken_last taken
    obtain ⟨w1, g1⟩ := good as _ rfl
    rw [RootTypes.applyAll_append]
    exact part_keyed laws S w1 g1 under
      (ih under wf g f1 one (fun pre post e => good pre (post ++ [.refPart name x path ty]) (by rw [e, List.append_assoc]))
        (fun pre post c mid e => held pre (post ++ [.refPart name x path ty]) c mid (by rw [e, List.append_assoc])))
      (RootTypes.formed_one f2) (from_ w admit)

/-- A prefix may stop between the borrow or copy and its declaration. -/
theorem along (laws : StateLaws σ) (S : F.Sound) {acts : List (Act σ)} (walk : KnownReferents.Walks F acts) :
    ∀ {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop},
      WF st → KnownReferents.Good F st → At F st a prior → st.actsFormed acts = true →
      ∀ pre post, acts = pre ++ post → ActsTaken σ st pre a b prior out → At F (st.applyAll pre) b out := by
  induction walk with
  | nil =>
    intro st a b prior out _ _ held _ pre post eq taken
    cases (List.append_eq_nil_iff.1 eq.symm).1
    cases taken
    exact held
  | @calm act acts calm _ ih =>
    intro st a b prior out wf g held formed pre post eq taken
    cases pre with
    | nil => cases taken; exact held
    | cons head pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      obtain ⟨_, _, from_, tail⟩ := FormsProof.taken_cons taken
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (act.formedIn st && (st.perform act).actsFormed acts) = true from formed)
      exact ih (RootTypes.perform_wf laws wf h1) (calm_good laws S wf g calm h1)
        (fun w admit => calm_keeps laws S wf g held calm h1 w (from_ w admit)) h2 pre post rest tail
  | @pair act d acts calm pair _ ih =>
    intro st a b prior out wf g held formed pre post eq taken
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
          (fun w admit => pair_keeps laws S wf g held calm pair h1 h2 w (FormsProof.fromAct_mono from_ (from' w admit)))
          h3 pre post last final
  | @bound before d acts first made _ ih0 ih =>
    obtain ⟨x, r, name, ver, rfl, version, apart, spots, _⟩ := made
    intro st a b prior out wf g held formed pre post eq taken
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨h0, formed⟩ := formed
    rcases cut_around eq with ⟨rest, eq⟩ | ⟨more, rfl, last⟩
    · exact ih0 wf g held h0 pre rest eq taken
    obtain ⟨mid, inner, one, two⟩ := FormsProof.taken_split before taken
    obtain ⟨wf1, g1⟩ := first.good laws S wf g h0 before [] (List.append_nil _).symm
    have held1 := ih0 wf g held h0 before [] (List.append_nil _).symm one
    obtain ⟨_, _, from_, tail⟩ := FormsProof.taken_cons two
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
      (show ((Act.declare x r name ver).formedIn (st.applyAll before) &&
        ((st.applyAll before).perform (.declare x r name ver)).actsFormed acts) = true from formed)
    rw [RootTypes.applyAll_append]
    exact ih (RootTypes.perform_wf laws wf1 h1)
      (bound_good laws wf1 g1 version apart
        (fun R path spot => (spots R path spot).held laws S (first.good laws S wf g h0) h0) h1)
      (fun w admit => declare_keeps laws S wf1 g1 held1 h1 (fun v admit cover R under h content => by
        obtain ⟨path, spot⟩ := under.resolve_left (apart R)
        exact ((spots R path spot).keyed laws S under wf g h0 one (first.good laws S wf g h0)
          (fun pre post _ _ eq taken => ih0 wf g held h0 pre post eq taken) v admit cover).2 h content) w (from_ w admit))
      h2 more post last tail

end Kernel.DescribeProof.RootKeys
