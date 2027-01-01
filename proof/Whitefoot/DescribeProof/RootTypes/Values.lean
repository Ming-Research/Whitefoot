module

public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.DescribeProof.RootTypes.ValueTypes

/-!
# The types of the values acts make (#2031)

Each act of an evaluation names a value. Its type is the one the act states
(`value_form`, `value_row`, and so on), or, for a read, the one its path
reaches from the type of the root (`value_read`) or of the referent of the
reference (`value_readThrough`) it starts from.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-! ## The small transfers -/

theorem valueTy_same {S T : State σ} (hn : T.nodes = S.nodes) (ha : T.aliases = S.aliases) (x : String) :
    valueTy T x = valueTy S x := by
  unfold valueTy State.tyOf State.node?
  rw [canon_of_aliases ha, hn]

theorem valueTy_folded {α : Type} {g : State σ → α → State σ} (hn : ∀ s a, (g s a).nodes = s.nodes)
    (ha : ∀ s a, (g s a).aliases = s.aliases) (l : List α) (s : State σ) (x : String) :
    valueTy (l.foldl g s) x = valueTy s x :=
  valueTy_same (foldl_preserves State.nodes hn l s) (foldl_preserves State.aliases ha l s) x

theorem valueTy_addFact (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) (x : String) :
    valueTy (st.addFact id c s src) x = valueTy st x :=
  valueTy_same (addFact_nodes _ _ _ _ _) (addFact_aliases _ _ _ _ _) x

/-- A new value has the type it is added at. -/
theorem valueTy_added {st : State σ} {name : String} (hn : VersionName st name) (sv : SVal) (ty : σ.Ty) :
    valueTy (st.addValue name sv ty) name = some ty := by
  unfold valueTy
  rw [addValue_canon, canon_of_free hn.free]
  exact addValue_tyOf hn.new sv ty

/-- So has a name given to an older value of the type. -/
theorem valueTy_aliased {st : State σ} (w : WF st) {name : String} (hn : VersionName st name) {n : SNode σ}
    (mem : n ∈ st.nodes) : valueTy (st.alias name n.name) name = some n.ty := by
  have hne : name ≠ n.name := fun he => by
    have h := hn.new
    rw [he, has_of_mem mem] at h
    cases h
  unfold valueTy
  rw [alias_canon_self hn.new hne (w.canon (has_of_mem mem)), alias_tyOf]
  exact tyOf_of_mem w.nodup mem

theorem valueTy_older {st : State σ} (w : WF st) {name : String} (hn : VersionName st name) {n : SNode σ}
    (mem : n ∈ st.nodes) (site value : String) (ty : σ.Ty) :
    valueTy ((st.alias name n.name).addTypeFacts site value ty) name = some n.ty :=
  (valueTy_same (addTypeFacts_nodes _ _ _ _) (addTypeFacts_aliases _ _ _ _) name).trans (valueTy_aliased w hn mem)

theorem valueTy_addSame (hl : StateLaws σ) {st : State σ} (w : WF st) {name : String} (hn : VersionName st name)
    (sv : SVal) (ty : σ.Ty) : valueTy (st.addSame name sv ty) name = some ty := by
  unfold State.addSame
  split
  · next m hm =>
    have hp := List.find?_some hm
    simp only [Bool.and_eq_true] at hp
    rw [valueTy_older w hn (List.mem_of_find?_eq_some hm), hl.same_ty _ _ hp.2]
  · exact valueTy_added hn sv ty

theorem valueTy_readVer (hl : StateLaws σ) {st : State σ} (w : WF st) {name ver : String} {path : SPath}
    (hn : VersionName st name) {ty : σ.Ty} (h : ((st.tyOf ver).bind fun t => pathTy σ t path) = some ty) :
    valueTy (st.readVer name ver path) name = some ty := by
  rw [readVer_eq]
  simp only [pathTy_canonical]
  rw [h]
  dsimp only
  cases older : olderRead st ver (path.canonical st.canon) ty with
  | none => exact valueTy_added hn _ ty
  | some x =>
    obtain ⟨n, mem, rfl, rfl, _⟩ := olderRead_spec hl (readable_of_wf w.wellFormed) older
    exact valueTy_older w hn mem _ _ _

theorem valueTy_readPlace (hl : StateLaws σ) {st : State σ} (w : WF st) {name root : String} {path : SPath}
    (hn : VersionName st name) {ty : σ.Ty} (h : ((st.rootTyOf root).bind fun t => pathTy σ t path) = some ty) :
    valueTy (st.readPlace name root path) name = some ty := by
  unfold State.rootTyOf at h
  unfold State.readPlace
  split
  · unfold State.readInto
    cases hr : st.rootVer root with
    | none =>
      rw [hr] at h
      cases h
    | some ver =>
      rw [hr] at h
      have h' : ((st.tyOf ver).bind fun t => pathTy σ t path) = some ty := h
      dsimp only
      cases st.projectionOf root with
      | none => exact valueTy_readVer hl w hn h'
      | some ref =>
        dsimp only
        rw [h']
        exact valueTy_added hn _ ty
  · rw [h]
    exact valueTy_added hn _ ty

/-- The type `refReads` gives is the one the path reaches from the type the
reference refers to. -/
theorem refReads_ty {st : State σ} {ref : String} {path : SPath} {ty : σ.Ty} {sel : RefSelection}
    {reads : List RefRead} {m : Option String} (h : st.refReads ref path m = some (ty, sel, reads)) :
    (((valueTy st ref).bind σ.referent).bind fun t => pathTy σ t path) = some ty := by
  unfold State.refReads at h
  obtain ⟨ty', hty, h1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨sel', ts⟩, _, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨_, _, h3⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨rs, _, h4⟩ := Option.bind_eq_some_iff.1 h3
  have h5 := Option.some.inj h4
  cases h5
  have h6 : (((valueTy st ref).bind σ.referent).bind fun t => pathTy σ t (path.canonical st.canon)) = some ty := hty
  simpa only [pathTy_canonical] using h6

theorem valueTy_readThrough (hl : StateLaws σ) {st : State σ} (w : WF st) {name ref : String} {path : SPath}
    (hn : VersionName st name) {ty : σ.Ty} {sel : RefSelection} {reads : List RefRead}
    (h : st.refReads ref path = some (ty, sel, reads)) : valueTy (st.readThrough name ref path) name = some ty := by
  have hr := refReads_ok hl w h
  have one : ∀ r, reads = [r] →
      (sel.joins.isEmpty && r.target.cond.isEmpty && r.target.choice.isNone && r.source.isNone) = true →
      valueTy (st.readVer name r.version r.path) name = some ty := by
    intro r he hs
    simp only [Bool.and_eq_true] at hs
    have ht := (hr r (by rw [he]; exact List.mem_singleton_self r)).typed
    rw [Option.isNone_iff_eq_none.1 hs.2, Option.isSome_none, Bool.false_or] at ht
    refine valueTy_readVer hl w hn ?_
    cases hb : (st.tyOf r.version).bind fun t => pathTy σ t r.path with
    | none =>
      rw [hb] at ht
      cases ht
    | some t =>
      rw [hb] at ht
      have h : σ.sameTy ty t = true := ht
      rw [hl.same_ty _ _ h]
  have many : ∀ sv, valueTy (st.addValue name sv ty) name = some ty := fun sv => valueTy_added hn sv ty
  unfold State.readThrough
  rw [h]
  clear hr h
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact one _ rfl (by assumption)
    | exact one _ (by assumption) (by assumption)
    | exact many _
    | (rename_i m hm
       have hp := List.find?_some hm
       split at hp
       · simp only [Bool.and_eq_true] at hp
         rw [valueTy_older w hn (List.mem_of_find?_eq_some hm), hl.same_ty _ _ hp.2]
       · cases hp)

/-! ## Measures -/

theorem valueTy_measureOf (hl : StateLaws σ) {st : State σ} (w : WF st) {name x : String} (m : String)
    (hn : VersionName st name) {ty : σ.Ty} (hx : valueTy st x = some ty) :
    valueTy (st.measureOf name x m) name = some (σ.int 64 false) := by
  unfold valueTy at hx
  unfold State.measureOf
  dsimp only
  rw [hx]
  dsimp only
  refine (valueTy_folded (fun s a => ?_) (fun s a => ?_) _ _ _).trans (valueTy_addSame hl w hn _ _)
  · obtain ⟨f, i⟩ := a
    exact addFact_nodes _ _ _ _ _
  · obtain ⟨f, i⟩ := a
    exact addFact_aliases _ _ _ _ _

theorem valueTy_addNode {st : State σ} {name : String} (hn : VersionName st name) (k : NodeKind) (ty : σ.Ty) :
    valueTy (st.addNode name k ty) name = some ty := by
  unfold valueTy
  rw [addNode_canon, canon_of_free hn.free]
  exact tyOf_of_node? (addNode_node?_self st name k ty hn.new)

theorem valueTy_readMeasured (hl : StateLaws σ) {st : State σ} (w : WF st) {name root : String} {path : SPath}
    (hn : VersionName st name) (m : String) {ty : σ.Ty}
    (h : ((st.rootTyOf root).bind fun t => pathTy σ t path) = some ty) :
    valueTy (st.readMeasured name root path m) name = some ty := by
  unfold State.readMeasured
  split
  · exact valueTy_readPlace hl w hn h
  · unfold State.rootTyOf at h
    cases hr : st.rootVer root with
    | none =>
      rw [hr] at h
      cases h
    | some ver =>
      rw [hr] at h
      have h' : ((st.tyOf ver).bind fun t => pathTy σ t path) = some ty := h
      dsimp only
      rw [h']
      dsimp only
      split
      · next n hm =>
        have hp := List.find?_some hm
        simp only [Bool.and_eq_true] at hp
        rw [valueTy_aliased w hn (List.mem_of_find?_eq_some hm), hl.same_ty _ _ hp.2]
      · exact valueTy_addNode hn _ ty

theorem valueTy_readMeasuredThrough (hl : StateLaws σ) {st : State σ} (w : WF st) {name ref : String} {path : SPath}
    (hn : VersionName st name) {m : String} (h : (st.refReads ref path (some m)).isSome = true) :
    ∃ ty, valueTy (st.readMeasuredThrough name ref path m) name = some ty := by
  unfold State.readMeasuredThrough
  split
  · next hs =>
    obtain ⟨⟨ty, sel, reads⟩, found⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨ty, valueTy_readThrough hl w hn found⟩
  · obtain ⟨⟨ty, sel, reads⟩, found⟩ := Option.isSome_iff_exists.1 h
    rw [found]
    dsimp only
    split
    · next n hm => exact ⟨n.ty, valueTy_aliased w hn (List.mem_of_find?_eq_some hm)⟩
    · exact ⟨ty, valueTy_addNode hn _ ty⟩

/-! ## Each act's value -/

/-- A read of a root's place gives a value of the type its path reaches from
the root's. -/
theorem value_read (hl : StateLaws σ) {st : State σ} (w : WF st) {name root : String} {path : SPath}
    (hf : (Act.read name root path : Act σ).formedIn st = true) :
    ∃ t u, st.rootTyOf root = some t ∧ pathTy σ t path = some u ∧
      valueTy (st.perform (.read name root path)) name = some u := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  have hc := hf.1.2
  unfold State.capturePath at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hc.1
  obtain ⟨ver, t, hv, ht, hp⟩ := versionType_spec hu
  have root' := rootTyOf_some hv ht
  exact ⟨t, u, root', hp, valueTy_readPlace hl w (fresh_name hf.1.1) (by rw [root']; exact hp)⟩

/-- A read through a reference gives one of the type its path reaches from the
type the reference refers to. -/
theorem value_readThrough (hl : StateLaws σ) {st : State σ} (w : WF st) {name ref : String} {path : SPath}
    (hf : (Act.readThrough name ref path : Act σ).formedIn st = true) :
    ∃ u, (((valueTy st ref).bind σ.referent).bind fun t => pathTy σ t path) = some u ∧
      valueTy (st.perform (.readThrough name ref path)) name = some u := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨⟨ty, sel, reads⟩, found⟩ := Option.isSome_iff_exists.1 hf.1.2
  exact ⟨ty, refReads_ty found, valueTy_readThrough hl w (fresh_name hf.1.1) found⟩

theorem value_lit {st : State σ} {name : String} {v : Owned} {ty : σ.Ty}
    (hf : (Act.lit name v ty : Act σ).formedIn st = true) : valueTy (st.perform (.lit name v ty)) name = some ty :=
  valueTy_added (fresh_name hf) _ ty

theorem value_own {st : State σ} {name : String} {ty : σ.Ty} (hf : (Act.own name ty : Act σ).formedIn st = true) :
    valueTy (st.perform (.own name ty)) name = some ty :=
  valueTy_added (fresh_name hf) _ ty

theorem value_construct {st : State σ} {name : String} {tag : Nat} {fields : List (SStep × String)} {ty : σ.Ty}
    (hf : (Act.construct name tag fields ty : Act σ).formedIn st = true) :
    valueTy (st.perform (.construct name tag fields ty)) name = some ty := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  exact valueTy_added (fresh_name hf.1) _ ty

theorem value_row (hl : StateLaws σ) {st : State σ} (w : WF st) {name r : String} {args : List String} {ty : σ.Ty}
    (hf : (Act.row name r args ty : Act σ).formedIn st = true) :
    valueTy (st.perform (.row name r args ty)) name = some ty := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  have hn := fresh_name hf.1.1
  show valueTy (st.applyRow name r args ty) name = some ty
  unfold State.applyRow
  dsimp only
  split
  · next m hm =>
    have hp := List.find?_some hm
    rw [valueTy_aliased w hn (List.mem_of_find?_eq_some hm)]
    split at hp
    · simp only [Bool.and_eq_true] at hp
      rw [hl.same_ty _ _ hp.2]
    · cases hp
  · refine (valueTy_folded (fun s a => ?_) (fun s a => ?_) _ _ _).trans (valueTy_added hn _ ty)
    · obtain ⟨f, i⟩ := a
      exact addFact_nodes _ _ _ _ _
    · obtain ⟨f, i⟩ := a
      exact addFact_aliases _ _ _ _ _

theorem value_lengthOf (hl : StateLaws σ) {st : State σ} (w : WF st) {name ref : String}
    (hf : (Act.lengthOf name ref : Act σ).formedIn st = true) :
    valueTy (st.perform (.lengthOf name ref)) name = some (σ.int 64 false) := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  exact valueTy_addSame hl w (fresh_name hf.1.1.1.1) _ _

/-- A name is still new after the value a measure is read of is there. -/
theorem measuredName_apart (hl : StateLaws σ) (st : State σ) (name : String) :
    VersionName st (st.measuredName name) ∧ name ≠ st.measuredName name :=
  ⟨versionName_unused hl st [name] (plain_pre (pre := "measured ") ⟨by decide, by decide⟩ name), fun he =>
    (unused_apart st ("measured " ++ name) [name]).1 (by
      rw [show st.unused ("measured " ++ name) [name] = name from he.symm]
      exact List.mem_cons_self)⟩

theorem value_measureAt (hl : StateLaws σ) {st : State σ} (w : WF st) {name root : String} {path : SPath} {m : String}
    (hf : (Act.measureAt name root path m : Act σ).formedIn st = true) :
    valueTy (st.perform (.measureAt name root path m)) name = some (σ.int 64 false) := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  have hn := fresh_name hf.1.1
  obtain ⟨hy, hne⟩ := measuredName_apart hl st name
  have h1 := readMeasured_wf hl w (root := root) hy (subscripts_has (capturePath_subscripts hf.1.2)) m
  have N := readMeasured_named hl (readable_of_wf w.wellFormed) hy.new hy.free (measuredName_ne_entry st name)
    root path m
  have hc := hf.1.2
  unfold State.capturePath at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hc.1
  obtain ⟨ver, t, hv, ht, hp⟩ := versionType_spec hu
  exact valueTy_measureOf hl h1.2 m ⟨N.has hne hn.new, (N.aliases name hne).trans hn.free, hn.noConst, hn.notRead⟩
    (valueTy_readMeasured hl w hy m (by rw [rootTyOf_some hv ht]; exact hp))

theorem value_measureThrough (hl : StateLaws σ) {st : State σ} (w : WF st) {name ref : String} {path : SPath}
    {m : String} (hf : (Act.measureThrough name ref path m : Act σ).formedIn st = true) :
    valueTy (st.perform (.measureThrough name ref path m)) name = some (σ.int 64 false) := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  have hn := fresh_name hf.1.1
  obtain ⟨hy, hne⟩ := measuredName_apart hl st name
  have h1 := readMeasuredThrough_wf hl w (ref := ref) (path := path) hy m
  have N := readMeasuredThrough_named hl (readable_of_wf w.wellFormed) hy.new hy.free
    (measuredName_ne_entry st name) ref path m
  obtain ⟨ty, h⟩ := valueTy_readMeasuredThrough hl w hy hf.1.2
  exact valueTy_measureOf hl h1.2 m ⟨N.has hne hn.new, (N.aliases name hne).trans hn.free, hn.noConst, hn.notRead⟩ h

theorem value_form {st : State σ} {name root : String} {path : SPath} {ty : σ.Ty}
    (hf : (Act.form name root path ty none : Act σ).formedIn st = true) :
    valueTy (st.perform (.form name root path ty none)) name = some ty := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨_, ver, _, _, _, _, _, hv, _⟩ := referencePath_spec hf.1.2
  show valueTy (st.formRef name root path ty none) name = some ty
  unfold State.formRef
  rw [hv]
  exact valueTy_added (fresh_name hf.1.1) _ ty

theorem value_refPart {st : State σ} {name ref : String} {path : SPath} {ty : σ.Ty}
    (hf : (Act.refPart name ref path ty : Act σ).formedIn st = true) :
    valueTy (st.perform (.refPart name ref path ty)) name = some ty := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  exact valueTy_added (fresh_name hf.1.1.1.1.1) _ ty

/-- A run's reference has the type stated, and its length changes nothing of
that. -/
theorem valueTy_formed {st : State σ} {name len : String} (hn : VersionName st name) (hne : name ≠ len) (sv sv' : SVal)
    (ty ty' : σ.Ty) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    valueTy (((st.addValue name sv ty).addValue len sv' ty').addFact id c s src) name = some ty := by
  rw [valueTy_addFact]
  have h := valueTy_added hn sv ty
  unfold valueTy State.tyOf at h ⊢
  rw [addValue_canon, canon_of_free hn.free] at h
  rw [addValue_canon, addValue_canon, canon_of_free hn.free, addValue_node?_ne _ _ _ _ hne]
  exact h

theorem value_formRange {st : State σ} {name len root : String} {path : SPath} {ty : σ.Ty} {sel : Capture} {e : Term}
    (hf : (Act.formRange name len root path ty sel e : Act σ).formedIn st = true) :
    valueTy (st.perform (.formRange name len root path ty sel e)) name = some ty := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩ := hf
  unfold State.referenceRange at h4
  rw [Bool.and_eq_true] at h4
  show valueTy (st.formRange name len root path ty sel (st.canonTerm e)) name = some ty
  unfold State.formRange
  cases hv : st.rootVer root with
  | none =>
    have h5 := h4.2
    unfold State.versionType at h5
    rw [hv] at h5
    simp at h5
  | some ver => exact valueTy_formed (fresh_name h1) (bne_iff_ne.1 h3) _ _ _ _ _ _ _ _

theorem value_slice {st : State σ} {name len ref lo hi : String} {mode : RangeMode} {ty : σ.Ty} {e : Term}
    (hf : (Act.slice name len ref mode lo hi ty e : Act σ).formedIn st = true) :
    valueTy (st.perform (.slice name len ref mode lo hi ty e)) name = some ty := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hf
  exact valueTy_formed (fresh_name h1) (bne_iff_ne.1 h3) _ _ _ _ _ _ _ _

theorem value_entries {st : State σ} {name len map set : String} {ty : σ.Ty} {e : Term}
    (hf : (Act.entries name len map set ty e : Act σ).formedIn st = true) :
    valueTy (st.perform (.entries name len map set ty e)) name = some ty := by
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hf
  exact valueTy_formed (fresh_name h1) (bne_iff_ne.1 h3) _ _ _ _ _ _ _ _

end Kernel.DescribeProof.RootTypes
