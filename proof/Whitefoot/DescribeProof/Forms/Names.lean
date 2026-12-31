module

public import Whitefoot.DescribeProof.Forms.Taken

/-!
# A name keeps its value over later acts (part L8, #2000)

A row evaluates an expression, then finds a place, then writes: the act that
writes names the value the expression had, some acts after the one that gave
it. An act formed in a state gives new names only, so what an older name stands
for is kept (`act_names`), and with it its content (`value_kept`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-- Whether a state reads a name: by a node, or as another name of one. -/
def Known (st : State σ) (y : String) : Prop := st.has y = true ∨ (st.aliases.lookup y).isSome = true

/-- What a name other than `ns` stands for is the same in both states. -/
def Renames (ns : List String) (st T : State σ) : Prop :=
  ∀ y, y ∉ ns → T.aliases.lookup y = st.aliases.lookup y

theorem Renames.same {ns : List String} {st T : State σ} (h : T.aliases = st.aliases) : Renames ns st T :=
  fun y _ => by rw [h]

theorem Renames.trans {ns : List String} {st T U : State σ} (h : Renames ns st T) (h' : Renames ns T U) :
    Renames ns st U := fun y ne => (h' y ne).trans (h y ne)

theorem renames_alias (st : State σ) {ns : List String} {name : String} (mem : name ∈ ns) (x : String) :
    Renames ns st (st.alias name x) := by
  intro y off
  have ne : (y == name) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun e => off (e ▸ mem)
  unfold State.alias
  split
  · rfl
  · show ((name, st.canon x) :: st.aliases).lookup y = _
    rw [List.lookup_cons, ne]

theorem aliases_facts {α : Type} {g : State σ → α → State σ} (each : ∀ st x, (g st x).aliases = st.aliases)
    (l : List α) (st : State σ) : (l.foldl g st).aliases = st.aliases :=
  foldl_preserves State.aliases each l st

theorem renames_older (st : State σ) {ns : List String} {name : String} (mem : name ∈ ns) (x : String) (ty : σ.Ty) :
    Renames ns st ((st.alias name x).addTypeFacts name x ty) :=
  (renames_alias st mem x).trans (.same (addTypeFacts_aliases _ _ _ _))

theorem renames_addSame (st : State σ) {ns : List String} {name : String} (mem : name ∈ ns) (sv : SVal) (ty : σ.Ty) :
    Renames ns st (st.addSame name sv ty) := by
  unfold State.addSame
  split
  · exact renames_older st mem _ ty
  · exact .same (addValue_aliases _ _ _ _)

theorem renames_readVer (st : State σ) {ns : List String} {name : String} (mem : name ∈ ns) (ver : String)
    (path : SPath) : Renames ns st (st.readVer name ver path) := by
  rw [readVer_eq]
  split
  · exact .same rfl
  · split
    · exact renames_older st mem _ _
    · exact .same (addValue_aliases _ _ _ _)

theorem renames_readInto (st : State σ) {ns : List String} {name : String} (mem : name ∈ ns) (root : String)
    (path : SPath) : Renames ns st (st.readInto name root path) := by
  unfold State.readInto
  split
  · split
    · exact renames_readVer st mem _ _
    · split
      · exact .same (addValue_aliases _ _ _ _)
      · exact .same rfl
  · exact .same rfl

theorem renames_readPlace (st : State σ) {ns : List String} {name : String} (mem : name ∈ ns) (root : String)
    (path : SPath) : Renames ns st (st.readPlace name root path) := by
  unfold State.readPlace
  split
  · exact renames_readInto st mem _ _
  · split
    · exact .same (addValue_aliases _ _ _ _)
    · exact .same rfl

theorem renames_measureOf (st : State σ) {ns : List String} {name : String} (mem : name ∈ ns) (x m : String) :
    Renames ns st (st.measureOf name x m) := by
  unfold State.measureOf
  dsimp only
  split
  · refine (renames_addSame st mem _ _).trans (.same (aliases_facts ?_ _ _))
    rintro _ ⟨_, _⟩
    exact addFact_aliases _ _ _ _ _
  · exact .same rfl

theorem measureRead_aliases (st : State σ) (name x m : String) : (st.measureRead name x m).aliases = st.aliases := by
  unfold State.measureRead
  dsimp only
  split
  · refine Eq.trans (aliases_facts ?_ _ _) (addValue_aliases _ _ _ _)
    rintro _ ⟨_, _⟩
    exact addFact_aliases _ _ _ _ _
  · rfl

theorem renames_applyRow (st : State σ) {ns : List String} {name : String} (mem : name ∈ ns) (r : String)
    (args : List String) (ty : σ.Ty) : Renames ns st (st.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  split
  · exact renames_alias st mem _
  · refine .same (Eq.trans (aliases_facts ?_ _ _) (addValue_aliases _ _ _ _))
    rintro _ ⟨_, _⟩
    exact addFact_aliases _ _ _ _ _

theorem renames_constRead (st : State σ) {ns : List String} {name : String} (mem : name ∈ ns) (c : String) :
    Renames ns st (st.constRead name c) := by
  have root : (st.constRoot c).aliases = st.aliases := by
    unfold State.constRoot
    dsimp only
    split
    · exact addNode_aliases _ _ _ _
    · rfl
  have read : Renames ns st ((st.constRoot c).readInto name (State.constRootName c) []) :=
    (Renames.same root).trans (renames_readInto _ mem _ _)
  unfold State.constRead
  dsimp only
  split
  · exact read.trans (.same ((addFact_aliases _ _ _ _ _).trans (addFact_aliases _ _ _ _ _)))
  · exact read

theorem renames_formRef (st : State σ) {ns : List String} {name : String} (other : st.formationTarget name ∈ ns)
    (root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term) :
    Renames ns st (st.formRef name root path ty extent) := by
  unfold State.formRef
  split
  · dsimp only
    split
    · refine Renames.trans ?_ (.same ((addFact_aliases _ _ _ _ _).trans (measureRead_aliases _ _ _ _)))
      refine Renames.trans ?_ (renames_readPlace _ other root path)
      exact .same (addValue_aliases _ _ _ _)
    · exact .same (addValue_aliases _ _ _ _)
  · exact .same rfl

theorem write_aliases (st : State σ) (root : String) (place : SPath) (w : WriteKind) (ver : String) :
    (st.write root place w ver).aliases = st.aliases := by
  unfold State.write
  split
  · split
    · exact addNode_aliases _ _ _ _
    · rfl
  · rfl

theorem writeThrough_aliases (st : State σ) (ref : String) (targets : List RefTarget) (place : SPath) (w : WriteKind)
    (ver : String) (region : State.ThroughSource) : (st.writeThrough ref targets place w ver region).aliases = st.aliases := by
  unfold State.writeThrough
  refine aliases_facts ?_ _ _
  rintro T ⟨t, i⟩
  dsimp only
  split
  · split
    · exact (addNode_aliases _ _ _ _).trans (addNode_aliases _ _ _ _)
    · rfl
  · rfl

theorem arm_aliases (st : State σ) (s : String) (arms : List ArmPattern) (k : Nat) (site : String) :
    (st.arm s arms k site).aliases = st.aliases := by
  unfold State.arm
  dsimp only
  split
  · exact addFact_aliases _ _ _ _ _
  · exact addFact_aliases _ _ _ _ _
  · refine aliases_facts ?_ _ _
    rintro T ⟨p, i⟩
    dsimp only
    split
    · exact addFact_aliases _ _ _ _ _
    · exact addFact_aliases _ _ _ _ _
    · rfl
  · rfl

/-- Whether an act is another than the entry of an atomic statement's block and
a counted loop's edges, which name what they read themselves. -/
def naming : Act σ → Bool
  | .atomic .. | .binder .. => false
  | _ => true

theorem fresh_unknown {st : State σ} {x : String} (h : st.fresh x = true) : ¬ Known st x := by
  obtain ⟨has, alias_, _⟩ := fresh_parts h
  rintro (h | h)
  · rw [has] at h
    cases h
  · rw [lookup_none_of_isNone alias_] at h
    cases h

/-- What a name of the state stands for is kept by an act formed in it. -/
theorem act_names (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) (named : naming act = true) {y : String} (known : Known st y) :
    (st.perform act).aliases.lookup y = st.aliases.lookup y := by
  have one : ∀ {name : String}, st.fresh name = true → ∀ {T : State σ}, Renames [name] st T →
      T.aliases.lookup y = st.aliases.lookup y := fun fresh _ h =>
    h y fun mem => fresh_unknown fresh (List.mem_singleton.1 mem ▸ known)
  have same : ∀ {T : State σ}, T.aliases = st.aliases → T.aliases.lookup y = st.aliases.lookup y := fun h => by rw [h]
  have two : ∀ {name other : String}, st.fresh name = true → ¬ Known st other → ∀ {T : State σ},
      Renames [name, other] st T → T.aliases.lookup y = st.aliases.lookup y := fun fresh unknown _ h => by
    refine h y fun mem => ?_
    rcases List.mem_cons.1 mem with rfl | mem
    · exact fresh_unknown fresh known
    · exact unknown (List.mem_singleton.1 mem ▸ known)
  have unknown : ∀ (base : String) (extra : List String), ¬ Known st (st.unused base extra) := by
    intro base extra h
    obtain ⟨_, has, free⟩ := unused_apart st base extra
    rcases h with h | h
    · rw [has] at h
      cases h
    · rw [free] at h
      cases h
  have measured : ∀ {name : String}, st.has (st.measuredName name) = false ∧
      st.aliases.lookup (st.measuredName name) = none := fun {name} => (unused_apart st _ _).2
  cases act with
  | lit name v ty => exact same (addValue_aliases _ _ _ _)
  | read name root path =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact one formed.1.1 (renames_readPlace st List.mem_cons_self root path)
  | readThrough name ref path =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have fresh := formed.1.1
    have named := readThrough_named laws (readable_of_wf wf) (fresh_parts fresh).1
      (lookup_none_of_isNone (fresh_parts fresh).2.1) (fresh_ne_entry fresh) ref path
    exact one fresh fun z off => named.aliases z fun e => off (List.mem_singleton.2 e)
  | row name r args ty =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact one formed.1.1 (renames_applyRow st List.mem_cons_self r args ty)
  | construct name tag fields ty => exact same (addValue_aliases _ _ _ _)
  | measureThrough name ref path m =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have read := readMeasuredThrough_named laws (readable_of_wf wf) measured.1 measured.2
      (measuredName_ne_entry st name) ref path m
    refine two (other := st.measuredName name) formed.1.1 (unknown _ _) (Renames.trans (T := st.readMeasuredThrough (st.measuredName name) ref path m)
      (fun z off => read.aliases z fun e => off ?_) (renames_measureOf _ List.mem_cons_self _ _))
    rw [e]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  | measureAt name root path m =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have read := readMeasured_named laws (readable_of_wf wf) measured.1 measured.2 (measuredName_ne_entry st name)
      root path m
    refine two (other := st.measuredName name) formed.1.1 (unknown _ _) (Renames.trans (T := st.readMeasured (st.measuredName name) root path m)
      (fun z off => read.aliases z fun e => off ?_) (renames_measureOf _ List.mem_cons_self _ _))
    rw [e]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  | lengthOf name ref =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact one formed.1.1.1.1 (renames_addSame st List.mem_cons_self _ _)
  | constant name c =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact one formed.1 (renames_constRead st List.mem_cons_self c)
  | own name ty => exact same (addValue_aliases _ _ _ _)
  | form name root path ty extent =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact two formed.1.1 (unknown _ _)
      (renames_formRef st (List.mem_cons_of_mem _ List.mem_cons_self) root path ty extent)
  | formRange name len root path ty sel e =>
    refine same ?_
    show (st.formRange name len root path ty sel (st.canonTerm e)).aliases = _
    unfold State.formRange
    split
    · rfl
    · exact (addFact_aliases _ _ _ _ _).trans ((addValue_aliases _ _ _ _).trans (addValue_aliases _ _ _ _))
  | refPart name ref path ty => exact same (addValue_aliases _ _ _ _)
  | slice name len ref mode lo hi ty e =>
    exact same ((addFact_aliases _ _ _ _ _).trans ((addValue_aliases _ _ _ _).trans (addValue_aliases _ _ _ _)))
  | entries name len map set ty e =>
    exact same ((addFact_aliases _ _ _ _ _).trans ((addValue_aliases _ _ _ _).trans (addValue_aliases _ _ _ _)))
  | declare x root v ver =>
    refine same ?_
    show (st.declare x root v ver).aliases = _
    unfold State.declare
    dsimp only
    split
    · exact addNode_aliases _ _ _ _
    · rfl
  | write root place w ver => exact same (write_aliases _ _ _ _ _)
  | through ref place w ver => exact same (writeThrough_aliases _ _ _ _ _ _ _)
  | branch c truth site => exact same (addFact_aliases _ _ _ _ _)
  | arm s arms k site => exact same (arm_aliases _ _ _ _ _)
  | leave root => exact same rfl
  | atomic => cases named
  | binder => cases named

/-- A name that has a content is one of the state's. -/
theorem known_of_content {st : State σ} {v : SValuation} {x : String} {h : Held}
    (value : contentIn (evalAll σ v st) (st.canon x) = some h) : Known st x := by
  cases alias_ : st.aliases.lookup x with
  | some z => exact .inr (by rw [alias_]; rfl)
  | none =>
    obtain ⟨n, mem, eq⟩ := node_of_content value
    have : st.canon x = x := canon_unaliased alias_
    exact .inl (by rw [← this, ← eq]; exact has_of_mem mem)

/-- A name's content before the acts is its content after them. -/
theorem value_kept (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (named : ∀ act ∈ acts, naming act = true) {x : String} {h : Held}
    (value : ∀ v, prior v → CoversUnder σ st a v → contentIn (evalAll σ v st) (st.canon x) = some h) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      contentIn (evalAll σ w (st.applyAll acts)) ((st.applyAll acts).canon x) = some h := by
  induction taken with
  | nil => exact value
  | cons st act acts a a' a'' prior out here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨extends_, wf'⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1
    refine ih wf' formed.2 (fun act' mem => named act' (List.mem_cons_of_mem _ mem)) fun w from_ _ => ?_
    obtain ⟨v, holds, covers, keeps⟩ := fromAct_keeps from_
    have before := value v holds covers
    obtain ⟨n, mem, eq⟩ := node_of_content before
    have canon : (st.perform act).canon x = st.canon x := by
      unfold State.canon
      rw [act_names laws wf formed.1 (named act List.mem_cons_self) (known_of_content before)]
    rw [canon, ← eq, content_sub w wf wf' extends_.1.1 n mem, ← keeps n mem, eq]
    exact before
  | known st act acts a a' a'' prior y g out _ here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨extends_, wf'⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1
    refine ih wf' formed.2 (fun act' mem => named act' (List.mem_cons_of_mem _ mem)) fun w from_ _ => ?_
    obtain ⟨v, holds, covers, keeps⟩ := fromAct_keeps from_.1
    have before := value v holds covers
    obtain ⟨n, mem, eq⟩ := node_of_content before
    have canon : (st.perform act).canon x = st.canon x := by
      unfold State.canon
      rw [act_names laws wf formed.1 (named act List.mem_cons_self) (known_of_content before)]
    rw [canon, ← eq, content_sub w wf wf' extends_.1.1 n mem, ← keeps n mem, eq]
    exact before

/-- So it is over the acts of an evaluation. -/
theorem rootless_kept (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (rootless : DescribeProof.Formed.Rootless acts) {x : String} {h : Held}
    (value : ∀ v, prior v → CoversUnder σ st a v → contentIn (evalAll σ v st) (st.canon x) = some h) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      contentIn (evalAll σ w (st.applyAll acts)) ((st.applyAll acts).canon x) = some h := by
  refine value_kept laws taken wf formed (fun act mem => ?_) value
  have rootless := rootless act mem
  revert rootless
  cases act <;> simp [DescribeProof.Formed.rooting, naming]

/-- A name's type is kept too: the node it stands for stays. -/
theorem named_type_kept (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, st.WellFormed = true →
    st.actsFormed acts = true → (∀ act ∈ acts, naming act = true) → ∀ {x : String} {t : σ.Ty},
      st.tyOf (st.canon x) = some t → (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some t
  | [], _, _, _, _, _, _, typed => typed
  | act :: acts, st, wf, formed, named, x, t, typed => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨extends_, wf'⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1
    refine named_type_kept laws (acts := acts) (st := st.perform act) wf' formed.2
      (fun act' mem => named act' (List.mem_cons_of_mem _ mem)) ?_
    obtain ⟨n, found, rfl⟩ := Extend.node?_of_tyOf typed
    obtain ⟨mem, name⟩ := node?_mem found
    have known : Known st x := by
      cases alias_ : st.aliases.lookup x with
      | some z => exact .inr (by rw [alias_]; rfl)
      | none =>
        have : st.canon x = x := canon_unaliased alias_
        exact .inl (by rw [← this, ← name]; exact has_of_mem mem)
    have names := named act List.mem_cons_self
    have canon : (st.perform act).canon x = st.canon x := by
      unfold State.canon
      rw [act_names laws wf formed.1 names known]
    rw [canon, ← name]
    exact tyOf_of_mem (wf_parts wf').1 (extends_.1.1 n mem)

theorem rootless_naming {acts : List (Act σ)} (rootless : DescribeProof.Formed.Rootless acts) :
    ∀ act ∈ acts, naming act = true := fun act mem => by
  have rootless := rootless act mem
  revert rootless
  cases act <;> simp [DescribeProof.Formed.rooting, naming]

theorem type_kept (laws : StateLaws σ) {acts : List (Act σ)} {st : State σ} (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (rootless : DescribeProof.Formed.Rootless acts) {x : String} {t : σ.Ty}
    (typed : st.tyOf (st.canon x) = some t) : (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some t :=
  named_type_kept laws wf formed (rootless_naming rootless) typed

/-- So a name of a value of its type is one still. -/
theorem named_valued_kept (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (named : ∀ act ∈ acts, naming act = true) {x : String} {h : Held}
    (value : ∀ v, prior v → CoversUnder σ st a v →
      contentIn (evalAll σ v st) (st.canon x) = some h ∧ ValueTyped st v x) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      contentIn (evalAll σ w (st.applyAll acts)) ((st.applyAll acts).canon x) = some h ∧
        ValueTyped (st.applyAll acts) w x := by
  intro w holds covers
  have after := value_kept laws taken wf formed named (fun v o c => (value v o c).1) w holds covers
  refine ⟨after, fun h' t content type => ?_⟩
  rw [after] at content
  cases content
  obtain ⟨⟨v, before, covers'⟩, _⟩ := acts_back taken ⟨w, holds, covers⟩
  obtain ⟨here, typed⟩ := value v before covers'
  obtain ⟨t', type'⟩ := tyOf_of_node (node_of_content here)
  have kept := named_type_kept laws wf formed named type'
  rw [type] at kept
  cases kept
  exact typed h t here type'

theorem valued_kept (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (rootless : DescribeProof.Formed.Rootless acts) {x : String} {h : Held}
    (value : ∀ v, prior v → CoversUnder σ st a v →
      contentIn (evalAll σ v st) (st.canon x) = some h ∧ ValueTyped st v x) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      contentIn (evalAll σ w (st.applyAll acts)) ((st.applyAll acts).canon x) = some h ∧
        ValueTyped (st.applyAll acts) w x :=
  named_valued_kept laws taken wf formed (rootless_naming rootless) value

end FormsProof

end Kernel
