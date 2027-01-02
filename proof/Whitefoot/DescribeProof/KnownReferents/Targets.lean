module

public import Whitefoot.DescribeProof.Forms.NamesKept

/-!
# The roots a state's references are to (part L8, #2193)

A value that is a reference keeps the roots it refers to (`targetsIn`). No
transfer changes one, and each stores the roots an act forms a reference to, a
header summarizes, or a reference of the state already has (`Stores`). So where
those are all roots `A` allows, so is each root a reference value of the state
refers to (`Clear`, `targetsVia_clear`), whichever way it goes, and no write
through a reference changes another root. This asks no formation of the acts, so
it holds of the states a function's headers are settled from too.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting} {A : String → Prop} {P : RefTarget → Prop}

/-- The targets a node stores: those of a reference formed, or summarized by a
header. -/
def targetsIn : NodeKind → List RefTarget
  | .val (.summary ts) | .val (.ref ts) => ts
  | _ => []

/-- A saved location is read directly when computing the next header. -/
def CaptureClear (A : String → Prop) : Capture → Prop
  | .saved l => A l.root
  | _ => True

def TargetClear (A : String → Prop) (t : RefTarget) : Prop :=
  A t.root ∧ CaptureClear A t.capture

/-- Each target `T` stores that `st` does not is one `P` holds of. -/
def Stores (P : RefTarget → Prop) (st T : State σ) : Prop :=
  ∀ n ∈ T.nodes, n ∈ st.nodes ∨ ∀ t ∈ targetsIn n.kind, P t

/-- Each stored target satisfies the predicate `A`. -/
def AllTargets (A : RefTarget → Prop) (st : State σ) : Prop := ∀ n ∈ st.nodes, ∀ t ∈ targetsIn n.kind, A t

abbrev Clear (B : String → Prop) (st : State σ) := AllTargets (TargetClear B) st

theorem Stores.refl (st : State σ) : Stores P st st := fun _ h => .inl h

theorem Stores.trans {a b c : State σ} (h : Stores P a b) (h' : Stores P b c) : Stores P a c := fun n hn => by
  rcases h' n hn with hn | hn
  · exact h n hn
  · exact .inr hn

theorem Stores.clear {st T : State σ} (h : Stores P st T) (c : AllTargets P st) : AllTargets P T := fun n hn => by
  rcases h n hn with hn | hn
  · exact c n hn
  · exact hn

/-- A transfer that adds no node stores nothing. -/
theorem stores_same {st T : State σ} (h : T.nodes = st.nodes) : Stores P st T := fun n hn => .inl (by rwa [h] at hn)

theorem stores_node (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (h : ∀ t ∈ targetsIn k, P t) :
    Stores P st (st.addNode name k ty) := by
  intro n hn
  unfold State.addNode at hn
  split at hn
  · exact .inl hn
  · rcases List.mem_cons.1 hn with rfl | hn
    · exact .inr h
    · exact .inl hn

/-- A node that is no reference stores nothing. -/
theorem stores_plain (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty)
    (h : targetsIn k = [] := by rfl) :
    Stores P st (st.addNode name k ty) :=
  stores_node st name k ty fun t ht => by rw [h] at ht; cases ht

theorem stores_setRoot (st : State σ) (r ver : String) : Stores P st (st.setRoot r ver) := stores_same rfl

theorem stores_names (st : State σ) (names : List (String × String)) : Stores P st { st with names := names } :=
  stores_same rfl

theorem stores_addFact (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : Stores P st (st.addFact id c s src route) :=
  stores_same (addFact_nodes_eq _ _ _ _ _ _)

/-- A transfer whose one new node is no reference stores nothing. -/
theorem stores_placed (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (h : targetsIn k = []) {T : State σ}
    (e : T.nodes = (st.addNode name k ty).nodes) : Stores P st T :=
  (stores_plain st name k ty h).trans (stores_same e)

theorem stores_foldl {α : Type} {g : State σ → α → State σ} : ∀ (l : List α) (s : State σ),
    (∀ s, ∀ a ∈ l, Stores P s (g s a)) → Stores P s (l.foldl g s)
  | [], s, _ => .refl s
  | a :: l, s, each => by
    rw [List.foldl_cons]
    exact (each s a List.mem_cons_self).trans (stores_foldl l (g s a) fun s b hb =>
      each s b (List.mem_cons_of_mem _ hb))

theorem stores_folded {α β : Type} {g : State σ × β → α → State σ × β}
    (each : ∀ s a, Stores P s.1 (g s a).1) :
    ∀ (l : List α) (s : State σ × β), Stores P s.1 (l.foldl g s).1
  | [], s => .refl s.1
  | a :: l, s => by
    rw [List.foldl_cons]
    exact (each s a).trans (stores_folded each l (g s a))

theorem stores_typeFacts (st : State σ) (site x : String) (ty : σ.Ty) : Stores P st (st.addTypeFacts site x ty) :=
  stores_same (addTypeFacts_nodes _ _ _ _)

theorem stores_value (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty)
    (h : ∀ t ∈ targetsIn (.val sv), P t) : Stores P st (st.addValue name sv ty) := fun n hn => by
  rw [addValue_nodes] at hn
  exact stores_node st name _ ty h n hn

theorem stores_plainValue (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty)
    (h : targetsIn (.val sv) = [] := by rfl) : Stores P st (st.addValue name sv ty) :=
  stores_value st name sv ty fun t ht => by rw [h] at ht; cases ht

theorem stores_alias (st : State σ) (name x : String) : Stores P st (st.alias name x) :=
  stores_same (alias_nodes _ _ _)

/-! ## Reads -/

theorem stores_readVer (st : State σ) (name ver : String) (path : SPath) : Stores P st (st.readVer name ver path) := by
  rw [readVer_eq]
  split
  · exact .refl st
  · split
    · exact (stores_alias _ _ _).trans (stores_typeFacts _ _ _ _)
    · exact stores_plainValue _ _ _ _

theorem stores_readInto (st : State σ) (name root : String) (path : SPath) :
    Stores P st (st.readInto name root path) := by
  unfold State.readInto
  split
  · split
    · exact stores_readVer _ _ _ _
    · split
      · exact stores_plainValue _ _ _ _
      · exact .refl st
  · exact .refl st

theorem stores_measureRead (st : State σ) (name x m : String) (linked := true) (base : String := st.canon x) : Stores P st (st.measureRead name x m linked base) := by
  unfold State.measureRead
  dsimp only
  split
  · exact (stores_plainValue _ _ _ _).trans (stores_foldl _ _ fun s a _ => stores_addFact _ _ _ _ _ _)
  · exact .refl st

theorem stores_lengthNode (st : State σ) (ref : String) : Stores P st (st.lengthNode ref).1 := by
  unfold State.lengthNode
  dsimp only
  split
  · exact .refl st
  · exact stores_plain _ _ _ _

theorem stores_guardRead (st : State σ) (ts : List RefTarget) (src : Option String) :
    Stores P st (st.guardRead ts src).1 := by
  unfold State.guardRead
  split
  · exact .refl st
  · exact .refl st
  · exact stores_plain _ _ _ _

theorem stores_mapLeg (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget) (target : σ.Ty)
    (atEntry activation : Bool) (ver name : String) :
    Stores P st (st.mapLeg m x ref t target atEntry activation ver name).1 := by
  unfold State.mapLeg
  dsimp only
  generalize (if activation = true then st.readKey ver t.path else st.unused name) = key
  split
  · exact .refl st
  · split
    · exact .refl st
    · split
      · exact stores_plain _ _ _ _
      · split
        · exact stores_plain _ _ _ _
        · split
          · exact stores_plain _ _ _ _
          · split
            · exact stores_plain _ _ _ _
            · split
              · exact stores_plain _ _ _ _
              · exact stores_readVer _ _ _ _

theorem stores_entryLeg (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget) (target : σ.Ty)
    (entry : Option (String × String)) (activation : Bool) :
    Stores P st (Extend.entryLeg st m x ref t target entry activation).1 := by
  rcases entry with _ | ⟨ev, en⟩
  · exact .refl st
  · exact stores_mapLeg _ _ _ _ _ _ _ _ _ _

theorem stores_capturedLength (st : State σ) (ref : String) (t : RefTarget) (current initial : Option String) :
    Stores P st (Extend.capturedLength st ref t current initial).1 := by
  unfold Extend.capturedLength
  split
  · exact .refl st
  · exact (stores_lengthNode st ref).trans (stores_typeFacts _ _ _ _)

theorem stores_mapSelections (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget)
    (entry : Option (String × String)) (name : String) (activation : Bool) :
    Stores P st (st.mapSelections m x ref t entry name activation).1 := by
  cases version : st.rootVer t.root with
  | none =>
    unfold State.mapSelections
    rw [version]
    exact .refl st
  | some ver =>
    cases referent : (st.tyOf (st.canon ref)).bind σ.referent with
    | none =>
      unfold State.mapSelections
      rw [version, referent]
      exact .refl st
    | some target =>
      rw [(Extend.mapSelections_eq version referent rfl rfl rfl rfl rfl rfl).1]
      exact (stores_mapLeg _ _ _ _ _ _ _ _ _ _).trans
        ((stores_entryLeg _ _ _ _ _ _ _ _).trans
          ((stores_capturedLength _ _ _ _ _).trans
            ((stores_guardRead _ _ _).trans
              ((stores_guardRead _ _ _).trans (stores_guardRead _ _ _)))))

theorem alternativeVal_plain (st : State σ) (known : RefTarget → Bool) (ts : List RefTarget) (version : String → Option String) (ty : σ.Ty) :
    targetsIn (.val (st.alternativeVal known ts version ty)) = [] := by
  unfold State.alternativeVal
  split <;> rfl

theorem stores_alternativeStep (st : State σ) (ts : List RefTarget) (x ref : String) (ty : σ.Ty)
    (entryVers : String → Option String) (acc : State σ × ReadMap) (atEntry : Bool) :
    Stores P acc.1 (StateProof.alternativeStep st ts x ref ty entryVers acc atEntry).1 := by
  obtain ⟨s, m⟩ := acc
  unfold StateProof.alternativeStep
  dsimp only
  split <;> split <;> first
    | exact .refl s
    | exact stores_plain _ _ _ _ (alternativeVal_plain _ _ _ _ _)

theorem stores_alternativeLength (x ref : String) (ts : List RefTarget) (isRange : Bool) (r : State σ × ReadMap) :
    Stores P r.1 (Extend.alternativeLength x ref ts isRange r).1 := by
  obtain ⟨s, m⟩ := r
  unfold Extend.alternativeLength
  dsimp only
  split
  · exact .refl s
  · exact (stores_lengthNode _ _).trans (stores_guardRead _ _ _)

theorem stores_mapAlternatives (st : State σ) (m : ReadMap) (x ref : String) (entryVers : String → Option String) :
    Stores P st (st.mapAlternatives m x ref entryVers).1 := by
  rw [Extend.mapAlternatives_eq]
  split
  · exact .refl st
  · split
    · exact .refl st
    · dsimp only
      refine Stores.trans ?_ (stores_alternativeLength _ _ _ _ _)
      exact stores_folded (fun acc a => stores_alternativeStep st _ x ref _ entryVers acc a) [false, true] (st, m)

theorem stores_nameStep (entryVers : String → Option String) (acc : State σ × ReadMap) (x : String) :
    Stores P acc.1 (Extend.nameStep entryVers acc x).1 := by
  obtain ⟨st, m⟩ := acc
  unfold Extend.nameStep
  dsimp only
  split
  · split
    · split
      · exact .refl st
      · split
        · split
          · exact (stores_readInto _ _ _ _).trans (stores_mapSelections _ _ _ _ _ _ _ _)
          · exact stores_readInto _ _ _ _
        · exact (stores_readInto _ _ _ _).trans (stores_mapAlternatives _ _ _ _ _)
    · exact .refl st
  · exact .refl st

theorem stores_valuesFor (st : State σ) (xs : List String) (entryVers : String → Option String)
    (requests : Option (List ReadUse)) : Stores P st (st.valuesFor xs entryVers requests).1 := by
  rw [Extend.valuesFor_eq]
  exact stores_folded (stores_nameStep entryVers) _ (st, _)

theorem stores_addRead (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : Stores P st (st.addRead id c s src route) := by
  unfold State.addRead
  split
  · exact stores_addFact _ _ _ _ _ _
  · exact .refl st

theorem stores_addMapped (st : State σ) (id : String) (s : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String)) : Stores P st (st.addMapped id s m src route) := by
  unfold State.addMapped
  split
  · exact stores_addRead _ _ _ _ _ _
  · exact .refl st

theorem stores_measuresRead : ∀ (n : Nat) (todo : List (String × String)) (st : State σ),
    Stores P st (st.measuresRead n todo)
  | 0, _, st => .refl st
  | _ + 1, [], st => .refl st
  | n + 1, (y, m) :: todo, st => by
    unfold State.measuresRead
    dsimp only
    split
    · exact (stores_measureRead _ _ _ _ true (st.scalarBase y m)).trans (stores_measuresRead n _ _)
    · exact stores_measuresRead n _ _

theorem stores_measuresRestated (st : State σ) : Stores P st st.measuresRestated := by
  unfold State.measuresRestated
  refine stores_foldl _ _ fun s f _ => ?_
  dsimp only
  split
  · split
    · exact stores_addFact _ _ _ _ _ _
    · exact .refl s
  · exact .refl s

theorem stores_readMeasures (st : State σ) : Stores P st st.readMeasures := by
  unfold State.readMeasures
  split
  · exact .refl st
  · exact (stores_measuresRead _ _ st).trans (stores_measuresRestated _)

theorem stores_invariant (derives : State σ → Obligation → Bool) (st : State σ) (inv : LocalInvariant)
    (site : String) : Stores P st (st.localInvariant derives inv site) := by
  unfold State.localInvariant
  split
  · exact (stores_valuesFor st (Stated.rel inv.rel).names (fun _ => none)
      (some (Stated.rel inv.rel).readUses)).trans (stores_addMapped _ _ _ _ _ _)
  · exact .refl st

/-! ## What a reference value refers to -/

/-- What holds of each target a state stores, also under further conditions,
holds of each place a reference value refers to. -/
theorem targetsVia_all {st : State σ} (c : ∀ n ∈ st.nodes, ∀ t ∈ targetsIn n.kind, P t)
    (under : ∀ (l : Cond) (t : RefTarget), P t → P { t with cond := l ++ t.cond }) (holds : Cond → Bool) :
    ∀ (n : Nat) (x : String), ∀ t ∈ st.targetsVia holds n x, P t
  | 0, _, _, h => by cases h
  | n + 1, x, t, h => by
    have follow : ∀ (c' : Cond) (y : String), t ∈ (if !holds c' then [] else
        let ts := st.targetsVia holds n y
        if c'.isEmpty then ts else ts.map fun t => { t with cond := c' ++ t.cond }) → P t := by
      intro c' y h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · exact targetsVia_all c under holds n y t h
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
          exact under c' u (targetsVia_all c under holds n y u hu)
    unfold State.targetsVia at h
    split at h
    · cases h
    · next node found =>
      have mem : node ∈ st.nodes := List.mem_of_find?_eq_some found
      have stored := c node mem
      unfold State.targetInputs at h
      unfold targetsIn at stored
      split at h
      · next ts e =>
        rw [e] at stored
        exact stored t h
      · next ts e =>
        rw [e] at stored
        exact stored t h
      · exact follow _ _ h
      · exact follow _ _ h
      · exact follow _ _ h
      · obtain ⟨⟨y, i⟩, _, h⟩ := List.mem_flatMap.1 h
        exact follow _ _ h
      · cases h

/-- Each place a reference value of a state refers to is of a root its
references are to. -/
theorem targetsVia_clear {st : State σ} (c : Clear A st) (holds : Cond → Bool) :
    ∀ (n : Nat) (x : String), ∀ t ∈ st.targetsVia holds n x, TargetClear A t :=
  targetsVia_all c (fun _ _ h => h) holds

theorem targetsOf_clear {st : State σ} (c : Clear A st) {n : Nat} {x : String} :
    ∀ t ∈ st.targetsOf n x, A t.root :=
  fun t ht => (targetsVia_clear c (fun _ => true) n x t ht).1

/-! ## The acts -/

theorem stores_applyRow (st : State σ) (name r : String) (args : List String) (ty : σ.Ty) :
    Stores P st (st.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  split
  · exact stores_alias _ _ _
  · exact (stores_plainValue _ _ _ _).trans (stores_foldl _ _ fun s a _ => stores_addFact _ _ _ _ _ _)

theorem stores_addSame (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) (h : targetsIn (.val sv) = []) :
    Stores P st (st.addSame name sv ty) := by
  unfold State.addSame
  split
  · exact (stores_alias _ _ _).trans (stores_typeFacts _ _ _ _)
  · exact stores_plainValue _ _ _ _ h

theorem stores_measureOf (st : State σ) (name x m : String) : Stores P st (st.measureOf name x m) := by
  unfold State.measureOf
  dsimp only
  split
  · exact (stores_addSame _ _ _ _ (by rfl)).trans (stores_foldl _ _ fun s a _ => stores_addFact _ _ _ _ _ _)
  · exact .refl st

theorem stores_readPlace (st : State σ) (name root : String) (path : SPath) :
    Stores P st (st.readPlace name root path) := by
  unfold State.readPlace
  split
  · exact stores_readInto _ _ _ _
  · split
    · exact stores_plainValue _ _ _ _
    · exact .refl st

theorem stores_readMeasured (st : State σ) (name root : String) (path : SPath) (m : String) :
    Stores P st (st.readMeasured name root path m) := by
  unfold State.readMeasured
  split
  · exact stores_readPlace _ _ _ _
  · split
    · exact .refl st
    · split
      · exact .refl st
      · dsimp only
        split
        · exact stores_alias _ _ _
        · refine stores_plain _ _ _ _ ?_
          split <;> rfl

theorem stores_readThrough (st : State σ) (name ref : String) (path : SPath) :
    Stores P st (st.readThrough name ref path) := by
  unfold State.readThrough
  split
  · dsimp only [Id.run, pure, bind]
    repeat' split
    all_goals first
      | exact stores_readVer _ _ _ _
      | exact (stores_alias _ _ _).trans (stores_typeFacts _ _ _ _)
      | exact stores_plainValue _ _ _ _
  · exact .refl st

theorem refReadValue_plain (selection : RefSelection) (reads : List RefRead) :
    targetsIn (.val (State.refReadValue selection reads)) = [] := by
  unfold State.refReadValue
  split
  · split <;> rfl
  · rfl

theorem stores_readMeasuredThrough (st : State σ) (name ref : String) (path : SPath) (m : String) :
    Stores P st (st.readMeasuredThrough name ref path m) := by
  unfold State.readMeasuredThrough
  split
  · exact stores_readThrough _ _ _ _
  · split
    · exact .refl st
    · split
      · exact stores_alias _ _ _
      · exact stores_plain _ _ _ _ (refReadValue_plain _ _)

theorem stores_constRead (st : State σ) (name c : String) : Stores P st (st.constRead name c) := by
  have root : Stores P st (st.constRoot c) := by
    unfold State.constRoot
    dsimp only
    split
    · exact (stores_plain _ _ _ _).trans (stores_setRoot _ _ _)
    · exact .refl st
  unfold State.constRead
  dsimp only
  split
  · exact root.trans ((stores_readInto _ _ _ _).trans
      ((stores_addFact _ _ _ _ _ _).trans (stores_addFact _ _ _ _ _ _)))
  · exact root.trans (stores_readInto _ _ _ _)

theorem one_target {t u : RefTarget} (mem : u ∈ targetsIn (.val (.ref [t])))
    (h : P t) : P u := by
  have mem : u ∈ [t] := mem
  cases List.mem_singleton.1 mem
  exact h

theorem stores_formRef (st : State σ) (name root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term)
    (h : ∀ t : RefTarget, t.root = root → t.capture = .plain → P t) :
    Stores P st (st.formRef name root path ty extent) := by
  have one : ∀ {t u : RefTarget}, u ∈ targetsIn (.val (.ref [t])) → t.root = root → t.capture = .plain → P u := by
    intro t u hu root cap
    obtain rfl : u = t := List.mem_singleton.1 hu
    exact h _ root cap
  unfold State.formRef
  split
  · dsimp only
    split
    · exact (stores_value _ _ _ _ fun u hu => by exact one hu rfl rfl).trans ((stores_readPlace _ _ _ _).trans
        ((stores_measureRead _ _ _ _).trans (stores_addFact _ _ _ _ _ _)))
    · exact stores_value _ _ _ _ fun u hu => by exact one hu rfl rfl
  · exact .refl st

theorem stores_formRange (st : State σ) (name length root : String) (path : SPath) (ty : σ.Ty) (selector : Capture)
    (extent : Term) (h : ∀ t : RefTarget, t.root = root → t.capture = selector.canonical st.canon → t.choice = none → P t) :
    Stores P st (st.formRange name length root path ty selector extent) := by
  unfold State.formRange
  split
  · exact .refl st
  · dsimp only
    refine (stores_value _ _ _ _ fun u hu => ?_).trans
      ((stores_plainValue _ _ _ _).trans (stores_addFact _ _ _ _ _ _))
    obtain rfl : u = _ := List.mem_singleton.1 hu
    exact h _ rfl rfl rfl

/-- Formation checks every input, including alternatives that the current
valuation does not select. The canonical projection keeps each root in order. -/
structure KeepsRoots (ts : List RefTarget) (project : RefTarget → Option RefTarget) : Prop where
  total : ∀ t ∈ ts, ∃ u, project t = some u ∧ u.root = t.root
  nonempty : ts.filterMap project ≠ []
  roots : (ts.filterMap project).map (·.root) = ts.map (·.root)

private theorem roots_of_total {ts : List RefTarget} {project : RefTarget → Option RefTarget}
    (present : (!ts.isEmpty) = true)
    (total : ∀ t ∈ ts, ∃ u, project t = some u ∧ u.root = t.root) : KeepsRoots ts project := by
  have roots : (ts.filterMap project).map (·.root) = ts.map (·.root) := by
    clear present
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨u, eq, root⟩ := total t List.mem_cons_self
      have tail := ih fun x hx => total x (List.mem_cons_of_mem _ hx)
      simp only [List.filterMap_cons, eq, List.map_cons, root, tail]
  refine ⟨total, fun empty => ?_, roots⟩
  rw [empty] at roots
  cases ts with
  | nil => cases present
  | cons => cases roots

theorem slice_roots {st : State σ} {name len ref lo hi : String} {mode : RangeMode} {ty : σ.Ty} {e : Term}
    (formed : (Act.slice name len ref mode lo hi ty e).formedIn st = true) :
    KeepsRoots (st.targetsOf st.nodes.length ref)
      (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi)) := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  refine roots_of_total formed.1.1.2 ?_
  intro t mem
  obtain ⟨ver, eq⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed.2 t mem)).2
  unfold State.sliceTarget
  rw [eq]
  exact ⟨_, rfl, rfl⟩

theorem entries_roots {st : State σ} {name len map set : String} {ty : σ.Ty} {e : Term}
    (formed : (Act.entries name len map set ty e).formedIn st = true) :
    KeepsRoots (st.targetsOf st.nodes.length map) (st.entriesTarget (st.canon map) (st.canon set)) := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  refine roots_of_total formed.1.1.1.2 ?_
  intro t mem
  have valid := List.all_eq_true.1 formed.2 t mem
  obtain ⟨ver, eq⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 valid).2
  unfold State.entriesTarget
  rw [eq]
  exact ⟨_, rfl, rfl⟩

theorem part_roots {st : State σ} {name ref : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.refPart name ref path ty).formedIn st = true) :
    KeepsRoots (st.targetsOf st.nodes.length ref)
      (st.partTarget (st.canon ref) (path.canonical st.canon)) := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  refine roots_of_total formed.1.1.2 ?_
  intro t mem
  have valid := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed.2 t mem)).2
  unfold State.partTarget at valid ⊢
  cases eq : st.rootVer t.root with
  | none => rw [eq] at valid; cases valid
  | some ver =>
    refine ⟨_, rfl, ?_⟩
    cases t.capture <;> rfl

theorem stores_slice (st : State σ) (name length ref : String) (mode : RangeMode) (lo hi : String)
    (ty : σ.Ty) (extent : Term) (h : ∀ t ∈ st.targetsOf st.nodes.length ref, ∀ u,
      st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi) t = some u → P u) :
    Stores P st (st.slice name length ref mode lo hi ty extent) := by
  unfold State.slice
  dsimp only
  refine (stores_value _ _ _ _ fun u hu => ?_).trans
    ((stores_plainValue _ _ _ _).trans (stores_addFact _ _ _ _ _ _))
  obtain ⟨t, ht, hu⟩ := List.mem_filterMap.1 hu
  exact h t ht u hu

theorem stores_entries (st : State σ) (name length map set : String) (ty : σ.Ty) (extent : Term)
    (h : ∀ t ∈ st.targetsOf st.nodes.length map, ∀ u, st.entriesTarget (st.canon map) (st.canon set) t = some u → P u) :
    Stores P st (st.selectEntries name length map set ty extent) := by
  unfold State.selectEntries
  dsimp only
  refine (stores_value _ _ _ _ fun u hu => ?_).trans
    ((stores_plainValue _ _ _ _).trans (stores_addFact _ _ _ _ _ _))
  obtain ⟨t, ht, hu⟩ := List.mem_filterMap.1 hu
  exact h t ht u hu

theorem stores_refPart (st : State σ) (name ref : String) (path : SPath) (ty : σ.Ty)
    (h : ∀ t ∈ st.targetsOf st.nodes.length ref, ∀ u,
      st.partTarget (st.canon ref) (path.canonical st.canon) t = some u → P u) :
    Stores P st (st.refPart name ref path ty) := by
  unfold State.refPart
  dsimp only
  refine stores_value _ _ _ _ fun u hu => ?_
  obtain ⟨t, ht, hu⟩ := List.mem_filterMap.1 hu
  exact h t ht u hu

theorem stores_declare (st : State σ) (x root v ver : String) : Stores P st (st.declare x root v ver) := by
  unfold State.declare
  dsimp only
  split
  · exact stores_placed st ver (.ver (.value (st.canon v))) _ rfl rfl
  · exact .refl st

theorem stores_write (st : State σ) (root : String) (place : SPath) (w : WriteKind) (ver : String) :
    Stores P st (st.write root place w ver) := by
  unfold State.write
  split
  · split
    · exact (stores_plain _ _ _ _).trans (stores_setRoot _ _ _)
    · exact .refl st
  · exact .refl st

theorem stores_writeThrough (st : State σ) (ref : String) (targets : List RefTarget) (place : SPath) (w : WriteKind)
    (ver : String) (region : State.ThroughSource) :
    Stores P st (st.writeThrough ref targets place w ver region) := by
  unfold State.writeThrough
  refine stores_foldl _ _ fun s a _ => ?_
  obtain ⟨t, i⟩ := a
  dsimp only
  split
  · split
    · exact (stores_plain _ _ _ _).trans ((stores_plain _ _ _ _).trans (stores_setRoot _ _ _))
    · exact .refl s
  · exact .refl s

theorem stores_arm (st : State σ) (s : String) (arms : List ArmPattern) (k : Nat) (site : String) :
    Stores P st (st.arm s arms k site) := by
  unfold State.arm
  dsimp only
  split
  · exact stores_addFact _ _ _ _ _ _
  · exact stores_addFact _ _ _ _ _ _
  · refine stores_foldl _ _ fun s a _ => ?_
    obtain ⟨p, i⟩ := a
    dsimp only
    split
    · exact stores_addFact _ _ _ _ _ _
    · exact stores_addFact _ _ _ _ _ _
    · exact .refl s
  · exact .refl st

theorem stores_atomic (st : State σ) (root ver : String) (ty : σ.Ty) (site : String) :
    Stores P st (st.atomicEntry root ver ty site) := by
  have placed : Stores P st { (st.addNode ver (.ver .base) ty).setRoot root ver with
      known := ((st.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) } :=
    stores_placed st ver (.ver .base) ty rfl rfl
  unfold State.atomicEntry
  dsimp only
  refine placed.trans ((stores_readInto _ _ _ _).trans (stores_foldl _ _ fun s a _ => ?_))
  obtain ⟨c, i⟩ := a
  dsimp only
  split
  · exact stores_addRead _ _ _ _ _ _
  · exact .refl s

theorem stores_binder (st : State σ) (x upper : String) (inside : Bool) (site : String) :
    Stores P st (st.binderEdge x upper inside site) := by
  unfold State.binderEdge
  have read := stores_valuesFor (P := P) st [x, upper] (fun _ => none) (some [])
  generalize st.valuesFor [x, upper] (fun _ => none) (some []) = r at read ⊢
  obtain ⟨T, m⟩ := r
  dsimp only
  split
  · exact read.trans (stores_addFact _ _ _ _ _ _)
  · exact read

/-- The root an act forms a reference to is one `A` allows. -/
def FormsIn (A : String → Prop) : Act σ → Prop
  | .form _ root .. => A root
  | .formRange _ _ root _ _ sel _ => A root ∧ CaptureClear A sel
  | _ => True

/-- Whether an act gives a reference value of its own targets. -/
def Forming : Act σ → Prop
  | .form .. | .formRange .. | .refPart .. | .slice .. | .entries .. => True
  | _ => False

/-- An act that forms no reference stores no target. -/
theorem stores_other {st : State σ} (act : Act σ) (h : ¬ Forming act) : Stores P st (st.perform act) := by
  cases act with
  | form => exact absurd trivial h
  | formRange => exact absurd trivial h
  | refPart => exact absurd trivial h
  | slice => exact absurd trivial h
  | entries => exact absurd trivial h
  | lit name w ty => exact stores_plainValue _ _ _ _
  | read name root path => exact stores_readPlace _ _ _ _
  | readThrough name ref path => exact stores_readThrough _ _ _ _
  | row name r args ty => exact stores_applyRow _ _ _ _ _
  | construct name tag fields ty => exact stores_plainValue _ _ _ _
  | measureThrough name ref path m => exact (stores_readMeasuredThrough _ _ _ _ _).trans (stores_measureOf _ _ _ _)
  | measureAt name root path m => exact (stores_readMeasured _ _ _ _ _).trans (stores_measureOf _ _ _ _)
  | lengthOf name ref => exact stores_addSame _ _ _ _ (by rfl)
  | constant name k => exact stores_constRead _ _ _
  | own name ty => exact stores_plainValue _ _ _ _
  | declare x root v ver => exact stores_declare _ _ _ _ _
  | write root place w ver => exact stores_write _ _ _ _ _
  | through ref place w ver => exact stores_writeThrough _ _ _ _ _ _ _
  | branch cond truth site => exact stores_addFact _ _ _ _ _ _
  | arm s arms k site => exact stores_arm _ _ _ _ _
  | atomic root ver ty site => exact stores_atomic _ _ _ _ _
  | binder x upper inside site => exact stores_binder _ _ _ _ _
  | leave root => exact stores_same rfl

theorem stores_act {st : State σ} (c : Clear A st) (act : Act σ) (h : FormsIn A act) :
    Stores (TargetClear A) st (st.perform act) := by
  cases act with
  | form name root path ty extent =>
    refine stores_formRef _ _ _ _ _ _ fun t root cap => ⟨by rw [root]; exact h, ?_⟩
    rw [cap]
    exact trivial
  | formRange name len root path ty sel e =>
    have h : A root ∧ CaptureClear A sel := h
    refine stores_formRange _ _ _ _ _ _ _ _ fun t root cap _ => ⟨by rw [root]; exact h.1, ?_⟩
    rw [cap]
    cases sel <;> first | exact trivial | exact h.2
  | refPart name ref path ty =>
    refine stores_refPart _ _ _ _ _ fun t ht u hu => ?_
    unfold State.partTarget at hu
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hu
    have old := targetsOf_clear c t ht
    split
    · exact ⟨old, (targetsVia_clear c (fun _ => true) st.nodes.length ref t ht).2⟩
    · exact ⟨old, trivial⟩
    · exact ⟨old, trivial⟩
  | slice name len ref mode lo hi ty e =>
    refine stores_slice _ _ _ _ _ _ _ _ _ fun t ht u hu => ?_
    unfold State.sliceTarget at hu
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨targetsOf_clear c t ht, trivial⟩
  | entries name len map set ty e =>
    refine stores_entries _ _ _ _ _ _ _ fun t ht u hu => ?_
    unfold State.entriesTarget at hu
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨targetsOf_clear c t ht, trivial⟩
  | _ => exact stores_other _ id

theorem clear_acts : ∀ {acts : List (Act σ)} {st : State σ}, Clear A st → (∀ a ∈ acts, FormsIn A a) →
    Clear A (st.applyAll acts)
  | [], _, c, _ => c
  | a :: acts, _, c, h =>
    clear_acts (acts := acts) ((stores_act c a (h a List.mem_cons_self)).clear c) fun b hb =>
      h b (List.mem_cons_of_mem _ hb)

/-! ## A call's continuation -/

theorem stores_callValued (st : State σ) (info : CallInfo σ) : Stores P st (callValued σ st info) := by
  have written : Stores P st (callWritten σ st info) := by
    unfold callWritten
    dsimp only
    refine stores_foldl _ _ fun s a _ => ?_
    obtain ⟨⟨r, row⟩, i⟩ := a
    exact stores_writeThrough _ _ _ _ _ _ _
  unfold callValued
  split
  · dsimp only
    refine written.trans (stores_foldl _ _ fun s x _ => ?_)
    unfold storedStep
    split
    · split
      · exact (stores_plain _ _ _ _).trans (stores_setRoot _ _ _)
      · exact .refl s
    · exact .refl s
  · exact written

theorem callResult_plain (st : State σ) (info : CallInfo σ) : targetsIn (.val (callResult σ st info)) = [] := by
  unfold callResult
  split <;> rfl

theorem stores_callReadMap (st : State σ) (info : CallInfo σ) : Stores P st (callReadMap σ st info).1 := by
  unfold callReadMap
  dsimp only
  refine (stores_callValued st info).trans ((stores_plainValue _ info.result (callResult σ st info)
    info.resultTy (callResult_plain _ _)).trans (stores_folded (fun acc a => ?_) info.refs (_, _)))
  obtain ⟨s, m⟩ := acc
  obtain ⟨p, r⟩ := a
  dsimp only
  split
  · exact .refl s
  · split
    · exact stores_mapSelections _ _ _ _ _ _ _ _
    · exact stores_mapAlternatives _ _ _ _ _

theorem stores_addPost (st : State σ) (bs : List ContractMeasures.Binding) (id : String) (s : Stated)
    (m : ReadMap) (route : Option (String × String)) :
    Stores P st (ContractMeasures.addPost st bs id s m route) := by
  unfold ContractMeasures.addPost
  split
  · exact stores_addRead _ _ _ _ _ _
  · exact .refl st

theorem stores_posts (st before batch : State σ) (info : CallInfo σ) (m : ReadMap) (bs : List ContractMeasures.Binding) :
    Stores P st (ContractMeasures.posts st before batch info m bs) := by
  unfold ContractMeasures.posts
  dsimp only
  refine Stores.trans (stores_foldl _ _ fun s a _ => ?_) (stores_foldl _ _ fun s a _ => ?_)
  · obtain ⟨e, k⟩ := a
    dsimp only
    unfold ContractMeasures.addEnsured
    split
    · apply stores_same
      unfold State.publishFact State.addFact
      split <;> rfl
    · exact stores_addPost _ _ _ _ _ _
  · obtain ⟨c, k⟩ := a
    exact stores_addPost _ _ _ _ _ _

/-- The private operands of a returned measure are no references. -/
theorem stores_prepare (st : State σ) (m : ReadMap) (versions : String → Option String) (uses : List ReadUse) :
    Stores P st (ContractMeasures.prepare st m versions uses).1 := by
  refine Extend.prepare_rel (R := Stores P) Stores.refl Stores.trans (fun s hint kind ty own => ?_) st m versions uses
  have plain : targetsIn kind = [] := by
    cases own with
    | selected selection reads => exact refReadValue_plain selection reads
    | snapshot | part | checked => rfl
  unfold State.privateNode
  split
  · exact .refl s
  · exact stores_plain _ _ _ _ plain

theorem stores_call (st : State σ) (info : CallInfo σ) : Stores P st (callContinuation σ st info) :=
  (stores_callReadMap st info).trans ((stores_prepare (callReadMap σ st info).1 (callReadMap σ st info).2 st.rootVer
    (info.returnClauses.flatMap fun p => p.1.readUses)).trans (stores_posts _ st (callReadMap σ st info).1 info (callReadMap σ st info).2 _))

/-! ## A loop's header -/

theorem stores_headerBases (st : State σ) (h : HeaderInfo) : Stores P st (headerBases st h) := by
  unfold headerBases
  dsimp only
  refine Stores.trans (stores_foldl h.overlayRoots st fun s r _ => ?_)
    (stores_foldl h.indices _ fun s key _ => stores_plain _ _ _ _)
  split
  · split
    · exact (stores_plain _ _ _ _).trans (stores_setRoot _ _ _)
    · exact .refl s
  · exact .refl s

theorem stores_header_of (derives : State σ → Obligation → Bool) (st : State σ) (h : HeaderInfo)
    (summed : ∀ x ∈ h.summaries, ∀ l ∈ x.2, P (h.target (headerBases st h) x.1 l)) : Stores P st (header σ derives st h) := by
  have summaries : Stores P st (headerSummaries st h) := by
    unfold headerSummaries
    dsimp only
    refine (stores_headerBases st h).trans (stores_foldl h.summaries _ fun s a mem => ?_)
    obtain ⟨r, ts⟩ := a
    dsimp only
    split
    · refine (stores_foldl _ _ fun s key _ => stores_plain _ _ _ _).trans
        ((stores_value _ _ _ _ fun u hu => ?_).trans ((stores_plain _ _ _ _).trans (stores_setRoot _ _ _)))
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
      exact summed _ mem l hl
    · exact .refl s
  have values : Stores P st (headerValues σ derives st h) := by
    unfold headerValues
    dsimp only
    refine summaries.trans ?_
    split
    · next b _ =>
      have read := stores_valuesFor (P := P) (headerSummaries st h) [b.lower, b.upper] (fun _ => none) (some [])
      split
      · split
        · next ty _ =>
          have valued := read.trans (stores_plainValue _ b.value .own ty)
          have placed := (valued.trans (stores_plain _ b.ver (.ver (.value b.value)) ty)).trans
            (stores_setRoot _ b.root b.ver)
          have named := fun names => placed.trans (stores_names _ names)
          split
          · exact ((named _).trans (stores_addFact _ _ _ _ _ _)).trans (stores_addFact _ _ _ _ _ _)
          · exact (named _).trans (stores_addFact _ _ _ _ _ _)
        · exact read
      · exact read
    · exact .refl _
  unfold header
  dsimp only
  refine values.trans ?_
  split
  · refine (stores_valuesFor _ _ (fun _ => none) _).trans (stores_foldl _ _ fun s a _ => ?_)
    obtain ⟨c, i⟩ := a
    exact stores_addMapped _ _ _ _ _ _
  · exact .refl _

theorem stores_summaries (derives : State σ → Obligation → Bool) (st : State σ) (h : HeaderInfo)
    (summed : ∀ x ∈ h.summaries, ∀ l ∈ x.2, ∀ t : RefTarget, t.root = l.root →
      t.capture = .plain ∨ t.capture = .saved l → P t) : Stores P st (header σ derives st h) := by
  refine stores_header_of derives st h fun x mem l hl => summed x mem l hl _ rfl ?_
  change (if l.plain then Capture.plain else .saved l) = .plain ∨
    (if l.plain then Capture.plain else .saved l) = .saved l
  split
  · exact .inl rfl
  · exact .inr rfl

theorem stores_header (derives : State σ → Obligation → Bool) (st : State σ) (h : HeaderInfo)
    (summed : ∀ x ∈ h.summaries, ∀ l ∈ x.2, A l.root) : Stores (TargetClear A) st (header σ derives st h) :=
  stores_summaries derives st h fun x hx l hl t root cap => by
    refine ⟨by rw [root]; exact summed x hx l hl, ?_⟩
    rcases cap with cap | cap <;> rw [cap]
    · exact trivial
    · exact summed x hx l hl

/-! ## A join -/

theorem stores_joinVersions (j : String) (inputs : List (State σ)) :
    ∀ (joined : List (String × String)) (st : State σ), Stores P st (joinVersions j inputs joined st)
  | [], st => .refl st
  | rv :: rest, st => by
    refine Stores.trans (b := joinVersion j inputs st rv) ?_ (stores_joinVersions j inputs rest _)
    unfold joinVersion
    split
    · exact (stores_plain _ _ _ _).trans (stores_setRoot _ _ _)
    · exact .refl st

theorem stores_joinPlaces (j : String) (fork : State σ) (remaining : List (Nat × State σ))
    (joined : List (String × String)) (st : State σ) : Stores P st (joinPlaces j fork remaining joined st).1 := by
  have binding : ∀ (acc : JoinPlaced σ) (r : String) (ty : σ.Ty),
      Stores P acc.1 (bindingPlace j fork remaining acc r ty).1 := by
    intro acc r ty
    unfold bindingPlace
    dsimp only
    split
    · split
      · exact stores_readInto _ _ _ _
      · exact .refl _
    · exact .refl _
  have length : ∀ (acc : JoinPlaced σ) (r : String), Stores P acc.1 (lengthPlace j fork remaining r acc).1 := by
    intro acc r
    unfold lengthPlace
    dsimp only
    split
    · split
      · exact (stores_readInto _ _ _ _).trans (stores_plainValue _ _ _ _)
      · exact .refl _
    · exact .refl _
  have measure : ∀ (r : String) (acc : JoinPlaced σ) (pm : SPath × String),
      Stores P acc.1 (measurePlace j fork remaining r acc pm).1 := by
    intro r acc pm
    unfold measurePlace
    dsimp only
    split
    · exact (stores_readInto _ _ _ _).trans (stores_measureRead _ _ _ _ false)
    · exact .refl _
  unfold joinPlaces
  refine stores_folded (fun acc rv => ?_) joined (st, _, _)
  unfold joinPlace
  split
  · next ty _ => exact (binding acc rv.1 ty).trans ((length _ rv.1).trans (stores_folded (measure rv.1) _ _))
  · exact .refl _

theorem stores_verParts (fork : State σ) (remaining : List (Nat × State σ)) (st : State σ) (ver : JoinedVer σ) :
    Stores P st (verParts σ fork remaining st ver) := by
  unfold verParts
  split
  · exact .refl st
  · refine Stores.trans (stores_folded (fun acc k => ?_) _ (st, []))
      (stores_foldl _ _ fun s b _ => stores_addRead _ _ _ _ _ _)
    unfold placePart
    dsimp only
    repeat' split
    all_goals first
      | exact .refl _
      | exact stores_plain _ _ _ _

/-- A join stores no target its inputs' nodes do not. -/
theorem stores_join (j : String) {fork : State σ} {inputs : List (State σ)} (some_ : inputs ≠ []) :
    ∃ s, Stores P (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) s) (join σ j fork inputs) := by
  obtain ⟨k, s, live, stages⟩ := JoinStages.join_stages (j := j) (fork := fork) some_
  refine ⟨s, Stores.trans (b := joinWhole σ j fork inputs) ?_ (stores_foldl _ _ fun s v _ => stores_verParts fork _ s v)⟩
  have placed : Stores P (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) s)
      (JoinStages.placesOf j fork inputs s).1 :=
    (stores_joinVersions j inputs _ _).trans (stores_joinPlaces j fork _ _ _)
  rw [stages]
  split
  · exact placed
  · exact placed.trans (stores_same (JoinStages.joinBounds_nodes _ _ _ _ _ _))

/-- A join's references are its inputs'. -/
theorem clear_join (j : String) {fork : State σ} {inputs : List (State σ)} (first : AllTargets P fork)
    (each : ∀ s ∈ inputs, AllTargets P s) : AllTargets P (join σ j fork inputs) := by
  by_cases none_ : inputs = []
  · subst none_
    exact (stores_foldl _ _ fun s v _ => stores_verParts fork _ s v).clear first
  · obtain ⟨s, stores⟩ := stores_join (P := P) j (fork := fork) none_
    refine stores.clear fun n hn => ?_
    rcases JoinStages.mem_unionNodes hn with h | ⟨t, ht, h⟩
    · exact first n h
    · exact each t ht n h

/-! ## A function's entry -/

theorem stores_paramTargets (sig : EntrySig σ) (own : ∀ p ∈ sig.params, p.2.2 = true → P (paramTarget σ sig p.1)) :
    Stores P {} (stateAtEntry σ sig) := by
  have roots : Stores P {} (entryRoots σ sig) := by
    unfold entryRoots
    refine stores_foldl sig.params {} fun s p mem => ?_
    obtain ⟨x, ty, isRef⟩ := p
    dsimp only
    split
    · next ref =>
      split
      · next rty _ =>
        refine Stores.trans (stores_placed s (entryVerName (referentName x)) (.ver .base) rty rfl
          (T := State.setRoot _ (referentName x) (entryVerName (referentName x))) rfl) (Stores.trans
            (stores_value _ _ _ _ fun u hu => ?_)
            (stores_placed _ (entryVerName x) (.ver (.value ("&" ++ x))) ty rfl rfl))
        exact one_target hu (own _ mem ref)
      · exact .refl s
    · exact stores_placed s (entryVerName x) (.ver .base) ty rfl rfl
  unfold stateAtEntry
  dsimp only
  refine roots.trans ?_
  refine (stores_valuesFor _ _ _ _).trans (Stores.trans (stores_foldl _ _ fun s a _ => ?_)
    (stores_foldl _ _ fun s a _ => ?_))
  · obtain ⟨c, i⟩ := a
    exact stores_addMapped _ _ _ _ _ _
  · obtain ⟨c, i⟩ := a
    exact stores_addMapped _ _ _ _ _ _

theorem all_entry (sig : EntrySig σ) (own : ∀ p ∈ sig.params, p.2.2 = true → P (paramTarget σ sig p.1)) :
    AllTargets P (stateAtEntry σ sig) :=
  (stores_paramTargets sig own).clear fun _ h => by cases h

theorem stores_entry (sig : EntrySig σ) (own : ∀ p ∈ sig.params, p.2.2 = true → ∀ t : RefTarget,
      t.root = referentName p.1 → (t.capture = .plain ∨ ∃ m, t.capture = .formal m) → P t) :
    Stores P {} (stateAtEntry σ sig) := by
  refine stores_paramTargets sig fun p mem ref => own p mem ref _ rfl ?_
  change ((formalReads σ sig p.1).mode.map Capture.formal).getD .plain = .plain ∨
    ∃ m, ((formalReads σ sig p.1).mode.map Capture.formal).getD .plain = .formal m
  cases (formalReads σ sig p.1).mode with
  | none => exact .inl rfl
  | some m => exact .inr ⟨m, rfl⟩

theorem clear_entry (sig : EntrySig σ) (own : ∀ p ∈ sig.params, p.2.2 = true → A (referentName p.1)) :
    Clear A (stateAtEntry σ sig) :=
  (stores_entry sig fun p hp ref t root cap => by
    refine ⟨by rw [root]; exact own p hp ref, ?_⟩
    rcases cap with cap | ⟨m, cap⟩ <;> rw [cap] <;> exact trivial).clear fun _ h => by cases h

end Kernel.DescribeProof.KnownReferents
