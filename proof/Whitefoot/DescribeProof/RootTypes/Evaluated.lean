module

public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.RootTypes.Written
public import Whitefoot.DescribeProof.RootTypes.Values
public import Whitefoot.StateProof.ReadKey
public import Whitefoot.DescribeProof.RootTypes.Code

/-!
# The value of an evaluation has the type the source gives it (#2031)

`exprActs` gives an expression's value a name. In a state whose roots have the
types of the bindings (`Rooted`), the acts leave that name a value of the type
the reading gives the expression (`expr_value`), and so do those of an atom
(`atom_value`). What this asks of the reading is one equation for each atom
whose type its act does not state (`AtomTyped`, `PlaceTyped`, `ExprTyped`):
a literal's, a truth row's, an exchange's, a measure's and a place's. The
source's equations give them (`RootTypes/Typed.lean`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs
open _root_.Kernel.DescribeProof.Formed (Rootless rooting place_rootless atom_rootless rootless_append)

variable {σ : StateSetting}

/-! ## A run is read below an offset -/

/-- What the fold over a list gives a name that each step gives at most its own
element's: the element's step gave it. -/
theorem fold_lookup {O J : Type} {F : SNode σ → List (String × O) × J → List (String × O) × J}
    (named : ∀ m acc, (F m acc).1 = acc.1 ∨ ∃ o, (F m acc).1 = (m.name, o) :: acc.1) {n : SNode σ} {o : O} :
    ∀ (l : List (SNode σ)), noRepeat (l.map (·.name)) = true → n ∈ l → ∀ acc,
      (l.foldr F acc).1.lookup n.name = some o → ∃ acc', (F n acc').1.lookup n.name = some o
  | [], _, mem, _, _ => by cases mem
  | m :: l, once, mem, acc, h => by
    rw [List.foldr_cons] at h
    obtain ⟨apart, once⟩ := noRepeat_cons once
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨_, h⟩
    · have hne : (n.name == m.name) = false := by
        simpa using fun e : n.name = m.name => apart (List.mem_map.2 ⟨n, mem, e⟩)
      refine fold_lookup named l once mem acc ?_
      rcases named m (l.foldr F acc) with e | ⟨o', e⟩
      · rwa [e] at h
      · rw [e, List.lookup_cons, hne] at h
        exact h

/-- Each target a reference value of its own is read through is one of its
node's, under more conditions. -/
theorem readTargets_own {st : State σ} (w : WF st) {x : String} {ts : List RefTarget} {ty : σ.Ty}
    (node : st.node? x = some ⟨x, .val (.ref ts), ty⟩) (ne : ts ≠ []) {sel : RefSelection}
    {targets : List (String × RefTarget)} (h : st.readTargets x = some (sel, targets)) :
    ∀ p ∈ targets, ∃ t ∈ ts, p.2.capture = t.capture := by
  have mem := (node?_mem node).1
  unfold State.readTargets at h
  rw [w.canon (has_of_mem mem)] at h
  obtain ⟨selected, hs, h1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨acc, e⟩ := fold_lookup (n := ⟨x, .val (.ref ts), ty⟩) (fun m acc => by
    obtain ⟨memo, joins⟩ := acc
    dsimp only
    repeat' split
    all_goals first
      | exact .inl rfl
      | exact .inr ⟨_, rfl⟩) st.nodes w.nodup mem _ hs
  cases ts with
  | nil => exact absurd rfl ne
  | cons t0 ts =>
    simp [State.targetInputs] at e
    subst e
    have h2 := (Prod.mk.inj (Option.some.inj h1)).2
    intro p hp
    rw [← h2] at hp
    obtain ⟨⟨name, cond⟩, hc, hm⟩ := List.mem_flatMap.1 (List.mem_filter.1 hp).1
    cases List.mem_singleton.1 hc
    dsimp only at hm
    rw [node] at hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
    exact ⟨t, ht, rfl⟩

theorem mapM_each {α β : Type} {f : α → Option β} : ∀ (l : List α) {r : List β}, l.mapM f = some r →
    ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, _, ha => by cases ha
  | c :: l, r, h, a, ha => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rs, hr, _⟩ := Option.bind_eq_some_iff.1 h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, hb⟩
    · exact mapM_each l hr a ha

/-- A run of elements is read along a path that begins with an offset. -/
theorem run_offset {st : State σ} (w : WF st) {x : String} {ts : List RefTarget} {ty : σ.Ty}
    (node : st.node? x = some ⟨x, .val (.ref ts), ty⟩) (ne : ts ≠ []) (runs : ∀ t ∈ ts, t.capture.isRun = true)
    {path : SPath} {m : Option String} {r : σ.Ty × RefSelection × List RefRead} (h : st.refReads x path m = some r) :
    State.startsAtOffset path = true := by
  unfold State.refReads at h
  obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨sel, targets⟩, ht, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨_, some_, h3⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨rs, hrs, _⟩ := Option.bind_eq_some_iff.1 h3
  have some_ := of_guard_some some_
  cases targets with
  | nil => cases some_
  | cons p targets =>
    obtain ⟨t, ht, same⟩ := readTargets_own w node ne ht p List.mem_cons_self
    have run : p.2.capture.isRun = true := by rw [same]; exact runs t ht
    obtain ⟨b, hb⟩ := mapM_each _ hrs p List.mem_cons_self
    obtain ⟨origin, target⟩ := p
    dsimp only at hb run
    unfold State.refReadAt State.refReadVersion at hb
    obtain ⟨version, _, e2⟩ := Option.bind_eq_some_iff.1 hb
    split at e2
    · next plain =>
      cases hc : target.capture with
      | plain =>
        rw [hc] at run
        cases run
      | _ =>
        rw [hc] at plain
        cases plain
    · obtain ⟨_, g, _⟩ := Option.bind_eq_some_iff.1 e2
      have g := of_guard_some g
      rw [run] at g
      simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or] at g
      have g := g.1.1.1
      cases path with
      | nil => exact g
      | cons s path => cases s <;> first | rfl | exact g

/-! ## Acts one after another -/

theorem formed_append {st : State σ} {xs ys : List (Act σ)} (h : st.actsFormed (xs ++ ys) = true) :
    st.actsFormed xs = true ∧ (st.applyAll xs).actsFormed ys = true := by
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at h
  exact h

theorem formed_one {st : State σ} {act : Act σ} (h : st.actsFormed [act] = true) : act.formedIn st = true := by
  have h' : (act.formedIn st && true) = true := h
  rwa [Bool.and_true] at h'

/-- A list that ends in an act: the act is formed in the state the ones before
leave, and the state after the list is the one it leaves. -/
theorem last_formed (hl : StateLaws σ) {st : State σ} (w : WF st) {acts : List (Act σ)} {act : Act σ}
    (h : st.actsFormed (acts ++ [act]) = true) :
    WF (st.applyAll acts) ∧ act.formedIn (st.applyAll acts) = true ∧
      st.applyAll (acts ++ [act]) = (st.applyAll acts).perform act := by
  obtain ⟨h1, h2⟩ := formed_append h
  exact ⟨applyAll_wf hl w h1, formed_one h2, applyAll_append st acts [act]⟩

/-- No act of an evaluation gives a root a type it had not. -/
theorem rootTyOf_back (hl : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, WF st → st.actsFormed acts = true →
    Rootless acts → ∀ {r : String} {ty : σ.Ty}, (st.applyAll acts).rootTyOf r = some ty → st.rootTyOf r = some ty
  | [], _, _, _, _, _, _, h => h
  | act :: acts, st, w, hf, still, r, ty, h => by
    have hf' : (act.formedIn st && (st.perform act).actsFormed acts) = true := hf
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hf'
    have back := rootTyOf_back hl (perform_wf hl w h1) h2 (fun a ha => still a (List.mem_cons_of_mem _ ha))
      (acts := acts) (r := r) (ty := ty) h
    rcases rootTyOf_perform hl w h1 back with h' | h'
    · exact h'
    · have none' := still act List.mem_cons_self
      cases act <;> first | exact False.elim h' | cases none'

/-! ## What the reading says -/

/-- The roots of a state have the types of the names in scope, `B` giving each
name's, and the root of a reference's referent the type it refers to. -/
def Rooted (rd : ActReads σ) (B : String → Option σ.Ty) (st : State σ) : Prop :=
  ∀ x r, rd.names.lookup x = some r → (∀ ty, st.rootTyOf r = some ty → B x = some ty) ∧
    ∀ u, rd.referent r = some u → ∀ ty, st.rootTyOf u = some ty → (B x).bind σ.referent = some ty

theorem Rooted.along (hl : StateLaws σ) {rd : ActReads σ} {B : String → Option σ.Ty} {st : State σ} (w : WF st)
    {acts : List (Act σ)} (hf : st.actsFormed acts = true) (still : Rootless acts) (h : Rooted rd B st) :
    Rooted rd B (st.applyAll acts) := fun x r hx =>
  ⟨fun ty ht => (h x r hx).1 ty (rootTyOf_back hl w hf still ht),
    fun u hu ty ht => (h x r hx).2 u hu ty (rootTyOf_back hl w hf still ht)⟩

/-- The initial ordinary path and the cut that leads from its first
range to the borrow used for the final steps. -/
def RunStart (pr : String) (x : Tok) (above : List Tree) (s : Tree) (rest : List Tree) : Prop :=
  ∃ front first more rb held path,
    above ++ s :: rest = front ++ first :: more ∧
    (∀ a ∈ front, hasNode a.kids "range_tail" = false) ∧ hasNode first.kids "range_tail" = true ∧
    Below front held path ∧
    runBorrow? (.node pr (.node "pbase" [.leaf x] :: (front ++ [first]))) = some rb ∧
    runSuffix? (.node pr (.node "pbase" [.leaf x] :: (front ++ [first]))) more =
      some (.node pr (.node "pbase" [.leaf x] :: (above ++ [s])), rest)

/-- A base before a range is either an ordinary path or a selection of
an element of an earlier run followed by ordinary steps. Each earlier
selection has its own cut, used by the type equation of that base. -/
inductive RunPath (pr : String) (x : Tok) : List Tree → Prop where
  | plain {above held path} (no : ∀ a ∈ above, hasNode a.kids "range_tail" = false)
      (reach : Below above held path) : RunPath pr x above
  | part {front first next more run i path}
      (prior : RunPath pr x front)
      (start : RunStart pr x front first (next :: more))
      (range : hasNode first.kids "range_tail" = true)
      (forms : runBorrow? (.node pr (.node "pbase" [.leaf x] :: (front ++ [first]))) = some run)
      (index : StepAs next (.index i)) (steps : StepsAs more path) :
      RunPath pr x (front ++ first :: next :: more)

/-- The type reached from the binding, its referent or the last run. -/
structure PlaceTyped (rd : ActReads σ) (B : String → Option σ.Ty) (p : Tree) (o : Option σ.Ty) : Prop where
  below : ∀ x steps held path t u, p.kids = .node "pbase" [.leaf x] :: steps → Below steps held path →
    startTy (B x.text) held = some t → pathTy σ t path = some u → o = some u
  run : ∀ x above s rest run path' ty t u,
    p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest) →
    RunStart p.prod x above s rest → RunPath p.prod x above → hasNode s.kids "range_tail" = true →
    (rd.names.lookup x.text).isSome = true →
    runBorrow? (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s]))) = some run →
    StepsAs rest path' → State.startsAtOffset path' = true →
    rd.exprTy (borrowOf (.node p.prod (.node "pbase" [.leaf x] :: (above ++ [s])))) = some ty →
    σ.referent ty = some t → pathTy σ t path' = some u → o = some u

/-- The type the reading gives an atom is its act's: a literal's, a measure's
or a place's. A borrow's act states the reading's. -/
structure AtomTyped (rd : ActReads σ) (B : String → Option σ.Ty) (a : Tree) : Prop where
  literal : ∀ t v, a.kids = [.leaf t] → literalValue t = .ok v → rd.exprTy (atomExpr a) = rd.litTy v
  moved : ∀ w p, a.kids = [.leaf w, p] → PlaceTyped rd B p (rd.exprTy (atomExpr a))
  measured : ∀ p, a.kids = [p] → (rd.measure p).isSome = true → rd.exprTy (atomExpr a) = some (σ.int 64 false)
  place : ∀ p, a.kids = [p] → rd.measure p = none → PlaceTyped rd B p (rd.exprTy (atomExpr a))

/-- The same of an expression that enters no function. -/
structure ExprTyped (prm : RowParams) (src : Source) (rd : ActReads σ) (B : String → Option σ.Ty) (e : Tree) :
    Prop where
  expr : e.prod = "expr"
  atom : ∀ ak, e.kids = [.node "atom" ak] → AtomTyped rd B (.node "atom" ak)
  truth : ∀ row rest, e.kids = [.node "truth_apply" (row :: rest)] → rd.exprTy e = some σ.truth
  exchange : ∀ ck, e.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) = .exchange →
    rd.exprTy e = rd.litTy .unit

/-! ## Steps -/

theorem wild_name {s : Tree} {st : SStep} (h : wildStep s = some st) (named : ∀ i, st ≠ .index i) :
    hasNode s.kids "range_tail" = false ∧ selectsMany s = false := by
  unfold wildStep at h
  unfold selectsMany
  split at h
  · next o f hk =>
    rw [hk]
    refine ⟨rfl, ?_⟩
    split at h
    · next ho =>
      show (o.text == "[" && _) = false
      rw [eq_of_beq ho]
      rfl
    · cases h
  · next o v o' f hk =>
    rw [hk]
    refine ⟨rfl, ?_⟩
    split at h
    · next ho =>
      rw [Bool.and_eq_true] at ho
      show (o.text == "[" && _) = false
      rw [eq_of_beq ho.1]
      rfl
    · cases h
  · split at h
    · cases h
      exact absurd rfl (named _)
    · cases h
  · cases h

theorem steps_as {rd : ActReads σ} {name : String} : ∀ (fuel j : Nat) (ss : List Tree) (as : List (Act σ))
    (path : SPath), stepsActs rd name fuel j ss = some (as, path) → StepsAs ss path
  | 0, _, _, _, _, h => by
    unfold stepsActs at h
    cases h
  | fuel + 1, _, [], _, _, h => by
    unfold stepsActs at h
    cases h
    trivial
  | fuel + 1, j, s :: rest, as, path, h => by
    unfold stepsActs at h
    split at h
    · next o a more hk =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨ho, ha⟩, hm⟩ := hc
        split at h
        · cases h
        split at h
        · next as' i bs path' _ hs =>
          cases h
          refine ⟨⟨?_, ?_, ?_, o, a, more, hk, eq_of_beq ha⟩, steps_as fuel _ _ _ _ hs⟩
          · rw [hk]
            unfold hasNode at hm ⊢
            rw [List.any_cons, List.any_cons, hm, eq_of_beq ha]
            rfl
          · unfold selectsMany
            rw [hk]
            dsimp only
            rw [hm, ho]
            simp [bne, ha]
          · cases a with
            | leaf t => cases ha
            | node p ks =>
              unfold wildStep
              rw [hk]
              dsimp only
              rw [ho]
              rfl
        · cases h
      · split at h
        · cases h
        · cases h
        · next st notIndex hw =>
          obtain ⟨⟨as', path'⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
          cases h
          have named : ∀ i, st ≠ .index i := fun i e => notIndex i e
          obtain ⟨h1, h2⟩ := wild_name hw named
          refine ⟨⟨h1, h2, ?_⟩, steps_as fuel _ _ _ _ hs⟩
          cases st with
          | index i => exact absurd rfl (named i)
          | field f => exact hw
          | payload v f => exact hw
    · cases h

/-! ## A run's reference -/

theorem node_formed {st : State σ} {name len : String} (hn : VersionName st name) (hne : name ≠ len) (sv sv' : SVal)
    (ty ty' : σ.Ty) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (((st.addValue name sv ty).addValue len sv' ty').addFact id c s src).node? name = some ⟨name, .val sv, ty⟩ := by
  have h1 : (((st.addValue name sv ty).addValue len sv' ty').addFact id c s src).node? name =
      ((st.addValue name sv ty).addValue len sv' ty').node? name := by
    unfold State.node?
    rw [addFact_nodes]
  rw [h1, addValue_node?_ne _ _ _ _ hne]
  unfold State.node?
  rw [addValue_nodes]
  exact addNode_node?_self st name _ ty hn.new

/-- The state has the reference value `name` to a run, of the type `ty`. -/
def HasRun (st : State σ) (name : String) (ty : σ.Ty) : Prop :=
  valueTy st name = some ty ∧ ∃ ts ty', st.node? name = some ⟨name, .val (.ref ts), ty'⟩ ∧ ts ≠ [] ∧
    ∀ t ∈ ts, t.capture.isRun = true

theorem HasRun.keep {st T : State σ} {name : String} {ty : σ.Ty} (k : Keeps st T) (h : HasRun st name ty) :
    HasRun T name ty := by
  obtain ⟨h1, ts, ty', h2, h3⟩ := h
  exact ⟨k.value h1, ts, ty', k.nodes _ _ h2, h3⟩

theorem formRange_run {st : State σ} {name len root lo hi : String} {path : SPath} {ty : σ.Ty} {mode : RangeMode}
    {parent : Option String} {e : Term}
    (hf : (Act.formRange name len root path ty (.interval mode lo hi parent) e : Act σ).formedIn st = true) :
    HasRun (st.perform (.formRange name len root path ty (.interval mode lo hi parent) e)) name ty := by
  refine ⟨value_formRange hf, ?_⟩
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩ := hf
  unfold State.referenceRange at h4
  rw [Bool.and_eq_true] at h4
  show ∃ ts ty', (st.formRange name len root path ty (.interval mode lo hi parent) (st.canonTerm e)).node? name =
    some ⟨name, .val (.ref ts), ty'⟩ ∧ _
  unfold State.formRange
  cases hv : st.rootVer root with
  | none =>
    have h5 := h4.2
    unfold State.versionType at h5
    rw [hv] at h5
    simp at h5
  | some ver =>
    refine ⟨_, _, node_formed (fresh_name h1) (bne_iff_ne.1 h3) _ _ _ _ _ _ _ _, by simp, fun t ht => ?_⟩
    rw [List.mem_singleton.1 ht]
    rfl

theorem slice_run {st : State σ} {name len ref lo hi : String} {mode : RangeMode} {ty : σ.Ty} {e : Term}
    (hf : (Act.slice name len ref mode lo hi ty e : Act σ).formedIn st = true) :
    HasRun (st.perform (.slice name len ref mode lo hi ty e)) name ty := by
  refine ⟨value_slice hf, ?_⟩
  simp only [Act.formedIn, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, _⟩, _⟩, h7⟩, _⟩, h9⟩ := hf
  refine ⟨_, _, node_formed (fresh_name h1) (bne_iff_ne.1 h3) _ _ _ _ _ _ _ _, ?_, fun t ht => ?_⟩
  · intro empty
    cases hts : st.targetsOf st.nodes.length ref with
    | nil =>
      rw [hts] at h7
      cases h7
    | cons t ts =>
      have h := List.all_eq_true.1 h9 t (by rw [hts]; exact List.mem_cons_self)
      rw [Bool.and_eq_true] at h
      obtain ⟨ver, hv⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 h.2).1
      have mem : ({ t with ver, capture := .interval mode (st.canon lo) (st.canon hi) (some (st.canon ref)),
                           projection := st.projectionOf t.root } : RefTarget) ∈
          (st.targetsOf st.nodes.length ref).filterMap
            (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi)) :=
        List.mem_filterMap.2 ⟨t, by rw [hts]; exact List.mem_cons_self, by
          unfold State.sliceTarget
          rw [hv]
          rfl⟩
      rw [empty] at mem
      cases mem
  · obtain ⟨t', _, hm⟩ := List.mem_filterMap.1 ht
    unfold State.sliceTarget at hm
    obtain ⟨ver, _, rfl⟩ := Option.map_eq_some_iff.1 hm
    rfl

/-- The acts that select entries leave their reference, of the type the reading
gives the borrow. -/
theorem selecting_value (hl : StateLaws σ) {rd : ActReads σ} {name : String} {m set e : Tree}
    {as bs acts : List (Act σ)} {p q : PlaceAt} (h : selectingActs rd name m set e as p bs q = some acts)
    {st : State σ} (w : WF st) (hf : st.actsFormed acts = true) :
    ∃ ty, rd.exprTy e = some ty ∧ valueTy (st.applyAll acts) name = some ty := by
  unfold selectingActs at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  refine ⟨ty, hty, ?_⟩
  rw [List.append_cons] at hf ⊢
  obtain ⟨_, f, e⟩ := last_formed hl w hf
  rw [e]
  exact value_entries f

/-- The acts that form a run leave its reference, of the type the reading
gives the borrow. -/
theorem run_value (hl : StateLaws σ) {rd : ActReads σ} {fuel : Nat} {name : String} {run : RunBorrow} {e : Tree}
    {acts : List (Act σ)} {source : RunSource} (h : runActs rd name fuel run e = some (acts, source)) {st : State σ}
    (w : WF st) (hf : st.actsFormed acts = true) : ∃ ty, rd.exprTy e = some ty ∧ HasRun (st.applyAll acts) name ty := by
  cases fuel with
  | zero =>
    unfold runActs at h
    cases h
  | succ fuel =>
    unfold runActs at h
    obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ls, lo⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨us, hi⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨sr, _, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨ty, hty, ?_⟩
    dsimp only at h
    split at h
    · obtain ⟨form, hform, h⟩ := Option.bind_eq_some_iff.1 h
      cases hform
      cases h
      obtain ⟨_, f, e⟩ := last_formed hl w hf
      rw [e]
      exact formRange_run f
    · split at h
      · obtain ⟨form, hform, h⟩ := Option.bind_eq_some_iff.1 h
        cases hform
        cases h
        obtain ⟨_, f, e⟩ := last_formed hl w hf
        rw [e]
        exact slice_run f
      · obtain ⟨form, hform, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨baseTy, _, hform⟩ := Option.map_eq_some_iff.1 hform
        cases hform
        cases h
        rw [List.append_cons] at hf ⊢
        obtain ⟨_, f, e⟩ := last_formed hl w hf
        rw [e]
        exact slice_run f
    · obtain ⟨form, hform, _⟩ := Option.bind_eq_some_iff.1 h
      cases hform

/-! ## A place's read -/

theorem take_own {α : Type} : ∀ l r : List α, (l ++ r).take l.length = l
  | [], _ => rfl
  | a :: l, r => congrArg (a :: ·) (take_own l r)

/-- A list from its first member that a property fails of on. -/
theorem cut_first (P : Tree → Bool) : ∀ (l : List Tree) {s : Tree} {rest : List Tree},
    l.drop (l.takeWhile P).length = s :: rest → l = l.takeWhile P ++ s :: rest ∧ P s = false
  | [], _, _, h => by simp at h
  | a :: l, s, rest, h => by
    cases ha : P a with
    | true =>
      rw [List.takeWhile_cons_of_pos ha] at h ⊢
      obtain ⟨e, no⟩ := cut_first P l h
      exact ⟨congrArg (a :: ·) e, no⟩
    | false =>
      rw [List.takeWhile_cons_of_neg (by rw [ha]; decide)] at h ⊢
      cases h
      exact ⟨rfl, ha⟩

theorem before_first {P : Tree → Bool} : ∀ {l : List Tree}, ∀ a ∈ l.takeWhile P, P a = true
  | [], _, h => by cases h
  | b :: l, a, h => by
    cases hb : P b with
    | true =>
      rw [List.takeWhile_cons_of_pos hb] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact hb
      · exact before_first a h
    | false =>
      rw [List.takeWhile_cons_of_neg (by rw [hb]; decide)] at h
      cases h

/-- The steps of the place a run is taken of are those the acts read. -/
theorem run_below {rd : ActReads σ} {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {r : List (Act σ) × RunSource} (h : runActs rd name fuel run e = some r) {q : String} {x : Tok}
    {above : List Tree} (base : run.base = .node q (.node "pbase" [.leaf x] :: above))
    (no : ∀ a ∈ above, hasNode a.kids "range_tail" = false) : ∃ held path, Below above held path := by
  cases fuel with
  | zero =>
    unfold runActs at h
    cases h
  | succ fuel =>
    unfold runActs at h
    obtain ⟨⟨as, at_⟩, h, _⟩ := Option.bind_eq_some_iff.1 h
    rw [base] at h
    cases fuel with
    | zero =>
      unfold placeActs at h
      cases h
    | succ fuel =>
      unfold placeActs at h
      split at h
      · next x' steps hk =>
        have hk : (Tree.node "pbase" [.leaf x] :: above : List Tree) = .node "pbase" [.leaf x'] :: steps := hk
        have same : steps = above := (List.cons.inj hk).2.symm
        rw [same] at h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        dsimp only at h
        split at h
        · next s rest hd =>
          obtain ⟨e, ranged⟩ := cut_first _ _ hd
          have mem : s ∈ above := by
            rw [e]
            exact List.mem_append_right _ List.mem_cons_self
          rw [no s mem] at ranged
          cases ranged
        · cases above with
          | nil => exact ⟨false, [], rfl, trivial⟩
          | cons s rest =>
            dsimp only at h
            split at h
            · next hs =>
              obtain ⟨⟨_, path⟩, hsteps, _⟩ := Option.map_eq_some_iff.1 h
              refine ⟨true, path, ?_, steps_as _ _ _ _ _ hsteps⟩
              show (isReferentStep s || false) = true
              rw [hs]
              rfl
            · next hs =>
              obtain ⟨⟨_, path⟩, hsteps, _⟩ := Option.map_eq_some_iff.1 h
              refine ⟨false, path, ?_, steps_as _ _ _ _ _ hsteps⟩
              show (isReferentStep s || false) = false
              rw [Bool.eq_false_iff.2 hs]
              rfl
      · cases h

theorem take_while_front {P : Tree → Bool} {above rest : List Tree} {s : Tree} (each : ∀ x ∈ above, P x = true)
    (stop : P s = false) : (above ++ s :: rest).takeWhile P = above := by
  induction above with
  | nil => rw [List.nil_append, List.takeWhile_cons, stop] <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, List.takeWhile_cons, each x List.mem_cons_self]
    exact congrArg (x :: ·) (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

/-- Even when the outermost actions use a later range, their evaluation of
the base visits the first range and walks its ordinary prefix. -/
theorem place_initial {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree}
    {res : List (Act σ) × PlaceAt} {x : Tok} {above rest : List Tree} {s : Tree}
    (made : placeActs rd name fuel p = some res)
    (kids : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest))
    (no : ∀ a ∈ above, hasNode a.kids "range_tail" = false)
    (range : hasNode s.kids "range_tail" = true) :
    ∃ run held path, runBorrow? (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [s])) = some run ∧
      Below above held path := by
  induction fuel using Nat.strongRecOn generalizing name p res rest with
  | ind fuel ih =>
    cases fuel with
    | zero => unfold placeActs at made; cases made
    | succ fuel =>
      unfold placeActs at made
      rw [kids] at made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      have first : (above ++ s :: rest).takeWhile (fun a => !hasNode a.kids "range_tail") = above :=
        take_while_front (fun a ha => by simp [no a ha]) (by simp [range])
      dsimp only at made
      rw [first, List.drop_left] at made
      obtain ⟨⟨last, tail⟩, selected, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨rb, borrow, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, ran, _⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨mid, t, eq, rfl, _⟩ := runSuffix_parts selected
      have base := run_base borrow
      rw [Tree.prod, Tree.kids, List.dropLast_concat] at base
      rw [List.take_succ_cons, take_own, List.cons_append] at base borrow
      cases mid with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj eq
        simp only [List.append_nil] at base borrow
        obtain ⟨held, path, reach⟩ := run_below ran base no
        exact ⟨rb, held, path, borrow, reach⟩
      | cons a mid =>
        obtain ⟨rfl, _⟩ := List.cons.inj eq
        cases fuel with
        | zero => unfold runActs at ran; cases ran
        | succ fuel =>
          unfold runActs at ran
          obtain ⟨_, placed, _⟩ := Option.bind_eq_some_iff.1 ran
          rw [base] at placed
          have found := ih fuel (by omega) placed rfl
          exact found

/-- The guard on the outer cut applies to the last range in its base.
In particular the next step cannot be the outer range itself. -/
theorem RunStart.index {pr : String} {x : Tok} {front mid tail : List Tree} {a s : Tree}
    (start : RunStart pr x (front ++ a :: mid) s tail)
    (earlier : hasNode a.kids "range_tail" = true) (final : hasNode s.kids "range_tail" = true) :
    mid.head?.any runElementStep = true := by
  obtain ⟨pre, first, more, _, _, _, eq, no, _, _, _, cut⟩ := start
  have le : pre.length ≤ front.length := by
    refine Nat.le_of_not_lt fun lt => ?_
    have atA := congrArg (fun xs : List Tree => xs[front.length]?) eq
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_append_left lt] at atA
    have mem : a ∈ pre := List.mem_of_getElem? atA.symm
    exact Bool.false_ne_true ((no a mem).symm.trans earlier)
  unfold runSuffix? at cut
  have lengths := congrArg List.length eq
  simp only [List.length_append, List.length_cons] at lengths
  split at cut
  case isFalse =>
    have same : more = tail := (Prod.mk.inj (Option.some.inj cut)).2
    rw [same] at lengths
    omega
  unfold laterRun? at cut
  obtain ⟨i, hit, cut⟩ := Option.bind_eq_some_iff.1 cut
  obtain ⟨_, head, cut⟩ := Option.bind_eq_some_iff.1 cut
  obtain ⟨_, every, cut⟩ := Option.bind_eq_some_iff.1 cut
  have lt : i < more.length := List.mem_range.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hit))
  have suffix : more.drop (i + 1) = tail := (Prod.mk.inj (Option.some.inj cut)).2
  have n := congrArg List.length suffix
  rw [List.length_drop] at n
  have next : more[front.length - pre.length]?.any runElementStep = true := by
    by_cases same : front.length = pre.length
    · rw [same, Nat.sub_self, ← List.head?_eq_getElem?]
      exact of_guard_some head
    · let j := front.length - (pre.length + 1)
      have pos : front.length = pre.length + (j + 1) := by unfold j; omega
      have atA := congrArg (fun xs : List Tree => xs[front.length]?) eq
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_append_right le, show front.length - pre.length = j + 1 by omega,
        List.getElem?_cons_succ] at atA
      have atA : more[j]? = some a := atA.symm
      have test := List.all_eq_true.1 (of_guard_some every) j (List.mem_range.2 (by omega))
      rw [show front.length - pre.length = j + 1 by omega]
      simpa only [atA, Option.any_some, earlier, Bool.not_true, Bool.false_or] using test
  have atNext := congrArg (fun xs : List Tree => xs[front.length + 1]?) eq
  rw [List.append_assoc, List.getElem?_append_right (by omega : front.length ≤ front.length + 1),
    Nat.add_sub_cancel_left, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega : pre.length ≤ front.length + 1),
    show front.length + 1 - pre.length = front.length - pre.length + 1 by omega,
    List.getElem?_cons_succ] at atNext
  rw [← atNext] at next
  cases mid with
  | cons => exact next
  | nil =>
    have wrong : runElementStep s = true := next
    unfold runElementStep at wrong
    split at wrong
    · next o a rest kids =>
      have ok := Bool.and_eq_true_iff.1 wrong
      have atom := eq_of_beq (Bool.and_eq_true_iff.1 ok.1).2
      have none_ : hasNode rest "range_tail" = false := by simpa using ok.2
      rw [kids] at final
      have parts : ((Tree.leaf o).prod == "range_tail" || (a.prod == "range_tail" ||
          hasNode rest "range_tail")) = true := final
      rw [atom, none_] at parts
      simp [Tree.prod] at parts
    · cases wrong

theorem RunStart.of_place {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree}
    {res : List (Act σ) × PlaceAt} {x : Tok} {above rest : List Tree} {s : Tree}
    (made : placeActs rd name fuel p = some res)
    (kids : p.kids = .node "pbase" [.leaf x] :: (above ++ s :: rest))
    (firstCut : ∃ front first more, above ++ s :: rest = front ++ first :: more ∧
      (∀ k ∈ front, hasNode k.kids "range_tail" = false) ∧ hasNode first.kids "range_tail" = true ∧
      runSuffix? (.node p.prod ((.node "pbase" [.leaf x] :: front) ++ [first])) more =
        some (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [s]), rest)) :
    RunStart p.prod x above s rest := by
  obtain ⟨front, first, more, eq, no, range, cut⟩ := firstCut
  rw [eq] at kids
  obtain ⟨rb, held, path, forms, reach⟩ := place_initial made kids no range
  exact ⟨front, first, more, rb, held, path, eq, no, range, reach, forms, cut⟩

theorem run_path {rd : ActReads σ} {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {r : List (Act σ) × RunSource} {pr : String} {x : Tok} {above rest : List Tree} {s : Tree}
    (ran : runActs rd name fuel run e = some r)
    (forms : runBorrow? (.node pr ((.node "pbase" [.leaf x] :: above) ++ [s])) = some run)
    (start : RunStart pr x above s rest) (range : hasNode s.kids "range_tail" = true) :
    RunPath pr x above := by
  have base : run.base = .node pr (.node "pbase" [.leaf x] :: above) := by
    rw [run_base forms, Tree.prod, Tree.kids, List.dropLast_concat]
  by_cases no : ∀ a ∈ above, hasNode a.kids "range_tail" = false
  · obtain ⟨_, _, reach⟩ := run_below ran base no
    exact .plain no reach
  cases fuel with
  | zero => unfold runActs at ran; cases ran
  | succ fuel =>
  unfold runActs at ran
  obtain ⟨_, made, _⟩ := Option.bind_eq_some_iff.1 ran
  rw [base] at made
  cases fuel with
  | zero => unfold placeActs at made; cases made
  | succ fuel =>
  have placed := made
  unfold placeActs at made
  have kids : (Tree.node pr (.node "pbase" [.leaf x] :: above)).kids = .node "pbase" [.leaf x] :: above := rfl
  rw [kids] at made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
  dsimp only at made
  split at made
  · next first more hd =>
    obtain ⟨⟨last, tail⟩, selected, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨front, step, whole, rfl, ranged⟩ := placeSuffix_parts kids hd selected
    obtain ⟨rb, borrow, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨⟨_, _⟩, prior, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨⟨_, path⟩, steps, _⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨cut, many⟩ := cut_first _ _ hd
    have firstRange : hasNode first.kids "range_tail" = true := by simpa using many
    have previous : RunStart pr x front step tail := by
      apply RunStart.of_place placed (kids.trans (congrArg (Tree.node "pbase" [.leaf x] :: ·) whole))
      refine ⟨_, first, more, whole.symm.trans cut, fun k hk => by simpa using before_first k hk, firstRange, ?_⟩
      rw [List.take_succ_cons, (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm] at selected
      exact selected
    have walk := run_path prior borrow previous (ranged firstRange)
    rw [whole] at start ⊢
    have elem := start.index (ranged firstRange) range
    have as_ := steps_as _ _ _ _ _ steps
    cases tail with
    | nil => cases elem
    | cons k mid =>
      have elem : runElementStep k = true := elem
      cases path with
      | nil => cases as_
      | cons st path =>
        obtain ⟨sub, below⟩ := as_
        have index : ∃ i, st = .index i := by
          unfold runElementStep at elem
          split at elem
          · next o a ks hk =>
            have pair := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 elem).1
            have wild : wildStep k = some (.index "*") := by
              have atom := eq_of_beq pair.2
              cases a with
              | leaf => simp [Tree.prod] at atom
              | node => simp [wildStep, hk, pair.1]
            cases st with
            | index i => exact ⟨i, rfl⟩
            | field | payload =>
              have h := sub.2.2
              simp only [wild] at h
              cases h
          · cases elem
        obtain ⟨i, rfl⟩ := index
        exact .part walk previous (ranged firstRange) borrow sub below
  · next hd =>
    exfalso
    apply no
    intro a ha
    have eq := List.take_append_drop (above.takeWhile fun s => !hasNode s.kids "range_tail").length above
    rw [hd, List.append_nil, (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm] at eq
    exact Bool.eq_false_iff.2 fun h => by
      have before := before_first (P := fun s => !hasNode s.kids "range_tail") a (by rw [eq]; exact ha)
      simp [h] at before
termination_by fuel
decreasing_by omega

theorem pathTy_append : ∀ (t : σ.Ty) (a b : SPath), pathTy σ t (a ++ b) = (pathTy σ t a).bind fun u => pathTy σ u b
  | _, [], _ => rfl
  | t, s :: a, b => by
    rw [List.cons_append, pathTy_cons t s (a ++ b), pathTy_cons t s a]
    cases pathTy σ t [s] with
    | none => rfl
    | some u => exact pathTy_append u a b

theorem offset_first {a b : SPath} (no : State.startsAtOffset b = false) (h : State.startsAtOffset (a ++ b) = true) :
    State.startsAtOffset a = true := by
  cases a with
  | nil =>
    rw [List.nil_append, no] at h
    cases h
  | cons s a => cases s <;> first | rfl | cases h

/-- The type a path reaches from a place's root, or from what the reference it is
reached through refers to, is the source's of the place, in any later state whose
roots still have the types of the bindings. Of a place on a run this asks that the
path begins with an offset, as an act on the run does (`offset`). -/
theorem place_reaches (hl : StateLaws σ) {rd : ActReads σ} {B : String → Option σ.Ty} {fuel : Nat} {name : String}
    {p : Tree} {acts : List (Act σ)} {q : PlaceAt} (h : placeActs rd name fuel p = some (acts, q)) {st S : State σ}
    (w : WF st) (formed : st.actsFormed acts = true) (rooted : Rooted rd B st)
    (after : Keeps (st.applyAll acts) S) (rooted' : Rooted rd B S) {o : Option σ.Ty} (typed : PlaceTyped rd B p o) :
    (∀ r t u, q.root = some r → S.rootTyOf r = some t → pathTy σ t q.path = some u → o = some u) ∧
      ∀ ref t u, q.through = some ref → (valueTy S ref).bind σ.referent = some t →
        (∀ ty, HasRun S ref ty → State.startsAtOffset q.path = true) → pathTy σ t q.path = some u → o = some u := by
  have made := h
  cases fuel with
  | zero =>
    unfold placeActs at h
    cases h
  | succ fuel =>
    unfold placeActs at h
    split at h
    · next x steps hk =>
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next s rest hd =>
        obtain ⟨⟨last, tail⟩, selected, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨above, step, whole, rfl, finalRange⟩ := placeSuffix_parts hk hd selected
        obtain ⟨rb, hb, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨as, source⟩, hrun, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨bs, path⟩, hsteps, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        refine ⟨fun _ _ _ no => (by cases no), fun ref t u eq ht offset hu => ?_⟩
        cases eq
        obtain ⟨f1, f2⟩ := formed_append formed
        obtain ⟨ty, hty, has⟩ := run_value hl hrun w f1
        have w1 := applyAll_wf hl w f1
        have has := has.keep ((keeps_acts hl w1 f2).trans (by rw [← applyAll_append]; exact after))
        rw [has.1, Option.bind_some] at ht
        obtain ⟨cut, ranged⟩ := cut_first _ _ hd
        have no : ∀ a ∈ steps.takeWhile fun s => !hasNode s.kids "range_tail", hasNode a.kids "range_tail" = false :=
          fun a ha => by simpa using before_first a ha
        have formed_ : Tree.node p.prod (p.kids.take ((steps.takeWhile fun s =>
            !hasNode s.kids "range_tail").length + 1) ++ [s]) =
            .node p.prod (.node "pbase" [.leaf x] :: ((steps.takeWhile fun s => !hasNode s.kids "range_tail") ++ [s])) := by
          have own : steps.take (steps.takeWhile fun s => !hasNode s.kids "range_tail").length =
              steps.takeWhile fun s => !hasNode s.kids "range_tail" :=
            (congrArg (List.take (steps.takeWhile fun s => !hasNode s.kids "range_tail").length) cut).trans
              (take_own _ _)
          rw [hk, List.take_succ_cons, own] <;> rfl
        rw [formed_] at selected
        have firstRange : hasNode s.kids "range_tail" = true := by simpa using ranged
        obtain ⟨initial, held, priorSteps, first, reach⟩ := place_initial made
          (hk.trans (congrArg (Tree.node "pbase" [.leaf x] :: ·) cut)) no firstRange
        have start : RunStart p.prod x above step tail :=
          ⟨_, s, rest, initial, held, priorSteps, whole.symm.trans cut, no, firstRange, reach, first, selected⟩
        exact typed.run x above step tail rb path ty t u
          (hk.trans (congrArg (Tree.node "pbase" [.leaf x] :: ·) whole))
          start (run_path hrun hb start (finalRange firstRange)) (finalRange firstRange) (by rw [hr]; rfl) hb (steps_as _ _ _ _ _ hsteps) (offset ty has) hty ht hu
      · cases steps with
        | cons s rest =>
          dsimp only at h
          split at h
          · next hs =>
            obtain ⟨⟨as, path⟩, hsteps, h⟩ := Option.map_eq_some_iff.1 h
            cases h
            have as_ := steps_as _ _ _ _ _ hsteps
            have first : ((s :: rest).take 1).any isReferentStep = true := by
              show (isReferentStep s || false) = true
              rw [hs]
              rfl
            refine ⟨fun u' t u hu' ht hu => typed.below x (s :: rest) true path t u hk ⟨first, as_⟩
              ((rooted' x.text r hr).2 u' hu' t ht) hu, fun ref t u eq ht _ hu => ?_⟩
            cases eq
            have started : ((Act.read (name ++ " reference") r [] : Act σ).formedIn st &&
              (st.perform (.read (name ++ " reference") r [])).actsFormed as) = true := formed
            rw [Bool.and_eq_true] at started
            obtain ⟨t0, u0, ht0, hu0, val⟩ := value_read hl w started.1
            cases hu0
            have val : valueTy S (name ++ " reference") = some t0 :=
              ((keeps_acts hl (perform_wf hl w started.1) started.2).trans after).value val
            rw [val, ← (rooted x.text r hr).1 t0 ht0] at ht
            exact typed.below x (s :: rest) true path t u hk ⟨first, as_⟩ ht hu
          · next hs =>
            obtain ⟨⟨as, path⟩, hsteps, h⟩ := Option.map_eq_some_iff.1 h
            cases h
            refine ⟨fun r' t u eq ht hu => ?_, fun _ _ _ no => by cases no⟩
            cases eq
            refine typed.below x (s :: rest) false path t u hk ⟨?_, steps_as _ _ _ _ _ hsteps⟩
              ((rooted' x.text r hr).1 t ht) hu
            show (isReferentStep s || false) = false
            rw [Bool.eq_false_iff.2 hs]
            rfl
        | nil =>
          cases h
          refine ⟨fun r' t u eq ht hu => ?_, fun _ _ _ no => by cases no⟩
          cases eq
          exact typed.below x [] false [] t u hk ⟨rfl, trivial⟩ ((rooted' x.text r hr).1 t ht) hu
    · cases h

/-- A read of a part, by steps that select no element, of what a place's acts
reach gives a value of the type the part of the place's own type has, in any
later state whose roots still have the types of the bindings. -/
theorem place_below (hl : StateLaws σ) {rd : ActReads σ} {B : String → Option σ.Ty} {fuel : Nat} {name name' : String}
    {p : Tree} {acts : List (Act σ)} {q : PlaceAt} (h : placeActs rd name fuel p = some (acts, q)) {st S : State σ}
    (w : WF st) (formed : st.actsFormed acts = true) (rooted : Rooted rd B st) (w' : WF S)
    (after : Keeps (st.applyAll acts) S) (rooted' : Rooted rd B S) {more : SPath}
    (part : State.startsAtOffset more = false) {act : Act σ}
    (read : ({ q with path := q.path ++ more } : PlaceAt).reading name' = some act) (f : act.formedIn S = true)
    {o : Option σ.Ty} (typed : PlaceTyped rd B p o) :
    ∃ u v, o = some u ∧ pathTy σ u more = some v ∧ valueTy (S.perform act) name' = some v := by
  obtain ⟨own, along⟩ := place_reaches hl h w formed rooted after rooted' typed
  unfold PlaceAt.reading at read
  dsimp only at read
  split at read
  · next r hr =>
    cases read
    obtain ⟨t, u, ht, hu, value⟩ := value_read hl w' f
    rw [pathTy_append] at hu
    obtain ⟨u0, hu, below⟩ := Option.bind_eq_some_iff.1 hu
    exact ⟨u0, u, own r t u0 hr ht hu, below, value⟩
  · obtain ⟨ref, hr, eq⟩ := Option.map_eq_some_iff.1 read
    subst eq
    obtain ⟨u, hu, value⟩ := value_readThrough hl w' f
    obtain ⟨t, ht, hu⟩ := Option.bind_eq_some_iff.1 hu
    rw [pathTy_append] at hu
    obtain ⟨u0, hu, below⟩ := Option.bind_eq_some_iff.1 hu
    refine ⟨u0, u, along ref t u0 hr ht (fun ty has => ?_) hu, below, value⟩
    simp only [Act.formedIn, Bool.and_eq_true] at f
    obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.1 f.1.2
    obtain ⟨_, ts, ty', node, ne, runs⟩ := has
    exact offset_first part (run_offset w' node ne runs hfound)

/-- What a formed act writes at the place `placeActs` finds has the place's type
[TYPE-5], where the value has each type the source gives the place. -/
theorem target_written (hl : StateLaws σ) {rd : ActReads σ} {B : String → Option σ.Ty} {fuel : Nat} {name x ver : String}
    {p : Tree} {acts : List (Act σ)} {q : PlaceAt} (h : placeActs rd name fuel p = some (acts, q)) {act : Act σ}
    (writes : q.writing x ver = some act) {st : State σ} (w : WF st) (hf : st.actsFormed (acts ++ [act]) = true)
    (rooted : Rooted rd B st) {o : Option σ.Ty} (typed : PlaceTyped rd B p o)
    (value : ∀ ty, o = some ty → valueTy (st.applyAll acts) x = some ty) : act.WritesTyped (st.applyAll acts) := by
  obtain ⟨w', f, _⟩ := last_formed hl w hf
  have formed := (formed_append hf).1
  obtain ⟨own, along⟩ := place_reaches hl h w formed rooted (.refl _) (rooted.along hl w formed (place_rootless h)) typed
  unfold PlaceAt.writing at writes
  split at writes
  · next ref hr =>
    cases writes
    intro ty there
    obtain ⟨t, ht, hu⟩ := Option.bind_eq_some_iff.1 there
    refine value ty (along ref t ty hr ht (fun ty' has => ?_) hu)
    obtain ⟨_, ts, ty'', node, ne, runs⟩ := has
    simp only [Act.formedIn, Bool.and_eq_true] at f
    have targets : (st.applyAll acts).targetsOf (st.applyAll acts).nodes.length ref = ts :=
      ReadKey.targetsOf_node w'.wellFormed (node?_mem node).1
    obtain ⟨t0, ts', rfl⟩ := List.exists_cons_of_ne_nil ne
    have all := List.all_eq_true.1 f.1.1.1.2 t0 (by rw [targets]; exact List.mem_cons_self)
    rw [Bool.and_eq_true] at all
    have starts := (Bool.and_eq_true_iff.1 all.2).1
    rw [runs t0 List.mem_cons_self, Bool.not_true, Bool.false_or] at starts
    exact starts
  · obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.1 writes
    subst eq
    intro ty there
    obtain ⟨version, t, hv, ht, hp⟩ := versionType_spec there
    exact value ty (own r t ty hr (rootTyOf_some hv ht) hp)

/-- The act that reads the place `placeActs` finds gives a value of the type
the source gives the place. -/
theorem place_value (hl : StateLaws σ) {rd : ActReads σ} {B : String → Option σ.Ty} {fuel : Nat} {name name' : String}
    {p : Tree} {acts : List (Act σ)} {q : PlaceAt} (h : placeActs rd name fuel p = some (acts, q)) {act : Act σ}
    (read : q.reading name' = some act) {st : State σ} (w : WF st) (hf : st.actsFormed (acts ++ [act]) = true)
    (rooted : Rooted rd B st) {o : Option σ.Ty} (typed : PlaceTyped rd B p o) :
    ∃ u, valueTy (st.applyAll (acts ++ [act])) name' = some u ∧ o = some u := by
  obtain ⟨w', f, e⟩ := last_formed hl w hf
  have formed := (formed_append hf).1
  obtain ⟨u, v, ho, hv, value⟩ := place_below hl h w formed rooted w' (.refl _)
    (rooted.along hl w formed (place_rootless h)) (more := []) rfl (name' := name') (act := act)
    (by rw [List.append_nil]; exact read) f typed
  cases hv
  exact ⟨u, by rw [e]; exact value, ho⟩

/-! ## Atoms and expressions -/

theorem measure_value (hl : StateLaws σ) {rd : ActReads σ} {fuel : Nat} {name : String} {p b : Tree} {how : MeasureRead}
    {acts : List (Act σ)} (h : measureActs rd name fuel p b how = some acts) {st : State σ} (w : WF st)
    (hf : st.actsFormed acts = true) : valueTy (st.applyAll acts) name = some (σ.int 64 false) := by
  cases fuel with
  | zero =>
    unfold measureActs at h
    cases h
  | succ fuel =>
    cases how with
    | elements | entries =>
      unfold measureActs at h
      split at h
      · obtain ⟨⟨as, _⟩, _, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        obtain ⟨w', f, e⟩ := last_formed hl w hf
        rw [e]
        exact value_lengthOf hl w' f
      · obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ref, _, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        obtain ⟨w', f, e⟩ := last_formed hl w hf
        rw [e]
        exact value_lengthOf hl w' f
    | _ =>
      unfold measureActs at h
      obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · cases h
        obtain ⟨w', f, e⟩ := last_formed hl w hf
        rw [e]
        exact value_measureAt hl w' f
      · obtain ⟨ref, _, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        obtain ⟨w', f, e⟩ := last_formed hl w hf
        rw [e]
        exact value_measureThrough hl w' f

/-- The acts of an atom leave its name a value of the type the reading gives
the atom. -/
theorem atom_value (hl : StateLaws σ) {rd : ActReads σ} {B : String → Option σ.Ty} {fuel : Nat} {name x : String}
    {a : Tree} {acts : List (Act σ)} (h : atomActs rd name fuel a = some (acts, x)) {st : State σ} (w : WF st)
    (hf : st.actsFormed acts = true) (rooted : Rooted rd B st) (typed : AtomTyped rd B a) :
    ∃ u, valueTy (st.applyAll acts) x = some u ∧ rd.exprTy (atomExpr a) = some u := by
  cases fuel with
  | zero =>
    unfold atomActs at h
    cases h
  | succ fuel =>
    unfold atomActs at h
    split at h
    · next t hk =>
      split at h
      · next v hv =>
        obtain ⟨ty, hty, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        exact ⟨ty, value_lit (formed_one hf), (typed.literal t v hk hv).trans hty⟩
      · cases h
    · next p hk =>
      split at h
      · next run _ =>
        obtain ⟨⟨as, _⟩, hrun, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        obtain ⟨ty, hty, has⟩ := run_value hl hrun w hf
        exact ⟨ty, has.1, hty⟩
      split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, made, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        obtain ⟨ty, hty, has⟩ := selecting_value hl made w hf
        exact ⟨ty, has, hty⟩
      · obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
        refine ⟨ty, ?_, hty⟩
        dsimp only at h
        split at h
        · obtain ⟨⟨root,path⟩,_,h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨base,i⟩,_,h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          have pair (a b : Act σ) : as ++ [a,b] = as ++ [a] ++ [b] := by simp
          unfold descriptorActs at hf ⊢
          rw [pair] at hf ⊢
          obtain ⟨_,f,e⟩ := last_formed hl w hf
          rw [e]
          exact value_formRange f
        ·
          unfold PlaceAt.forming at h
          split at h
          · obtain ⟨form, hform, h⟩ := Option.bind_eq_some_iff.1 h
            cases hform
            cases h
            obtain ⟨_, f, e⟩ := last_formed hl w hf
            rw [e]
            exact value_form f
          · obtain ⟨form, hform, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨ref, _, rfl⟩ := Option.map_eq_some_iff.1 hform
            cases h
            obtain ⟨_, f, e⟩ := last_formed hl w hf
            rw [e]
            exact value_refPart f
    · cases h
    · next word p hk =>
      obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next root hr ht =>
        split at h
        · next empty =>
          cases h
          have shape : as ++ [Act.read name root [], .write root [] .consumed (name ++ " consumed")] =
              (as ++ [Act.read name root []]) ++ [.write root [] .consumed (name ++ " consumed")] := by simp
          rw [shape] at hf ⊢
          obtain ⟨w', f, e⟩ := last_formed hl w hf
          have reading : q.reading (σ := σ) name = some (.read name root []) := by
            unfold PlaceAt.reading
            rw [hr, List.isEmpty_iff.1 empty]
          obtain ⟨u, value, same⟩ := place_value hl hp reading w (formed_append hf).1 rooted (typed.moved word p hk)
          rw [e]
          exact ⟨u, (keeps_act hl w' f).value value, same⟩
        · cases h
      · cases h
    · next p _ _ _ hk =>
      split at h
      · next b how hm =>
        obtain ⟨as, hacts, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        exact ⟨_, measure_value hl hacts w hf, typed.measured p hk (by rw [hm]; rfl)⟩
      · next hm =>
        obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨act, read, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        exact place_value hl hp read w hf rooted (typed.place p hk hm)
    · cases h

/-- The acts of an expression that enters no function leave its name a value of
the type the reading gives the expression. -/
theorem expr_value (hl : StateLaws σ) {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {B : String → Option σ.Ty} {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd σ.truth fuel name e = some (acts, x)) {st : State σ} (w : WF st)
    (hf : st.actsFormed acts = true) (rooted : Rooted rd B st) (typed : ExprTyped prm src rd B e) :
    ∃ u, valueTy (st.applyAll acts) x = some u ∧ rd.exprTy e = some u := by
  have row : ∀ {as : List (Act σ)} {r : String} {args : List String} {ty : σ.Ty},
      st.actsFormed (as ++ [.row name r args ty]) = true →
      valueTy (st.applyAll (as ++ [.row name r args ty])) name = some ty := fun hf => by
    obtain ⟨w', f, e⟩ := last_formed hl w hf
    rw [e]
    exact value_row hl w' f
  unfold exprActs at h
  dsimp only at h
  split at h
  · obtain ⟨⟨as, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨bs, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨ty, row hf, hty⟩
  · next ak hk =>
    have same : e = atomExpr (.node "atom" ak) := by
      have hp := typed.expr
      cases e with
      | leaf t => cases hk
      | node p ks =>
        cases hk
        cases hp
        rfl
    rw [same]
    exact atom_value hl h w hf rooted (typed.atom ak hk)
  · next first rest hk =>
    obtain ⟨parts, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨_, row hf, typed.truth first rest hk⟩
  · next ck hk =>
    split at h
    · split at h
      · cases h
      · obtain ⟨parts, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        exact ⟨ty, row hf, hty⟩
    · next hc =>
      obtain ⟨⟨p, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      unfold exchangeActs at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨as, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨bs, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨r1, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨r2, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w1, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w2, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      refine ⟨ty, ?_, (typed.exchange ck hk hc).trans hty⟩
      have shape : as ++ bs ++ [r1, r2, w1, w2, Act.lit name .unit ty] =
          (as ++ bs ++ [r1, r2, w1, w2]) ++ [.lit name .unit ty] := by simp
      rw [shape] at hf ⊢
      obtain ⟨_, f, e⟩ := last_formed hl w hf
      rw [e]
      exact value_lit f
    · obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact ⟨ty, value_lit (formed_one hf), hty⟩
    · obtain ⟨parts, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨values, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨_, f, e⟩ := last_formed hl w hf
      rw [e]
      exact ⟨ty, value_construct f, hty⟩
    · cases h
  · cases h

end Kernel.DescribeProof.RootTypes
