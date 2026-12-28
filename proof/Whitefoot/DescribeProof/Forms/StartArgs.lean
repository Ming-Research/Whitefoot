import Whitefoot.DescribeProof.Expressions.Borrows
import Whitefoot.DescribeProof.Forms.ObjectRows
import Whitefoot.DescribeProof.StartsPrecede

/-!
# The arguments of a started call (part L8, #2123)

The row of a start evaluates the arguments one after another, each an atom, and the
edge has the acts of each in the same order (`Argued`, `start_argued`). After them
the name of each argument stands for the value the row gave it (`does_args`): the
acts of the later arguments place no root, so they change no name's content
(`rootless_kept`). A start is formed only where each name is a value's, so the
content is the same under every valuation the last act admits (`start_gives`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof

/-! ## The acts of the arguments -/

section Names

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}

/-- The acts that form a run are some: the last one forms it. -/
theorem run_acts {rd : ActReads σ} {fuel : Nat} {name : String} {run : RunBorrow} {e : Tree} :
    Gives (runActs rd name fuel run e) fun x => x.1 ≠ [] := by
  cases fuel with
  | zero => unfold runActs; exact gives_none
  | succ fuel =>
    unfold runActs
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun _ _ => ?_
    refine gives_bind (gives_any _) fun _ _ => ?_
    have all : ∀ (before form : List (Act σ)), form ≠ [] → before ++ form ≠ [] := fun _ _ h none_ =>
      h (List.append_eq_nil_iff.1 none_).2
    dsimp only
    split
    · exact gives_bind (Q := (· ≠ [])) (gives_some (List.cons_ne_nil _ _)) fun form h => gives_some (all _ form h)
    · split
      · exact gives_bind (Q := (· ≠ [])) (gives_some (List.cons_ne_nil _ _)) fun form h => gives_some (all _ form h)
      · exact gives_bind (Q := (· ≠ [])) (gives_map (gives_any _) fun _ _ => List.cons_ne_nil _ _) fun form h =>
          gives_some (all _ form h)
    · exact gives_bind (Q := (· ≠ [])) gives_none fun form h => gives_some (all _ form h)

theorem snoc_acts (before : List (Act σ)) (act : Act σ) (more : List (Act σ)) : before ++ act :: more ≠ [] :=
  fun none_ => List.cons_ne_nil _ _ (List.append_eq_nil_iff.1 none_).2

theorem measure_acts {rd : ActReads σ} {fuel : Nat} {name : String} {p b : Tree} {how : MeasureRead} :
    Gives (measureActs rd name fuel p b how) (· ≠ []) := by
  cases fuel with
  | zero => unfold measureActs; exact gives_none
  | succ fuel =>
    cases how with
    | elements | entries =>
      unfold measureActs
      split
      · exact gives_map (gives_any _) fun _ _ => snoc_acts _ _ _
      · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
        refine gives_bind (gives_any _) fun _ _ => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some (snoc_acts _ _ _)
    | _ =>
      unfold measureActs
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      split
      · exact gives_some (snoc_acts _ _ _)
      · exact gives_bind (gives_any _) fun _ _ => gives_some (snoc_acts _ _ _)

/-- The acts that evaluate an atom are some: the last one names its value. -/
theorem atom_acts {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)}
    (h : atomActs rd name fuel a = some (acts, x)) : acts ≠ [] := by
  suffices Gives (atomActs rd name fuel a) fun x => x.1 ≠ [] from this _ h
  cases fuel with
  | zero => unfold atomActs; exact gives_none
  | succ fuel =>
    unfold atomActs
    split
    · split
      · exact gives_map (gives_any _) fun _ _ => List.cons_ne_nil _ _
      · exact gives_none
    · split
      · exact gives_map run_acts fun _ h => h
      · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
        refine gives_bind (gives_any _) fun _ _ => ?_
        dsimp only
        split
        · exact gives_bind (gives_any _) fun _ _ => gives_some (snoc_acts _ _ _)
        · exact gives_bind (gives_any _) fun _ _ => gives_some (snoc_acts _ _ _)
    · exact gives_none
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      split
      · split
        · exact gives_some (snoc_acts _ _ _)
        · exact gives_none
      · exact gives_none
    · split
      · exact gives_map measure_acts fun _ h => h
      · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some (snoc_acts _ _ _)
    · exact gives_none

/-- Each argument with the acts that evaluate it and the name of its value, which
`nm` makes of the parameter's. -/
inductive Argued (rd : ActReads σ) (fuel : Nat) (nm : String → String) :
    List (String × Tree) → List (String × List (Act σ) × String) → Prop
  | nil : Argued rd fuel nm [] []
  | cons {n : String} {a : Tree} {acts : List (Act σ)} {x : String} {as : List (String × Tree)}
      {ps : List (String × List (Act σ) × String)} :
      atomActs rd (nm s!"argument {n}") fuel a = some (acts, x) → Argued rd fuel nm as ps →
      Argued rd fuel nm ((n, a) :: as) ((n, acts, x) :: ps)

/-- The acts of all the arguments, in order. -/
abbrev argumentActs (ps : List (String × List (Act σ) × String)) : List (Act σ) := ps.flatMap (·.2.1)

theorem Argued.rootless {rd : ActReads σ} {fuel : Nat} {nm : String → String} {as : List (String × Tree)}
    {ps : List (String × List (Act σ) × String)} (h : Argued rd fuel nm as ps) : Rootless (argumentActs ps) := by
  induction h with
  | nil => exact fun _ mem => absurd mem List.not_mem_nil
  | cons gives _ ih => exact rootless_append (atom_rootless gives) ih

theorem Argued.eating {rd : ActReads σ} {fuel : Nat} {nm : String → String} {as : List (String × Tree)}
    {ps : List (String × List (Act σ) × String)} (h : Argued rd fuel nm as ps) : OperandActs (argumentActs ps) := by
  induction h with
  | nil => exact operand_nil
  | cons gives _ ih => exact operand_append (atom_operands gives) ih

theorem Argued.names {rd : ActReads σ} {fuel : Nat} {nm : String → String} {as : List (String × Tree)}
    {ps : List (String × List (Act σ) × String)} (h : Argued rd fuel nm as ps) :
    as.map (·.1) = ps.map (·.1) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

theorem Argued.each {rd : ActReads σ} {fuel : Nat} {nm : String → String} {as : List (String × Tree)}
    {ps : List (String × List (Act σ) × String)} (h : Argued rd fuel nm as ps) {p : String × List (Act σ) × String}
    (mem : p ∈ ps) : ∃ t name, atomActs rd name fuel t = some p.2 := by
  induction h with
  | nil => cases mem
  | cons gives _ ih =>
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨_, _, gives⟩
    · exact ih mem

/-- The name of a borrowed place's reference has a type that refers to something. -/
theorem borrow_typed {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)} {st : State σ}
    (gives : atomActs rd name fuel a = some (acts, x)) (atom : ∃ ak, a = .node "atom" ak)
    (borrow : borrowedOutright (atomExpr a) ≠ none) (formed : st.actsFormed acts = true) :
    ∃ ty rty, RootTypes.valueTy (st.applyAll acts) x = some ty ∧ σ.referent ty = some rty := by
  obtain ⟨ak, rfl⟩ := atom
  unfold borrowedOutright at borrow
  split at borrow
  · rename_i o p kids
    have shape : ak = [.node "borrow_expr" [o, p]] := by simpa [atomExpr, Tree.kids] using kids
    subst shape
    have none_ : runBorrow? p = none := by
      cases run : runBorrow? p with
      | none => rfl
      | some _ => simp [run] at borrow
    cases fuel with
    | zero => simp [atomActs] at gives
    | succ fuel =>
      obtain ⟨named, as, at_, ty, form, _, _, forming, rfl⟩ := atomActs_borrow none_ gives
      subst named
      rw [actsFormed_append, Bool.and_eq_true] at formed
      have one := formed.2
      simp only [State.actsFormed, Bool.and_true] at one
      rw [State.applyAll_append]
      unfold PlaceAt.forming at forming
      split at forming
      · rename_i r _
        cases forming
        obtain ⟨rty, refers⟩ :=
          forming_refers (at_ := { root := some r, path := at_.path, through := none }) (ty := ty) rfl one
        exact ⟨ty, rty, RootTypes.value_form one, refers⟩
      · obtain ⟨ref, _, eq⟩ := Option.map_eq_some_iff.1 forming
        cases eq
        obtain ⟨rty, refers⟩ :=
          forming_refers (at_ := { root := none, path := at_.path, through := some ref }) (ty := ty) rfl one
        exact ⟨ty, rty, RootTypes.value_refPart one, refers⟩
  · exact absurd rfl borrow

/-- Where each argument's name has a type that refers to nothing, no argument
borrows a place. -/
theorem Argued.unborrowed (laws : StateLaws σ) {rd : ActReads σ} {fuel : Nat} {nm : String → String}
    {as : List (String × Tree)} {ps : List (String × List (Act σ) × String)} (h : Argued rd fuel nm as ps) :
    ∀ {st : State σ}, Extend.WF st → st.actsFormed (argumentActs ps) = true →
      (∀ z ∈ as, ∃ ak, z.2 = .node "atom" ak) →
      (∀ p ∈ ps, ∃ ty, RootTypes.valueTy (st.applyAll (argumentActs ps)) p.2.2 = some ty ∧ σ.referent ty = none) →
      ∀ z ∈ as, borrowedOutright (atomExpr z.2) = none := by
  induction h with
  | nil => exact fun _ _ _ _ _ mem => absurd mem List.not_mem_nil
  | @cons n a acts x as ps gives _ ih =>
    intro st wf formed atoms plain z mem
    have split : argumentActs ((n, acts, x) :: ps) = acts ++ argumentActs ps := by
      simp only [argumentActs, List.flatMap_cons]
    rw [split, actsFormed_append, Bool.and_eq_true] at formed
    rw [split, State.applyAll_append] at plain
    have after := RootTypes.applyAll_wf laws wf formed.1
    rcases List.mem_cons.1 mem with rfl | mem
    · apply Classical.byContradiction
      intro borrow
      obtain ⟨ty, rty, typed, refers⟩ := borrow_typed gives (atoms _ List.mem_cons_self) borrow formed.1
      obtain ⟨ty', typed', none_⟩ := plain _ List.mem_cons_self
      have same := ((RootTypes.keeps_acts laws after formed.2).value typed).symm.trans typed'
      cases same
      rw [refers] at none_
      cases none_
    · exact ih after formed.2 (fun z mem => atoms z (List.mem_cons_of_mem _ mem))
        (fun p mem => plain p (List.mem_cons_of_mem _ mem)) z mem

/-- What a list of arguments is read as, whose parameters refer to nothing. -/
theorem parts_argued {rd : ActReads σ} {fuel : Nat} {nm : String → String} (params : List (String × σ.Ty)) :
    ∀ (as : List (String × Tree)) (parts : List (String × List (Act σ) × String × Bool)),
      (as.mapM fun (n, a) => do
        let ty ← params.lookup n
        let (acts, v) ← atomActs rd (nm s!"argument {n}") fuel a
        return (n, acts, v, (σ.referent ty).isSome)) = some parts →
      (parts.filterMap fun (n, _, v, b) => if b then some (n, v) else none) = [] →
      ∃ ps, Argued rd fuel nm as ps ∧ parts.flatMap (·.2.1) = argumentActs ps ∧
        (parts.filterMap fun (n, _, v, b) => if b then none else some (n, v)) = ps.map fun p => (p.1, p.2.2)
  | [], parts, h, _ => by
    rw [List.mapM_nil] at h
    have h : some [] = some parts := h
    cases h
    exact ⟨[], .nil, rfl, rfl⟩
  | (n, a) :: as, parts, h, refs => by
    rw [List.mapM_cons] at h
    obtain ⟨p, one, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, more, h⟩ := Option.bind_eq_some_iff.1 h
    have h : some (p :: rest) = some parts := h
    cases h
    obtain ⟨ty, _, one⟩ := Option.bind_eq_some_iff.1 one
    obtain ⟨⟨acts, v⟩, gives, one⟩ := Option.bind_eq_some_iff.1 one
    have one : some (n, acts, v, (σ.referent ty).isSome) = some p := one
    cases one
    cases refers : (σ.referent ty).isSome with
    | true =>
      rw [List.filterMap_cons] at refs
      simp only [refers, ↓reduceIte] at refs
      cases refs
    | false =>
      rw [List.filterMap_cons] at refs
      simp only [refers, Bool.false_eq_true, ↓reduceIte] at refs
      obtain ⟨ps, argued, acts_, values⟩ := parts_argued params as rest more refs
      refine ⟨(n, acts, v) :: ps, .cons gives argued, ?_, ?_⟩
      · simp only [argumentActs, List.flatMap_cons] at acts_ ⊢
        rw [acts_]
      · rw [List.filterMap_cons]
        simp only [Bool.false_eq_true, ↓reduceIte, values, List.map_cons]

/-- What a start is given: its arguments' acts and names, in order. -/
theorem start_argued {caller : String} {rd : ActReads σ} {fuel : Nat} {e : Tree} {nm : String → String} {result site : String}
    {acts : List (Act σ)} {info : CallInfo σ} {g : String} {as : List (String × Tree)}
    (h : startCall prm sp src caller rd fuel e nm result site = some (acts, info)) (spawn : startedCall? prm src caller e = some (g, as)) :
    ∃ ps, Argued rd fuel nm as ps ∧ acts = argumentActs ps ∧ info.values = ps.map fun p => (p.1, p.2.2) := by
  unfold startCall at h
  rw [spawn] at h
  obtain ⟨⟨g', as'⟩, same, h⟩ := Option.bind_eq_some_iff.1 h
  cases same
  obtain ⟨decl, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨acts', info'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨none_, h⟩ := RootTypes.guarded h
  cases h
  unfold callInfoOf callInfoBy at made
  obtain ⟨parts, read, eq⟩ := Option.map_eq_some_iff.1 made
  cases eq
  obtain ⟨ps, argued, same, values⟩ := parts_argued _ _ _ read (List.isEmpty_iff.1 none_)
  exact ⟨ps, argued, same, values⟩

end Names

/-! ## The row's walk -/

section Row

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {strand : Strand SourcePt} {fn : SourceFn} {stmt : Tree} {rd : ActReads (R.setting src)}
  {fuel : Nat} {written : Tree → Tree} {nm : String → String}

variable (R src) in
/-- Each argument's name stands for the value the row gave it, under each valuation
`out` admits that covers the arrival. -/
def Stand (st : State (R.setting src)) (b : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (ps : List (String × List (Act (R.setting src)) × String)) (hs : List Held) : Prop :=
  ∀ (i : Nat) (p : String × List (Act (R.setting src)) × String) (h : Held), ps[i]? = some p → hs[i]? = some h →
    ∀ v, out v → CoversUnder (R.setting src) st b v →
    contentIn (evalAll (R.setting src) v st) (st.canon p.2.2) = some h

/-- The arguments of a call, evaluated one after another. -/
theorem does_args {Post : Store → List RowEvent → Control SourcePt → Prop}
    (row : Evaluates R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {as : List (String × Tree)}
    {ps : List (String × List (Act (R.setting src)) × String)} (argued : Argued rd fuel nm as ps) :
    (∀ z ∈ as, (∃ ak, z.2 = .node "atom" ak) ∧ (f.point.pos, written (atomExpr z.2)) ∈ typedExprs fn) →
    (∀ z ∈ as, borrowedOutright (atomExpr z.2) = none) →
    ∀ {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
      {acc : List RowEvent} {k : List Held → Row SourcePt},
      Along R src m prior s f st0 inputs done a held → OnEdge R src f st0 (done ++ argumentActs ps) →
      Stood R src m s f st0 strand
        (withAtoms (R.params src) (R.source src) f.readAct rd.names fuel (as.map (·.2)) k) acc done a →
      (∀ hs b out acc, Along R src m prior s f st0 inputs (done ++ argumentActs ps) b out →
        ActsTaken (R.setting src) (st0.applyAll done) (argumentActs ps) a b held out →
        Stood R src m s f st0 strand (k hs) acc (done ++ argumentActs ps) b →
        Stand R src (st0.applyAll (done ++ argumentActs ps)) b out ps hs →
        Does strand.reach Post (R.SiteReached src) (k hs) b.store acc) →
      Does strand.reach Post (R.SiteReached src)
        (withAtoms (R.params src) (R.source src) f.readAct rd.names fuel (as.map (·.2)) k) a.store acc := by
  induction argued with
  | nil =>
    intro _ _ done a held acc k along _ stood finish
    have none_ : done ++ argumentActs ([] : List (String × List (Act (R.setting src)) × String)) = done :=
      List.append_nil done
    refine finish [] a held acc (none_.symm ▸ along) (.nil _ _ _) (none_.symm ▸ stood) ?_
    intro i p h at_
    simp at at_
  | @cons n t acts x as ps gives argued ih =>
    intro inside unborrowed done a held acc k along edge stood finish
    obtain ⟨⟨ak, eq⟩, typed⟩ := inside _ List.mem_cons_self
    have eq : t = .node "atom" ak := eq
    subst eq
    have all : done ++ argumentActs ((n, acts, x) :: ps) = (done ++ acts) ++ argumentActs ps := by
      rw [argumentActs, List.flatMap_cons, ← List.append_assoc]
    rw [all] at edge finish
    have stood : Stood R src m s f st0 strand
        (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) fun v =>
          withAtoms (R.params src) (R.source src) f.readAct rd.names fuel (as.map (·.2)) fun vs => k (v :: vs))
        acc done a := stood
    show Does strand.reach Post (R.SiteReached src)
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) fun v =>
        withAtoms (R.params src) (R.source src) f.readAct rd.names fuel (as.map (·.2)) fun vs => k (v :: vs))
      a.store acc
    refine does_atom row typed gives along edge.before stood
      (fun borrow => absurd (unborrowed _ List.mem_cons_self) borrow) fun h b out acc along1 taken1 stood1 value => ?_
    refine ih (fun z mem => inside z (List.mem_cons_of_mem _ mem))
      (fun z mem => unborrowed z (List.mem_cons_of_mem _ mem)) along1 edge stood1
      fun hs b' out' acc along2 taken2 stood2 values => ?_
    have split : st0.applyAll (done ++ acts) = (st0.applyAll done).applyAll acts := State.applyAll_append _ _ _
    refine finish (h :: hs) b' out' acc along2 (taken1.append (by rw [← split]; exact taken2)) stood2 ?_
    intro i p h' at_ there
    cases i with
    | succ i => exact values i p h' at_ there
    | zero =>
      have at_ : some (n, acts, x) = some p := at_
      have there : some h = some h' := there
      cases at_
      cases there
      have formed : st0.actsFormed (done ++ acts) = true ∧
          (st0.applyAll (done ++ acts)).actsFormed (argumentActs ps) = true := by
        obtain ⟨after, mem⟩ := edge
        have both := row.formed _ after mem
        rw [actsFormed_append, Bool.and_eq_true] at both
        exact both
      rw [State.applyAll_append st0 (done ++ acts)]
      exact rootless_kept row.laws taken2 (acts_wellFormed row.laws row.wellFormed formed.1) formed.2 argued.rootless
        value

/-! ## What the started function is given -/

/-- An argument of a formed start is a value of the state, of its parameter's type. -/
theorem argument_value {σ : StateSetting} {info : CallInfo σ} {st : State σ} (formed : info.argumentsFormed st = true)
    {y x : String} (mem : (y, x) ∈ info.values) {ty : σ.Ty} (param : (y, ty) ∈ info.ctx.params)
    (plain : (σ.referent ty).isSome = false) : st.isVal (st.canon x) = true ∧ (info.values.map (·.1)).Nodup ∧
      ∃ t, RootTypes.valueTy st x = some t ∧ σ.sameTy ty t = true := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, keys⟩, _⟩, _⟩, args⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have one := List.all_eq_true.1 args _ param
  have one : ((if (σ.referent ty).isSome then info.refs else info.values).lookup y).any (fun v =>
    st.readsVal v && (st.tyOf (st.canon v)).any (σ.sameTy ty)) = true := one
  have nodup : (info.values.map (·.1)).Nodup := (List.nodup_append.1 (of_decide_eq_true keys)).1
  rw [plain] at one
  simp only [Bool.false_eq_true, ↓reduceIte] at one
  rw [StateProof.Bounds.lookup_mem_nodup _ nodup mem] at one
  simp only [Option.any_some, Bool.and_eq_true] at one
  exact ⟨one.1, nodup, (Option.any_eq_true _ _).1 one.2⟩

/-- A start gives the function it starts what its row evaluated the arguments to,
where the state's one start is that of these arguments. -/
theorem start_gives (laws : StateLaws (R.setting src)) (accepts : R.Accepts src) (wf : st0.WellFormed = true)
    {as : List (String × Tree)} {ps : List (String × List (Act (R.setting src)) × String)}
    (argued : Argued rd fuel nm as ps) {b : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (along : Along R src m prior s f st0 inputs (argumentActs ps) b out) {hs : List Held}
    (stand : Stand R src (st0.applyAll (argumentActs ps)) b out ps hs)
    (formed : st0.actsFormed (argumentActs ps) = true) {info : CallInfo (R.setting src)}
    (values : info.values = ps.map fun p => (p.1, p.2.2))
    (alone : ∀ acts info', (SPt.of f.point, acts, info') ∈ (R.symbolic src).starts →
      acts = argumentActs ps ∧ info' = info)
    (plain : ∀ {y x : String}, (y, x) ∈ info.values →
      ∃ ty, (y, ty) ∈ info.ctx.params ∧ ((R.setting src).referent ty).isSome = false)
    (at_ : m.strand? s = some strand) {t : Store} {events : List RowEvent} {entry next : SourcePt} {dest : Option Place}
    {rel : Option (Owned → List ObjId)}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok t events (.start entry ((as.map (·.1)).zip hs) dest next rel)) :
    R.StartGives src m s f (st0.applyAll (argumentActs ps)) out := by
  intro strand' store evs entry' args dest' next' rel' found ran' acts info' given y x h mem passed v holds
  obtain rfl := Option.some.inj (at_.symm.trans found)
  obtain ⟨_, _, eq⟩ := RowResult.ok.inj (ran.symm.trans ran')
  injection eq with _ same _ _ _
  subst same
  obtain ⟨rfl, rfl⟩ := alone acts info' given
  obtain ⟨ty, param, refers⟩ := plain mem
  obtain ⟨s0, state0, args⟩ := StartsPrecede.start_formed accepts given
  obtain rfl : s0 = st0 := Option.some.inj (state0.symm.trans along.state)
  obtain ⟨value, nodup, _⟩ := argument_value args mem param refers
  rw [values] at mem nodup
  obtain ⟨p, inside, eq⟩ := List.mem_map.1 mem
  cases eq
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.1 inside
  obtain ⟨j, there⟩ := List.mem_iff_getElem?.1 passed
  obtain ⟨name, given_⟩ := List.getElem?_zip_eq_some.1 there
  have name : (ps.map (·.1))[j]? = some p.1 := by rw [← argued.names]; exact name
  have nodup : (ps.map (·.1)).Nodup := by
    rw [List.map_map] at nodup
    exact nodup
  have first : (ps.map (·.1))[i]? = some p.1 := by rw [List.getElem?_map, here]; rfl
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 first
  obtain rfl : i = j := (List.Nodup.getElem?_inj lt nodup).mp (first.trans name.symm)
  have some_ : argumentActs ps ≠ [] := by
    intro none_
    obtain ⟨t', nm', gives⟩ := argued.each inside
    exact atom_acts gives (List.flatMap_eq_nil_iff.1 none_ p inside)
  exact value_everywhere laws along.taken some_ wf formed value (stand i p h here given_) v holds

end Row

end FormsProof

end Kernel
