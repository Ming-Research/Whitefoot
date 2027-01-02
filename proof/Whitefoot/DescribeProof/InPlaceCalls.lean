module

public import Whitefoot.DescribeProof.PassedRows
public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.DescribeProof.CallPoints
public import Whitefoot.DescribeProof.ClauseReads.Invariants
public import Whitefoot.DescribeProof.ExitReads
public import Whitefoot.DescribeProof.PointEdges
public import Whitefoot.StateProof.CallWrites.Roots

/-!
# What a call that a row makes in place is to its caller (part L8, #1995)

A row that carries a call out itself passes the operation values, so the call
has no reference parameter (`refs_none`): it writes no place of its caller
(`places_none`), and what its return reads of the caller's store is what the
arguments left there. The arrival after the call is then the one its arguments
are evaluated at, with the history of the machine in which the call ended
(`returned_values`).

What the operation gives is the declared result's where the callee's
requirements hold of the operands (`RowsRead.supplied`). The caller's judgment
derives them in its state, and they hold in the callee's frame as they do at a
call that enters a body (`EntryFrame.handed_holds`), so the postconditions and
the invariants hold in the frame of the return (`supplied_holds`).

`kept` puts the two together at the row: the caller has an arrival after the
call that is `StoreKept`, with what the call guarantees (`ResultGiven`).
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open _root_.Kernel.DescribeProof.Formed

section Values

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation} {a : ArrivalAt σ}
  {params : List (RootEntry σ.toRelSetting)} {ws : List Owned}

/-! ## A call that is passed values only -/

/-- Each parameter that holds one of a list of values holds a value. -/
theorem values_owned (helds : params.map (·.held) = ws.map Held.owned) : ∀ e ∈ params, ∃ w, e.held = .owned w := by
  intro e he
  have mem : e.held ∈ ws.map Held.owned := helds ▸ List.mem_map_of_mem he
  obtain ⟨w, _, eq⟩ := List.mem_map.mp mem
  exact ⟨w, eq.symm⟩

/-- A parameter that holds a value is passed one, by a name of the caller's
state, and its type has no referent. -/
theorem value_passed (formed : info.argumentsFormed st = true) (args : ReturnArgs σ st info v params)
    (owned : ∀ e ∈ params, ∃ w, e.held = .owned w) {e : RootEntry σ.toRelSetting} (he : e ∈ params) :
    σ.referent e.ty = none ∧ ∃ x w, info.values.lookup e.name = some x ∧ e.held = .owned w ∧
      contentIn (evalAll σ v st) (st.canon x) = some e.held ∧ st.tyOf (st.canon x) = some e.ty := by
  obtain ⟨w, held⟩ := owned e he
  constructor
  · obtain ⟨y, g⟩ := (EntryFrame.given formed args).2 e he
    rcases g.kind with ⟨plain, _⟩ | ⟨_, _, ⟨p, ks, eq⟩ | ⟨b, es, ks, eq⟩⟩
    · exact plain
    · rw [held] at eq
      cases eq
    · rw [held] at eq
      cases eq
  · rcases (args.2.2 e he).2 with one | ⟨_, _, _, _, _, _, ⟨p, ks, eq⟩ | ⟨b, es, ks, eq⟩⟩
    · exact one
    · rw [held] at eq
      cases eq
    · rw [held] at eq
      cases eq

/-- A call whose parameters all hold values passes no reference. -/
theorem refs_none (formed : info.argumentsFormed st = true) (args : ReturnArgs σ st info v params)
    (owned : ∀ e ∈ params, ∃ w, e.held = .owned w) : info.refs = [] := by
  have names := (EntryFrame.given formed args).1
  have distinct : (params.map (·.name)).Nodup := (List.nodup_cons.1 args.2.1).2
  have listed : ∀ x ∈ params.map (·.name), x ∈ info.values.map (·.1) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, y, _, passed, _⟩ := value_passed formed args owned he
    exact List.mem_map.2 ⟨_, StateProof.mem_of_lookup _ passed, rfl⟩
  have short := distinct.length_le_of_subset listed
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, count⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  have count : (info.values.map (·.1) ++ info.refs.map (·.1)).length = info.contract.params.length := beq_iff_eq.1 count
  rw [← names, List.length_append] at count
  have none_ : (info.refs.map (·.1)).length = 0 := by omega
  exact List.map_eq_nil_iff.1 (List.length_eq_zero_iff.1 none_)

theorem writes_none (refs : info.refs = []) : callWrites σ info st.canon = [] := by
  unfold callWrites
  rw [List.filterMap_eq_nil_iff]
  intro w _
  simp [CallInfo.actualWrite, refs]

/-- A call that passes no reference writes no place of its caller. -/
theorem places_none (refs : info.refs = []) (v : SValuation) (s : Store) : callPlaces σ st info v s = [] := by
  simp [callPlaces, writes_none refs]

/-! ## The parameters under each valuation -/

/-- Two lists of entries with the same names and types that hold the same are
alike entry by entry. -/
theorem entries_alike : ∀ {ps qs : List (RootEntry σ.toRelSetting)},
    ps.map (fun e => (e.name, e.ty)) = qs.map (fun e => (e.name, e.ty)) → ps.map (·.held) = qs.map (·.held) →
    ∀ e ∈ ps, ∃ e' ∈ qs, e'.name = e.name ∧ e'.ty = e.ty ∧ e'.held = e.held
  | [], _, _, _ => fun _ he => absurd he List.not_mem_nil
  | _ :: _, [], named, _ => by cases named
  | p :: ps, q :: qs, named, held => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at named held
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨q, List.mem_cons_self, named.1.1.symm, named.1.2.symm, held.1.symm⟩
    · obtain ⟨e', mem, same⟩ := entries_alike named.2 held.2 e he
      exact ⟨e', List.mem_cons_of_mem _ mem, same⟩

/-- What a call is given is said of its parameters' names, types and contents
alone. -/
theorem args_alike {params' : List (RootEntry σ.toRelSetting)} (args : ReturnArgs σ st info v params')
    (named : params.map (fun e => (e.name, e.ty)) = info.ctx.params)
    (held : params.map (·.held) = params'.map (·.held)) : ReturnArgs σ st info v params := by
  have both := named.trans args.1.symm
  have names : params.map (·.name) = params'.map (·.name) := by
    have h := congrArg (List.map Prod.fst) both
    rw [List.map_map, List.map_map] at h
    exact h
  refine ⟨named, by rw [names]; exact args.2.1, fun e he => ?_⟩
  obtain ⟨e', mem, name, ty, same⟩ := entries_alike both held e he
  have one := args.2.2 e' mem
  rwa [name, ty, same] at one

/-- The operands are of the parameters' types. -/
theorem operands_typed : ∀ {params : List (RootEntry σ.toRelSetting)} {ws : List Owned},
    params.map (·.held) = ws.map Held.owned → (∀ e ∈ params, typedHeld σ e.held e.ty = true) →
    TypedAs σ (params.map (·.ty)) ws
  | [], [], _, _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | [], _ :: _, helds, _ => by cases helds
  | _ :: _, [], helds, _ => by cases helds
  | e :: params, w :: ws, helds, typed => by
    simp only [List.map_cons, List.cons.injEq] at helds
    obtain ⟨length, each⟩ := operands_typed helds.2 fun x hx => typed x (List.mem_cons_of_mem _ hx)
    refine ⟨by simpa using length, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · have one := typed e List.mem_cons_self
      rw [helds.1] at one
      exact (Bool.and_eq_true_iff.1 one).2
    · exact each p hp

/-! ## The comparison of the arguments -/

theorem foldl_keeps {α β γ : Type} (g : β → γ) (f : β → α → β) : ∀ (l : List α) (b : β),
    (∀ b, ∀ x ∈ l, g (f b x) = g b) → g (l.foldl f b) = g b
  | [], _, _ => rfl
  | x :: l, b, h => (foldl_keeps g f l (f b x) fun b y hy => h b y (List.mem_cons_of_mem _ hy)).trans
      (h b x List.mem_cons_self)

/-- A signature without reference parameters has no formal referent. -/
theorem entryRoots_known {sig : EntrySig σ} (plain : ∀ p ∈ sig.params, p.2.2 = false) :
    (entryRoots σ sig).known = [] := by
  unfold entryRoots
  refine foldl_keeps State.known _ _ _ fun b p hp => ?_
  obtain ⟨x, ty, isRef⟩ := p
  have value : isRef = false := plain _ hp
  subst value
  show ((b.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x)).known = b.known
  exact StateProof.Extend.addNode_known b _ _ _

theorem compared_none (accesses : info.valueAccesses = []) (plain : ∀ p ∈ info.ctx.params, σ.referent p.2 = none)
    (s : Store) : callCompared σ st info v s params = true := by
  have known := entryRoots_known (sig :=
      { fn := info.callee, contract := info.contract, ctx := info.ctx,
        params := info.ctx.params.map fun (x, ty) => (x, ty, (σ.referent ty).isSome) }) fun p hp => by
    obtain ⟨⟨x, ty⟩, mem, rfl⟩ := List.mem_map.1 hp
    show (σ.referent ty).isSome = false
    rw [plain _ mem]
    rfl
  unfold callCompared
  simp only [accesses, List.mapM_nil, comparedApart, comparisonParts, known] <;> rfl

/-! ## The store the arguments leave -/

/-- The store of an arrival that a state covers holds, at what the state
observes, contents of the types the state gives. -/
theorem covered_typed (laws : StateLaws σ) (hw : st.WellFormed = true) (rooted : st.formalsRooted = true)
    (hc : CoversUnder σ st a v) : StoreTyped σ st a := by
  refine List.all_eq_true.2 fun x hx => ?_
  obtain ⟨r, ver⟩ := x
  have isVer := ExitProof.roots_isVer hw (r, ver) hx
  obtain ⟨p, at_, agree⟩ := hc.2.2.2.1 (r, ver) hx
  dsimp only at at_ agree isVer ⊢
  rw [isVer, Bool.true_and]
  unfold RootAgreement at agree
  cases formal : st.formal? r with
  | none =>
    simp only [formal] at agree
    dsimp only
    rw [at_, Option.bind_some]
    cases held : a.store.get? p with
    | none => rfl
    | some h =>
      obtain ⟨ty, typed⟩ := StateProof.tyOf_of_has (StateProof.has_of_isVer isVer)
      rw [Option.all_some, typed, Option.any_some]
      exact agree.2.1 h ty held typed
  | some d =>
    simp only [formal] at agree
    obtain ⟨c, ty, parts⟩ := StateProof.Iterations.formalParts_of laws agree
    obtain ⟨captured, index⟩ := StateProof.CallWrites.formal_frame hc rooted hx formal parts
    dsimp only
    rw [captured, parts.verTy]
    refine List.all_eq_true.2 fun part mem => ?_
    unfold observed observedEach at mem
    rw [index] at mem
    obtain ⟨ps, listed, inside⟩ := List.mem_flatten.1 mem
    exact parts.typed ps listed part inside

/-! ## The operation's row -/

/-- The operands of a call that passes values only are those values, of the
parameters' types, in the caller's state as in its store. -/
theorem operands_same (s : Store) {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} :
    ∀ {ps : List (RootEntry σ.toRelSetting)}, (∀ e ∈ ps, ∃ x w, info.values.lookup e.name = some x ∧
        e.held = .owned w ∧ contentIn memo (st.canon x) = some e.held ∧ tyOf (st.canon x) = some e.ty) →
      (((ps.map (·.name)).filterMap fun x => (info.values.lookup x).map fun y => TableOperand.value (st.canon y)).mapM
          (TableOperand.operand σ v memo tyOf)) = ps.mapM (storeOperand σ s)
  | [], _ => rfl
  | e :: ps, h => by
    obtain ⟨x, w, passed, held, content, type⟩ := h e List.mem_cons_self
    have rest := operands_same s (ps := ps) fun e he => h e (List.mem_cons_of_mem _ he)
    have one : TableOperand.operand σ v memo tyOf (.value (st.canon x)) = some (e.ty, w) := by
      simp only [TableOperand.operand, type, contentValue, content, held]
    have other : storeOperand σ s e = some (e.ty, w) := by
      unfold storeOperand
      rw [held]
    simp only [List.map_cons, List.filterMap_cons, passed, Option.map_some, List.mapM_cons, one, other, rest]

/-- Without a reference argument the table has no window to update. -/
theorem windows_none (refs : info.refs = []) (st : State σ) (op : String) :
    (tableCall st info op).windows = [] := by
  unfold TableCall.windows
  rw [List.filterMap_eq_nil_iff.2]
  · rfl
  · intro o ho
    obtain ⟨x, _, eq⟩ := List.mem_filterMap.1 ho
    rw [refs, List.lookup_nil] at eq
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    rfl

/-- The row gives the same at the operands of the state's versions as at the
store's. -/
theorem row_agrees (formed : info.argumentsFormed st = true) (args : ReturnArgs σ st info v params)
    (owned : ∀ e ∈ params, ∃ w, e.held = .owned w) (a a' : ArrivalAt σ) : rowAgrees σ st info v a a' params = true := by
  have refs := refs_none formed args owned
  have names := (EntryFrame.given formed args).1
  unfold rowAgrees
  cases row : σ.rowOp info.callee with
  | none => rfl
  | some op =>
    rw [Option.all_some]
    have operands : (tableCall st info op).operands = (params.map (·.name)).filterMap fun x =>
        (info.values.lookup x).map fun y => TableOperand.value (st.canon y) := by
      rw [names]
      simp only [tableCall, refs, List.lookup_nil]
    have same := operands_same (v := v) (st := st) (info := info) a.store (memo := evalAll σ v st) (tyOf := st.tyOf)
      (ps := params) fun e he => (value_passed formed args owned he).2
    have gives : (tableCall st info op).gives σ v (evalAll σ v st) st.tyOf = storeGives σ op a.store params := by
      unfold TableCall.gives storeGives
      rw [operands, same]
      rfl
    have windows := windows_none refs st op
    dsimp only
    rw [gives, windows]
    cases given : storeGives σ op a.store params with
    | none => rfl
    | some g => simp

/-! ## The return -/

/-- With no substituted writes, only the history changes. This applies
also to calls with read-only references, whose comparison and sources
are established separately. -/
theorem returned_unchanged (typed : StoreTyped σ st a) (folds : StoresFold a)
    (writes : callWrites σ info st.canon = [])
    (compared : callCompared σ st info v a.store params = true)
    {result : RootEntry σ.toRelSetting} {history : σ.History}
    (executed : rowExecuted σ info.callee params result a.store a.store = true)
    (agrees : rowAgrees σ st info v a { a with history } params = true)
    (sources : CallReadSources σ st info v (returnFrame σ params result a.store a.store history)) :
    CallReturned σ st info v a { a with history } params result := by
  have places : callPlaces σ st info v a.store = [] := by simp [callPlaces, writes]
  refine ⟨⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, compared, fun _ _ => rfl, ?_, ?_, ?_, sources, typed,
    fun x ty k hk => (folds x ty k hk).1, executed, agrees⟩
  · rw [writes]
    exact fun _ h => absurd h List.not_mem_nil
  · rw [places]
    refine List.all_eq_true.2 fun x _ => ?_
    obtain ⟨r, ver⟩ := x
    dsimp only
    cases st.formal? r <;> simp
  · rw [places]
    refine List.all_eq_true.2 fun x hx => ?_
    have one := List.all_eq_true.1 (show st.roots.all _ = true from typed) x hx
    obtain ⟨r, ver⟩ := x
    dsimp only at one ⊢
    cases formal : st.formal? r with
    | none => rfl
    | some d =>
      rw [formal] at one
      rw [Option.all_some]
      dsimp only at one ⊢
      cases captured : a.capture d with
      | none => simp [captured] at one
      | some h =>
        cases type : st.tyOf ver with
        | none => simp [captured, type] at one
        | some ty =>
          refine List.all_eq_true.2 fun part _ => ?_
          cases physicalObservation h part with
          | none => simp
          | some z =>
            simp only [Option.all_some, List.any_nil, Bool.false_or, Bool.or_eq_true]
            right
            unfold partAlike
            refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun _ _ => beq_self_eq_true _, ?_⟩
            split
            · exact beq_self_eq_true _
            · split
              · exact beq_self_eq_true _
              · exact decide_eq_true rfl

/-- Both host and operation calls check the formal roots before
evaluating the declared effects. -/
theorem arguments_rooted (formed : info.argumentsFormed st = true) : st.formalsRooted = true := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  exact formed.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

/-- A call that passes values only has no range argument, so no clause of it
reads a count one captured. -/
theorem values_uncounted (formed : info.argumentsFormed st = true) (args : ReturnArgs σ st info v params)
    (owned : ∀ e ∈ params, ∃ w, e.held = .owned w) (u : ReadUse) : info.capturedCount u = false := by
  apply Bool.eq_false_iff.mpr
  intro count
  have kind := (Bool.and_eq_true_iff.mp count).2
  unfold EntrySig.captures CallInfo.sig at kind
  obtain ⟨_, listed, yes⟩ := List.any_eq_true.mp kind
  obtain ⟨⟨x, ty⟩, param, rfl⟩ := List.mem_map.mp listed
  rw [← args.1] at param
  obtain ⟨e, he, eq⟩ := List.mem_map.mp param
  cases eq
  have noRef := (value_passed formed args owned he).1
  simp [noRef] at yes

/-- A call that passes values only leaves its caller the arrival its arguments
are evaluated at, with any history: it wrote nothing there. -/
theorem returned_values (laws : StateLaws σ) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v)
    (folds : StoresFold a) (formed : info.argumentsFormed st = true) (accesses : info.valueAccesses = [])
    (args : ReturnArgs σ st info v params) (owned : ∀ e ∈ params, ∃ w, e.held = .owned w)
    {result : RootEntry σ.toRelSetting} {history : σ.History}
    (executed : rowExecuted σ info.callee params result a.store a.store = true)
    (reads : ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
      info.capturedCount u = false → u.available σ (returnFrame σ params result a.store a.store history)) :
    CallReturned σ st info v a { a with history } params result := by
  have refs := refs_none formed args owned
  have rooted := arguments_rooted formed
  have writes := writes_none (st := st) refs
  have typed := covered_typed laws hw rooted hc
  have plain : ∀ p ∈ info.ctx.params, σ.referent p.2 = none := by
    intro p hp
    rw [← args.1] at hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact (value_passed formed args owned he).1
  refine returned_unchanged typed folds writes (compared_none accesses plain _) executed
    (row_agrees formed args owned _ _) ?_
  · intro s tag mem u hu
    refine Or.inl ⟨reads s tag mem u hu (values_uncounted formed args owned u), fun _ _ r passed => ?_⟩
    rw [refs] at passed
    cases passed

/-! ## What the operation's result is -/

/-- The callee's frame where the operation runs, over the caller's store, is
what the call hands over: values alone. -/
theorem handed_values (formed : info.argumentsFormed st = true) (args : ReturnArgs σ st info v params)
    (owned : ∀ e ∈ params, ∃ w, e.held = .owned w) (result : RootEntry σ.toRelSetting) (history : σ.History) :
    EntryFrame.Handed st info v a params
      { returnFrame σ params result a.store a.store history with roots := params } where
  args
  bound := rfl
  now := rfl
  entry := rfl
  only := fun x hx => by
    obtain ⟨b, look⟩ := Option.isSome_iff_exists.1 hx
    have look : params.find? (·.name == x) = some b := look
    exact List.mem_map.2 ⟨b, List.mem_of_find?_eq_some look, by simpa using List.find?_some look⟩
  looks := fun e he => ⟨e.root, FormsProof.lookup_named (List.nodup_cons.1 args.2.1).2 he, fun refers => by
    rw [(value_passed formed args owned he).1] at refers
    cases refers⟩
  source := fun e he r rty _ referent => by
    rw [(value_passed formed args owned he).1] at referent
    cases referent
  captured := fun e he rty referent => by
    rw [(value_passed formed args owned he).1] at referent
    cases referent
  counted := fun e he => by
    obtain ⟨w, held⟩ := owned e he
    rw [held]
    exact True.intro

/-- Apply the row reading at the actual operands once its entry clauses
hold. This step is independent of the derivation that established them. -/
theorem supplied_of_entry {src : Source} {prm : RowParams} {sp : SourceStateParams σ} (rows : RowsRead src prm sp)
    (folds : StoresFold a) (formed : info.argumentsFormed st = true)
    {d : DeclaredFn σ} (declared : sp.declared info.callee = some d) (none_ : src.fn? info.callee = none)
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (resultTy : info.resultTy = d.resultTy)
    (args : ReturnArgs σ st info v params) {targs : List String} {ws : List Owned} {r : Owned}
    (helds : params.map (·.held) = ws.map Held.owned) (ran : prm.operation info.callee targs ws = .ok r)
    (typed : σ.typed r d.resultTy = true) (root : Root) (history : σ.History)
    (holds : ∀ clause ∈ entryClauses σ (d.sig info.callee),
      Holds σ.toRelSetting { entry := a.store, now := a.store, history, roots := params } clause) :
    let result : RootEntry σ.toRelSetting :=
      { name := info.contract.result, root, held := .owned r, ty := info.resultTy }
    ResultEntry σ info result ∧
      PostconditionsAtReturn σ info (returnFrame σ params result a.store a.store history) ∧
      InvariantsAtReturn σ info (returnFrame σ params result a.store a.store history) ∧
      rowExecuted σ info.callee params result a.store a.store = true := by
  intro result
  have owned := values_owned helds
  have entry : ResultEntry σ info result := ⟨rfl, rfl, r, rfl, by rw [resultTy]; exact typed⟩
  have plain : ∀ x, ((d.sig info.callee).params.any fun (y, _, r) => y == x && r) = false := by
    intro x
    refine List.any_eq_false.2 fun p hp => ?_
    obtain ⟨⟨y, ty⟩, mem, rfl⟩ := List.mem_map.1 hp
    rw [← ctx, ← args.1] at mem
    obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
    cases eq
    have value := (value_passed formed args owned he).1
    dsimp only
    rw [value]
    simp
  refine ⟨entry, rows.supplied info d declared none_ contract ctx resultTy targs ws r params result a.store history ran
    (args.1.trans (by rw [ctx])) helds (fun e he => (args.2.2 e he).1) entry rfl
    (fun x ty k hk => ⟨rfl, (folds x ty k hk).2⟩)
    (fun s hs => holds s (List.mem_append_left _ hs)) fun x c mem => ?_⟩
  refine holds _ (List.mem_append_right _ ?_)
  unfold entryInvariants
  refine List.mem_map.2 ⟨(x, c, .requirement), List.mem_filter.2 ⟨mem, rfl⟩, ?_⟩
  dsimp only
  rw [plain x]
  rfl

/-- What the operation gives is of the declared result's type, and the callee's
postconditions and invariants hold of it: its requirements hold of the operands
where the caller's judgment derives them. -/
theorem supplied_holds {src : Source} {prm : RowParams} {sp : SourceStateParams σ} (rows : RowsRead src prm sp)
    (laws : StateLaws σ) (read : EntryFrame.Read σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v) (folds : StoresFold a)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (apart : st.bindingsApart (st.names.map (·.1)) = true) (formed : info.argumentsFormed st = true)
    (derived : rejectAt (stateDerivation σ derives) (callArgView st info).1 info.site
      (info.owed (callArgView st info).2) = none)
    {d : DeclaredFn σ} (declared : sp.declared info.callee = some d) (none_ : src.fn? info.callee = none)
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (resultTy : info.resultTy = d.resultTy)
    (signature : (d.sig info.callee).formed = true)
    (args : ReturnArgs σ st info v params) {targs : List String} {ws : List Owned} {r : Owned}
    (helds : params.map (·.held) = ws.map Held.owned) (ran : prm.operation info.callee targs ws = .ok r)
    (typed : σ.typed r d.resultTy = true) (root : Root) (history : σ.History) :
    let result : RootEntry σ.toRelSetting :=
      { name := info.contract.result, root, held := .owned r, ty := info.resultTy }
    ResultEntry σ info result ∧
      PostconditionsAtReturn σ info (returnFrame σ params result a.store a.store history) ∧
      InvariantsAtReturn σ info (returnFrame σ params result a.store a.store history) ∧
      rowExecuted σ info.callee params result a.store a.store = true := by
  intro result
  have owned := values_owned helds
  have entered : EntryFrame.Entered (d.sig info.callee) info := by
    refine ⟨signature, ?_, congrArg (·.params) contract, congrArg (·.requires) contract, fun x c mem => by rw [ctx]; exact mem⟩
    show (d.ctx.params.map fun (x, ty) => (x, ty, (σ.referent ty).isSome)).map _ = _
    rw [List.map_map, ctx]
    exact List.map_id _
  have holds := EntryFrame.handed_holds laws read sound hw hc folds stand apart formed entered derived
    (handed_values formed args owned result history)
  exact supplied_of_entry rows folds formed declared none_ contract ctx resultTy args helds ran
    typed root history holds

end Values

/-! ## The point of the row -/

section Rows

variable {Q : Type} {mk : SourcePt → List Passed → Q} {prm : RowParams} {src : Source} {info : PosLookup}
  {pt : SourcePt} {act : ActId} {r : StrandReach} {s store : Store} {acc events : List RowEvent}

theorem stmtRow_joins {f : SourceFn} {pi : PosInfo} {c : Control Q} (five : pt.phase = 5)
    (ran : execRow r (stmtRow mk prm src info pt act f pi) s acc = .ok store events c) :
    ∃ dest next, c = .joinOne dest next := by
  simp only [stmtRow, five, show ¬ leavePhase 0 ≤ 5 from by decide, ↓reduceIte] at ran
  split at ran
  · simp only [execRow] at ran
    cases ran
    exact ⟨_, _, rfl⟩
  · simp only [execRow] at ran
    cases ran

/-- The row at a join's phase joins a started call. -/
theorem sourceRow_joins {c : Control Q} (five : pt.phase = 5)
    (ran : execRow r (sourceRowWith mk prm src info pt act) s acc = .ok store events c) :
    ∃ dest next, c = .joinOne dest next := by
  have quiet : ∀ (why : String), execRow r (Row.outside why : Row Q) s acc ≠ .ok store events c := by
    intro why is
    simp only [execRow] at is
    cases is
  unfold sourceRowWith at ran
  split at ran
  · exact absurd ran (quiet _)
  · exact absurd ran (quiet _)
  · split at ran
    · exact absurd ran (quiet _)
    · rename_i pi _
      have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := by
        rw [listStage_eq]
        dsimp only
        repeat' first
          | with_reducible rfl
          | (exfalso
             omega)
          | split
      rw [stage] at ran
      dsimp only at ran
      split at ran
      · exact stmtRow_joins five ran
      · rw [ite_eq_right (show ¬ pt.phase = 0 by omega)] at ran
        exact stmtRow_joins (by
          show (if pt.phase = afterPartMove then 0 else pt.phase) = 5
          rw [five]
          rfl) ran

end Rows

section Source

variable {R : Reader} {src : SourceProgram}

/-- What the code says of a continuation: an edge of the point has the call. -/
theorem continuation_edge (reads : R.Reads src) {q p : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p before info after) :
    ∃ f ∈ (R.source src).fns, ∃ e, (e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
        e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) ∧ p = SPt.of e.src ∧ before = e.acts ∧
      ∃ c, e.call = some c ∧ info = c.info := by
  have listed := into_mem into fun _ _ is => nomatch is
  rw [symbolic_table] at listed
  obtain ⟨f, hf, listed⟩ := List.mem_flatMap.1 listed
  obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads f hf
  obtain ⟨e, he, at_, acts, called⟩ := CallEdges.table_call entry (table ▸ listed) rfl
  exact ⟨f, hf, e, he, at_, acts, called⟩

/-- An edge with a call or a start stands at a statement. -/
theorem edge_stands {f : SourceFn} {e : SymEdge (R.setting src)}
    (h : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f e.src) :
    ∃ s0, stmtAt f.body e.src.pos = some s0 := by
  cases stands : stmtAt f.body e.src.pos with
  | some s0 => exact ⟨s0, rfl⟩
  | none =>
    unfold symEdgesOf at h
    simp only [stands] at h
    exact absurd h List.not_mem_nil

/-- Argument evaluation places no root. At the join of a started call,
the arguments were evaluated at launch, so the edge has no such acts. -/
theorem before_rootless (reads : R.Reads src) {q p : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p before info after) :
    Rootless before := by
  obtain ⟨_, _, e, he, _, rfl, c, called, _⟩ := continuation_edge reads into
  have here := (edge_from he).1
  obtain ⟨_, stands⟩ := edge_stands here
  have call : e.call ≠ none := by rw [called]; exact Option.some_ne_none _
  rcases CallEdges.symEdges_sited stands here (.inl call) with
      ⟨_, _, _, _, _, _, _, measure, _, _, _, _, _, _, _, _, _, _, _, _, _, made, _, read⟩ | ⟨_, _, empty⟩ | ⟨_, _, _, _, _, ⟨_, measure⟩, _, x, sited, _, same, acts⟩ |
      ⟨_, _, _, stage⟩
  · exact (CallEdges.given_of measure (CallEdges.declared_tail made).1 read.1).rootless
  · rw [empty]
    exact rootless_nil
  · rw [called] at same
    obtain ⟨c', hc, _⟩ := Option.map_eq_some_iff.1 same
    rw [← acts call]
    rcases sited.1 c' hc with ⟨five, _⟩ | ⟨_, dc, making, read⟩
    · cases five
    · exact (read.given measure making).rootless
  · obtain ⟨_, dc, _, _, given⟩ := (CallEdges.symEdges_stage stands stage here).2.1 c called
    exact given.rootless

/-- The acts of a continuation evaluate the arguments of a call its point's edge
makes, but at the join of a started call. -/
theorem continuation_scoped (reads : R.Reads src) {q p : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (five : p.phase ≠ 5) : ∃ f ∈ (R.source src).fns, p.fn = f.name ∧ ∃ names dc,
      FormsProof.ScopeOwn names ∧ CallEdges.GivenBy (R.params src) (R.source src) names (selectedReferent ((R.params src).storage (R.source src)) f p.pos) (R.stateParams src) dc before
        info := by
  obtain ⟨f, hf, e, he, at_, acts, c, called, given⟩ := continuation_edge reads into
  obtain ⟨here, named, caller⟩ := edge_from he
  rw [SPt.of_plain caller] at at_
  obtain ⟨s0, stands⟩ := edge_stands here
  subst at_
  have own := FormsProof.params_own reads hf
  refine ⟨f, hf, named, ?_⟩
  rcases CallEdges.symEdges_sited stands here (.inl (by rw [called]; exact Option.some_ne_none _)) with
    ⟨_, _, _, _, _, _, place, measure, scope, _, _, _, _, _, _, _, _, _, _, _, _, made, called', read⟩ | ⟨joins, _⟩ |
      ⟨_, _, _, _, _, ⟨place, measure⟩, ⟨_, scope, _⟩, x, sited, _, callEq, actsEq⟩ | ⟨_, _, _, stage⟩
  · rw [called] at called'
    cases called'
    have one := CallEdges.given_of measure (CallEdges.declared_tail made).1 read.1
    rw [place] at one
    rw [acts, given]
    refine ⟨_, _, ?_, one⟩
    rw [scope.names]
    exact EntryCalls.rowNames_own own _ s0
  · exact absurd joins five
  · rw [called] at callEq
    obtain ⟨c', called', infoEq⟩ := Option.map_eq_some_iff.1 callEq
    rcases sited.1 c' called' with ⟨joins, _⟩ | ⟨_, dc, making, read⟩
    · cases joins
    · rw [actsEq (by rw [called]; exact Option.some_ne_none _), infoEq] at read
      have one := read.given measure making
      rw [place] at one
      rw [acts, given]
      refine ⟨_, dc, ?_, one⟩
      rw [scope.names]
      exact EntryCalls.rowNames_own own _ s0
  · obtain ⟨_, dc, _, _, one⟩ := (CallEdges.symEdges_stage stands stage here).2.1 c called
    rw [acts, given]
    exact ⟨_, dc, EntryCalls.stageNames_own own _ _ _, one⟩

theorem continuation_by (reads : R.Reads src) {q p : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (five : p.phase ≠ 5) : ∃ f ∈ (R.source src).fns, p.fn = f.name ∧ ∃ names dc,
      CallEdges.GivenBy (R.params src) (R.source src) names (selectedReferent ((R.params src).storage (R.source src)) f p.pos) (R.stateParams src) dc before
        info := by
  obtain ⟨f, hf, name, names, dc, _, given⟩ := continuation_scoped reads into five
  exact ⟨f, hf, name, names, dc, given⟩

/-- What a call is given at its continuation is its callee's declaration's, and
the call owes its callee's requirements, but at the join of a started call. -/
theorem continuation_given (accepts : R.Accepts src) (reads : R.Reads src) {q p : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (five : p.phase ≠ 5) :
    CallEdges.Given (R.stateParams src) before info ∧ (p, before, info) ∈ (R.symbolic src).owedCalls := by
  constructor
  · obtain ⟨_, _, _, _, dc, one⟩ := continuation_by reads into five
    exact ⟨_, _, _, _, dc, one⟩
  · have mem := into_mem into fun _ _ is => nomatch is
    have reached : q ∈ topo (R.symbolic src).table :=
      (topo_spec _ (table_nodup R src reads)).2.2.2 _ mem fun d hd => table_fed R src accepts reads _ mem d hd
    refine List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨q, reached, ?_⟩, by simpa using five⟩)
    rw [into]

/-- What the reading of the source says of a call that a row makes in place. -/
theorem called_gives (reads : R.Reads src) {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {callee : String}
    {targs : List String} {store : Store} {events : List RowEvent} {r : Owned}
    (here : CalledInPlace R src m s f callee targs store events r) :
    (R.source src).fn? callee = none ∧ ∃ d, (R.stateParams src).declared callee = some d ∧
      (d.sig callee).formed = true ∧ ∀ (ws : List Owned) (r' : Owned),
        TypedAs (R.setting src) (d.ctx.params.map (·.2)) ws → (R.params src).operation callee targs ws = .ok r' →
          (R.setting src).typed r' d.resultTy = true := by
  obtain ⟨strand, fn, stmt, scope, fuel, e, k, _, found, read, first, ⟨dc, declared, runs, rfl, ck, kids, rfl⟩, _⟩ := here
  have mem : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  obtain ⟨none_, formed, _, typed⟩ := reads.rows.inPlace fn mem f.point stmt scope fuel e dc ck read first declared runs kids
  exact ⟨none_, dc.decl, CallEdges.declared_of declared, formed, typed⟩

/-- A call with a declared callee moves no part of an argument of its own. -/
theorem accesses_none {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : CallEdges.Given (R.stateParams src) before info) : info.valueAccesses = [] := by
  obtain ⟨_, _, _, _, dc, _, ⟨value, nm, result, site, _, made⟩, _⟩ := given
  unfold callInfoBy at made
  obtain ⟨parts, _, eq⟩ := Option.map_eq_some_iff.1 made
  cases eq
  rfl

theorem goes_on {made atEnd : Machine SourcePt} {c : Control SourcePt} (h : ∀ dest next, c ≠ .joinOne dest next) :
    c.goesOnFrom made atEnd = atEnd := by
  cases c <;> first
    | rfl
    | exact absurd rfl (h _ _)

/-! ## The return at the machine -/

section Return

variable {w : Witness R} {permits : HostPermits} {env : Env}
    {entryStart : EntryStart} {received : entryStart.Formed}
    (h : StaticPremises w permits src env entryStart received)
    (covered : RunsCovered) {ms prior : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env ms)
    (within : prior <:+ ms) {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events c)
    (noCall : ∀ entry passed dests resume, c ≠ .call entry passed dests resume)
    (noJoin : ∀ dest next, c ≠ .joinOne dest next)
    {start : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g start before info after st inputs a1 args)
    (given : CallEdges.Given (R.stateParams src) before info)
    (owed : (SPt.of g.point, before, info) ∈ (R.symbolic src).owedCalls)
    {own : List RowEvent} {r : Owned} {targs : List String} {ws : List Owned}
    (here : CalledInPlace R src made s g info.callee targs a1.store own r)
    (ran : (R.params src).operation info.callee targs ws = .ok r)
    (each : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
        params.map (·.held) = ws.map Held.owned)

include h covered ex within row noCall noJoin at_ given owed here ran each

/-- Retain the fact about the operands needed when the rest of the
row starts at the continuation. -/
theorem kept_with_refs :
    let a2 : ArrivalAt (R.setting src) :=
      { a1 with history := R.history src (made.afterRow s a1.store own).trace }
    info.refs = [] ∧ ∃ params result,
      StoreKept R src ms s made earlier g store events c (st.applyAll before) info a1 args a2 params result
        (made.afterRow s a1.store own) a2.history ∧
      result.held = .owned r ∧ ResultGiven R src info a1 a2 params result := by
  intro a2
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans within))
  have transfer := EntryRows.owed_transfer h.reads owed at_.state
  obtain ⟨wf, folds, v, hv, cov⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  obtain ⟨params, args_, helds⟩ := each v hv cov
  have formed := EntryRows.owed_formed h.accepts owed at_.state
  have owned := values_owned helds
  have refs := refs_none formed args_ owned
  obtain ⟨none_, d, declared, signature, typed⟩ := called_gives h.reads here
  obtain ⟨d', declared', contract, ctx, resultTy⟩ := given.contract
  cases declared.symm.trans declared'
  have tys : params.map (·.ty) = d.ctx.params.map (·.2) := by
    have same := congrArg (List.map Prod.snd) (args_.1.trans (by rw [ctx]))
    rw [List.map_map] at same
    exact same
  have resultTyped : (R.setting src).typed r d.resultTy = true := by
    refine typed ws r ?_ ran
    rw [← tys]
    exact operands_typed helds fun e he => (args_.2.2 e he).1
  have stand : ∀ x, ((R.setting src).constant x).isSome = true →
      (a1.store.get? ⟨.constant x, []⟩).isSome = true := by
    intro x hx
    obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨w, there, _⟩ := EntryRows.constant_there (env := env) (received := received) h.reads hk
    have same : a1.store.get? ⟨.constant x, []⟩ = some (.owned w) :=
      ((StateProof.acts_keepConstants at_.taken hv).2.2 x ty k hk).symm.trans (there made reach)
    rw [same]
    rfl
  obtain ⟨entry, posts, invariants, executed⟩ := supplied_holds h.reads.rows h.laws (EntryRows.read_of h.reads)
    h.sound wf cov folds stand (EntryRows.owed_apart h.accepts owed at_.state) formed
    (EntryRows.owed_derived h.accepts owed at_.state) declared none_ contract ctx resultTy signature args_ helds ran
    resultTyped (.binding g.readAct info.contract.result) a2.history
  have same : ∀ u, args u → CoversUnder (R.setting src) (st.applyAll before) a1 u →
      ReturnArgs (R.setting src) (st.applyAll before) info u params := by
    intro u hu cu
    obtain ⟨params', args', helds'⟩ := each u hu cu
    exact args_alike args' args_.1 (helds.trans helds'.symm)
  refine ⟨refs, params, _, {
    same := ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
    given := same
    call := fun u hu cu reads => returned_values h.laws wf cu folds formed (accesses_none given) (same u hu cu) owned
      executed reads
    ended := .inPlace c info.callee targs a1.store own r noCall noJoin here (here.first row.running row.row) rfl owned
    history := by rw [goes_on noJoin]
    reads := fun e he _ p hp => by
      obtain ⟨w, held⟩ := owned e he
      rw [held] at hp
      cases hp
    written := fun u _ _ x hx => by
      rw [places_none refs] at hx
      cases hx
    tabled := fun _ _ => rfl }, rfl, ⟨entry, posts, invariants⟩⟩

/-- A call that a row makes in place leaves its caller the arrival its
arguments are evaluated at, with the history of the machine in which the call's
own evaluation left the strand (`StoreKept`), and what the callee's declaration
promises holds there. -/
theorem kept :
    let a2 : ArrivalAt (R.setting src) :=
      { a1 with history := R.history src (made.afterRow s a1.store own).trace }
    ∃ params result,
      StoreKept R src ms s made earlier g store events c (st.applyAll before) info a1 args a2 params result
        (made.afterRow s a1.store own) a2.history ∧
      result.held = .owned r ∧ ResultGiven R src info a1 a2 params result :=
  (kept_with_refs h covered ex within row noCall noJoin at_ given owed here ran each).2

end Return

end Source

end Kernel.DescribeProof.InPlaceCalls
