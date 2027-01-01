module

import all Whitefoot.ArrayRows
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.BodyPositions
public import Whitefoot.StateRows
public import Whitefoot.DescribeProof.DeclaredCalls
public import Whitefoot.FirstCaseState
public import Whitefoot.SecondCaseState
public import Whitefoot.StateTypesProof

/-!
# The rows the readings of the two whole programs give are their sources'

`RowsRead.of_facts` proves the condition of a program without recursion whose
types carry no invariant, from facts of its declarations and statements
(`RowReadFacts`). `placed_of_plain` gives the regions of rows that name whole places.
-/

@[expose] public section


namespace Kernel

section Facts

variable {σ : StateSetting}

/-! ## Deciding the conditions -/

/-- Whether a function's row writes what its declaration writes. -/
def writesRead (σ : StateSetting) (d : Tree) : Bool :=
  d.prod != "fn_decl" ||
    decide ((σ.rowWrites (readFn d).name).map (fun w => (w.1, w.2.rowTokens)) =
      (writtenEffects d "writes").map fun w => (w.1, some w.2))

/-- Whether a function's row reads below a parameter what its declaration
writes. -/
def readsRead (σ : StateSetting) (d : Tree) (x : String) : Bool :=
  d.prod != "fn_decl" ||
    decide ((σ.rowPaths (readFn d).name x).map RowRegion.rowTokens =
      ((writtenEffects d "reads").filter (·.1 == x)).map fun w => some w.2)

/-- Whether an entry names a whole place below no subscript. -/
def RowRegion.plain (r : RowRegion) : Bool :=
  decide (r.selection = .whole) && r.path.subscripts.isEmpty && r.suffix.subscripts.isEmpty

/-- Whether an entry of a row names a whole place of a reference parameter's
referent. -/
def regionPlaced (sig : EntrySig σ) (x : String) (r : RowRegion) : Bool :=
  r.plain && sig.params.any fun p => p.1 == x && (p.2.2 && (σ.referent p.2.1).any fun t => r.typedAt σ t)

/-- Whether an entry has the reference parameters to runs its declaration
writes. -/
def rangesRead (sp : SourceStateParams σ) (d : Tree) : Bool :=
  d.prod != "fn_decl" || (sp.entry (readFn d)).all fun sig => decide (sig.ranges = writtenRanges d)

mutual
private theorem sameTree_eq : ∀ {x y : Tree}, Tree.same x y = true → x = y
  | .leaf ⟨_, _, _, _⟩, .leaf ⟨_, _, _, _⟩, h => by
    simp only [Tree.same, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    rfl
  | .node _ _, .node _ _, h => by
    rw [Tree.same] at h
    obtain ⟨name, kids⟩ := Bool.and_eq_true_iff.mp h
    rw [eq_of_beq name, sameTrees_eq kids]
  | .leaf _, .node _ _, h | .node _ _, .leaf _, h => by cases h

private theorem sameTrees_eq : ∀ {xs ys : List Tree}, Tree.sameList xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    rw [Tree.sameList] at h
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    rw [sameTree_eq head, sameTrees_eq tail]
  | [], _ :: _, h | _ :: _, [], h => by cases h
end

/-- Compare with the entire source list, including any operand dropped by
pairing it with too few parameter names. -/
def InPlaceOperands.check (dc : DeclaredCall σ) (ck : List Tree) : Bool :=
  Tree.sameList (dc.args.map (·.2)) ((callArgs ck).map (·.2)) &&
    dc.args.map (·.1) == dc.decl.ctx.params.map (·.1) &&
    dc.decl.ctx.params.all fun p => (σ.referent p.2).isNone

theorem InPlaceOperands.of_check {dc : DeclaredCall σ} {ck : List Tree}
    (ok : InPlaceOperands.check dc ck = true) : InPlaceOperands dc ck := by
  simp only [InPlaceOperands.check, Bool.and_eq_true] at ok
  exact ⟨sameTrees_eq ok.1.1, eq_of_beq ok.1.2,
    fun p hp => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok.2 p hp)⟩

/-- Check the ordinary statement and every possible stage of a result list.
Only operations evaluated in this row require value operands in order. -/
def operandsAt (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pos : SPos) : Bool :=
  (posInfo f pos).all fun pi =>
    (pi.stmt :: ((pi.stmt.kids.filter (·.prod == "expr")).map fun e => Tree.node "return_stmt" [e])).all fun raw =>
      let stmt := ((partMove? pi.scope raw).map (·.stmt)).getD raw
      (rowExprs stmt).head?.all fun e =>
        (declaredCall? prm sp src f.name e).all fun dc =>
          dc.endsRow || InPlaceOperands.check dc (e.kids.head?.map Tree.kids |>.getD [])

/-- Resolving an operation does not consult the caller's library instances. -/
private theorem operation_caller {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {caller : String} {e : Tree} {dc : DeclaredCall σ} {ck : List Tree}
    (given : declaredCall? prm sp src caller e = some dc) (kids : e.kids = [.node "call" ck])
    (op : resolveCall prm src (.node "call" ck) = .operation dc.callee) (other : String) :
    declaredCall? prm sp src other e = some dc := by
  have noInstance (name : String) : instanceOf? prm src name none e = none := by
    simp [instanceOf?, kids, op]
  unfold declaredCall? at given ⊢
  rw [noInstance] at given ⊢
  exact given

/-- A call of a function ends its row. -/
theorem declared_ends {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String} {e : Tree}
    {dc : DeclaredCall σ} (calls : callsFunction prm src caller e = true)
    (declared : declaredCall? prm sp src caller e = some dc) : dc.endsRow = true := by
  unfold declaredCall? at declared
  unfold callsFunction at calls
  split at declared
  · obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp declared
    rfl
  · obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp declared
    rfl
  · rename_i own external
    simp [own, external] at calls

/-- The expression of a row that calls a guard is a call of a function. -/
theorem guard_ends {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
    {pi : PosInfo} {g stmt e : Tree} {scope : List (String × String)} {fuel : Nat} {dc : DeclaredCall σ}
    (info : posInfo f pt.pos = some pi) (phase : pt.phase = guardCallPhase) (kind : pi.stmt.prod = "atomic_stmt")
    (call : guardCall? prm src pt.fn pi.stmt = some g) (read : statementRead prm src f pt = some (stmt, scope, fuel))
    (first : (rowExprs stmt).head? = some e) (declared : declaredCall? prm sp src pt.fn e = some dc) :
    dc.endsRow = true := by
  rw [statementRead_guard info phase kind call] at read
  cases read
  obtain rfl : g = e := by
    cases at_ : ([g] : List Tree).find? (·.prod == "expr") with
    | none => simp [guardTest, rowExprs, Tree.prod, Tree.kids, at_] at first
    | some e' =>
      have same : e' = g := List.mem_singleton.mp (List.mem_of_find?_eq_some at_)
      simpa [guardTest, rowExprs, Tree.prod, Tree.kids, at_, same] using first
  exact declared_ends (guardCall_facts call).2.2 declared

private theorem read_operand {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt}
    {stmt : Tree} {scope : List (String × String)} {fuel : Nat}
    (read : statementRead prm src f pt = some (stmt, scope, fuel)) :
    ∃ pi, posInfo f pt.pos = some pi ∧
      ((∃ g, guardCall? prm src pt.fn pi.stmt = some g ∧ stmt = guardTest g) ∨ ∃ raw ∈ pi.stmt :: ((pi.stmt.kids.filter (·.prod == "expr")).map fun e => Tree.node "return_stmt" [e]),
        ((partMove? pi.scope raw).map (·.stmt)).getD raw = stmt) := by
  unfold statementRead at read
  simp only [Option.bind_eq_bind] at read
  obtain ⟨pi, found, read⟩ := Option.bind_eq_some_iff.mp read
  refine ⟨pi, found, ?_⟩
  split at read
  · rename_i g call
    split at call
    · cases read
      exact .inl ⟨g, call, rfl⟩
    · cases call
  refine .inr ?_
  split at read
  · rename_i es i second stage
    obtain ⟨raw, picked, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨e, at_, rfl⟩ := Option.map_eq_some_iff.mp picked
    refine ⟨.node "return_stmt" [e], List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, ?_, rfl⟩), ?_⟩
    · have eq : es = pi.stmt.kids.filter (·.prod == "expr") := by
        unfold listStage? at stage
        dsimp only at stage
        repeat' split at stage
        all_goals cases stage <;> rfl
      rw [← eq]
      exact List.mem_of_getElem? at_
    · split at read <;> rename_i h <;> cases read <;> simp [h]
  · simp only [Option.bind_some] at read
    refine ⟨pi.stmt, List.mem_cons_self, ?_⟩
    split at read <;> rename_i h <;> cases read <;> simp [h]

/-- Each region has the parameter, type and selection its path names. -/
def PlacedRegion (sig : EntrySig σ) (x : String) (r : RowRegion) : Prop :=
  ∃ p ∈ sig.params, p.1 = x ∧ p.2.2 = true ∧ ∃ t, σ.referent p.2.1 = some t ∧ r.typedAt σ t = true ∧
    r.Selects σ t

/-- What a program's rows require: `names` are the parameters
the rows read below, and `order` the functions, each after those it calls. -/
structure RowReadFacts (src : Source) (prm : RowParams) (sp : SourceStateParams σ) (names order : List String) : Prop where
  writes : (src.decls.all (writesRead σ)) = true
  reads : (src.decls.all fun d => names.all (readsRead σ d)) = true
  known : (src.decls.all fun d => (writtenEffects d "reads").all fun w => names.contains w.1) = true
  placed : ∀ f ∈ src.fns, ∀ sig, sp.entry f = some sig → ∀ x r,
    (x, r) ∈ σ.rowWrites f.name ∨ (x ∈ names ∧ r ∈ σ.rowPaths f.name x) → PlacedRegion sig x r
  ranges : (src.decls.all (rangesRead sp)) = true
  operands : (src.fns.all fun f => (bodyPositions f.body).all (operandsAt prm sp src f)) = true
  calls : (src.fns.all fun f => (calledFns prm src f).all fun g =>
    decide (order.idxOf g < order.idxOf f.name)) = true

theorem regionPlaced_spec {sig : EntrySig σ} {x : String} {r : RowRegion} (h : regionPlaced sig x r = true) :
    PlacedRegion sig x r := by
  obtain ⟨plain, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨plain, suffix⟩ := Bool.and_eq_true_iff.mp plain
  obtain ⟨whole, path⟩ := Bool.and_eq_true_iff.mp plain
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  obtain ⟨hx, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr, h⟩ := Bool.and_eq_true_iff.mp h
  cases ht : σ.referent p.2.1 with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some t =>
    rw [ht] at h
    exact ⟨p, hp, eq_of_beq hx, hr, t, ht, h, RowRegion.selects_plain (of_decide_eq_true whole)
      (List.isEmpty_iff.mp path) (List.isEmpty_iff.mp suffix) t⟩

theorem placed_of_plain {src : Source} {sp : SourceStateParams σ} {names : List String}
    (checked : (src.fns.all fun f => (sp.entry f).all fun sig =>
      ((σ.rowWrites f.name).all fun w => regionPlaced sig w.1 w.2) &&
        names.all fun x => (σ.rowPaths f.name x).all (regionPlaced sig x)) = true) :
    ∀ f ∈ src.fns, ∀ sig, sp.entry f = some sig → ∀ x r,
      (x, r) ∈ σ.rowWrites f.name ∨ (x ∈ names ∧ r ∈ σ.rowPaths f.name x) → PlacedRegion sig x r := by
  intro f hf sig he x r h
  have all := List.all_eq_true.mp checked f hf
  rw [he, Option.all_some] at all
  obtain ⟨w, p⟩ := Bool.and_eq_true_iff.mp all
  rcases h with h | ⟨hx, h⟩
  · exact regionPlaced_spec (List.all_eq_true.mp w _ h)
  · exact regionPlaced_spec (List.all_eq_true.mp (List.all_eq_true.mp p x hx) r h)

/-- A relation that goes down in a measure goes down over any number of
steps. -/
theorem rank_down {R : String → String → Prop} {rank : String → Nat} (step : ∀ a b, R a b → rank b < rank a)
    {a b : String} (h : Relation.TransGen R a b) : rank b < rank a := by
  induction h with
  | single h => exact step _ _ h
  | tail _ h ih => exact Nat.lt_trans (step _ _ h) ih

/-- Types that carry no invariant give no position one. -/
theorem invariantPositions_none (carries : ∀ t : σ.Ty, σ.carries t = []) (ctx : PlaceCtx σ.toRelSetting) :
    invariantPositions σ.toRelSetting ctx = [] := by
  have viaRef : ∀ t : σ.Ty, ((σ.referent t).map σ.carries).getD [] = [] := by
    intro t
    cases σ.referent t with
    | none => rfl
    | some u => exact carries u
  unfold invariantPositions
  refine List.append_eq_nil_iff.mpr ⟨?_, ?_⟩
  · by_cases hx : ctx.exchange = true
    · show (if ctx.exchange = true then [] else _) = []
      rw [ite_eq_left hx]
    · show (if ctx.exchange = true then [] else _) = []
      rw [ite_eq_right hx]
      refine List.flatMap_eq_nil_iff.mpr fun x _ => ?_
      obtain ⟨x, ty⟩ := x
      show ((σ.carries ty ++ ((σ.referent ty).map σ.carries).getD []).map _) = []
      simp only [carries, viaRef, List.append_nil, List.map_nil]
  · by_cases hs : ctx.supplied = true
    · show (if ctx.supplied = true then [] else _) = []
      rw [ite_eq_left hs]
    · show (if ctx.supplied = true then [] else _) = []
      rw [ite_eq_right hs]
      refine List.append_eq_nil_iff.mpr ⟨List.flatMap_eq_nil_iff.mpr fun x _ => ?_,
        List.flatMap_eq_nil_iff.mpr fun x _ => ?_⟩
      · obtain ⟨x, ty⟩ := x
        show ((σ.carries ty).map _) = []
        simp only [carries, List.map_nil]
      · obtain ⟨x, ty⟩ := x
        show (if ctx.written.contains x = true then (((σ.referent ty).map σ.carries).getD []).map _ else []) = []
        simp only [viaRef, List.map_nil, ite_self]

theorem of_not_fn {d : Tree} {b : Bool} (h : (d.prod != "fn_decl" || b) = true) (hd : d.prod = "fn_decl") :
    b = true := by
  simpa [hd] using h

/-- A declared call made in place is the row's of the operation its
callee resolves to, which the setting declares. -/
theorem declaredCall_operation {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : Tree}
    {caller : String} {dc : DeclaredCall σ} (h : declaredCall? prm sp src caller e = some dc)
    (runs : dc.endsRow = false) :
    ∃ ck, e.kids = [.node "call" ck] ∧ resolveCall prm src (.node "call" ck) = .operation dc.callee ∧
      sp.declared dc.callee = some dc.decl := by
  rcases DescribeProof.declared_cases h with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨ck, _, _, _, _, _, kids, _, resolved, declared, rfl⟩
  · cases runs
  · cases runs
  · exact ⟨ck, kids, resolved, declared⟩

/-- What the kernel decides, and what holds of a setting at every name, make
the rows of a program without recursion true. -/
theorem RowsRead.of_facts {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {names order : List String}
    (facts : RowReadFacts src prm sp names order)
    (elsewhere : ∀ fn x, x ∉ names → σ.rowPaths fn x = [])
    (source : ∀ fn, σ.rowOp fn = none) (component : ∀ fn, σ.component fn = [fn])
    (carries : ∀ t : σ.Ty, σ.carries t = [])
    (promises : ∀ name d, sp.declared name = some d → src.fn? name = none → d.contract.ensures = [])
    (operations : ∀ call row d, resolveCall prm src call = .operation row → sp.declared row = some d →
      src.fn? row = none ∧ (d.sig row).formed = true ∧
        ∀ (targs : List String) (ws : List Owned) (r : Owned), TypedAs σ (d.ctx.params.map (·.2)) ws →
          prm.operation row targs ws = .ok r → σ.typed r d.resultTy = true) :
    RowsRead src prm sp where
  writes := fun d hd hp => of_decide_eq_true (of_not_fn (List.all_eq_true.mp facts.writes d hd) hp)
  reads := by
    intro d hd hp x
    by_cases hx : x ∈ names
    · exact of_decide_eq_true (of_not_fn (List.all_eq_true.mp (List.all_eq_true.mp facts.reads d hd) x hx) hp)
    · have none_ : (writtenEffects d "reads").filter (·.1 == x) = [] := by
        refine List.filter_eq_nil_iff.mpr fun w hw he => hx ?_
        have known := List.all_eq_true.mp (List.all_eq_true.mp facts.known d hd) w hw
        have e : w.1 = x := eq_of_beq he
        rw [← e]
        simpa using known
      rw [elsewhere _ x hx, none_, List.map_nil, List.map_nil]
  placed := by
    intro f hf sig he x r h
    apply facts.placed f hf sig he x r
    rcases h with h | h
    · exact .inl h
    · by_cases hx : x ∈ names
      · exact .inr ⟨hx, h⟩
      · rw [elsewhere _ x hx] at h
        exact absurd h List.not_mem_nil
  source := fun f _ => source f.name
  ranges := by
    intro d hd hp sig he
    have h := of_not_fn (List.all_eq_true.mp facts.ranges d hd) hp
    rw [he, Option.all_some] at h
    exact of_decide_eq_true h
  component := by
    intro f _ g
    have step : ∀ a b, SourceCalls prm src a b → order.idxOf b < order.idxOf a := by
      rintro a b ⟨e, he, rfl, hb⟩
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp facts.calls e he) b hb)
    rw [component, List.mem_singleton]
    refine ⟨Or.inl, fun h => ?_⟩
    rcases h with h | ⟨there, back⟩
    · exact h
    · exact absurd (Nat.lt_trans (rank_down (rank := fun g => order.idxOf g) step there)
        (rank_down (rank := fun g => order.idxOf g) step back)) (Nat.lt_irrefl _)
  entered := fun _ _ _ _ => by rw [invariantPositions_none carries, invariantPositions_none carries]
  called := fun _ _ _ _ => by rw [invariantPositions_none carries, invariantPositions_none carries]
  atParameters := by
    intro d _ _ sig _
    refine ⟨fun x _ c k h => ?_, fun g _ x _ c k h => ?_⟩
    all_goals
      rw [invariantPositions_none carries] at h
      exact absurd h List.not_mem_nil
  supplied := by
    intro info d hd hn hc
    intros
    refine ⟨fun e he => ?_, fun s hs => ?_, ?_⟩
    · rw [hc, promises _ d hd hn] at he
      exact absurd he List.not_mem_nil
    · unfold CallInfo.carriedPosts at hs
      rw [invariantPositions_none carries] at hs
      exact absurd hs (by simp)
    · simp only [rowExecuted, source, Option.all_none]
  inPlace := by
    intro f hf pt stmt scope fuel e dc ck read first declared runs kids
    obtain ⟨ck', same, resolved, decl⟩ := declaredCall_operation declared runs
    obtain rfl : ck' = ck := by simpa using same.symm.trans kids
    obtain ⟨none_, formed, typed⟩ := operations _ _ _ resolved decl
    refine ⟨none_, formed, InPlaceOperands.of_check ?_, typed _⟩
    obtain ⟨pi, found, ⟨g, guard, rfl⟩ | ⟨raw, mem, eq⟩⟩ := read_operand read
    · -- A guard whose call stands where it is evaluated is a test of its header.
      obtain rfl : g = e := by
        cases at_ : ([g] : List Tree).find? (·.prod == "expr") with
        | none => simp [guardTest, rowExprs, Tree.prod, Tree.kids, at_] at first
        | some e' =>
          have same : e' = g := List.mem_singleton.mp (List.mem_of_find?_eq_some at_)
          simpa [guardTest, rowExprs, Tree.prod, Tree.kids, at_, same] using first
      rw [declared_ends (guardCall_facts guard).2.2 declared] at runs
      cases runs
    have ok := List.all_eq_true.mp (List.all_eq_true.mp facts.operands f hf) pt.pos (mem_bodyPositions_of_info found)
    simp only [operandsAt, found, Option.all_some] at ok
    have checked := List.all_eq_true.mp ok raw mem
    have localCall := operation_caller declared kids resolved f.name
    simp only [eq, first, Option.all_some, localCall, runs, Bool.false_or, kids] at checked
    exact checked

end Facts

/-- The operation table has no row of the host function's name. -/
theorem table_exit (targs : List String) (ws : List Owned) (r : Owned) :
    tableOperation "std::process::exit_status" targs ws ≠ .ok r := by
  unfold tableOperation
  rw [spelled_exit]
  exact fun h => nomatch h

/-! ## The first case -/

theorem firstCaseRowFacts : RowReadFacts firstCaseSource firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) []
    (firstCaseSource.fns.map (·.name)) where
  writes := by decide +kernel
  reads := by decide +kernel
  known := by decide +kernel
  placed := placed_of_plain (by decide +kernel)
  ranges := by decide +kernel
  operands := by decide +kernel
  calls := by decide +kernel

/-- The one operation a call of the first case resolves to is the host
function's. -/
theorem firstCase_resolves {call : Tree} {row : String}
    (h : resolveCall firstCaseParams firstCaseSource call = .operation row) : row = "std::process::exit_status" := by
  unfold resolveCall at h
  split at h
  · unfold firstCaseParams at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h <;> cases h
    · cases h
      rfl
    · cases h
  · cases h

theorem firstCase_exit_formed : ((firstCaseDeclared firstCaseSource "std::process::exit_status").all fun d =>
    (d.sig "std::process::exit_status").formed) = true := by decide +kernel

theorem firstCaseRows_read : RowsRead firstCaseSource firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) := by
  refine RowsRead.of_facts firstCaseRowFacts (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro name d hd hn
    have hd' : firstCaseDeclared firstCaseSource name = some d := hd
    unfold firstCaseDeclared at hd'
    by_cases h : (name == "std::process::exit_status") = true
    · rw [ite_eq_left h] at hd'
      cases hd'
      rfl
    · rw [ite_eq_right h, hn] at hd'
      exact absurd hd' (by simp)
  · intro call row d resolved hd
    cases firstCase_resolves resolved
    have hd' : firstCaseDeclared firstCaseSource "std::process::exit_status" = some d := hd
    have formed := firstCase_exit_formed
    rw [hd'] at formed
    refine ⟨by decide +kernel, formed, fun targs ws r operands h => ?_⟩
    cases hd'
    obtain ⟨a, rfl, ha⟩ := typedAs_one (σ := firstCaseStateSetting) (t := MT.owned (.int 8 false)) operands
    obtain ⟨z, rfl⟩ := mtTyped_int (bits := 8) (signed := false) ha
    cases targs with
    | nil =>
      have e : (Except.ok (exitStatusValue z) : Except String Owned) = .ok r := h
      cases e
      exact exitStatus_typed z
    | cons t ts => exact absurd h (table_exit (t :: ts) [.int 8 false z] r)

/-! ## The second case -/

theorem secondCaseRowFacts : RowReadFacts secondCaseSource secondCaseParams (secondCaseStateParams secondCaseSource) ["values"]
    (secondCaseSource.fns.map (·.name)) where
  writes := by decide +kernel
  reads := by decide +kernel
  known := by decide +kernel
  placed := placed_of_plain (by decide +kernel)
  ranges := by decide +kernel
  operands := by decide +kernel
  calls := by decide +kernel

/-- A name no function of a source has is no function's declaration's. -/
theorem secondCaseDecl_none {tree : Tree} {name : String} (h : (readSource tree).fn? name = none) :
    secondCaseDecl (readSource tree) name = none := by
  unfold secondCaseDecl
  refine List.find?_eq_none.mpr fun d hd he => ?_
  obtain ⟨hp, hn⟩ := Bool.and_eq_true_iff.mp he
  have hf : readFn d ∈ ((readSource tree).decls.filter (·.prod == "fn_decl")).map readFn :=
    List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, hp⟩, rfl⟩
  unfold Source.fn? at h
  exact List.find?_eq_none.mp h _ hf hn

/-- The operations a call of the second case resolves to are the prelude's
`array_filled`, which no declaration names, and the host function's. -/
theorem secondCase_resolves {call : Tree} {row : String}
    (h : resolveCall secondCaseParams secondCaseSource call = .operation row) :
    row = "array_filled" ∨ row = "std::process::exit_status" := by
  unfold resolveCall at h
  split at h
  · unfold secondCaseParams at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
          exact .inl rfl
        · cases h
    · cases h
      exact .inr rfl
    · cases h
  · cases h

theorem secondCase_filled_undeclared : (secondCaseDeclared secondCaseSource "array_filled").isNone = true := by
  decide +kernel

theorem secondCase_exit_formed : ((secondCaseDeclared secondCaseSource "std::process::exit_status").all fun d =>
    (d.sig "std::process::exit_status").formed) = true := by decide +kernel

theorem secondCaseRows_read : RowsRead secondCaseSource secondCaseParams (secondCaseStateParams secondCaseSource) := by
  refine RowsRead.of_facts secondCaseRowFacts ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro fn x hx
    have other : (x == "values") = false := beq_eq_false_iff_ne.mpr fun e => hx (e ▸ List.mem_singleton.mpr rfl)
    show (if (fn == "total" && x == "values") = true then [secondCaseWhole] else []) = []
    rw [other, Bool.and_false]
    rfl
  · intro name d hd hn
    have hd' : secondCaseDeclared secondCaseSource name = some d := hd
    unfold secondCaseDeclared at hd'
    by_cases h : (name == "std::process::exit_status") = true
    · rw [ite_eq_left h] at hd'
      cases hd'
      rfl
    · have none_ : secondCaseContract secondCaseSource name = none := by
        have undeclared : secondCaseDecl secondCaseSource name = none := secondCaseDecl_none (tree := secondCaseTree) hn
        unfold secondCaseContract
        rw [undeclared, Option.bind_none]
      rw [ite_eq_right h, none_] at hd'
      exact absurd hd' (by simp)
  · intro call row d resolved hd
    have hd' : secondCaseDeclared secondCaseSource row = some d := hd
    rcases secondCase_resolves resolved with rfl | rfl
    · have undeclared := secondCase_filled_undeclared
      rw [hd'] at undeclared
      cases undeclared
    have formed := secondCase_exit_formed
    rw [hd'] at formed
    refine ⟨by decide +kernel, formed, fun targs ws r operands h => ?_⟩
    cases hd'
    obtain ⟨a, rfl, ha⟩ := typedAs_one (σ := secondCaseStateSetting) (t := MT.owned (.int 8 false)) operands
    obtain ⟨z, rfl⟩ := mtTyped_int (bits := 8) (signed := false) ha
    cases targs with
    | nil =>
      have e : (Except.ok (exitStatusValue z) : Except String Owned) = .ok r := h
      cases e
      exact exitStatus_typed z
    | cons t ts => exact absurd h (table_exit (t :: ts) [.int 8 false z] r)

end Kernel
