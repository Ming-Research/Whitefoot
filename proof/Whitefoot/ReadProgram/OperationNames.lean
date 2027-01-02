module

public import Whitefoot.ReadProgram.CallableLaws

@[expose] public section


namespace Kernel.ReadProgram.Declarations

private theorem instanceNotOp (b : Parts) (i : Modules.Inst) : OpFamily.ofSpelling? (b.name i) = none := by
  have chars : ∀ a ∈ OpFamily.all, a.spelling.toList.head? ≠ some '@' ∧ a.spelling ≠ "main" := by decide +kernel
  apply List.find?_eq_none.mpr
  intro a ha
  have other := ReadRecords.instanceName_apart i (chars a ha).1
  unfold Parts.name
  split
  · unfold ReadRecords.unitName
    split
    · simp [(chars a ha).2]
    · simp [Ne.symm other]
  · simp [Ne.symm other]

private theorem formalNotOp (x : FormalAt) : OpFamily.ofSpelling? x.name = none := by
  have chars : ∀ a ∈ OpFamily.all, a.spelling.toList.head? ≠ some '@' := by decide +kernel
  apply List.find?_eq_none.mpr
  intro a ha
  have other : a.spelling ≠ x.name := by
    intro e
    apply chars a ha
    rw [e, x.name_chars]
    rfl
  simp [other]

variable {g : Given} {p : SourceProgram}
local notation "B" => (builtOf g p)
local notation "O" => (outerOf B)
local notation "P" => (rowInputs B O (selectedOf B))
local notation "I" => (chapterInput B O P)
local notation "S" => (stateParams B O P I)
local notation "Σ₀" => (ChapterInput.chapterSetting I)

theorem source : ∀ f ∈ (B).source.fns, (Σ₀).rowOp f.name = none := by
  intro f hf
  obtain ⟨t, mem, fn, rfl⟩ := functions g p f hf
  obtain ⟨c, hc, _⟩ := callable mem fn
  change ((O).app? (readFn t).name).bind _ = none
  cases h : (O).app? (readFn t).name with
  | none => rfl
  | some pair =>
    rw [(applicationOrigin h).2] at hc
    cases hc

theorem formalRows (read : (O).unread = []) : (S).FormalRows := by
  intro caller e name d found
  unfold SourceStateParams.formalOf at found
  split at found <;> try contradiction
  unfold SourceStateParams.formalAt at found
  obtain ⟨tok, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨key, lookup, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp found
  have same : key = name := (Prod.mk.inj eq).1
  subst key
  change (O).formal? caller tok.start = some name at lookup
  obtain ⟨c, located, eq⟩ := Option.map_eq_some_iff.mp lookup
  have present := (formals_chained read (List.mem_of_find?_eq_some located)).1
  change c.formal = name at eq
  rw [eq] at present
  change ((O).app? name).bind _ = none
  cases app : (O).app? name with
  | none => rfl
  | some pair =>
    rw [(applicationOrigin app).2] at present
    cases present

theorem declaredNotOp {x : String} {d : DeclaredFn Σ₀} (h : (S).declared x = some d) :
    OpFamily.ofSpelling? x = none := by
  change (match (B).callable? x with
    | some c => declaredOf B O Σ₀ some c
    | none => ((O).app? x).bind fun (a,s) => suppliedOf Σ₀ some a s) = some d at h
  split at h
  · rename_i c hc
    have eq : c.name = x := by simpa using List.find?_some hc
    rcases named_origin (List.mem_of_find?_eq_some hc) with ⟨i, _, _, _, _, _, _, call⟩ | ⟨y, formal⟩
    · rw [← eq, (keyOf call).1]
      exact instanceNotOp _ _
    · rw [← eq, formal]
      exact formalNotOp y
  · obtain ⟨⟨a,s⟩, ha, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i, hi⟩ := (applicationOrigin ha).1
    rw [hi]
    exact instanceNotOp _ _

private theorem operationName (hosts : List String) (src : Source) (path : List String) (x : String)
    (h : calleeAt hosts src path = .operation x) : OpFamily.ofSpelling? x ≠ none := by
  unfold calleeAt at h
  split at h
  · split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h <;> try contradiction
    · cases h
      simp_all
    · split at h <;> contradiction
  · split at h <;> contradiction
  · contradiction

theorem supplied : ∀ (info : CallInfo Σ₀) (d : DeclaredFn Σ₀), (S).declared info.callee = some d →
    (B).source.fn? info.callee = none → info.contract = d.contract → info.ctx = d.ctx → info.resultTy = d.resultTy →
    ∀ (targs : List String) (ws : List Owned) (r : Owned) (params : List (RootEntry (Σ₀).toRelSetting))
      (result : RootEntry (Σ₀).toRelSetting) (store : Store) (history : (Σ₀).History),
      (P).operation info.callee targs ws = .ok r →
      params.map (fun e => (e.name, e.ty)) = d.ctx.params → params.map (·.held) = ws.map Held.owned →
      (∀ e ∈ params, typedHeld Σ₀ e.held e.ty = true) →
      ResultEntry Σ₀ info result → result.held = .owned r →
      ConstantsInStore (Σ₀).toRelSetting (returnFrame Σ₀ params result store store history) →
      (∀ s ∈ d.contract.requires,
        Holds (Σ₀).toRelSetting { returnFrame Σ₀ params result store store history with roots := params } s) →
      (∀ x c, (x, c, PlaceKind.requirement) ∈ invariantPositions (Σ₀).toRelSetting d.ctx →
        Holds (Σ₀).toRelSetting { returnFrame Σ₀ params result store store history with roots := params }
          (((Σ₀).carriedClause c).2.substMany [(((Σ₀).carriedClause c).1, .name x)])) →
      PostconditionsAtReturn Σ₀ info (returnFrame Σ₀ params result store store history) ∧
        InvariantsAtReturn Σ₀ info (returnFrame Σ₀ params result store store history) ∧
        rowExecuted Σ₀ info.callee params result store store = true := by
  intro info d declared _ _ _ _ ts ws r params result store hist run
  change tableOperation info.callee ts ws = .ok r at run
  simp [tableOperation, declaredNotOp declared] at run

private theorem operationUndeclared {ck : List Tree} {row : String} {d : DeclaredFn Σ₀}
    (op : resolveCall P (B).source (.node "call" ck) = .operation row)
    (found : (S).declared row = some d) : False := by
  unfold resolveCall at op
  split at op
  · rename_i node _
    exact absurd (declaredNotOp found) (operationName (calleeHosts B O) (B).source
      (calleePath (node.tokens.length * 4 + 8) node) row op)
  · contradiction

theorem operationsDirect : DescribeProof.OperationsDirect P S (B).source := by
  intro _ _ _ _ _ op found
  exact (operationUndeclared (g := g) (p := p) op found).elim

theorem inPlace : ∀ f ∈ (B).source.fns, ∀ (pt : SourcePt) (stmt : Tree) (scope : List (String × String)) (fuel : Nat) (e : Tree)
      (dc : DeclaredCall Σ₀) (ck : List Tree),
    statementRead P (B).source f pt = some (stmt, scope, fuel) → (rowExprs stmt).head? = some e →
    declaredCall? P S (B).source pt.fn e = some dc → dc.endsRow = false → e.kids = [.node "call" ck] →
    (B).source.fn? dc.callee = none ∧ (dc.decl.sig dc.callee).formed = true ∧ InPlaceOperands dc ck ∧
      ∀ (ws : List Owned) (r : Owned), TypedAs Σ₀ (dc.decl.ctx.params.map (·.2)) ws →
        (P).operation dc.callee (callTargs ck) ws = .ok r → (Σ₀).typed r dc.decl.resultTy = true := by
  intro f _ pt stmt scope fuel e dc ck _ _ h ends _
  obtain ⟨_, _, op, found⟩ := DescribeProof.declaredOperation (operationsDirect (g := g) (p := p)) h ends
  exact (operationUndeclared (g := g) (p := p) op found).elim

end Kernel.ReadProgram.Declarations
