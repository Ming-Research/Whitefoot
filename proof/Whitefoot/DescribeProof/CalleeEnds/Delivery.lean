module

public import Whitefoot.DescribeProof.CalleeEnds.Single

/-!
# Where an edge gets the value of its exit (part L8, #2189)

For a call, the edge either forwards the result or builds the error after
the call. On an ending edge those last acts take place at a separate
point. On a continuing edge they belong to the continuation itself.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof.Extend RootTypes FormsProof

variable {σ : StateSetting} {st : State σ} {prior out : SValuation → Prop}
  {ex : SymExit} {ty : σ.Ty} {acts : List (Act σ)} {call : Option (SymCall σ)}
  {a b : ArrivalAt σ}

/-- Acts that supply the value before any further scope exits. -/
def Supplies (st : State σ) (prior : SValuation → Prop) (ex : SymExit) (ty : σ.Ty)
    (acts : List (Act σ)) : Prop :=
  ∀ rest a b out, st.actsFormed (acts ++ rest) = true → ActsTaken σ st (acts ++ rest) a b prior out →
    ExitValue (st.applyAll (acts ++ rest)) out ex ty

theorem Supplies.append (h : Supplies st prior ex ty acts) (more : List (Act σ)) :
    Supplies st prior ex ty (acts ++ more) := by
  intro rest a b out formed taken
  rw [List.append_assoc] at formed taken ⊢
  exact h _ a b out formed taken

theorem Supplies.taken (h : Supplies st prior ex ty acts) (formed : st.actsFormed acts = true)
    (run : ActsTaken σ st acts a b prior out) : ExitValue (st.applyAll acts) out ex ty := by
  have exact_ := h [] a b out
  rw [List.append_nil] at exact_
  exact exact_ formed run

/-- The error is constructed from the payload, regardless of whether a
call or an expression supplied the outcome being tested. -/
def Failure (ex : SymExit) (ty : σ.Ty) (acts : List (Act σ)) : Prop :=
  ∃ k fs, Act.construct ex.value k fs ty ∈ acts ∧ ex.info = .propagated k

theorem Failure.supplies (h : Failure ex ty acts) (laws : StateLaws σ) (wf : WF st) :
    Supplies st prior ex ty acts := by
  obtain ⟨k, fs, mem, info⟩ := h
  intro rest a b out formed taken
  refine ExitValue.construct laws wf formed taken (List.mem_append_left _ mem) ?_
  intro ns eq
  rw [info] at eq
  cases eq
  exact List.mem_cons_self

def Forwards (ex : SymExit) (ty : σ.Ty) (info : CallInfo σ) : Prop :=
  info.result = ex.value ∧ info.resultTy = ty ∧ ex.info.mayHold = none

theorem Forwards.taken {info : CallInfo σ} (h : Forwards ex ty info)
    (laws : StateLaws σ) (wf : WF st) (formed : info.formedIn st = true)
    {result : RootEntry σ.toRelSetting} {input : ArrivalAt σ} (given : ResultEntry σ info result)
    (after : (callContinuation σ st info).actsFormed acts = true)
    (run : ActsTaken σ (callContinuation σ st info) acts a b (FromCall st info input a result.held prior) out) :
    ExitValue ((callContinuation σ st info).applyAll acts) out ex ty := by
  obtain ⟨name, type, none_⟩ := h
  refine ⟨?_, fun ns eq => by rw [none_] at eq; cases eq⟩
  rw [← name, ← type]
  exact produced_call laws wf formed given after run

def Delivers (st : State σ) (prior : SValuation → Prop) (ex : SymExit) (ty : σ.Ty)
    (acts : List (Act σ)) (call : Option (SymCall σ)) : Prop :=
  match call with
  | none => Supplies st prior ex ty acts
  | some c => Forwards ex ty c.info ∨ Failure ex ty c.after

theorem Delivers.append (h : Delivers st prior ex ty acts call) (more : List (Act σ)) :
    match call with
    | none => Delivers st prior ex ty (acts ++ more) none
    | some c => Delivers st prior ex ty acts (some { c with after := c.after ++ more }) := by
  cases call with
  | none => exact Supplies.append h more
  | some c =>
    change Forwards ex ty c.info ∨ Failure ex ty c.after at h
    rcases h with forward | ⟨k, fs, mem, info⟩
    · exact Or.inl forward
    · exact Or.inr ⟨k, fs, List.mem_append_left _ mem, info⟩

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {pos : SPos} {s e : Tree} {P : Prop} {rd : ActReads σ} {B : String → Option σ.Ty}

theorem forwarded (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (record : statementExit prm sp src f pos s = some ex) (ev : Evals prm sp src f.name P rd B e ty)
    {dc : DeclaredCall σ} (declared : declaredCall? prm sp src f.name e = some dc)
    {nm : String → String} {fuel : Nat} {site : String} {info : CallInfo σ}
    (made : callInfoOf rd fuel dc nm (exitName pos "result") site = some (acts, info)) :
    Forwards ex ty info := by
  obtain ⟨name, tags⟩ := single_exit kind one record
  obtain ⟨result, type⟩ := info_result made
  simp only [declared, Option.isSome_some, Bool.true_or, ↓reduceIte] at name
  refine ⟨result.trans name.symm, type.trans (ev.decl declared), ?_⟩
  cases h : ex.info.mayHold with
  | none => rfl
  | some ns =>
    obtain ⟨k, _, tag⟩ := tags ns h
    have no := (tag.unnamed (sp := sp) (f := f)).1
    rw [declared] at no
    cases no

/-- The value a transfer returns is the result of the activation it starts,
whose function is the one that returns. -/
theorem forwarded_tail (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (record : statementExit prm sp src f pos s = some ex)
    (result : (sp.declared f.name).map (·.resultTy) = some ty)
    {dc : DeclaredCall σ} (transfer : declaredTail? prm sp src f e = some dc)
    {nm : String → String} {fuel : Nat} {site : String} {info : CallInfo σ}
    (made : callInfoOf rd fuel dc nm (exitName pos "result") site = some (acts, info)) :
    Forwards ex ty info := by
  obtain ⟨name, tags⟩ := single_exit kind one record
  obtain ⟨value, type⟩ := info_result made
  obtain ⟨declared, callee, _, passed⟩ := CallEdges.declared_tail transfer
  simp only [passed, Option.isSome_some, Bool.or_true, ↓reduceIte] at name
  have own : dc.decl.resultTy = ty := by
    rw [callee] at declared
    rw [declared] at result
    exact Option.some.inj result
  refine ⟨value.trans name.symm, type.trans own, ?_⟩
  cases h : ex.info.mayHold with
  | none => rfl
  | some ns =>
    obtain ⟨k, _, tag⟩ := tags ns h
    have no := (tag.unnamed (sp := sp) (f := f)).2.2
    rw [passed] at no
    cases no

theorem object_supplies (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (record : statementExit prm sp src f pos s = some ex) (obj : (objectOf prm src e).isSome = true)
    (laws : StateLaws σ) (wf : WF st) (mem : Act.own (exitName pos "result") ty ∈ acts) :
    Supplies st prior ex ty acts := by
  intro rest a b out formed taken
  exact named_exit kind one record (by rw [obj, Bool.or_true, Bool.true_or])
    (allocated_in laws wf formed taken (List.mem_append_left _ mem) .own)

/-- An edge on which the complete result must be available. At phase 1
of a propagating let only the outcome is present, before the test. -/
def Needed (s : Tree) (edge : SymEdge σ) : Prop :=
  edge.exit.isSome = true ∨ Finishing edge.dst.phase ∨ (s.prod = "return_stmt" ∧ edge.dst.phase = 1)

def Deliveries (st : State σ) (prior : SValuation → Prop) (s : Tree) (ex : SymExit) (ty : σ.Ty)
    (es : List (SymEdge σ)) : Prop :=
  ∀ edge ∈ es, Needed s edge → edge.passed = [] ∧ Delivers st prior ex ty edge.acts edge.call

theorem Intermediate.deliveries {es : List (SymEdge σ)} (h : Intermediate es) :
    Deliveries st prior s ex ty es := by
  intro edge mem need
  obtain ⟨none_, away, other⟩ := h edge mem
  rcases need with exit | finish | ⟨_, one⟩
  · rw [none_] at exit
    cases exit
  · exact absurd finish away
  · exact absurd one other

theorem deliveries_mk {pt : SourcePt} {s0 : Tree} (here : stmtAt f.body pt.pos = some s0)
    {est : List String} {k p : Nat} {owns : List (String × String)}
    (h : Delivers st prior ex ty acts call) :
    Deliveries st prior s ex ty (mkEdge f pt est k (some ((pt.pos, p), [])) acts call owns) := by
  intro edge mem _
  unfold mkEdge at mem
  rw [Option.map_some, Formed.stays_here here] at mem
  obtain ⟨x, hx, eq⟩ := List.mem_map.1 mem
  cases List.mem_singleton.1 hx
  have more := h.append ((leavingRootsBy posInfo f pt.pos pt.phase pt.pos p est).map Act.leave)
  cases call <;> cases eq <;> exact ⟨rfl, more⟩

theorem deliveries_add {es : List (SymEdge σ)} (h : Deliveries st prior s ex ty es)
    (pt : SourcePt) (leaves : List (Act σ)) :
    Deliveries st prior s ex ty (es.map fun e =>
      match e.call with
      | some c => { e with src := pt, call := some { c with after := c.after ++ leaves } }
      | none => { e with src := pt, acts := e.acts ++ leaves }) := by
  intro edge mem need
  obtain ⟨original, inside, rfl⟩ := List.mem_map.1 mem
  have needed : Needed s original := by split at need <;> exact need
  obtain ⟨passed, delivered⟩ := h original inside needed
  obtain ⟨src, k, dst, crossed, acts, call, owns, start, object, exit⟩ := original
  cases call <;> exact ⟨passed, Delivers.append delivered leaves⟩

end Kernel.DescribeProof.CalleeEnds
