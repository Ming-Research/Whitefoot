module

public import Whitefoot.DescribeProof.Returns.ObservationCuts
public import Whitefoot.DescribeProof.CallWriteApart

/-!
# The parameter contributing a continuation write
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

variable {σ : StateSetting} {st : State σ}

/-- A capture which stops at a known prefix supplies the unknown suffix
case. A missing parent target does the same. Neither removes the test. -/
private theorem capture_choice (st : State σ) (fuel : Nat) (t : RefTarget) :
    ∃ step, step ∈ st.captureSteps fuel t := by
  induction fuel generalizing t with
  | zero => exact ⟨none, List.mem_singleton_self _⟩
  | succ n ih =>
    have below (ref : String) (steps : List RStep) :
        ∃ step : Option (List RStep), step ∈ (match (st.targetsOf st.nodes.length ref).filter
          (fun u => u.root == t.root && u.path == t.path) with
          | [] => [none]
          | us => us.flatMap fun u =>
              (st.captureSteps n u).map (Option.map (fun xs : List RStep => xs ++ steps))) := by
      cases (st.targetsOf st.nodes.length ref).filter (fun u => u.root == t.root && u.path == t.path) with
      | nil => exact ⟨none, List.mem_singleton_self _⟩
      | cons u us =>
        obtain ⟨x, hx⟩ := ih u
        exact ⟨_, List.mem_flatMap.mpr ⟨u, List.mem_cons_self, List.mem_map_of_mem hx⟩⟩
    rw [State.captureSteps]
    dsimp only
    cases t.capture with
    | interval mode lo hi parent =>
      cases parent with
      | none => exact ⟨_, List.mem_singleton_self _⟩
      | some ref => exact below ref [.range lo hi]
    | element ref path => exact below ref (path.map SStep.code)
    | _ => exact ⟨_, List.mem_singleton_self _⟩

theorem selected_contribution {ref : String} {path : SPath} {written : List CodePath}
    {u : SValuation} {t : RefTarget} {d : FormalReads}
    (listed : st.writtenListed ref path written = true)
    (only : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected u (evalAll σ u st)) = [t])
    (formal : st.formal? t.root = some d) :
    ∃ p ∈ written, p.root = .refParam d.parameter ∧
      ∃ pair ∈ st.targetSteps t path, p.isAt pair.1 pair.2 = true := by
  have mem := (List.mem_filter.mp (only.symm ▸ List.mem_singleton_self t :
    t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected u (evalAll σ u st)))).1
  unfold State.writtenListed at listed
  have all := List.all_eq_true.mp listed t mem
  rw [formal] at all
  dsimp only at all
  obtain ⟨x, hx⟩ := capture_choice st (st.nodes.length + 1) t
  have choice : ∃ pair, pair ∈ st.targetSteps t path := by
    unfold State.targetSteps
    exact ⟨_, List.mem_map_of_mem hx⟩
  obtain ⟨⟨known, whole⟩, got⟩ := choice
  obtain ⟨p, hp, matched⟩ := List.any_eq_true.mp (List.all_eq_true.mp all (known, whole) got)
  obtain ⟨root, same⟩ := Bool.and_eq_true_iff.mp matched
  exact ⟨p, hp, beq_iff_eq.mp root, _, got, same⟩

private theorem listed_at_cut {T : Type} {evs : List (Ev T)} {written : List CodePath}
    (first : List (Act σ)) {act : Act σ} {rest : List (Act σ)}
    (listed : writesListed evs written st (first ++ act :: rest) = true) :
    act.writeListed (st.applyAll first) evs written = true := by
  induction first generalizing st with
  | nil =>
    rw [List.nil_append, writesListed, Bool.and_eq_true] at listed
    exact listed.1
  | cons a tail ih =>
    rw [List.cons_append, writesListed, Bool.and_eq_true] at listed
    exact ih listed.2

theorem continuation_transfer {R : Reader} {src : SourceProgram} {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt} {q : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {initial : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before info after initial inputs a1 args) :
    (SPt.of g.point, some (callContinuation (R.setting src) (initial.applyAll before) info), after) ∈
      (R.symbolic src).transfers (R.derives src) := by
  have mem := HeaderCounters.into_mem at_.into fun e => by cases e
  have found : (statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of g.point) = some initial := at_.state
  unfold SrcCode.transfers
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, mem, ?_⟩))
  dsimp only
  rw [found]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Keep the parameter of the selected target even if several formal
parameters happen to select the same physical place. This is the node's
own contribution, separate from any effects of the callee. -/
theorem continuation_contribution {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
    {i j n : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
    {o : OverlapAt R.BodyTy} {q : SPt} {before after first rest : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {initial state : State (R.setting src)}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (node : OwnWriteApart.NodeRow R w src made g i j body fn view n o)
    (away : (R.code src).siteAt g.point = none)
    (at_ : ArgumentsAt R src made earlier s g q before info after initial inputs a1 args)
    {ref path kind ver} (cut : after = first ++ .through ref path kind ver :: rest)
    (atCut : state = (callContinuation (R.setting src) (initial.applyAll before) info).applyAll first)
    {u : SValuation} {t : RefTarget} {d : FormalReads}
    (only : (state.targetsOf state.nodes.length ref).filter
      (RefTarget.selected u (evalAll (R.setting src) u state)) = [t])
    (formal : state.formal? t.root = some d) :
    ∃ p ∈ view.written n, p.root = .refParam d.parameter ∧
      ∃ pair ∈ state.targetSteps t path, p.isAt pair.1 pair.2 = true := by
  subst state
  have transfer := continuation_transfer at_
  obtain ⟨k, same, _, _, _, _, _, listed⟩ := h.writes _ _ _ transfer g.point rfl i j node.node
  obtain rfl : k = j := same (by have none_ := congrArg Option.isSome away; exact none_)
  unfold writtenPaths at listed
  rw [node.view, cut] at listed
  have one := listed_at_cut first listed
  rw [Act.writeListed, Bool.and_eq_true] at one
  exact selected_contribution one.2 only formal

section Authority

variable {T K : Type} [TypeSys T] [ContractReads K]
  {prog : Prog T K} {self : Boundary T K} {view : BodyView T} {n : Nat}
  {o : OverlapAt T} {tc : TypeCells T} {d : FormalReads} {ty : σ.Ty} {base : T}
  {ref : String} {v : SValuation} {t : RefTarget}

/-- Only declared entries need to resolve. A target can have an
unresolved suffix below the static prefix. -/
def DeclaredAt (boundary : Boundary T K) (site : OverlapAt T) : Prop :=
  ∀ e ∈ boundary.row, ∃ ts, site.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩)

omit [TypeSys T] [ContractReads K] in
/-- EFF-2 retains the contributing parameter even when the static
prefix is empty. Result placement also uses the precise cut, of the
access projected to the names the row gives its positions. -/
theorem declared_contribution {y : PathAccess} {param : String}
    (eff : eff2Check prog self view = none) (bound : n < view.nodes.length)
    (hy : y ∈ nodeContributes prog view n) (write : y.write = true) (root : y.path.root = .refParam param) :
    ∃ e ∈ self.row, e.cat = .writes ∧ e.root = param ∧
      e.steps.length ≤ (anchorSteps y.path.steps).length ∧
      (⟨.refParam e.root, e.steps⟩ : CodePath) = (view.rowAccess n y).path.upTo e.steps.length := by
  obtain ⟨shown, listed, same, shorter⟩ := ViewsProof.exhibited_cut (self := self) bound hy root
  obtain ⟨e, mem, cat, len, path⟩ := ViewsProof.entry_states eff listed
  obtain ⟨anchored, cut⟩ := shorter e.steps.length len
  have roots : SRoot.refParam e.root = .refParam param :=
    (congrArg CodePath.root (path.symm.trans cut)).trans root
  exact ⟨e, mem, cat (same.trans write), by injection roots, anchored, path.symm.trans cut⟩

/-- Nonemptiness needs no physical selection. The universal counting
clause can be instantiated with constant readings for this purpose.
No position or coverage fact about the actual execution follows here. -/
theorem contribution_authority {y : PathAccess}
    (eff : eff2Check prog self view = none) (bound : n < view.nodes.length)
    (regions : RegionReads.ParameterListed σ tc self o d ty base)
    (member : y ∈ nodeContributes prog view n) (write : y.write = true)
    (root : y.path.root = .refParam d.parameter) (atNode : DeclaredAt self o) : d.writes ≠ [] := by
  obtain ⟨e, mem, cat, param, _⟩ := declared_contribution eff bound member write root
  obtain ⟨ts, res⟩ := atNode e mem
  have entry : (true, (⟨.refParam e.root, e.steps⟩ : CodePath)) ∈ comparedCovers self := by
    refine List.mem_append_left _ (List.mem_map.mpr ⟨e, mem, ?_⟩)
    change (e.cat == .writes, (⟨.refParam e.root, e.steps⟩ : CodePath)) = _
    rw [cat]
    rfl
  have read : RegionReads.CoversRead self o (RegionReads.positionTerms σ d)
      (fun _ => some 0) (fun _ => 0) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
    intro i eq
    have zero : (0 : Int) = (i : Int) := Option.some.inj eq
    change 0 = i
    omega
  have resolved : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam d.parameter, ts⟩) := by
    rw [← param]
    exact res
  obtain ⟨row, mem, _⟩ := regions.counted _ _ read _ _ entry resolved
  intro empty
  rw [empty] at mem
  cases mem

/-- At a through act the write belongs to the node itself. -/
theorem edge_authority {path : SPath}
    (eff : eff2Check prog self view = none) (bound : n < view.nodes.length)
    (regions : RegionReads.ParameterListed σ tc self o d ty base)
    (listed : st.writtenListed ref path (view.written n) = true)
    (only : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (formal : st.formal? t.root = some d)
    (atNode : DeclaredAt self o) : d.writes ≠ [] := by
  obtain ⟨p, mem, root, _⟩ := selected_contribution listed only formal
  unfold BodyView.written at mem
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
  obtain ⟨own, write⟩ := List.mem_filter.mp hy
  exact contribution_authority eff bound regions (y := y) (List.mem_append_left _ own) write root atNode

/-- At a call use the substituted row, even if it designates no slot.
The contribution can be a callee effect or the node's own write. -/
theorem call_authority {info : CallInfo σ} {row : RowRegion}
    (eff : eff2Check prog self view = none) (bound : n < view.nodes.length)
    (regions : RegionReads.ParameterListed σ tc self o d ty base)
    (listed : info.writesListed st (((nodeContributes prog view n).filter (·.write)).map (·.path)) = true)
    (actual : (ref, row) ∈ callWrites σ info st.canon)
    (only : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (formal : st.formal? t.root = some d)
    (atNode : DeclaredAt self o) : d.writes ≠ [] := by
  have mem := (List.mem_filter.mp (only.symm ▸ List.mem_singleton_self t :
    t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).1
  unfold CallInfo.writesListed at listed
  have targets := List.all_eq_true.mp listed (ref, row) actual
  dsimp only at targets
  have check := List.all_eq_true.mp targets t mem
  rw [formal] at check
  dsimp only at check
  obtain ⟨_, _, all⟩ := (Option.any_eq_true _ _).mp check
  obtain ⟨x, hx⟩ := capture_choice st (st.nodes.length + 1) t
  have choice : ∃ pair, pair ∈ st.targetSteps t [] := by
    unfold State.targetSteps
    exact ⟨_, List.mem_map_of_mem hx⟩
  obtain ⟨⟨known, whole⟩, got⟩ := choice
  obtain ⟨p, hp, matched⟩ := List.any_eq_true.mp (List.all_eq_true.mp all (known, whole) got)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
  obtain ⟨member, write⟩ := List.mem_filter.mp hy
  have root : y.path.root = .refParam d.parameter := beq_iff_eq.mp (Bool.and_eq_true_iff.mp matched).1
  exact contribution_authority eff bound regions member write root atNode

end Authority

section AtTransfer

variable {R : Reader} {w : Witness R} {permits : HostPermits}
  {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {i j n : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
  {o : OverlapAt R.BodyTy} {S : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {v : SValuation} {ref ver : String} {t : RefTarget} {d : FormalReads} {ty : (R.setting src).Ty}

/-- At a node of a body the row resolves every declaration, even at an
argument cut with no physical writes. -/
theorem node_declarations (h : DescribePremises w permits src env start received) {b : Body R.BodyTy}
    {here : Node R.BodyTy} (hb : (R.bodies src)[i]? = some b) (atNode : b.nodes[j]? = some here)
    (seen : viewAt (R.functions src) (R.nodeStates src) w.views i j = some (fn, view, n, o)) :
    DeclaredAt fn.boundary o := by
  letI := R.bodyTypes src
  obtain ⟨found, _, rfl, rfl⟩ := ViewsProof.viewAt_some seen
  have rows := (ViewsProof.clauses h.ownership.views.agree.program).rows
  have all := (Bool.and_eq_true_iff.mp (ViewsProof.functionsAll_at rows hb found)).1
  have same := List.all_eq_true.mp all j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atNode).1)
  unfold OverlapAt.sameRow at same
  intro e mem
  have steps := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).1 e mem)).2
  have plain := (h.summaries fn (ViewsProof.fn_name found).1).1 e mem
  obtain ⟨ts, res, _⟩ := declaration_resolves (e := e) steps plain
  exact ⟨ts, res⟩

theorem edge_authority_at (h : DescribePremises w permits src env start received)
    (node : OwnWriteApart.NodeRow R w src m f i j body fn view n o)
    {path kind written held}
    (edge : OnEdge R src m prior s f [.through ref path kind written] S a held)
    (only : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v S)) = [t])
    (formal : S.formal? t.root = some d) (mem : (t.root, ver) ∈ S.roots) (typed : S.tyOf ver = some ty) :
    d.writes ≠ [] := by
  letI := R.bodyTypes src
  obtain ⟨initial, _, pre, post, _, transfer, rfl, _, _⟩ := edge
  rw [List.append_assoc, List.cons_append, List.nil_append] at transfer
  obtain ⟨k, _, ⟨qt, stands, atPoint⟩, b, _, hb, atNode, listed⟩ := h.writes _ _ _ transfer f.point rfl i j node.node
  have seen := ViewsProof.viewAt_within node.view k
  have bound := (ViewsProof.node_at h.ownership.views.agree hb atNode seen).bound
  unfold writtenPaths at listed
  rw [seen] at listed
  have one := listed_at_cut pre listed
  rw [Act.writeListed, Bool.and_eq_true] at one
  obtain ⟨_, _, regions⟩ := h.regions _ initial pre _ transfer qt stands i k atPoint body fn view _ _
    node.code seen t.root ver d ty mem formal typed (h.ends _ initial pre _ transfer t.root d formal)
  exact edge_authority node.eff2 bound regions one.2 only formal (node_declarations h hb atNode seen)

theorem call_authority_at (h : DescribePremises w permits src env start received)
    (node : OwnWriteApart.NodeRow R w src m f i j body fn view n o)
    {q before info after inputs args row}
    (at_ : ArgumentsAt R src m prior s f q before info after S inputs a args)
    (actual : (ref, row) ∈ callWrites (R.setting src) info (S.applyAll before).canon)
    (only : ((S.applyAll before).targetsOf (S.applyAll before).nodes.length ref).filter
      (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll before))) = [t])
    (formal : (S.applyAll before).formal? t.root = some d)
    (mem : (t.root, ver) ∈ (S.applyAll before).roots) (typed : (S.applyAll before).tyOf ver = some ty) :
    d.writes ≠ [] := by
  letI := R.bodyTypes src
  have transfer : (SPt.of f.point, some S, before ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact (CallWriteApart.call_formed h.accepts h.reads at_.into at_.state).2
  have call : (SPt.of f.point, some (S.applyAll before), info) ∈ (R.symbolic src).calls (R.derives src) := by
    have found : (statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of f.point) = some S := at_.state
    unfold SrcCode.calls
    refine List.mem_filterMap.mpr ⟨_, HeaderCounters.into_mem at_.into (fun e => by cases e), ?_⟩
    dsimp only
    rw [found]
    rfl
  obtain ⟨k, _, ⟨qt, stands, atPoint⟩, ⟨b, _, hb, atNode⟩, listed⟩ :=
    h.callWrites _ _ _ call f.point rfl i j node.node
  have seen := ViewsProof.viewAt_within node.view k
  have bound := (ViewsProof.node_at h.ownership.views.agree hb atNode seen).bound
  unfold contributedPaths at listed
  rw [seen] at listed
  obtain ⟨_, _, regions⟩ := h.regions _ S before [] transfer qt stands i k atPoint body fn view _ _
    node.code seen t.root ver d ty mem formal typed (h.ends _ S before [] transfer t.root d formal)
  exact call_authority node.eff2 bound regions listed actual only formal (node_declarations h hb atNode seen)

end AtTransfer

end Kernel.DescribeProof.Returns
