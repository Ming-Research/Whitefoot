import Whitefoot.DescribeProof.CallWriteApart

/-!
# The parameter contributing a continuation write
-/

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
        ∃ step, step ∈ (match (st.targetsOf st.nodes.length ref).filter
          (fun u => u.root == t.root && u.path == t.path) with
          | [] => [none]
          | us => us.flatMap fun u => (st.captureSteps n u).map (·.map (· ++ steps))) := by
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
  obtain ⟨_, _, _, _, listed⟩ := h.writes _ _ _ transfer g.point rfl i j node.node
  unfold writtenPaths at listed
  rw [node.view, cut] at listed
  have one := listed_at_cut first listed
  rw [Act.writeListed, Bool.and_eq_true] at one
  exact selected_contribution one.2 only formal

section Authority

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {self : Boundary T K} {view : BodyView T} {n : Nat}
  {o : OverlapAt T} {tc : TypeCells T} {d : FormalReads} {ty : σ.Ty} {base : T}
  {ref : String} {v : SValuation} {t : RefTarget}

/-- Nonemptiness needs no physical selection. The universal counting
clause can be instantiated with constant readings for this purpose.
No position or coverage fact about the actual execution follows here. -/
theorem contribution_authority {y : PathAccess} {l : Loc T}
    (eff : eff2Check prog self view = none) (bound : n < view.nodes.length)
    (regions : RegionReads.ParameterListed σ tc self o d ty base)
    (member : y ∈ nodeContributes prog view n) (write : y.write = true)
    (root : y.path.root = .refParam d.parameter)
    (steps : o.stepwise y.path = true) (res : o.resolve y.path = some l) : d.writes ≠ [] := by
  obtain ⟨c, k, entry, cut⟩ := StateProof.OwnEntry.written_entry eff bound member write root steps res
  have same : l.known.root = .refParam d.parameter := by
    have here : l.known.root = l.root := by cases l <;> rfl
    exact here.trans ((ViewsProof.stepwise_at steps res).1.trans root)
  have read : RegionReads.CoversRead self o (RegionReads.positionTerms σ d)
      (fun _ => some 0) (fun _ => 0) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
    intro i eq
    have zero : (0 : Int) = (i : Int) := Option.some.inj eq
    change 0 = i
    omega
  have resolved : o.resolve c = some (.path ⟨.refParam d.parameter, l.known.steps.take k⟩) := by
    rw [cut, ← same]
    rfl
  obtain ⟨row, mem, _⟩ := regions.counted _ _ read c _ entry resolved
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
    (resolved : ∀ p ∈ view.written n, p.root = .refParam d.parameter →
      o.stepwise p = true ∧ ∃ l, o.resolve p = some l) : d.writes ≠ [] := by
  obtain ⟨p, mem, root, _⟩ := selected_contribution listed only formal
  obtain ⟨steps, l, res⟩ := resolved p mem root
  unfold BodyView.written at mem
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
  obtain ⟨own, write⟩ := List.mem_filter.mp hy
  exact contribution_authority eff bound regions (y := y) (List.mem_append_left _ own) write root steps res

/-- At a call use the substituted row, even if it designates no slot.
The contribution can be a callee effect or the node's own write. -/
theorem call_authority {info : CallInfo σ} {row : RowRegion}
    (eff : eff2Check prog self view = none) (bound : n < view.nodes.length)
    (regions : RegionReads.ParameterListed σ tc self o d ty base)
    (listed : info.writesListed st (((nodeContributes prog view n).filter (·.write)).map (·.path)) = true)
    (actual : (ref, row) ∈ callWrites σ info st.canon)
    (only : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (formal : st.formal? t.root = some d)
    (resolved : ∀ y ∈ nodeContributes prog view n, y.write = true → y.path.root = .refParam d.parameter →
      o.stepwise y.path = true ∧ ∃ l, o.resolve y.path = some l) : d.writes ≠ [] := by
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
  obtain ⟨steps, l, res⟩ := resolved y member write root
  exact contribution_authority eff bound regions member write root steps res

end Authority

end Kernel.DescribeProof.Returns
