import Whitefoot.DescribeProof.Forms.Walks
import Whitefoot.DescribeProof.HostPassed
import Whitefoot.DescribeProof.InPlaceCalls
import Whitefoot.DescribeProof.RootTypes.Typed

/-!
# Host arguments at a continuation (#2192)

The control retains the owned arguments and the places selected for
writing. The distinction between a reference and a range comes from
the check on the full argument list before the control was made.
-/

namespace Kernel.DescribeProof.HostCalls

open FormsProof

/-- The walk of all the arguments has one end independently of what
the target does with their values. -/
theorem ends_arguments {P : Type} {r : StrandReach} (prm : RowParams) (source : Source)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (trees : List Tree) :
    Ends (P := P) r (withAtoms prm source act scope fuel trees) := by
  induction trees with
  | nil => exact Ends.gives []
  | cons a tail ih =>
    exact Ends.andThen (V := fun h k => withAtoms prm source act scope fuel tail fun hs => k (h :: hs))
      (ends_atom prm source act scope fuel a) fun h =>
        Ends.andThen (V := fun hs k => k (h :: hs)) ih fun hs => Ends.gives (h :: hs)

/-- Recover the complete list before the control discards references.
The argument events and store are precisely those of the row. -/
theorem target_inputs {r : StrandReach} {prm : RowParams} {source : Source}
    {act : ActId} {scope : List (String × String)} {fuel : Nat} {trees : List Tree}
    {mk : SourcePt → List Passed → SourcePt} {t : CallTarget} {dest : Place} {resume : Option SourcePt}
    {u store : Store} {acc events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {d : Place} {writes : List Place} {next : SourcePt}
    (ran : execRow r (targetRow mk prm source act scope fuel t trees dest resume) u acc =
      .ok store events (.host fn args waits d writes next)) :
    d = dest ∧ resume = some next ∧ waits = t.waits ∧ (∃ names, t.kind = .host fn names false) ∧
    ∃ hs bindings more, passArgs t.params hs = .ok bindings ∧ events = acc ++ more ∧
      Walks (Q := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store more hs) ∧
      FormsProof.Passes (P := SourcePt) r u (withAtoms prm source act scope fuel trees) (.gives store more hs) := by
  obtain ⟨fin, walk, prefix_⟩ := ends_arguments (P := SourcePt) (r := r) prm source act scope fuel trees u
  unfold targetRow at ran
  cases fin with
  | stops why =>
    rw [walk (fun hs => enterTarget mk t hs dest resume) acc] at ran
    cases ran
  | gives v more hs =>
    rw [walk (fun hs => enterTarget mk t hs dest resume) acc] at ran
    unfold enterTarget withPassed at ran
    cases pass : passArgs t.params hs with
    | error why => simp [pass, execRow] at ran
    | ok bindings =>
      rw [pass] at ran
      cases resume with
      | none => cases ran
      | some q =>
        cases kind : t.kind with
        | supplied entry => rw [kind] at ran; cases ran
        | host hostFn names ends =>
          rw [kind] at ran
          cases ends with
          | true =>
            simp only [↓reduceIte] at ran
            split at ran <;> cases ran
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, execRow] at ran
            cases ran
            exact ⟨rfl, rfl, rfl, ⟨names, rfl⟩, hs, bindings, more, pass, rfl, walk, prefix_⟩

/-- Read the operands in parameter order, before the split into owned
arguments and reference writes. -/
def operands {σ : StateSetting} (st : State σ) (info : CallInfo σ) (v : SValuation) : List Held :=
  info.contract.params.filterMap fun x =>
    (info.passed x).bind fun y => contentIn (evalAll σ v st) (st.canon y)

private theorem passed_entry {σ : StateSetting} {info : CallInfo σ} {st : State σ}
    (formed : info.argumentsFormed st = true) {x y : String}
    (mem : (x, y) ∈ info.values ++ info.refs) : info.passed x = some y := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, keys⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  have unique : ((info.values ++ info.refs).map (·.1)).Nodup := by
    rw [List.map_append]
    exact of_decide_eq_true keys
  have found := StateProof.Bounds.lookup_mem_nodup _ unique mem
  rw [RootTypes.lookup_append] at found
  unfold CallInfo.passed
  cases h : info.values.lookup x <;> rw [h] at found <;> exact found

private theorem read_parts {σ : StateSetting} {info : CallInfo σ} {st : State σ} (v : SValuation)
    (formed : info.argumentsFormed st = true)
    (parts : List (String × List (Act σ) × String × Bool))
    (mem : ∀ p ∈ parts, (p.1, p.2.2.1) ∈ info.values ++ info.refs) :
    ((parts.map (·.1)).filterMap fun x =>
      (info.passed x).bind fun y => contentIn (evalAll σ v st) (st.canon y)) =
      parts.filterMap fun p => contentIn (evalAll σ v st) (st.canon p.2.2.1) := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, passed_entry formed (mem p List.mem_cons_self),
      Option.bind_some, ih fun q hq => mem q (List.mem_cons_of_mem _ hq)]

/-- Splitting the evaluated arguments into values and references preserves
the order in which the caller supplies them to the host. -/
theorem call_operands {σ : StateSetting} {info : CallInfo σ} {st : State σ}
    {value : String → Tree → Option (List (Act σ) × String)} {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {acts : List (Act σ)}
    (made : callInfoBy value dc nm result site = some (acts, info))
    (formed : info.argumentsFormed st = true) (names : dc.args.map (·.1) = info.contract.params) :
    ∃ parts : List (String × List (Act σ) × String × Bool),
      (dc.args.mapM fun (n, a) => do
        let ty ← dc.decl.ctx.params.lookup n
        let (as, y) ← value (nm s!"argument {n}") a
        return (n, as, y, (σ.referent ty).isSome)) = some parts ∧
      acts = parts.flatMap (·.2.1) ∧ ∀ v, operands st info v =
        parts.filterMap fun p => contentIn (evalAll σ v st) (st.canon p.2.2.1) := by
  unfold callInfoBy at made
  obtain ⟨parts, built, eq⟩ := Option.map_eq_some_iff.1 made
  have order : parts.map (·.1) = dc.args.map (·.1) := by
    clear eq
    generalize dc.args = args at built ⊢
    induction args generalizing parts with
    | nil => simp at built; subst parts; rfl
    | cons a tail ih =>
      rw [List.mapM_cons] at built
      obtain ⟨b, headBuilt, more⟩ := Option.bind_eq_some_iff.1 built
      obtain ⟨rest, tailBuilt, last⟩ := Option.bind_eq_some_iff.1 more
      obtain ⟨ty, _, val⟩ := Option.bind_eq_some_iff.1 headBuilt
      obtain ⟨⟨as, y⟩, _, first⟩ := Option.bind_eq_some_iff.1 val
      cases first
      cases last
      rw [List.map_cons, List.map_cons, ih rest tailBuilt]
  refine ⟨parts, built, ?_, ?_⟩
  · cases eq
    rfl
  · intro v
    unfold operands
    rw [← names, ← order]
    apply read_parts v formed
    intro p hp
    cases eq
    rcases p with ⟨n, as, y, b⟩
    cases b
    · exact List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hp, rfl⟩)
    · exact List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hp, rfl⟩)

theorem held_operands {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} (good : info.argumentsFormed st = true)
    (ret : ReturnArgs σ st info v params) : params.map (·.held) = operands st info v := by
  obtain ⟨names, each⟩ := EntryFrame.given good ret
  unfold operands
  rw [← names]
  clear names ret
  induction params with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, entry⟩ := each p List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.filterMap_cons, entry.passed, Option.bind_some, entry.content]
    exact congrArg (List.cons p.held) (ih fun e he => each e (List.mem_cons_of_mem _ he))

theorem passed_modes : ∀ {ps : List (String × PassMode)} {hs : List Held} {bindings : List (String × Held)},
    passArgs ps hs = .ok bindings → hs.map (·.base.isSome) = ps.map (·.2 == .rangeRef)
  | [], [], _, _ => rfl
  | [], _ :: _, _, pass => by cases pass
  | _ :: _, [], _, pass => by cases pass
  | (x, mode) :: ps, v :: hs, _, pass => by
    rw [passArgs] at pass
    cases tail : passArgs ps hs with
    | error why => rw [tail] at pass; cases pass
    | ok rest =>
      rw [tail] at pass
      rw [List.map_cons, List.map_cons, passed_modes tail]
      cases mode <;> cases v <;> first | rfl | cases pass

variable {R : Reader} {src : SourceProgram} {t : CallTarget} {sig : EntrySig (R.setting src)}
  {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}

theorem passed_ranges (agree : DeclarationAgrees R src t sig ty written d)
    {params : List (RootEntry (R.setting src).toRelSetting)} {bindings : List (String × Held)}
    (names : params.map (fun e => (e.name, e.ty)) = d.ctx.params)
    (pass : passArgs t.params (params.map (·.held)) = .ok bindings) :
    ∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome := by
  have keys : params.map (·.name) = t.params.map (·.1) := by
    have both := congrArg (List.map Prod.fst) (names.trans agree.types)
    rw [List.map_map, List.map_map] at both
    exact both.trans agree.params.1
  intro e mem
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.1 mem
  have named := congrArg (fun l : List String => l[i]?) keys.symm
  have modes := congrArg (fun l : List Bool => l[i]?) (passed_modes pass)
  simp only [List.getElem?_map, at_, Option.map_some] at named modes
  obtain ⟨p, there, eq⟩ := Option.map_eq_some_iff.1 named
  rw [there] at modes
  rw [← eq, agree.ranges p (List.mem_of_getElem? there)]
  exact Option.some.inj modes

/-- Use one covered valuation to recover the parameter entries. Every
other valuation gives those same entries up to the unused root names. -/
theorem host_inputs {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {s : StrandId} {g : Frame SourcePt} {store : Store} {events : List RowEvent}
    {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs values : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 values)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 values)
    (five : (SPt.of g.point).phase ≠ 5)
    (agree : DeclarationAgrees R src t sig ty written d) (formed : sig.formed = true)
    (name : fn = t.name) (declared : (R.stateParams src).declared t.name = some d)
    {hs : List Held} {bindings : List (String × Held)} (pass : passArgs t.params hs = .ok bindings)
    (actual : ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      operands (st.applyAll before) info v = hs) :
    info.callee = t.name ∧ info.contract = d.contract ∧ info.ctx = d.ctx ∧ info.resultTy = ty ∧
    ∃ params targets, HostPassed (R.setting src) sig args writes params targets ∧
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ReturnArgs (R.setting src) (st.applyAll before) info v params := by
  obtain ⟨edge, owed⟩ := InPlaceCalls.continuation_given h.accepts h.reads at_.into five
  have transfer := EntryRows.owed_transfer h.reads owed at_.state
  obtain ⟨_, _, v, hv, cov⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  have each := given.2.2.2.2.2
  obtain ⟨params, ret, callee, owned, places⟩ := each v hv cov
  have same := callee.symm.trans name
  obtain ⟨_, dec, contract, ctx, result⟩ := edge.contract
  rw [same] at dec
  cases declared.symm.trans dec
  have good := EntryRows.owed_formed h.accepts owed at_.state
  have held := (held_operands good ret).trans (actual v hv cov)
  have ranges := passed_ranges agree (ret.1.trans (by rw [ctx])) (bindings := bindings) (by rw [held]; exact pass)
  obtain ⟨targets, passed⟩ := host_passed agree formed same ctx good
    ret ranges owned places
  refine ⟨same, contract, ctx, result.trans agree.result.1, params, targets, passed, ?_⟩
  intro u hu cover
  obtain ⟨other, args_, _⟩ := each u hu cover
  exact InPlaceCalls.args_alike args_ ret.1 (held.trans ((held_operands good args_).trans (actual u hu cover)).symm)

end Kernel.DescribeProof.HostCalls
