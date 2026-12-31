module

public import Whitefoot.DescribeProof.ReferentVersions.HeaderDeclarations
public import Whitefoot.DescribeProof.ReferentVersions.HeaderStatements

/-! # From a write in the ownership analysis to a loop header region (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions.HeaderOrigins

open DescribeProof ViewsProof

theorem same_write {T : Type} [DecidableEq T] {o : OverlapAt T} {l : Loc T} {x : String}
    {writes : List PathAccess} (same : o.sameAccess writes true true l = true)
    (root : l.root = .refParam x) :
    ∃ p : CodePath, (⟨true, p⟩ : PathAccess) ∈ writes ∧ p.root = .refParam x ∧ l ∈ o.reached true p := by
  unfold OverlapAt.sameAccess at same
  obtain ⟨_, same⟩ := Bool.and_eq_true_iff.mp same
  rw [root] at same
  obtain ⟨⟨write, p⟩, mem, says⟩ := List.any_eq_true.mp same
  obtain ⟨both, _⟩ := Bool.and_eq_true_iff.mp says
  obtain ⟨kind, reaches⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨written, named⟩ := Bool.and_eq_true_iff.mp kind
  have yes : write = true := by simpa using written
  subst write
  exact ⟨p, mem, beq_iff_eq.mp named, List.contains_iff_mem.mp reaches⟩

/-- Use the ownership state at the writing node, which can differ from
the entry and from the node where the holder was bound. -/
theorem node_write {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}
    {i j : Nat} {f : Fn T K} {v : BodyView T} {c : Ctx T} {st : AState T} {node : Node T}
    {a : SAccess T} {l : Loc T} {x : String}
    (va : ViewsAgree tc pr bodies prog states vm)
    (hf : prog.fn? (vm.name i) = some f) (hv : f.body = some v)
    (atNode : nodeAt? tc bodies pr i j = some (c, st, node))
    (access : a ∈ nodeAccesses oneRead c st node.evs) (write : (a.kind != .read) = true)
    (member : l ∈ a.locs) (root : l.root = .refParam x) :
    vm.node i j < v.nodes.length ∧ ∃ p : CodePath,
      (⟨true, p⟩ : PathAccess) ∈ nodeContributes prog v (vm.node i j) ∧
      p.root = .refParam x ∧ l ∈ (states (vm.name i) (vm.node i j)).reached true p := by
  obtain ⟨b, hb, _, hn, same⟩ := nodeAt?_some atNode
  have view : viewAt prog states vm i j =
      some (f, v, vm.node i j, states (vm.name i) (vm.node i j)) := by
    unfold viewAt
    rw [hf, Option.bind_some, hv]
    rfl
  refine ⟨(node_at va hb hn view).bound, ?_⟩
  have checked := nodeAccesses_all (kw := oneRead) (q := fun u => u.locs.all
      ((states (vm.name i) (vm.node i j)).sameAccess (nodeContributes prog v (vm.node i j))
        (u.kind != .read) true)) (fun _ => rfl) atNode (clauses va.program).accesses (by
    intro s e h
    rw [same] at h ⊢
    refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun z hz => ?_
    exact (event_contributed (tc := tc) (pr := pr) (b := b) (j := j) hf hv h).1 u
      (List.mem_append_left _ hu) z hz)
  have hit := List.all_eq_true.mp (List.all_eq_true.mp checked a access) l member
  rw [write] at hit
  exact same_write hit root

/-- The entry view fixes the function. The contributing node can be elsewhere in its body. -/
def Contributes (R : Reader) (w : Witness R) (src : SourceProgram) (g : SourceFn)
    (body : Body R.BodyTy) (d : FormalReads) (change : ChangedPlace) : Prop :=
  ∀ i j f b n o, w.nodeOf.node (entryOf g) = some (i, j) →
    (R.bodies src)[i]? = some body →
    viewAt (R.functions src) (R.nodeStates src) w.views i j = some (f, b, n, o) →
    ∃ k < b.nodes.length, ∃ p : CodePath,
      (⟨true, p⟩ : PathAccess) ∈ nodeContributes (R.functions src) b k ∧
      p.root = .refParam d.parameter ∧ staticSteps p.steps <+:
        (change.known.map SStep.code ++ change.word.toList.map RStep.measure)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
    {body : Body R.BodyTy} {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {st : State (R.setting src)} {r : String} {d : FormalReads} {change : ChangedPlace}

/-- Path alignment is checked at the writing node. The statement's
location must be a write, even if a prior borrow reached it too. -/
theorem contributes_of_node (H : StaticPremises w permits src env start received)
    {i j : Nat} {c : Ctx R.BodyTy} {s : AState R.BodyTy} {node : Node R.BodyTy}
    {a : SAccess R.BodyTy} {l : Loc R.BodyTy} {entryIndex : Nat}
    (entry : w.nodeOf.node (entryOf g) = some (i, entryIndex))
    (atNode : nodeAt? (R.cells src) (R.bodies src) (R.answers src) i j = some (c, s, node))
    (access : a ∈ nodeAccesses oneRead c s node.evs) (write : (a.kind != .read) = true)
    (member : l ∈ a.locs) (root : l.root = .refParam d.parameter)
    (aligned : ∀ p : CodePath, p.root = .refParam d.parameter →
      l ∈ (R.nodeStates src (w.views.name i) (w.views.node i j)).reached true p →
      staticSteps p.steps <+: (change.known.map SStep.code ++ change.word.toList.map RStep.measure)) :
    Contributes R w src g body d change := by
  letI := R.bodyTypes src
  intro k m f b n o atEntry _ view
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atEntry.symm.trans entry))
  obtain ⟨hf, hv, _⟩ := viewAt_some view
  obtain ⟨bound, p, hit, key, reached⟩ :=
    node_write H.ownership.views.agree hf hv atNode access write member root
  exact ⟨_, bound, p, hit, key, aligned p key reached⟩

/-- Select the path once at the function's unique entry view. -/
theorem Contributes.region (source : Contributes R w src g body d change)
    (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d) :
    ∃ region ∈ d.writes, ∃ steps, writtenAs region steps = true ∧
      staticSteps steps <+: (change.known.map SStep.code ++ change.word.toList.map RStep.measure) := by
  have saved := row
  obtain ⟨i, j, f, b, n, o, node, code, view, _⟩ := saved
  obtain ⟨k, bound, path, hit, root, pre⟩ := source i j f b n o node code view
  obtain ⟨region, mem, steps, written, cut⟩ :=
    FnRow.contribution_region row H hg name into entry formal root (by
      intro i' j' f' b' n' o' node' _ view'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (node'.symm.trans node))
      have same : b' = b := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (view'.symm.trans view))).2).1
      subst b'
      exact ⟨k, bound, hit⟩)
  exact ⟨region, mem, steps, written, cut.trans pre⟩

end Kernel.ReferentVersions.HeaderOrigins
