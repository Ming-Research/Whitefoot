import Whitefoot.OwnProofs.Exits
import Whitefoot.OwnProofs.SharesKept

/-!
# The steps that keep the shared targets

Each kind of step keeps `Realized.AllShare`, for every program. A row keeps the
targets its frames share (`SharesKept.after_row`); the theorems here take them
through what the step's control does to the store and the stack.
-/

namespace Kernel
namespace StepShares

open RowShares SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-! ## Steps that move the frame along an edge -/

/-- A self transfer keeps the invariant: each parameter takes the reference its
argument temporary held, of the parameter's type, and the row writes nothing
an older frame reads. -/
theorem transfer_step (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) {n : P} (hres : R.result m st f = .ok store evs (.goto n)) {fn j : Nat}
    {b : Body Ty} {node : Node Ty} {a out : AState Ty} (at' : At R m st f store evs (.goto n) fn j b node a out)
    (transfers : node.transfers = true) (stored : m'.store = store) {X : Strand P}
    (strands : m'.strands = Strands.setL m.strands X) (id : X.id = s)
    (stack : X.frames = { f with point := n } :: callers) : R.AllShare m' := by
  have reach := hfrom.1
  have live := live_of hfrom
  have hs := hfrom.2.2.1
  have run := running_of hfrom hp hm hfr
  have shares := hfrom.2.2.2.2
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have top : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have old := ranges_at live hfrom.2.1 hs top
  obtain ⟨ranges, single⟩ := Suspended.transfer_ranges reach run hres at'.point at'.body at'.atNode transfers old
  obtain ⟨k, next, kind⟩ := SelfTransfer.target at'.atNode at'.control (fun _ => single)
  have zero : k = 0 := kind.elim (fun h => by simp [transfers] at h) And.right
  subst zero
  obtain ⟨whole, _⟩ := BinderSet.transfer_whole reach run hres at'.point at'.body at'.atNode transfers
  have sameRow := (ExitSeparate.row_apart (Z := Suspended.Older f.act) hres (by
    intro x hx write named
    obtain ⟨y, place, _⟩ := whole x hx write
    rw [place] at named
    exact Nat.lt_irrefl _ named.2)).1
  have types : R.rootTy st.frames store = R.rootTy st.frames m.store := by
    refine WaitingKept.types_kept reach run hres at'.point at'.body at'.atNode (fun _ hk => hk)
      fun _ _ _ y p q begins => ?_
    rw [single] at begins
    cases List.mem_singleton.mp begins
  have typesX : R.rootTy X.frames = R.rootTy st.frames := by
    funext u
    simp only [Realized.rootTy, stack, hfr]
    rw [stackRootTy_point at'.point next]
  have wf : rangesWellFormed m'.store = true := by rw [stored]; exact ranges
  have own : m'.strand? s = some X := own_strand hfrom strands id
  have order := StackOrder.activationOrder reach mem
  rw [hfr] at order
  let d := SelfTransfer.TransferRow.ofStep R s j reach.1 (ExitHistory.recording reach) at'.body transfers single
    hres at'.acts at'.leaves
  refine allShare_step hfrom strands id wf (fun t o ne ho r reads => ?_) fun g hg => ?_
  · rw [stored]
    exact (row_unread reach hfrom.2.1 run hfr hres ne ho).root r reads
  have hg' := hg
  rw [stack] at hg'
  rcases List.mem_cons.mp hg' with rfl | below
  · have start : 0 < b.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp at'.atNode).1
    obtain ⟨a', G, state, shared⟩ := entry_shares (v := R.val m' { f with point := n }) (u := store)
      (rt := R.rootTy X.frames store) (act := f.act) reach at'.body start ranges (by
        intro x t param
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp param
        obtain ⟨held, temp, root, entry, some⟩ := d.reference hi
        obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.mp some
        obtain ⟨z, sel⟩ := targets_sel targets
        refine ⟨held, z, root, entry, sel, ?_⟩
        have typed := (shares live s st hs f top).2 fn j b at'.point at'.body i x t hi held z temp sel
        have roots := StackOrder.parameterRoots reach f.act b i x t hi (tempName "arg" i) (by simp) held ts temp
          targets
        have older : Suspended.Older f.act (selRoot z) := by
          obtain ⟨reached, outside⟩ := of_selects roots (sel_selects targets sel)
          cases r : selRoot z with
          | binding c y =>
            rw [r] at reached outside
            refine ⟨reached.1, Nat.lt_of_le_of_ne reached.2 fun eq => ?_⟩
            exact outside y (by rw [show c = f.act from Prod.ext reached.1 eq])
          | constant c => exact True.intro
          | state o => exact True.intro
          | frozen o => exact True.intro
          | word o => exact True.intro
        rw [typesX, types, RowTail.typed_congr (s := store) (u := m.store) (by
          cases z <;> exact sameRow.root _ older)]
        exact typed)
    refine ⟨⟨fn, 0, b, a', G, next, at'.body, state, ?_⟩, ?_⟩
    · rw [stored]
      exact shared
    · intro fn' j' b' point body i x t param held z root sel
      have point : R.nodeOf n = some (fn', j') := point
      rw [next] at point
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
      rw [at'.body] at body
      obtain rfl := Option.some.inj body
      rw [stored] at root
      have none := d.cleared (i := i) (List.getElem?_eq_some_iff.mp param).1
      have root : d.store.root? (.binding d.act (tempName "arg" i)) = some held := root
      rw [none] at root
      cases root
  · have lt := (List.pairwise_cons.mp order).1 g below
    have mem' : g ∈ st.frames := by rw [hfr]; exact List.mem_cons_of_mem _ below
    have named : ∀ r, Named R m.store g r → Suspended.Older f.act r := by
      intro r names
      have reached := (named_at reach live hs mem' names).1
      cases r with
      | binding c y => exact ⟨reached.1.trans lt.1, Nat.lt_of_le_of_lt reached.2 lt.2⟩
      | constant c => exact True.intro
      | state o => exact True.intro
      | frozen o => exact True.intro
      | word o => exact True.intro
    refine waiting_lands hfrom hfr own stack below below wf ?_
    rw [stored]
    exact Keeps.kept reach old (.of_same fun x => sameRow.root _ lt) (fun r names => sameRow.root r (named r names))
      (fun r _ => by rw [typesX, types]) (shares live s st hs g mem')

/-- A row that goes on at a node of its function. -/
theorem _root_.Kernel.gotoStepShares : GotoStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs n hfrom hp hm hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  have strands := Strands.goto_strands step
  have stored := ControlSame.goto_store step
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at stored
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 (running_of hfrom hp hm hfr) hres
  have id := ExitOthers.strand_id hfrom.2.2.1
  cases kind : node.transfers with
  | true => exact transfer_step hfrom hp hm hfr hres at' kind stored strands id rfl
  | false =>
    obtain ⟨k, next, edge⟩ := SelfTransfer.target at'.atNode at'.control (fun h => by rw [kind] at h; cases h)
    have edge : k ∈ node.succ ∨ node.back = some k := by
      rcases edge with ⟨_, edge⟩ | ⟨no, _⟩
      · exact edge
      · rw [kind] at no
        cases no
    exact allShare_moved hfrom hp hm hfr hres at' kind stored strands id rfl next edge

/-- A node whose last event is no transfer runs an ordinary row. -/
theorem ordinary_of (reach : R.Reached m) {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
    {a out : AState Ty} (at' : At R m st f store evs ctl fn j b node a out)
    (last : ∀ callee n, node.evs.getLast? ≠ some (.transfer callee n)) : node.transfers = false := by
  cases kind : node.transfers with
  | false => rfl
  | true =>
    have single := SelfTransfer.singleton reach.1.2.2.2.1 at'.body at'.atNode at'.formed kind
    exact (last fn b.params.length (by rw [single]; rfl)).elim

/-- A row that leaves scopes. -/
theorem _root_.Kernel.scopeExitStepShares : ScopeExitStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs es rs n hfrom hp hm hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  obtain ⟨ps, strands⟩ := Strands.scopeExit_strands step
  have stored := ControlSame.scopeExit_store step
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at stored
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 (running_of hfrom hp hm hfr) hres
  have id := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨k, next, edge⟩ := ScopeExit.next_of_scopeExit (c := ctxAt R.tc (R.pr fn) b j) at'.atNode at'.control
  have kind : node.transfers = false := by
    refine ordinary_of hfrom.1 at' fun callee i last => ?_
    have control := at'.control
    simp [controlMatches, last, Ev.goesOn, Ev.endsStep] at control
  exact allShare_moved hfrom hp hm hfr hres at' kind stored strands id rfl next edge

/-- The node an atomic statement's end goes on at. -/
theorem next_of_atomicEnd {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Valuation} {a : AState Ty} {node : Node Ty} {act : ActId} {n : P}
    (atNode : c.body.nodes[c.node]? = some node)
    (control : controlMatches c fn prog nodeOf val a node.evs store act (.atomicEnd n) = true) :
    (∃ x, node.evs.getLast? = some (.atomicEnd x)) ∧
      ∃ k, nodeOf n = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
  unfold controlMatches at control
  generalize nodeReleases c a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  replace control := (Bool.and_eq_true_iff.mp control).2
  split at control
  · rename_i x last
    refine ⟨⟨x, last⟩, ?_⟩
    simp only [atNode, Option.map_some, Option.getD_some] at control
    cases next : nodeOf n with
    | none => simp [next] at control
    | some pair =>
      obtain ⟨g, k⟩ := pair
      simp only [next, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at control
      exact ⟨k, by rw [control.1], control.2⟩
  · cases control

/-- A row that completes an atomic statement. -/
theorem _root_.Kernel.atomicEndStepShares : AtomicEndStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs n hfrom hp hm hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  obtain ⟨ps, strands⟩ := Strands.ctlAtomicEnd_strands step
  have stored := ControlSame.atomicEnd_store step
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at stored
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 (running_of hfrom hp hm hfr) hres
  have id := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨⟨x, last⟩, k, next, edge⟩ := next_of_atomicEnd (c := ctxAt R.tc (R.pr fn) b j) at'.atNode at'.control
  have kind := ordinary_of hfrom.1 at' fun callee i eq => by rw [last] at eq; cases eq
  exact allShare_moved hfrom hp hm hfr hres at' kind stored strands id rfl next edge

end StepShares
end Kernel
