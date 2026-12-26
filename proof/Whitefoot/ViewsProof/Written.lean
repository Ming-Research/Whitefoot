import Whitefoot.ViewsProof.Covered

/-!
# A step's writes lie under what its body exhibits

Part L4 matches each write of a step with one of the accesses its node makes
(`matchedNodeWrite`), and the two views' agreement matches that access with a
path chapter 9's node contributes. The path a body exhibits is a prefix of it.
-/

namespace Kernel
namespace ViewsProof

variable {T K : Type}

theorem static_known (values : List String) :
    ∀ steps : List RStep, (staticPrefix values steps).length ≤ (anchorSteps steps).length
  | [] => Nat.le_refl _
  | s :: rest => by
    have ih := static_known values rest
    unfold anchorSteps at ih ⊢
    unfold staticPrefix
    rw [List.takeWhile_cons]
    split
    · rename_i keep
      rw [(Bool.and_eq_true_iff.mp keep).1]
      exact Nat.succ_le_succ ih
    · exact Nat.zero_le _

variable [DecidableEq T] [TypeSys T] [ContractReads K]

omit [DecidableEq T] [TypeSys T] in
theorem fold_first {ok : AState T → Ev T → Bool} {next : AState T → Ev T → AState T} :
    ∀ (evs : List (Ev T)) (start : Bool) (st : AState T),
    (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && ok acc.2 e, next acc.2 e)) (start, st)).1 = true →
      start = true
  | [], _, _, h => h
  | e :: evs, start, st, h =>
    (Bool.and_eq_true_iff.mp (fold_first evs (start && ok st e) (next st e) h)).1

variable {C P : Type} [Code C P]

/-- The write half of `RowCoverHyp`, from the views' agreement on the program
and on the run. -/
theorem rowWrites_of_views {R : Realized C P T} {prog : Prog T K} {r : Realization T P} {vm : ViewMap}
    (va : ViewsAgree R.tc R.pr R.prog prog r.states vm) (runs : RunsAgree vm R.nodeOf r R.val)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (formed : FormedBefore true R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    RowWritesCovered R.code R.env prog r := by
  intro m s st fr fn i f v store evs ctl run site hf hv result a ha write outside
  have cl := clauses va.program
  obtain ⟨k, j, point⟩ := runs.2.1 fr.point fn i site
  have named := runs.1 fr.point k j point
  rw [site] at named
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj named)
  obtain ⟨k', j', point', step⟩ := realizes_at real run
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [result] at step
  obtain ⟨c, st0, node, at', acts, _⟩ := stepRealizes_ok step
  have rows : rowsCover R.tc R.pr R.prog = true := real.2.2.2.2.2.1
  unfold stepActs at acts
  simp only [Bool.and_eq_true] at acts
  obtain ⟨w, hw, kind, l, hl, under, now, selects, _⟩ := matchedNodeWrite at' rows acts.1.2 ha write
  have formed' := formed m s st fr k j c st0 node store evs ctl run point at' result a ha write w hw kind l hl now
  obtain ⟨b, hb, state, hn, same⟩ := nodeAt?_some at'
  have cells : c.tc = R.tc := by rw [same]
  rw [cells] at selects
  have formed' := formed' selects
  have nd : l.known.hasDeref = false := by
    unfold underRow at under
    simpa using (Bool.and_eq_true_iff.mp under).1
  obtain ⟨x, root⟩ := outsideLocation nd selects outside
  have root : l.root = .refParam x := by cases l <;> exact root
  have view : viewAt prog r.states vm k j =
      some (f, v, vm.node k j, r.states (vm.name k) (vm.node k j)) := by
    unfold viewAt
    rw [hf, Option.bind_some, hv]
    rfl
  have node' := node_at va hb hn view
  have number : c.node = j := by rw [same]
  -- The access is one the node contributes: one of the list the source gives,
  -- which holds one read of each key's bytes.
  have matched := nodeAccesses_all (kw := oneRead) (q := fun a => a.locs.all
      ((r.states (vm.name k) (vm.node k j)).sameAccess (nodeContributes prog v (vm.node k j)) (a.kind != .read)))
    (fun _ => rfl) at' cl.accesses (by
      intro s e h
      unfold accessesAt at h
      rw [number, view] at h
      have both := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
      rw [List.all_append] at both
      exact (Bool.and_eq_true_iff.mp both).1)
  obtain ⟨u, hu, ukind, ulocs, _⟩ := nodeAccesses_listed c st0 node.evs w hw
  have mine := List.all_eq_true.mp (List.all_eq_true.mp matched u hu) l (by rw [ulocs]; exact hl)
  have wrote : (u.kind != .read) = true := by rw [ukind, ← kind]; exact write
  rw [wrote] at mine
  unfold OverlapAt.sameAccess at mine
  have mine := (Bool.and_eq_true_iff.mp mine).2
  rw [root] at mine
  obtain ⟨y, hy, says⟩ := List.any_eq_true.mp mine
  simp only [Bool.not_true, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at says
  obtain ⟨⟨written, yroot⟩, resolved⟩ := says
  -- Its path resolves step by step.
  have stepped : (r.states (vm.name k) (vm.node k j)).stepwise y.path = true := by
    have some' : ∃ e es, node.evs = e :: es := by
      cases h : node.evs with
      | nil => rw [h] at hw; cases hw
      | cons e es => exact ⟨e, es, rfl⟩
    obtain ⟨e, es, evs'⟩ := some'
    have fold := evsAll_iff.mp cl.accesses k b j node st0 hb hn (by rw [state]; rfl)
    rw [evs', List.foldl_cons] at fold
    have first := (Bool.and_eq_true_iff.mp (fold_first
      (ok := accessesAt prog r.states vm k (ctxAt R.tc (R.pr k) b j))
      (next := fun st e => (evStep (ctxAt R.tc (R.pr k) b j) st e).1) es _ _ fold)).2
    unfold accessesAt at first
    have number' : (ctxAt R.tc (R.pr k) b j).node = j := rfl
    rw [number', view] at first
    have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).2 y hy
    rw [yroot] at each
    exact each
  obtain ⟨_, _, prefixes⟩ := stepwise_at stepped resolved
  have cut := staticPrefix_prefix f.boundary.valueParams y.path.steps
  refine ⟨{ y with path := ⟨.refParam x, staticPrefix f.boundary.valueParams y.path.steps⟩ },
    contributes_exhibited node'.bound hy (by unfold project; rw [yroot]), fun _ => written, ?_⟩
  obtain ⟨q, hq, covers⟩ := formed' (staticPrefix f.boundary.valueParams y.path.steps).length
  refine ⟨q, ?_, covers⟩
  have res := prefixes _ (static_known f.boundary.valueParams y.path.steps)
  have path : (⟨.refParam x, staticPrefix f.boundary.valueParams y.path.steps⟩ : CodePath) =
      { y.path with steps := y.path.steps.take (staticPrefix f.boundary.valueParams y.path.steps).length } := by
    rw [← List.prefix_iff_eq_take.mp cut]
    show _ = CodePath.mk y.path.root _
    rw [yroot]
  unfold Realization.accessPlaces Realization.placesAt OverlapAt.places
  dsimp only
  rw [path, res, va.cells k j, runs.2.2 m fr]
  exact hq

end ViewsProof
end Kernel
