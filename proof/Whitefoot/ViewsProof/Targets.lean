import Whitefoot.Realize

/-!
# The loop-header summaries a call compares have their targets

`ResolvedOverlapSoundAt` and `ArgumentsDoNotInterfere` speak of a path that
names a loop-header summary only where the summary's current target lies under
its known prefix (`Loc.targetHeld`, in `Realization.standsAt`).
`CoverTargetsHeld`, which part L4's frame invariant owes (#814), says so of
the paths a node names. `comparedTargetsHeld` carries it to every path EFF-5
compares at the node's call, the callee's row and contract substituted: each
is a path the node names with steps appended, and those keep the target.
-/

namespace Kernel

variable {T K : Type}

/-- Whether steps appended to a path, none of them an unknown descendant, are
appended to the path's location: place resolution takes a path step by step
[REF-1]. The reading of a program (#762) proves it of its resolver. -/
def OverlapAt.Appends (o : OverlapAt T) : Prop :=
  ∀ (a : CodePath) (ss : List RStep) (l : Loc T), ss.any RStep.isBelow = false →
    o.resolve { a with steps := a.steps ++ ss } = some l →
    ∃ l' ts, o.resolve a = some l' ∧ l = l'.extend ts

/-- Whether a footprint step is an unknown descendant. -/
def FootStep.isBelow : FootStep → Bool
  | .plain s | .position s _ => s.isBelow

/-- Whether no path of a boundary's row or contract names an unknown
descendant, which no source writes [EFF-1]. The reading of a program (#762)
proves it of the boundaries it reads. -/
def Boundary.NamesNoSummary [ContractReads K] (b : Boundary T K) : Prop :=
  (∀ e ∈ b.row, e.steps.any RStep.isBelow = false) ∧
    ∀ k ∈ b.requires ++ b.ensures, ∀ x ∈ ContractReads.reads k, x.steps.any FootStep.isBelow = false

namespace ViewsProof

theorem subst_noSummary {callee : Boundary T K} {args : List CallArg} {steps : List RStep}
    (h : steps.any RStep.isBelow = false) : (steps.map (substStep callee args)).any RStep.isBelow = false := by
  have same : RStep.isBelow ∘ substStep callee args = RStep.isBelow := by
    funext s
    cases s <;> rfl
  rw [List.any_map, same]
  exact h

theorem kept_noSummary {σ : Term → Term} : ∀ {steps : List FootStep}, steps.any FootStep.isBelow = false →
    (keepOrWiden (steps.map (FootStep.rename σ))).any RStep.isBelow = false
  | [], _ => rfl
  | .plain s :: rest, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.map_cons, FootStep.rename, keepOrWiden, List.any_cons, Bool.or_eq_false_iff]
    exact ⟨h.1, kept_noSummary h.2⟩
  | .position s f :: rest, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.map_cons, FootStep.rename, keepOrWiden]
    split
    · simp only [List.any_cons, Bool.or_eq_false_iff]
      refine ⟨?_, kept_noSummary h.2⟩
      have exact' : s.isBelow = false := h.1
      cases s <;> first | rfl | exact exact'
    · rfl

/-- The paths of a call's arguments and key sets are among those its node
names. -/
theorem site_paths {b : BodyView T} {i : Nat} {site : CallSite} (h : (b.node i).callSite? = some site) :
    (∀ (k : Nat) (paths : List CodePath) (p : CodePath), site.args[k]? = some (CallArg.ref paths) → p ∈ paths →
      p ∈ b.pathsAt i) ∧
    (∀ (k : Nat) (move : Bool) (place : Option CodePath) (offsets : List CodePath) (v : String) (p : CodePath),
      site.args[k]? = some (CallArg.byValue move place offsets v) → p ∈ place.toList ++ offsets →
      p ∈ b.pathsAt i) ∧
    ∀ q ∈ site.selectors, q.2 ∈ b.pathsAt i := by
  unfold BodyView.pathsAt
  rw [h]
  refine ⟨fun k paths p ha hp => ?_, fun k move place offsets v p ha hp => ?_, fun q hq => ?_⟩
  · exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? ha, hp⟩))
  · exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? ha, hp⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-- Each path EFF-5 compares at a call is one its node names with steps
appended, none an unknown descendant. -/
theorem compared_path [ContractReads K] {b : BodyView T} {i : Nat} {site : CallSite} {callee : Boundary T K}
    (h : (b.node i).callSite? = some site) (written : callee.NamesNoSummary) {x : CallEffect}
    (hx : x ∈ callAccesses callee site.args ++ footprint callee site.args ++ keySetReads site) :
    ∃ a ∈ b.pathsAt i, ∃ ss : List RStep, ss.any RStep.isBelow = false ∧
      x.access.path = { a with steps := a.steps ++ ss } := by
  obtain ⟨refs, values, selectors⟩ := site_paths h
  have whole : ∀ p ∈ b.pathsAt i, ∃ a ∈ b.pathsAt i, ∃ ss : List RStep, ss.any RStep.isBelow = false ∧
      p = { a with steps := a.steps ++ ss } := fun p hp => ⟨p, hp, [], rfl, by rw [List.append_nil]⟩
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · unfold callAccesses at hx
      rcases List.mem_append.mp hx with hx | hx
      · unfold Boundary.substRow at hx
        obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
        split at hx
        next => cases hx
        next k _ =>
          split at hx
          next paths ha =>
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            exact ⟨p, refs k paths p ha hp, _, subst_noSummary (written.1 e he), rfl⟩
          next => cases hx
      · unfold byValueEffects at hx
        obtain ⟨k, _, hx⟩ := List.mem_flatMap.mp hx
        split at hx
        next move place offsets v ha =>
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            exact whole p (values k move place offsets v p ha (List.mem_append_left _ hp))
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            exact whole p (values k move place offsets v p ha (List.mem_append_right _ hp))
        next => cases hx
    · unfold footprint footprintAt at hx
      obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
      split at hx
      next => cases hx
      next j _ =>
        split at hx
        next paths ha =>
          obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
          obtain ⟨chosen, _, rfl⟩ := List.mem_map.mp hx
          exact ⟨p, refs j paths p ha hp, _, kept_noSummary (written.2 k hk r (List.mem_filter.mp hr).1), rfl⟩
        next => cases hx
  · unfold keySetReads at hx
    obtain ⟨⟨j, p⟩, hq, rfl⟩ := List.mem_map.mp hx
    exact whole p (selectors (j, p) hq)

variable [DecidableEq T]

/-- Steps appended below a location keep its known prefix and target. -/
theorem targetHeld_extend {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}
    {targets : Nat × String → Option Sel} (l : Loc T) (ss : List (StepR T)) :
    (l.extend ss).targetHeld tc val st act targets = l.targetHeld tc val st act targets := by
  cases l <;> rfl

/-- At a running frame's call, each path EFF-5 compares has its summary's
target (`Loc.targetHeld`), the part of `Realization.standsAt` that speaks of
targets. -/
theorem comparedTargetsHeld [ContractReads K] {C P : Type} [Code C P] {c : C} {env : Env} {prog : Prog T K}
    {r : Realization T P} (held : CoverTargetsHeld c env prog r) {m : Machine P} {s : StrandId} {st : Strand P}
    {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {site : CallSite} {callee : Boundary T K}
    (run : RunningFrame c env m s st fr) (at' : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f)
    (hb : f.body = some b) (h : (b.node i).callSite? = some site) (appends : (r.states fn i).Appends)
    (written : callee.NamesNoSummary) {x : CallEffect}
    (hx : x ∈ callAccesses callee site.args ++ footprint callee site.args ++ keySetReads site) {l : Loc T}
    (hl : (r.states fn i).resolve x.access.path = some l) :
    l.targetHeld (r.states fn i).tc (r.val m fr) m.store fr.act (r.targets m fr) = true := by
  obtain ⟨a, ha, ss, known, eq⟩ := compared_path h written hx
  rw [eq] at hl
  obtain ⟨l', ts, named, rfl⟩ := appends a ss l known hl
  rw [targetHeld_extend]
  exact held m s st fr fn i f b a l' run at' hf hb ha named

end ViewsProof
end Kernel
