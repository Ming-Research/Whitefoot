import Whitefoot.DescribeProof.StartedCalls
import Whitefoot.HeaderPaths
import Whitefoot.ViewsProof.Covered

/-! # Loop writes, including changes contributed by other branches [STATE-5, EFF-2] -/

namespace Kernel

variable {σ : StateSetting}

/-- A call whose referent needs the input state contributes its exact
row and input to every enclosing header it can reach again. Reachability
is backwards in the loop body, independent of the branch taken at runtime. -/
theorem OpenHeader.call_through {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {f : SourceFn} {q : SPos} {head : SourcePt} {edges : List (SymEdge σ)}
    {h : OpenHeader σ} (opened : headerOf prm sp src f q head edges = some h)
    {e : SymEdge σ} {ref : String} {row : RowRegion}
    (change : ((ref, row), none) ∈ e.changes f)
    (inside : e ∈ edges) (body : inBlock (q ++ [0]) e.src.pos = true)
    (back : e.dst ∈ reachableVia head ((edges.filter fun a =>
      inBlock (q ++ [0]) a.src.pos || (a.src.pos == q && a.src.phase == 3)).map fun a => (a.dst, a.src))) :
    .through (SPt.of e.src, e.acts) ref row ∈ h.written := by
  unfold headerOf at opened
  split at opened <;> try contradiction
  dsimp only at opened
  split at opened
  rotate_left
  split at opened <;> try contradiction
  split at opened <;> try contradiction
  all_goals
    cases opened
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, ?_, ?_⟩)
    · exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inside, Bool.or_eq_true_iff.mpr (.inl body)⟩,
        List.contains_iff_mem.mpr back⟩
    · exact List.mem_map.mpr ⟨_, change, rfl⟩

/-- Keep a particular alternative of the reference when settling a header.
The input includes the actions preceding this write. No execution of the
edge is required, and the scope filter is applied to the resolved root. -/
theorem OpenHeader.through_place {h : OpenHeader σ}
    {resolve : SPt × List (Act σ) → String → RowRegion → Option (List (String × ChangedPlace))}
    {input : SPt × List (Act σ)} {ref : String} {row : RowRegion}
    {ds : List HeaderLoc} {i : Nat} {d : HeaderLoc} {changes : List (String × ChangedPlace)}
    {root : String} {c : ChangedPlace}
    (write : .through input ref row ∈ h.written)
    (found : resolve input ref row = some changes)
    (mapped : ds.mapM (·.changed row) = some changes)
    (here : ds[i]? = some d) (change : d.changed row = some (root, c))
    (scope : root ∈ h.scope) : c ∈ (h.header resolve).placesOf root := by
  obtain ⟨pair, eq, atIndex⟩ := FormsProof.mapM_get ds changes mapped i d here
  have same := Option.some.inj (eq.symm.trans change)
  subst pair
  refine List.mem_map.mpr ⟨(root, c), List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, List.contains_iff_mem.mpr scope⟩)
  refine List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_, write, ?_⟩)
  simp only [found, Option.getD_some]
  exact List.mem_of_getElem? atIndex

/-- A structural row can stop before a selector, but cannot cross it.
In particular it cannot cut the two-step entries length after the key set. -/
theorem HeaderPaths.Steps.row_cut {T : Type} {tc : TypeCells T} {own : σ.Ty → Option T}
    {ty : σ.Ty} {ss : List ShapeStep} {ps : List (StepR T)} {row : List RowStep}
    (steps : HeaderPaths.Steps σ tc own ty ss ps)
    (pre : row.map RowStep.toStepR <+: ps) :
    HeaderPaths.Steps σ tc own ty (ss.take row.length) (row.map RowStep.toStepR) := by
  induction row generalizing ty ss ps with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.map_cons] at pre ⊢
    cases steps with
    | nil => cases List.prefix_nil.mp pre
    | field atField tail =>
      obtain ⟨eq, rest⟩ := List.cons_prefix_cons.mp pre
      rw [eq]
      exact .field atField (ih tail rest)
    | payload vs tag atField tail =>
      obtain ⟨eq, rest⟩ := List.cons_prefix_cons.mp pre
      rw [eq]
      exact .payload vs tag atField (ih tail rest)
    | index =>
      have eq := (List.cons_prefix_cons.mp pre).1
      cases r <;> cases eq
    | run _ sel _ _ _ =>
      have eq := (List.cons_prefix_cons.mp pre).1
      rw [← eq] at sel
      have impossible : ∀ k, HeaderPaths.selector k (r.toStepR (Ty := T)) = false := by
        intro k
        cases k <;> cases r <;> rfl
      rw [impossible] at sel
      cases sel
    | entriesLength =>
      have eq := (List.cons_prefix_cons.mp pre).1
      cases r <;> cases eq

namespace ViewsProof

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
  {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}

/-- Use the *same* location as the ownership write, including its cover
identity. A write cannot use one of the extra words reached by a read. -/
theorem summary_entry (va : ViewsAgree tc pr bodies prog states vm) (accepts : Accepted prog states)
    {fn j : Nat} {b : Body T} {node : Node T} {ev : Ev T} {st : AState T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node)
    (acc : accessesAt prog states vm fn (ctxAt tc (pr fn) b j) st ev = true)
    {a : SAccess T} (ha : a ∈ evAccesses oneRead (ctxAt tc (pr fn) b j) st 0 ev)
    (write : (a.kind != .read) = true) {l : Loc T} (loc : l ∈ a.locs)
    {x : String} (root : l.root = .refParam x) :
    ∃ e ∈ b.row, e.path.param = x ∧ e.cat = .writes ∧ (e.path.place (Ty := T)).steps <+: l.known.steps := by
  unfold accessesAt at acc
  cases hv : viewAt prog states vm fn (ctxAt tc (pr fn) b j).node with
  | none => rw [hv] at acc; cases acc
  | some r =>
    obtain ⟨f, v, n, o⟩ := r
    rw [hv] at acc
    dsimp only at acc
    have hv : viewAt prog states vm fn j = some (f, v, n, o) := hv
    have at' := node_at va hb hn hv
    have eff2 := (accepted_function accepts at'.listed at'.body).2.2
    obtain ⟨both, _⟩ := Bool.and_eq_true_iff.mp acc
    obtain ⟨reads, steps⟩ := Bool.and_eq_true_iff.mp both
    have reached := (Bool.and_eq_true_iff.mp reads).1
    have agree := List.all_eq_true.mp (List.all_eq_true.mp reached a (List.mem_append_left _ ha)) l loc
    rw [write] at agree
    unfold OverlapAt.sameAccess at agree
    have one := (Bool.and_eq_true_iff.mp agree).2
    rw [root] at one
    obtain ⟨p, hp, yes⟩ := List.any_eq_true.mp one
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at yes
    obtain ⟨⟨⟨written, base⟩, how⟩, _⟩ := yes
    have step := List.all_eq_true.mp steps p hp
    rw [base] at step
    have mem := List.contains_iff_mem.mp how
    unfold OverlapAt.reached at mem
    cases res : o.resolve p.path with
    | none => simp [res] at mem
    | some other =>
      have eq : l = other := by simpa [res] using mem
      subst other
      obtain ⟨_, _, e, he, param, cat, k, _, place⟩ :=
        anchored_entry (clauses va.program).rows hb hn at' hv eff2 hp base step res
      refine ⟨e, he, param, cat written, ?_⟩
      rw [place]
      exact List.take_prefix _ _

/-- The substituted write has the same structural prefix guarantee as
a direct write. Retain the equality from OWN-7, not just the length bound. -/
theorem summary_call_entry (va : ViewsAgree tc pr bodies prog states vm) (accepts : Accepted prog states)
    {fn j : Nat} {b : Body T} {node : Node T} {ev : Ev T} {st : AState T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node)
    (acc : accessesAt prog states vm fn (ctxAt tc (pr fn) b j) st ev = true)
    (constArgs : ConstArgsUnwritten prog) (he : ev ∈ node.evs)
    (arg : argumentsAt tc bodies prog states vm fn (ctxAt tc (pr fn) b j) st ev = true)
    (kept : constantKeptAt (ctxAt tc (pr fn) b j) st ev = true)
    {sub : List (Nat × RowCat × RPlace T)} {ws : List (RPlace T)} {idx : Nat} {p : RPlace T}
    (called : ev.calledRow bodies = some (sub, ws)) (write : (idx, .writes, p) ∈ sub)
    {l : Loc T} (loc : l ∈ Kernel.resolve st p)
    {x : String} (root : l.root = .refParam x) :
    ∃ e ∈ b.row, e.path.param = x ∧ e.cat = .writes ∧ (e.path.place (Ty := T)).steps <+: l.known.steps := by
  have under := (under_at va accepts constArgs hb hn he acc arg kept).2.1 sub ws called idx .writes p write l loc
  unfold underEntry at under
  have covered := (Bool.and_eq_true_iff.mp under).2
  rw [root] at covered
  obtain ⟨e, mem, covers⟩ := List.any_eq_true.mp covered
  unfold entryCovers at covers
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at covers
  have eq := ov_judge_same covers.2
  refine ⟨e, mem, covers.1.1.1, by simpa using covers.1.1.2, ?_⟩
  rw [eq]
  exact List.take_prefix _ _

omit [DecidableEq T] [TypeSys T] in
/-- For either kind of write, the row stops on the typed symbolic prefix.
An empty anchor therefore requires a write of the whole parameter. -/
theorem summary_prefix {b : Body T} {l : Loc T} {x : String} {ss : List ShapeStep}
    (entry : ∃ e ∈ b.row, e.path.param = x ∧ e.cat = .writes ∧
      (e.path.place (Ty := T)).steps <+: l.known.steps)
    (root : l.root = .refParam x)
    {h : OpenHeader σ}
    {resolve : SPt × List (Act σ) → String → RowRegion → Option (List (String × ChangedPlace))}
    {input : SPt × List (Act σ)} {ref r holder : String} {ds : List HeaderLoc}
    {lengths : Bool} {i head : Nat} {changes : List (String × ChangedPlace)} {own : σ.Ty → Option T} {s : State σ}
    (through : .through input ref { path := [] } ∈ h.written)
    (found : resolve input ref { path := [] } = some changes)
    (mapped : ds.mapM (·.changed { path := [] }) = some changes)
    (here : ds[i]? = some { root := r, steps := ss, cover := true, lengths })
    (scope : r ∈ h.scope)
    (matched : HeaderPaths.Matches tc own s head holder { root := r, steps := ss, cover := true, lengths } l) :
    ({ path := shapeStorage ss } : ChangedPlace) ∈ (h.header resolve).placesOf r ∧
    (SRoot.refParam x).isRootOf s r = true ∧
    ∃ e ∈ b.row, e.path.param = x ∧ e.cat = .writes ∧
      (ss = [] → e.path.steps = []) ∧
      ∃ ty, s.versionType r [] = some ty ∧ HeaderPaths.Steps σ tc own ty
        (ss.take e.path.steps.length) (e.path.place (Ty := T)).steps := by
  refine ⟨OpenHeader.through_place through found mapped here rfl scope, ?_, ?_⟩
  · rw [← root]
    have same : l.root = l.known.root := by cases l <;> rfl
    rw [same]
    exact matched.root
  obtain ⟨e, mem, param, cat, pre⟩ := entry
  obtain ⟨ty, typed, steps⟩ := matched.typed
  change HeaderPaths.Steps σ tc own ty ss l.known.steps at steps
  refine ⟨e, mem, param, cat, ?_, ty, typed, steps.row_cut (row := e.path.steps) pre⟩
  intro empty
  rw [empty] at steps
  have nil : l.known.steps = [] := by
    generalize l.known.steps = ps at steps ⊢
    cases steps
    rfl
  rw [nil] at pre
  simpa [RowPath.place] using List.prefix_nil.mp pre

end ViewsProof
end Kernel
