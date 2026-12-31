module

public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.HeaderPaths
public import Whitefoot.OwnProofs.RowPart
public import Whitefoot.ViewsProof.Covered

/-! # Loop writes, including changes contributed by other branches [STATE-5, EFF-2] -/

@[expose] public section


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

/-- A nonempty suffix or row remains below the unknown descendant.
Use the actual result of the partial row conversion, including its word
and wildcard offsets. A failed conversion cannot justify a write. -/
theorem OpenHeader.through_cover {h : OpenHeader σ}
    {resolve : SPt × List (Act σ) → String → RowRegion → Option (List (String × ChangedPlace))}
    {input : SPt × List (Act σ)} {ref : String} {row : RowRegion}
    {ds : List HeaderLoc} {i : Nat} {d : HeaderLoc} {changes : List (String × ChangedPlace)}
    (write : .through input ref row ∈ h.written)
    (found : resolve input ref row = some changes)
    (mapped : ds.mapM (·.changed row) = some changes)
    (here : ds[i]? = some d) (cover : d.cover = true) (scope : d.root ∈ h.scope) :
    ∃ c ∈ (h.header resolve).placesOf d.root, d.changed row = some (d.root, c) ∧
      c.known = d.storage := by
  obtain ⟨pair, change, _⟩ := FormsProof.mapM_get ds changes mapped i d here
  have parts := change
  unfold HeaderLoc.changed at parts
  simp only [cover, ↓reduceIte] at parts
  obtain ⟨raw, _, eq⟩ := Option.map_eq_some_iff.mp parts
  subst pair
  refine ⟨_, OpenHeader.through_place write found mapped here change scope, change, ?_⟩
  have anchor (c : ChangedPlace) : (c.belowAny d.storage).known = d.storage := by
    unfold ChangedPlace.belowAny
    split <;> rfl
  exact anchor _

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

namespace AState

variable {T : Type}

/-- Use exactly the first binding selected by resolve, including when
another holder with the same name occurs later in the list. -/
def targetsAtWrite (st : AState T) (r : String) : List (Loc T) :=
  ((st.holders.find? (·.name == r)).map (·.targets)).getD []

theorem resolve_target {st : AState T} {r : String} {l : Loc T} {tail : List (StepR T)}
    (here : l ∈ st.targetsAtWrite r) :
    l.extend tail ∈ Kernel.resolve st ⟨.binding r, .deref :: tail⟩ := by
  cases found : st.holders.find? (·.name == r) with
  | none => simp [targetsAtWrite, found] at here
  | some g =>
    have mem : l ∈ g.targets := by simpa [targetsAtWrite, found] using here
    simp only [Kernel.resolve, found]
    exact List.mem_map.mpr ⟨l, mem, rfl⟩

/-- Rebinding replaces every old alternative of this name. A reference
formed under a different name leaves the lookup untouched. -/
theorem targetsAtWrite_bindRef (st : AState T) (x r : String) (ls : List (Loc T))
    (subjects : RefSubjects T) (captured : Bool) (deps : List (SelectionDep T)) :
    (st.bindRef x ls subjects captured deps).targetsAtWrite r =
      if r = x then ls else st.targetsAtWrite r := by
  unfold targetsAtWrite
  by_cases eq : r = x
  · subst x
    have absent : (st.holders.filter (·.name != r)).find? (·.name == r) = none := by
      exact List.find?_eq_none.mpr fun g hg => by simpa using (List.mem_filter.mp hg).2
    simp only [bindRef, List.find?_append, absent, Option.none_or]
    simp
  · have same : (st.holders.filter (·.name != x)).find? (·.name == r) =
        st.holders.find? (·.name == r) := by
      rw [List.find?_filter]
      refine congrArg (fun f : Holder T → Bool => st.holders.find? f) (funext fun g => ?_)
      by_cases name : g.name = r
      · simp [name, eq]
      · simp [name]
    simp only [bindRef, List.find?_append, same, ite_eq_right eq]
    cases st.holders.find? (·.name == r) <;> simp [Ne.symm eq]

theorem targetsAtWrite_formed [DecidableEq T] {c : Ctx T} {st next : AState T}
    {x : String} {p : RPlace T} (formed : formRef c st x p = (next, [])) (r : String) :
    next.targetsAtWrite r = if r = x then Kernel.resolve st p else st.targetsAtWrite r := by
  unfold formRef at formed
  split at formed
  · cases formed
  · cases formed
    exact targetsAtWrite_bindRef _ _ _ _ _ _ _

private theorem targets_kept (f : Holder T → Holder T) (name : ∀ h, (f h).name = h.name)
    (targets : ∀ h, (f h).targets = h.targets) (r : String) : ∀ hs : List (Holder T),
    ((hs.map f).find? (·.name == r)).map (·.targets) = (hs.find? (·.name == r)).map (·.targets)
  | [] => rfl
  | h :: hs => by
    rw [List.map_cons, List.find?_cons, List.find?_cons, name]
    cases h.name == r with
    | true => exact congrArg some (targets h)
    | false => exact targets_kept f name targets r hs

/-- Invalidation changes the status, not the alternatives returned by
lookup. This says nothing about permission to use an invalid reference. -/
theorem targetsAtWrite_invalidate [DecidableEq T] (st : AState T) (c : Ctx T)
    (e : InvEv (Loc T) String) (why r : String) :
    (st.invalidate c e why).targetsAtWrite r = st.targetsAtWrite r :=
  congrArg (fun ls : Option (List (Loc T)) => ls.getD [])
    (targets_kept (fun h : Holder T => if h.invalid.isNone && h.endedBy c e then { h with invalid := some why } else h)
      (fun h => by (try dsimp only); split <;> rfl) (fun h => by (try dsimp only); split <;> rfl) r st.holders)

end AState

namespace SummaryWrites

variable {T : Type} [DecidableEq T] (c : Ctx T) (st : AState T)
  (before after : List (Ev T))

/-- Structural writes do not need a symbolic edge. At an assignment
the source leaves have already been used when the destination resolves. -/
theorem assignment (p : RPlace T) (src : Src T) :
    let prior := before.foldl (fun s e => (evStep c s e).1) st
    let atWrite := (useLeaves c prior src.leaves).1
    (⟨.write, resolve atWrite p, false, some p, none⟩ : SAccess T) ∈
      nodeAccesses oneRead c st (before ++ .assign p src :: after) := by
  unfold nodeAccesses
  rw [nodeAccessesFrom_append, nodeAccessesFrom]
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl)))

/-- The two writes of an exchange use the same pre-exchange state. -/
theorem exchange (p q : RPlace T) :
    let prior := before.foldl (fun s e => (evStep c s e).1) st
    ∀ r ∈ [p, q], (⟨.write, resolve prior r, false, some r, none⟩ : SAccess T) ∈
      nodeAccesses oneRead c st (before ++ .swap p q :: after) := by
  dsimp only
  intro r mem
  unfold nodeAccesses
  rw [nodeAccessesFrom_append, nodeAccessesFrom]
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> simp [evAccesses]

/-- A target for an indirect write must belong to the current lookup
after the prefix and the assignment's source evaluations. -/
theorem indirect (x : String) (tail : List (StepR T)) (src : Src T) (l : Loc T)
    (held : l ∈ (useLeaves c (before.foldl (fun s e => (evStep c s e).1) st)
      src.leaves).1.targetsAtWrite x) :
    ∃ a ∈ nodeAccesses oneRead c st (before ++ .assign ⟨.binding x, .deref :: tail⟩ src :: after),
      (a.kind != .read) = true ∧ l.extend tail ∈ a.locs :=
  ⟨_, assignment c st before after ⟨.binding x, .deref :: tail⟩ src, rfl, AState.resolve_target held⟩

end SummaryWrites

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

/-- Select the holder's own alternative from the incoming state. The
dereference extends that target, including its cover identity. Neither
the write's suffix nor the row below it extends the known prefix. -/
theorem summary_prefix (va : ViewsAgree tc pr bodies prog states vm) (accepts : Accepted prog states)
    {fn j : Nat} {b : Body T} {node : Node T} {ev : Ev T} {g : Holder T} {a st : AState T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node) (he : ev ∈ node.evs)
    (acc : accessesAt prog states vm fn (ctxAt tc (pr fn) b j) st ev = true)
    {head : Nat} {heads : Nat → Option String}
    {own : σ.Ty → Option T} {E I : State σ} {info : HeaderInfo}
    (reading : HeaderPaths.Reading tc own b (pr fn) head heads E I info a)
    (member : g ∈ a.holders) (required : HeaderPaths.required (reboundAt b head) g = true)
    {ls : List HeaderLoc} (listed : (g.name, ls) ∈ info.summaries)
    {ver : String} (version : I.rootVer g.name = some ver)
    {target : RefTarget} (incoming : target ∈ I.targetsOf I.nodes.length ver)
    {d : HeaderLoc} (alternative : d ∈ ls) (describes : d.describes target = true)
    (cover : d.cover = true)
    (held : ∀ l ∈ g.targets, HeaderPaths.Matches tc own (headerSummaries E info) head g.name d l →
      l ∈ st.targetsAtWrite g.name)
    {tail : List (StepR T)}
    (event :
      (∃ w ∈ evAccesses oneRead (ctxAt tc (pr fn) b j) st 0 ev, (w.kind != .read) = true ∧
        w.place = some ⟨.binding g.name, .deref :: tail⟩ ∧
        w.locs = Kernel.resolve st ⟨.binding g.name, .deref :: tail⟩) ∨
      (ConstArgsUnwritten prog ∧
        argumentsAt tc bodies prog states vm fn (ctxAt tc (pr fn) b j) st ev = true ∧
        constantKeptAt (ctxAt tc (pr fn) b j) st ev = true ∧
        ∃ sub ws idx, ev.calledRow bodies = some (sub, ws) ∧
          (idx, RowCat.writes, (⟨.binding g.name, .deref :: tail⟩ : RPlace T)) ∈ sub))
    {h : OpenHeader σ}
    {resolve : SPt × List (Act σ) → String → RowRegion → Option (List (String × ChangedPlace))}
    {input : SPt × List (Act σ)} {ref : String} {ds : List HeaderLoc} {row : RowRegion}
    {i : Nat} {changes : List (String × ChangedPlace)}
    {summaries : List (String × List HeaderLoc)}
    (settled : info = { h.header resolve with summaries })
    (through : .through input ref row ∈ h.written)
    (found : resolve input ref row = some changes)
    (mapped : ds.mapM (·.changed row) = some changes)
    {suffix : List ShapeStep} {mode : Option RangeMode} {lengths : Bool}
    (here : ds[i]? = some { d with suffix, mode, lengths })
    (scope : d.root ∈ h.scope) :
    (∃ c ∈ info.placesOf d.root,
      ({ d with suffix, mode, lengths } : HeaderLoc).changed row = some (d.root, c) ∧ c.known = d.storage) ∧
    ∃ l ∈ g.targets, HeaderPaths.Matches tc own (headerSummaries E info) head g.name d l ∧
      l.extend tail ∈ Kernel.resolve st ⟨.binding g.name, .deref :: tail⟩ ∧
      ∀ x, l.root = .refParam x →
        ∃ e ∈ b.row, e.path.param = x ∧ e.cat = .writes ∧
          (d.steps = [] → e.path.steps = []) ∧
          ∃ ty, (headerSummaries E info).versionType d.root [] = some ty ∧
            HeaderPaths.Steps σ tc own ty (d.steps.take e.path.steps.length) (e.path.place (Ty := T)).steps := by
  constructor
  · rw [settled]
    exact OpenHeader.through_cover through found mapped here cover scope
  obtain ⟨l, loc, matched⟩ := reading.paths g member required ls listed ver version target incoming d alternative describes
  have resolved := AState.resolve_target (tail := tail) (held l loc matched)
  refine ⟨l, loc, matched, resolved, ?_⟩
  intro x root
  have form := matched.form
  rw [cover, ite_eq_left rfl] at form
  obtain ⟨m, eq⟩ := form
  have same : (l.extend tail).known = l.known ∧ (l.extend tail).root = l.root := by
    rw [eq]
    exact ⟨rfl, rfl⟩
  have entry : ∃ e ∈ b.row, e.path.param = x ∧ e.cat = .writes ∧
      (e.path.place (Ty := T)).steps <+: (l.extend tail).known.steps := by
    rcases event with ⟨w, hw, write, _, locs⟩ | ⟨constArgs, arg, kept, sub, ws, idx, called, write⟩
    · rw [← locs] at resolved
      exact summary_entry va accepts hb hn acc hw write resolved (same.2.trans root)
    · exact summary_call_entry va accepts hb hn acc constArgs he arg kept called write resolved (same.2.trans root)
  obtain ⟨e, mem, param, cat, pre⟩ := entry
  rw [same.1] at pre
  obtain ⟨ty, typed, steps⟩ := matched.typed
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
