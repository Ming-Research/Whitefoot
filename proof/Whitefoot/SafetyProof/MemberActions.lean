module

public import Whitefoot.DescribeProof.PointEdges
public import Whitefoot.ChapterSettingProof.Layout
public import Whitefoot.StateProof.JudgedViews

/-! Transfers retained when entering a member on its own. -/

@[expose] public section


namespace Kernel.MemberEntry

variable {σ : StateSetting} {src : Source}

/-- Retain the ordered inputs, the full call and result acts, and the
counter. The independent header can drop writes and invariants. -/
def actionShape : Into σ SPt → Into σ SPt
  | .header p acts h => .header p acts { h with writes := [], summaries := [], invariants := [] }
  | i => i

def retained (fn : String) (q : SPt) : SoloMember → Prop
  | .statement first here => first = here ∨ q ≠ { fn, pos := here }
  | .iteration _ => True

def HasTransfer (c : SrcCode σ) (q : SPt) (i : Into σ SPt) : Prop :=
  ∃ j, (q, j) ∈ c.table ∧ actionShape j = actionShape i

theorem HasTransfer.code {c : SrcCode σ} {q : SPt} {i : Into σ SPt}
    (h : HasTransfer c q i) {fn : String} {m : SoloMember} (keep : retained fn q m) :
    HasTransfer (m.code fn c) q i := by
  obtain ⟨j, mem, shape⟩ := h
  cases m with
  | statement first here =>
    simp only [SoloMember.code]
    split
    · exact ⟨j, mem, shape⟩
    · rename_i ne
      have out : q ≠ { fn, pos := here } := Or.resolve_left keep (fun e => ne (beq_iff_eq.mpr e))
      exact ⟨j, List.mem_map.mpr ⟨(q,j), mem, by simp [out]⟩, shape⟩
  | iteration loop =>
    simp only [SoloMember.code]
    refine ⟨_, List.mem_map.mpr ⟨(q,j), mem, rfl⟩, ?_⟩
    cases j <;> simp only
    all_goals first | exact shape | (split <;> exact shape)

theorem HasTransfer.without {c : SrcCode σ} {q : SPt} {i : Into σ SPt}
    (h : HasTransfer c q i) (drop : List (SPt × Nat)) : HasTransfer (c.without drop) q i := by
  unfold SrcCode.without
  split
  · exact h
  obtain ⟨j, mem, shape⟩ := h
  refine ⟨_, List.mem_map.mpr ⟨(q,j), mem, rfl⟩, ?_⟩
  cases j <;> exact shape

theorem HasTransfer.solo {q : SPt} {i : Into (siteStateSetting src) SPt}
    {fn : String} {path : List SoloMember} {c : SrcCode (siteStateSetting src)}
    (h : HasTransfer c q i) (keep : ∀ m ∈ path, retained fn q m) :
    HasTransfer (path.foldl (enterAlone src fn) c) q i := by
  induction path generalizing c with
  | nil => exact h
  | cons m rest ih =>
    refine ih ?_ (fun x hx => keep x (List.mem_cons_of_mem _ hx))
    have one := h.code (keep m List.mem_cons_self)
    simp only [enterAlone]
    split
    · exact one
    · exact one.without _

/-- Use the exact split of the acts at the operation, even when the
same operation occurs twice. Only the incoming state is recomputed. -/
theorem soloAction {prm : RowParams} {f : SourceFn} {path : List SoloMember}
    {p q : SPt} {i : Into (siteStateSetting src) SPt} {before after : List (Act (siteStateSetting src))}
    {a : Act (siteStateSetting src)} (row : (q, i) ∈ (siteSym prm src f).table)
    (edge : (p, before ++ a :: after) ∈ i.edges) (keep : ∀ m ∈ path, retained f.name q m)
    (states : List (SPt × SiteState src)) :
    (p, states.lookup p, before ++ a :: after) ∈ siteEdges (soloCode prm src f path) states := by
  obtain ⟨j, mem, shape⟩ := HasTransfer.solo (c := siteSym prm src f) (q := q) (i := i)
    ⟨i, row, rfl⟩ keep
  have edges (u : Into (siteStateSetting src) SPt) : (actionShape u).edges = u.edges := by cases u <;> rfl
  rw [← edges i, ← shape, edges] at edge
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨(q,j), mem, List.mem_append_left _ (List.mem_map.mpr ⟨_, edge, rfl⟩)⟩))

theorem soloCall {prm : RowParams} {f : SourceFn} {path : List SoloMember}
    {p q : SPt} {before after : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (row : (q, .continuation p before info after) ∈ (siteSym prm src f).table)
    (keep : ∀ m ∈ path, retained f.name q m) (states : List (SPt × SiteState src)) :
    (q, .continuation p before info after) ∈ (soloCode prm src f path).table ∧
    (p, (states.lookup p).map (fun st => callContinuation _ (siteActs st before) info), after) ∈
      siteEdges (soloCode prm src f path) states := by
  obtain ⟨j, mem, shape⟩ := HasTransfer.solo (c := siteSym prm src f) (q := q)
    (i := .continuation p before info after) ⟨_, row, rfl⟩ keep
  cases j <;> cases shape
  exact ⟨mem, List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨_, mem, List.mem_append_right _ List.mem_cons_self⟩))⟩

theorem counterNames {prm : RowParams} {sp : SourceStateParams σ} {f : SourceFn} {q : SPos}
    {head : SourcePt} {es : List (SymEdge σ)} {h : OpenHeader σ} {b : Counted} {pi : PosInfo}
    (made : headerOf prm sp src f q head es = some h) (count : h.info.counted = some b)
    (info : posInfo f q = some pi) :
    bindsIn pi.stmt 0 = [b.name] ∧ b.root = loopBinder pi.stmt q ∧
      b.root = binderName b.name (q ++ [0]) := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp info
  unfold headerOf at made
  rw [hs] at made
  dsimp only at made
  repeat' split at made
  all_goals cases made
  all_goals cases count
  all_goals simp_all only [loopBinder, List.headD_cons, and_self]

/-- The only interval enrichment is the one computed in this prefix. -/
theorem operation {st : SiteState src} {r : String} {args : List String}
    {inv : Inventory} {bounds : List Bound} {o : Occurrence}
    (read : siteRowReading src st r args = some (.occurrence inv bounds o)) :
    ∃ raw, readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some raw ∧
      o = withIntervals st args raw ∧ OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o.op) ∧
      (rowKeyParts r).2.mapM numTyNamed? = some o.targs ∧
      args.mapM (fun x => (st.tyOf (st.canon x)).bind MT.ownedTy?) = some o.tys ∧
      o.consts = args.map (constAt st) ∧ raw.ctx.itvs = raw.consts.map constItv := by
  unfold siteRowReading siteRowReadingIn at read
  split at read
  · repeat' split at read
    all_goals cases read
  obtain ⟨raw, h, eq⟩ := Option.map_eq_some_iff.mp read
  cases eq
  obtain ⟨op, ts, tys, cs, _, _, is⟩ := readOccurrence_spec h
  refine ⟨raw, h, rfl, ?_⟩
  unfold withIntervals
  split <;> exact ⟨op, ts, tys, cs, is⟩

theorem lengthPath {t : MT} {a : Owned} {p : Path}
    (read : (siteStateSetting src).measurePath t a "len" = some p) : p = [Layout.len] :=
  ChapterInput.len_word (I := siteInput src) read

def selectedInto (q : SPt) (xs : List (SPt × Into σ SPt)) :=
  ((xs.find? (·.1 == q)).map (·.2)).getD (.step q [])

private theorem selectedMap {q : SPt} (xs : List (SPt × Into σ SPt))
    (edit : SPt → Into σ SPt → Into σ SPt) (same : ∀ i, actionShape (edit q i) = actionShape i) :
    actionShape (selectedInto q (xs.map fun (p,i) => (p,edit p i))) =
      actionShape (selectedInto q xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,i⟩ := x
    by_cases h : p = q
    · subst p
      simpa [selectedInto] using same i
    · simpa [selectedInto, h] using ih

theorem intoCode {c : SrcCode σ} {m : SoloMember} {fn : String} {q : SPt} (keep : retained fn q m) :
    actionShape (SymCode.into (m.code fn c) q) = actionShape (SymCode.into c q) := by
  cases m with
  | statement first here =>
    simp only [SoloMember.code]
    split
    · rfl
    rename_i diff
    have neq : q ≠ { fn, pos := here } := Or.resolve_left keep (fun e => diff (beq_iff_eq.mpr e))
    exact selectedMap c.table (fun p i => if p == {fn, pos := here} then .step {fn, pos := first} [] else i)
      (by intro i; simp [neq])
  | iteration loop =>
    simp only [SoloMember.code]
    exact selectedMap c.table (fun p i => match i with
      | .header e acts h => if p == {fn, pos := loop, tag := "header"} then
          .header e acts {h with writes := [], summaries := [], invariants := []} else i
      | _ => i) (by intro i; cases i <;> first | rfl | (simp only; split <;> rfl))

private theorem intoWithout (c : SrcCode σ) (drop : List (SPt × Nat)) (q : SPt) :
    actionShape (SymCode.into (c.without drop) q) = actionShape (SymCode.into c q) := by
  unfold SrcCode.without
  split
  · rfl
  exact selectedMap c.table (fun p i => match i with
    | .header e acts h => .header e acts { h with
        invariants := (h.invariants.zipIdx.filter fun x => !drop.contains (p, x.2)).map (·.1) }
    | _ => i) (by intro i; cases i <;> rfl)

/-- Preserve the actual first matching transfer, even if the table
contains another entry for the same point. -/
theorem intoPath {fn : String} {path : List SoloMember} {q : SPt}
    (c : SrcCode (siteStateSetting src)) (keep : ∀ m ∈ path, retained fn q m) :
    actionShape (SymCode.into (path.foldl (enterAlone src fn) c) q) =
      actionShape (SymCode.into c q) := by
  induction path generalizing c with
  | nil => rfl
  | cons m rest ih =>
    rw [List.foldl_cons, ih _ (fun x hx => keep x (List.mem_cons_of_mem _ hx))]
    have one := intoCode (c := c) (keep m List.mem_cons_self)
    simp only [enterAlone]
    split
    · exact one
    · exact (intoWithout _ _ _).trans one

theorem intoSolo {prm : RowParams} {f : SourceFn} {path : List SoloMember} {q : SPt}
    (keep : ∀ m ∈ path, retained f.name q m) :
    (SymCode.into (soloCode prm src f path) q).edges = (SymCode.into (siteSym prm src f) q).edges := by
  have shape := intoPath (siteSym prm src f) keep
  have edges (i : Into (siteStateSetting src) SPt) : (actionShape i).edges = i.edges := by cases i <;> rfl
  exact (edges _).symm.trans ((congrArg Into.edges shape).trans (edges _))

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

/-- Reachable call edges give table entries also in a single settled
function. No completeness assumption about another code is needed. -/
theorem listedCall {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {e : SymEdge σ} {c : SymCall σ}
    (edge : e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f) (called : e.call = some c) :
    ∃ after, (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info after) ∈
      (settledFn prm sp src (stepBound f) f).table := by
  obtain ⟨hs, table, _⟩ := settledFn_built prm sp src (stepBound f) f
  rw [table, buildFn_table _ _ _ f hs entry]
  rcases edge with live | ends
  · obtain ⟨after, mem⟩ := chainOf_continues f (sp.localInvariant f) called
    exact ⟨after, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨e, live, rfl⟩, mem⟩, rfl⟩))))⟩
  · have ending := (List.mem_filter.mp ends).1
    rw [fnEdges_eq] at ending
    obtain ⟨y, points, mem⟩ := exitPoints_continues called (List.mem_filter.mp ending).2
    exact ⟨[], List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, List.mem_filterMap.mpr ⟨e, ends, points⟩, mem⟩)⟩

theorem callRetained (e : SymEdge σ) (fn : String) (m : SoloMember) : retained fn e.callPoint m := by
  cases m with
  | iteration => trivial
  | statement first here =>
    right
    intro eq
    have tag := congrArg SPt.tag eq
    change "call " ++ toString e.k = "" at tag
    have len := congrArg String.length tag
    simp at len

theorem memberCall {sig : EntrySig (siteStateSetting src)}
    (entry : (siteStateParams src prm).entry f = some sig)
    {e : SymEdge (siteStateSetting src)} {c : SymCall (siteStateSetting src)}
    (edge : e ∈ liveEdges prm (siteStateParams src prm) src f ∨
      e ∈ exitEdges prm (siteStateParams src prm) src f) (called : e.call = some c)
    (path : List SoloMember) (states : List (SPt × SiteState src)) :
    ∃ after, (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info after) ∈
        (soloCode prm src f path).table ∧
      (SPt.of e.src, (states.lookup (SPt.of e.src)).map
        (fun st => callContinuation _ (siteActs st e.acts) c.info), after) ∈
          siteEdges (soloCode prm src f path) states := by
  obtain ⟨after, mem⟩ := listedCall entry edge called
  exact ⟨after, soloCall (f := f) (prm := prm) mem (fun m _ => callRetained e f.name m) states⟩

end Kernel.MemberEntry
