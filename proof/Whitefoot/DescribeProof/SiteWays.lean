module

public import Whitefoot.DescribeProof.Forms.ReadPath
public import Whitefoot.DescribeProof.Formed.Inputs
public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.DescribeProof.SiteEdges

/-!
# The points an edge passes once its acts are made (part L8, #2024)

An edge whose acts are made passes the invariant statements between two blocks'
ends, a loop's header and what stands before the loop's body, and arrives at
its target by a step or as one input of the target's join (`edge_way`). None of
those transfers makes an act, so an arrival goes along them as it is
(`Onward`), recording choices in the order of the edge's itinerary.
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## Lists -/

theorem lookup_unique {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} {l : List (α × β)}
    (mem : (k, v) ∈ l) (one : ∀ w, (k, w) ∈ l → w = v) : l.lookup k = some v := by
  cases found : l.lookup k with
  | some w => rw [one w (found_mem found)]
  | none =>
    exfalso
    clear one
    induction l with
    | nil => cases mem
    | cons x l ih =>
      obtain ⟨a, b⟩ := x
      rw [List.lookup_cons] at found
      split at found
      · cases found
      · rename_i other
        rcases List.mem_cons.1 mem with eq | mem
        · rw [(Prod.mk.inj eq).1, beq_self_eq_true] at other
          cases other
        · exact ih mem found

theorem find_index {α : Type} [BEq α] [LawfulBEq α] (x : α) : ∀ (l : List α) (i : Nat), l.Nodup →
    l[i]? = some x → l.findIdx? (· == x) = some i
  | [], _, _, h => by simp at h
  | y :: l, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    rw [h, List.findIdx?_cons, beq_self_eq_true]
    rfl
  | y :: l, i + 1, nd, h => by
    rw [List.getElem?_cons_succ] at h
    rw [List.nodup_cons] at nd
    have ne : (y == x) = false := beq_false_of_ne fun e => nd.1 (by rw [e]; exact List.mem_of_getElem? h)
    rw [List.findIdx?_cons, ne, find_index x l i nd.2 h]
    rfl

/-! ## Transfers that make no act -/

/-- The transfers of an edge whose acts have already been made. The log
records each choice at its join and each local read at its invariant. -/
inductive Onward (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    SPt → SPt → List EdgeEvent → Prop
  | here (p : SPt) : Onward c derives p p []
  | invariant {log} (p q r : SPt) (inv : LocalInvariant) (pos : SPos) (T : State σ) :
      SymCode.into c q = .invariant p [] inv s!"invariant {pos}" → stateAt c derives q = some T → q.tag ≠ "" →
      Onward c derives q r log → Onward c derives p r (.read pos :: log)
  | join {log} (p q r : SPt) (j : String) (fk : SPt) (ins : List (SPt × List (Act σ))) (i : Nat) (T : State σ) :
      SymCode.into c q = .join j fk ins → ins[i]? = some (p, []) → stateAt c derives q = some T → q.tag ≠ "" →
      Onward c derives q r log → Onward c derives p r (.choose j i :: log)
  | header {log} (p q r e : SPt) (eacts : List (Act σ)) (h : HeaderInfo) (T : State σ) :
      SymCode.into c q = .header e eacts h → (p, []) ∈ SymCode.nextInputs c q → stateAt c derives q = some T →
      q.tag ≠ "" → Onward c derives q r log → Onward c derives p r log

theorem Onward.trans {c : SrcCode σ} {derives : State σ → Obligation → Bool} {p q r : SPt} {xs ys}
    (h : Onward c derives p q xs) (h' : Onward c derives q r ys) : Onward c derives p r (xs ++ ys) := by
  induction h with
  | here _ => exact h'
  | invariant _ _ _ inv pos T into state tag _ ih => exact .invariant _ _ _ inv pos T into state tag (ih h')
  | join _ _ _ j fk ins i T into slot state tag _ ih => exact .join _ _ _ j fk ins i T into slot state tag (ih h')
  | header _ _ _ e eacts h T into next state tag _ ih => exact .header _ _ _ e eacts h T into next state tag (ih h')

private theorem invariant_tagged (label : String) (j : Nat) : s!"{label} invariant {j}" ≠ "" := by
  intro h
  have len := congrArg String.length (show label ++ " invariant " ++ j.repr = "" from h)
  rw [String.length_append, String.length_append, show " invariant ".length = 11 by decide,
    show "".length = 0 by decide] at len
  omega

/-- A walk that starts with no act to make ends with none, past invariant
statements alone. -/
theorem pass_onward {c : SrcCode σ} {derives : State σ → Obligation → Bool} (f : SourceFn)
    (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (p : SPt) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (∀ x ∈ (passChain f inv base label (p, []) passed j pts).1,
        SymCode.into c x.1 = x.2 ∧ ∃ T, stateAt c derives x.1 = some T) →
      ∃ p', (passChain f inv base label (p, []) passed j pts).2.1 = (p', []) ∧ Onward c derives p p'
        ((EdgeLayout.readPositions inv passed).map EdgeEvent.read)
  | [], p, _, _, _ => ⟨p, by simp only [passChain], .here p⟩
  | .header _ :: _, p, _, _, _ => ⟨p, by simp only [passChain], .here p⟩
  | .invariant ipos :: rest, p, j, pts, own => by
    cases found : inv ipos with
    | none =>
      have step : passChain f inv base label (p, []) (.invariant ipos :: rest) j pts =
          passChain f inv base label (p, []) rest (j + 1) pts := by
        simp only [passChain, found]
      rw [step] at own ⊢
      simp only [EdgeLayout.readPositions, found]
      exact pass_onward f inv base label rest p (j + 1) pts own
    | some i =>
      have step : passChain f inv base label (p, []) (.invariant ipos :: rest) j pts =
          passChain f inv base label ({ base with tag := s!"{label} invariant {j}" }, []) rest (j + 1)
            (pts ++ [({ base with tag := s!"{label} invariant {j}" }, .invariant p [] i s!"invariant {ipos}")]) := by
        rw [passChain]
        simp only [found] <;> rfl
      obtain ⟨new, list, _⟩ := passChain_facts f inv base label rest
        ({ base with tag := s!"{label} invariant {j}" }, []) (j + 1)
        (pts ++ [({ base with tag := s!"{label} invariant {j}" }, .invariant p [] i s!"invariant {ipos}")])
      rw [step] at own ⊢
      simp only [EdgeLayout.readPositions, found, List.map_cons]
      obtain ⟨into, T, state⟩ := own ({ base with tag := s!"{label} invariant {j}" },
        .invariant p [] i s!"invariant {ipos}") (by
          rw [list]
          exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      obtain ⟨p', last, on⟩ := pass_onward f inv base label rest { base with tag := s!"{label} invariant {j}" }
        (j + 1) _ own
      exact ⟨p', last, .invariant _ _ _ i ipos T into state (invariant_tagged label j) on⟩

open EdgeLayout

private theorem no_pending (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (p : SPt) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (∀ x ∈ pts.filterMap readSlot, x.2.1.2 = []) →
      let w := passChain f inv base label (p, []) passed j pts
      w.2.1.2 = [] ∧ ∀ x ∈ w.1.filterMap readSlot, x.2.1.2 = []
  | [], _, _, _, h => ⟨rfl, h⟩
  | .header _ :: _, _, _, _, h => ⟨rfl, h⟩
  | .invariant pos :: rest, p, j, pts, h => by
    rw [passChain]
    cases hit : inv pos with
    | none => exact no_pending f inv base label rest p (j+1) pts h
    | some i =>
      refine no_pending f inv base label rest {base with tag := s!"{label} invariant {j}"} (j+1)
        (pts ++ [({base with tag := s!"{label} invariant {j}"}, .invariant p [] i s!"invariant {pos}")]) ?_
      intro x hx
      rw [List.filterMap_append] at hx
      rcases List.mem_append.mp hx with prev | new
      · exact h x prev
      · simp [readSlot] at new
        subst x
        rfl

private theorem reads_onward {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {sig : EntrySig σ} (entry : sp.entry f = some sig)
    (whole : ∀ x ∈ fnPointsOnEdges prm sp src f,
      SymCode.into c x.1 = x.2 ∧ ∃ T, stateAt c derives x.1 = some T)
    (last : SPt × List (Act σ)) (rs : List (EdgeLayout.Occurrence σ))
    (ordered : orderedReads last rs) (all : ∀ a ∈ rs, a ∈ fnReads prm sp src f ∧ a.input.2 = []) :
    let reads := fnReads prm sp src f
    Onward c derives (output reads (nextInput last rs).1) (output reads last.1)
      (events reads (fnStages prm sp src f) rs) := by
  intro reads
  have tagged : ∀ x ∈ fnPointsOnEdges prm sp src f, x.1.tag ≠ "" := by
    intro x hx empty
    obtain ⟨_, _, t, eq, tag⟩ := point_slot prm sp src f hx
    rw [eq] at empty
    change t = "" at empty
    have k := chainTag_class tag
    rw [empty, tagClass_empty] at k
    omega
  induction rs with
  | nil => exact .here _
  | cons a rs ih =>
    obtain ⟨ha, none'⟩ := all a List.mem_cons_self
    rw [orderedReads] at ordered
    have tail := ih ordered.2 fun b hb => all b (List.mem_cons_of_mem _ hb)
    rw [ordered.1] at tail
    have step : Onward c derives (readInput reads a).1 (output reads a.point)
        (events reads (fnStages prm sp src f) [a]) := by
      obtain ⟨inv, site, _, rfl, ⟨row, _, log⟩ | ⟨p, j, fk, ins, n, join, slot, row, _, _, log⟩⟩ :=
        read_path_full entry ha
      · have empty : (readInput reads a).2 = [] := none'
        rw [empty] at row
        obtain ⟨into, T, state⟩ := whole _ row
        rw [log]
        exact .invariant _ _ _ inv a.key.1.1 T into state (tagged _ row) (.here _)
      · obtain ⟨into, T, state⟩ := whole _ row
        obtain ⟨before, U, atJoin⟩ := whole _ join
        have atSlot : ins[n]? = some ((readInput reads a).1, []) := by
          rw [slot]
          exact congrArg some (Prod.ext rfl none')
        rw [log]
        exact .join _ _ _ j fk ins n U before atSlot atJoin (tagged _ join)
          (.invariant _ _ _ inv a.key.1.1 T into state (tagged _ row) (.here _))
    simpa only [events, List.flatMap_cons, List.flatMap_nil, List.append_nil, nextInput, readInput] using
      step.trans tail

/-! ## A function's joins and headers -/

section Function

variable (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
  (settled : List (SPt × HeaderInfo))

/-- An edge that passes the header of a loop it does not enter is one of the
header's next-header inputs. -/
theorem headerPart_next {q : SPos} {part : HeaderPart σ} (h : fnHeaderPart prm sp src f settled q = some part)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (headed : headerOf e.passed = some q)
    (enters : entersOwn e q = false) : part.2.1.1 = { fn := f.name, pos := q, tag := "header" } ∧
      (chainOf f (sp.localInvariant f) e).2.2.1 ∈ part.2.1.2 := by
  have hdr := (chain_facts f (sp.localInvariant f) e).2.2.1
  obtain ⟨vs, last, passes, chain⟩ : ∃ vs last hdr, chainOf f (sp.localInvariant f) e = (e, vs, last, hdr) :=
    ⟨_, _, _, Prod.ext (chainOf_edge f (sp.localInvariant f) e) rfl⟩
  have mem : (e, vs, last, passes) ∈ fnChains prm sp src f := List.mem_map.2 ⟨e, he, chain⟩
  rw [chain] at hdr ⊢
  rw [headed] at hdr
  unfold fnHeaderPart headerPartOf at h
  dsimp only at h
  split at h
  · rename_i e0 vs0 entering header0 rest found
    cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
    | none => rw [o] at h; cases h
    | some opened =>
      rw [o] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      refine ⟨rfl, List.mem_map.2 ⟨(e, vs, last, passes), List.mem_filter.2 ⟨mem, ?_⟩, rfl⟩⟩
      show (passes.map (·.1) == some q && !entersOwn e q) = true
      rw [show passes.map (·.1) = some q from hdr, enters]
      simp
  · cases h

/-- A point no header's walk ends at has a step from the one edge that arrives
there, or a join with an input for each. -/
theorem joined_cases (chains : List (EdgeChain σ)) {q : SourcePt} {r} (h : joinedOf prm src f chains q = some r)
    {c : EdgeChain σ} (mem : c ∈ chains) (goes : (c.1.dst == q && c.2.2.2.isNone) = true) :
    (r.1.2 = .step c.2.2.1.1 c.2.2.1.2 ∧ r.2.2 = none) ∨
      ∃ (j : String) (fk : SPt) (ins : List (EdgeChain σ)) (i : Nat) (es : List (SymEdge σ)),
        r.1.2 = .join j fk (ins.map (·.2.2.1)) ∧ ins[i]? = some c ∧ r.2.2 = some (q, j, es) ∧
          r.2.1 = (q, ins.map (·.1.src)) := by
  obtain ⟨e, vs, last, hdr⟩ := c
  have among : (e, vs, last, hdr) ∈ chains.filter fun (e, _, _, hdr) => e.dst == q && hdr.isNone :=
    List.mem_filter.2 ⟨mem, goes⟩
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i e1 vs1 last1 hdr1 one
    rw [one] at among
    cases List.mem_singleton.1 among
    cases h
    exact .inl ⟨rfl, rfl⟩
  · split at h
    · cases h
      obtain ⟨i, at_⟩ := List.getElem?_of_mem among
      exact .inr ⟨_, _, _, i, _, rfl, at_, rfl, rfl⟩
    · cases h

/-- A point an edge arrives at past no header is among the function's. -/
theorem joined_mem {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (headed : headerOf e.passed = none)
    (ne : e.dst ≠ entryOf f) {r} (is : joinedOf prm src f (fnDistinct prm sp src f) e.dst = some r) :
    r ∈ fnJoined prm sp src f := by
  have hdr := (chain_facts f (sp.localInvariant f) e).2.2.1
  obtain ⟨vs, last, passes, chain⟩ : ∃ vs last hdr, chainOf f (sp.localInvariant f) e = (e, vs, last, hdr) :=
    ⟨_, _, _, Prod.ext (chainOf_edge f (sp.localInvariant f) e) rfl⟩
  have mem : (e, vs, last, passes) ∈ fnChains prm sp src f := List.mem_map.2 ⟨e, he, chain⟩
  rw [chain, headed, Option.map_eq_none_iff] at hdr
  have hdr : passes = none := hdr
  refine List.mem_filterMap.2 ⟨e.dst, ?_, is⟩
  unfold joinTargets
  rw [List.mem_eraseDups, List.mem_filterMap]
  refine ⟨_, mem, ?_⟩
  show (if passes.isNone && e.dst != entryOf f then some e.dst else none) = some e.dst
  rw [hdr]
  simp [ne]

end Function

/-! ## The whole code -/

section Whole

variable {R : Reader} {src : SourceProgram}

/-- Two edges of a function that arrive at one point pass the same header. -/
theorem alike_header {f : SourceFn} {e e' : SymEdge (R.setting src)}
    (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f)
    (he' : e' ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f) (same : e'.dst = e.dst) :
    headerOf e.passed = headerOf e'.passed := by
  have a : headerOf e.passed = entryLoop f.body e.dst.pos e.dst.phase := (live_arrives _ _ _ f e he).1.1
  have b : headerOf e'.passed = entryLoop f.body e'.dst.pos e'.dst.phase := (live_arrives _ _ _ f e' he').1.1
  rw [a, b, same]

/-- Each point of an accepted program's table has a state. -/
theorem table_stated (accepts : R.Accepts src) (reads : R.Reads src) :
    ∀ x ∈ (R.symbolic src).table, ∃ T, stateAt (R.symbolic src) (R.derives src) x.1 = some T := by
  intro x hx
  refine accepted_stated R src accepts reads x.1 ?_
  show x.1 ∈ topo (R.symbolic src).table
  exact (topo_spec _ (table_nodup R src reads)).2.2.2 x hx fun d hd => table_fed R src accepts reads x hx d hd

/-- A point of an accepted program's code has a state, or the code enters it
from itself alone. -/
theorem stated_or_stays (accepts : R.Accepts src) (reads : R.Reads src) (q : SPt) :
    (∃ st, R.stateAt src q = some st) ∨ SymCode.into (R.symbolic src) q = .step q [] := by
  cases found : (R.symbolic src).table.find? (·.1 == q) with
  | none =>
    right
    show (((R.symbolic src).table.find? (·.1 == q)).map (·.2)).getD (.step q []) = _
    rw [found]
    rfl
  | some x =>
    left
    obtain rfl : x.1 = q := beq_iff_eq.1 (List.find?_some (p := fun y : SPt × Into (R.setting src) SPt => y.1 == q) found)
    exact table_stated accepts reads x (List.mem_of_find?_eq_some found)

/-- A join of the code is at a point its function's edges arrive at past no
header. -/
theorem join_named (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {d : SourcePt} {j : String}
    (named : d.fn = f.name) (h : (d, j) ∈ (R.symbolic src).joins) :
    ∃ r es, joinedOf (R.params src) (R.source src) f
        (fnDistinct (R.params src) (R.stateParams src) (R.source src) f) d = some r ∧ r.2.2 = some (d, j, es) ∧
      ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, e.dst = d ∧
        headerOf e.passed = none := by
  have joins : (R.symbolic src).joins = (R.source src).fns.flatMap fun f => (partOf R src f).joins := by
    change ((R.source src).fns.map (partOf R src)).flatMap (·.joins) = _
    rw [List.flatMap_map]
  rw [joins] at h
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 h
  rw [(SiteEdges.part_opened R src reads hg).2] at hx
  obtain ⟨y, hy, eq⟩ := List.mem_map.1 hx
  obtain ⟨r, hr, some_⟩ := List.mem_filterMap.1 hy
  obtain ⟨q, hq, made⟩ := List.mem_filterMap.1 hr
  have at_ : y.1 = q := (joined_inputs _ _ _ _ made).2 y some_
  have first : y.1 = d := congrArg Prod.fst eq
  have second : y.2.1 = j := congrArg Prod.snd eq
  obtain ⟨_, e, he, dst, headed⟩ := target_facts _ _ _ g hq
  have here : q = d := at_.symm.trans first
  have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf (by
    rw [← named, ← here, ← dst]
    exact (live_arrives _ _ _ g e he).2.1.symm)
  subst same
  subst here
  exact ⟨r, y.2.2, made, some_.trans (congrArg some (Prod.ext first (Prod.ext second rfl))), e, he, dst, headed⟩

/-- The predecessors the code lists at a point an edge arrives at past no header
are those of the point's entry. -/
theorem preds_named (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {d : SourcePt}
    {ps : List SourcePt} {e : SymEdge (R.setting src)}
    (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f) (dst : e.dst = d)
    (headed : headerOf e.passed = none) (h : (d, ps) ∈ (R.symbolic src).predecessors) :
    ∃ r, joinedOf (R.params src) (R.source src) f
      (fnDistinct (R.params src) (R.stateParams src) (R.source src) f) d = some r ∧ r.2.1 = (d, ps) := by
  have preds : (R.symbolic src).predecessors = (R.source src).fns.flatMap fun f => (partOf R src f).preds := by
    change ((R.source src).fns.map (partOf R src)).flatMap (·.preds) = _
    rw [List.flatMap_map]
  rw [preds] at h
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨settled, _, listed⟩ := settledFn_inputs (R.params src) (R.stateParams src) (R.source src) (stepBound g) g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  have hx : (d, ps) ∈ (buildFn (R.params src) (R.stateParams src) (R.source src) g settled).preds := by
    rw [← listed]
    exact hx
  have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf
    (((fn_inputs _ _ _ g settled entry).2 _ hx).1.symm.trans
      ((congrArg SourcePt.fn dst.symm).trans (live_arrives _ _ _ f e he).2.1))
  subst same
  rw [(buildFn_inputs _ _ _ g settled entry).2] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exfalso
    obtain ⟨part, hp, eq⟩ := List.mem_map.1 hx
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨e', he', headed', at_⟩ := headerPart_inputs _ _ _ g settled found
    have to_ : e'.dst = e.dst := (at_.symm.trans (congrArg Prod.fst eq)).trans dst.symm
    have := alike_header he he' to_
    rw [headed, headed'] at this
    cases this
  · obtain ⟨r, hr, eq⟩ := List.mem_map.1 hx
    obtain ⟨t, _, made⟩ := List.mem_filterMap.1 hr
    have here : t = d := by
      have inputs := (joined_inputs _ _ _ _ made).1
      exact congrArg Prod.fst (inputs.symm.trans eq)
    subst here
    exact ⟨r, made, eq⟩

/-- Where one edge alone arrives at a point past no header, the code has no join
there. -/
theorem join_absent (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {d : SourcePt}
    (named : d.fn = f.name) {r} (is : joinedOf (R.params src) (R.source src) f
      (fnDistinct (R.params src) (R.stateParams src) (R.source src) f) d = some r) (alone : r.2.2 = none) :
    (R.symbolic src).joinOf d = none := by
  refine SiteEdges.lookup_absent d _ fun x hx same => ?_
  obtain ⟨x, j⟩ := x
  have same : x = d := same
  subst same
  obtain ⟨r', es, made, some_, _⟩ := join_named reads hf named hx
  rw [is] at made
  cases made
  rw [alone] at some_
  cases some_

/-- Where more than one do, the code has the join of the point's entry, and
lists as the point's predecessors the sources of the join's inputs, each once. -/
theorem join_listed (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f) (headed : headerOf e.passed = none) {r}
    (is : joinedOf (R.params src) (R.source src) f
      (fnDistinct (R.params src) (R.stateParams src) (R.source src) f) e.dst = some r) {j : String}
    {es : List (SymEdge (R.setting src))} (named : r.2.2 = some (e.dst, j, es)) :
    (R.symbolic src).joinOf e.dst = some j ∧ (R.symbolic src).preds e.dst = r.2.1.2 ∧
      ((R.symbolic src).preds e.dst).Nodup := by
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  obtain ⟨good, dfn, _, later⟩ := live_arrives _ _ _ f e he
  have notFirst : e.dst ≠ entryOf f := entry_later (g := f) rfl good.2 later
  have first := congrArg Prod.fst (joined_inputs _ _ _ _ is).1
  have inputs : r.2.1 = (e.dst, r.2.1.2) := Prod.ext first rfl
  have hr := joined_mem _ _ _ f he headed notFirst is
  have joinIn : (e.dst, j) ∈ (R.symbolic src).joins := by
    have joins : (R.symbolic src).joins = (R.source src).fns.flatMap fun f => (partOf R src f).joins := by
      change ((R.source src).fns.map (partOf R src)).flatMap (·.joins) = _
      rw [List.flatMap_map]
    rw [joins]
    refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
    show _ ∈ (partOf R src f).joins
    rw [(SiteEdges.part_opened R src reads hf).2]
    exact List.mem_map.2 ⟨(e.dst, j, es), List.mem_filterMap.2 ⟨r, hr, named⟩, rfl⟩
  have predsIn : (e.dst, r.2.1.2) ∈ (R.symbolic src).predecessors := by
    have preds : (R.symbolic src).predecessors =
        (R.source src).fns.flatMap fun f => (partOf R src f).preds := by
      change ((R.source src).fns.map (partOf R src)).flatMap (·.preds) = _
      rw [List.flatMap_map]
    obtain ⟨settled', _, listed⟩ :=
      settledFn_inputs (R.params src) (R.stateParams src) (R.source src) (stepBound f) f
    rw [preds]
    refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
    show _ ∈ (settledFn (R.params src) (R.stateParams src) (R.source src) (stepBound f) f).preds
    rw [listed, (buildFn_inputs _ _ _ f settled' entry).2]
    exact List.mem_append_right _ (List.mem_map.2 ⟨r, hr, inputs⟩)
  have joinOf : (R.symbolic src).joinOf e.dst = some j :=
    lookup_unique joinIn fun w hw => by
      obtain ⟨r', es', made, some_, _⟩ := join_named reads hf dfn hw
      rw [is] at made
      cases made
      rw [named] at some_
      cases some_
      rfl
  have predsOf : (R.symbolic src).preds e.dst = r.2.1.2 := by
    have found : (R.symbolic src).predecessors.lookup e.dst = some r.2.1.2 :=
      lookup_unique predsIn fun w hw => by
        obtain ⟨r', made, eq'⟩ := preds_named reads hf he rfl headed hw
        rw [is] at made
        cases made
        exact (congrArg Prod.snd eq').symm
    unfold SrcCode.preds
    rw [found]
    rfl
  have distinct : ((R.symbolic src).preds e.dst).Nodup :=
    joinInputs_distinct (R.params src) (R.stateParams src) (R.source src) stepBound reads.functionKeys _ joinIn
  exact ⟨joinOf, predsOf, distinct⟩

theorem edge_itinerary (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f) :
    (R.symbolic src).joinOf.itinerary e.src e.dst =
      some (edgeLog (R.params src) (R.stateParams src) (R.source src) f e) := by
  obtain ⟨settled, sig, entry, _, arrivals⟩ := part_built R src reads f hf
  obtain ⟨⟨k, as⟩, mem, eq⟩ := buildFn_arrivals _ _ _ f settled entry e he
  change k = (e.src, e.dst) at eq
  subst k
  have present : ((e.src, e.dst), as) ∈ (R.symbolic src).arrivals := by
    rw [symbolic_arrivals]
    exact List.mem_flatMap.mpr ⟨f, hf, by rw [arrivals]; exact mem⟩
  have caller := (live_arrives _ _ _ f e he).2.2.1
  unfold SrcCode.joinOf SrcCode.arrive
  simp only [caller, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  cases lookup : (R.symbolic src).arrivals.lookup (e.src, e.dst) with
  | none =>
    have absent : ∀ v, ((e.src, e.dst), v) ∈ (R.symbolic src).arrivals → False :=
      fun v hv => by have miss := List.lookup_eq_none_iff.mp lookup _ hv; simp at miss
    exact False.elim (absent _ present)
  | some bs =>
    have hb := found_mem lookup
    rw [symbolic_arrivals] at hb
    obtain ⟨g, hg, listed⟩ := List.mem_flatMap.mp hb
    obtain ⟨s, _, ent, _, made⟩ := part_built R src reads g hg
    rw [made] at listed
    obtain ⟨u, hu, same, a, rfl, log⟩ := arrival_log ent listed
    have sameFn : g = f := same_of_nodup_map reads.functionKeys g hg f hf
      ((live_at _ _ _ g hu).2.1.symm.trans
        ((congrArg SourcePt.fn (Prod.mk.inj same).1.symm).trans (live_at _ _ _ f he).2.1))
    subst g
    obtain ⟨source, dst⟩ := Prod.mk.inj same
    have eq := same_of_nodup_map (live_keys _ _ _ f) e he u hu
      (Prod.ext source (one_edge _ _ _ f he hu source dst))
    subst u
    exact congrArg some log

/-- An arrival goes on from the point `p` to the point `d` past transfers that
make no act: by a step, where no join is there, or as the input of its join that
the point `from_` leads to. -/
def GoesOn (c : SrcCode σ) (derives : State σ → Obligation → Bool) (p : SPt) (from_ d : SourcePt) : Prop :=
  (∃ T, stateAt c derives (SPt.of d) = some T) ∧ ∃ p' log, Onward c derives p p' log ∧
    ((SymCode.into c (SPt.of d) = .step p' [] ∧ c.joinOf.itinerary from_ d = some log) ∨
      ∃ (j : String) (fk : SPt) (inputs : List (SPt × List (Act σ))) (i : Nat),
        SymCode.into c (SPt.of d) = .join j fk inputs ∧ inputs[i]? = some (p', []) ∧
          c.joinOf.itinerary from_ d = some (log ++ [.choose j i]))

/-- No join is at the point an edge past a loop's header leads to. -/
theorem header_unjoined (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f) {q : SPos}
    (headed : headerOf e.passed = some q) : (R.symbolic src).joinOf e.dst = none := by
  have dfn := (live_arrives _ _ _ f e he).2.1
  refine SiteEdges.lookup_absent e.dst _ fun x hx same => ?_
  obtain ⟨x, j⟩ := x
  have same : x = e.dst := same
  subst same
  obtain ⟨_, _, _, _, e2, he2, to_, none_⟩ := join_named reads hf dfn hx
  have := alike_header he he2 to_
  rw [headed, none_] at this
  cases this

/-- The terminal transfer and the last recorded choice use the same
index, including when several edges share the preceding read. -/
theorem edge_joined (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f)
    (headed : headerOf e.passed = none) (notFirst : e.dst ≠ entryOf f) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry f = some sig) {r}
    (is : joinedOf (R.params src) (R.source src) f
      (fnDistinct (R.params src) (R.stateParams src) (R.source src) f) e.dst = some r) :
    let p := (edgeEnd (R.params src) (R.stateParams src) (R.source src) f e).1
    let choice := finalChoice (R.params src) (R.stateParams src) (R.source src) f e.dst p
    let acts := (edgeEnd (R.params src) (R.stateParams src) (R.source src) f e).2
    (r.1.2 = .step p acts ∧ (R.symbolic src).joinOf e.dst = none ∧ choice = none) ∨
      ∃ (j : String) (fk : SPt) (inputs : List (SPt × List (Act (R.setting src)))) (i : Nat),
        r.1.2 = .join j fk inputs ∧ inputs[i]? = some (p, acts) ∧
          (R.symbolic src).joinOf e.dst = some j ∧ choice = some (j, i) := by
  intro p choice acts
  have listed := joined_mem _ _ _ f he headed notFirst is
  have record := finalChoice_eq _ _ _ f is listed p
  obtain ⟨b, mem, same, how⟩ :=
    terminal_transfer _ _ _ f he headed is
  obtain ⟨listedB, targetB⟩ := List.mem_filter.mp mem
  obtain ⟨u, hu, edge, shape⟩ := distinct_origin _ _ _ f listedB
  have dst : b.1.dst = e.dst := eq_of_beq ((Bool.and_eq_true _ _).mp targetB).1
  rw [edge] at dst
  rw [shape] at same
  have sameActs : b.2.2.1.2 = acts := by
    rw [shape]
    exact end_agree entry hu he dst same
  rw [sameActs] at how
  rcases how with step | ⟨j, fk, n, es, join, named, slot, at'⟩
  · have dfn := (live_arrives _ _ _ f e he).2.1
    exact .inl ⟨step.1, join_absent reads hf dfn is step.2, by
      unfold choice
      rw [record, step.2]
      rfl⟩
  · refine .inr ⟨j, fk, _, n, join, at', (join_listed reads hf he headed is named).1, ?_⟩
    unfold choice
    rw [record, named, Option.bind_some]
    exact congrArg (Option.map fun i => (j, i)) slot

/-- An edge whose chain starts at `p` with no act to make goes on from there to
its target. -/
theorem edge_way (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f)
    (enters : ∀ q, headerOf e.passed = some q → entersOwn e q = false) {p : SPt}
    {pts : List (SPt × Into (R.setting src) SPt)}
    (initial : p = (if e.call.isSome then e.callPoint else SPt.of e.src))
    (empty : pts.filterMap readSlot = [])
    (chain : chainOf f ((R.stateParams src).localInvariant f) e =
      (e, passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}" (p, []) e.passed 0 pts)) :
    GoesOn (R.symbolic src) (R.derives src) p e.src e.dst := by
  obtain ⟨settled, table, _, nexts⟩ := part_nexts R src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have whole : ∀ x ∈ (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table,
      SymCode.into (R.symbolic src) x.1 = x.2 ∧
        ∃ T, stateAt (R.symbolic src) (R.derives src) x.1 = some T := by
    intro x hx
    have mem : x ∈ (R.symbolic src).table := by
      rw [symbolic_table]
      refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
      show x ∈ (partOf R src f).table
      rw [table]
      exact hx
    exact ⟨into_entry (table_nodup R src reads) mem, table_stated accepts reads x mem⟩
  have built := buildFn_table (R.params src) (R.stateParams src) (R.source src) f settled entry
  let rs := fnReads (R.params src) (R.stateParams src) (R.source src) f
  let stages := fnStages (R.params src) (R.stateParams src) (R.source src) f
  let raw := chainOf f ((R.stateParams src).localInvariant f) e
  let edge := visits (R.stateParams src) f e
  let log := events rs stages edge
  let p' := output rs raw.2.2.1.1
  have clean := no_pending f ((R.stateParams src).localInvariant f) (SPt.of e.src)
    s!"edge {e.k}" e.passed p 0 pts (by rw [empty]; simp)
  have free : raw.2.2.1.2 = [] ∧ ∀ x ∈ raw.2.1.filterMap readSlot, x.2.1.2 = [] := by
    unfold raw
    rw [chain]
    exact clean
  have last : edgeEnd (R.params src) (R.stateParams src) (R.source src) f e = (p', []) :=
    Prod.ext rfl free.1
  have on : Onward (R.symbolic src) (R.derives src) p p' log := by
    have first : output rs p = p := by
      have off : tagClass p.tag ≠ 3 := by
        have start : p = SPt.of e.src ∨ p = e.callPoint := by split at initial <;> simp [initial]
        rcases start with rfl | rfl
        · simp [SPt.of_plain (live_at _ _ _ f he).2.2, tagClass_empty]
        · simp only [SymEdge.callPoint, tagClass_call]; decide
      rcases output_origin rs p with h | ⟨r, hr, eq, _⟩
      · exact h
      exact absurd (eq ▸ read_class hr : tagClass p.tag = 3) off
    have wholeEdge : ∀ x ∈ fnPointsOnEdges (R.params src) (R.stateParams src) (R.source src) f,
        SymCode.into (R.symbolic src) x.1 = x.2 ∧ ∃ T, stateAt (R.symbolic src) (R.derives src) x.1 = some T := by
      intro x hx
      apply whole
      rw [built]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
    have order := edge_order f ((R.stateParams src).localInvariant f) e
    have way := reads_onward entry wholeEdge raw.2.2.1 edge order.1 (by
      intro a ha
      refine ⟨visit_mem he ha, ?_⟩
      unfold edge visits occurrences at ha
      obtain ⟨_, _, ⟨_, _, _, _⟩, slot, rfl⟩ := zip_origin _ _ _ _ ha
      exact free.2 _ slot)
    change Onward _ _ (output rs (nextInput raw.2.2.1 edge).1) p' log at way
    have beginAt : (nextInput raw.2.2.1 edge).1 = p := order.2.trans initial.symm
    rw [beginAt, first] at way
    exact way
  have itinerary := edge_itinerary reads hf he
  unfold edgeLog at itinerary
  obtain ⟨good, dfn, dcaller, later⟩ := live_arrives _ _ _ f e he
  have notFirst : e.dst ≠ entryOf f := entry_later (g := f) rfl good.2 later
  obtain ⟨i, mem⟩ := live_into accepts reads hf e he
  rw [table] at mem
  obtain ⟨here, stated⟩ := whole _ mem
  have here : SymCode.into (R.symbolic src) (SPt.of e.dst) = i := here
  rcases machine_entry _ _ _ f settled entry dcaller mem with
    same | ⟨q, part, hq, found, e', he', dst, headed, inPart⟩ | ⟨r, is, eq, e', he', dst, headed⟩
  · exact absurd same notFirst
  · -- The edge passes a loop's header, by its back edge.
    have headed := (alike_header he he' dst).trans headed
    obtain ⟨key, next⟩ := headerPart_next _ _ _ f settled found he headed (enters q headed)
    have normalized := back_mem entry he headed found next
    have hp := List.mem_filterMap.2 ⟨q, hq, found⟩
    have partIn : ∀ x ∈ part.1,
        x ∈ (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table := by
      intro x hx
      rw [built]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨part, hp, hx⟩)))
    obtain ⟨e0, he0, _, passes, rest, info, shape, _, _, _, suffix⟩ := headerPart_full found
    have tail := shared_tail he he0 headed passes suffix
    unfold afterPositions at itinerary
    rw [(chain_slots f ((R.stateParams src).localInvariant f) e).2.2, tail] at itinerary
    obtain ⟨new, list, keys, _⟩ := passChain_facts (σ := R.setting src) f ((R.stateParams src).localInvariant f)
      { fn := f.name, pos := q, tag := "header" } "header" rest
      ({ fn := f.name, pos := q, tag := "header" }, []) 0 []
    obtain ⟨p'', last', on'⟩ := pass_onward (c := R.symbolic src) (derives := R.derives src) f
      ((R.stateParams src).localInvariant f) { fn := f.name, pos := q, tag := "header" } "header" rest
      { fn := f.name, pos := q, tag := "header" } 0 [] fun x hx => whole x (partIn x (by
        rw [shape]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)))
    obtain ⟨head, T, headState⟩ := whole _ (partIn _ (by
      rw [shape]
      exact List.mem_append_left _ List.mem_cons_self))
    have nextIn : (p', []) ∈ SymCode.nextInputs (R.symbolic src)
        ({ fn := f.name, pos := q, tag := "header" } : SPt) := by
      have listed : (({ fn := f.name, pos := q, tag := "header" } : SPt),
          (EdgeLayout.nexts (fnReads (R.params src) (R.stateParams src) (R.source src) f) part.2.1).2) ∈
          (R.symbolic src).nexts := by
        rw [symbolic_nexts]
        refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
        show _ ∈ (partOf R src f).nexts
        rw [nexts, buildFn_nexts _ _ _ f settled entry]
        exact List.mem_map.2 ⟨part, hp, Prod.ext key rfl⟩
      have nodup : ((R.symbolic src).nexts.map (·.1)).Nodup :=
        (nexts_listed R src reads).nodup (table_nodup R src reads)
      show _ ∈ ((R.symbolic src).nexts.lookup _).getD []
      rw [lookup_unique listed fun w hw => congrArg Prod.snd (same_of_nodup_map nodup _ hw _ listed rfl)]
      rw [last] at normalized
      exact normalized
    have step : i = .step p'' [] := by
      have untagged : tagClass (SPt.of e.dst).tag = 0 := by
        rw [SPt.of_plain dcaller]
        exact tagClass_empty
      rw [shape, list, List.nil_append] at inPart
      rcases List.mem_append.1 inPart with inPart | inPart
      · exfalso
        rcases List.mem_cons.1 inPart with same | inPart
        · rw [(Prod.mk.inj same).1, tagClass_header] at untagged
          cases untagged
        · obtain ⟨n, _, eq⟩ := keys _ inPart
          have eq : SPt.of e.dst = { fn := f.name, pos := q, tag := s!"header invariant {n}" } := eq
          rw [eq, tagClass_headerInvariant] at untagged
          cases untagged
      · have eq := (Prod.mk.inj (List.mem_singleton.1 inPart)).2
        rw [last'] at eq
        exact eq
    have noChoice : finalChoice (R.params src) (R.stateParams src) (R.source src) f e.dst p' = none := by
      unfold finalChoice
      refine List.findSome?_eq_none_iff.mpr ?_
      rintro ⟨d, j, es⟩ hj
      obtain ⟨r, hr, named⟩ := List.mem_filterMap.mp hj
      obtain ⟨t, ht, made⟩ := List.mem_filterMap.mp hr
      have dt : d = t := (joined_inputs _ _ _ _ made).2 _ named
      obtain ⟨_, u, hu, dst', no⟩ := target_facts _ _ _ f ht
      have ne : d ≠ e.dst := by
        intro same
        have eq := alike_header he hu (dst'.trans (dt.symm.trans same))
        rw [headed, no] at eq
        cases eq
      simp [ne]
    rw [last] at itinerary
    simp only [noChoice, Option.toList_none, List.map_nil, List.append_nil] at itinerary
    have path := on.trans (.header _ _ _ _ _ _ T head nextIn headState
      (show "header" ≠ "" by decide) on')
    exact ⟨stated, p'', _, path, .inl ⟨here.trans step, itinerary⟩⟩
  · have headed := (alike_header he he' dst).trans headed
    have noHeader := (chain_facts f ((R.stateParams src).localInvariant f) e).2.2.1
    rw [headed, Option.map_eq_none_iff] at noHeader
    simp only [noHeader, afterPositions, Option.map_none, Option.getD_none, readPositions, List.map_nil,
      List.append_nil] at itinerary
    have into : i = r.1.2 := (congrArg Prod.snd eq).symm
    refine ⟨stated, p', log, on, ?_⟩
    rcases edge_joined reads hf he headed notFirst entry is with
      ⟨step, _, alone⟩ | ⟨j, fk, ins, n, join, at_, _, index⟩
    · rw [alone, Option.toList_none, List.map_nil, List.append_nil] at itinerary
      rw [last] at step
      exact .inl ⟨here.trans (into.trans step), itinerary⟩
    · rw [index] at itinerary
      rw [last] at at_
      exact .inr ⟨j, fk, ins, n, here.trans (into.trans join), at_, itinerary⟩

end Whole

end Kernel.DescribeProof.Formed
