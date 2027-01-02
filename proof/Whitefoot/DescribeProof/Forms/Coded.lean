module

public import Whitefoot.DescribeProof.Formed.Inputs

/-!
# The acts of an edge in the symbolic code (part L8, #2000)

`stmtEdges` gives the edges of a point, and `srcCode` spreads their acts over
its table: an edge's acts go to the point it arrives at, to the first invariant
statement it passes, to a loop's header or its next-header inputs, or to its
call's continuation. `Listed` says that a function's code has a list of acts
from a point, and `live_listed` and `exit_listed` that it has one for each edge
the function reaches: the edge's acts, or, where the edge passes an invariant
statement, those acts without the roots that leave after it (`Begins`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## Acts that let no root leave -/

/-- Whether an act lets a root leave the state. -/
def lets : Act σ → Bool
  | .leave _ => true
  | _ => false

/-- No root leaves the state by these acts. -/
def Plain (acts : List (Act σ)) : Prop := ∀ a ∈ acts, lets a = false

theorem plain_nil : Plain ([] : List (Act σ)) := fun _ h => by cases h

theorem plain_append {xs ys : List (Act σ)} (h : Plain xs) (h' : Plain ys) : Plain (xs ++ ys) := fun a mem =>
  (List.mem_append.1 mem).elim (h a) (h' a)

theorem plain_cons {a : Act σ} {xs : List (Act σ)} (h : lets a = false) (h' : Plain xs) : Plain (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

/-- Whether an act lets a root leave the state or places one at an object's
state [SHARE-2]. -/
def crosses : Act σ → Bool
  | .leave _ | .atomic .. => true
  | _ => false

/-- No root leaves the state by these acts, and none opens an object's state. -/
def Within (acts : List (Act σ)) : Prop := ∀ a ∈ acts, crosses a = false

theorem within_nil : Within ([] : List (Act σ)) := fun _ h => by cases h

theorem within_append {xs ys : List (Act σ)} (h : Within xs) (h' : Within ys) : Within (xs ++ ys) := fun a mem =>
  (List.mem_append.1 mem).elim (h a) (h' a)

theorem within_one {a : Act σ} (h : crosses a = false) : Within [a] := fun b mem => by
  rw [List.mem_singleton.1 mem]
  exact h

theorem Within.plain {acts : List (Act σ)} (h : Within acts) : Plain acts := fun a mem => by
  have := h a mem
  cases a <;> first | rfl | exact absurd this (by simp [crosses])

/-- None of these acts is a root's leaving. -/
theorem Within.leaves {acts : List (Act σ)} (h : Within acts) {root : String} (mem : .leave root ∈ acts) : False := by
  have := h _ mem
  cases this

/-- Whether an act places a root at an object's state [SHARE-2]. -/
def opening : Act σ → Bool
  | .atomic .. => true
  | _ => false

theorem Within.unopened {acts : List (Act σ)} (h : Within acts) : ∀ a ∈ acts, opening a = false := fun a mem => by
  have := h a mem
  cases a <;> first | rfl | exact absurd this (by simp [crosses])

/-- An edge none of whose acts opens a state opens none. -/
theorem opens_none {e : SymEdge σ} (h : ∀ a ∈ e.acts, opening a = false) : e.opens = [] := by
  unfold SymEdge.opens
  rw [List.filterMap_eq_nil_iff]
  intro a mem
  have := h a mem
  cases a <;> first | rfl | exact absurd this (by simp [opening])

/-- An edge whose acts open no state but for the roots that leave opens
none. -/
theorem opens_leaves {e : SymEdge σ} {made : List (Act σ)} {roots : List String} (h : ∀ a ∈ made, opening a = false)
    (acts : e.acts = made ++ roots.map Act.leave) : e.opens = [] :=
  opens_none fun a mem => by
    rw [acts] at mem
    rcases List.mem_append.1 mem with mem | mem
    · exact h a mem
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      rfl

theorem Within.opens {e : SymEdge σ} {made : List (Act σ)} {roots : List String} (h : Within made)
    (acts : e.acts = made ++ roots.map Act.leave) : e.opens = [] :=
  opens_leaves h.unopened acts

/-! ## The first list of an edge's chain -/

/-- The list `acts` is the edge's, or begins with those of the edge's acts that
come before the first root that leaves. An edge that passes nothing has its own
acts. -/
def Begins (e : SymEdge σ) (acts : List (Act σ)) : Prop :=
  (∀ xs ys, e.acts = xs ++ ys → Plain xs → ∃ after, acts = xs ++ after) ∧ (e.passed = [] → acts = e.acts)

theorem begins_own (e : SymEdge σ) : Begins e e.acts := ⟨fun _ ys eq _ => ⟨ys, eq⟩, fun _ => rfl⟩

/-- A walk passes an invariant statement first, which takes the acts before it
except the leaving roots still in its scope, or has its first acts at its
end. -/
theorem passChain_takes (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (passChain f inv base label start passed j pts).2.1 = start ∨
        ∃ v now i site, (v, .invariant start.1 now i site) ∈ (passChain f inv base label start passed j pts).1 ∧
          ∀ xs ys, start.2 = xs ++ ys → Plain xs → ∃ after, now = xs ++ after := by
  intro passed
  induction passed with
  | nil => intro start j pts; exact .inl (by simp [passChain])
  | cons p rest ih =>
    intro start j pts
    cases p with
    | header q => exact .inl (by simp [passChain])
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step]
        exact ih start (j + 1) pts
      | some i =>
        obtain ⟨keep, plain, step⟩ : ∃ keep : Act σ → Bool, (∀ a, lets a = false → keep a = false) ∧
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, fun a h => ?_, ?_⟩
          · cases a <;> first | rfl | exact absurd h (by simp [lets])
          · rw [passChain]
            simp only [found]
            rfl
        obtain ⟨new, list, _⟩ := passChain_facts f inv base label rest
          ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) (j + 1)
          (pts ++ [({ base with tag := s!"{label} invariant {j}" },
            .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")])
        refine .inr ⟨{ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).2, i,
          s!"invariant {ipos}", ?_, fun xs ys eq none' => ?_⟩
        · rw [step, list]
          simp
        · rw [List.partition_eq_filter_filter, eq]
          refine ⟨ys.filter (not ∘ keep), ?_⟩
          simp only [List.filter_append]
          congr 1
          refine List.filter_eq_self.2 fun a mem => ?_
          simp [plain a (none' a mem)]

/-! ## The lists of acts of a code -/

/-- The lists of acts a point's state is computed from, each with the point it
starts at. -/
def takes : Into σ SPt → List (SPt × List (Act σ))
  | .entry _ => []
  | .step p acts | .header p acts _ | .invariant p acts _ _ | .continuation p acts _ _ => [(p, acts)]
  | .join _ _ ins => ins

/-- A table and its next-header inputs have the list `x.2` of acts from the
point `x.1`. -/
def Listed (table : List (SPt × Into σ SPt)) (nexts : List (SPt × List (SPt × List (Act σ))))
    (x : SPt × List (Act σ)) : Prop :=
  (∃ t ∈ table, x ∈ takes t.2) ∨ ∃ n ∈ nexts, x ∈ n.2

/-- A list the code has is one of its transfers. -/
theorem listed_transfer (c : SrcCode σ) (derives : State σ → Obligation → Bool) {p : SPt} {acts : List (Act σ)}
    (h : Listed c.table c.nexts (p, acts)) : (p, (statesOf c derives).lookup p, acts) ∈ c.transfers derives := by
  unfold SrcCode.transfers
  dsimp only
  rcases h with ⟨⟨q, into⟩, mem, taken⟩ | ⟨n, mem, taken⟩
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(q, into), mem, ?_⟩))
    cases into with
    | entry => cases taken
    | step | header | invariant =>
      simp only [takes, List.mem_singleton, Prod.mk.injEq] at taken
      obtain ⟨rfl, rfl⟩ := taken
      exact List.mem_singleton.2 rfl
    | continuation =>
      simp only [takes, List.mem_singleton, Prod.mk.injEq] at taken
      obtain ⟨rfl, rfl⟩ := taken
      exact List.mem_cons_self
    | join => exact List.mem_map.2 ⟨(p, acts), taken, rfl⟩
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨n, mem, List.mem_map.2 ⟨(p, acts), taken, rfl⟩⟩))

/-! ## Phases before those that take a test's edge -/

theorem early0 : (leavePhase 0 ≤ 0) = False := eq_false (by decide)

theorem early1 : (leavePhase 0 ≤ 1) = False := eq_false (by decide)

theorem early8 : (leavePhase 0 ≤ 8) = False := eq_false (by decide)

theorem early13 : (leavePhase 0 ≤ 13) = False := eq_false (by decide)

/-! ## A loop's own edge -/

theorem mkEdge_short (f : SourceFn) (pt : SourcePt) (established : List String) (k : Nat) (q : Option Arrival)
    (acts : List (Act σ)) (call : Option (SymCall σ)) (owns : List (String × String)) :
    (mkEdge f pt established k q acts call owns).length ≤ 1 := by
  unfold mkEdge
  cases q <;> simp

/-- A loop statement has at most one edge at its first phase. -/
theorem loop_edge (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) {pt : SourcePt}
    (phase : pt.phase = 0)
    (kind : prodAt f.body pt.pos = some "loop_stmt" ∨ prodAt f.body pt.pos = some "for_stmt") :
    (symEdgesOf prm sp src f pt).length ≤ 1 := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase kind
  subst phase
  unfold symEdgesOf
  dsimp only
  unfold prodAt at kind
  cases at' : stmtAt f.body pos with
  | none => simp
  | some s0 =>
    simp only [at', Option.map_some, Option.some.injEq] at kind
    have listed : listStage? prm src f.name s0.stmt 0 = none := by
      rcases kind with kind | kind <;> simp [listStage_eq, kind]
    have moved : partMove? (scopeAt f pos) s0.stmt = none := by
      rcases kind with kind | kind <;> simp [partMove?, endedOwners, rowExprs, kind]
    have test : testKind? s0.stmt = none := by
      rcases kind with kind | kind <;> simp [testKind?, valueForm?, kind]
    simp only [listed, statementMove_none moved]
    rcases kind with kind | kind
    · simp only [stmtEdges, early0, test, kind, Option.getD_none, ↓reduceIte]
      exact mkEdge_short ..
    · simp only [stmtEdges, early0, test, kind, Option.getD_none, ↓reduceIte]
      repeat' first
        | exact mkEdge_short ..
        | exact Nat.zero_le _
        | split

theorem two_alike {α : Type} : ∀ {l : List α}, l.length ≤ 1 → ∀ {a b : α}, a ∈ l → b ∈ l → a = b
  | [], _, _, _, h, _ => by cases h
  | [_], _, _, _, h, h' => (List.mem_singleton.1 h).trans (List.mem_singleton.1 h').symm
  | _ :: _ :: _, short, _, _, _, _ => by simp at short

/-! ## One function's code -/

section Function

variable (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
  (settled : List (SPt × HeaderInfo))

theorem buildFn_nexts {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    (buildFn prm sp src f settled).nexts =
      ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).map
        (fun part => EdgeLayout.nexts (fnReads prm sp src f) part.2.1) := by
  unfold buildFn
  rw [entry]
  rfl

theorem live_at {e : SymEdge σ} (h : e ∈ liveEdges prm sp src f) :
    e ∈ symEdgesOf prm sp src f e.src ∧ e.src.fn = f.name ∧ e.src.caller = none := by
  have mem := (List.mem_filter.1 h).1
  rw [fnEdges_eq] at mem
  obtain ⟨here, fn, caller, _⟩ := edge_at prm sp src f (List.mem_filter.1 mem).1
  exact ⟨here, fn, caller⟩

/-- An arrival whose walk passes the header of the loop at `q` leaves a loop
statement there. -/
theorem header_kind {body : List Tree} {pos q : SPos} {phase : Nat} (h : entryLoop body pos phase = some q) :
    prodAt body q = some "loop_stmt" ∨ prodAt body q = some "for_stmt" := by
  unfold entryLoop at h
  split at h
  · rename_i is
    cases h
    exact .inr is.2
  · split at h
    · rename_i is
      cases h
      exact .inl is.2.1
    · split at h
      · split at h
        · rename_i is
          cases h
          have loop := is.1
          unfold isLoopBody at loop
          split at loop
          · rename_i s _ at'
            left
            unfold prodAt
            rw [at']
            simpa using loop
          · cases loop
        · cases h
      · cases h

/-- Every edge that passes a loop's header has its last acts in the transfer
into the header or in its next-header inputs. -/
theorem headerPart_takes {q : SPos} {part : HeaderPart σ} (h : fnHeaderPart prm sp src f settled q = some part)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (headed : headerOf e.passed = some q) :
    (∃ info, (({ fn := f.name, pos := q, tag := "header" } : SPt),
        (.header (chainOf f (sp.localInvariant f) e).2.2.1.1 (chainOf f (sp.localInvariant f) e).2.2.1.2 info :
          Into σ SPt)) ∈ part.1) ∨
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
    have is := List.find?_some found
    obtain ⟨e1, he1, shape⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    have edge : e0 = e1 := by
      have := chainOf_edge f (sp.localInvariant f) e1
      rw [shape] at this
      exact this
    subst edge
    simp only [Bool.and_eq_true, beq_iff_eq] at is
    have headed0 := (chain_facts f (sp.localInvariant f) e0).2.2.1
    rw [shape] at headed0
    cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
    | none => rw [o] at h; cases h
    | some opened =>
      rw [o] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      cases enters : entersOwn e q with
      | false =>
        refine .inr (List.mem_map.2 ⟨(e, vs, last, passes), List.mem_filter.2 ⟨mem, ?_⟩, rfl⟩)
        show (passes.map (·.1) == some q && !entersOwn e q) = true
        rw [show passes.map (·.1) = some q from hdr, enters]
        simp
      | true =>
        have same : e = e0 := by
          have a := enters
          have b := is.1
          simp only [entersOwn, Bool.and_eq_true, beq_iff_eq] at a b
          obtain ⟨here, fn, caller⟩ := live_at prm sp src f he
          obtain ⟨here0, fn0, caller0⟩ := live_at prm sp src f he1
          have point : e.src = e0.src :=
            of_inj caller caller0 (fn.trans fn0.symm) (by
              rw [SPt.of_plain caller, SPt.of_plain caller0, fn, fn0, a.1, a.2, b.1, b.2])
          rw [← point] at here0
          obtain ⟨good, _⟩ := live_arrives prm sp src f e he
          have kind := header_kind (good.1.symm.trans headed)
          rw [← a.1] at kind
          exact two_alike (loop_edge prm sp src f a.2 kind) here here0
        subst same
        cases chain.symm.trans shape
        exact .inl ⟨_, List.mem_append_left _ List.mem_cons_self⟩
  · cases h

/-- The final point of a raw walk is its start or one of the points it added. -/
theorem pass_end (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (passChain f inv base label start passed j pts).2.1 = start ∨
        (passChain f inv base label start passed j pts).2.1.1 ∈
          (passChain f inv base label start passed j pts).1.map (·.1)
  | [], _, _, _ => .inl rfl
  | .header _ :: _, _, _, _ => .inl rfl
  | .invariant pos :: rest, start, j, pts => by
    rw [passChain]
    cases h : inv pos with
    | none => exact pass_end f inv base label rest start (j + 1) pts
    | some i =>
      let parts := start.2.partition fun
        | .leave r => (rootsBefore f pos).contains r
        | _ => false
      let v : SPt := {base with tag := s!"{label} invariant {j}"}
      let rows := pts ++ [(v, Into.invariant start.1 parts.2 i s!"invariant {pos}")]
      right
      change (passChain f inv base label (v, parts.1) rest (j+1) rows).2.1.1 ∈
        (passChain f inv base label (v, parts.1) rest (j+1) rows).1.map (·.1)
      rcases pass_end f inv base label rest (v, parts.1) (j+1) rows with eq | mem
      · obtain ⟨_, list, _⟩ := passChain_facts f inv base label rest (v, parts.1) (j+1) rows
        rw [eq, list]
        simp [rows]
      · exact mem

theorem raw_end (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    (chainOf f inv e).2.2.1 = (SPt.of e.src, e.acts) ∨
      (chainOf f inv e).2.2.1.1 ∈ (chainOf f inv e).2.1.map (·.1) := by
  unfold chainOf
  cases e.call with
  | none => exact pass_end f inv _ _ _ _ _ _
  | some c =>
    let parts := c.after.partition fun | .leave _ => !e.passed.isEmpty | _ => false
    let rows := [(e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info parts.2)]
    let start := (e.callPoint, parts.1)
    let label := s!"edge {e.k}"
    right
    change (passChain f inv (SPt.of e.src) label start e.passed 0 rows).2.1.1 ∈
      (passChain f inv (SPt.of e.src) label start e.passed 0 rows).1.map (·.1)
    rcases pass_end f inv (SPt.of e.src) label e.passed start 0 rows with eq | mem
    · obtain ⟨_, list, _⟩ := passChain_facts f inv (SPt.of e.src) label e.passed start 0 rows
      rw [eq, list]
      simp [start, rows]
    · exact mem

theorem read_off_machine {p : SPt} (plain : tagClass p.tag = 0) :
    ∀ r ∈ fnReads prm sp src f, r.point ≠ p := by
  intro r hr same
  have sub := occurrence_keys (sp.localInvariant f) (fnChains prm sp src f)
  obtain ⟨row, mem, key⟩ := List.mem_map.mp (sub.subset (List.mem_map.mpr ⟨r, hr, same⟩))
  obtain ⟨slot, raw, found⟩ := List.mem_filterMap.mp mem
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp raw
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
  obtain ⟨t, eq, tag⟩ := (chain_facts f (sp.localInvariant f) e).1 slot hs
  unfold EdgeLayout.readSlot at found
  split at found
  · cases found
    change slot.1 = p at key
    rw [← key, eq] at plain
    change tagClass t = 0 at plain
    have := chainTag_class tag
    omega
  · cases found

theorem no_previous {p : SPt} (plain : tagClass p.tag = 0) :
    EdgeLayout.previousRead (fnReads prm sp src f) p = none := by
  have absent : (fnReads prm sp src f).find? (·.point == p) = none :=
    List.find?_eq_none.mpr fun r hr eq => read_off_machine prm sp src f plain r hr (beq_iff_eq.mp eq)
  simp [EdgeLayout.previousRead, absent]

theorem direct_back {p : SPt} (plain : tagClass p.tag = 0) {acts : List (Act σ)} :
    ∀ seen xs, (p, acts) ∈ xs → (p, acts) ∈ EdgeLayout.backInputs (fnReads prm sp src f) seen xs
  | _, [], h => nomatch h
  | seen, (u, as') :: xs, h => by
    rw [EdgeLayout.backInputs]
    rcases List.mem_cons.mp h with eq | h
    · cases eq
      rw [no_previous prm sp src f plain]
      exact List.mem_cons_self
    · split
      · exact List.mem_cons_of_mem _ (direct_back plain _ _ h)
      · split
        · exact direct_back plain _ _ h
        · exact List.mem_cons_of_mem _ (direct_back plain _ _ h)

theorem output_machine {p u : SPt} (plain : tagClass p.tag = 0) :
    EdgeLayout.output (fnReads prm sp src f) u = p ↔ u = p := by
  have off := read_off_machine prm sp src f plain
  unfold EdgeLayout.output EdgeLayout.previousRead
  cases found : (fnReads prm sp src f).find? (·.point == u)
  · exact Iff.rfl
  · rename_i r
    simp only [Option.map_some, Option.getD_some]
    have hr := List.mem_of_find?_eq_some found
    constructor
    · intro eq
      apply False.elim
      refine off _ ?_ eq
      cases next : (fnReads prm sp src f).find? (·.key == r.key) with
      | none => exact hr
      | some _ => exact List.mem_of_find?_eq_some next
    · intro eq
      exact absurd ((beq_iff_eq.mp (List.find?_some (p := fun t : EdgeLayout.Occurrence σ => t.point == u) found)).trans eq) (off _ hr)

/-- A plain predecessor is its own representative. Sharing an earlier
read cannot make a different machine statement supply its actions. -/
theorem distinct_plain {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f)
    (last : (chainOf f (sp.localInvariant f) e).2.2.1 = (SPt.of e.src, e.acts)) :
    chainOf f (sp.localInvariant f) e ∈ fnDistinct prm sp src f := by
  let reads := fnReads prm sp src f
  let c := chainOf f (sp.localInvariant f) e
  have plain : tagClass (SPt.of e.src).tag = 0 := by
    rw [SPt.of_plain (live_at prm sp src f he).2.2]
    exact tagClass_empty
  have unchanged : EdgeLayout.finish reads c = c := by
    have eq : EdgeLayout.output reads c.2.2.1.1 = c.2.2.1.1 := by
      change EdgeLayout.output reads (chainOf f (sp.localInvariant f) e).2.2.1.1 = _
      unfold c
      rw [last]
      exact (output_machine prm sp src f plain).mpr rfl
    unfold EdgeLayout.finish
    rw [eq]
  have mem : c ∈ (fnChains prm sp src f).map (EdgeLayout.finish reads) :=
    List.mem_map.mpr ⟨c, List.mem_map.mpr ⟨e, he, rfl⟩, unchanged⟩
  obtain ⟨b, hb, key⟩ := distinct_rep _ mem
  obtain ⟨u, hu, eu, shape⟩ := distinct_origin prm sp src f hb
  have dst : b.1.dst = c.1.dst := congrArg Prod.fst key
  have point : b.2.2.1.1 = c.2.2.1.1 := congrArg Prod.snd key
  unfold c at dst point
  rw [eu, chainOf_edge] at dst
  rw [shape, last] at point
  have raw := (output_machine prm sp src f plain).mp
    (show EdgeLayout.output reads (chainOf f (sp.localInvariant f) u).2.2.1.1 = SPt.of e.src from point)
  rcases raw_end f (sp.localInvariant f) u with eq | used
  · rw [eq] at raw
    have same := of_inj (live_at prm sp src f hu).2.2 (live_at prm sp src f he).2.2
      ((live_at prm sp src f hu).2.1.trans (live_at prm sp src f he).2.1.symm) raw
    have sameEdge := same_of_nodup_map (live_keys prm sp src f) u hu e he
      (Prod.ext same (one_edge prm sp src f hu he same dst))
    rw [shape, sameEdge] at hb
    change EdgeLayout.finish reads c ∈ fnDistinct prm sp src f at hb
    rw [unchanged] at hb
    exact hb
  · obtain ⟨slot, hs, eq⟩ := List.mem_map.mp used
    obtain ⟨t, name, tag⟩ := (chain_facts f (sp.localInvariant f) u).1 slot hs
    rw [← raw, ← eq, name] at plain
    change tagClass t = 0 at plain
    have := chainTag_class tag
    omega

/-- An edge ending directly at a non-header point has its last
acts in the point's entry. -/
theorem joined_takes {t : SourcePt} {r} (h : joinedOf prm src f (fnDistinct prm sp src f) t = some r)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (dst : e.dst = t) (headed : headerOf e.passed = none)
    (direct : (chainOf f (sp.localInvariant f) e).2.2.1 = (SPt.of e.src, e.acts)) :
    (chainOf f (sp.localInvariant f) e).2.2.1 ∈ takes r.1.2 := by
  have hdr := (chain_facts f (sp.localInvariant f) e).2.2.1
  obtain ⟨vs, last, passes, chain⟩ : ∃ vs last hdr, chainOf f (sp.localInvariant f) e = (e, vs, last, hdr) :=
    ⟨_, _, _, Prod.ext (chainOf_edge f (sp.localInvariant f) e) rfl⟩
  have mem : (e, vs, last, passes) ∈ fnDistinct prm sp src f :=
    chain ▸ distinct_plain prm sp src f he direct
  rw [chain] at hdr ⊢
  rw [headed, Option.map_eq_none_iff] at hdr
  have arrives : (e.dst == t && passes.isNone) = true := by
    rw [show passes = none from hdr, dst]
    simp
  unfold joinedOf at h
  dsimp only at h
  split at h
  · rename_i none'
    have : (e, vs, last, passes) ∈ ([] : List (EdgeChain σ)) := by
      rw [← none']
      exact List.mem_filter.2 ⟨mem, arrives⟩
    cases this
  · rename_i e1 vs1 last1 hdr1 one
    have : (e, vs, last, passes) ∈ [(e1, vs1, last1, hdr1)] := by
      rw [← one]
      exact List.mem_filter.2 ⟨mem, arrives⟩
    cases List.mem_singleton.1 this
    cases h
    exact List.mem_singleton.2 rfl
  · split at h
    · cases h
      exact List.mem_map.2 ⟨(e, vs, last, passes), List.mem_filter.2 ⟨mem, arrives⟩, rfl⟩
    · cases h

/-- A function's first point is its first statement to run. -/
theorem entry_later {body : List Tree} {g : SourceFn} (own : g.body = body) {d : SourcePt}
    (runs : Runnable body d.pos) {passed : List Passed} (later : Later body ((d.pos, d.phase), passed)) :
    d ≠ entryOf g := by
  subst own
  intro same
  obtain ⟨_, _, j, first, _⟩ := runnable_head runs
  refine later j first ?_
  rw [same]
  have found : ∃ a, resumeAtWith g.body 8 [] 0 = some a ∧ a.1.1 = [j] := by
    unfold resumeAtWith
    rw [resumeCore]
    simp only [blockAt, List.getLast?_nil, List.drop_zero, first, ite_true]
    split
    · rename_i s rest joins
      refine ⟨_, rfl, ?_⟩
      obtain ⟨t, x, ck, at', spawn, site⟩ := mem_joinsAt (s := s) (by rw [joins]; exact List.mem_cons_self)
      have lt := siteKey_after site
      obtain ⟨j', first', le⟩ := first_before g.body 0 s t at' (by rw [spawnBinding_prod spawn]; decide)
      rw [first] at first'
      cases first'
      omega
    · exact ⟨_, rfl, rfl⟩
  obtain ⟨⟨⟨pos, phase⟩, passed'⟩, found, at'⟩ := found
  dsimp only at at'
  subst at'
  simp only [entryOf, entryWith, found]

theorem point_slot {x : SPt × Into σ SPt} (mem : x ∈ fnPointsOnEdges prm sp src f) :
    ∃ e ∈ liveEdges prm sp src f, ∃ t, x.1 = { SPt.of e.src with tag := t } ∧ ChainTag e.k t := by
  have listed : x.1 ∈ (fnPointsOnEdges prm sp src f).map (·.1) :=
    List.mem_map.mpr ⟨x, mem, rfl⟩
  unfold fnPointsOnEdges EdgeLayout.chainPoints at listed
  have keys := (assigned_keys _ _).subset listed
  obtain ⟨slot, raw, key⟩ := List.mem_map.mp keys
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp raw
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact ⟨e, he, by rw [← key]; exact (chain_facts f (sp.localInvariant f) e).1 slot hs⟩

/-- A machine point a function's code has is the function's first, or the end of
a header's walk, or a point its edges arrive at past no header. -/
theorem machine_entry {sig : EntrySig σ} (entry : sp.entry f = some sig) {p : SourcePt} (caller : p.caller = none)
    {i : Into σ SPt} (mem : (SPt.of p, i) ∈ (buildFn prm sp src f settled).table) :
    p = entryOf f ∨
      (∃ q part, q ∈ fnLoops prm sp src f ∧ fnHeaderPart prm sp src f settled q = some part ∧
        ∃ e ∈ liveEdges prm sp src f, e.dst = p ∧ headerOf e.passed = some q ∧ (SPt.of p, i) ∈ part.1) ∨
      ∃ r, joinedOf prm src f (fnDistinct prm sp src f) p = some r ∧ r.1 = (SPt.of p, i) ∧
        ∃ e ∈ liveEdges prm sp src f, e.dst = p ∧ headerOf e.passed = none := by
  have named := (fn_nodup prm sp src f settled entry).2 _ mem
  have named : p.fn = f.name := named
  obtain ⟨e0fn, e0caller, _⟩ := entry_point f
  have untagged : tagClass (SPt.of p).tag = 0 := by
    rw [SPt.of_plain caller]
    exact tagClass_empty
  have off : ∀ {x : SPt} {n : Nat}, SPt.of p = x → tagClass x.tag = n → n = 0 := by
    intro x n same tag
    rw [← tag, ← same]
    exact untagged
  rw [buildFn_table prm sp src f settled entry] at mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  · -- The entry's points.
    rcases List.mem_append.1 mem with mem | mem
    · exfalso
      rcases List.mem_cons.1 mem with same | mem
      · exact absurd (off (Prod.mk.inj same).1 tagClass_entry) (by decide)
      · obtain ⟨new, list, keys, _⟩ :=
          passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
            (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
        have mem : (SPt.of p, i) ∈ new := by
          unfold entryChain at mem
          rw [list, List.nil_append] at mem
          exact mem
        obtain ⟨n, _, eq⟩ := keys _ mem
        exact absurd (off eq (tagClass_entryInvariant n)) (by decide)
    · exact .inl (of_inj caller e0caller (named.trans e0fn.symm) (Prod.mk.inj (List.mem_singleton.1 mem)).1)
  · -- The points of the chains.
    exfalso
    obtain ⟨e, _, t, eq, tag⟩ := point_slot prm sp src f mem
    rcases chainTag_class tag with c | c
    · exact absurd (off eq c) (by decide)
    · exact absurd (off eq c) (by decide)
  · -- A header's points.
    obtain ⟨part, hp, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨q, hq, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨e, he, headed, rest, info, shape⟩ := headerPart_facts prm sp src f settled found
    obtain ⟨new, list, keys, _⟩ :=
      passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
        rest ({ fn := f.name, pos := q, tag := "header" }, []) 0 []
    have inPart := mem
    rw [shape, list, List.nil_append] at mem
    rcases List.mem_append.1 mem with mem | mem
    · exfalso
      rcases List.mem_cons.1 mem with same | mem
      · exact absurd (off (Prod.mk.inj same).1 tagClass_header) (by decide)
      · obtain ⟨n, _, eq⟩ := keys _ mem
        exact absurd (off eq (tagClass_headerInvariant n)) (by decide)
    · obtain ⟨_, dfn, dcaller, _⟩ := live_arrives prm sp src f e he
      have same := of_inj caller dcaller (named.trans dfn.symm) (Prod.mk.inj (List.mem_singleton.1 mem)).1
      exact .inr (.inl ⟨q, part, hq, found, e, he, same.symm, headed, inPart⟩)
  · -- A point that is no header's.
    obtain ⟨r, hr, eq⟩ := List.mem_map.1 mem
    obtain ⟨t, ht, is⟩ := List.mem_filterMap.1 hr
    obtain ⟨_, e, he, dst, headed⟩ := target_facts prm sp src f ht
    obtain ⟨_, dfn, dcaller, _⟩ := live_arrives prm sp src f e he
    subst dst
    have key : SPt.of p = SPt.of e.dst := by rw [← joined_key prm src f _ is, eq]
    have same := of_inj caller dcaller (named.trans dfn.symm) key
    subst same
    exact .inr (.inr ⟨r, is, eq, e, he, rfl, headed⟩)
  · -- The ends of the activations.
    exfalso
    obtain ⟨r, hr, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨e, _, found⟩ := List.mem_filterMap.1 hr
    unfold SymEdge.exitPoints at found
    cases ex : e.exit with
    | none => simp [ex] at found
    | some v =>
      simp only [ex, Option.map_some, Option.some.injEq] at found
      subst found
      cases called : e.call with
      | none =>
        simp only [called, List.mem_singleton, Prod.mk.injEq] at mem
        exact absurd (off mem.1 (tagClass_exit e.k)) (by decide)
      | some c =>
        simp only [called, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
        rcases mem with mem | mem
        · exact absurd (off mem.1 (tagClass_call e.k)) (by decide)
        · exact absurd (off mem.1 (tagClass_exit e.k)) (by decide)

open EdgeLayout

theorem walk_count (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      ((passChain f inv base label start passed j pts).1.filterMap readSlot).length =
        (pts.filterMap readSlot).length + (readPositions inv passed).length
  | [], _, _, _ => by simp [passChain, readPositions]
  | .header _ :: _, _, _, _ => by simp [passChain, readPositions]
  | .invariant pos :: rest, start, j, pts => by
    rw [passChain, readPositions]
    cases h : inv pos with
    | none => exact walk_count f inv base label rest start (j+1) pts
    | some i =>
      dsimp only
      rw [walk_count f inv base label rest, List.filterMap_append, List.length_append]
      simp [readSlot]
      omega

theorem zip_origin {α β γ : Type} (g : α → β → γ) :
    ∀ (xs : List α) (ys : List β) z, z ∈ xs.zipWith g ys → ∃ x ∈ xs, ∃ y ∈ ys, g x y = z
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | x :: xs, y :: ys, z, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x, List.mem_cons_self, y, List.mem_cons_self, rfl⟩
    · obtain ⟨a, ha, b, hb, eq⟩ := zip_origin g xs ys z h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, eq⟩

theorem plan_positions (last : List (Act σ)) :
    ∀ ps slots, (readPlans last ps slots).map Prod.fst = ps
  | [], _ => rfl
  | _ :: ps, slots => by
    rw [readPlans, List.map_cons, plan_positions last ps]

/-- Each occurrence pairs a source position with the original transfer
on the edge that passes it. -/
theorem read_origin {r} (hr : r ∈ fnReads prm sp src f) :
    ∃ e ∈ liveEdges prm sp src f, r.source = e.src ∧
      r.key.2 = e.dst ∧ r.key.1.1 ∈ readPositions (sp.localInvariant f) e.passed ∧
      (r.point, Into.invariant r.input.1 r.input.2 r.inv r.site) ∈
        (chainOf f (sp.localInvariant f) e).2.1 := by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  unfold occurrences at h
  obtain ⟨pos, hp, ⟨v, ⟨p, acts⟩, i, site⟩, hs, rfl⟩ := zip_origin _ _ _ _ h
  obtain ⟨⟨u, into⟩, hu, eq⟩ := List.mem_filterMap.mp hs
  have edge := chainOf_edge f (sp.localInvariant f) e
  have atPos := List.mem_map_of_mem (f := Prod.fst) hp
  rw [plan_positions, edge] at atPos
  refine ⟨e, he, congrArg SymEdge.src edge, congrArg SymEdge.dst edge, atPos, ?_⟩
  cases into <;> cases eq
  exact hu

theorem output_origin (reads : List (EdgeLayout.Occurrence σ)) (p : SPt) :
    output reads p = p ∨ ∃ a ∈ reads, a.point = p ∧
      ∃ b ∈ reads, b.key = a.key ∧ output reads p = b.point := by
  unfold output previousRead
  cases first : reads.find? (·.point == p) with
  | none => exact .inl rfl
  | some a =>
    refine .inr ⟨a, List.mem_of_find?_eq_some first,
      beq_iff_eq.mp (List.find?_some (p := fun r : EdgeLayout.Occurrence σ => r.point == p) first), ?_⟩
    simp only [Option.map_some, Option.getD_some]
    cases second : reads.find? (·.key == a.key) with
    | none => exact ⟨a, List.mem_of_find?_eq_some first, rfl, rfl⟩
    | some b =>
      exact ⟨b, List.mem_of_find?_eq_some second,
        beq_iff_eq.mp (List.find?_some (p := fun r : EdgeLayout.Occurrence σ => r.key == a.key) second), rfl⟩

/-- Within a stage the read takes the join, or the transfer takes an
input of a representative. All these points are at the same position. -/
theorem stage_input (reads : List (EdgeLayout.Occurrence σ)) {pos s} (found : stage prm src f reads pos = some s)
    {y : SPt × Into σ SPt} (hy : y ∈ s.points) {x} (hx : x ∈ takes y.2) :
    ∃ a ∈ reads, a.key = pos ∧ a.point = y.1 ∧
      ∃ b ∈ reads, b.key = pos ∧ (x = readInput reads b ∨ x = (b.point, [])) := by
  unfold stage at found
  cases group : reads.filter (·.key == pos) with
  | nil => simp [group] at found
  | cons r rest =>
    have all : ∀ a ∈ r :: rest, a ∈ reads ∧ a.key = pos := by
      intro a ha
      rw [← group] at ha
      exact ⟨(List.mem_filter.mp ha).1, beq_iff_eq.mp (List.mem_filter.mp ha).2⟩
    have rep : ∀ z ∈ (representatives reads (r :: rest)).map (readInput reads),
        ∃ b ∈ reads, b.key = pos ∧ z = readInput reads b := by
      intro z hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      obtain ⟨_, _, chosen⟩ := List.mem_filterMap.mp hb
      obtain ⟨mem, eq⟩ := all b (List.mem_of_find?_eq_some chosen)
      exact ⟨b, mem, eq, rfl⟩
    obtain ⟨hr, er⟩ := all r List.mem_cons_self
    simp only [group, List.head?_cons, Option.bind_eq_bind, Option.bind_some] at found
    split at found
    · cases found
    · rename_i one
      cases found
      cases List.mem_singleton.mp hy
      obtain ⟨b, hb, eb, eq⟩ := rep x (by rw [one]; exact hx)
      exact ⟨r, hr, er, rfl, b, hb, eb, .inl eq⟩
    · cases fork : forkOf prm src f ((r :: rest).map (·.source)) with
      | none => rw [fork] at found; cases found
      | some p =>
        rw [fork, Option.bind_some] at found
        cases rest with
        | nil => cases found
        | cons b bs =>
          simp only [Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero] at found
          cases found
          obtain ⟨hb, eb⟩ := all b (List.mem_cons_of_mem _ List.mem_cons_self)
          rcases List.mem_cons.mp hy with rfl | hy
          · obtain ⟨u, hu, eu, eq⟩ := rep x hx
            exact ⟨b, hb, eb, rfl, u, hu, eu, .inl eq⟩
          · cases List.mem_singleton.mp hy
            exact ⟨r, hr, er, rfl, b, hb, eb, .inr (List.mem_singleton.mp hx)⟩

theorem edge_input {y : SPt × Into σ SPt} (hy : y ∈ fnPointsOnEdges prm sp src f)
    {x} (hx : x ∈ takes y.2) :
    (∃ e ∈ liveEdges prm sp src f, y ∈ (chainOf f (sp.localInvariant f) e).2.1 ∧ x.1 = SPt.of e.src) ∨
    ∃ a ∈ fnReads prm sp src f, a.point = y.1 ∧
      ∃ b ∈ fnReads prm sp src f, b.key = a.key ∧
        (x = readInput (fnReads prm sp src f) b ∨ x = (b.point, [])) := by
  obtain ⟨slot, hs, assigned⟩ := List.mem_filterMap.mp hy
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  rcases raw_slot f (sp.localInvariant f) e slot hs with ⟨before, info, after, kind⟩ | ⟨p, acts, inv, site, kind⟩
  · simp only [assign, kind, Option.some.injEq] at assigned
    subst y
    rw [kind] at hx
    cases List.mem_singleton.mp hx
    exact .inl ⟨e, he, hs, rfl⟩
  · simp only [assign, kind, Option.map_eq_some_iff] at assigned
    obtain ⟨i, found, rfl⟩ := assigned
    obtain ⟨s, hs, member⟩ := List.mem_flatMap.mp (mem_of_lookup _ _ _ found)
    obtain ⟨pos, _, formed⟩ := List.mem_filterMap.mp hs
    obtain ⟨a, ha, ea, key, b, hb, eb, input⟩ := stage_input prm src f (fnReads prm sp src f) formed member hx
    exact .inr ⟨a, ha, key, b, hb, eb.trans ea.symm, input⟩

private theorem zip_right {α β γ : Type} (g : α → β → γ) :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length →
      ∀ y ∈ ys, ∃ x, g x y ∈ xs.zipWith g ys
  | [], [], _, _, h => nomatch h
  | [], _ :: _, eq, _, _ => by simp at eq
  | _ :: _, [], _, _, h => nomatch h
  | x :: xs, b :: ys, eq, y, h => by
    rw [List.zipWith]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x, List.mem_cons_self⟩
    · obtain ⟨a, ha⟩ := zip_right g xs ys (by simpa using eq) y h
      exact ⟨a, List.mem_cons_of_mem _ ha⟩

theorem visit_of_slot (sp : SourceStateParams σ) (f : SourceFn) {e : SymEdge σ} {v p acts i site}
    (mem : (v, Into.invariant p acts i site) ∈ (chainOf f (sp.localInvariant f) e).2.1) :
    ∃ r ∈ occurrences (sp.localInvariant f) (chainOf f (sp.localInvariant f) e),
      r.point = v ∧ r.input = (p, acts) ∧ r.inv = i ∧ r.site = site := by
  let inv := sp.localInvariant f
  let c := chainOf f inv e
  have count : (c.2.1.filterMap readSlot).length = (readPositions inv c.1.passed).length := by
    unfold c chainOf
    cases e.call with
    | none => simpa using walk_count f inv (SPt.of e.src) s!"edge {e.k}" e.passed (SPt.of e.src, e.acts) 0 []
    | some call =>
      let parts := call.after.partition fun | .leave _ => !e.passed.isEmpty | _ => false
      let row := (e.callPoint, Into.continuation (SPt.of e.src) e.acts call.info parts.2)
      have count := walk_count f inv (SPt.of e.src) s!"edge {e.k}" e.passed (e.callPoint, parts.1) 0 [row]
      rw [show [row].filterMap readSlot = [] from rfl, List.length_nil, Nat.zero_add] at count
      exact count
  have slot : (v, (p, acts), i, site) ∈ c.2.1.filterMap readSlot :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  let make := fun (pos : ReadPlan) (point, input, i, site) =>
    ({source := c.1.src, key := (pos, c.1.dst), point, input, inv := i, site} : EdgeLayout.Occurrence σ)
  have size := congrArg List.length (plan_positions c.2.2.1.2 (readPositions inv c.1.passed)
    (c.2.1.filterMap readSlot))
  rw [List.length_map] at size
  obtain ⟨pos, hp⟩ := zip_right make _ _ (count.trans size.symm) _ slot
  exact ⟨_, hp, rfl, rfl, rfl, rfl⟩

theorem initial_rep (reads group : List (EdgeLayout.Occurrence σ))
    (unique : (reads.map (·.point)).Nodup) (sub : ∀ r ∈ group, r ∈ reads)
    {r} (hr : r ∈ group) (direct : previousRead reads r.input.1 = none) :
    r ∈ representatives reads group := by
  let key := inputKey reads
  refine List.mem_filterMap.mpr ⟨key r, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩), ?_⟩
  cases found : group.find? (fun b => key b == key r) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp found r hr)
  | some b =>
    have eq : inputKey reads b = inputKey reads r :=
      beq_iff_eq.mp (List.find?_some (p := fun t => key t == key r) found)
    unfold inputKey at eq
    rw [direct] at eq
    cases prev : previousRead reads b.input.1 with
    | some _ => rw [prev] at eq; cases eq
    | none =>
      rw [prev] at eq
      exact congrArg some (same_of_nodup_map unique b (sub b (List.mem_of_find?_eq_some found))
        r (sub r hr) (Prod.mk.inj eq).2)

theorem stage_takes (reads : List (EdgeLayout.Occurrence σ)) {pos : ReadKey} {x}
    (mem : x ∈ ((representatives reads (reads.filter (·.key == pos))).map (readInput reads))) :
    ∃ s, stage prm src f reads pos = some s ∧ ∃ y ∈ s.points, x ∈ takes y.2 := by
  unfold stage
  dsimp only
  cases group : reads.filter (·.key == pos) with
  | nil => rw [group] at mem; cases mem
  | cons r rest =>
    rw [group] at mem
    have fork : ∃ p, forkOf prm src f ((r :: rest).map (·.source)) = some p := by
      unfold forkOf
      dsimp only
      split <;> split <;> exact ⟨_, rfl⟩
    obtain ⟨p, hp⟩ := fork
    cases rest with
    | nil =>
      have single : representatives reads [r] = [r] := by
        show [inputKey reads r].filterMap (fun k => [r].find? (fun t => inputKey reads t == k)) = _
        simp
      rw [single] at mem
      simp only [single, List.map_cons, List.map_nil, List.head?_cons, Option.bind_eq_bind, Option.bind_some]
      exact ⟨_, rfl, _, List.mem_cons_self, mem⟩
    | cons b bs =>
      simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i eq
        rw [eq] at mem
        cases mem
      · rename_i eq
        rw [eq] at mem
        exact ⟨_, rfl, _, List.mem_cons_self, mem⟩
      · rw [hp, Option.bind_some]
        exact ⟨_, rfl, _, List.mem_cons_self, mem⟩

include settled in
theorem initial_takes {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (_direct : e.call = none)
    {v acts i site} (mem : (v, Into.invariant (SPt.of e.src) acts i site) ∈ (chainOf f (sp.localInvariant f) e).2.1) :
    ∃ y ∈ fnPointsOnEdges prm sp src f, (SPt.of e.src, acts) ∈ takes y.2 := by
  obtain ⟨r, visit, _, input, _⟩ := visit_of_slot sp f mem
  have hr : r ∈ fnReads prm sp src f :=
    List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, visit⟩
  have raw := (fn_tables prm sp src f settled entry).1
  have unique := (occurrence_keys (sp.localInvariant f) (fnChains prm sp src f)).nodup
    ((read_keys _).nodup raw)
  have previous : previousRead (fnReads prm sp src f) r.input.1 = none := by
    rw [input]
    apply no_previous prm sp src f
    change tagClass (SPt.of e.src).tag = 0
    rw [SPt.of_plain (live_at prm sp src f he).2.2]
    exact tagClass_empty
  have rep := initial_rep (fnReads prm sp src f) ((fnReads prm sp src f).filter (·.key == r.key))
    unique (fun _ h => (List.mem_filter.mp h).1) (List.mem_filter.mpr ⟨hr, beq_self_eq_true _⟩) previous
  have eq : readInput (fnReads prm sp src f) r = (SPt.of e.src, acts) := by
    unfold readInput output
    rw [previous, input]
    rfl
  obtain ⟨s, hs, y, hy, take⟩ := stage_takes prm src f (fnReads prm sp src f) (pos := r.key)
    (List.mem_map.mpr ⟨r, rep, eq⟩)
  exact ⟨y, stage_listed prm sp src f raw y (List.mem_flatMap.mpr ⟨s, List.mem_filterMap.mpr
    ⟨r.key, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩), hs⟩, hy⟩), take⟩

/-- The code of a function has the acts of each edge it goes on by, where every
point an edge arrives at is in its table. -/
theorem live_listed {sig : EntrySig σ} (entry : sp.entry f = some sig)
    (into : ∀ e ∈ liveEdges prm sp src f, ∃ i, (SPt.of e.dst, i) ∈ (buildFn prm sp src f settled).table)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) : ∃ acts, Begins e acts ∧
      Listed (buildFn prm sp src f settled).table (buildFn prm sp src f settled).nexts (SPt.of e.src, acts) := by
  have table := buildFn_table prm sp src f settled entry
  have chainIn : ∀ x ∈ (chainOf f (sp.localInvariant f) e).2.1,
      (∀ points, EdgeLayout.assign points x = some x) → x ∈ (buildFn prm sp src f settled).table := by
    intro x hx kept
    rw [table]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    exact List.mem_filterMap.mpr ⟨x, List.mem_flatMap.2 ⟨chainOf f (sp.localInvariant f) e,
      List.mem_map.2 ⟨e, he, rfl⟩, hx⟩, kept _⟩
  cases called : e.call with
  | some c =>
    obtain ⟨leaves, after, shape⟩ : ∃ leaves after, chainOf f (sp.localInvariant f) e =
        (e, passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" (e.callPoint, leaves) e.passed 0
          [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]) :=
      ⟨_, _, by unfold chainOf; rw [called]⟩
    obtain ⟨new, list, _⟩ :=
      passChain_facts f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" e.passed (e.callPoint, leaves) 0
        [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]
    refine ⟨e.acts, begins_own e, .inl ⟨(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after),
      chainIn _ ?_ (fun _ => rfl), List.mem_singleton.2 rfl⟩⟩
    rw [shape, list]
    simp
  | none =>
    have shape : chainOf f (sp.localInvariant f) e =
        (e, passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, e.acts) e.passed 0 []) := by
      unfold chainOf
      rw [called]
    rcases passChain_takes f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" e.passed (SPt.of e.src, e.acts) 0 []
      with last | ⟨v, now, i, site, mem, begins⟩
    · refine ⟨e.acts, begins_own e, ?_⟩
      have last : (chainOf f (sp.localInvariant f) e).2.2.1 = (SPt.of e.src, e.acts) := by rw [shape]; exact last
      rw [← last]
      obtain ⟨good, _, dcaller, later⟩ := live_arrives prm sp src f e he
      obtain ⟨i, mem⟩ := into e he
      -- The header an edge passes is a function of where it arrives.
      have alike : ∀ e' ∈ liveEdges prm sp src f, e'.dst = e.dst → headerOf e.passed = headerOf e'.passed := by
        intro e' he' same
        have a : headerOf e.passed = entryLoop f.body e.dst.pos e.dst.phase := good.1
        have b : headerOf e'.passed = entryLoop f.body e'.dst.pos e'.dst.phase :=
          (live_arrives prm sp src f e' he').1.1
        rw [a, b, same]
      rcases machine_entry prm sp src f settled entry dcaller mem with
        same | ⟨q, part, hq, found, e', he', dst, headed, _⟩ | ⟨r, is, eq, e', he', dst, headed⟩
      · exact absurd same (entry_later (g := f) rfl good.2 later)
      · have hp := List.mem_filterMap.2 ⟨q, hq, found⟩
        rcases headerPart_takes prm sp src f settled found he ((alike e' he' dst).trans headed) with
          ⟨info, ht⟩ | taken
        · refine .inl ⟨(({ fn := f.name, pos := q, tag := "header" } : SPt),
            (.header (chainOf f (sp.localInvariant f) e).2.2.1.1 (chainOf f (sp.localInvariant f) e).2.2.1.2 info :
              Into σ SPt)), ?_, List.mem_singleton.2 rfl⟩
          rw [table]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨part, hp, ht⟩)))
        · refine .inr ⟨EdgeLayout.nexts (fnReads prm sp src f) part.2.1, ?_, ?_⟩
          · rw [buildFn_nexts prm sp src f settled entry]
            exact List.mem_map.2 ⟨part, hp, rfl⟩
          · rw [last] at taken ⊢
            exact direct_back prm sp src f (by
              rw [SPt.of_plain (live_at prm sp src f he).2.2]
              exact tagClass_empty) [] _ taken
      · refine .inl ⟨r.1, ?_, joined_takes prm sp src f is he rfl ((alike e' he' dst).trans headed) last⟩
        rw [eq]
        exact mem
    · obtain ⟨y, hy, take⟩ := initial_takes prm sp src f settled entry he called
        (v := v) (acts := now) (i := i) (site := site) (by rw [shape]; exact mem)
      refine ⟨now, ⟨begins, fun nil => ?_⟩, .inl ⟨y, ?_, take⟩⟩
      · rw [nil] at mem
        simp [passChain] at mem
      · rw [table]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ hy)))

/-- The code of a function has the acts of each edge that ends its
activation. -/
theorem exit_listed {sig : EntrySig σ} (entry : sp.entry f = some sig) {e : SymEdge σ}
    (he : e ∈ exitEdges prm sp src f) :
    Listed (buildFn prm sp src f settled).table (buildFn prm sp src f settled).nexts (SPt.of e.src, e.acts) := by
  have exits : e.exit.isSome := by
    have := (List.mem_filter.1 he).1
    rw [fnEdges_eq] at this
    exact (List.mem_filter.1 this).2
  obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 exits
  have whole : ∀ r, e.exitPoints = some r → ∀ y ∈ r.1, y ∈ (buildFn prm sp src f settled).table := by
    intro r found y hy
    rw [buildFn_table prm sp src f settled entry]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_filterMap.2 ⟨e, he, found⟩, hy⟩)
  unfold SymEdge.exitPoints at whole
  rw [ex, Option.map_some] at whole
  cases called : e.call with
  | none =>
    refine .inl ⟨({ SPt.of e.src with tag := s!"exit {e.k}" }, .step (SPt.of e.src) e.acts), whole _ rfl _ ?_,
      List.mem_singleton.2 rfl⟩
    rw [called]
    exact List.mem_cons_self
  | some c =>
    refine .inl ⟨(e.callPoint, .continuation (SPt.of e.src) e.acts c.info []), whole _ rfl _ ?_,
      List.mem_singleton.2 rfl⟩
    rw [called]
    exact List.mem_cons_self

end Function

end Kernel.DescribeProof.Formed
