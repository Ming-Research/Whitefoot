import Whitefoot.DescribeProof.RootTypes.Backed
import Whitefoot.DescribeProof.StartsPrecede
import Whitefoot.DescribeProof.TransfersFormed

/-!
# The body of a loop in the symbolic code (part L8, #2183)

`InLoop q p` says by position that the point `p` is in the body of the loop
with the header `q`. For shared reads `InBody` also checks every visiting
edge. The code comes to a point of the body from the body or
from the header (`body_edge`), and goes back to the header from the body alone
(`next_edge`), because no edge gets inside a statement but from it (`Inside`)
and a loop statement's own edge passes its header (`loop_row`). So the state at
the header and at each point of the body has what the state entering the loop
has (`body_grows`), and so has the state entering an inner loop
(`body_entering`).
-/

namespace Kernel.DescribeProof.Formed

open RootsLive StateProof

variable {σ : StateSetting}

/-! ## A loop statement's own edge -/

theorem early5 : (leavePhase 0 ≤ 5) = False := eq_false (by decide)

theorem mkEdge_passed {f : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {call : Option (SymCall σ)} {owns : List (String × String)} {e : SymEdge σ}
    (h : e ∈ mkEdge f pt established k q acts call owns) :
    ∃ a, q = some a ∧ e.passed = (throughCompletion f.body pt.pos pt.phase a).2 := by
  unfold mkEdge at h
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, mem, eq⟩ := List.mem_map.1 h
  cases q with
  | none => cases mem
  | some a =>
    have mem : ((pos, phase), passed) = throughCompletion f.body pt.pos pt.phase a := List.mem_singleton.1 mem
    refine ⟨a, rfl, ?_⟩
    rw [← mem, ← eq]
    cases call <;> rfl

/-- Entering an ordinary loop's body passes the loop's header first. -/
theorem enter_passes {body : List Tree} {pos : SPos} {fuel : Nat} {a : Arrival}
    (loop : isLoopBody body (pos ++ [0]) = true) (h : resumeCore body (fuel + 1) true (pos ++ [0]) 0 = some a) :
    headerOf a.2 = some pos := by
  have own : ∀ rest, headerOf ([Passed.header (pos ++ [0]).dropLast] ++ rest) = some pos := by
    intro rest
    simp [headerOf]
  have kept : ∀ (r : Option Arrival) (rest : List Passed),
      (r.map fun (t, more) => (t, [Passed.header (pos ++ [0]).dropLast] ++ rest ++ more)) = some a →
        headerOf a.2 = some pos := by
    intro r rest eq
    obtain ⟨⟨t, more⟩, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    show headerOf ([Passed.header (pos ++ [0]).dropLast] ++ rest ++ more) = some pos
    rw [List.append_assoc]
    exact own _
  rw [resumeCore] at h
  cases block : blockAt body (pos ++ [0]) with
  | none => simp [block] at h
  | some ss =>
    simp only [block, loop, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | exact kept _ _ h
      | (cases h; exact own _)
      | (cases h; exact own [])
      | cases h

/-- A loop statement has one edge at its first phase, which passes its header,
and none at the phase that makes a starting call's join. -/
theorem loop_row {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
    {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src f pt) (first : pt.phase = 0 ∨ pt.phase = 5)
    (kind : prodAt f.body pt.pos = some "loop_stmt" ∨ prodAt f.body pt.pos = some "for_stmt") :
    pt.phase = 0 ∧ headerOf e.passed = some pt.pos := by
  have isLoop : prodAt f.body pt.pos = some "loop_stmt" → isLoopBody f.body (pt.pos ++ [0]) = true := by
    intro loop
    unfold prodAt at loop
    obtain ⟨s, at', prod⟩ := Option.map_eq_some_iff.1 loop
    simp [isLoopBody, at', prod]
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at first kind isLoop ⊢
  unfold symEdgesOf at he
  dsimp only at he
  cases at' : stmtAt f.body pos with
  | none =>
    rw [at'] at he
    cases he
  | some s0 =>
    have prod : s0.stmt.prod = "loop_stmt" ∨ s0.stmt.prod = "for_stmt" := by
      unfold prodAt at kind
      simpa only [at', Option.map_some, Option.some.injEq] using kind
    rw [at'] at he
    have moved : partMove? (scopeAt f pos) s0.stmt = none := by
      rcases prod with prod | prod <;> simp [partMove?, endedOwners, rowExprs, prod]
    have test : testKind? s0.stmt = none := by
      rcases prod with prod | prod <;> simp [testKind?, valueForm?, prod]
    rcases first with rfl | rfl
    · have listed : listStage? prm src f.name s0.stmt 0 = none := by
        rcases prod with prod | prod <;> simp [listStage?, prod]
      simp only [listed, moved] at he
      refine ⟨rfl, ?_⟩
      rcases prod with prod | prod
      · simp only [stmtEdges, early0, test, prod, Option.getD_none, ↓reduceIte] at he
        obtain ⟨a, enter, passed⟩ := mkEdge_passed he
        rw [passed]
        dsimp only
        rw [stays at' (.inr ⟨0, enter⟩)]
        exact enter_passes (isLoop (by unfold prodAt; rw [at']; exact congrArg some prod)) enter
      · simp only [stmtEdges, early0, test, prod, Option.getD_none, ↓reduceIte] at he
        repeat' split at he
        all_goals first
          | (cases he; done)
          | (obtain ⟨a, enter, passed⟩ := mkEdge_passed he
             cases enter
             rw [passed]
             dsimp only
             rw [stays_here at']
             simp [headerOf])
    · exfalso
      have listed : listStage? prm src f.name s0.stmt 5 = none := by
        rcases prod with prod | prod <;> simp [listStage?, prod]
      have spawned : spawnBinding? s0.stmt = none := by
        have same : s0.stmt.stmt = s0.stmt := RootTypes.stmt_same (by rcases prod with prod | prod <;> rw [prod] <;> decide)
        unfold spawnBinding?
        rw [same]
        rcases prod with prod | prod <;> simp [prod]
      simp only [listed, moved] at he
      rcases prod with prod | prod <;>
        simp [stmtEdges, early5, test, prod, spawned] at he

/-! ## The points of the body -/

/-- The point `p` is in the body of the loop with the header `q`: at a point
inside the loop statement, at one of the statement's own phases after its
first, or at an invariant statement after the header. The points before the
header, on the way from the statement's first phase, are not, nor are the ends
of an activation. -/
def InLoop (q p : SPt) : Prop :=
  p.fn = q.fn ∧ q.pos <+: p.pos ∧ tagClass p.tag ≠ 5 ∧
    (p.pos = q.pos → p ≠ q ∧ ((p.phase ≠ 0 ∧ p.phase ≠ 5) ∨ tagClass p.tag = 4))

theorem InLoop.ne {q p : SPt} (h : InLoop q p) : p ≠ q := fun eq => (h.2.2.2 (congrArg SPt.pos eq)).1 eq

section Function

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

theorem InLoop.inside {q : SPos} {y : SPt} (h : InLoop (headerPt f q) y) (plain : tagClass y.tag ≠ 4) :
    Inside q y.pos y.phase :=
  ⟨h.2.1, fun eq => (h.2.2.2 eq).2.resolve_right plain⟩

theorem loop_odd {body : List Tree} {q : SPos}
    (kind : prodAt body q = some "loop_stmt" ∨ prodAt body q = some "for_stmt") : q.length % 2 = 1 := by
  unfold prodAt at kind
  cases at' : stmtAt body q with
  | none => simp [at'] at kind
  | some s => exact stmtAt_length q body s at'

/-- A function's first point is inside no statement. -/
theorem entry_not_inside {q : SPos} (odd : q.length % 2 = 1) :
    ¬ Inside q (entryOf f).pos (entryOf f).phase := by
  have ne : q ≠ [] := by
    rintro rfl
    simp at odd
  intro h
  unfold entryOf entryWith at h
  split at h
  · rename_i pos phase passed found
    have h : Inside q pos 0 := h
    exact ne (List.prefix_nil.1 (resume_in _ _ _ _ _ found ⟨h.1, fun eq => absurd rfl (h.2 eq).1⟩))
  · have h : Inside q [0] 0 := h
    rcases List.prefix_concat_iff.1 (show q <+: [] ++ [0] from h.1) with eq | under
    · exact (h.2 eq.symm).1 rfl
    · exact ne (List.prefix_nil.1 under)

/-- The points of an edge's walk are where its source is. -/
theorem walk_shape {e : SymEdge σ} (caller : e.src.caller = none) {x : SPt} (h : x = SPt.of e.src ∨ OnWalk e x) :
    x.fn = e.src.fn ∧ x.pos = e.src.pos ∧ x.phase = e.src.phase ∧ tagClass x.tag ≠ 4 ∧ tagClass x.tag ≠ 5 := by
  rcases h with rfl | on
  · rw [SPt.of_plain caller]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> (show tagClass "" ≠ _; rw [tagClass_empty]; decide)
  · have class_ := on.class
    obtain ⟨t, rfl, _⟩ := on
    rw [SPt.of_plain caller] at class_ ⊢
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> (rcases class_ with c | c <;> rw [c] <;> decide)

/-- An edge that arrives inside a loop, but for the loop statement's own, comes
from the loop's body. -/
theorem inside_source {q : SPos} (kind : prodAt f.body q = some "loop_stmt" ∨ prodAt f.body q = some "for_stmt")
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (within : Inside q e.dst.pos e.dst.phase)
    (other : headerOf e.passed ≠ some q ∨ entersOwn e q = false) {x : SPt} (from_ : x = SPt.of e.src ∨ OnWalk e x) :
    InLoop (headerPt f q) x := by
  obtain ⟨here, fn, caller⟩ := live_at _ _ _ f he
  obtain ⟨fn', pos, phase, four, five⟩ := walk_shape caller from_
  have under := (live_enters _ _ _ f he).inside q (loop_odd kind) within
  refine ⟨fn'.trans fn, by rw [pos]; exact under, five, fun eq => ⟨fun same => ?_, .inl ?_⟩⟩
  · rw [same] at four
    exact four tagClass_header
  · have at' : e.src.pos = q := pos.symm.trans eq
    rw [phase]
    refine Classical.byContradiction fun no => ?_
    have first : e.src.phase = 0 ∨ e.src.phase = 5 := by omega
    obtain ⟨zero, passes⟩ := loop_row here first (by rw [at']; exact kind)
    rcases other with ne | own
    · exact ne (by rw [passes, at'])
    · simp [entersOwn, at', zero] at own

/-- An edge that passes the header of the loop at `q` arrives inside the
loop. -/
theorem header_inside {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {q : SPos}
    (passes : headerOf e.passed = some q) : Inside q e.dst.pos e.dst.phase := by
  have loop : entryLoop f.body e.dst.pos e.dst.phase = some q :=
    (live_arrives _ _ _ f e he).1.1.symm.trans passes
  rcases entryLoop_cases loop with ⟨_, pos, phase⟩ | ⟨_, pos, phase, _⟩ | ⟨_, j, _, _, _, pos, _⟩
  · exact ⟨by rw [pos]; exact List.prefix_refl _, fun _ => by rw [phase]; decide⟩
  · exact ⟨by rw [pos]; exact List.prefix_refl _, fun _ => by rw [phase]; decide⟩
  · refine ⟨⟨[0] ++ [j], by rw [pos, List.append_assoc]⟩, fun eq => ?_⟩
    have len := congrArg List.length (pos.symm.trans eq)
    simp only [List.length_append, List.length_singleton] at len
    omega

/-- What is inside a statement is inside those around it. -/
theorem Inside.outer {q q' pos : SPos} {phase : Nat} (under : q <+: q') (h : Inside q' pos phase) :
    Inside q pos phase := by
  refine ⟨under.trans h.1, fun eq => h.2 ?_⟩
  have back : q' <+: q := by rw [← eq]; exact h.1
  rw [eq]
  exact under.eq_of_length_le back.length_le

theorem part_kind {q : SPos} {part : HeaderPart σ} (found : fnHeaderPart prm sp src f settled q = some part) :
    prodAt f.body q = some "loop_stmt" ∨ prodAt f.body q = some "for_stmt" := by
  obtain ⟨e0, he0, _, passes, _⟩ := headerPart_full found
  exact header_kind ((live_arrives _ _ _ f e0 he0).1.1.symm.trans passes)

/-- A shared read is in the body only when all its visitors are in it. -/
def InPart (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (q x : SPt) :=
  InLoop q x ∧ (tagClass x.tag = 3 → Supports prm sp src f x
    (fun e => ∀ z, z = SPt.of e.src ∨ OnWalk e z → InLoop q z))

theorem InPart.of_supported {q x : SPt} (h : Supports prm sp src f x
    (fun e => ∀ z, z = SPt.of e.src ∨ OnWalk e z → InLoop q z)) : InPart prm sp src f q x := by
  obtain ⟨_, _, on, each⟩ := h.some
  exact ⟨each _ on, fun _ => h⟩

/-- A point of a loop's body takes its state from the body or from the header. -/
theorem body_taken {sig : EntrySig σ} (entry : sp.entry f = some sig) {q : SPos}
    (kind : prodAt f.body q = some "loop_stmt" ∨ prodAt f.body q = some "for_stmt") {y x : SPt} {i : Into σ SPt}
    {acts : List (Act σ)} (body : InPart prm sp src f (headerPt f q) y) (mem : (y, i) ∈ (buildFn prm sp src f settled).table)
    (taken : (x, acts) ∈ takes i) : x = headerPt f q ∨ InPart prm sp src f (headerPt f q) x := by
  have within := body.1
  have odd := loop_odd kind
  have ne : q ≠ [] := by
    rintro rfl
    simp at odd
  have deps : x ∈ i.deps := by
    have here := taken_incoming taken
    cases i with
    | join j fk is => exact List.mem_cons_of_mem _ here
    | _ => exact here
  have shape := within
  obtain ⟨fn, under, five, own⟩ := shape
  -- A point of the header's part of a loop in the loop, or of the loop.
  have header : ∀ {q' : SPos} {z : SPt}, tagClass z.tag = 4 → z.fn = f.name → z.pos = q' → q <+: q' →
      z = headerPt f q ∨ InPart prm sp src f (headerPt f q) z := by
    intro q' z four named pos over
    by_cases same : z = headerPt f q
    · exact .inl same
    · exact .inr ⟨⟨named, by rw [pos]; exact over, by rw [four]; decide, fun _ => ⟨same, .inr four⟩⟩,
        by intro h; rw [four] at h; cases h⟩
  -- A point of the walk that `y` is on.
  have walks : ∀ {e : SymEdge σ}, e.src.caller = none → OnWalk e y → (x = SPt.of e.src ∨ OnWalk e x) →
      InLoop (headerPt f q) x := by
    intro e caller on from_
    obtain ⟨fnY, posY, phaseY, fourY, _⟩ := walk_shape caller (.inr on)
    obtain ⟨fnX, posX, phaseX, fourX, fiveX⟩ := walk_shape caller from_
    have posn : x.pos = y.pos := posX.trans posY.symm
    refine ⟨fnX.trans (fnY.symm.trans fn), by rw [posn]; exact under, fiveX, fun eq => ⟨fun same => ?_, .inl ?_⟩⟩
    · rw [same] at fourX
      exact fourX tagClass_header
    · rw [phaseX, ← phaseY]
      exact (own (posn.symm.trans eq)).2.resolve_right fourY
  rcases table_cases entry mem with ⟨_, eq⟩ | mem' | ⟨eq, _⟩ | edge | ⟨q', part, _, found, mem'⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, he, at'⟩
  · subst eq
    cases taken
  · exfalso
    obtain ⟨new, list, keys, _⟩ :=
      passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
        (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
    unfold entryChain at mem'
    rw [list, List.nil_append] at mem'
    obtain ⟨n, _, at'⟩ := keys _ mem'
    have pos : y.pos = [] := congrArg SPt.pos at'
    rw [pos] at under
    exact ne (List.prefix_nil.1 under)
  · exfalso
    have caller : (entryOf f).caller = none := by unfold entryOf entryWith; split <;> rfl
    have inside := within.inside (by rw [eq, tag_of caller]; decide)
    rw [eq, SPt.of_plain caller] at inside
    exact entry_not_inside odd inside
  · by_cases three : tagClass y.tag = 3
    · exact .inr (InPart.of_supported (supports_step entry (body.2 three)
        (by intro empty; rw [empty, tagClass_empty] at three; cases three) edge (taken_incoming taken)))
    rcases edge_input prm sp src f edge (x := (x, acts)) taken with ⟨e, he, raw, origin⟩ | ⟨a, ha, point, _⟩
    · have caller := (live_at _ _ _ f he).2.2
      have on : OnWalk e y := onWalk_of_key (f := f) (inv := sp.localInvariant f) (List.mem_map.2 ⟨_, raw, rfl⟩)
      change x = SPt.of e.src at origin
      exact .inr ⟨walks caller on (.inl origin), by intro h; rw [origin, tag_of caller] at h; cases h⟩
    · change a.point = y at point
      exact absurd (point ▸ read_class ha : tagClass y.tag = 3) three
  · obtain ⟨e0, he0, owns, passes, rest, info, shape, _⟩ := headerPart_full found
    have source : e0.src.pos = q' := by
      unfold entersOwn at owns
      exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 owns).1
    rw [shape] at mem'
    obtain ⟨headDeps, headLast⟩ :=
      passChain_within (σ := σ) f (sp.localInvariant f) (headerPt f q') "header" rest (headerPt f q', [])
    have key : ∀ z, (z = headerPt f q' ∨ z ∈ (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q') "header"
        (headerPt f q', []) rest 0 []).1.map (·.1)) → tagClass z.tag = 4 ∧ z.fn = f.name ∧ z.pos = q' := by
      intro z at'
      rcases at' with rfl | mem
      · exact ⟨tagClass_header, rfl, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 mem
        obtain ⟨new, list, keys, _⟩ :=
          passChain_facts (σ := σ) f (sp.localInvariant f) (headerPt f q') "header" rest (headerPt f q', []) 0 []
        rw [list, List.nil_append] at hw
        obtain ⟨n, _, eq⟩ := keys w hw
        rw [eq]
        exact ⟨tagClass_headerInvariant n, rfl, rfl⟩
    rcases List.mem_append.1 mem' with mem' | mem'
    · rcases List.mem_cons.1 mem' with same | mem'
      · have is : i = _ := congrArg Prod.snd same
        have at' : y = headerPt f q' := congrArg Prod.fst same
        rw [is] at taken
        have from_ := (last_from he0 (List.mem_singleton.1 taken)).imp_left (·.1)
        obtain ⟨_, named, caller⟩ := live_at _ _ _ f he0
        obtain ⟨fnX, posX, _, _, fiveX⟩ := walk_shape caller from_
        have posn : x.pos = y.pos := by rw [posX, source, at']
        have orig := List.mem_singleton.1 taken
        rw [own_end he0 owns passes] at orig
        have srcEq : x = SPt.of e0.src := congrArg Prod.fst orig
        refine .inr ⟨⟨fnX.trans named, by rw [posn]; exact under, fiveX, fun eq => absurd ?_ within.ne⟩,
          by intro h; rw [srcEq, tag_of caller] at h; cases h⟩
        have at'' : q' = q := by rw [← source, ← posX]; exact eq
        rw [at', at'']
      · obtain ⟨_, _, pos⟩ := key y (.inr (List.mem_map.2 ⟨_, mem', rfl⟩))
        obtain ⟨four, fn', pos'⟩ := key x (headDeps _ mem' x deps)
        exact header four fn' pos' (by rw [← pos]; exact under)
    · have same := List.mem_singleton.1 mem'
      have is : i = _ := congrArg Prod.snd same
      have at' : y = SPt.of e0.dst := congrArg Prod.fst same
      rw [is] at taken
      have from_ : x = _ := congrArg Prod.fst (List.mem_singleton.1 taken)
      obtain ⟨four, fn', pos'⟩ := key x (by rw [from_]; exact headLast)
      have caller := (live_arrives _ _ _ f e0 he0).2.2.1
      have inside := within.inside (by rw [at', tag_of caller]; decide)
      rw [at', SPt.of_plain caller] at inside
      exact header four fn' pos' (by rw [← source]; exact (live_enters _ _ _ f he0).inside q odd inside)
  · have at' : y = SPt.of t := by rw [← joined_key prm src f _ found, eq]
    obtain ⟨e, he, dst, passes, last⟩ := joined_last found (x, acts) (by rw [eq]; exact taken)
    have caller := (live_arrives _ _ _ f e he).2.2.1
    have inside := within.inside (by rw [at', ← dst, tag_of caller]; decide)
    rw [at', ← dst, SPt.of_plain caller] at inside
    apply Or.inr
    apply InPart.of_supported
    rw [show x = (edgeEnd prm sp src f e).1 from congrArg Prod.fst last]
    refine (supports_end entry he).map ?_
    rintro u hu ⟨dst', _⟩ z on
    have headed := (live_arrives _ _ _ f u hu).1.1
    rw [dst', ← (live_arrives _ _ _ f e he).1.1, passes] at headed
    exact inside_source kind hu (by rw [dst']; exact inside) (.inl (by rw [headed]; simp)) on
  · rcases at' with ⟨eq, _, _, _, is⟩ | ⟨ends, _⟩
    · rw [is] at taken
      have caller := (edge_at _ _ _ f (exit_edge he).1).2.2.1
      have origin : x = SPt.of e.src := congrArg Prod.fst (List.mem_singleton.1 taken)
      exact .inr ⟨walks caller ⟨_, eq, .inl rfl⟩ (.inl origin), by intro h; rw [origin, tag_of caller] at h; cases h⟩
    · exact absurd ends five

/-- A header in a loop, or the loop's own, takes a further iteration's input
from the loop's body. -/
theorem body_next {sig : EntrySig σ} (entry : sp.entry f = some sig) {q : SPos}
    (kind : prodAt f.body q = some "loop_stmt" ∨ prodAt f.body q = some "for_stmt") {y x : SPt}
    {ins : List (SPt × List (Act σ))} {acts : List (Act σ)}
    (within : y = headerPt f q ∨ InLoop (headerPt f q) y) (mem : (y, ins) ∈ (buildFn prm sp src f settled).nexts)
    (taken : (x, acts) ∈ ins) : y.fn = f.name ∧ InPart prm sp src f (headerPt f q) x := by
  rw [buildFn_nexts prm sp src f settled entry] at mem
  obtain ⟨part, hp, eq⟩ := List.mem_map.1 mem
  obtain ⟨q', _, found⟩ := List.mem_filterMap.1 hp
  obtain ⟨_, _, _, _, _, _, _, at', inputs, _⟩ := headerPart_full found
  have key : part.2.1.1 = y := congrArg Prod.fst eq
  have list : (EdgeLayout.nexts (fnReads prm sp src f) part.2.1).2 = ins := congrArg Prod.snd eq
  rw [← list] at taken
  obtain ⟨z, hz, same⟩ := back_origin _ _ _ _ taken
  obtain ⟨e, he, owns, passes, rfl⟩ := inputs z hz
  have at' : y = headerPt f q' := key.symm.trans at'
  have under : q <+: q' := by
    rcases within with same | within
    · have pos : q' = q := congrArg SPt.pos (at'.symm.trans same)
      rw [pos]
      exact List.prefix_refl _
    · have over := within.2.1
      rw [at'] at over
      exact over
  refine ⟨by rw [at'], ?_⟩
  have endEq : x = (edgeEnd prm sp src f e).1 := congrArg Prod.fst same
  have inside := (header_inside he passes).outer under
  have other : headerOf e.passed ≠ some q ∨ entersOwn e q = false := by
    by_cases eq : q' = q
    · rw [← eq]; exact .inr owns
    · exact .inl fun h => eq (Option.some.inj (passes.symm.trans h))
  by_cases three : tagClass x.tag = 3
  · apply InPart.of_supported
    rw [endEq]
    refine (supports_end entry he).map ?_
    rintro u hu ⟨dst, ends⟩ z on
    refine inside_source kind hu (by rw [dst]; exact inside) ?_ on
    by_cases headed : headerOf u.passed = some q
    · apply Or.inr
      cases own : entersOwn u q with
      | false => rfl
      | true =>
        have eq := endEq.trans (congrArg Prod.fst ends.symm)
        unfold edgeEnd EdgeLayout.finish at eq
        rw [own_end hu own headed] at eq
        have caller := (live_at _ _ _ f hu).2.2
        change x = EdgeLayout.output _ (SPt.of u.src) at eq
        rw [output_untagged prm sp src f (p := SPt.of u.src) (by rw [tag_of caller]; decide)] at eq
        rw [eq, tag_of caller] at three
        cases three
    · exact .inl headed
  · refine ⟨inside_source kind he inside other ?_, fun h => absurd h three⟩
    let last := (chainOf f (sp.localInvariant f) e).2.2.1
    change x = EdgeLayout.output (fnReads prm sp src f) last.1 at endEq
    rcases output_origin (fnReads prm sp src f) last.1 with fixed | ⟨_, _, _, b, hb, _, out⟩
    · exact (last_from he (show (x, last.2) = last from Prod.ext (endEq.trans fixed) rfl)).imp_left (·.1)
    · exact absurd (by rw [endEq, out]; exact read_class hb : tagClass x.tag = 3) three

theorem header_point {sig : EntrySig σ} (entry : sp.entry f = some sig) {y e : SPt} {acts : List (Act σ)}
    {h : HeaderInfo} (mem : (y, .header e acts h) ∈ (buildFn prm sp src f settled).table) :
    ∃ q, y = headerPt f q ∧ (prodAt f.body q = some "loop_stmt" ∨ prodAt f.body q = some "for_stmt") := by
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | ⟨e, he, mem⟩ | ⟨q, part, _, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
  · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) _ _ _ _ _ mem
    cases eq
  · cases eq
  · rcases edge_row entry edge with ⟨_, _, _, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
  · refine ⟨q, ?_, part_kind found⟩
    obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · exact congrArg Prod.fst same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [eq] at is <;> cases is
  · cases eq
  · cases eq

/-- An entry is at no statement's position. -/
theorem entry_position {sig s : EntrySig σ} (entry : sp.entry f = some sig) {y : SPt}
    (mem : (y, .entry s) ∈ (buildFn prm sp src f settled).table) : y.pos = [] := by
  rcases table_cases entry mem with ⟨rfl, _⟩ | mem | ⟨_, _, _, eq⟩ | ⟨e, he, mem⟩ | ⟨q, part, _, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · rfl
  · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) _ _ _ _ _ mem
    cases eq
  · cases eq
  · rcases edge_row entry edge with ⟨_, _, _, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
  · obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [eq] at is <;> cases is
  · cases eq
  · cases eq

end Function

end Kernel.DescribeProof.Formed

namespace Kernel.DescribeProof.Headers

open StateProof FormsProof _root_.Kernel.DescribeProof.Formed RootsLive

variable {R : Reader} {src : SourceProgram}

/-! ## The body in the program's code -/

/-- A header of the program's code is at a loop statement of its function. -/
theorem loop_header (reads : R.Reads src) {q e : SPt} {eacts : List (Act (R.setting src))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) :
    ∃ f ∈ (R.source src).fns, ∃ pos, q = headerPt f pos ∧
      (prodAt f.body pos = some "loop_stmt" ∨ prodAt f.body pos = some "for_stmt") := by
  obtain ⟨f, hf, _, mem⟩ := in_function reads into fun same => by cases same
  obtain ⟨settled, table, _, _⟩ := part_nexts R src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  rw [table] at mem
  exact ⟨f, hf, header_point entry mem⟩

def InBody (R : Reader) (src : SourceProgram) (q x : SPt) :=
  InLoop q x ∧ ∀ f ∈ (R.source src).fns, q.fn = f.name →
    InPart (R.params src) (R.stateParams src) (R.source src) f q x

theorem InBody.ne {q x : SPt} (h : InBody R src q x) : x ≠ q := h.1.ne

theorem inBody_of_part (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {q x : SPt} (key : q.fn = f.name) (h : InPart (R.params src) (R.stateParams src) (R.source src) f q x) :
    InBody R src q x := by
  refine ⟨h.1, ?_⟩
  intro g hg named
  obtain rfl := function_same reads hg hf (named.symm.trans key)
  exact h

/-- The code comes to a point of a loop's body from the body or from the
header. -/
theorem body_edge (reads : R.Reads src) {q e : SPt} {eacts : List (Act (R.setting src))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) {p r : SPt} (edge : R.EdgeTo src p r)
    (within : InBody R src q r) : p = q ∨ InBody R src q p := by
  obtain ⟨f, hf, pos, rfl, kind⟩ := loop_header reads into
  rcases edge with inc | ⟨acts, next⟩
  · by_cases unset : SymCode.into (R.symbolic src) r = .step r []
    · rw [unset] at inc
      rw [show p = r from List.mem_singleton.1 inc]
      exact .inr within
    · obtain ⟨g, hg, named, mem⟩ := in_function reads rfl unset
      obtain ⟨settled, table, _, _⟩ := part_nexts R src g
      obtain ⟨sig, entry, _⟩ := reads.entry g hg
      rw [table] at mem
      have same := function_same reads hg hf (named.symm.trans within.1.1)
      subst same
      obtain ⟨acts, taken⟩ := incoming_taken inc
      exact (body_taken entry kind (within.2 f hf rfl) mem taken).imp_right (inBody_of_part reads hf rfl)
  · obtain ⟨ins, mem, taken⟩ := next_listed next
    rw [symbolic_nexts] at mem
    obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨settled, _, _, nexts⟩ := part_nexts R src g
    obtain ⟨sig, entry, _⟩ := reads.entry g hg
    rw [nexts] at mem
    obtain ⟨_, _, _, at', _⟩ := next_from entry mem taken
    have same := function_same reads hg hf ((congrArg SPt.fn at').symm.trans within.1.1)
    subst same
    exact .inr (inBody_of_part reads hf rfl (body_next entry kind (.inr within.1) mem taken).2)

/-- A further iteration comes from the loop's body. -/
theorem next_edge (reads : R.Reads src) {q e : SPt} {eacts : List (Act (R.setting src))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) {p : SPt} {acts : List (Act (R.setting src))}
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) : InBody R src q p := by
  obtain ⟨f, hf, pos, rfl, kind⟩ := loop_header reads into
  obtain ⟨ins, mem, taken⟩ := next_listed next
  rw [symbolic_nexts] at mem
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨settled, _, _, nexts⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [nexts] at mem
  obtain ⟨_, _, _, at', _⟩ := next_from entry mem taken
  have same := function_same reads hg hf (congrArg SPt.fn at').symm
  subst same
  exact inBody_of_part reads hf rfl (body_next entry kind (.inl rfl) mem taken).2

/-- An activation does not begin in a loop's body. -/
theorem entry_outside (reads : R.Reads src) {q e : SPt} {eacts : List (Act (R.setting src))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) {p : SPt} {s : EntrySig (R.setting src)}
    (enters : SymCode.into (R.symbolic src) p = .entry s) : ¬ InBody R src q p := by
  intro within
  obtain ⟨f, hf, pos, rfl, kind⟩ := loop_header reads into
  obtain ⟨g, hg, _, mem⟩ := in_function reads enters fun same => by cases same
  obtain ⟨settled, table, _, _⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [table] at mem
  have under := within.1.2.1
  rw [entry_position entry mem] at under
  have odd := loop_odd kind
  have none_ : pos = [] := List.prefix_nil.1 under
  rw [none_] at odd
  simp at odd

/-! ## What the states of the body have -/

/-- The state at the header and at each point of the body has what the state
entering the loop has. -/
theorem body_grows (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {q e : SPt}
    {eacts : List (Act (R.setting src))} {h : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h)
    (stateE : stateAt (R.symbolic src) (R.derives src) e = some est) {x : SPt} {st : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) x = some st) (at_ : x = q ∨ InBody R src q x) :
    Grows (est.applyAll eacts) st := by
  refine grows_past laws (acceptedCodeFormed R src accepts reads) (accepted_wellFormed R src accepts reads laws) stateE
    (before := eacts) (In := fun x => x = q ∨ InBody R src q x) (fun y _ here sig enters => ?_)
    (fun y _ here z acts taken => ?_) x st state at_
  · rcases here with rfl | within
    · rw [into] at enters
      cases enters
    · exact entry_outside reads into enters within
  · rcases here with rfl | within
    · rw [into] at taken
      have same := List.mem_singleton.1 taken
      exact .inr ⟨congrArg Prod.fst same, [], by rw [List.append_nil]; exact congrArg Prod.snd same⟩
    · exact .inl (body_edge reads into (.inl (taken_incoming taken)) within)

/-- The state entering a loop is well formed. -/
theorem body_wf (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {q e : SPt}
    {eacts : List (Act (R.setting src))} {h : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h)
    (stateE : stateAt (R.symbolic src) (R.derives src) e = some est) : (est.applyAll eacts).WellFormed = true :=
  (Identities.acts_ok laws eacts est (accepted_wellFormed R src accepts reads laws _ _ stateE)
    ((acceptedTransfersFormed R src accepts reads laws).header _ _ _ _ _ into stateE)).2

/-- The state entering a loop in the body has what the state entering the loop
around it has. -/
theorem body_entering (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {q e : SPt}
    {eacts : List (Act (R.setting src))} {h : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h)
    (stateE : stateAt (R.symbolic src) (R.derives src) e = some est) {q' e' : SPt}
    {eacts' : List (Act (R.setting src))} {h' : HeaderInfo} {est' : State (R.setting src)}
    (into' : SymCode.into (R.symbolic src) q' = .header e' eacts' h')
    (stateE' : stateAt (R.symbolic src) (R.derives src) e' = some est') (within : InBody R src q q') :
    Grows (est.applyAll eacts) (est'.applyAll eacts') := by
  have from_ := body_edge reads into (p := e') (.inl (by rw [into']; exact List.mem_singleton.2 rfl)) within
  exact (body_grows accepts reads laws into stateE stateE' from_).trans
    (.acts laws (accepted_wellFormed R src accepts reads laws _ _ stateE')
      ((acceptedTransfersFormed R src accepts reads laws).header _ _ _ _ _ into' stateE'))

end Kernel.DescribeProof.Headers
