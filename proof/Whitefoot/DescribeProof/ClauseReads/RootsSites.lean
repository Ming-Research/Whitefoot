import Whitefoot.DescribeProof.ClauseReads.WalkInputs
import Whitefoot.DescribeProof.ClauseReads.RootsToward
import Whitefoot.InvariantReads

/-!
# Where the reads of an invariant are listed (part L8, #2028)

`InvariantReadsListed` speaks of the relations each arrival reads
(`Arrive.reads`, `Arrive.afterHeader`) and of those before a function's first
point (`SrcCode.entryReads`). A way of the symbolic code meets a relation at a
point: an invariant statement, or a loop's header. `SiteAt` says which of
those lists has it, and which machine point the code goes on to from there
(`invariant_site`, `header_site`, `next_site`); `site_listed` gives what the
bodies list, and `certificate_listed` what they list of a separation
certificate's steps. A relation listed after the events of the node an edge comes from
is on that edge's walk, and a way comes to a walk from its edge's source alone
(`way_back`).
-/

namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-- The value a list's one element of the key `a` gives there, for elements
found by their key. -/
theorem lookup_filterMap {α β γ : Type} [BEq α] [LawfulBEq α] {g : α → Option β} {k : β → α} {v : β → γ}
    (key : ∀ a b, g a = some b → k b = a) {a : α} {b : β} (found : g a = some b) :
    ∀ l : List α, a ∈ l → ((l.filterMap g).map fun b => (k b, v b)).lookup a = some (v b)
  | [], h => by cases h
  | c :: l, h => by
    cases at' : g c with
    | none =>
      rw [List.filterMap_cons_none at']
      refine lookup_filterMap key found l ?_
      rcases List.mem_cons.1 h with rfl | h
      · rw [found] at at'
        cases at'
      · exact h
    | some b' =>
      rw [List.filterMap_cons_some at', List.map_cons]
      by_cases same : a = c
      · subst same
        rw [found] at at'
        cases at'
        rw [key _ _ found]
        simp [List.lookup]
      · have apart : (a == k b') = false := by
          rw [key _ _ at']
          simpa using same
        simp only [List.lookup, apart]
        exact lookup_filterMap key found l ((List.mem_cons.1 h).resolve_left same)

section Function

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

/-! ## What a point of the table is -/

/-- The points a walk adds are invariant statements. -/
theorem passChain_kinds (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (passed : List Passed) (start : SPt × List (Act σ)) (x : SPt × Into σ SPt)
    (h : x ∈ (passChain f inv base label start passed 0 []).1) : ∃ p acts i site, x.2 = .invariant p acts i site :=
  (chain_kinds f inv base label passed start 0 [] x h).resolve_left fun h => by cases h

/-- The points of an edge's chain are its call's continuation and invariant
statements. -/
theorem chainOf_kinds (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    ∀ x ∈ (chainOf f inv e).2.1, (∃ p acts i site, x.2 = .invariant p acts i site) ∨
      ∃ p before info after, x.2 = .continuation p before info after := by
  intro x hx
  unfold chainOf at hx
  cases called : e.call with
  | none =>
    rw [called] at hx
    rcases chain_kinds f inv _ _ _ _ _ _ x hx with h | h
    · cases h
    · exact .inl h
  | some c =>
    rw [called] at hx
    rcases chain_kinds f inv _ _ _ _ _ _ x hx with h | h
    · cases List.mem_singleton.1 h
      exact .inr ⟨_, _, _, _, rfl⟩
    · exact .inl h

theorem joined_kind {chains : List (EdgeChain σ)} {t : SourcePt} {r} (h : joinedOf prm src f chains t = some r) :
    (∀ p acts inv site, r.1.2 ≠ .invariant p acts inv site) ∧ ∀ p acts info, r.1.2 ≠ .header p acts info := by
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact ⟨fun _ _ _ _ eq => (by cases eq), fun _ _ _ eq => (by cases eq)⟩
  · split at h
    · cases h
      exact ⟨fun _ _ _ _ eq => (by cases eq), fun _ _ _ eq => (by cases eq)⟩
    · cases h

/-- What a row of a function's table is: the entry, a point before the first
one, the first point, a point of an edge's walk, of a header's part or a
machine point the edges arrive at, or one of an edge that ends its activation. -/
theorem table_cases {sig : EntrySig σ} (entry : sp.entry f = some sig) {y : SPt} {i : Into σ SPt}
    (mem : (y, i) ∈ (buildFn prm sp src f settled).table) :
    (y = { fn := f.name, pos := [], tag := "entry" } ∧ i = .entry sig) ∨
    (y, i) ∈ (entryChain (sp.localInvariant f) f).1 ∨
    (y = SPt.of (entryOf f) ∧ ∃ p acts, i = .step p acts) ∨
    (y, i) ∈ fnPointsOnEdges prm sp src f ∨
    (∃ q part, q ∈ fnLoops prm sp src f ∧ fnHeaderPart prm sp src f settled q = some part ∧ (y, i) ∈ part.1) ∨
    (∃ t r, joinedOf prm src f (fnDistinct prm sp src f) t = some r ∧ r.1 = (y, i)) ∨
    ∃ e ∈ exitEdges prm sp src f,
      (y = e.callPoint ∧ ∃ acts info after, i = .continuation (SPt.of e.src) acts info after) ∨
      (tagClass y.tag = 5 ∧ ∃ p acts, i = .step p acts) := by
  rw [buildFn_table prm sp src f settled entry] at mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
        exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl mem)
    · cases List.mem_singleton.1 mem
      exact .inr (.inr (.inl ⟨rfl, _, _, rfl⟩))
  · exact .inr (.inr (.inr (.inl mem)))
  · obtain ⟨part, hp, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨q, hq, found⟩ := List.mem_filterMap.1 hp
    exact .inr (.inr (.inr (.inr (.inl ⟨q, part, hq, found, mem⟩))))
  · obtain ⟨r, hr, eq⟩ := List.mem_map.1 mem
    obtain ⟨t, _, found⟩ := List.mem_filterMap.1 hr
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨t, r, found, eq⟩)))))
  · obtain ⟨r, hr, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
    refine .inr (.inr (.inr (.inr (.inr (.inr ⟨e, he, ?_⟩)))))
    unfold SymEdge.exitPoints at found
    cases ex : e.exit with
    | none => simp [ex] at found
    | some v =>
      simp only [ex, Option.map_some, Option.some.injEq] at found
      subst found
      cases called : e.call with
      | none =>
        simp only [called, List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl⟩ := mem
        exact .inr ⟨tagClass_exit _, _, _, rfl⟩
      | some c =>
        simp only [called, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, _, _, _, rfl⟩
        · exact .inr ⟨tagClass_exit _, _, _, rfl⟩

/-- What a point some edge arrives at past no header is. -/
theorem joined_form {chains : List (EdgeChain σ)} {t : SourcePt} {r} (h : joinedOf prm src f chains t = some r) :
    (∃ p acts, r.1.2 = .step p acts) ∨ ∃ j fk ins, r.1.2 = .join j fk ins := by
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact .inl ⟨_, _, rfl⟩
  · split at h
    · cases h
      exact .inr ⟨_, _, _, rfl⟩
    · cases h

/-- The points before a function's first one have the entry's tags. -/
theorem entryChain_class {x : SPt × Into σ SPt} (h : x ∈ (entryChain (σ := σ) (sp.localInvariant f) f).1) :
    tagClass x.1.tag = 1 := by
  obtain ⟨new, list, keys, _⟩ :=
    passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
      (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
  unfold entryChain at h
  rw [list, List.nil_append] at h
  obtain ⟨n, _, eq⟩ := keys x h
  rw [eq]
  exact tagClass_entryInvariant n

/-- The points of a header's part are the header and those after it, at its
position, and then a machine point. -/
theorem headerPart_point {q : SPos} {part : HeaderPart σ} (h : fnHeaderPart prm sp src f settled q = some part)
    {y : SPt} {i : Into σ SPt} (mem : (y, i) ∈ part.1) :
    (y.pos = q ∧ tagClass y.tag = 4 ∧
        ((y = headerPt f q ∧ i = .header part.2.2.1.2.2.1 part.2.2.1.2.2.2 part.2.2.1.2.1) ∨
          ∀ p acts info, i ≠ .header p acts info)) ∨
      (y.tag = "" ∧ ∃ p acts, i = .step p acts) := by
  obtain ⟨e0, he0, passes, rest, info, shape, _, _, own⟩ := headerPart_whole h
  rw [shape] at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_cons.1 mem with same | mem
    · cases same
      refine .inl ⟨rfl, tagClass_header, .inl ⟨rfl, ?_⟩⟩
      rw [own]
    · obtain ⟨new, list, keys, _⟩ :=
        passChain_facts (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" rest (headerPt f q, []) 0 []
      have kinds := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" rest (headerPt f q, [])
        _ mem
      rw [list, List.nil_append] at mem
      obtain ⟨n, _, eq⟩ := keys _ mem
      have eq : y = { headerPt f q with tag := s!"header invariant {n}" } := eq
      refine .inl ⟨by rw [eq], by rw [eq]; exact tagClass_headerInvariant n, .inr fun p acts info same => ?_⟩
      obtain ⟨p', acts', inv', site', is⟩ := kinds
      rw [show i = _ from is] at same
      cases same
  · cases List.mem_singleton.1 mem
    exact .inr ⟨congrArg SPt.tag (SPt.of_plain (live_arrives _ _ _ f e0 he0).2.2.1), _, _, rfl⟩

/-- An entry has the entry's tag. -/
theorem entry_class {sig s : EntrySig σ} (entry : sp.entry f = some sig) {y : SPt}
    (mem : (y, .entry s) ∈ (buildFn prm sp src f settled).table) : tagClass y.tag = 1 := by
  rcases table_cases entry mem with ⟨rfl, _⟩ | mem | ⟨_, _, _, eq⟩ | mem | ⟨q, part, hq, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · exact tagClass_entry
  · exact entryChain_class mem
  · cases eq
  · rcases edge_row entry mem with ⟨_, _, _, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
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

/-- A call's continuation is on the walk of its edge. -/
theorem continuation_class {sig : EntrySig σ} (entry : sp.entry f = some sig) {y p : SPt} {before after : List (Act σ)}
    {info : CallInfo σ} (mem : (y, .continuation p before info after) ∈ (buildFn prm sp src f settled).table) :
    tagClass y.tag ≠ 0 := by
  have walk : ∀ {e : SymEdge σ} {x : SPt}, OnWalk e x → tagClass x.tag ≠ 0 := fun on zero => by
    rcases on.class with c | c <;> rw [zero] at c <;> cases c
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | mem | ⟨q, part, hq, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨rfl, _⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
  · rw [entryChain_class mem]
    decide
  · cases eq
  · obtain ⟨e, _, on⟩ := point_slot prm sp src f mem
    exact walk (e := e) on
  · obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [eq] at is <;> cases is
  · exact walk ⟨_, rfl, .inl rfl⟩
  · cases eq

/-! ## What an arrival reads -/

/-- The headers' records a function's arrivals are made with. -/
def fnHeaders (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) : List (SPos × (HeaderInfo × (SPt × List (Act σ))) × List (ReadSite σ)) :=
  ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).map
    fun part => (part.2.2.1.1, part.2.2.1.2, localReads part.1)

def edgeSites (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (e : SymEdge σ) :=
  EdgeLayout.readSites (fnStages prm sp src f)
    (EdgeLayout.occurrences (sp.localInvariant f) (chainOf f (sp.localInvariant f) e))

/-- Read sites and choices use the same ordered occurrences as buildFn. -/
def chainArrival (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) (c : EdgeChain σ) (join : Option (String × Nat)) : Arrive σ :=
  let edge := EdgeLayout.occurrences (sp.localInvariant f) c
  let stages := fnStages prm sp src f
  Arrive.withHeader { c.1.arrive join with
      reads := EdgeLayout.readSites stages edge
      events := EdgeLayout.events (fnReads prm sp src f) stages edge ++
        join.toList.map fun (j, i) => .choose j i }
    c.2.2.1 (separationSteps sp f (c.2.2.2.map (·.1)))
    (c.2.2.2.bind fun x => (fnHeaders prm sp src f settled).lookup x.1)

/-- An arrival over an edge, for the join input `join`. -/
def arriveOf (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) (e : SymEdge σ) (join : Option (String × Nat)) : Arrive σ :=
  chainArrival prm sp src f settled
    (EdgeLayout.finish (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e)) join

/-- Each edge the code reaches has its arrival in the list. -/
theorem arrive_listed {sig : EntrySig σ} (entry : sp.entry f = some sig) {e : SymEdge σ}
    (he : e ∈ liveEdges prm sp src f) :
    ∃ as, ((e.src, e.dst), as) ∈ (buildFn prm sp src f settled).arrivals ∧
      arriveOf prm sp src f settled e
        (finalChoice prm sp src f e.dst (edgeEnd prm sp src f e).1) ∈ as := by
  let chains := (fnChains prm sp src f).map (EdgeLayout.finish (fnReads prm sp src f))
  let join := fun (e : SymEdge σ) => finalChoice prm sp src f e.dst
  let arrives := chains.map fun c =>
    ((c.1.src, c.1.dst), chainArrival prm sp src f settled c (join c.1 c.2.2.1.1))
  have shape : (buildFn prm sp src f settled).arrivals =
      (arrives.map (·.1)).eraseDups.map (fun key => (key, (arrives.filter (·.1 == key)).map (·.2))) := by
    unfold buildFn
    rw [entry]
    rfl
  let c := EdgeLayout.finish (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e)
  have edge : c.1 = e := chainOf_edge f (sp.localInvariant f) e
  have mem : ((e.src, e.dst), arriveOf prm sp src f settled e (join e c.2.2.1.1)) ∈ arrives := by
    unfold arrives
    refine List.mem_map.mpr ⟨c, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, ?_⟩
    rw [edge] <;> rfl
  refine ⟨(arrives.filter (·.1 == (e.src, e.dst))).map (·.2), ?_,
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, beq_self_eq_true _⟩, rfl⟩⟩
  rw [shape]
  exact List.mem_map.2 ⟨(e.src, e.dst), List.mem_eraseDups.2 (List.mem_map.2 ⟨_, mem, rfl⟩), rfl⟩

/-- An invariant of an edge's walk is read by its arrival, and none of them
where the loop's counter stands for its next value. -/
theorem arriveOf_local {e : SymEdge σ} {r : ReadSite σ} (h : r ∈ edgeSites prm sp src f e) :
    ∃ i, ∀ join, (arriveOf prm sp src f settled e join).reads[i]? = some r ∧
      (arriveOf prm sp src f settled e join).counterAt i = none := by
  obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.1 h
  refine ⟨i, fun join => ?_⟩
  simp only [arriveOf, chainArrival, EdgeLayout.finish]
  cases (chainOf f (sp.localInvariant f) e).2.2.2.bind fun x => (fnHeaders prm sp src f settled).lookup x.1 with
  | none =>
    refine ⟨List.getElem?_eq_some_iff.2 ⟨lt, eq⟩, ?_⟩
    unfold Arrive.counterAt
    split <;> rfl
  | some x =>
    obtain ⟨⟨h', entering⟩, rest⟩ := x
    refine ⟨?_, ?_⟩
    · show (edgeSites prm sp src f e ++ [_])[i]? = some r
      rw [List.getElem?_append_left lt]
      exact List.getElem?_eq_some_iff.2 ⟨lt, eq⟩
    · unfold Arrive.counterAt
      refine ite_eq_right ?_
      show ¬ i + 1 = (edgeSites prm sp src f e ++ [_]).length
      simp only [List.length_append, List.length_singleton]
      omega

/-- The arrival over an edge that passes a loop's header reads the header's
relations at the end of its walk, with the steps of the loop's separation
certificate, and those after the header. -/
theorem arriveOf_header {e : SymEdge σ} {q : SPos} {part : HeaderPart σ} (passes : headerOf e.passed = some q)
    (hq : q ∈ fnLoops prm sp src f) (found : fnHeaderPart prm sp src f settled q = some part) :
    (∃ i, ∀ join, i + 1 = (arriveOf prm sp src f settled e join).reads.length ∧
      (arriveOf prm sp src f settled e join).reads[i]? =
        some { input := edgeEnd prm sp src f e, clauses := part.2.2.1.2.1.stated,
               steps := separationSteps sp f (some q) } ∧
      (arriveOf prm sp src f settled e join).counterAt i = part.2.2.1.2.1.counted.map (·.name) ∧
      (arriveOf prm sp src f settled e join).passes =
        some (part.2.2.1.2.1, part.2.2.1.2.2, edgeEnd prm sp src f e)) ∧
    ∀ join, (arriveOf prm sp src f settled e join).afterHeader = localReads part.1 ∧
      (arriveOf prm sp src f settled e join).counter = part.2.2.1.2.1.counted.map (·.name) := by
  have head := (chain_facts f (sp.localInvariant f) e).2.2.1
  rw [passes] at head
  have at' : ((chainOf f (sp.localInvariant f) e).2.2.2.bind fun x => (fnHeaders prm sp src f settled).lookup x.1) =
      some (part.2.2.1.2, localReads part.1) := by
    obtain ⟨x, hx, own⟩ := Option.map_eq_some_iff.1 head
    rw [hx, Option.bind_some, own]
    unfold fnHeaders
    exact lookup_filterMap (k := fun part : HeaderPart σ => part.2.2.1.1)
      (v := fun part : HeaderPart σ => (part.2.2.1.2, localReads part.1)) (fun a b eq => by
        obtain ⟨_, _, _, _, _, _, _, _, own⟩ := headerPart_whole eq
        rw [own]) found _ hq
  simp only [arriveOf, chainArrival, EdgeLayout.finish]
  rw [at', head]
  refine ⟨⟨(edgeSites prm sp src f e).length, fun join => ⟨?_, ?_, ?_, rfl⟩⟩,
    fun join => ⟨rfl, rfl⟩⟩
  · show _ = (edgeSites prm sp src f e ++ [_]).length
    simp only [List.length_append, List.length_singleton]
  · show (edgeSites prm sp src f e ++ [_])[_]? = some _
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · unfold Arrive.counterAt
    refine (ite_eq_left ?_).trans rfl
    show _ = (edgeSites prm sp src f e ++ [_]).length
    simp only [List.length_append, List.length_singleton]

/-! ## The site of a relation -/

/-- The relation of an invariant statement and its certificate's steps, read
where the statement is reached. -/
def statementSite (p : SPt) (acts : List (Act σ)) (inv : LocalInvariant) : ReadSite σ :=
  { input := (p, acts), clauses := [.rel inv.rel], steps := inv.certificate.getD [] }

/-- The list of the code that has the site `r`, where the loop's counter
`counter` stands for another value, and the machine point the code goes on to
from there.

- `entry`: the relations before the function's first point.
- `passed`: those an edge passes, up to a loop's header, which has a site of its
  own (`HeaderAt`).
- `after`: those after the header an edge passes. -/
inductive SiteAt (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) (r : ReadSite σ) : Option String → SourcePt → Prop
  | entry : r ∈ localReads (entryChain (sp.localInvariant f) f).1 → SiteAt prm sp src f settled r none (entryOf f)
  | passed (d : SourcePt) :
      Supports prm sp src f r.input.1 (fun e => d = e.dst ∧
        ∃ i, ∀ join, (arriveOf prm sp src f settled e join).reads[i]? = some r ∧
          (arriveOf prm sp src f settled e join).counterAt i = none) →
      SiteAt prm sp src f settled r none d
  | after (e : SymEdge σ) (counter : Option String) : e ∈ liveEdges prm sp src f →
      (∀ join, r ∈ (arriveOf prm sp src f settled e join).afterHeader ∧
        (arriveOf prm sp src f settled e join).counter = counter) →
      SiteAt prm sp src f settled r counter e.dst

/-- The site `r` is the header's of `h` on an edge that comes to its loop, the
last site that edge reads, and `entering` is the input that enters the loop. -/
def HeaderAt (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) (r : ReadSite σ) (h : HeaderInfo) (entering : SPt × List (Act σ))
    (d : SourcePt) : Prop :=
  Supports prm sp src f r.input.1 fun e => d = e.dst ∧
    ∃ i, ∀ join, i + 1 = (arriveOf prm sp src f settled e join).reads.length ∧
      (arriveOf prm sp src f settled e join).reads[i]? = some r ∧
      (arriveOf prm sp src f settled e join).counterAt i = h.counted.map (·.name) ∧
      (arriveOf prm sp src f settled e join).passes = some (h, entering, r.input)

theorem localReads_mem {pts : List (SPt × Into σ SPt)} {y p : SPt} {acts : List (Act σ)} {inv : LocalInvariant}
    {site : String} (h : (y, .invariant p acts inv site) ∈ pts) : statementSite p acts inv ∈ localReads pts :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

theorem stage_key (reads : List (EdgeLayout.Occurrence σ)) {pos s}
    (formed : EdgeLayout.stage prm src f reads pos = some s) : s.key = pos := by
  unfold EdgeLayout.stage at formed
  cases group : reads.filter (·.key == pos) with
  | nil => simp [group] at formed
  | cons r rest =>
    simp only [group, List.head?_cons, Option.bind_eq_bind, Option.bind_some] at formed
    split at formed
    · cases formed
    · cases formed; rfl
    · cases fork : forkOf prm src f ((r :: rest).map (·.source)) with
      | none => rw [fork] at formed; cases formed
      | some p =>
        rw [fork, Option.bind_some] at formed
        cases rest with
        | nil => cases formed
        | cons b bs =>
          simp only [Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero] at formed
          cases formed
          rfl

theorem find_stage {s} (hs : s ∈ fnStages prm sp src f) :
    (fnStages prm sp src f).find? (·.key == s.key) = some s := by
  cases found : (fnStages prm sp src f).find? (·.key == s.key) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp found s hs)
  | some t =>
    have eq : t.key = s.key := beq_iff_eq.mp (List.find?_some
      (p := fun r : EdgeLayout.Stage σ => r.key == s.key) found)
    obtain ⟨pos, _, formed⟩ := List.mem_filterMap.mp hs
    obtain ⟨pos', _, formed'⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
    have same : pos' = pos := (stage_key _ formed').symm.trans (eq.trans (stage_key _ formed))
    rw [same] at formed'
    exact formed'.symm.trans formed

/-- All edges visiting the stage read the same statement at the same
symbolic input, even when their earlier choices differ. -/
theorem stage_site {s} (hs : s ∈ fnStages prm sp src f) {r : ReadSite σ}
    (hr : r ∈ localReads s.points) {e : SymEdge σ} {a}
    (ha : a ∈ EdgeLayout.occurrences (sp.localInvariant f) (chainOf f (sp.localInvariant f) e))
    (key : a.key = s.key) : r ∈ edgeSites prm sp src f e := by
  unfold edgeSites EdgeLayout.readSites
  refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
  simp only [key, find_stage hs, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact hr

theorem assigned_read {y p : SPt} {acts : List (Act σ)} {inv : LocalInvariant} {site : String}
    (mem : (y, Into.invariant p acts inv site) ∈ fnPointsOnEdges prm sp src f) :
    ∃ s ∈ fnStages prm sp src f, (y, Into.invariant p acts inv site) ∈ s.points := by
  obtain ⟨slot, hs, assigned⟩ := List.mem_filterMap.mp mem
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
  rcases raw_slot f (sp.localInvariant f) e slot hs with ⟨_, _, _, kind⟩ | ⟨_, _, _, _, kind⟩
  · simp only [EdgeLayout.assign, kind, Option.some.injEq] at assigned
    subst slot
    cases kind
  · simp only [EdgeLayout.assign, kind, Option.map_eq_some_iff] at assigned
    obtain ⟨i, found, eq⟩ := assigned
    rw [← eq]
    exact List.mem_flatMap.mp (mem_of_lookup _ _ _ found)

/-- An invariant statement's site. After a loop's header the counter's binding
holds its value by the loop's own rule. -/
theorem invariant_site {sig : EntrySig σ} (entry : sp.entry f = some sig) {y p : SPt} {acts : List (Act σ)}
    {inv : LocalInvariant} {site : String}
    (mem : (y, .invariant p acts inv site) ∈ (buildFn prm sp src f settled).table) :
    ∃ counter d, Toward prm sp src f y d ∧ SiteAt prm sp src f settled (statementSite p acts inv) counter d ∧
      (counter = none ∨ y.pos ∈ fnLoops prm sp src f ∧
        ∃ part, fnHeaderPart prm sp src f settled y.pos = some part ∧
          counter = part.2.2.1.2.1.counted.map (·.name) ∧ (y, .invariant p acts inv site) ∈ part.1) := by
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | mem | ⟨q, part, hq, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
  · exact ⟨none, _, .entry y (entryChain_class mem), .entry (localReads_mem mem), .inl rfl⟩
  · cases eq
  · obtain ⟨s, hs, row⟩ := assigned_read mem
    have localSite := localReads_mem row
    obtain ⟨pos, _, formed⟩ := List.mem_filterMap.mp hs
    obtain ⟨a, ha, key, point, b, hb, bk, input⟩ := stage_input prm src f (fnReads prm sp src f) formed row
      (x := (p, acts)) List.mem_cons_self
    change a.point = y at point
    refine ⟨none, s.key.2, ?_, .passed _ ?_, .inl rfl⟩
    · rw [stage_key _ formed, ← key, ← point]
      exact read_toward ha
    · have same := bk.trans (stage_key _ formed).symm
      rcases input with eq | eq
      · have atP : p = EdgeLayout.output (fnReads prm sp src f) b.input.1 := congrArg Prod.fst eq
        refine (show ∀ {u v : SPt} {Q}, u = v → Supports prm sp src f v Q → Supports prm sp src f u Q from
          fun h H => h ▸ H) atP (supports_read entry hb (Q := fun e => s.key.2 = e.dst ∧
          ∃ i, ∀ join, (arriveOf prm sp src f settled e join).reads[i]? = some (statementSite p acts inv) ∧
            (arriveOf prm sp src f settled e join).counterAt i = none) ?_)
        intro e _ v hv vk
        have k := vk.trans same
        exact ⟨(congrArg Prod.snd k.symm).trans (visit_dst hv), arriveOf_local (stage_site hs localSite hv k)⟩
      · refine .inr ⟨b, hb, (congrArg Prod.fst eq).symm, fun e _ v hv vk => ?_⟩
        have k := vk.trans same
        exact ⟨(congrArg Prod.snd k.symm).trans (visit_dst hv), arriveOf_local (stage_site hs localSite hv k)⟩
  · obtain ⟨e0, he0, passes, _⟩ := headerPart_whole found
    rcases headerPart_point found mem with ⟨pos, tag, _⟩ | ⟨_, _, _, eq⟩
    · refine ⟨_, _, .header y e0 he0 (by rw [pos]; exact passes) tag, .after e0 _ he0 fun join => ?_,
        .inr ⟨by rw [pos]; exact hq, part, by rw [pos]; exact found, rfl, mem⟩⟩
      obtain ⟨after, counter⟩ := (arriveOf_header passes hq found).2 join
      exact ⟨after ▸ localReads_mem mem, counter⟩
    · cases eq
  · exact absurd (congrArg Prod.snd eq) ((joined_kind found).1 _ _ _ _)
  · cases eq
  · cases eq

/-- The part of the table a loop's header is in. -/
theorem header_part {sig : EntrySig σ} (entry : sp.entry f = some sig) {y p : SPt} {acts : List (Act σ)}
    {h : HeaderInfo} (mem : (y, .header p acts h) ∈ (buildFn prm sp src f settled).table) :
    ∃ q part, q ∈ fnLoops prm sp src f ∧ fnHeaderPart prm sp src f settled q = some part ∧ y = headerPt f q ∧
      p = part.2.2.1.2.2.1 ∧ acts = part.2.2.1.2.2.2 ∧ h = part.2.2.1.2.1 := by
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | mem | ⟨q, part, hq, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
  · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f)
      { fn := f.name, pos := [], tag := "entry" } "entry" (entryWith f).2
      ({ fn := f.name, pos := [], tag := "entry" }, []) _ mem
    cases eq
  · cases eq
  · rcases edge_row entry mem with ⟨_, _, _, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
  · rcases headerPart_point found mem with ⟨_, _, ⟨at', eq⟩ | none'⟩ | ⟨_, _, _, eq⟩
    · cases eq
      exact ⟨q, part, hq, found, at', rfl, rfl, rfl⟩
    · exact absurd rfl (none' _ _ _)
    · cases eq
  · exact absurd (congrArg Prod.snd eq) ((joined_kind found).2 _ _ _)
  · cases eq
  · cases eq

/-- The site of the relations of a loop's header and of its separation
certificate's steps, read at the end of the walk
of an edge that passes it. -/
theorem passed_site {sig : EntrySig σ} (entry : sp.entry f = some sig) {q : SPos} {part : HeaderPart σ} (hq : q ∈ fnLoops prm sp src f)
    (found : fnHeaderPart prm sp src f settled q = some part) {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f)
    (passes : headerOf e.passed = some q) :
    ∃ d, Toward prm sp src f (headerPt f q) d ∧
      HeaderAt prm sp src f settled
        { input := edgeEnd prm sp src f e, clauses := part.2.2.1.2.1.stated,
          steps := separationSteps sp f (some q) }
        part.2.2.1.2.1 part.2.2.1.2.2 d := by
  refine ⟨_, .header _ e he passes tagClass_header, (supports_end entry he).map ?_⟩
  rintro u hu ⟨dst, eq⟩
  have headed := (live_arrives _ _ _ f u hu).1.1
  rw [dst, ← (live_arrives _ _ _ f e he).1.1, passes] at headed
  refine ⟨dst.symm, ?_⟩
  have site := (arriveOf_header (settled := settled) headed hq found).1
  rw [eq] at site
  exact site

/-- The site of a header's relations as its loop is entered. -/
theorem header_site {sig : EntrySig σ} (entry : sp.entry f = some sig) {y p : SPt} {acts : List (Act σ)}
    {h : HeaderInfo} (mem : (y, .header p acts h) ∈ (buildFn prm sp src f settled).table) :
    ∃ d, Toward prm sp src f y d ∧
      HeaderAt prm sp src f settled
        { input := (p, acts), clauses := h.stated, steps := separationSteps sp f (some y.pos) } h (p, acts) d := by
  obtain ⟨q, part, hq, found, rfl, rfl, rfl, rfl⟩ := header_part entry mem
  obtain ⟨e0, he0, passes, _, info, _, _, _, own⟩ := headerPart_whole found
  have site := passed_site entry hq found he0 passes
  rw [own] at site ⊢
  exact site

/-- The site of a header's relations for a further iteration. -/
theorem next_site {sig : EntrySig σ} (entry : sp.entry f = some sig) {y p e : SPt} {acts eacts : List (Act σ)}
    {h : HeaderInfo} (mem : (y, .header e eacts h) ∈ (buildFn prm sp src f settled).table)
    {ins : List (SPt × List (Act σ))} (next : (y, ins) ∈ (buildFn prm sp src f settled).nexts)
    (input : (p, acts) ∈ ins) :
    ∃ d, Toward prm sp src f y d ∧
      HeaderAt prm sp src f settled
        { input := (p, acts), clauses := h.stated, steps := separationSteps sp f (some y.pos) } h (e, eacts) d := by
  obtain ⟨q, part, hq, found, rfl, rfl, rfl, rfl⟩ := header_part entry mem
  rw [buildFn_nexts prm sp src f settled entry] at next
  obtain ⟨part', hp, eq⟩ := List.mem_map.1 next
  obtain ⟨q', _, found'⟩ := List.mem_filterMap.1 hp
  obtain ⟨_, _, _, _, _, _, at', inputs, _⟩ := headerPart_whole found'
  have key : part'.2.1.1 = headerPt f q := congrArg Prod.fst eq
  have same : q = q' := congrArg SPt.pos (key.symm.trans at')
  subst same
  have listed : (p, acts) ∈ (EdgeLayout.nexts (fnReads prm sp src f) part'.2.1).2 := by
    rw [eq]
    exact input
  obtain ⟨w, hw, out⟩ := back_origin (fnReads prm sp src f) [] part'.2.1.2 _ listed
  obtain ⟨e, he, passes, last⟩ := inputs _ hw
  rw [last] at out
  have site := passed_site entry hq found he passes
  have endEq : (p, acts) = edgeEnd prm sp src f e := out
  rw [← endEq] at site
  exact site

/-! ## Back along an edge's walk -/

/-- A tagged point on a live edge is a row of the edge layout.
No loop back input targets such a point. -/
theorem into_walk {sig : EntrySig σ} (entry : sp.entry f = some sig) {e : SymEdge σ}
    (he : e ∈ liveEdges prm sp src f) {x y : SPt} (on : OnWalk e y) :
    (∀ i, (y, i) ∈ (buildFn prm sp src f settled).table → x ∈ i.incoming →
      (y, i) ∈ fnPointsOnEdges prm sp src f) ∧
      ∀ ins, (y, ins) ∉ (buildFn prm sp src f settled).nexts := by
  have no : ∀ c, tagClass y.tag = c → c ≠ 2 → c ≠ 3 → False := by
    intro c is two three
    rcases on.class with c' | c'
    · exact two (is.symm.trans c')
    · exact three (is.symm.trans c')
  have machine : ∀ {t : SourcePt}, t.caller = none → y ≠ SPt.of t := by
    rintro t caller rfl
    exact no 0 ((congrArg (fun p : SPt => tagClass p.tag) (SPt.of_plain caller)).trans tagClass_empty) (by decide)
      (by decide)
  refine ⟨fun i mem takes => ?_, fun ins mem => ?_⟩
  · rcases table_cases entry mem with ⟨rfl, _⟩ | mem | ⟨at', _⟩ | mem | ⟨q, part, hq, found, mem⟩ |
      ⟨t, r, found, eq⟩ | ⟨e', he', ⟨rfl, _, _, _, rfl⟩ | ⟨tag, _⟩⟩
    · exact (no 1 tagClass_entry (by decide) (by decide)).elim
    · exact (no 1 (entryChain_class mem) (by decide) (by decide)).elim
    · exact (machine (entry_point f).2.1 at').elim
    · exact mem
    · rcases headerPart_point found mem with ⟨_, tag, _⟩ | ⟨tag, _⟩
      · exact (no 4 tag (by decide) (by decide)).elim
      · exact (no 0 (by rw [tag]; exact tagClass_empty) (by decide) (by decide)).elim
    · obtain ⟨e1, he1, dst, _⟩ := joined_whole found x (by rw [eq]; exact takes)
      have caller := (live_arrives prm sp src f e1 he1).2.2.1
      rw [dst] at caller
      exact (machine caller (by rw [← joined_key prm src f _ found, eq])).elim
    · have same := OnWalk.same (exit_edge he').1 (live_edge he).1 ⟨_, rfl, .inl rfl⟩ on
      have ends := (exit_edge he').2
      rw [same, (live_edge he).2] at ends
      cases ends
    · exact (no 5 tag (by decide) (by decide)).elim
  · rw [buildFn_nexts prm sp src f settled entry] at mem
    obtain ⟨part, hp, eq⟩ := List.mem_map.1 mem
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, at', _⟩ := headerPart_whole found
    have key : part.2.1.1 = y := congrArg Prod.fst eq
    rw [key] at at'
    have at' : y = headerPt f q := at'
    exact no 4 (by rw [at']; exact tagClass_header) (by decide) (by decide)

theorem continuation_source {sig : EntrySig σ} (entry : sp.entry f = some sig) {e : SymEdge σ}
    (he : e ∈ liveEdges prm sp src f) {x y : SPt} (on : OnWalk e y)
    {acts info after} (mem : (y, .continuation x acts info after) ∈ (buildFn prm sp src f settled).table) :
    x = SPt.of e.src ∨ OnWalk e x := by
  have row := (into_walk (x := x) entry he on).1 _ mem List.mem_cons_self
  obtain ⟨u, hu, raw⟩ := continuation_origin entry row rfl
  have same := OnWalk.same (live_edge hu).1 (live_edge he).1
    (onWalk_of_key (f := f) (inv := sp.localInvariant f) (List.mem_map.mpr ⟨_, raw, rfl⟩)) on
  subst u
  rcases raw_slot f (sp.localInvariant f) e _ raw with ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩
  · cases eq
    exact .inl rfl
  · cases eq

theorem supports_step {sig : EntrySig σ} (entry : sp.entry f = some sig) {x y : SPt} {Q : SymEdge σ → Prop}
    (supported : Supports prm sp src f y Q) (tagged : y.tag ≠ "") {i}
    (mem : (y, i) ∈ fnPointsOnEdges prm sp src f) (taken : x ∈ i.incoming) :
    Supports prm sp src f x Q := by
  obtain ⟨acts, hx⟩ := incoming_taken taken
  rcases edge_input prm sp src f mem (x := (x, acts)) hx with
    ⟨e, he, raw, eq⟩ | ⟨a, ha, point, b, hb, key, input⟩
  · obtain ⟨u, hu, origin, ok⟩ := supported.some
    have on := origin.resolve_left fun same =>
      tagged (by rw [same]; exact congrArg SPt.tag (SPt.of_plain (live_at prm sp src f hu).2.2))
    have same := OnWalk.same (live_edge hu).1 (live_edge he).1 on
      (onWalk_of_key (f := f) (inv := sp.localInvariant f) (List.mem_map.mpr ⟨_, raw, rfl⟩))
    subst u
    exact .inl ⟨e, he, .inl eq, ok⟩
  · change a.point = y at point
    rcases supported with ⟨e, he, origin, _⟩ | ⟨v, hv, eq, all⟩
    · rcases origin with same | same
      · exact (tagged (by rw [same]; exact congrArg SPt.tag (SPt.of_plain (live_at prm sp src f he).2.2))).elim
      · have c := read_class ha
        rw [point, same, SymEdge.callPoint, tagClass_call] at c
        cases c
    · have unique := (occurrence_keys (sp.localInvariant f) (fnChains prm sp src f)).nodup
        ((read_keys _).nodup (fn_tables prm sp src f [] entry).1)
      have same := same_of_nodup_map unique a ha v hv (point.trans eq.symm)
      subst v
      rcases input with input | input
      · have e : x = EdgeLayout.output (fnReads prm sp src f) b.input.1 := congrArg Prod.fst input
        rw [e]
        exact supports_read entry hb fun u hu r hr k => all u hu r hr (k.trans key)
      · exact .inr ⟨b, hb, (congrArg Prod.fst input).symm, fun u hu r hr k => all u hu r hr (k.trans key)⟩

end Function

section Source

variable {R : Reader} {src : SourceProgram}

/-- Carry a property common to all visiting edges back to the
source selected by a symbolic path. -/
theorem way_back (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {Q : SymEdge (R.setting src) → Prop}
    {passes : SPt → ArrivalAt (R.setting src) → Prop} (tagged : ∀ p a, passes p a → p.tag ≠ "") {x z : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (way : SymChain (R.symbolic src) (R.derives src) passes x a before z b after) :
    Supports (R.params src) (R.stateParams src) (R.source src) f z Q →
    Supports (R.params src) (R.stateParams src) (R.source src) f x Q := by
  induction way with
  | nil _ _ _ => exact id
  | cons p q r a b d before here after step valid _ ih =>
    intro at'
    have supported := ih at'
    obtain ⟨e, live, origin, _⟩ := supported.some
    have he := (live_edge live).1
    have on : OnWalk e q := origin.resolve_left fun same => tagged q b valid (by
      rw [same]
      exact congrArg SPt.tag (SPt.of_plain (edge_at _ _ _ f he).2.2.1))
    have own : q.fn = f.name := by
      obtain ⟨t, rfl, _⟩ := on
      exact (edge_at _ _ _ f he).2.1
    obtain ⟨settled, table, _, nexts⟩ := part_nexts R src f
    obtain ⟨sig, entry, _⟩ := reads.entry f hf
    rcases symStep_listed reads step with ⟨i, mem, _, takes⟩ | ⟨ins, mem, _⟩
    · have mem := in_part reads hf mem own
      rw [table] at mem
      exact supports_step entry supported (tagged q b valid) ((into_walk entry live on).1 i mem takes) takes
    · exfalso
      rw [symbolic_nexts] at mem
      obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
      obtain ⟨settled', _, _, nexts'⟩ := part_nexts R src g
      obtain ⟨sig', entry', _⟩ := reads.entry g hg
      rw [nexts'] at mem
      have named : q.fn = g.name := by
        have mem := mem
        rw [buildFn_nexts _ _ _ g settled' entry'] at mem
        obtain ⟨part, hp, eq⟩ := List.mem_map.1 mem
        obtain ⟨q', _, found⟩ := List.mem_filterMap.1 hp
        obtain ⟨_, _, _, _, _, _, at', _⟩ := headerPart_whole found
        have key : part.2.1.1 = q := congrArg Prod.fst eq
        rw [key] at at'
        rw [show q = headerPt g q' from at']
      have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf (named.symm.trans own)
      subst same
      exact (into_walk (x := q) entry' live on).2 ins mem

/-- A read listed after a node's events is listed so for more roots too. -/
theorem readAfter_more {Ty : Type} {prog : OwnProgram Ty} {at_ : Option (Nat × Nat)} {here here' later : String → Prop}
    {p : RPlace Ty} {mode : Option BindMode} (more : ∀ x, here x → here' x)
    (h : ReadAfter prog at_ here later p mode) : ReadAfter prog at_ here' later p mode := by
  obtain ⟨i, j, b, node, r, point, body, nodeAt, mem, place, declared, listed⟩ := h
  exact ⟨i, j, b, node, r, point, body, nodeAt, mem, place, declared, listed.imp_right
    fun ⟨scopes, exit_, stay, gone⟩ => ⟨scopes, exit_, fun xs hxs x hx => more x (stay xs hxs x hx), gone⟩⟩

/-- The body lists the read of `p` of a site at the point `x`, whose relations
the code goes on from to the machine point `d`. `here` says of a binding that it
is a root where they are read. -/
def _root_.Kernel.Reader.ListedAt (R : Reader) (src : SourceProgram) (f : SourceFn) {Ty : Type}
    (nodeOf : SourcePt → Option (Nat × Nat)) (prog : OwnProgram Ty)
    (x : SPt) (here : String → Prop) (d : SourcePt) (p : RPlace Ty) (mode : Option BindMode) : Prop :=
  ReadBefore prog (nodeOf d) p mode ∨
    Supports (R.params src) (R.stateParams src) (R.source src) f x fun e => d = e.dst ∧
      ReadAfter prog (nodeOf e.src) here (RootAt (R.stateAt src) (SPt.of d, [])) p mode

/-- What the bodies list of a site's reads: before the events of the node the
code goes on to from there, or after those of the node an edge comes from,
where the site is on that edge's walk. At a loop's header they list what the
loop reads beside its relations (`HeaderRead`). -/
theorem site_listed {Ty : Type} {nodeOf : SourcePt → Option (Nat × Nat)} {prog : OwnProgram Ty}
    (listed : InvariantReadsListed (R.symbolic src) (R.stateAt src) (R.source src).fns nodeOf prog)
    (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    ∃ settled, (partOf R src f).table =
        (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table ∧
      (partOf R src f).nexts = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).nexts ∧
      ∀ {r : ReadSite (R.setting src)} {counter : Option String} {d : SourcePt},
        (SiteAt (R.params src) (R.stateParams src) (R.source src) f settled r counter d →
          r.Listed (R.stateAt src) counter
              (R.ListedAt src f nodeOf prog r.input.1 (RootAt (R.stateAt src) r.input) d) ∧
            ∀ u ∈ r.readUses, (∀ b ∈ u.scope, b.var ≠ u.root) → counter = some u.root → u.selection = none) ∧
        ∀ {h : HeaderInfo} {entering : SPt × List (Act (R.setting src))},
          HeaderAt (R.params src) (R.stateParams src) (R.source src) f settled r h entering d →
          r.Listed (R.stateAt src) (h.counted.map (·.name))
            (R.ListedAt src f nodeOf prog r.input.1 (RootAt (R.stateAt src) entering) d) ∧
          ∀ st, R.stateAt src r.input.1 = some st → ∀ x through,
            HeaderRead h (st.applyAll r.input.2) x through →
            R.ListedAt src f nodeOf prog r.input.1 (RootAt (R.stateAt src) entering) d (headerPlace x through)
              ((st.applyAll r.input.2).modeOf x) := by
  obtain ⟨settled, table, arrivals, nexts, entries⟩ : ∃ settled,
      (partOf R src f).table = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table ∧
      (partOf R src f).arrivals = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).arrivals ∧
      (partOf R src f).nexts = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).nexts ∧
      (partOf R src f).entryReads =
        (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).entryReads := by
    unfold partOf settledFn
    dsimp only
    split
    · exact ⟨[], rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨_, rfl, rfl, rfl, rfl⟩
      · exact ⟨[], rfl, rfl, rfl, rfl⟩
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  refine ⟨settled, table, nexts, fun {r counter d} => ?_⟩
  have found : ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, ∃ join,
      ∃ as, ((e.src, e.dst), as) ∈ (R.symbolic src).arrivals ∧
        arriveOf (R.params src) (R.stateParams src) (R.source src) f settled e join ∈ as := by
    intro e he
    obtain ⟨as, mem, own⟩ := arrive_listed (settled := settled) entry he
    refine ⟨_, as, ?_, own⟩
    rw [symbolic_arrivals]
    exact List.mem_flatMap.2 ⟨f, hf, by rw [arrivals]; exact mem⟩
  refine ⟨fun at' => ?_, ?_⟩
  rotate_left
  · intro h entering supported
    refine ⟨fun st state u hu free apart x name => ?_, fun st state x through read => ?_⟩
    · unfold Reader.ListedAt
      apply Classical.or_iff_not_imp_left.mpr
      intro no
      apply Supports.map supported
      rintro e he ⟨rfl, i, reads⟩
      obtain ⟨join, as, mem, own⟩ := found e he
      obtain ⟨last, at', counter, passes⟩ := reads join
      have after := ((listed.1 _ mem _ own).1 i r at' st state u hu free
        (by rw [counter]; exact apart) x name).resolve_left no
      exact ⟨rfl, readAfter_more (fun y here => here.2 last h entering r.input passes) after⟩
    · unfold Reader.ListedAt
      apply Classical.or_iff_not_imp_left.mpr
      intro no
      apply Supports.map supported
      rintro e he ⟨rfl, i, reads⟩
      obtain ⟨join, as, mem, own⟩ := found e he
      obtain ⟨_, _, _, passes⟩ := reads join
      have after := ((listed.1 _ mem _ own).2.2 h entering r.input passes st state x through read).resolve_left no
      exact ⟨rfl, readAfter_more (fun y here => here.2) after⟩
  cases at' with
  | entry mem =>
    have here : (f.name, localReads (entryChain ((R.stateParams src).localInvariant f) f).1) ∈
        (R.symbolic src).entryReads := by
      have whole : (R.symbolic src).entryReads = (R.source src).fns.flatMap fun f => (partOf R src f).entryReads := by
        change ((R.source src).fns.map (partOf R src)).flatMap (·.entryReads) = _
        rw [List.flatMap_map]
      rw [whole]
      refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
      rw [entries]
      unfold buildFn
      rw [entry]
      exact List.mem_singleton.2 rfl
    refine ⟨fun st state u hu free apart x name => ?_, fun u _ _ no => (by cases no)⟩
    exact .inl (listed.2 f hf _ here rfl r mem st state u hu free apart x name)
  | passed _ supported =>
    refine ⟨fun st state u hu free apart x name => ?_, fun u _ _ no => (by cases no)⟩
    unfold Reader.ListedAt
    apply Classical.or_iff_not_imp_left.mpr
    intro no
    apply Supports.map supported
    rintro e he ⟨rfl, i, reads⟩
    obtain ⟨join, as, mem, own⟩ := found e he
    obtain ⟨at', counter⟩ := reads join
    have after := ((listed.1 _ mem _ own).1 i r at' st state u hu free
      (by rw [counter]; exact apart) x name).resolve_left no
    exact ⟨rfl, readAfter_more (fun y here => here.1) after⟩
  | after e _ he reads =>
    obtain ⟨join, as, mem, own⟩ := found e he
    obtain ⟨at', counter⟩ := reads join
    obtain ⟨each, plain⟩ := (listed.1 _ mem _ own).2.1 r at'
    refine ⟨fun st state u hu free apart x name => ?_, fun u hu free same => plain u hu free (counter.trans same)⟩
    exact .inl (each st state u hu free (by rw [counter]; exact apart) x name)

/-- The bodies list what the steps of a loop's separation certificate read
[PRF-1] on every way to the loop's header `y`: on the edge that enters the loop
(`entry`) and on each that goes round to it (`nexts`), in the state at the end
of that edge. `d` is the loop's head, the point the code goes on to from the
header. The counter's binding holds its value there by the loop's own
rule, and `HeaderRead` lists what it is set from. -/
theorem certificate_listed {Ty : Type} {nodeOf : SourcePt → Option (Nat × Nat)} {prog : OwnProgram Ty}
    (listed : InvariantReadsListed (R.symbolic src) (R.stateAt src) (R.source src).fns nodeOf prog)
    (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {c : SeparationCertificate} {y : SPt}
    (named : y.fn = f.name) (cert : (R.stateParams src).separation f y.pos = some c) {h : HeaderInfo}
    {entry input : SPt × List (Act (R.setting src))}
    (mem : (y, .header entry.1 entry.2 h) ∈ (R.symbolic src).table)
    (comes : input = entry ∨ ∃ ins, (y, ins) ∈ (R.symbolic src).nexts ∧ input ∈ ins) :
    ∃ d, Toward (R.params src) (R.stateParams src) (R.source src) f y d ∧
      ∀ st, R.stateAt src input.1 = some st → ∀ s ∈ c.steps, ∀ u ∈ s.readUses,
        (∀ b ∈ u.scope, b.var ≠ u.root) → h.counted.map (·.name) ≠ some u.root →
        ∀ x, (st.applyAll input.2).names.lookup u.root = some x →
          R.ListedAt src f nodeOf prog input.1 (RootAt (R.stateAt src) entry) d (u.placeOf x)
            ((st.applyAll input.2).modeOf x) := by
  obtain ⟨settled, table, nexts, sites⟩ := site_listed listed reads hf
  obtain ⟨sig, entered, _⟩ := reads.entry f hf
  have mem := in_part reads hf mem named
  rw [table] at mem
  have steps : separationSteps (R.stateParams src) f (some y.pos) = c.steps := by
    unfold separationSteps
    rw [Option.bind_some, cert]
    rfl
  obtain ⟨d, toward, site⟩ : ∃ d, Toward (R.params src) (R.stateParams src) (R.source src) f y d ∧
      HeaderAt (R.params src) (R.stateParams src) (R.source src) f settled
        { input, clauses := h.stated, steps := c.steps } h entry d := by
    rcases comes with rfl | ⟨ins, next, at'⟩
    · obtain ⟨d, toward, site⟩ := header_site entered mem
      rw [steps] at site
      exact ⟨d, toward, site⟩
    · rw [symbolic_nexts] at next
      obtain ⟨g, hg, next⟩ := List.mem_flatMap.1 next
      obtain ⟨settled', _, _, nexts'⟩ := part_nexts R src g
      obtain ⟨sig', entered', _⟩ := reads.entry g hg
      have own : y.fn = g.name := by
        rw [nexts', buildFn_nexts _ _ _ g settled' entered'] at next
        obtain ⟨part, hp, eq⟩ := List.mem_map.1 next
        obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
        obtain ⟨_, _, _, _, _, _, there, _⟩ := headerPart_whole found
        have key : part.2.1.1 = y := congrArg Prod.fst eq
        rw [key] at there
        rw [show y = headerPt g q from there]
      obtain rfl : g = f := same_of_nodup_map reads.functionKeys g hg f hf (own.symm.trans named)
      rw [nexts] at next
      obtain ⟨d, toward, site⟩ := next_site entered mem next at'
      rw [steps] at site
      exact ⟨d, toward, site⟩
  refine ⟨d, toward, fun st state s hs u hu free apart x name => ?_⟩
  exact ((sites (counter := none)).2 site).1 st state u
    (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨s, hs, hu⟩))) free apart x name

end Source

end Kernel.DescribeProof.Formed
