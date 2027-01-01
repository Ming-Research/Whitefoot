module

public import Whitefoot.StateProof.Header.VisitValues
public import Whitefoot.StateProof.Header.SavedLengths
public import Whitefoot.DescribeProof.ClauseReads.Selected

/-! # Values that stay with their paths between two visits

A reference keeps its target and the integers of its path while the states
between keep the nodes that name them. Every path and identity read later is
carried from the visit that made it, not found again by its length or by the
place it leads to. The length of a saved range is that of the path its holder
was delivered there. -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderArrived StateProof.HeaderSummary
  StateProof.SavedPaths

variable {σ : StateSetting} {T : Type} {E I S : State σ} {u v : SValuation} {val next : Valuation}
  {heads : Nat → Option String} {name : String}

/-- `I` under `v` and `S` under `u` share the nodes of `E` and their contents. -/
structure Between (E I S : State σ) (v u : SValuation) : Prop where
  wf : E.WellFormed = true
  before : I.WellFormed = true
  after : S.WellFormed = true
  nodesBefore : ∀ n ∈ E.nodes, n ∈ I.nodes
  nodesAfter : ∀ n ∈ E.nodes, n ∈ S.nodes
  formalBefore : ∀ x, I.formal? x = E.formal? x
  formalAfter : ∀ x, S.formal? x = E.formal? x
  keeps : KeepsInputs E v u

/-- A state keeps what it has into one that adds nodes to it. -/
theorem Between.grown (wf : I.WellFormed = true) (after : S.WellFormed = true) (nodes : ∀ n ∈ I.nodes, n ∈ S.nodes)
    (formal : ∀ x, S.formal? x = I.formal? x) (keeps : KeepsInputs I v u) : Between I I S v u :=
  ⟨wf, wf, after, fun _ mem => mem, nodes, fun _ => rfl, formal, keeps⟩

namespace Between

variable (B : Between E I S v u)
include B

theorem content {y : String} (has : E.has y = true) :
    contentIn (evalAll σ u S) y = contentIn (evalAll σ v I) y :=
  ClauseReads.content_shared B.wf B.before B.after B.nodesBefore B.nodesAfter B.keeps has

theorem index {y : String} (has : E.has y = true) :
    contentIndex (evalAll σ u S) y = contentIndex (evalAll σ v I) y := by
  unfold contentIndex contentValue
  rw [B.content has]

/-- A reference with the version it had selects the target it had. -/
theorem picks {ver : String} {t : RefTarget} (atE : E.rootVer name = some ver) (atI : I.rootVer name = some ver)
    (atS : S.rootVer name = some ver)
    (holds : ∀ t ∈ E.targetsOf E.nodes.length ver, u.holds t.cond = v.holds t.cond)
    (picked : Picks I v name t) :
    Picks S u name t ∧ TargetOk E t := by
  obtain ⟨x, root, one⟩ := picked
  obtain rfl := Option.some.inj (atI.symm.trans root)
  have has : E.has ver = true := has_of_isVer (wf_rootVer B.wf (name, ver) (mem_of_lookup _ atE))
  have inI := ClauseReads.targets_in B.wf B.before B.nodesBefore has
  have inS := ClauseReads.targets_in B.wf B.after B.nodesAfter has
  have ok := targetsOf_ok (wellFormed_iff.1 B.wf) E.nodes.length ver
  rw [inI] at one
  have mem : t ∈ E.targetsOf E.nodes.length ver := (List.mem_filter.1 (one ▸ List.mem_singleton_self t)).1
  refine ⟨⟨ver, atS, ?_⟩, ok t mem⟩
  rw [inS]
  refine (List.filter_congr fun c hc => ?_).trans one
  have choice : choiceHolds (evalAll σ u S) c.choice = choiceHolds (evalAll σ v I) c.choice := by
    cases hk : c.choice with
    | none => rfl
    | some k =>
      have hm : E.has k = true := (ok c hc).operands k (List.mem_append_right _ (by
        rw [hk]
        exact List.mem_singleton.2 rfl))
      show (contentIn (evalAll σ u S) k).isSome = (contentIn (evalAll σ v I) k).isSome
      rw [B.content hm]
  unfold RefTarget.selected
  rw [holds c hc, choice]

/-- A summary the shared state has is the same in both. -/
theorem summary {head g : String} (has : E.has (headSummary head g) = true) {S' : State σ}
    (wf : S'.WellFormed = true) (nodes : ∀ n ∈ E.nodes, n ∈ S'.nodes) :
    S'.summaryOf (headSummary head g) = E.summaryOf (headSummary head g) := by
  unfold State.summaryOf
  rw [node?_cases B.wf wf nodes (.inl has)]

/-- An identity of a summary the shared state has is the same in both. -/
theorem identity {l : Nat} {g head : String} {root : SRoot} {tags : List StepTag} {e : Nat}
    (known : heads l = some head) (has : E.has (headSummary head g) = true) {S' : State σ}
    (wf : S'.WellFormed = true) (nodes : ∀ n ∈ E.nodes, n ∈ S'.nodes) (formal : ∀ x, S'.formal? x = E.formal? x) :
    identityIn heads S' (.header l g root tags e) = identityIn heads E (.header l g root tags e) := by
  have summary := B.summary has wf nodes
  have rooted : ∀ x, root.isRootOf S' x = root.isRootOf E x := fun x => isRootOf_same (formal x) root
  unfold identityIn
  simp only [known, summary, rooted]
  split
  · rfl
  · split
    · next x one =>
      have found := List.mem_eraseDups.1 (one.symm ▸ List.mem_singleton_self x)
      obtain ⟨t, ht, named⟩ := List.mem_filterMap.1 found
      have inside : x ∈ t.path.subscripts := by
        split at named
        · unfold RefTarget.identity at named
          split at named
          · split at named
            · cases named
              exact List.mem_filterMap.2
                ⟨.index _, List.mem_of_mem_take (List.mem_of_getLast? ‹_ = some (SStep.index _)›), rfl⟩
            · cases named
          · cases named
        · cases named
      have there : E.has x = true := by
        unfold State.summaryOf at ht
        split at ht
        · next n ts ty node =>
          have mem := (node?_mem node).1
          have targets : E.targetsOf E.nodes.length n = ts := ReadKey.targetsOf_node B.wf mem
          exact (targetsOf_ok (wellFormed_iff.1 B.wf) E.nodes.length n t (targets.symm ▸ ht)).path x inside
        · cases ht
      have val : S'.isVal x = E.isVal x := by
        unfold State.isVal
        rw [node?_cases B.wf wf nodes (.inl there)]
      rw [val]
    · rfl

omit B in
/-- The index an identity names is a node of the shared state. -/
theorem identity_has {l : Nat} {g : String} {root : SRoot} {tags : List StepTag} {e : Nat} {x : String}
    (key : identityIn heads E (.header l g root tags e) = some x) : E.has x = true := by
  have yes : E.isVal x = true := by
    simp only [identityIn] at key
    repeat' split at key
    all_goals first
      | (cases key; done)
      | (cases key; assumption)
  exact has_of_isVal yes

end Between

/-- The state's one target of a reference has the root of the tracked location
and the integers of its known steps. -/
def Aligned (S : State σ) (u : SValuation) (val : Valuation) (name : String) (L : Loc T) : Prop :=
  ∃ t, Picks S u name t ∧ L.known.root.isRootOf S t.root = true ∧ Positions S u t L.known.steps val

/-- The one target a reference has in `I` is the one it has in `S`, with the
same path and the same integers. The version may have a new name, as after a
join. -/
def Follows (I S : State σ) (v u : SValuation) (name : String) : Prop :=
  ∀ t, Picks I v name t → ∃ t', Picks S u name t' ∧ t'.root = t.root ∧ t'.path = t.path ∧
    ∀ y ∈ t.path.subscripts, contentIndex (evalAll σ u S) y = contentIndex (evalAll σ v I) y

/-- A reference that keeps its version keeps its target. -/
theorem Between.follows (B : Between E I S v u) {ver : String} (atE : E.rootVer name = some ver)
    (atI : I.rootVer name = some ver) (atS : S.rootVer name = some ver)
    (holds : ∀ t ∈ E.targetsOf E.nodes.length ver, u.holds t.cond = v.holds t.cond) : Follows I S v u name := by
  intro t picked
  obtain ⟨now, ok⟩ := B.picks atE atI atS holds picked
  exact ⟨t, now, rfl, rfl, fun y hy => B.index (ok.path y hy)⟩

theorem Aligned.moved {L L' : Loc T} (here : Aligned I v val name L) (follows : Follows I S v u name)
    (formal : ∀ x, S.formal? x = I.formal? x) (root : L'.known.root = L.known.root)
    (steps : L'.known.steps <+: L.known.steps) (values : ∀ i ∈ L'.known.steps.flatMap StepR.syms, next i = val i) :
    Aligned S u next name L' := by
  obtain ⟨t, picked, rooted, reads⟩ := here
  obtain ⟨t', now, sameRoot, samePath, same⟩ := follows t picked
  refine ⟨t', now, ?_, ?_⟩
  · rw [root, sameRoot, isRootOf_same (formal _)]
    exact rooted
  · intro k y i atY atI
    rw [samePath] at atY
    rw [same y (List.mem_of_getElem? atY), values i (List.mem_of_getElem? atI)]
    exact reads.shorter steps k y i atY atI

/-- What the state's valuation and the ownership side's have in common at one
point of an activation: the path of each reference in use, the integer at each
identity of the visits still in force, and the references saved there. A saved
range has the length of the path that described its holder alone, at the store
of its visit and the current integers of the path. -/
structure Carried (tc : TypeCells T) (act : ActId) (heads : Nat → Option String) (S : State σ) (u : SValuation)
    (val : Valuation) (hs : List (Holder T)) (tracks : Holder T → Loc T → Prop) (Known : Sym → Prop)
    (saved : Nat → String → Option Held) (visited : Visits T) : Prop where
  paths : ∀ g ∈ hs, g.invalid = none → ∀ L ∈ g.targets, tracks g L → Aligned S u val g.name L
  named : ∀ i, Known i → ∃ l g root tags e head, i = .header l g root tags e ∧ heads l = some head ∧
    S.has (headSummary head g) = true
  reads : ∀ i, Known i → ∀ x, identityIn heads S i = some x →
    contentIndex (evalAll σ u S) x = some (Int.ofNat (val i))
  ranges : ∀ l g head y, heads l = some head → saved l g = some y →
    S.has (headSummary head g) = true ∧ contentIn (evalAll σ u S) (headSummary head g) = some y
  lengths : ∀ l g head p s t ty lo hi base es ks, heads l = some head → saved l g = some (.range base es ks) →
    visited l g p s → S.summaryOf (headSummary head g) = [t] → p.root.isRootOf S t.root = true →
    p.steps.getLast? = some (.range ty lo hi) →
    (∀ i ∈ p.steps.flatMap StepR.syms, Known i ∧ ∃ root tags e, i = .header l g root tags e) →
    lenOf tc val s act p = some es.length

section Kept

variable {tc : TypeCells T} {act : ActId} {visited visited' : Visits T}

/-- The identities of visits a state keeps have the integers they had. -/
theorem Carried.kept_reads {hs : List (Holder T)} {tracks : Holder T → Loc T → Prop} {Known : Sym → Prop}
    {saved : Nat → String → Option Held} (c : Carried tc act heads I v val hs tracks Known saved visited)
    (B : Between E I S v u) {i : Sym} (known : Known i)
    (there : ∀ l g root tags e head, i = .header l g root tags e → heads l = some head →
      E.has (headSummary head g) = true) (same : next i = val i) {x : String}
    (key : identityIn heads S i = some x) : contentIndex (evalAll σ u S) x = some (Int.ofNat (next i)) := by
  obtain ⟨l, g, root, tags, e, head, rfl, loop, _⟩ := c.named i known
  have has := there l g root tags e head rfl loop
  rw [B.identity loop has B.after B.nodesAfter B.formalAfter] at key
  rw [B.index (Between.identity_has key), same]
  refine c.reads _ known x ?_
  rw [B.identity loop has B.before B.nodesBefore B.formalBefore]
  exact key

/-- The saved ranges of visits a state keeps have the lengths they had. -/
theorem Carried.kept_lengths {hs : List (Holder T)} {tracks : Holder T → Loc T → Prop} {Known : Sym → Prop}
    {saved : Nat → String → Option Held} (c : Carried tc act heads I v val hs tracks Known saved visited)
    (B : Between E I S v u) {l : Nat} {g head : String} {p : RPlace T} {s : Store} {t : RefTarget} {ty : T}
    {lo hi : Sym} {base : RunBase} {es ks : List Place} (loop : heads l = some head)
    (has : E.has (headSummary head g) = true) (stored : saved l g = some (.range base es ks))
    (seen : visited l g p s) (single : S.summaryOf (headSummary head g) = [t])
    (rooted : p.root.isRootOf S t.root = true) (last : p.steps.getLast? = some (.range ty lo hi))
    (syms : ∀ i ∈ p.steps.flatMap StepR.syms, Known i ∧ ∃ root tags e, i = .header l g root tags e)
    (same : ∀ i ∈ p.steps.flatMap StepR.syms, next i = val i) : lenOf tc next s act p = some es.length := by
  rw [length_same same]
  refine c.lengths l g head p s t ty lo hi base es ks loop stored seen ?_ ?_ last syms
  · exact (B.summary has B.before B.nodesBefore).trans ((B.summary has B.after B.nodesAfter).symm.trans single)
  · rw [isRootOf_same (B.formalBefore t.root), ← isRootOf_same (B.formalAfter t.root)]
    exact rooted

/-- A step inside the activation that adds nodes keeps every visit in force. -/
theorem Carried.grown {hs hs' : List (Holder T)} {tracks tracks' : Holder T → Loc T → Prop}
    {Known Known' : Sym → Prop} {saved saved' : Nat → String → Option Held}
    (c : Carried tc act heads I v val hs tracks Known saved visited) (B : Between I I S v u)
    (fewer : ∀ i, Known' i → Known i) (less : ∀ l g y, saved' l g = some y → saved l g = some y)
    (seen : ∀ l g p s, visited' l g p s → visited l g p s)
    (same : ∀ i, Known' i → next i = val i)
    (paths : ∀ g ∈ hs', g.invalid = none → ∀ L ∈ g.targets, tracks' g L → Aligned S u next g.name L) :
    Carried tc act heads S u next hs' tracks' Known' saved' visited' := by
  refine ⟨paths, ?_, ?_, ?_, ?_⟩
  · intro i known
    have known := fewer i known
    obtain ⟨l, g, root, tags, e, head, eq, loop, has⟩ := c.named i known
    exact ⟨l, g, root, tags, e, head, eq, loop, has_of_sub B.nodesAfter has⟩
  · intro i known x key
    have same := same i known
    have known := fewer i known
    refine c.kept_reads B known ?_ same key
    intro l g root tags e head eq loop
    obtain ⟨l', g', root', tags', e', head', eq', loop', has⟩ := c.named i known
    cases eq.symm.trans eq'
    cases Option.some.inj (loop.symm.trans loop')
    exact has
  · intro l g head y loop stored
    obtain ⟨has, content⟩ := c.ranges l g head y loop (less l g y stored)
    exact ⟨has_of_sub B.nodesAfter has, (B.content has).trans content⟩
  · intro l g head p s t ty lo hi base es ks loop stored visit single rooted last syms
    obtain ⟨has, _⟩ := c.ranges l g head _ loop (less l g _ stored)
    exact c.kept_lengths B loop has (less l g _ stored) (seen l g p s visit) single rooted last
      (fun i mem => ⟨fewer i (syms i mem).1, (syms i mem).2⟩) fun i mem => same i (syms i mem).1

end Kept

section Visit

variable [DecidableEq T] {tc : TypeCells T} {own : σ.Ty → Option T} {b : Body T} {pr : Nat → Query T → Bool}
  {j : Nat} {input : AState T} {h : HeaderInfo} {nexts : List (State σ)} {a0 a : ArrivalAt σ} {v0 : SValuation}

/-- What stays known after a visit of the header `j`: its own locations'
symbols, and those of the visits the state entering the loop has. -/
def AfterVisit (heads : Nat → Option String) (E : State σ) (b : Body T) (j : Nat) (input : AState T)
    (Known : Sym → Prop) (i : Sym) : Prop :=
  HeaderSyms b j input i ∨ Known i ∧ ∀ l g root tags e head, i = .header l g root tags e → heads l = some head →
    l ≠ j ∧ E.has (headSummary head g) = true

/-- The references saved after a visit: the summary of each holder the header
describes, and those of the visits before the loop. -/
noncomputable def savedAfter (heads : Nat → Option String) (E : State σ) (b : Body T) (j : Nat) (input : AState T)
    (act : ActId) (s : Store) (saved : Nat → String → Option Held) (l : Nat) (g : String) : Option Held :=
  open Classical in
  if l = j then
    if ∃ x ∈ input.holders, required (reboundAt b j) x = true ∧ x.name = g then s.get? (Place.binding act g) else none
  else if ∃ head, heads l = some head ∧ E.has (headSummary head g) = true then saved l g else none

/-- The whole paths that describe a holder after a visit of the header `j` with
the store `now`. -/
def visitedAfter (b : Body T) (j : Nat) (input : AState T) (now : Store) (visited : Visits T) : Visits T :=
  fun l g p s =>
    l = j ∧ s = now ∧ (∃ x ∈ input.holders, required (reboundAt b j) x = true ∧ x.name = g ∧
      Loc.path p ∈ x.targets) ∨ l ≠ j ∧ visited l g p s

/-- One visit of a header. The state's valuation is chosen here, before any
question about the header is asked. -/
theorem Carried.visited {act : ActId} {hs : List (Holder T)} {before tracks : Holder T → Loc T → Prop}
    {Known : Sym → Prop} {saved : Nat → String → Option Held} {visited : Visits T}
    (c : Carried tc act heads I v val hs before Known saved visited)
    (read : Reading tc own b pr j heads E I h input)
    (A : Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
    (ha : ArrivesAtHeader σ E h nexts I a v)
    (from_ : SummaryFrom σ E I h v (h.atArrival E I a v (h.indexValues I v)) a)
    (one : Distinct (headerSummaries E h) b j input)
    (nodes : ∀ n ∈ E.nodes, n ∈ I.nodes)
    (chosen : ∀ g ∈ input.holders, g.invalid = none → ∃ L ∈ g.targets, tracks g L ∧
      Measures tc next a.store act g L)
    (selects : ∀ g ∈ input.holders, required (reboundAt b j) g = true → ∀ L ∈ g.targets, tracks g L →
      Selects tc own j E I h v (h.atArrival E I a v (h.indexValues I v)) next g L)
    (others : ∀ u, HeaderInputs σ E h a v u → Between E I (headerSummaries E h) v u →
      ∀ g ∈ input.holders, g.invalid = none → g.name ∉ reboundAt b j → ∀ L ∈ g.targets, tracks g L →
        Aligned (headerSummaries E h) u next g.name L)
    (placed : ∀ g ∈ input.holders, required (reboundAt b j) g = true → a.place g.name = some (Place.binding act g.name))
    (fits : ∀ i, HeaderSyms b j input i →
      inTypeRange σ (.owned (.int 64 false (Int.ofNat (next i)))) (σ.int 64 false) = true)
    (older : ∀ i, Known i → (∀ g root tags e, i ≠ .header j g root tags e) → next i = val i) :
    ∃ u, CoversUnder σ (headerSummaries E h) a u ∧ HeaderInputs σ E h a v u ∧ SummaryFrom σ E I h v u a ∧
      Carried tc act heads (headerSummaries E h) u next input.holders tracks (AfterVisit heads E b j input Known)
        (savedAfter heads E b j input act a.store saved) (visitedAfter b j input a.store visited) := by
  obtain ⟨ix, keeps, values⟩ := visit_values read A one
    (fun g mem req => by
      have valid : g.invalid = none := by
        simpa using (Bool.and_eq_true_iff.1 req).1
      obtain ⟨L, hL, track, _⟩ := chosen g mem valid
      exact ⟨L, hL, selects g mem req L hL track⟩) fits
  obtain ⟨cover, inputs, summary⟩ := free_covered A ix keeps ha from_
  have B : Between E I (headerSummaries E h) v (h.atArrival E I a v ix) :=
    ⟨A.wf, A.shares.wf, A.wfS, nodes, A.sub, formal_known A.wf A.shares.wf A.shares.known,
      formal_known A.wf A.wfS A.knownS, inputs.1⟩
  have described : ∀ {g : Holder T}, g ∈ input.holders → required (reboundAt b j) g = true →
      (headerSummaries E h).has (headSummary h.name g.name) = true := by
    intro g mem req
    obtain ⟨ls, hr⟩ := entry read.present mem req
    obtain ⟨_, _, D⟩ := (summariesShape A.ok).done _ _ hr
    exact has_of_node? (x := h.summaryName g.name) D.value
  refine ⟨h.atArrival E I a v ix, cover, inputs, summary, ?_, ?_, ?_, ?_, ?_⟩
  · intro g mem valid L hL track
    by_cases bound : g.name ∈ reboundAt b j
    · have req : required (reboundAt b j) g = true := by
        simp [required, valid, bound]
      exact selects_picks A keeps (selects g mem req L hL track)
    · exact others _ inputs B g mem valid bound L hL track
  · intro i known
    rcases known with syms | ⟨known, outer⟩
    · obtain ⟨g, mem, req, l, hl, inL⟩ := syms
      rw [← one.fixed g mem req l hl] at inL
      obtain ⟨n, e, _, rfl⟩ := headerSteps_tags _ _ _ inL
      exact ⟨j, g.name, l.known.root, _, e, h.name, rfl, read.head, described mem req⟩
    · obtain ⟨l, g, root, tags, e, head, eq, loop, _⟩ := c.named i known
      exact ⟨l, g, root, tags, e, head, eq, loop, has_of_sub A.sub (outer l g root tags e head eq loop).2⟩
  · intro i known x key
    rcases known with syms | ⟨known, outer⟩
    · exact values i syms x key
    · refine c.kept_reads B known (fun l g root tags e head eq loop => (outer l g root tags e head eq loop).2) ?_ key
      refine older i known fun g root tags e eq => ?_
      exact (outer j g root tags e h.name eq read.head).1 rfl
  · intro l g head y loop stored
    unfold savedAfter at stored
    split at stored
    · next here =>
      subst here
      obtain rfl := Option.some.inj (read.head.symm.trans loop)
      split at stored
      · next found =>
        obtain ⟨x, mem, req, rfl⟩ := found
        refine ⟨described mem req, ?_⟩
        obtain ⟨ls, hr⟩ := entry read.present mem req
        obtain ⟨p, held, hp, hg, content⟩ := summary_stored summary.1 hr
        obtain rfl := Option.some.inj ((placed x mem req).symm.trans hp)
        rw [stored] at hg
        exact hg ▸ content
      · cases stored
    · split at stored
      · next found =>
        obtain ⟨head', loop', has⟩ := found
        obtain rfl := Option.some.inj (loop.symm.trans loop')
        obtain ⟨_, content⟩ := c.ranges l g head y loop stored
        exact ⟨has_of_sub A.sub has, (B.content has).trans content⟩
      · cases stored
  · intro l g head p s t ty lo hi base es ks loop stored visit single rooted last syms
    unfold savedAfter at stored
    split at stored
    · next here =>
      subst here
      rcases visit with ⟨_, rfl, x, mem, req, rfl, whole⟩ | ⟨off, _⟩
      · obtain rfl := Option.some.inj (read.head.symm.trans loop)
        split at stored
        · have valid : x.invalid = none := by
            simpa using (Bool.and_eq_true_iff.1 req).1
          obtain ⟨L, hL, track, measured⟩ := chosen x mem valid
          obtain ⟨ls, d, _, hr, hd, _, roots, _, _, rootL, _⟩ := selects x mem req L hL track
          have listed : h.target (headerBases E h) x.name d ∈ [t] := by
            rw [← single, header_summary A hr]
            exact List.mem_map.2 ⟨d, hd, rfl⟩
          have root : d.root = t.root := congrArg RefTarget.root (List.mem_singleton.1 listed)
          have picked := one.apart x mem req (.path p) whole L hL t.root rooted (by
            rw [← root, roots]
            exact rootL)
          exact measured p ty lo hi base es ks picked.symm last stored
        · cases stored
      · exact (off rfl).elim
    · next there =>
      rcases visit with ⟨here, _⟩ | ⟨_, seen⟩
      · exact (there here).elim
      · split at stored
        · next found =>
          obtain ⟨head', loop', has⟩ := found
          obtain rfl := Option.some.inj (loop.symm.trans loop')
          have known : ∀ i ∈ p.steps.flatMap StepR.syms,
              Known i ∧ ∃ root tags e, i = .header l g root tags e := by
            intro i inside
            obtain ⟨now, root, tags, e, eq⟩ := syms i inside
            rcases now with ⟨g', mem, req, L, hL, inL⟩ | ⟨old, _⟩
            · rw [← one.fixed g' mem req L hL] at inL
              obtain ⟨_, _, _, eq'⟩ := headerSteps_tags _ _ _ inL
              exact (there (Sym.header.inj (eq.symm.trans eq')).1).elim
            · exact ⟨old, root, tags, e, eq⟩
          refine c.kept_lengths B loop has stored seen single rooted last known fun i inside => ?_
          obtain ⟨old, root, tags, e, eq⟩ := known i inside
          exact older i old fun _ _ _ _ eq' => there (Sym.header.inj (eq.symm.trans eq')).1
        · cases stored

end Visit

#print axioms Carried.visited

end Kernel.HeaderPaths
