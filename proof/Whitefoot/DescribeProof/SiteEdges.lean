module

public import Whitefoot.DescribeProof.Formed
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.SourceLaunches

/-!
# The symbolic code at a member's statement (part L8, #2024)

The statement of an overlap member is a call of a function of the source
(`member_statement`). Of the symbolic code there:

- no edge of it opens an atomic statement's state (`opens_call`), so the
  activation that reached the site keeps the places of the states it opened;
- no join is at a point with a role in a site, which no edge goes to
  (`joinOf_marked`, `joinOf_member`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SiteEdges

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## Acts that open no state -/

/-- Whether an act opens an atomic statement's state. -/
def opening : Act σ → Bool
  | .atomic .. => true
  | _ => false

/-- No act of a list opens a state. -/
def Closed (acts : List (Act σ)) : Prop := ∀ a ∈ acts, opening a = false

theorem closed_append {xs ys : List (Act σ)} (h : Closed xs) (h' : Closed ys) : Closed (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem closed_nil : Closed ([] : List (Act σ)) := fun _ h => by cases h

theorem closed_rootless {acts : List (Act σ)} (h : Rootless acts) : Closed acts := fun a mem => by
  have := h a mem
  cases a <;> first | rfl | exact absurd this (by simp [rooting])

theorem opens_closed {e : SymEdge σ} (h : Closed e.acts) : e.opens = [] := by
  unfold SymEdge.opens
  refine List.filterMap_eq_nil_iff.2 fun a mem => ?_
  have := h a mem
  cases a <;> first | rfl | exact absurd this (by simp [opening])

theorem mkEdge_closed {f : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {call : Option (SymCall σ)} {owns : List (String × String)} (h : Closed acts) :
    ∀ e ∈ mkEdge f pt established k q acts call owns, Closed e.acts := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, he⟩ := List.mem_map.1 he
  have leaves : ∀ l : List String, Closed (l.map (Act.leave (σ := σ))) := by
    intro l a mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    rfl
  cases call with
  | none =>
    subst he
    exact closed_append h (leaves _)
  | some c =>
    subst he
    exact h

theorem call_rootless {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : Rootless acts := by
  suffices Gives (callInfoOf rd fuel dc nm result site) fun x => Rootless x.1 from this _ h
  unfold callInfoOf callInfoBy
  dsimp only
  refine gives_map (Q := fun ys => ∀ y ∈ ys, Rootless y.2.1) (gives_mapM _ fun ⟨n, a⟩ _ => ?_) fun ys hys =>
    rootless_flat fun y hy => hys y hy
  refine gives_bind (gives_any _) fun ty _ => ?_
  refine gives_bind (((walks_eat rd fuel).atom _ _).imp fun _ eaten => eaten.rootless) fun ⟨_, _⟩ ha => ?_
  exact gives_some ha

theorem start_rootless {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat}
    {caller : String} {e : Tree} {launch : String → String} {result site : String} {acts : List (Act σ)}
    {info : CallInfo σ} (h : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) : Rootless acts := by
  suffices Gives (startCall prm sp src caller rd fuel e launch result site) fun x => Rootless x.1 from this _ h
  unfold startCall
  refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  dsimp only
  refine gives_bind (Q := fun x => Rootless x.1) (fun x found => call_rootless (info := x.2) found) fun ⟨_, _⟩ h => ?_
  exact gives_bind (gives_any _) fun _ _ => gives_some h

/-- The release of a call statement's results makes no act but the ends of
scopes. -/
theorem release_closed {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
    {s : Tree} {rd : ActReads σ} {fuel : Nat} (phase : pt.phase = 3) (kind : s.prod = "expr_stmt") :
    ∀ e ∈ stmtEdges prm sp src f pt s rd fuel, Closed e.acts := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase
  subst phase
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  have at_ : (leavePhase 0 ≤ 3) = False := eq_false (by decide)
  intro e he
  simp only [stmtEdges, at_, test, kind, Option.getD_none, ↓reduceIte] at he
  exact mkEdge_closed closed_nil e he

/-- No edge from an expression statement's first phase opens a state. -/
theorem stmtEdges_closed {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
    {s : Tree} {rd : ActReads σ} {fuel : Nat} (phase : pt.phase = 0) (kind : s.prod = "expr_stmt") :
    ∀ e ∈ stmtEdges prm sp src f pt s rd fuel, Closed e.acts := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase
  subst phase
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  intro e he
  cases kids : s.kids with
  | nil =>
    simp only [stmtEdges, early0, test, kind, kids, Option.getD_none, ↓reduceIte] at he
    cases he
  | cons c rest =>
    cases declared : declaredCall? prm sp src f.name (.node "expr" [c]) with
    | some dc =>
      simp only [stmtEdges, early0, test, kind, kids, declared, Option.getD_none, ↓reduceIte] at he
      split at he
      · rename_i found
        exact mkEdge_closed (closed_rootless (call_rootless found)) e he
      · cases he
    | none =>
      cases spawn : startedCall? prm src f.name (.node "expr" [c]) with
      | some _ =>
        simp only [stmtEdges, early0, test, kind, kids, declared, spawn, Option.getD_none, ↓reduceIte] at he
        split at he
        · rename_i found
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
          exact mkEdge_closed (closed_rootless (start_rootless found)) e' he'
        · cases he
      | none =>
        cases object : objectOf prm src (.node "expr" [c]) with
        | some p =>
          simp only [stmtEdges, early0, test, kind, kids, declared, spawn, object, Option.getD_none, Option.isSome_some,
            ↓reduceIte] at he
          split at he
          · split at he
            · rename_i found _
              obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
              refine mkEdge_closed ?_ e' he'
              refine closed_append (closed_append (closed_rootless (atom_rootless found)) ?_) closed_nil
              intro a mem
              rw [List.mem_singleton.1 mem]
              rfl
            · cases he
          · cases he
        | none =>
          simp only [stmtEdges, early0, test, kind, kids, declared, spawn, object, Option.getD_none, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at he
          split at he
          · rename_i found
            exact mkEdge_closed (closed_rootless (expr_rootless found)) e he
          · cases he

/-! ## A member's statement -/

/-- What the launch asks of a member's statement (`siteMember`). -/
structure MemberStatement (prm : RowParams) (src : Source) (s : SourceSite) (f : SourceFn) (p : SPos) (s0 : Tree) :
    Prop where
  at_ : stmtAt f.body p = some s0
  kind : s0.stmt.prod = "expr_stmt"
  whole : partMove? (scopeAt f p) s0.stmt = none
  call : ∃ c rest, s0.stmt.kids = c :: rest ∧ (callOf prm src (.node "expr" [c])).isSome = true
  leads : s.leadsOn f p = true

/-- A member launched as a call read in the activation that reached the site
is of such a statement. -/
theorem member_statement {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn} {inside : Option MemberAt}
    {act : ActId} {refs : List (String × Held)} {p : SPos} {e : SourcePt × List (String × Held)}
    (h : siteMember prm src s f inside act refs p = .ok e) (read : e.1.callAct?.isSome = true) :
    ∃ s0, MemberStatement prm src s f p s0 := by
  unfold siteMember at h
  split at h
  · cases h
  · rename_i pi info
    obtain ⟨s0, at_, eq⟩ := Option.map_eq_some_iff.1 info
    subst eq
    split at h
    · cases h
    · rename_i whole
      split at h
      · cases h
      · rename_i leads
        split at h
        · rename_i call
          have call := (Bool.and_eq_true_iff.1 call).2
          unfold callStatement at call
          obtain ⟨kind, called⟩ := Bool.and_eq_true_iff.1 call
          have called : (s0.stmt.kids.head?.bind fun c => callOf prm src (.node "expr" [c])).isSome = true := called
          cases kids : s0.stmt.kids with
          | nil =>
            rw [kids] at called
            cases called
          | cons c rest =>
            rw [kids] at called
            exact ⟨s0, at_, beq_iff_eq.1 kind, whole, ⟨c, rest, kids, called⟩, by simpa using leads⟩
        · cases h
          simp [MemberAt.next_called] at read

private theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem members_each {α β : Type} {g : α → Except String β} : ∀ {ps : List α} {ms : List β}, ps.mapM g = .ok ms →
    ∀ p ∈ ps, ∃ e, g p = .ok e
  | [], _, _, _, hp => by cases hp
  | q :: ps, ms, ok, p, hp => by
    rw [List.mapM_cons] at ok
    obtain ⟨e, he, ok⟩ := bind_ok ok
    obtain ⟨es, hes, _⟩ := bind_ok ok
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨e, he⟩
    · exact members_each hes p hp

/-- A formed site begins at its first statement. -/
theorem positions_cons {s : SourceSite} (two : 2 ≤ s.count) (placed : s.first ≠ []) :
    ∃ rest, s.positions = s.first :: rest := by
  obtain ⟨n, count⟩ : ∃ n, s.count = n + 1 := ⟨s.count - 1, by omega⟩
  have head : s.first.dropLast ++ [s.first.getLast?.getD 0 + 0] = s.first := by
    rcases List.eq_nil_or_concat s.first with none_ | ⟨init, last, eq⟩
    · exact absurd none_ placed
    · rw [eq]
      simp
  refine ⟨((List.range n).map Nat.succ).map fun k => s.first.dropLast ++ [s.first.getLast?.getD 0 + k], ?_⟩
  unfold SourceSite.positions
  rw [count, List.range_succ_eq_map, List.map_cons]
  exact congrArg (· :: _) head

/-! ## The code at the statement -/

theorem lookup_absent {α β : Type} [BEq α] [LawfulBEq α] (k : α) : ∀ l : List (α × β), (∀ x ∈ l, x.1 ≠ k) →
    l.lookup k = none
  | [], _ => rfl
  | (a, b) :: l, h => by
    have ne : (k == a) = false := beq_false_of_ne (Ne.symm (h (a, b) List.mem_cons_self))
    rw [List.lookup_cons, ne]
    exact lookup_absent k l fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- A function of a source's symbolic code is built with some settled
headers. -/
theorem part_opened (R : Reader) (src : SourceProgram) (reads : R.Reads src) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) :
    (partOf R src f).opened = (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
        (fun e => if e.opens.isEmpty then none else some (e.src, e.opens)) ∧
      (partOf R src f).joins = ((fnJoined (R.params src) (R.stateParams src) (R.source src) f).filterMap (·.2.2)).map
        fun (q, j, _) => (q, j) := by
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have built : ∀ settled : List (SPt × HeaderInfo),
      (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).opened =
        (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
          (fun e => if e.opens.isEmpty then none else some (e.src, e.opens)) ∧
      (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).joins =
        ((fnJoined (R.params src) (R.stateParams src) (R.source src) f).filterMap (·.2.2)).map
          fun (q, j, _) => (q, j) := by
    intro settled
    unfold buildFn
    rw [entry]
    exact ⟨rfl, rfl⟩
  unfold partOf settledFn
  dsimp only
  split
  · exact built []
  · split
    · exact built _
    · exact built []

private theorem keyed_same {α β : Type} {k : α → β} : ∀ {l : List α}, (l.map k).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → k a = k b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, nd, a, b, ha, hb, same => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.2 ⟨b, hb', same.symm⟩) nd.1
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd (List.mem_map.2 ⟨a, ha', same⟩) nd.1
      · exact keyed_same nd.2 ha' hb' same

/-- A point opens no state where no edge from it does. -/
theorem opens_none {R : Reader} {src : SourceProgram} (reads : R.Reads src) {f : SourceFn} {pt : SourcePt}
    (fn : (R.source src).fn? pt.fn = some f)
    (closed : ∀ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f pt, Closed e.acts) :
    (R.symbolic src).opens pt = [] := by
  have hf : f ∈ (R.source src).fns := List.mem_of_find?_eq_some fn
  have named : f.name = pt.fn := by
    have found := List.find?_some (p := fun g : SourceFn => g.name == pt.fn) fn
    exact beq_iff_eq.1 found
  have opened : (R.symbolic src).opened = (R.source src).fns.flatMap fun f => (partOf R src f).opened := by
    change ((R.source src).fns.map (partOf R src)).flatMap (·.opened) = _
    rw [List.flatMap_map]
  unfold SrcCode.opens
  rw [lookup_absent, Option.getD_none]
  intro x hx same
  rw [opened] at hx
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
  rw [(part_opened R src reads hg).1] at hx
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 hx
  have he := (List.mem_filter.1 he).1
  rw [fnEdges_eq] at he
  obtain ⟨he, gfn, _, _⟩ := edge_at _ _ _ g (List.mem_filter.1 he).1
  split at eq
  · cases eq
  · rename_i some_
    have at_ : e.src = pt := by
      rw [← same]
      exact congrArg Prod.fst (Option.some.inj eq)
    rw [at_] at he gfn
    obtain rfl : f = g := keyed_same reads.functionKeys hf hg (named.trans gfn)
    exact some_ (by simp [opens_closed (closed e he)])

/-- Neither the row at a member's statement nor the release of its results opens
a state. -/
theorem opens_call {R : Reader} {src : SourceProgram} (reads : R.Reads src) {s : SourceSite} {f : SourceFn}
    {pt : SourcePt} {s0 : Tree} (fn : (R.source src).fn? pt.fn = some f) (phase : pt.phase = 0 ∨ pt.phase = 3)
    (member : MemberStatement (R.params src) (R.source src) s f pt.pos s0) : (R.symbolic src).opens pt = [] := by
  refine opens_none reads fn fun e he => ?_
  have listed : listStage? (R.params src) (R.source src) f.name s0.stmt pt.phase = none := by
    simp [listStage_eq, member.kind]
  simp only [symEdgesOf, member.at_, listed, statementMove_none member.whole] at he
  rcases phase with phase | phase
  · exact stmtEdges_closed phase member.kind e he
  · exact release_closed phase member.kind e he

/-- No join is at a point with a caller: a member's, or one a site is launched
from. -/
theorem joinOf_marked {R : Reader} {src : SourceProgram} (reads : R.Reads src) {pt : SourcePt}
    (marked : pt.caller ≠ none) : (R.symbolic src).joinOf pt = none := by
  have joins : (R.symbolic src).joins = (R.source src).fns.flatMap fun f => (partOf R src f).joins := by
    change ((R.source src).fns.map (partOf R src)).flatMap (·.joins) = _
    rw [List.flatMap_map]
  unfold SrcCode.joinOf
  refine lookup_absent pt _ fun x hx same => ?_
  rw [joins] at hx
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
  rw [(part_opened R src reads hg).2] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨z, hz, eq⟩ := List.mem_filterMap.1 hy
  unfold fnJoined at hz
  obtain ⟨q, hq, made⟩ := List.mem_filterMap.1 hz
  have at_ : y.1 = q := by
    unfold joinedOf at made
    dsimp only at made
    split at made
    · cases made
    · cases made
      cases eq
    · split at made
      · cases made
        cases eq
        rfl
      · cases made
  have target : q.caller = none := by
    unfold joinTargets at hq
    obtain ⟨⟨e', vs, last, hdr⟩, hc, goes⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hq)
    obtain ⟨e, he, chain⟩ := List.mem_map.1 hc
    have edge : e' = e := by
      have edge := chainOf_edge g ((R.stateParams src).localInvariant g) e
      rw [chain] at edge
      exact edge
    dsimp only at goes
    split at goes
    · rw [← Option.some.inj goes, edge]
      exact (live_arrives _ _ _ g e he).2.2.1
    · cases goes
  have same : y.1 = pt := same
  exact marked (by rw [← same, at_]; exact target)

/-- No join is at a point of a member read in the activation that reached its
site. -/
theorem joinOf_member {R : Reader} {src : SourceProgram} (reads : R.Reads src) {pt : SourcePt}
    (member : pt.callAct?.isSome = true) : (R.symbolic src).joinOf pt = none :=
  joinOf_marked reads fun no => by
    simp only [SourcePt.callAct?, no] at member
    cases member

end SiteEdges
end DescribeProof
end Kernel
