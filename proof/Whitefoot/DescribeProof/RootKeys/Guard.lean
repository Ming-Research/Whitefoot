module

public import Whitefoot.DescribeProof.RootKeys.Readings
public import Whitefoot.SourceGuards

/-!
# The binding seen by an atomic guard (part L8)

The additional reading of a guard is local to the entry edge. A later
assignment in the block may prevent the ordinary reading from giving
this binding a root. On the entry edge the handles are read first, then
the states are opened and their references declared. A guard cannot
exchange two values, so no later act on this edge replaces the reference.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootKeys

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {r : String} {acts : List (Act σ)}

/-- Before scope exits the only changes to root versions are fresh
bindings and the consumption of an operand. -/
def Later : Act σ → Prop
  | .atomic .. | .declare .. => True
  | a => replaces a = false

def During (acts : List (Act σ)) : Prop := ∀ a ∈ acts, Later a

theorem During.cons {a : Act σ} (ok : Later a) (tail : During acts) : During (a :: acts) :=
  fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ ok) (tail b)

theorem during_nil : During ([] : List (Act σ)) := fun _ h => by cases h

theorem During.append {xs ys : List (Act σ)} (h : During xs) (g : During ys) : During (xs ++ ys) :=
  fun a ha => (List.mem_append.1 ha).elim (h a) (g a)

theorem During.plain (h : During acts) : Formed.Plain acts := by
  intro a ha
  have ok := h a ha
  cases a <;> first | rfl | cases ok

def Opens (r : String) (acts : List (Act σ)) : Prop :=
  ∃ pre x v ty ver post, During pre ∧
    acts = pre ++ .form v (referentName r) [] ty none :: .declare x r v ver :: post ∧ During post

theorem Opens.before {xs : List (Act σ)} (h : Opens r acts) (first : During xs) : Opens r (xs ++ acts) := by
  obtain ⟨pre, x, v, ty, ver, post, more, rfl, rest⟩ := h
  exact ⟨xs ++ pre, x, v, ty, ver, post, first.append more, (List.append_assoc ..).symm, rest⟩

theorem Opens.after {xs : List (Act σ)} (h : Opens r acts) (all : During xs) : Opens r (acts ++ xs) := by
  obtain ⟨pre, x, v, ty, ver, post, first, rfl, rest⟩ := h
  exact ⟨pre, x, v, ty, ver, post ++ xs, first, by simp only [List.append_assoc, List.cons_append], rest.append all⟩

def Binds (r : String) (acts : List (Act σ)) : Prop :=
  ∃ body exits, acts = body ++ exits ∧ Opens r body ∧ ∀ a ∈ exits, lets a = true

/-- Passing a local invariant can postpone scope exits. The declaration
and all preceding acts stay together. -/
theorem Binds.partition (h : Binds r acts) {keep : Act σ → Bool}
    (off : ∀ a, lets a = false → keep a = false) : Binds r (acts.partition keep).2 := by
  obtain ⟨body, exits, rfl, opens, leaves⟩ := h
  have plain : Formed.Plain body := by
    obtain ⟨_, _, _, _, _, _, first, rfl, rest⟩ := opens
    exact plain_append first.plain (plain_cons rfl (plain_cons rfl rest.plain))
  have same : body.filter (not ∘ keep) = body :=
    List.filter_eq_self.2 fun a ha => by simp [off a (plain a ha)]
  refine ⟨body, exits.filter (not ∘ keep), ?_, opens, fun a ha => leaves a (List.mem_filter.1 ha).1⟩
  simp only [List.partition_eq_filter_filter, List.filter_append, same]

theorem binds_state {sp : SourceStateParams σ} {rd : ActReads σ} {nm : Nat → String → String} :
    ∀ (l : List ((Tree × String × String) × Nat)) {as : List (Act σ)}, stateBinds sp rd nm l = some as →
      During as ∧ ∀ y ∈ l, Opens y.1.2.2 as
  | [], _, made => by
    rw [stateBinds] at made
    cases made
    exact ⟨during_nil, fun _ h => by cases h⟩
  | ((target, x, binder), i) :: rest, _, made => by
    rw [stateBinds] at made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨sty, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨rty, _, made⟩ := Option.bind_eq_some_iff.1 made
    dsimp only at made
    obtain ⟨more, tail, made⟩ := Option.bind_eq_some_iff.1 made
    obtain rfl := Option.some.inj made
    obtain ⟨later, binds⟩ := binds_state rest tail
    constructor
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · trivial
        · rfl
        · trivial
      · exact later a ha
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨[.atomic (referentName binder) (nm i "state") sty (nm i "atomic")],
          x, nm i "reference", rty, nm i "binding", more, During.cons trivial during_nil, rfl, later⟩
      · exact (binds y hy).before (xs := [.atomic (referentName binder) (nm i "state") sty (nm i "atomic"),
          .form (nm i "reference") (referentName binder) [] rty none, .declare x binder (nm i "reference") (nm i "binding")])
          (During.cons trivial (During.cons rfl (During.cons trivial during_nil)))

theorem target_binds {sp : SourceStateParams σ} {rd : ActReads σ} {nm : Nat → String → String}
    {s t : Tree} {x : String} {pos : SPos} (target : (x, t) ∈ atomicTargets s)
    (made : stateBinds sp rd nm (((atomicTargets s).map (·.2)).zip (atomicBindings s pos)).zipIdx = some acts) :
    Opens (binderName x (pos ++ [0])) acts := by
  have mem : (t, x, binderName x (pos ++ [0])) ∈ ((atomicTargets s).map (·.2)).zip (atomicBindings s pos) := by
    unfold atomicBindings
    rw [List.zip_map']
    exact List.mem_map.2 ⟨_, target, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mem
  exact (binds_state _ made).2 (_, i) (List.mk_mem_zipIdx_iff_getElem?.2 hi)

theorem later_operand {a : Act σ} (h : replaces a = false) : Later a := by
  cases a <;> first | exact h | trivial

theorem made_binds {f : SourceFn} {pt : SourcePt} {q : Option Arrival} {e : SymEdge σ}
    {owns : List (String × String)} (h : Opens r acts) (mem : e ∈ mkEdge f pt [] 0 q acts none owns) :
    e.call = none ∧ e.start = none ∧ e.exit = none ∧ Binds r e.acts := by
  unfold mkEdge at mem
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 mem
  refine ⟨rfl, rfl, rfl, acts, _, rfl, h, ?_⟩
  intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  rfl

set_option maxHeartbeats 800000 in
theorem atomic_edge {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {pt : SourcePt} {e : SymEdge σ} {s t : Tree} {x : String} (phase : pt.phase = 0)
    (hs : stmtAt f.body pt.pos = some s) (is : s.stmt.prod = "atomic_stmt")
    (target : (x, t) ∈ atomicTargets s.stmt) (safe : guardWritesOf prm src f.name s.stmt = [])
    (mem : e ∈ symEdgesOf prm sp src f pt) :
    e.call = none ∧ e.start = none ∧ e.exit = none ∧ Binds (binderName x (pt.pos ++ [0])) e.acts := by
  have listed : listStage? prm src f.name s.stmt 0 = none := by simp [listStage_eq, is]
  have moved : partMove? (scopeAt f pt.pos) s.stmt = none := by simp [partMove?, endedOwners, rowExprs, is]
  have test : testKind? s.stmt = none := by simp [testKind?, valueForm?, is]
  simp only [symEdgesOf, hs, phase, listed, statementMove_none moved, stmtEdges, early0, test, is, Option.getD_none, ↓reduceIte] at mem
  split at mem
  · next b bs handles binds gs entry _ read made guard_ _ =>
    have handlesOk : During handles := fun a ha => later_operand ((RootTypes.reads_operands _ read).kept a ha)
    refine made_binds (((target_binds target made).before handlesOk).after ?_) mem
    split at guard_
    · next g hg =>
      obtain ⟨⟨_, _⟩, eval, eq⟩ := Option.map_eq_some_iff.1 guard_
      cases eq
      have quiet := expr_operands (SourceGuards.guardWritesOf_nil safe hg).2 eval
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact later_operand (quiet.kept a ha)
      · cases List.mem_singleton.1 ha
        rfl
    · cases guard_
      exact fun _ h => by cases h
  · cases mem

/-- An atomic statement has no edge at the phase of a loop's header, which is
where a point that launches a loop's iterations is read (`sourcePhase`). -/
theorem atomic_header {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {pt : SourcePt} {s : Tree} (phase : pt.phase = 2) (hs : stmtAt f.body pt.pos = some s)
    (is : s.stmt.prod = "atomic_stmt") : symEdgesOf prm sp src f pt = [] := by
  refine Classical.byContradiction fun some_ => ?_
  have listed : listStage? prm src f.name s.stmt pt.phase = none := by simp [listStage_eq, is]
  rcases CallEdges.symEdges_later hs some_ listed with (zero | joined) | later | ⟨moved, _⟩
  · exact absurd (phase.symm.trans zero) (by decide)
  · exact absurd (phase.symm.trans joined.1) (by decide)
  · rw [phase, is] at later
    simp [laterAt] at later
  · exact absurd (phase.symm.trans moved) (by decide)

end Kernel.DescribeProof.RootKeys
