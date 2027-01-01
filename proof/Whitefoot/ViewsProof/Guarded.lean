module

public import Whitefoot.OwnProofs.GuardReads
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.ViewsProof.Written

/-!
# A guard's reads lie under what its body exhibits

An atomic statement's guard is evaluated after the row that begins the
statement, so no statement about a row's accesses speaks of its reads. Each is
one of the statement's guard (`HeadersMatchTheirStatements`), which the two
views' agreement judges with the accesses of the node (`accessesAt`).
-/

@[expose] public section


namespace Kernel

/-- Whether an evaluation of a guard's test in store `s` attempts a read of
place `q`, completed or stuck. The evaluation goes on as `Test.attemptsAll`
does. -/
def Test.Attempts (holding : List ObjId) (s : Store) (q : Place) : Test → Prop
  | .read p k => p = q ∨ (∀ w, p.root ≠ .word w) ∧ ({ kind := .read, place := p } : Access).defined s holding = true ∧
      ∃ h, s.get? p = some h ∧ Attempts holding s q (k h)
  | .result _ => False
  | .outside _ => False

/-- EFF-2 and SHARE-2: where an atomic statement's guard is evaluated, each
place the activation was passed (`PassedIn`) that it attempts to read lies under a place that each
cut of a path the body exhibits reaches in the store of the statement's point. `RowCoverHyp`
says nothing of these reads, which no row makes. The setting is
`GuardReadsDefined`'s, of an execution that launches no parallel group
(`Realized.MemberFree`); #2253 owes the others. -/
def GuardReadsCovered : Prop :=
  ∀ (C P T K : Type) [Code C P] [PointReading P] [DecidableEq T] [TypeSys T] [ContractReads K] (R : Realized C P T) (prog : Prog T K)
    (r : Realization T P) (vm : ViewMap) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (o : ObjId) (h : Atomic) (seen : List (Held × Nat)) (next : P) (fn : String)
    (i : Nat) (g : Fn T K) (v : BodyView T) (q : Place),
    ViewsAgree R.tc R.pr R.prog prog r.states vm → RunsAgree vm R.nodeOf r R.val → ProjectionAgrees prog r → R.MemberFree →
    R.run.Reached m →
    HeadersMatchTheirStatements R → m.ended = none → m.strand? s = some st → st.pending = [] →
    st.mode = .atomic o h seen next → h.words[seen.length]? = none →
    (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
    st.frames = f :: callers → r.site f.point = some (fn, i) → prog.fn? fn = some g → g.body = some v →
    (h.test (seen.map (·.1))).Attempts (h.held o) m.store q → PassedIn (r.states fn i).openedNames m.store f.readAct q →
    ∃ e ∈ exhibited prog g.boundary v, r.underEachCut m m.store f fn i false e.path q

/-- EFF-2 and SHARE-2: each such read of an accepted program lies under a place
an entry of the function's declared row reaches in that store. It is apart from
`CallRowComposes`, which speaks of running frames: a strand whose guard is
evaluated is in the atomic statement's own mode. -/
def GuardReadsDeclared : Prop :=
  ∀ (C P T K : Type) [Code C P] [PointReading P] [DecidableEq T] [TypeSys T] [ContractReads K] (R : Realized C P T) (prog : Prog T K)
    (r : Realization T P) (vm : ViewMap) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (o : ObjId) (h : Atomic) (seen : List (Held × Nat)) (next : P) (fn : String)
    (i : Nat) (g : Fn T K) (v : BodyView T) (q : Place),
    Accepted prog r.states →
    ViewsAgree R.tc R.pr R.prog prog r.states vm → RunsAgree vm R.nodeOf r R.val → ProjectionAgrees prog r → R.MemberFree →
    R.run.Reached m →
    HeadersMatchTheirStatements R → m.ended = none → m.strand? s = some st → st.pending = [] →
    st.mode = .atomic o h seen next → h.words[seen.length]? = none →
    (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
    st.frames = f :: callers → r.site f.point = some (fn, i) → prog.fn? fn = some g → g.body = some v →
    (h.test (seen.map (·.1))).Attempts (h.held o) m.store q → PassedIn (r.states fn i).openedNames m.store f.readAct q →
    ∃ e ∈ g.boundary.row, ∃ p ∈ r.reachedAt m m.store f fn i false ⟨.refParam e.root, e.steps⟩, p.covers q = true

namespace ViewsProof

/-- What a check says of each read a test attempts, it says of one it attempts
at a place. -/
theorem attempt_checked {holding : List ObjId} {s : Store} {check : Test → List Access → Bool} {q : Place} :
    ∀ (t : Test) (acc : List Access), t.attemptsAll holding check s acc = true → t.Attempts holding s q →
      ∃ k acc', check (.read q k) acc' = true := by
  intro t
  induction t with
  | read p k ih =>
    intro acc all attempts
    rcases attempts with rfl | ⟨noWord, defined, h, get, later⟩
    · simp only [Test.attemptsAll, Bool.and_eq_true] at all
      exact ⟨k, acc, all.1⟩
    · cases root : p.root with
      | word w => exact absurd root (noWord w)
      | _ =>
        simp only [Test.attemptsAll, root, defined, get, Bool.and_eq_true] at all
        exact ih h _ all.2 later
  | result b => exact fun _ _ none => False.elim none
  | outside why => exact fun _ _ none => False.elim none

variable {Ty : Type} [DecidableEq Ty]

theorem guardAccesses_listed {kw : ReadWidths} (c : Ctx Ty) (st : AState Ty) (e : Ev Ty) :
    Listed (e.guardAccesses kw c st) (e.guardAccesses oneRead c st) := by
  cases e with
  | atomicBegin x p g =>
    simp only [Ev.guardAccesses]
    exact Listed.flatMap fun q => Listed.append (resolveAccesses_listed c _ q) (valueRead_listed c _ q)
  | _ =>
    simp only [Ev.guardAccesses]
    exact Listed.refl _

end ViewsProof

open ViewsProof in
/-- EFF-2 and SHARE-2: the reads of a waiting guard are covered. -/
theorem guardReadsCovered : GuardReadsCovered := by
  intro C P T K _ _ _ _ _ R prog r vm m s st f callers o h seen next fn i g v q va runs projection free reach headers live hs hp hm words
    others hf site hg hv attempts passed
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have agreed := allAgree_of_agreeing returnAgrees R.run m reach
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  -- the node the strand waits at begins the statement, and nothing else
  have wait : Strands.AtomicWait R.prog R.nodeOf f next := by
    rcases shape.mode with hm' | ⟨_, _, _, _, _, hm', _⟩ | ⟨_, _, _, _, _, _, hf', hm', _, wait⟩ |
      ⟨_, _, _, _, _, _, _, hm'⟩
    · rw [hm] at hm'
      cases hm'
    · rw [hm] at hm'
      cases hm'
    · rw [hm] at hm'
      cases hm'
      rw [hf] at hf'
      cases hf'
      exact wait
    · rw [hm] at hm'
      cases hm'
  have stack := agreed.agree.2 live s st hs
  rw [hf] at stack
  obtain ⟨⟨k, j, b, a, point, body, state, _⟩, _⟩ := stack
  have point : R.nodeOf f.point = some (k, j) := point
  have body : R.prog[k]? = some b := body
  obtain ⟨k', j', b', node, point', body', atNode, _, x, p, guard, last⟩ := wait
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  obtain ⟨_, formed⟩ := StepShares.out_of reach body atNode state
  have only := StepShares.single_of formed last rfl
  have input := Realized.ins_of_stateAt body state
  have input : (analyzeBody R.tc (R.pr k) b).pass.ins[j]? = some (some a) := input
  have named := runs.site f.point k j point
  rw [site] at named
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj named)
  -- the read is the next one the statement's guard makes
  have header := Realized.run_headers free headers m s st f callers o h seen next k j (ctxAt R.tc (R.pr k) b j) a node
    reach.2.2.1 Realized.run_calm live hs hp hm words others hf point
    (by
      show nodeAt? R.tc R.prog R.pr k j = some (ctxAt R.tc (R.pr k) b j, a, node)
      simp [nodeAt?, body, input, atNode, ctxAt])
  obtain ⟨_, acc, ok⟩ := attempt_checked _ [] header.2 attempts
  simp only [guardRealizes] at ok
  obtain ⟨w, index, ok⟩ := any_witness (Bool.and_eq_true_iff.mp ok).2
  have matched := (Bool.and_eq_true_iff.mp ok).1
  have member := List.mem_of_getElem? index
  simp only [guardReads, only] at member
  have plain : w.isWord = false := guardAccesses_plain member
  obtain ⟨l, hl, selects⟩ := List.any_eq_true.mp (matched_storage matched plain)
  have selects := (Bool.and_eq_true_iff.mp selects).1
  -- and one chapter 9's node contributes
  have event := RowOwners.evs_check _ (clauses va.program).accesses body atNode input (pre := []) (post := []) only
  obtain ⟨judged, steps⟩ := event_contributed (tc := R.tc) (pr := R.pr) (b := b) (j := j) hg hv event
  obtain ⟨u, hu, ukind, ulocs, _⟩ := guardAccesses_listed _ _ _ w member
  have own : f.readAct = f.act := free.stack (Realized.run_at.mp reach.2.2.1) hs f (by rw [hf]; exact List.mem_cons_self)
  have mine := judged u (List.mem_append_right _ hu) l (by rw [ulocs]; exact hl)
  have read : (u.kind != .read) = false := by simp [guardAccesses_read hu]
  rw [read] at mine
  have bound : vm.node k j < v.nodes.length := by
    have view : viewAt prog r.states vm k j = some (g, v, vm.node k j, r.states (vm.name k) (vm.node k j)) := by
      unfold viewAt
      rw [hg, Option.bind_some, hv]
      rfl
    exact (node_at va body atNode view).bound
  obtain ⟨y, hy, _, z, root, covers⟩ := contributed_covers va mine steps (m := m) (now := m.store) (fr := f)
    (by rw [runs.values m f, own]; exact selects) (fun write => nomatch write) passed
  obtain ⟨e, exhibits, _, cuts⟩ := exhibited_cut (self := g.boundary) bound hy root
  refine ⟨e, exhibits, fun n len => ?_⟩
  obtain ⟨anchored, path⟩ := cuts n len
  rw [path]
  obtain ⟨d, hd, over⟩ := covers n anchored
  have matchCut := projection _ g v _ hg hv m f site y hy z root n anchored
  exact ⟨d, matchCut.atNode hd, over⟩

open ViewsProof in
/-- EFF-2 and SHARE-2: the reads of a waiting guard lie under the declared row. -/
theorem guardReadsDeclared : GuardReadsDeclared := by
  intro C P T K _ _ _ _ _ R prog r vm m s st f callers o h seen next fn i g v q accepts va runs projection free reach headers live hs hp
    hm words others hf site hg hv attempts passed
  obtain ⟨e, member, covers⟩ := guardReadsCovered C P T K R prog r vm m s st f callers o h seen next fn i g v q va runs
    projection free reach headers live hs hp hm words others hf site hg hv attempts passed
  obtain ⟨w, hw, _, len, path⟩ := entry_states (accepted_function accepts (List.mem_of_find?_eq_some hg) hv).2.2 member
  refine ⟨w, hw, ?_⟩
  rw [← path]
  exact covers w.steps.length len

end Kernel
