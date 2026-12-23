import Fixtures.OwnershipAtomicRealizesWalk1
import Fixtures.OwnershipAtomicRealizesWalk2
import Fixtures.OwnershipAtomicRealizesWalk3
import Fixtures.OwnershipAtomicRealizesWalk4
import Fixtures.OwnershipAtomicRealizesWalk5
import Fixtures.OwnershipAtomicRealizesWalk6
import Fixtures.BoundContextSchedules
import Fixtures.LoweringWalks
import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.WalkOrder

/-!
# The first case's transcription realizes its program (#1224)

`firstAtomic`, the first case `tests/programs/bound_context_block_end.wf`
transcribed by hand into chapter 7's bodies and lowered by the fixtures'
lowering (`OwnershipAtomic.lean`), realizes its program under every
environment (`firstAtomic_realizes`), with the valuation that gives each
symbol its own number, the program naming none a loop rebinds:

- the program's decidable premises, the agreement of the states the rows
  read with the analysis, and the absence of a valid reference variable a
  loop may rebind are kernel checks (`firstAtomic_static`,
  `firstAtomic_insAgree`, `firstAtomic_rebound`);
- the fixtures' type property table is lawful (`cells_lawful`): every
  subscript cell is injective below the capacity, a ring's slot
  `(h + i) mod c` included, a slot within capacity stays within it, no row is
  a run of segments, and no primitive type is a handle;
- the lowering's creations carry their types' walks
  (`lowering_creationsWalkTheirType`);
- the kernel's walk of every interleaving (`firstAtomic_walk`), checked as
  its top to depth 16 (`firstAtomic_top`) and 102 subtrees
  (`OwnershipAtomicRealizesWalk1.lean` to `OwnershipAtomicRealizesWalk6.lean`)
  joined by `walk_of_split_at` (`WalkSplit.lean`), gives the step clause and,
  by its test that every object a strand's atomic statement holds or has
  begun on lives, `StatementObjectsLive` (`realizes_of_walk`,
  `WalkRealizes.lean`).

Every machine an execution reaches then meets the premises of the
statements about runs (`firstAtomic_premises`), its trace free of races by
the walk's test at each end, and part L4's proved `ReleaseWalkOrder` holds of
the first case (`firstAtomic_releaseWalkOrder`): every object's walk is the
derived walk of a type, and every release a scope exit makes applies the
derived walk of the type its node's release names.

Two controls show the walk's test at each machine is what refuses a lowering
whose step does not realize its node: a lowering whose further handle is
written to another binding walks true without the realization and false with
it.
-/

namespace OwnFixture

open Kernel

/-- A property every row of `rows` and every default row has holds of the
row of every type. -/
private theorem row_all {p : TRow → Bool} (hd : ∀ t, p { name := t } = true) (hr : rows.all p = true)
    (t : T) : p (row t) = true := by
  unfold row
  cases h : rows.find? (·.name == t) with
  | none => exact hd t
  | some r => exact List.all_eq_true.mp hr r (List.mem_of_find?_eq_some h)

/-- No row of the table is a run of segments. -/
private theorem row_segmented (t : T) : (row t).segmented = false := by
  have h := row_all (p := fun r => !r.segmented) (fun _ => rfl) (by decide) t
  simpa using h

/-- No primitive row is a handle. -/
private theorem row_primitive_handle (t : T) (ht : (row t).primitive = true) : (row t).handle = false := by
  have h := row_all (p := fun r => !r.primitive || !r.handle) (fun _ => rfl) (by decide) t
  simpa [ht] using h

/-- Every subscript cell of the table says distinct offsets select distinct
slots. -/
private theorem subscriptOf_injective (t : T) : (subscriptOf t).injective = true := by
  unfold subscriptOf
  split <;> rfl

/-- `a mod c` for `a` below twice `c`. -/
private theorem mod_below_twice {a c : Nat} (h2 : a < 2 * c) : a % c = if a < c then a else a - c := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A ring's slots `(h + i) mod c` of distinct offsets below `c` are
distinct. -/
private theorem ring_slot_inj {h c i k : Nat} (hi : i < c) (hk : k < c)
    (heq : (h + i) % c = (h + k) % c) : i = k := by
  have hc : 0 < c := by omega
  have hr : h % c < c := Nat.mod_lt _ hc
  rw [Nat.add_mod h i, Nat.add_mod h k, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk,
    mod_below_twice (show h % c + i < 2 * c by omega), mod_below_twice (show h % c + k < 2 * c by omega)] at heq
  generalize h % c = r at heq hr
  split at heq <;> split at heq <;> omega

/-- `c == 0` is false where some offset lies below `c`. -/
private theorem beq_zero_false {i c : Nat} (hi : i < c) : (c == 0) = false := by
  cases c with
  | zero => omega
  | succ _ => rfl

/-- Two offsets below the capacity that select one slot are equal. -/
private theorem subscriptOf_slot_inj (t : T) {h c i k : Nat} (hi : i < c) (hk : k < c)
    (heq : (subscriptOf t).slot h c i = (subscriptOf t).slot h c k) : i = k := by
  unfold subscriptOf at heq
  by_cases hring : (row t).ring = true
  · rw [ite_eq_left hring] at heq
    dsimp only at heq
    rw [beq_zero_false hi] at heq
    simp only [Bool.false_eq_true, ↓reduceIte] at heq
    exact ring_slot_inj hi hk heq
  · rw [ite_eq_right hring] at heq
    exact heq

/-- The fixtures' cells are lawful [TYPE-12]. -/
theorem cells_lawful : LawfulCells cells := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide,
    fun t _ => ⟨subscriptOf_injective t, row_segmented t⟩⟩
  · intro t _ h c n hn i k hi hk heq
    exact subscriptOf_slot_inj t (by omega) (by omega) heq
  · intro t _ h c
    refine ⟨fun i hi => ?_, fun _ _ => subscriptOf_slot_inj t⟩
    change (subscriptOf t).slot h c i < c
    unfold subscriptOf
    by_cases hring : (row t).ring = true
    · rw [ite_eq_left hring]
      dsimp only
      rw [beq_zero_false hi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.mod_lt _ (by omega)
    · rw [ite_eq_right hring]
      exact hi
  · intro t _
    exact subscriptOf_injective t
  · intro t _
    exact subscriptOf_injective t
  · intro t ht
    change (row t).segmented = true at ht
    rw [row_segmented] at ht
    cases ht
  · intro t ht
    exact ⟨row_primitive_handle t ht, rfl⟩

/-- The states a lowering's rows read are the analysis's wherever its list
agrees with the analysis (`Lowered.insAgree`). -/
theorem insOf_eq (L : Lowered) (h : L.insAgree = true) :
    ∀ fn b, L.prog[fn]? = some b → L.insOf fn b = (analyzeBody cells (L.pr fn) b).pass.ins := by
  intro fn b hb
  unfold Lowered.insOf
  cases hf : L.ins.find? (·.1 == fn) with
  | none => rfl
  | some p =>
    obtain ⟨fn', t⟩ := p
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : fn' = fn := by simpa using List.find?_some hf
    subst hfn
    have hag := List.all_eq_true.mp h (fn', t) hmem
    simp only [hb] at hag
    simpa using hag

/-- Every subtree of the walk is true. -/
theorem firstAtomic_subtrees : SubtreesFrom 0 :=
  firstAtomic_subtrees_0 <| firstAtomic_subtrees_17 <| firstAtomic_subtrees_34 <| firstAtomic_subtrees_51 <|
    firstAtomic_subtrees_68 <| firstAtomic_subtrees_85 subtreesFrom_end

/-- The top of the walk: every machine above depth 16 passes the test at
each machine, each machine where no strand has a step above it passes the
test at each end, and every machine at depth 16 is reached by a listed path. -/
theorem firstAtomic_top :
    walkTop firstAtomic ({} : Env).unordered (realizedTest firstAtomic) raceFreeEnd firstAtomicFrontier 16 []
      (Machine.start firstAtomic) = true := by
  decide +kernel

/-- The kernel's walk of every interleaving of `firstAtomic`: no execution
takes 34 steps, every machine passes `realizedTest` and every end
`raceFreeEnd`. -/
theorem firstAtomic_walk :
    walk firstAtomic ({} : Env).unordered (realizedTest firstAtomic) (fun _ _ => ()) raceFreeEnd 34 ()
      (Machine.start firstAtomic) = true :=
  walk_of_split_at (n := 18) (d := 16) firstAtomic_top fun p hp => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    have h := firstAtomic_subtrees k (Nat.zero_le k)
    unfold firstAtomicSubtree at h
    rw [hk] at h
    exact h

/-- The program's decidable premises. -/
theorem firstAtomic_static : staticPremises cells firstAtomic.pr firstAtomic.prog = true := by
  decide +kernel

/-- The states on entry the rows read are the analysis's. -/
theorem firstAtomic_insAgree : firstAtomic.insAgree = true := by
  decide +kernel

/-- No valid reference variable is one a loop may rebind. -/
theorem firstAtomic_rebound : noReboundHolders cells firstAtomic.pr firstAtomic.prog = true := by
  decide +kernel

/-- The program declares no named constant, so the start holds them all. -/
theorem firstAtomic_consts :
    constantsHeld cells firstAtomic.prog (Machine.start firstAtomic : Machine Pt).store = true := by
  decide +kernel

/-- The test at each machine of the walk gives `envFree`, the record of the
trace and `realizedAt`. -/
theorem realizedTest_parts (L : Lowered) (m : Machine Pt) (h : realizedTest L m = true) :
    envFree L m = true ∧ m.record = true ∧
      realizedAt L cells L.prog L.pr { node := fun p => some p } Sym.own L.insOf m = true := by
  simp only [realizedTest, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- The test at each machine of the walk gives `statementObjectsLiveB`. -/
theorem realizedTest_live (L : Lowered) (m : Machine Pt) (h : realizedTest L m = true) :
    statementObjectsLiveB m = true := by
  simp only [realizedTest, Bool.and_eq_true] at h
  exact h.2

/-- The only creating node of the two bodies shares a word. This bound
comes from the program, independently of the realization proof. -/
theorem firstAtomic_creationTypes : firstAtomic.prog.creationTypes = ["u64"] := by
  decide +kernel

/-- The first case's transcription, lowered, realizes its program under
every environment. -/
theorem firstAtomic_realizes (env : Env) :
    RealizesProgram firstAtomic env cells firstAtomic.pr firstAtomic.prog { node := fun p => some p }
      (fun _ _ => Sym.own) := by
  have checked := realizedTest_parts firstAtomic
  simp only [firstAtomic_creationTypes] at checked
  refine realizes_of_walk (types := fun _ => ["u64"]) firstAtomic_static rfl
    (.empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel))
    (lowering_creationsWalkTheirType firstAtomic rfl) cells_lawful ?_
    firstAtomic_rebound (insOf_eq firstAtomic firstAtomic_insAgree) firstAtomic_walk checked
    (realizedTest_live firstAtomic) ?_ env
  · intro _ _ _ _ created
    rw [← firstAtomic_creationTypes]
    exact created.declared fun _ => rfl
  -- This program supplies no positive answers, at any node.
  intro m _ _ _ _ _ _ fn j _ p q h
  change false = true at h
  contradiction

/-- Every machine an execution of the first case reaches meets the premises
of the statements about runs. -/
theorem firstAtomic_premises (env : Env) (m : Machine Pt)
    (hr : Reaches firstAtomic env (Machine.start firstAtomic) m) :
    RunPremises firstAtomic env cells firstAtomic.pr firstAtomic.prog { node := fun p => some p }
      (fun _ _ => Sym.own) m :=
  runPremises_of_walk firstAtomic_realizes firstAtomic_walk (realizedTest_parts firstAtomic)
    (fun _ x h => by simpa [raceFreeEnd] using h) (fun _ _ _ => rfl) firstAtomic_consts env m hr

/-- The first case's run, as the statements of part L4 take it. -/
def firstRealized (env : Env) : Realized Lowered Pt T :=
  ⟨firstAtomic, env, cells, firstAtomic.pr, firstAtomic.prog, { node := fun p => some p }, fun _ _ => Sym.own⟩

/-- `ReleaseWalkOrder` of the first case: at every machine an execution
reaches, under every environment, every object's walk is the derived walk of
a type, and every release a scope exit makes applies the derived walk of the
type its node's release names to the value it releases. -/
theorem firstAtomic_releaseWalkOrder (env : Env) (m : Machine Pt)
    (hr : Reaches firstAtomic env (Machine.start firstAtomic) m) :
    (∀ o w, (o, w) ∈ m.walks → ∃ t, w = releaseWalk cells t) ∧
    ∀ (st : Strand Pt) (f : Frame Pt) (fn j : Nat), (firstRealized env).runs m st f fn j →
      ∀ (store : Store) (evs : List RowEvent) (ends : List Root) (rel : List (Place × (Owned → List ObjId)))
      (n : Pt), (firstRealized env).result m st f = .ok store evs (.scopeExit ends rel n) →
        ∀ (b : Body T) (node : Node T) (a : AState T), firstAtomic.prog[fn]? = some b →
          b.nodes[j]? = some node → (firstRealized env).stateAt fn j = some a →
          ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
            ∃ l t, (nodeReleases (ctxAt cells (firstAtomic.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧
              ∀ v, store.get? q = some (.owned v) → w v = releaseWalk cells t v :=
  releaseWalkOrder Lowered Pt T (firstRealized env) m (firstAtomic_premises env m hr)

/-! ## Controls -/

-- At the first point inside main's atomic block [SHARE-2], the analysis
-- keeps the binding valid and the machine holds the object's state there.
private def atomicSelection : Option (ActId × Root) := do
  let m := (checkRunUntil firstAtomic (· == (0, 6))).machine
  let st ← m.strand? []
  let f ← st.frames.head?
  guard (m.ended.isNone && f.point == (0, 6))
  let a ← (firstRealized {}).stateAt 0 6
  guard (a.holders.any fun h => h.name == valueM && h.invalid.isNone)
  let held ← m.store.root? (.binding f.act valueM)
  let [q] ← held.targets | none
  return (f.act, q.root)

#guard atomicSelection == some (([], 0), .state ([], 0))

-- ExitStackOrigins asks for accessibility of that selection.
example (act : ActId) (o : ObjId) : ExitFacts.accessible act (.state o) := by
  simp [ExitFacts.accessible]

-- The shared state is accessible across strands, the other strand's
-- binding of that state is not. A caller cannot reach a callee's binding.
example : ¬ ExitFacts.accessible ([], 0) (.binding ([0], 0) valueW) ∧
    ¬ ExitFacts.accessible ([], 0) (.binding ([], 1) valueM) := by
  simp [ExitFacts.accessible]

/-- The transcription with the further handle, at node 3 of `main`, written
to `cell`'s binding in place of `handle`'s, which `stepRealizes` refuses
(`controlMatches`). -/
def handleElsewhere : Lowered := patched firstAtomic (0, 3) fun
  | .share o _ n => .share o (Place.binding ([], 0) cellM) n
  | c => c

-- Without the realization, the walk of the patched lowering is true: its
-- executions read no environment, record their traces and end with no race.
#guard walk handleElsewhere ({} : Env).unordered (fun m => envFree handleElsewhere m && m.record)
  (fun _ _ => ()) raceFreeEnd 34 () (Machine.start handleElsewhere)

-- With it, the walk is false: the test refuses the step of the further handle.
#guard !walk handleElsewhere ({} : Env).unordered (realizedTest handleElsewhere) (fun _ _ => ()) raceFreeEnd 34 ()
  (Machine.start handleElsewhere)

-- The bound is exact: with one step fewer, the walk of `firstAtomic` is false.
#guard !walk firstAtomic ({} : Env).unordered (realizedTest firstAtomic) (fun _ _ => ()) raceFreeEnd 33 ()
  (Machine.start firstAtomic)

-- The top's check reads the list of paths: without its last path, it is false.
#guard !walkTop firstAtomic ({} : Env).unordered (realizedTest firstAtomic) raceFreeEnd
  firstAtomicFrontier.dropLast 16 [] (Machine.start firstAtomic)

#standard_axioms_only OwnFixture.cells_lawful OwnFixture.insOf_eq OwnFixture.firstAtomic_static
  OwnFixture.firstAtomic_insAgree OwnFixture.firstAtomic_rebound OwnFixture.firstAtomic_consts
  OwnFixture.firstAtomic_walk OwnFixture.firstAtomic_creationTypes OwnFixture.firstAtomic_realizes
  OwnFixture.firstAtomic_premises
  OwnFixture.firstAtomic_releaseWalkOrder OwnFixture.firstAtomic_top OwnFixture.firstAtomic_subtrees
  OwnFixture.subtreesFrom_end OwnFixture.realizedTest_parts OwnFixture.realizedTest_live
  Kernel.realizes_of_walk Kernel.runPremises_of_walk
  Kernel.capturesKept_const Kernel.stepClause_of_walk Kernel.nodeAtIns_eq Kernel.stepRealizes_eq_at
  Kernel.walk_of_split Kernel.walk_of_split_at Kernel.statementObjectsLive_of_walk
  Kernel.statementObjectsLiveB_iff Kernel.terminate_objects

end OwnFixture
