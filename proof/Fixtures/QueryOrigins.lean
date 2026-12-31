import Fixtures.QueryAnswers
import Whitefoot.ViewsAgree
import Whitefoot.QueryOrigins

/-! # Current reads and the origin of value comparisons -/

namespace Kernel.ArrivalValues

section
open HeaderIdentity

-- An identity can compare equal to itself even at a node with no events.
private def idleBody : Body String :=
  { body with nodes := [{ evs := [], succ := [], back := none, counted := none }] }

private def reflexiveQuery : Query String := .le Element.subscript Element.subscript

#guard prOfStates ObligationProblem.derives HeaderIdentity.heads [idleBody] (fun _ _ => some Element.head) 0 0 reflexiveQuery
#guard !generated OwnFixture.cells (fun _ _ => true) idleBody 0 reflexiveQuery
end

-- The current frame has physical observations but no proof of its answers.
example {σ : StateSetting} {T P : Type} [DecidableEq T] {tc : TypeCells T}
    {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool} {heads : Nat → Nat → Option String}
    {derive : State σ → Obligation → Bool} {fn j : Nat} {st : State σ} {a : ArrivalAt σ}
    {m : Machine P} {f : Frame P} {u : SValuation} {val : Valuation}
    (store : a.store = m.store) (pt : AtPoint st a u) (sound : DerivesSound σ derive)
    (questions : Questions tc prog pr fn j st)
    (rows : ∀ b h, RowReads (questions.sites b h) a f.act val)
    (asked : QueryOrigins.Coverage tc prog heads pr fn j st)
    (paths : QueryOrigins.Paths asked a u f.act val) :
    AnswerLaws tc prog derive heads pr m f fn j st a u val := by
  apply lawsAt store pt sound questions rows
  exact QueryOrigins.inputs pt asked paths (fun b h => (rows b h).formation)

end Kernel.ArrivalValues

namespace Kernel.ArrivalValues.QueryOrigins

open PageProbe

private def written : Position String :=
  ⟨⟨.binding "xs", [.range "small" 0 1]⟩, 0, .range "small" 0 1, rfl⟩

private def asking : Site rangeBody 0 :=
  { node := { evs := [.formRef "r" written.place], succ := [], back := none, counted := none }
    before := [], event := .formRef "r" written.place, after := [], lookup := rfl, split := rfl
    operands := .bound written, op := .range base 0 1, source := rfl }

example : usedAt rangeCells yes rangeBody 0 asking.before asking.event (.leLen 1 base) = true ∧
    asking.op.tests (.leLen 1 base) = true := by decide +kernel

example {p : RPlace String} (test : asking.op.tests (.leLen 1 p) = true) : p = base :=
  boundBase (x := written) (q := .leLen 1 p) asking.source test rfl

#guard !(asking.op.tests (.leLen 0 base)) && !(asking.op.tests (.leLen 1 other))
#guard (Operation.distinct 1 2 : Operation String).tests (.ne 2 1)
#guard (Operation.outside 1 2 3 : Operation String).tests (.lt 1 2)
#guard (Operation.disjoint 1 2 3 4 : Operation String).tests (.le 4 1)
#guard (Operation.index base 2).tests (.ltLen 2 base)

-- Equal step kinds alone would allow the wrong storage.
private def nested (field : Nat) : Position String :=
  ⟨⟨.binding "xs", [.field field, .index "small" 1]⟩, 1, .index "small" 1, rfl⟩

private def under (field : Nat) : RPlace String := ⟨.binding "xs", [.field field]⟩

example {p : RPlace String} (test : (Operation.index (under 0) 1).tests (.ltLen 1 p) = true) :
    p ≠ under 1 := by
  have eq := boundBase (x := nested 0) (q := .ltLen 1 p) (p := p) rfl test rfl
  rw [eq]
  decide

-- A read of 1 cannot supply a later offset of 2.
example : ¬ OffsetReads PageProbe.body 0 a contents (fun _ => 2) := by
  intro reads
  obtain ⟨_, _, h⟩ := reads _ _ rfl rfl 0 rfl (by decide) (0, "i") rfl
  cases h

private def ends : List (StepR String) := [.range "Array<u64>" 0 1]

private def together (r s : Nat) : Valuation
  | .header 2 "r" _ _ _ => r
  | .header 2 "s" _ _ _ => s
  | _ => 0

private def secondEnds : List (StepR String) := [.range "Array<u64>" 2 3]

private def incomingValues : Valuation
  | .at 2 | .at 3 => 1
  | _ => 0

private def arrives (v : Valuation) :=
  Joins.HeaderAgree v incomingValues 2 "r" (.binding "xs") [] ends ∧
  Joins.HeaderAgree v incomingValues 2 "s" (.binding "xs") [] secondEnds

example : arrives (together 0 1) := by
  constructor <;> refine ⟨?_, trivial⟩ <;> intro e i pos <;>
    cases e with
    | zero => cases pos; rfl
    | succ e => cases e <;> cases pos <;> rfl

-- Reusing the first pair for both holders would force one read to be both 0 and 1.
example (old : Valuation)
    (hr : Joins.HeaderAgree (together 0 1) old 2 "r" (.binding "xs") [] ends)
    (hs : Joins.HeaderAgree (together 0 1) old 2 "s" (.binding "xs") [] ends) : False := by
  simp only [ends, Joins.HeaderAgree] at hr hs
  have bad : (0 : Nat) = 1 := (hr.1 0 0 rfl).trans (hs.1 0 0 rfl).symm
  contradiction

example : ¬ arrives (together 1 0) := by
  intro swapped
  have first := swapped.1
  simp only [ends, Joins.HeaderAgree] at first
  have bad : (1 : Nat) = 0 := first.1 0 0 rfl
  contradiction

example (v : Valuation) (ok : arrives v) :
    v (HeaderIdentity.identity 1) = 0 ∧ v (.header 2 "s" (.binding "xs") [.range] 0) = 1 :=
  ⟨atStep [] (.range "Array<u64>" 0 1) [] [] ok.1 (i := 1) (e := 1) rfl,
   atStep [] (.range "Array<u64>" 2 3) [] [] ok.2 (i := 2) (e := 0) rfl⟩

-- The lengths of the two empty selections cannot distinguish the exchange.
-- The offsets where the selections start do.
private def incomingPath (g : String) : RPlace String :=
  ⟨.binding "xs", if g == "s" then secondEnds else ends⟩

private def rangeAt (g : String) := (incomingPath g).atHeader 2 g

private def bothEmpty : Store :=
  { emptyStore 0 with roots := (.binding a "s", .range (xs.run.advance 1) []) :: (emptyStore 0).roots }

#guard ["r", "s"].all fun g =>
  holderSelected OwnFixture.cells incomingValues bothEmpty a
    { name := g, targets := [.path (incomingPath g)] }

#guard [together 0 1, together 1 0].all fun v =>
  ["r", "s"].all fun g =>
    match concretize OwnFixture.cells v bothEmpty a (rangeAt g) with
    | some (.elems b []) => b.toPlace == xs && lenOf OwnFixture.cells v bothEmpty a (rangeAt g) == some 0
    | _ => false

private def startsAgree (v : Valuation) (g : String) : Bool :=
  holderSelected OwnFixture.cells v bothEmpty a { name := g, targets := [.path (rangeAt g)] }

#guard ["r", "s"].map (startsAgree (together 0 1)) == [true, true]
#guard ["r", "s"].map (startsAgree (together 1 0)) == [false, false]

#guard lenOf OwnFixture.cells (changeKeys (values 0)) (store 0) a (rangeAt "r") == some 1

-- The value equation in count, with the same selected range on both sides
-- of each control. Both supplied lengths are nonnegative integer contents.
private def lengthAgrees (v : Valuation) (memory : Store) (z : Int) : Bool :=
  let memo := [("size", some (Held.owned (.int 64 false z)))]
  match contentIndex memo "size" with
  | some n => decide (0 ≤ n) && lenOf OwnFixture.cells v memory a (rangeAt "r") == some n.toNat
  | none => false

#guard lengthAgrees (together 0 1) bothEmpty 0 && !lengthAgrees (together 0 1) bothEmpty 1
#guard lengthAgrees (values 0) (store 0) 1 && !lengthAgrees (values 0) (store 0) 0

-- Both alternatives belong to the same header. Only the selected one
-- satisfies Delivered.chosen at the first visit.
open StateCounter.RangeChoice in
#guard
  let first := incomingTargets hdr (witness "xs") "r"
  let later := incomingTargets hdr (witness "ys") "r"
  match first, later with
  | [x], [y] => x.root == "xs" && y.root == "ys" &&
      decide (first = [x]) && !decide (first = [y])
  | _, _ => false

example {σ : StateSetting} {cut : VisitAt σ String} {p : RPlace String} {loc : Loc String}
    {x y : RefTarget} (selected : incomingTargets cut.input cut.prior "r" = [x])
    (different : x ≠ y) : ¬ Delivered OwnFixture.cells cut a 2 "r" p y loc := by
  intro d
  exact different (List.cons.inj (selected.symm.trans d.chosen)).1

-- Only the known index survives the shortening. The suffix was read
-- under the old valuation and the lemma uses the retained prefix.
example {v old : Valuation}
    (ok : Joins.HeaderAgree v old 2 "c" (.binding "xs") []
      [.index "Array<u64>" 0, .field 1]) :
    v (.header 2 "c" (.binding "xs") [.index] 0) = old 0 :=
  atStep [] (.index "Array<u64>" 0) [] []
    (Joins.HeaderAgree.take [] [.index "Array<u64>" 0, .field 1] 1 ok) (i := 0) (e := 0) rfl

-- Installation uses the whole valuation function, including off-prefix frames.
example {T P Ty : Type} (vm : ViewMap) (node : NodeMap P Ty)
    (r : Realization T P) (val : Machine P → Frame P → Valuation)
    (forward : ∀ pt fn j, node pt = some (fn, j) → r.site pt = some (vm.name fn, vm.node fn j))
    (back : ∀ pt name i, r.site pt = some (name, i) → ∃ fn j, node pt = some (fn, j))
    (supplied : ∀ pt a, node.supplied pt = some a →
      node pt = none ∧ r.supplied pt = some (vm.name a.fn) ∧
        (a.entry = true ↔ r.entry (vm.name a.fn) = some pt))
    (marked : ∀ pt name, r.supplied pt = some name → ∃ a, node.supplied pt = some a) :
    RunsAgree vm node { r with val := val } val :=
  ⟨forward, back, fun _ _ => rfl, supplied, marked⟩

end Kernel.ArrivalValues.QueryOrigins

namespace Kernel.ArrivalValues.QueryOrigins

open PageProbe

-- The real range order is asked here. The same endpoints on another
-- storage would pass the primitive comparison in isolation.
private def orderAt (root : SRoot) : Site rangeBody 0 :=
  { asking with
    operands := .ordered ⟨⟨root, [.range "small" 0 1]⟩, 0, .range "small" 0 1, rfl⟩
    op := .ordered 0 1
    source := rfl }

example : (orderAt (.binding "xs")).asks rangeCells yes (.le 0 1) := by
  refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, rfl, by decide +kernel⟩
  · exact List.mem_cons_self
  · exact ⟨List.mem_cons_self, by decide +kernel, by decide +kernel⟩

example : (orderAt (.binding "ys")).op.tests (.le 0 1) = true ∧
    ¬ (orderAt (.binding "ys")).recorded rangeCells yes := by
  refine ⟨rfl, ?_⟩
  rintro ⟨entry, _, mem⟩
  change (⟨.binding "ys", [.range "small" 0 1]⟩ : RPlace String) ∈
    (orderAt (.binding "ys")).places (ctxAt rangeCells yes rangeBody 0) entry at mem
  have absent : (⟨.binding "ys", [.range "small" 0 1]⟩ : RPlace String) ∉
      (orderAt (.binding "ys")).places (ctxAt rangeCells yes rangeBody 0) entry := by
    simp [Site.places, orderAt, asking, written, Ev.formedPlaces, Ev.places, resolve, Loc.known]
  exact absent mem

-- Once the edge has recorded its two reads, changing both the old
-- valuation and the converted valuation cannot change those reads.
example {σ : StateSetting} {cut : VisitAt σ String} {target : RefTarget} {loc : Loc String}
    (fixed : cut.records "r" = some ⟨⟨.binding "xs", ends⟩, target, loc,
      captureList ⟨.binding "xs", ends⟩ (emptyAt 0)⟩)
    (swap : cut.old = emptyAt 1) :
    ¬ Delivered OwnFixture.cells cut a 2 "r" ⟨.binding "xs", ends⟩ target loc := by
  intro d
  have reads := congrArg Delivery.operands (Option.some.inj (fixed.symm.trans d.recorded))
  rw [swap] at reads
  cases reads

-- The retained index agrees while a discarded subscript deliberately differs.
private def short : Valuation := fun _ => 0
private def previous : Valuation := fun i => if i == Sym.at 1 then 1 else 0

example : Joins.HeaderAgree short previous 2 "c" (.binding "xs") []
    [.index "Array<u64>" 0] ∧
    ¬ Joins.HeaderAgree short previous 2 "c" (.binding "xs") []
      [.index "Array<u64>" 0, .index "Array<u64>" 1] := by
  simp only [Joins.HeaderAgree]
  constructor
  · refine ⟨?_, trivial⟩
    intro e i pos
    cases e <;> simp [Joins.symAt] at pos
    subst i
    rfl
  · intro all
    have bad : (0 : Nat) = 1 := all.2.1 0 1 rfl
    contradiction

end Kernel.ArrivalValues.QueryOrigins

namespace Kernel.ArrivalValues.QueryOrigins

open PageProbe

private def emptySlot : Position String :=
  ⟨⟨.binding "xs", [.range "small" 0 0]⟩, 0, .range "small" 0 0, rfl⟩

private def single : Body String :=
  { rangeBody with nodes := [{ evs := [.formRef "r" emptySlot.place], succ := [], back := none, counted := none }] }

private def actualOrder : Site single 0 :=
  { node := { evs := [.formRef "r" emptySlot.place], succ := [], back := none, counted := none }
    before := [], event := .formRef "r" emptySlot.place, after := [], lookup := rfl, split := rfl
    operands := .ordered emptySlot, op := .ordered 0 0, source := rfl }

private def duplicated : Site single 0 :=
  { actualOrder with operands := .disjoint emptySlot emptySlot, op := .disjoint 0 0 0 0, source := rfl }

example : actualOrder.asks rangeCells yes (.le 0 0) := by
  refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, rfl, by decide +kernel⟩
  · exact List.mem_cons_self
  · exact ⟨List.mem_cons_self, by decide +kernel, by decide +kernel⟩

-- The isolated primitive and both occurrences still match. The event
-- only checks the order, and stepJudge skips identical steps.
example : duplicated.op.tests (.le 0 0) = true ∧ duplicated.recorded rangeCells yes ∧
    ¬ duplicated.asks rangeCells yes (.le 0 0) := by
  refine ⟨rfl, ⟨_, rfl, ?_⟩, ?_⟩
  · exact ⟨rfl, rfl, Or.inl ⟨List.mem_cons_self, Or.inl List.mem_cons_self⟩⟩
  · intro ask
    obtain ⟨_, _, pair⟩ := ask.2.1
    exact pair.1 rfl

end Kernel.ArrivalValues.QueryOrigins

namespace Kernel.ArrivalValues.QueryOrigins

open PageProbe

private def afterSwap (step : StepR String) : Body String :=
  { swapped with nodes := [{ evs := [.swap base other, .formRef "r" (base.extend [step])],
                             succ := [], back := none, counted := none }] }

private def exchangeSite (step : StepR String) (op : Operation String)
    (src : (Use.bound ⟨other.extend [step], 0, step, rfl⟩).operation = some op) :
    Site (afterSwap step) 0 :=
  { node := { evs := [.swap base other, .formRef "r" (base.extend [step])],
              succ := [], back := none, counted := none }
    before := [.swap base other], event := .formRef "r" (base.extend [step]), after := []
    lookup := rfl, split := rfl
    operands := .bound ⟨other.extend [step], 0, step, rfl⟩, op := op, source := src }

private def exchangedIndex := exchangeSite (.index "small" 0) (.index other 0) rfl
private def exchangedRange := exchangeSite (.range "small" 0 1) (.range other 0 1) rfl

-- Only the donor's entry length affects the formation after the exchange.
#guard generated rangeCells yes (afterSwap (.index "small" 0)) 0 (.ltLen 0 other)
#guard !generated rangeCells yes (afterSwap (.index "small" 0)) 0 (.ltLen 0 base)
#guard generated rangeCells yes (afterSwap (.range "small" 0 1)) 0 (.leLen 1 other)
#guard !generated rangeCells yes (afterSwap (.range "small" 0 1)) 0 (.leLen 1 base)

example : exchangedIndex.asks rangeCells yes (.ltLen 0 other) := by
  refine ⟨⟨entryState swapped, by decide +kernel, ?_⟩,
    ⟨entryState swapped, by decide +kernel, ?_⟩, rfl, by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inl ⟨rfl, Or.inr (by decide +kernel)⟩

example : exchangedRange.asks rangeCells yes (.leLen 1 other) := by
  refine ⟨⟨entryState swapped, by decide +kernel, ?_⟩,
    ⟨entryState swapped, by decide +kernel, ?_⟩, rfl, by decide +kernel⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inl ⟨rfl, Or.inr (by decide +kernel)⟩

end Kernel.ArrivalValues.QueryOrigins
