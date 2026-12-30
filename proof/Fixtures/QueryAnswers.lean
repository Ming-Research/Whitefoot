import Fixtures.ArrivalValues
import Whitefoot.QueryAnswers

/-! # The page tag lost in translation and the base lost at a fixed length -/

namespace Kernel.ArrivalValues.PageProbe

def cells : TypeCells String :=
  { OwnFixture.cells with pageSize := fun t => if t == "small" then 2 else 4 }

def setting : StateSetting :=
  { StateCounter.cx with
    hasMeasure := fun _ m => m == MeasureCell.pageCount.name
    measureFacts := fun _ m _ y => if m == "len" then [.cmp .eq y (.lit 64 false 3)] else [] }

def state : State setting :=
  { names := [("i", "i"), ("xs", "xs")], roots := [("i", "iv"), ("xs", "xv")],
    nodes := [⟨"iv", .ver .base, RelProbe.u64⟩, ⟨"xv", .ver .base, RelProbe.T.wordStorage⟩] }

def base : RPlace String := ⟨.binding "xs", []⟩

/-- The parameter's variant comes from a requirement at entry. -/
private def tagState := stateAtEntry StateCounter.cx
  (StateCounter.sigOf [("op", RelProbe.T.insn, false)] [.rel (.isV (.name "op") false "Branch")])

private def tagPlace : RPlace String := ⟨.binding "op", []⟩
private def payload : RPlace String := tagPlace.extend [.payload 1 0]
private def tagBody : Body String :=
  { params := [("op", "Insn", .own)], locals := [("r", "u64", .ref)],
    nodes := [{ evs := [.formRef "r" payload], succ := [], back := none, counted := none }] }

private def tagAnswer (k : Nat) : Bool :=
  prOfStates ObligationProblem.derives noHeads [tagBody] (fun _ _ => some tagState) 0 0 (.variant tagPlace k)

#guard tagAnswer 1
#guard !tagAnswer 0
#guard variantsProved (prOfStates ObligationProblem.derives noHeads [tagBody]
  (fun _ _ => some tagState) 0 0) payload
#guard ((Query.variant tagPlace 3).toObligation tagBody 0 tagState).isNone
#guard ((Query.variant { tagPlace with steps := [.index "Insn" 0] } 1).toObligation tagBody 0 tagState).isNone
def page : RPlace String := ⟨.binding "xs", [.page "small" 0]⟩
def body : Body String :=
  { locals := [("xs", "small", .own), ("i", "u64", .own), ("r", "range", .ref)],
    syms := [(0, "i")], nodes := [{ evs := [.formRef "r" page], succ := [], back := none, counted := none }] }

def question (tag : String) := Query.ltPageCount tag 0 base
def contents : Store :=
  { roots := [(.binding a "xs", .owned (OwnFixture.storage 3 3 0 [some (OwnFixture.u 0),
      some (OwnFixture.u 0), some (OwnFixture.u 0)])), (.binding a "i", .owned (OwnFixture.u 1))] }

def offset : Valuation := fun _ => 1

def other : RPlace String := ⟨.binding "ys", []⟩

def writesOnly : Body String :=
  { body with nodes := [{ evs := [.call 1 [] [page] [] false], succ := [], back := none, counted := none }] }

def yes : Nat → Query String → Bool := fun _ _ => true

abbrev pageAt (b : Body String) (p : RPlace String) :=
  generated cells yes b 0 (.ltPageCount "small" 0 p) = true

example : pageAt body base := by decide +kernel
example : ¬ pageAt body other := by decide +kernel
example : ¬ pageAt writesOnly base := by decide +kernel

-- After the exchange the page of xs is bounded by the entry value of ys.
def swapped : Body String :=
  { params := [("xs", "small", .own), ("ys", "small", .own)], locals := [("r", "range", .ref)],
    nodes := [{ evs := [.swap base other, .formRef "r" page], succ := [], back := none, counted := none }] }

example : pageAt swapped other := by decide +kernel
example : ¬ pageAt swapped base := by decide +kernel

-- Node 0 leaves r pointing to xs. Node 1 captures i in ys[i], then
-- indexes through r. Only rebinding r changes the source of its bound.
def throughR : RPlace String := ⟨.binding "r", [.deref]⟩
def element : RPlace String := ⟨.binding "ys", [.index "nested" 0]⟩

def rebind (target : String) : Body String :=
  { params := [("xs", "small", .own), ("ys", "nested", .own), ("i", "u64", .own)],
    locals := [("r", "small", .ref), ("s", "small", .ref), ("z", "u64", .ref)],
    syms := [(0, "i")],
    nodes := [{ evs := [.formRef "r" base], succ := [1], back := none, counted := none },
              { evs := [.formRef target element, .formRef "z" (throughR.extend [.index "small" 0])],
                succ := [], back := none, counted := none }] }

example : generated cells yes (rebind "s") 1 (.ltLen 0 throughR) = true := by decide +kernel
example : generated cells yes (rebind "r") 1 (.ltLen 0 throughR) = false := by decide +kernel

theorem wrongTag : generated cells yes body 0 (question "large") = false := by decide +kernel

example (sites : Sites cells body 0 state yes) : ¬ sites.listed (question "large") := by
  intro h
  exact Bool.false_ne_true (wrongTag.symm.trans h.1)

example : generated cells yes body 0 (.ltLen 0 base) = false := by decide +kernel
example : generated cells yes body 0 (.ne 0 0) = false := by decide +kernel

-- The range formation asks for both endpoint order and the resolved bound.
def rangeBody : Body String :=
  { params := [("xs", "small", .own)], locals := [("r", "range", .ref)],
    nodes := [{ evs := [.formRef "r" ⟨.binding "xs", [.range "small" 0 1]⟩],
                succ := [], back := none, counted := none }] }

def rangeCells : TypeCells String := { cells with rangeKind := fun _ => some .contiguous }

example : generated rangeCells yes rangeBody 0 (.le 0 1) = true := by decide +kernel
example : generated rangeCells yes rangeBody 0 (.le 1 0) = false := by decide +kernel
example : usedAt rangeCells yes rangeBody 0 [] (.formRef "r" ⟨.binding "xs", [.range "small" 0 1]⟩)
    (.leLen 1 base) = true := by decide +kernel

theorem offsets : OffsetReads body 0 a contents offset := by
  intro node e hn he n _ _ y hy
  simp [body] at hn
  subst node
  simp at he
  subst e
  simp [body] at hy
  obtain ⟨_, rfl⟩ := hy
  exact ⟨64, false, rfl⟩

def arrival : ArrivalAt setting :=
  { store := contents, entry := contents, history := ([] : List Root),
    place := fun r => some (Place.binding a r), took := fun _ => none }

def inputs : SValuation :=
  { base := fun x => if x == "iv" then some (OwnFixture.u 1)
      else some (OwnFixture.storage 3 3 0 [some (OwnFixture.u 0), some (OwnFixture.u 0), some (OwnFixture.u 0)]),
    own := fun _ => none, took := arrival.took, place := arrival.place }

theorem covered : CoversUnder setting state arrival inputs := by
  have root (r ver : String) (w : Owned) (ty : setting.Ty) (plain : state.formal? r = none)
      (get : contents.get? (Place.binding a r) = some (.owned w))
      (value : contentIn (evalAll setting inputs state) ver = some (.owned w))
      (type : state.tyOf ver = some ty) (ok : typedHeld setting (.owned w) ty = true)
      (fresh : state.has (entryVerName r) = false) :
      RootAgreement state (evalAll setting inputs state) contents contents r ver (Place.binding a r) := by
    simp only [RootAgreement, plain]
    refine ⟨get.trans value.symm, ?_, by simp [fresh]⟩
    intro h t hg ht
    cases Option.some.inj (get.symm.trans hg)
    cases Option.some.inj (type.symm.trans ht)
    exact ok
  refine ⟨rfl, rfl, by simp [SValuation.choosesIn, state], ?_, by simp [FactsHold, state]⟩
  intro r hr
  simp [state] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, rfl, root "i" "iv" (OwnFixture.u 1) RelProbe.u64 rfl rfl rfl rfl (by decide +kernel) rfl⟩
  · exact ⟨_, rfl, root "xs" "xv" (OwnFixture.storage 3 3 0 [some (OwnFixture.u 0),
      some (OwnFixture.u 0), some (OwnFixture.u 0)]) RelProbe.T.wordStorage rfl rfl rfl rfl (by decide +kernel) rfl⟩

example : Operand state arrival (.name "i") ∧
    evalInt setting.toRelSetting (arrival.frameOf state) (.name "i") = some 1 := by
  have site : OffsetAt body 0 state 0 := by
    intro node e hn he _
    simp [body] at hn
    subst node
    simp at he
    subst e
    refine ⟨by decide, ?_⟩
    intro r hr
    simp [body] at hr
    subst r
    exact ⟨"iv", RelProbe.u64, rfl, rfl⟩
  exact offsetTerm covered (act := a) (val := offset) ⟨offsets, fun _ _ _ => rfl⟩ site
    (t := .name "i") rfl (v := changeKeys offset) (by intro i h; simp [changeKeys, h])

example : ¬ OffsetReads body 0 a {} offset := by
  intro reads
  obtain ⟨_, _, h⟩ := reads _ _ rfl rfl 0 rfl (by decide) (0, "i") rfl
  cases h

def position : Base cells body 0 state base RelProbe.T.wordStorage :=
  { r := "xs", x := "xs", ty := RelProbe.T.wordStorage, rt := RelProbe.T.wordStorage, rest := [],
    name := rfl, type := rfl, origin := .own (by simp), trail := .stop _ }

theorem visit : Visit position arrival a offset (.one xs) := by
  let w := OwnFixture.storage 3 3 0 [some (OwnFixture.u 0), some (OwnFixture.u 0), some (OwnFixture.u 0)]
  refine ⟨.intro (.owned w) ⟨_, rfl, .own w, ?_⟩⟩
  refine And.intro ?_ (.stop _ _)
  intro rt ref
  cases ref

example : PathRead state arrival (.name "xs") RelProbe.T.wordStorage (.one xs) ∧
    concretize cells (changeKeys offset) contents a base = some (.one xs) :=
  (Base.read covered ⟨offsets, fun _ _ _ => rfl⟩
    (v := changeKeys offset) (by intro i h; simp [changeKeys, h]) visit
    (t := .name "xs") (ot := RelProbe.T.wordStorage) rfl).2

example (sel : Sel) : ¬ Visit position { arrival with store := {} } a offset sel := by
  intro observed
  obtain ⟨_, _, get, _⟩ := observed.read
  cases get

#guard ((question "small").toObligation body 0 state).isSome
example : (question "small").toObligation body 0 state = (question "large").toObligation body 0 state := rfl
#guard (question "small").holds cells (changeKeys offset) contents a
#guard !(question "large").holds cells (changeKeys offset) contents a

-- Even a literal length needs the base to be present for the machine test.
#guard match (Query.ltLen 0 base).toObligation body 0 state with
  | some (.entails [] (.rel (.cmp .lt (.name "i") (.lit 64 false 3)))) => true
  | _ => false

#guard (Query.ltLen 0 base).holds cells offset contents a
#guard !(Query.ltLen 0 base).holds cells offset { roots := [(.binding a "i", .owned (OwnFixture.u 1))] } a
#guard !(Query.ltLen 0 base).holds cells (fun _ => 3) contents a
#guard (Query.leLen 0 base).holds cells (fun _ => 3) contents a

#print axioms Kernel.ArrivalValues.PrefixReads.withRows
end Kernel.ArrivalValues.PageProbe
