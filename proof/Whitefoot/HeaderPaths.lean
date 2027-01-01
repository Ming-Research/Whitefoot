module

public import Whitefoot.HeaderIdentities

/-! # Reading the two descriptions of a loop header (REF-1, STATE-5)

The ownership input is the settled pass's input, including the entry
edge. Only locations with an incoming source need a corresponding path.
The comparison uses the declared types, without a store or a valuation.
-/

@[expose] public section


namespace Kernel.HeaderPaths

variable {σ : StateSetting} {T : Type}

/-- A selector on a saved run. Its endpoints need no separate state values. -/
def selector : RangeStep → StepR T → Bool
  | .range, .range .. | .segment, .segment .. | .page, .page .. | .segAll, .segAll ..
  | .entries, .keys .. => true
  | _, _ => false

/-- The selector names the source storage, but further projections
start at its result. A map contributes its option element via the
ownership cells, since the map itself has no ordinary state subscript. -/
def ResultType (σ : StateSetting) (tc : TypeCells T) (own : σ.Ty → Option T)
    (b : T) (k : RangeStep) (u : σ.Ty) : Prop :=
  ∃ view el e, own u = some view ∧ σ.element u = some el ∧ own el = some e ∧
    tc.elem b = some e ∧ tc.elem view = some e ∧
    match k with
    | .entries => tc.keyed b = true ∧ tc.entryView view = some e ∧ σ.entryElement u = some el
    | .range => tc.run view = true ∧ (tc.rangeKind b).isSome = true ∧ tc.rangeKind view = tc.rangeKind b
    | .page => tc.run view = true ∧ 0 < tc.pageSize b ∧ tc.rangeKind view = some .contiguous
    | .segment | .segAll => tc.run view = true ∧ tc.segmented b = true ∧ tc.rangeKind view = some .contiguous

/-- Walk both lists to their ends. Index identities are assigned separately
by the header, after checking the base and element types. -/
inductive Steps (σ : StateSetting) (tc : TypeCells T) (own : σ.Ty → Option T) :
    σ.Ty → List ShapeStep → List (StepR T) → Prop where
  | nil {ty} : Steps σ tc own ty [] []
  | field {ty u f i ss ps} :
    σ.field ty f = some (i, u) →
    Steps σ tc own u ss ps → Steps σ tc own ty (.place (.field f) :: ss) (.field i :: ps)
  | payload {ty u v f vs k i ss ps} :
    σ.variants ty = some vs → indexIn v vs = some k → σ.payloadField ty v f = some (i, u) →
    Steps σ tc own u ss ps → Steps σ tc own ty (.place (.payload v f) :: ss) (.payload k i :: ps)
  | index {ty u b i x ss ps} :
    own ty = some b → σ.element ty = some u → own u = tc.elem b → (tc.elem b).isSome = true →
    Steps σ tc own u ss ps → Steps σ tc own ty (.place (.index x) :: ss) (.index b i :: ps)
  | run {ty b k s u ss ps} :
    own ty = some b → selector k s = true →
    (match s with
     | .range t .. | .segment t .. | .page t .. | .segAll t => t = b
     | _ => True) →
    ResultType σ tc own b k u →
    Steps σ tc own u ss ps → Steps σ tc own ty (.run k :: ss) (s :: ps)
  | entriesLength {ty b u i} :
    own ty = some b → ResultType σ tc own b .entries u → σ.entriesLength u [.field "len"] = true →
    Steps σ tc own ty [.run .entries, .place (.field "len")] [.keys i, .measure Layout.len]

theorem Steps.fieldNumber {tc : TypeCells T} {own : σ.Ty → Option T} {ty f i ss ps}
    (h : Steps σ tc own ty (.place (.field f) :: ss) (.field i :: ps)) :
    (σ.field ty f).map Prod.fst = some i := by
  cases h with
  | field eq _ => rw [eq]; rfl

theorem Steps.variantNumber {tc : TypeCells T} {own : σ.Ty → Option T} {ty v f k i ss ps}
    (h : Steps σ tc own ty (.place (.payload v f) :: ss) (.payload k i :: ps)) :
    (σ.variants ty).bind (indexIn v) = some k := by
  cases h with
  | payload vs tag _ _ => rw [vs]; exact tag

/-- The actual ownership alternative, including the holder's own cover
identity for a path of unknown depth. Ownership has one location of a root, so
the number of entries the header keeps beside a cover lies under that cover
(`HeaderLoc.numbered`). It has no subscript to pair. -/
structure Matches (tc : TypeCells T) (own : σ.Ty → Option T) (st : State σ)
    (j : Nat) (r : String) (d : HeaderLoc) (loc : Loc T) : Prop where
  root : loc.known.root.isRootOf st d.root = true
  form : (if d.cover then ∃ m, loc = .cover loc.known (j, r) [] m else loc = .path loc.known) ∨
    (d.numbered = true ∧ ∃ m, loc = .cover loc.known (j, r) [] m)
  typed : ∃ ty, st.versionType d.root [] = some ty ∧
    (Steps σ tc own ty d.steps loc.known.steps ∨
      (d.numbered = true ∧ ∃ m, loc = .cover loc.known (j, r) [] m))
  named : headerSteps j r loc.known.root [] loc.known.steps = loc.known.steps

def required (rb : List String) (g : Holder T) : Bool :=
  g.invalid.isNone && rb.contains g.name

def listed (rb : List String) (gs : List (Holder T)) (h : HeaderInfo) : Bool :=
  gs.all fun g => !required rb g || h.summaries.any (·.1 == g.name)

/-- One input of a matched source loop. Additional locations left from
earlier rounds need no counterpart unless an input contributes that root. -/
structure Reading [DecidableEq T] (tc : TypeCells T) (own : σ.Ty → Option T)
    (b : Body T) (pr : Nat → Query T → Bool) (j : Nat) (heads : Nat → Option String)
    (E I : State σ) (h : HeaderInfo) (a : AState T) : Prop where
  settled : (analyzeBody tc pr b).converged = true
  input : ((analyzeBody tc pr b).pass.ins[j]?).bind id = some a
  head : heads j = some h.name
  ordinary : ∀ g ∈ a.holders, required (reboundAt b j) g = true → machineName g.name = false
  distinct : ∀ ls, ∀ r, (r, ls) ∈ h.summaries → ∀ d ∈ ls, ∀ e ∈ ls, ∀ root : SRoot,
    root.isRootOf (headerSummaries E h) d.root = true →
    root.isRootOf (headerSummaries E h) e.root = true → d.root = e.root
  numbers : ∀ ls, ∀ r, (r, ls) ∈ h.summaries → ∀ d ∈ ls, d.numbered = true → ∀ e ∈ ls,
    e.root = d.root → e.path = []
  present : listed (reboundAt b j) a.holders h = true
  paths : ∀ g ∈ a.holders, required (reboundAt b j) g = true →
    ∀ ls, (g.name, ls) ∈ h.summaries → ∀ ver, I.rootVer g.name = some ver →
    ∀ t ∈ I.targetsOf I.nodes.length ver, ∀ d ∈ ls, d.describes t = true →
      ∃ loc ∈ g.targets, Matches tc own (headerSummaries E h) j g.name d loc

theorem entry {rb : List String} {gs : List (Holder T)} {h : HeaderInfo} {g : Holder T}
    (ok : listed rb gs h = true) (mem : g ∈ gs) (req : required rb g = true) :
    ∃ ls, (g.name, ls) ∈ h.summaries := by
  have yes := List.all_eq_true.1 ok g mem
  simp only [req, Bool.not_true, Bool.false_or] at yes
  obtain ⟨⟨r, ls⟩, hr, eq⟩ := List.any_eq_true.1 yes
  have he : r = g.name := beq_iff_eq.1 eq
  exact ⟨ls, he ▸ hr⟩

end Kernel.HeaderPaths
