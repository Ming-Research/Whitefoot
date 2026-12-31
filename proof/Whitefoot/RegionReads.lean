module

public import Whitefoot.StateCallsAgree
public import Whitefoot.StateRows
public import Whitefoot.WriteActs

/-!
# The regions a state reads of a parameter, as paths of chapter 9

The state observes a reference parameter's referent along the regions of its
function's row and contract (`FormalReads.regions`). Chapter 9 keeps two
parameters apart along the paths a caller compares (`comparedCovers`). Both are
read from one declaration. `RegionsListed` says so: each region goes the way of a
compared path (`Seen`, `RunSeen`), and each written path is one of a region the
state counts as written. It speaks of the program alone. A position is named in
both, and the values it has are left open: whatever readings give a position one
value in the two (`PositionsRead`), the two ways are one.

A path that selects many elements, a range, a page, a segment or a part of a
window, ends there in chapter 9: its steps after such a selection select no
place. A region goes on [EFF-1]. `SelectionsEnd` leaves such regions out.
-/

@[expose] public section


namespace Kernel
namespace RegionReads

variable {σ : StateSetting} {T K : Type} {tc : TypeCells T}

/-! ## An observation and a path that go one way -/

/-- No word of the layout that a state reads of a value of type `t` lies in the
value's slots. The word of the length is read as the one an element or a segment is
looked up by, as a word of a row's selector, or as the measure that is asked for. -/
def WordsBesideSlots (σ : StateSetting) (t : σ.Ty) : Prop :=
  ∀ a q wd, wd ∈ layoutPaths σ t a q → ∃ i rest, wd = i :: rest ∧ i ≠ Layout.slots ∧
    (i = Layout.len → (lookupOf σ t a q wd).isSome = true ∨ (∃ sel, q = .rowSlots sel) ∨
      ∃ m, q = .measure m ∧ σ.measurePath t a m = some wd)

/-- A window part uses the descriptor and the row selector. It does not
perform an individual subscript lookup at each offset. -/
structure WindowAlike (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (b : T) (t u : σ.Ty) : Prop where
  element : σ.element t = some u
  sequence : σ.slotsPath t = [Layout.slots]
  layout : WordsBesideSlots σ t
  words : ∀ a, Fit b a → ∃ n h c, wordIn a Layout.len = some n ∧ wordIn a Layout.head = some h ∧
    wordIn a Layout.cap = some c ∧ (tc.segmented b = false → n ≤ c)
  window : tc.segmented b = false → ∀ (a : Owned) (n h c : Nat), Fit b a → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c →
    ∀ (w : WinPart) (idx : String → Option Int) (ks : List Nat), σ.rowSlots t a (.window (partWord w)) idx = some ks →
      ks = (partOffsets w n c).map ((tc.subscript b).slot h c)

/-- The state's type `t`, with the elements `u`, and chapter 9's type `b` have
the same slots in each value that fits `b`: a slot the state finds for an
offset or for a row's selector is the one `b`'s cells give. -/
structure SlotsAlike (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (b : T) (t u : σ.Ty) : Prop
    extends WindowAlike σ tc Fit b t u where
  slot : tc.segmented b = false → ∀ (a : Owned) (n h c : Nat), Fit b a → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c →
    ∀ (z : Int) (k : Nat), σ.slot t a z = some k → ∃ j : Nat, z = (j : Int) ∧ j < n ∧ k = (tc.subscript b).slot h c j
  found : tc.segmented b = false → ∀ (a : Owned) (n h c : Nat), Fit b a → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c → ∀ j < n, (σ.slot t a ((j : Nat) : Int)).isSome = true
  page : tc.segmented b = false → ∀ (a : Owned) (n h c : Nat), Fit b a → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c →
    ∀ (x : String) (idx : String → Option Int) (z : Nat) (ks : List Nat), idx x = some (z : Int) →
      σ.rowSlots t a (.page x) idx = some ks → 0 < tc.pageSize b ∧
        ks = (offsets (z * tc.pageSize b) (min ((z + 1) * tc.pageSize b) n)).map ((tc.subscript b).slot h c)
  segment : tc.segmented b = true → ∀ (a : Owned) (n h c : Nat), Fit b a → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c →
    ∀ (x : String) (idx : String → Option Int) (z : Nat) (ks : List Nat), idx x = some (z : Int) →
      σ.rowSlots t a (.segment x) idx = some ks → n ≤ z ∧ ks = [] ∨ z < n ∧ ∃ lo hi, tc.segmentExtent b a z = some (lo, hi) ∧
        lo ≤ hi ∧ hi ≤ c ∧ ks = (offsets lo hi).map ((tc.subscript b).slot h c)

/-- An observation of a value of the state's type and a path of chapter 9's
from the same value go the same way: step by step, to where chapter 9's path
ends. Where it ends in the elements of a group, each is observed whole or in
part. A position has the value both read, or the state reads it below zero, where
neither selects an element. -/
inductive Seen (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (idx : String → Option Int)
    (val : Valuation) : σ.Ty → ObservationPath → List (StepR T) → Prop
  | cut (t : σ.Ty) (o : ObservationPath) : Seen σ tc Fit idx val t o []
  | field {t u : σ.Ty} {f : String} {i : Nat} {o : ObservationPath} {ts : List (StepR T)} :
      σ.field t f = some (i, u) → Seen σ tc Fit idx val u o ts →
      Seen σ tc Fit idx val t (.field f :: o) (.field i :: ts)
  | payload {t u : σ.Ty} {vn f : String} {vs : List String} {v i : Nat} {o : ObservationPath} {ts : List (StepR T)} :
      σ.variants t = some vs → indexIn vn vs = some v → σ.payloadField t vn f = some (i, u) →
      Seen σ tc Fit idx val u o ts →
      Seen σ tc Fit idx val t (.payload vn f :: o) (.payload v i :: ts)
  | index {t u : σ.Ty} {b : T} {s : Sym} {z : Int} {o : ObservationPath} {ts : List (StepR T)} :
      tc.segmented b = false → (∀ k : Nat, z = k → val s = k) → SlotsAlike σ tc Fit b t u →
      Seen σ tc Fit idx val u o ts → Seen σ tc Fit idx val t (.index z :: o) (.index b s :: ts)
  | measure {t : σ.Ty} {m : String} {k : Nat} {o : ObservationPath} :
      (∀ a p, σ.measurePath t a m = some p → p = [k]) → WordsBesideSlots σ t →
      Seen σ tc Fit idx val t (.measure m :: o) [.measure k]
  | interval {t u : σ.Ty} {lo hi : String} {b : T} {l h : Sym} {o : ObservationPath} : tc.segmented b = false →
      idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) → SlotsAlike σ tc Fit b t u →
      Seen σ tc Fit idx val t (.group (.interval lo hi) :: o) [.range b l h]
  | page {t u : σ.Ty} {x : String} {b : T} {s : Sym} {o : ObservationPath} : tc.segmented b = false →
      idx x = some ((val s : Nat) : Int) → SlotsAlike σ tc Fit b t u →
      Seen σ tc Fit idx val t (.group (.page x) :: o) [.page b s]
  | segment {t u : σ.Ty} {x : String} {b : T} {s : Sym} {o : ObservationPath} : tc.segmented b = true →
      idx x = some ((val s : Nat) : Int) → SlotsAlike σ tc Fit b t u →
      Seen σ tc Fit idx val t (.group (.segment x) :: o) [.segment b s]
  | window {t u : σ.Ty} {b : T} {w : WinPart} {o : ObservationPath} : tc.segmented b = false →
      WindowAlike σ tc Fit b t u → Seen σ tc Fit idx val t (.group (.window (partWord w)) :: o) [.part b w]

/-- The same through a reference to a range of values of the type `t`: a
subscript and a part by its ends count the range's own elements. The length of
the range lies in no place. -/
inductive RunSeen (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (idx : String → Option Int)
    (val : Valuation) (t : σ.Ty) : ObservationPath → List (StepR T) → Prop
  | cut (o : ObservationPath) : RunSeen σ tc Fit idx val t o []
  | measure (m : String) (o : ObservationPath) (ts : List (StepR T)) : RunSeen σ tc Fit idx val t (.measure m :: o) ts
  | index {u : σ.Ty} {b : T} {s : Sym} {z : Int} {o : ObservationPath} {ts : List (StepR T)} : σ.element t = some u →
      (∀ k : Nat, z = k → val s = k) → Seen σ tc Fit idx val u o ts →
      RunSeen σ tc Fit idx val t (.index z :: o) (.index b s :: ts)
  | interval {u : σ.Ty} {lo hi : String} {b : T} {l h : Sym} {o : ObservationPath} : σ.element t = some u →
      idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) →
      RunSeen σ tc Fit idx val t (.group (.interval lo hi) :: o) [.range b l h]

/-! ## Steps of the types they are taken from -/

/-- A step that goes through no reference and looks no key up. -/
def plainStep : StepR T → Bool
  | .deref | .key _ | .keys _ => false
  | _ => true

/-- A step that selects by the length of what it is taken from [WIN-2, REF-4], as
`RStep.byLength` says of a step of the source. -/
def lengthStep : StepR T → Bool
  | .part _ _ | .page _ _ => true
  | _ => false

/-- A value has the shape of a window of type `b`, but at its slots. -/
def Shaped (tc : TypeCells T) (b : T) (a : Owned) : Prop := windowShapedExcept tc b a (fun _ => true) = true

/-- What the reference parameters `params` of the activation `act` lead to in the store
`s` has the type the parameter's type gives, or that of a word of a window's layout,
which has no parts; and the values below it are whole. `rt` types the store's roots. -/
def ParametersTyped [DecidableEq T] (tc : TypeCells T) (rt : Root → Option T) (s : Store) (act : ActId)
    (params : List (String × T × BindMode)) : Prop :=
  ∀ y t, (y, t, BindMode.ref) ∈ params → ∀ x, rootSel s act (.refParam y) = some x →
    ∃ u, (match x with
        | .one _ => t = u
        | .elems base _ => tc.elem t = some u ∧ (tc.entryView t = none → base.keyed = false)) ∧
      ∀ q ∈ x.places,
        (RowEdit.addressTy tc s rt q = some u ∨ (tc.primitive u || tc.handle u) = true) ∧
        ∀ c v val, q.covers c = true → RowEdit.addressTy tc s rt c = some v → ownedAt s c = some val →
          ∃ k, fitsF tc k v val [] = true

/-- The steps are of the types they are taken from: a field of a struct, a
payload field of an enum's variant, and a subscript, a range, a page, a segment
or a part of a window of the step's own type. Those that select many elements,
and a measure, end the path. -/
inductive PathTyped (tc : TypeCells T) : T → List (StepR T) → Prop
  | nil (b : T) : PathTyped tc b []
  | field {b u : T} {i : Nat} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false → tc.elem b = none →
      tc.variants b = [] → (tc.fields b)[i]? = some u → PathTyped tc u ts → PathTyped tc b (.field i :: ts)
  | payload {b u : T} {v i : Nat} {fs : List T} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false →
      tc.elem b = none → (tc.variants b)[v]? = some fs → fs[i]? = some u → PathTyped tc u ts →
      PathTyped tc b (.payload v i :: ts)
  | index {b u : T} {k : Sym} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false →
      tc.elem b = some u → tc.keyed b = false → PathTyped tc u ts → PathTyped tc b (.index b k :: ts)
  | many {b u : T} {r : StepR T} : (tc.primitive b || tc.handle b) = false → tc.elem b = some u →
      tc.keyed b = false → r.baseTy? = some b → PathTyped tc b [r]
  | measure {b u : T} (m : Nat) : (tc.primitive b || tc.handle b) = false → tc.elem b = some u →
      PathTyped tc b [.measure m]

theorem PathTyped.plain {b : T} {ts : List (StepR T)} (h : PathTyped tc b ts) : ∀ r ∈ ts, plainStep r = true := by
  induction h with
  | nil => intro r hr; cases hr
  | field _ _ _ _ _ ih | payload _ _ _ _ _ ih | index _ _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · exact ih r hr
  | @many b u r' _ _ _ hb =>
    intro r hr
    rw [List.mem_singleton.1 hr]
    cases r' <;> first | rfl | cases hb
  | measure =>
    intro r hr
    rw [List.mem_singleton.1 hr]
    rfl

/-- The steps from a range of values of type `u`: a subscript or a part by its
ends counts the range's own elements. -/
inductive RunTyped (tc : TypeCells T) (u : T) : List (StepR T) → Prop
  | nil : RunTyped tc u []
  | index {b : T} {k : Sym} {ts : List (StepR T)} : PathTyped tc u ts → RunTyped tc u (.index b k :: ts)
  | range (b : T) (lo hi : Sym) : RunTyped tc u [.range b lo hi]
  | measure (m : Nat) : RunTyped tc u [.measure m]

/-- The steps are typed from what a reference holds, whose places have the type
`u`. -/
def FromTyped (tc : TypeCells T) (u : T) : Sel → List (StepR T) → Prop
  | .one _, ts => PathTyped tc u ts
  | .elems _ _, ts => RunTyped tc u ts

theorem FromTyped.plain {u : T} {x : Sel} {ts : List (StepR T)} (h : FromTyped tc u x ts) :
    ∀ r ∈ ts, plainStep r = true := by
  cases x with
  | one c => exact PathTyped.plain h
  | elems b es =>
    have run : RunTyped tc u ts := h
    clear h
    intro r hr
    cases run with
    | nil => cases hr
    | index rest =>
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exact PathTyped.plain rest r hr
    | range | measure =>
      rw [List.mem_singleton.1 hr]
      rfl

/-! ## Positions -/

/-- The two steps are at one position, which the first names `n` and the second
gives the symbol `s`. -/
inductive PositionPair : RStep → StepR T → String → Sym → Prop
  | index (n : String) (b : T) (s : Sym) : PositionPair (.index n) (.index b s) n s
  | segment (n : String) (b : T) (s : Sym) : PositionPair (.index n) (.segment b s) n s
  | page (n : String) (b : T) (s : Sym) : PositionPair (.page n) (.page b s) n s
  | lower (n m : String) (b : T) (lo hi : Sym) : PositionPair (.range n m) (.range b lo hi) n lo
  | upper (n m : String) (b : T) (lo hi : Sym) : PositionPair (.range m n) (.range b lo hi) n hi

/-- The name chapter 9 gives a position term of the function's own row or contract:
that of the term with each parameter read as the call passed it (`selfFootprint`). -/
def ownKey (self : Boundary T K) (e : Term) : String :=
  termKey (positionAtCall true self (selfArgs self) (self.refParams.map fun x => (x, ⟨.refParam x, []⟩)) e)

/-- Two readings give the positions of a path one value each: `eval` reads the terms
the state names them by, of which `terms` lists all, and `val` the symbols the
resolved steps have. A name has the symbol's value, and a literal has a value.
Another term may lie below zero, where it is no offset, and one that a read gives may
have no value, where a requirement states nothing of the element there [REL-4]. -/
def PositionsRead (self : Boundary T K) (terms : List Term) (eval : Term → Option Int) (val : Valuation)
    (steps : List RStep) (ts : List (StepR T)) : Prop :=
  ∀ (i : Nat) (r : RStep) (t : StepR T) (n : String) (s : Sym), steps[i]? = some r → ts[i]? = some t →
    PositionPair r t n s → ∀ e ∈ terms, ownKey self e = n →
      (e.direct = true → (eval e.norm).isSome = true) ∧ (∀ k : Nat, eval e.norm = some (k : Int) → val s = k) ∧
        ∀ x, e = .name x → eval e = some ((val s : Nat) : Int)

/-- `PositionsRead` of each path a caller of `self` compares, as it resolves at a point. -/
def CoversRead [TypeSys T] [ContractReads K] (self : Boundary T K) (o : OverlapAt T) (terms : List Term)
    (eval : Term → Option Int) (val : Valuation) : Prop :=
  ∀ w c p, (w, c) ∈ comparedCovers self → o.resolve c = some (.path p) →
    PositionsRead self terms eval val c.steps p.steps

/-- The terms by which a state names the positions of a parameter's regions. -/
def positionTerms (σ : StateSetting) (d : FormalReads) : List Term :=
  (d.rows.flatMap RowRegion.positions).map .name ++
    d.requirements.flatMap (fun u => keptValues (u.term.footSteps (u.position σ d true))) ++
    d.postconditions.flatMap fun u => keptValues (u.term.footSteps (u.position σ d false))

/-! ## The regions of a parameter -/

/-- No entry of a parameter's row goes on after a selection of many elements. Where
one does, chapter 9's path selects nothing after the selection (`selStep`). -/
def SelectionsEnd (d : FormalReads) : Bool :=
  d.rows.all fun r => r.suffix.isEmpty || r.selection == .whole || r.measured

/-- An observation of what the parameter `d` refers to goes the way of the steps `ts`,
which are of the types they are taken from, `t` being the parameter's type. A range is
of the elements of its type, and not of the entries of a map where it is divided. -/
def Goes (σ : StateSetting) (tc : TypeCells T) (d : FormalReads) (idx : String → Option Int) (val : Valuation)
    (ty : σ.Ty) (t : T) (o : ObservationPath) (ts : List (StepR T)) : Prop :=
  match d.mode with
  | none => Seen σ tc (Shaped tc) idx val ty o ts ∧ PathTyped tc t ts
  | some _ => RunSeen σ tc (Shaped tc) idx val ty o ts ∧ (∃ u, tc.elem t = some u ∧ RunTyped tc u ts) ∧
      ∀ b lo hi, ts = [.range b lo hi] → tc.entryView t = none

/-- What a state observes along `o` it observes along `o'` too. A test of a variant reads
the tag alone, where chapter 9 names a field of the variant's payload. The step to that
field reads the same tag. -/
inductive ObservedAlong (σ : StateSetting) : ObservationPath → ObservationPath → Prop
  | same (o : ObservationPath) : ObservedAlong σ o o
  | tag (vn f : String) (rest : ObservationPath) : (∀ ty, σ.payloadField ty vn "" = none) →
      ObservedAlong σ [.payload vn ""] (.payload vn f :: rest)
  | step (s : ObservationStep) {o o' : ObservationPath} : ObservedAlong σ o o' → ObservedAlong σ (s :: o) (s :: o')

/-- `Goes` of a region that is only read: the way of an observation that shows all the
region does. -/
def ReadGoes (σ : StateSetting) (tc : TypeCells T) (d : FormalReads) (idx : String → Option Int) (val : Valuation)
    (ty : σ.Ty) (t : T) (o : ObservationPath) (ts : List (StepR T)) : Prop :=
  ∃ o', ObservedAlong σ o o' ∧ Goes σ tc d idx val ty t o' ts

theorem Goes.read {d : FormalReads} {idx : String → Option Int} {val : Valuation} {ty : σ.Ty} {t : T}
    {o : ObservationPath} {ts : List (StepR T)} (goes : Goes σ tc d idx val ty t o ts) :
    ReadGoes σ tc d idx val ty t o ts :=
  ⟨o, .same o, goes⟩

/-- An observation and the steps it goes the way of end together, at a place and at no
measure, and each subscript has the value its symbol has. -/
def Whole (val : Valuation) (o : ObservationPath) (ts : List (StepR T)) : Prop :=
  o.length = ts.length ∧ (∀ m, StepR.measure m ∉ ts) ∧ (∀ m, ObservationStep.measure m ∉ o) ∧
    ∀ (i : Nat) (z : Int) (b : T) (s : Sym), o[i]? = some (.index z) → ts[i]? = some (.index b s) →
      z = ((val s : Nat) : Int)

/-- A written region and the path counted for it end together at a place
or name a measure. -/
def CountedRow (σ : StateSetting) (tc : TypeCells T) (d : FormalReads) (eval : Term → Option Int)
    (val : Valuation) (ty : σ.Ty) (t : T) (row : RowRegion) (ts : List (StepR T)) : Prop :=
  Goes σ tc d (fun x => eval (.name x)) val ty t (row.region eval) ts ∧
    (row.measured = false → Whole val (row.region eval) ts) ∧
    (row.measured = true → ∃ m, StepR.measure m ∈ ts)

/-- When a written entry of the caller has to supply its places for the
prefix `ts` of a call's write. -/
def CallEntryMatches (σ : StateSetting) (tc : TypeCells T) (compared : List (Bool × CodePath))
    (resolve : CodePath → Option (Loc T)) (d : FormalReads) (eval : Term → Option Int) (val : Valuation)
    (ty : σ.Ty) (t : T) (row : RowRegion) (ts : List (StepR T)) : Prop :=
  (∃ c, (true, c) ∈ compared ∧ resolve c = some (.path ⟨.refParam d.parameter, ts⟩)) ∧
    CountedRow σ tc d eval val ty t row ts

/-- Every comparison by a window part or page also names the length or
an enclosing place [EFF-1]. -/
def LengthsListed [TypeSys T] [ContractReads K] (own : Boundary T K) (o : OverlapAt T) (parameter : String) : Prop :=
  ∀ w c ts k r, (w, c) ∈ comparedCovers own → o.resolve c = some (.path ⟨.refParam parameter, ts⟩) →
    ts[k]? = some r → lengthStep r = true →
      ∃ w' c' us, (w', c') ∈ comparedCovers own ∧ o.resolve c' = some (.path ⟨.refParam parameter, us⟩) ∧
        (us = ts.take k ++ [.measure Layout.len] ∨ us <+: ts.take k)

/-- The regions of the parameter `d` are the compared paths of `own` at it, where `ty`
is the state's type for what it refers to and `t` chapter 7's type of the parameter.

- `read`: each region goes the way of a compared path (`ReadGoes`). The length of a range is in no
  place, and a contract's read of it is not compared [REF-4].
- `written`: each region counted as written goes the way of a written path.
- `counted`: each written path is the way of a region counted as written, the whole of
  it where that is no measure (`Whole`), and is that of a measure where the region
  is.
- `selects`: each entry of the row selects by what its tokens write at the types it is
  taken from, and the state's setting gives the slots (`RowRegion.Selects`).
- `lengths`: where a path selects a part or a page of a window, a compared path of the
  parameter names the window's length or a place around it. EFF-1 refuses a row that
  names no such length, and a contract selects neither. -/
structure ParameterListed [TypeSys T] [ContractReads K] (σ : StateSetting) (tc : TypeCells T) (own : Boundary T K)
    (o : OverlapAt T) (d : FormalReads) (ty : σ.Ty) (t : T) : Prop where
  read : ∀ eval val, CoversRead own o (positionTerms σ d) eval val → ∀ r ∈ d.regions σ eval false,
    (d.mode.isSome = true ∧ ∃ m rest, r = .measure m :: rest) ∨
      ∃ w c ts, (w, c) ∈ comparedCovers own ∧ o.resolve c = some (.path ⟨.refParam d.parameter, ts⟩) ∧
        ReadGoes σ tc d (fun x => eval (.name x)) val ty t r ts
  written : ∀ eval val, CoversRead own o (positionTerms σ d) eval val → ∀ row ∈ d.writes,
    ∃ c ts, (true, c) ∈ comparedCovers own ∧ o.resolve c = some (.path ⟨.refParam d.parameter, ts⟩) ∧
      Goes σ tc d (fun x => eval (.name x)) val ty t (row.region eval) ts
  counted : ∀ eval val, CoversRead own o (positionTerms σ d) eval val →
    ∀ c ts, (true, c) ∈ comparedCovers own → o.resolve c = some (.path ⟨.refParam d.parameter, ts⟩) →
      ∃ row ∈ d.writes, CountedRow σ tc d eval val ty t row ts
  selects : ∀ row ∈ d.rows, row.Selects σ ty
  lengths : LengthsListed own o d.parameter

/-- The regions the states of the symbolic code read of each parameter are compared
paths of chapter 9, at each point, in the state after any of the acts of an edge.
The parameter's type is the one its body of chapter 7 gives it. -/
def RegionsListed [TypeSys T] [ContractReads K] (σ : StateSetting) (tc : TypeCells T)
    (transfers : List (SPt × Option (State σ) × List (Act σ))) (nodeOf : SourcePt → Option (Nat × Nat))
    (bodies : OwnProgram T) (prog : Prog T K) (states : String → Nat → OverlapAt T) (vm : ViewMap) : Prop :=
  ∀ p st pre post, (p, some st, pre ++ post) ∈ transfers → ∀ pt : SourcePt, SPt.of pt = p →
    ∀ fn j, nodeOf pt = some (fn, j) → ∀ body f b n o, bodies[fn]? = some body →
      viewAt prog states vm fn j = some (f, b, n, o) →
      ∀ r ver d ty, (r, ver) ∈ (st.applyAll pre).roots → (st.applyAll pre).formal? r = some d →
        (st.applyAll pre).tyOf ver = some ty →
        SelectionsEnd d = true →
          ∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧ ParameterListed σ tc f.boundary o d ty t

/-- `SelectionsEnd` of each parameter that a state of the symbolic code knows, after any
of the acts of an edge. -/
def AllSelectionsEnd (σ : StateSetting) (transfers : List (SPt × Option (State σ) × List (Act σ))) : Prop :=
  ∀ p st pre post, (p, some st, pre ++ post) ∈ transfers → ∀ r d, (st.applyAll pre).formal? r = some d →
    SelectionsEnd d = true

end RegionReads
end Kernel
