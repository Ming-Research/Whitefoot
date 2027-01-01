module

public import Whitefoot.StateCallsAgree
public import Whitefoot.StateRows
public import Whitefoot.WriteActs
public import Whitefoot.PresentWalks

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

Both go on after a selection of many elements, a range, a page, a segment or a
part of a window: by what is taken of the run, and then below one element of it
(`Seen.group`, `PathTyped.picked`) [EFF-1].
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

/-- A state's selection of slots and a step of chapter 9's name the same elements of
a value of the state's type `t`, whose elements have the type `u`. A position has the
value both read. -/
inductive GroupSeen (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (idx : String → Option Int)
    (val : Valuation) (t u : σ.Ty) : SRowSelection → StepR T → Prop
  | interval {lo hi : String} {b : T} {l h : Sym} : tc.segmented b = false →
      idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) → SlotsAlike σ tc Fit b t u →
      GroupSeen σ tc Fit idx val t u (.interval lo hi) (.range b l h)
  | page {x : String} {b : T} {s : Sym} : tc.segmented b = false →
      idx x = some ((val s : Nat) : Int) → SlotsAlike σ tc Fit b t u →
      GroupSeen σ tc Fit idx val t u (.page x) (.page b s)
  | segment {x : String} {b : T} {s : Sym} : tc.segmented b = true →
      idx x = some ((val s : Nat) : Int) → SlotsAlike σ tc Fit b t u →
      GroupSeen σ tc Fit idx val t u (.segment x) (.segment b s)
  | window {b : T} {w : WinPart} : tc.segmented b = false → WindowAlike σ tc Fit b t u →
      GroupSeen σ tc Fit idx val t u (.window (partWord w)) (.part b w)

/-- The ranges `rs` a path takes of a run of elements are the first of the picks a
state takes of it, and `rest` are the picks after them. -/
inductive Narrows (val : Valuation) :
    List (RunPick (Option Int)) → List (StepR T) → List (RunPick (Option Int)) → Prop
  | nil (picks : List (RunPick (Option Int))) : Narrows val picks [] picks
  | within {lo hi : Option Int} {b : T} {l h : Sym} {picks rest : List (RunPick (Option Int))}
      {rs : List (StepR T)} : lo = some ((val l : Nat) : Int) → hi = some ((val h : Nat) : Int) →
      Narrows val picks rs rest → Narrows val (.within lo hi :: picks) (.range b l h :: rs) rest

/-- An observation of a value of the state's type and a path of chapter 9's
from the same value go the same way: step by step, to where chapter 9's path
ends. A position has the value both read, or the state reads it below zero, where
neither selects an element.

A selection of a run of elements goes on with what the state picks of the run.
Chapter 9's path ends in the run, or in a range of it (`group`), and each element
the state observes is among its elements. It goes on below one element of the run
(`picked`), or it takes the run's length, which lies in no place (`counted`). Below a
window's `last` or `next` both go on in each slot the path reaches by it (`each`): the
state reads the slot of the moment, or all those a call reaches. -/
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
  | group {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} {picks rest : List (RunPick (Option Int))}
      {rs : List (StepR T)} {o : ObservationPath} : GroupSeen σ tc Fit idx val t u sel r →
      (r.ordered = true ∨ rs = []) → Narrows val picks rs rest →
      Seen σ tc Fit idx val t (.group sel picks :: o) (r :: rs)
  | picked {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} {picks : List (RunPick (Option Int))}
      {rs : List (StepR T)} {o : ObservationPath} {b : T} {s : Sym} {z : Int} {ts : List (StepR T)} :
      GroupSeen σ tc Fit idx val t u sel r → r.ordered = true → Narrows val picks rs [.at (some z)] →
      (∀ k : Nat, z = k → val s = k) → Seen σ tc Fit idx val u o ts →
      Seen σ tc Fit idx val t (.group sel picks :: o) (r :: (rs ++ .index b s :: ts))
  | counted {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} {picks rest : List (RunPick (Option Int))}
      {rs : List (StepR T)} {o : ObservationPath} (ts : List (StepR T)) : GroupSeen σ tc Fit idx val t u sel r →
      r.ordered = true → Narrows val picks rs (.count :: rest) → Seen σ tc Fit idx val t (.group sel picks :: o) (r :: (rs ++ ts))
  | each {t u : σ.Ty} {b : T} {w w' : WinPart} {o : ObservationPath} {ts : List (StepR T)} :
      tc.segmented b = false → WindowAlike σ tc Fit b t u → w.oneSlot = true → (w' = w ∨ w' = w.duringCall) →
      ts ≠ [] → Seen σ tc Fit idx val u o ts →
      Seen σ tc Fit idx val t (.group (.window (partWord w')) [] :: o) (.part b w :: ts)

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
  | group {u : σ.Ty} {lo hi : String} {b : T} {l h : Sym} {picks rest : List (RunPick (Option Int))}
      {rs : List (StepR T)} {o : ObservationPath} : σ.element t = some u →
      idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) → Narrows val picks rs rest →
      RunSeen σ tc Fit idx val t (.group (.interval lo hi) picks :: o) (.range b l h :: rs)
  | picked {u : σ.Ty} {lo hi : String} {b c : T} {l h s : Sym} {z : Int} {picks : List (RunPick (Option Int))}
      {rs ts : List (StepR T)} {o : ObservationPath} : σ.element t = some u →
      idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) →
      Narrows val picks rs [.at (some z)] → (∀ k : Nat, z = k → val s = k) → Seen σ tc Fit idx val u o ts →
      RunSeen σ tc Fit idx val t (.group (.interval lo hi) picks :: o) (.range b l h :: (rs ++ .index c s :: ts))
  | counted {u : σ.Ty} {lo hi : String} {b : T} {l h : Sym} {picks rest : List (RunPick (Option Int))}
      {rs : List (StepR T)} {o : ObservationPath} (ts : List (StepR T)) : σ.element t = some u →
      idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) →
      Narrows val picks rs (.count :: rest) →
      RunSeen σ tc Fit idx val t (.group (.interval lo hi) picks :: o) (.range b l h :: (rs ++ ts))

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

/-- Steps that each take a range of a run of elements. -/
def RangesOnly (rs : List (StepR T)) : Prop := ∀ s ∈ rs, ∃ b l h, s = .range b l h

/-- The steps are of the types they are taken from: a field of a struct, a
payload field of an enum's variant, and a subscript, a range, a page, a segment
or a part of a window of the step's own type. From a run of elements a path goes
on by ranges of the run and then below one element of it, or ends with the run's
length. From a window's `last` or `next` it goes on below the slot. Any other
measure ends the path. -/
inductive PathTyped (tc : TypeCells T) : T → List (StepR T) → Prop
  | nil (b : T) : PathTyped tc b []
  | field {b u : T} {i : Nat} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false → tc.elem b = none →
      tc.variants b = [] → (tc.fields b)[i]? = some u → PathTyped tc u ts → PathTyped tc b (.field i :: ts)
  | payload {b u : T} {v i : Nat} {fs : List T} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false →
      tc.elem b = none → (tc.variants b)[v]? = some fs → fs[i]? = some u → PathTyped tc u ts →
      PathTyped tc b (.payload v i :: ts)
  | index {b u : T} {k : Sym} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false →
      tc.elem b = some u → tc.keyed b = false → PathTyped tc u ts → PathTyped tc b (.index b k :: ts)
  | many {b u : T} {r : StepR T} {rs : List (StepR T)} : (tc.primitive b || tc.handle b) = false →
      tc.elem b = some u → tc.keyed b = false → r.baseTy? = some b → (r.ordered = true ∨ rs = []) → RangesOnly rs →
      PathTyped tc b (r :: rs)
  | picked {b u c : T} {k : Sym} {r : StepR T} {rs ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false →
      tc.elem b = some u → tc.keyed b = false → r.baseTy? = some b → r.ordered = true → RangesOnly rs →
      PathTyped tc u ts → PathTyped tc b (r :: (rs ++ .index c k :: ts))
  | counted {b u : T} {r : StepR T} {rs : List (StepR T)} (m : Nat) : (tc.primitive b || tc.handle b) = false →
      tc.elem b = some u → tc.keyed b = false → r.baseTy? = some b → r.ordered = true → RangesOnly rs →
      PathTyped tc b (r :: (rs ++ [.measure m]))
  | slot {b u : T} {w : WinPart} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false →
      tc.elem b = some u → tc.keyed b = false → w.oneSlot = true → ts ≠ [] → PathTyped tc u ts →
      PathTyped tc b (.part b w :: ts)
  | measure {b u : T} (m : Nat) : (tc.primitive b || tc.handle b) = false → tc.elem b = some u →
      PathTyped tc b [.measure m]

theorem plain_of_base {r : StepR T} {b : T} (h : r.baseTy? = some b) : plainStep r = true := by
  cases r <;> first | rfl | cases h

theorem RangesOnly.plain {rs : List (StepR T)} (h : RangesOnly rs) : ∀ r ∈ rs, plainStep r = true := by
  intro r hr
  obtain ⟨b, l, u, rfl⟩ := h r hr
  rfl

theorem PathTyped.plain {b : T} {ts : List (StepR T)} (h : PathTyped tc b ts) : ∀ r ∈ ts, plainStep r = true := by
  induction h with
  | nil => intro r hr; cases hr
  | field _ _ _ _ _ ih | payload _ _ _ _ _ ih | index _ _ _ _ ih | slot _ _ _ _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · exact ih r hr
  | many _ _ _ hb _ ranges =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact plain_of_base hb
    · exact ranges.plain r hr
  | picked _ _ _ hb _ ranges _ ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact plain_of_base hb
    · rcases List.mem_append.1 hr with hr | hr
      · exact ranges.plain r hr
      · rcases List.mem_cons.1 hr with rfl | hr
        · rfl
        · exact ih r hr
  | counted m _ _ _ hb _ ranges =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact plain_of_base hb
    · rcases List.mem_append.1 hr with hr | hr
      · exact ranges.plain r hr
      · rw [List.mem_singleton.1 hr]
        rfl
  | measure =>
    intro r hr
    rw [List.mem_singleton.1 hr]
    rfl

/-- A path that begins with a field is typed from a struct. -/
theorem PathTyped.field_inv {b : T} {i : Nat} {ts : List (StepR T)} (h : PathTyped tc b (.field i :: ts)) :
    ∃ u, (tc.primitive b || tc.handle b) = false ∧ tc.elem b = none ∧ tc.variants b = [] ∧
      (tc.fields b)[i]? = some u ∧ PathTyped tc u ts := by
  cases h with
  | field plain none_ variants at_ rest => exact ⟨_, plain, none_, variants, at_, rest⟩
  | many _ _ _ base | picked _ _ _ base | counted _ _ _ _ base => cases base

/-- A path that begins with a payload field is typed from an enum. -/
theorem PathTyped.payload_inv {b : T} {v i : Nat} {ts : List (StepR T)} (h : PathTyped tc b (.payload v i :: ts)) :
    ∃ fs u, (tc.primitive b || tc.handle b) = false ∧ tc.elem b = none ∧ (tc.variants b)[v]? = some fs ∧
      fs[i]? = some u ∧ PathTyped tc u ts := by
  cases h with
  | payload plain none_ variant at_ rest => exact ⟨_, _, plain, none_, variant, at_, rest⟩
  | many _ _ _ base | picked _ _ _ base | counted _ _ _ _ base => cases base

/-- A path that begins with a measure is typed from a window. -/
theorem PathTyped.measure_inv {b : T} {m : Nat} {ts : List (StepR T)} (h : PathTyped tc b (.measure m :: ts)) :
    ∃ u, tc.elem b = some u := by
  cases h with
  | measure _ _ elem => exact ⟨_, elem⟩
  | many _ _ _ base | picked _ _ _ base | counted _ _ _ _ base => cases base

/-- An observation goes the way of a field by that field. -/
theorem Seen.field_inv {Fit : T → Owned → Prop} {idx : String → Option Int} {val : Valuation} {t : σ.Ty}
    {o : ObservationPath} {i : Nat} {ts : List (StepR T)} (h : Seen σ tc Fit idx val t o (.field i :: ts)) :
    ∃ f u o', o = .field f :: o' ∧ σ.field t f = some (i, u) ∧ Seen σ tc Fit idx val u o' ts := by
  cases h with
  | field at_ rest => exact ⟨_, _, _, rfl, at_, rest⟩
  | group seen | picked seen | counted _ seen => cases seen

/-- An observation goes the way of a payload field by that field of the variant. -/
theorem Seen.payload_inv {Fit : T → Owned → Prop} {idx : String → Option Int} {val : Valuation} {t : σ.Ty}
    {o : ObservationPath} {v i : Nat} {ts : List (StepR T)} (h : Seen σ tc Fit idx val t o (.payload v i :: ts)) :
    ∃ vn f vs u o', o = .payload vn f :: o' ∧ σ.variants t = some vs ∧ indexIn vn vs = some v ∧
      σ.payloadField t vn f = some (i, u) ∧ Seen σ tc Fit idx val u o' ts := by
  cases h with
  | payload variants index at_ rest => exact ⟨_, _, _, _, _, rfl, variants, index, at_, rest⟩
  | group seen | picked seen | counted _ seen => cases seen

/-- An observation goes the way of a measure by a measure, which ends the path. -/
theorem Seen.measure_inv {Fit : T → Owned → Prop} {idx : String → Option Int} {val : Valuation} {t : σ.Ty}
    {o : ObservationPath} {k : Nat} {ts : List (StepR T)} (h : Seen σ tc Fit idx val t o (.measure k :: ts)) :
    ts = [] ∧ ∃ m o', o = .measure m :: o' ∧ (∀ a p, σ.measurePath t a m = some p → p = [k]) ∧
      WordsBesideSlots σ t := by
  cases h with
  | measure word words => exact ⟨rfl, _, _, rfl, word, words⟩
  | group seen | picked seen | counted _ seen => cases seen

/-- The steps from a range of values of type `u`: a subscript or a part by its
ends counts the range's own elements. -/
inductive RunTyped (tc : TypeCells T) (u : T) : List (StepR T) → Prop
  | many {rs : List (StepR T)} : RangesOnly rs → RunTyped tc u rs
  | picked {b : T} {k : Sym} {rs ts : List (StepR T)} : RangesOnly rs → PathTyped tc u ts →
      RunTyped tc u (rs ++ .index b k :: ts)
  | counted {rs : List (StepR T)} (m : Nat) : RangesOnly rs → RunTyped tc u (rs ++ [.measure m])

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
    | many ranges => exact ranges.plain r hr
    | picked ranges rest =>
      rcases List.mem_append.1 hr with hr | hr
      · exact ranges.plain r hr
      · rcases List.mem_cons.1 hr with rfl | hr
        · rfl
        · exact PathTyped.plain rest r hr
    | counted m ranges =>
      rcases List.mem_append.1 hr with hr | hr
      · exact ranges.plain r hr
      · rw [List.mem_singleton.1 hr]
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
  termKey (positionAtEntry self (selfArgs self) (self.refParams.map fun x => (x, ⟨.refParam x, []⟩)) e)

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

/-- An observation of what the parameter `d` refers to goes the way of the steps `ts`,
which are of the types they are taken from, `t` being the parameter's type. A range is
of the elements of its type, and not of the entries of a map where it is divided. -/
def Goes (σ : StateSetting) (tc : TypeCells T) (d : FormalReads) (idx : String → Option Int) (val : Valuation)
    (ty : σ.Ty) (t : T) (o : ObservationPath) (ts : List (StepR T)) : Prop :=
  match d.mode with
  | none => Seen σ tc (Shaped tc) idx val ty o ts ∧ PathTyped tc t ts
  | some _ => RunSeen σ tc (Shaped tc) idx val ty o ts ∧ (∃ u, tc.elem t = some u ∧ RunTyped tc u ts) ∧
      ∀ b lo hi rest, ts = .range b lo hi :: rest → tc.entryView t = none

/-- The offsets a step of an observation subscripts with, one entry for each step chapter
9's path takes for it: a selection of a run has its picks after it. -/
def observedOffsets : ObservationStep → List (Option Int)
  | .index z => [some z]
  | .group _ picks => none :: picks.map fun p => match p with
    | .at z => z
    | _ => none
  | _ => [none]

theorem offsets_map {g : ObservationStep → ObservationStep} (same : ∀ s, observedOffsets (g s) = observedOffsets s) :
    ∀ o : ObservationPath, (o.map g).flatMap observedOffsets = o.flatMap observedOffsets
  | [] => rfl
  | s :: o => by rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, offsets_map same o, same]

/-- An observation and the steps it goes the way of end together, at a place and at no
measure or length of a run, and no offset it subscripts with is below zero, where it
would select nothing. -/
def Whole (o : ObservationPath) (ts : List (StepR T)) : Prop :=
  (o.flatMap observedOffsets).length = ts.length ∧ (∀ m, StepR.measure m ∉ ts) ∧ (∀ m, ObservationStep.measure m ∉ o) ∧
    (∀ z, some z ∈ o.flatMap observedOffsets → ∃ k : Nat, z = (k : Int)) ∧
    ∀ sel picks, ObservationStep.group sel picks ∈ o → RunPick.count ∉ picks

/-- A written region and the path counted for it end together at a place
or name a measure. -/
def CountedRow (σ : StateSetting) (tc : TypeCells T) (d : FormalReads) (eval : Term → Option Int)
    (val : Valuation) (ty : σ.Ty) (t : T) (row : RowRegion) (ts : List (StepR T)) : Prop :=
  Goes σ tc d (fun x => eval (.name x)) val ty t (row.region eval) ts ∧
    (row.measured = false → Whole (row.region eval) ts) ∧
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

- `read`: each region goes the way of a compared path. The length of a range is in no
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
        Goes σ tc d (fun x => eval (.name x)) val ty t r ts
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
        ∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧ ParameterListed σ tc f.boundary o d ty t

end RegionReads
end Kernel
