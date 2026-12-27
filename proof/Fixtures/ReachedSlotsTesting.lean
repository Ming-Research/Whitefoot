import Fixtures.GrownFactsTesting

/-!
# Every short run of a callee that appends and removes, against the state's reading of its row (WIN-2, EFF-2, EFF-5, STATE-3)

The runs are made here on lists, with no definition of the state chapter: an
append adds an element, a removal takes the last one, and `win` lays the list
out from the ring's head [WIN-1]. A body with an append has `writes(w.next),
writes(w.len)`, one with a removal `writes(w.last), writes(w.len)` [EFF-2,
WIN-2]. Whatever a run leaves is a store `CallReturned` has to admit and the
state after the call has to cover, and a fact derived after the call has to
hold in every one.

- `Flat`: one window, plain or a ring from each head, through a reference of
  the function's own and through its parameter; what a run cannot have changed
  is refused; which caller's row covers the call.
- `Facts`: what is derived of each element after the call.
- `Nested`: a ring of rings, whose callee changes the window at `i` and takes
  and adds windows, so that one entry's places lie in another's.
- `Ranged`: the window at `i` of a passed range of windows.
-/

namespace ReachedSlotsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (le)
open DerivedObligationsTesting (eq all derived)
open GrownFactsTesting (windows list)

abbrev Row := List (String × RowRegion)

/-- The parts of the window at `path` below the parameter. -/
def len (path : SPath := []) : String × RowRegion := ("w", { path, selection := .measure "len" })
def last (path : SPath := []) : String × RowRegion := ("w", { path, selection := .window "last" })
def next (path : SPath := []) : String × RowRegion := ("w", { path, selection := .window "next" })

def setting (ring : Bool) (caller callee : Row) : StateSetting :=
  { windows ring with
    typed := StateCounter.CallValues.tables.typed
    rowWrites := fun f => if f == "caller" then caller else if f == "callee" then callee else [] }

/-- A window of the elements `es` with `cap` slots, the first at the slot `head`. -/
def win (es : List Owned) (cap : Nat) (head : Nat := 0) : Owned :=
  .agg false 0 (Parts.ofList [some (u es.length), some (u cap), some (u head),
    some (.agg false 0 (Parts.ofList ((List.range cap).map fun k => es[(k + cap - head) % cap]?)))])

def storage (w : Owned) (i : Nat) : Store := storeOf [("v", .owned w), ("w", .ref (pl "v")), ("i", o i)]
def arrival {σ : StateSetting} (h : σ.History) (old w : Owned) (i : Nat) : ArrivalAt σ :=
  { store := storage w i, entry := storage old i, history := h, took := fun _ => none
    place := fun x => some (pl (if x == "w^" then "v" else x)) }
/-- Each version the call makes takes what the run left. -/
def valuation (old post : Owned) (i : Nat) (run : Option Held := none) : SValuation :=
  { base := fun x => some (if x == "entry i" then u i else old)
    own := fun x => if x.startsWith "call write" then some (.owned post) else if x == "rs" then run else none
    took := fun _ => none, place := fun x => some (pl (if x == "w^" then "v" else x)) }

/-- A function that owns the window, and one that has it by its parameter. -/
def owner (σ : StateSetting) (ty : σ.Ty) (int : σ.Ty) (acts : List (Act σ)) (reqs : List Stated := []) : State σ :=
  (stateAtEntry σ
    { fn := "owner", ctx := {}, params := [("v", ty, false), ("i", int, false)]
      contract := { params := ["v", "i"], result := "result", ensures := [], requires := reqs } }).applyAll
    (.read "vi" "i" [] :: acts)
def caller (σ : StateSetting) (refTy : σ.Ty) (int : σ.Ty) : State σ :=
  (stateAtEntry σ
    { fn := "caller", ctx := { params := [("w", refTy), ("i", int)], written := ["w"] }
      params := [("w", refTy, true), ("i", int, false)]
      contract := { params := ["w", "i"], result := "result", ensures := [], requires := [] } }).applyAll
    [.read "vi" "i" []]
/-- The call `callee(w: ref, i: vi)`. -/
def call (σ : StateSetting) (ref : String) (refTy int : σ.Ty) (post : List Rel := []) : CallInfo σ :=
  { callee := "callee", values := [("i", "vi")], refs := [("w", ref)], result := "got", resultTy := int, site := "call"
    ctx := { params := [("w", refTy), ("i", int)], written := ["w"] }
    contract := { params := ["w", "i"], result := "result", requires := []
                  ensures := post.map fun p => { route := none, body := .rel p } } }

/-- Every path to a part of a value, to a depth. -/
def paths : Nat → Owned → List Path
  | 0, _ => [[]]
  | n + 1, w => [] :: w.partNumbers.flatMap fun i =>
    [i] :: ((w.at? [i]).toList.flatMap fun x => (paths n x).map (i :: ·))

/-- What fails of a return that left `post` in the window: a clause of
`CallReturned`, or the cover of the state after the call's writes. -/
def failing {σ : StateSetting} (st : State σ) (c : CallInfo σ) (v : SValuation) (a a' : ArrivalAt σ)
    (params : List (RootEntry σ.toRelSetting)) (old post : Owned) : List String :=
  let written := (callPlaces σ st c v a.store).map (·.2)
  let outside := ((paths 5 old ++ paths 5 post).map (pl "v").below).all fun p =>
    written.any (·.overlaps p) || sameHeld (a'.store.get? p) (a.store.get? p)
  [("formed", c.formedIn st), ("before", st.WellFormed && StateCounter.WriteGaps.coveredBy st a v),
    ("returned", StateCounter.CallWriteGaps.returned st c v a a'), ("outside", outside),
    ("compared", callCompared σ st c v a.store params),
    ("covers", StateCounter.WriteGaps.coveredBy (callWritten σ st c) a' v)].filterMap fun (what, holds) =>
      if holds then none else some what

def report (what : String) (bad : List String) : IO Unit := do
  let shown := String.join ((bad.take 12).map ("\n" ++ ·))
  unless bad.isEmpty do throw (IO.userError s!"{what}: {bad.length} wrong, among them:{shown}")

/-! ## One window -/

inductive Op where
  | push
  | pop
  deriving DecidableEq, Repr

/-- What a body of the steps leaves of a window of `cap` slots, where each step
is one its table row admits; the `k`-th appends `9 + k`. -/
def run (cap : Nat) : List Op → List Int → Option (List Int)
  | [], es => some es
  | .push :: ops, es => if es.length < cap then run cap ops (es ++ [9 + Int.ofNat ops.length]) else none
  | .pop :: ops, es => if es.isEmpty then none else run cap ops es.dropLast
def bodies : Nat → List (List Op)
  | 0 => [[]]
  | n + 1 => [] :: (bodies n).flatMap fun ops => [.push :: ops, .pop :: ops]
/-- The effect row of a body that has the steps [EFF-2]. -/
def rowOf (pops pushes : Bool) : Row := (if pops then [last] else []) ++ [len] ++ (if pushes then [next] else [])

namespace Flat

def cap : Nat := 3
def ints (n : Nat) : List Int := (List.range n).map Int.ofNat
def lay (es : List Int) (head : Nat) : Owned := win (es.map u) cap head
/-- A row, by whether its body removes and appends, the length before the call
and what a run of up to three steps leaves. -/
def runs : List ((Bool × Bool) × Nat × List Int) :=
  ((bodies 3).filter (!·.isEmpty)).flatMap (fun ops => (List.range (cap + 1)).filterMap fun n =>
    (run cap ops (ints n)).map fun es => ((ops.contains .pop, ops.contains .push), n, es)) |>.eraseDups
def heads (ring : Bool) : List Nat := if ring then [0, 1, 2] else [0]

def wrong (ring through : Bool) (row : Row) (n head : Nat) (post : Owned) : List String :=
  let σ := setting ring row row
  let (old, ref) := (lay (ints n) head, T.ref list)
  let st := if through then caller σ ref u64 else owner σ list u64 [.form "rv" "v" [] (T.ref list) none]
  failing st (call σ (if through then "&w" else "rv") ref u64) (valuation old post 0)
    (arrival [rootOf "w"] old old 0) (arrival [rootOf "w"] old post 0)
    [{ name := "w", root := rootOf "w", held := .ref (pl "v"), ty := ref },
      { name := "i", root := rootOf "i", held := o 0, ty := u64 }] old post

-- Two and three steps of one kind are among the runs, and so are mixed ones.
#guard runs.contains ((false, true), 0, [11, 10, 9]) && runs.contains ((true, false), 3, []) &&
  runs.contains ((true, true), 2, [0, 9]) && runs.contains ((true, true), 1, [9])

#eval show IO Unit from do
  let mut bad : List String := []
  for ring in [false, true] do
    for through in [false, true] do
      for ((pops, pushes), n, es) in runs do
        for head in heads ring do
          let row := rowOf pops pushes
          let found := wrong ring through row n head (lay es head)
          unless found.isEmpty do
            bad := bad ++ [s!"ring {ring}, parameter {through}, pops {pops}, pushes {pushes}, {n} from {head} to {es}: {found}"]
  report "returns of runs" bad

-- A slot that no run of the body reaches, and the capacity, have to stay.
#eval show IO Unit from do
  let mut bad : List String := []
  for ring in [false, true] do
    for ((pops, pushes), n, es) in runs do
      for head in heads ring do
        let filled := (List.range n).map fun k => (head + k) % cap
        let kept := (List.range cap).filter fun k => if filled.contains k then !pops else !pushes
        for p in [Layout.cap] :: kept.map fun k => [Layout.slots, k] do
          match (lay es head).setAt p (some (u 99)) with
          | none => bad := bad ++ [s!"no place {p}"]
          | some post =>
            unless (wrong ring false (rowOf pops pushes) n head post).contains "outside" do
              bad := bad ++ [s!"ring {ring}, pops {pops}, pushes {pushes}, {n} from {head} to {es}, changed at {p}: accepted"]
  report "changes no run makes" bad

-- A caller's row covers each call whose slots, where there are any, are under a part it names.
#eval show IO Unit from do
  let mut bad : List String := []
  let rows := [(true, false), (false, true), (true, true), (false, false)]
  for ring in [false, true] do
    for (pops, pushes) in rows do
      for (pops', pushes') in rows do
        for n in List.range (cap + 1) do
          let σ := setting ring (rowOf pops pushes) (rowOf pops' pushes')
          let (st, a) := (caller σ (T.ref list) u64, arrival (σ := σ) [rootOf "w"] (lay (ints n) 1) (lay (ints n) 1) 0)
          let old := lay (ints n) 1
          let covered := (callPlaces σ st (call σ "&w" (T.ref list) u64) (valuation old old 0) a.store).all fun (r, p) =>
            attributedWrite st a r p
          unless covered == ((!pops' || pops || n == 0) && (!pushes' || pushes || n == cap)) do
            bad := bad ++ [s!"ring {ring}, {n} elements, caller {pops} {pushes}, callee {pops'} {pushes'}: {covered}"]
  report "covers of a call" bad

end Flat

/-! ## What is known of the elements

`v` has the length 2 and no element above 7. Each append adds one above 7. The
callee ensures the length `k`. -/

namespace Facts

def after (ring : Bool) (row : Row) (k : Nat) : State (setting ring [] row) :=
  let σ := setting ring [] row
  callContinuation σ
    (owner σ list u64 [.form "rv" "v" [] (T.ref list) none]
      [.rel (eq (.measure (n "v") "len") (lit 2)),
        all "a" (.measure (n "v") "len") (le (.index (n "v") (n "a")) (lit 7))])
    (call σ "rv" (T.ref list) u64 [eq (.measure (deref "w") "len") (lit (Int.ofNat k))])
/-- What the runs of a body with these steps leave at the length `k`. A branch
can pass over a step. -/
def left (pops pushes : Bool) (k : Nat) : List (List Int) :=
  ((bodies 4).filter fun ops => (pops || !ops.contains .pop) && (pushes || !ops.contains .push)).filterMap fun ops =>
    (run 4 ops [7, 7]).filter (·.length == k)

#eval show IO Unit from do
  let mut bad : List String := []
  for ring in [false, true] do
    for (pops, pushes) in [(true, false), (false, true), (true, true)] do
      for k in List.range 5 do
        let ends := left pops pushes k
        unless ends.isEmpty do
          let st := after ring (rowOf pops pushes) k
          for i in List.range k do
            let known := derived st (.rel (le (.index (n "v") (lit (Int.ofNat i))) (lit 7)))
            let true_ := ends.all fun es => es[i]?.all (· ≤ 7)
            if known && !true_ then
              bad := bad ++ [s!"ring {ring}, pops {pops}, pushes {pushes}, length {k}: element {i} is known, and a run replaces it"]
            -- An index below the length overlaps no slot an append fills [WIN-2].
            if !pops && i < 2 && !known then
              bad := bad ++ [s!"ring {ring}, length {k}: element {i} is not known after appends alone"]
  report "facts after a call" bad

end Facts

/-! ## A window of windows

The callee changes the window at `i`, whichever it is by then, takes the last
window and adds one of another capacity. Each window is a ring. -/

namespace Nested

abbrev Inner := List Int × Nat
def lists : T := T.arr list
def inner (w : Inner) : Owned := win (w.1.map u) w.2 (w.2 - 1)
def outer (ring : Bool) (ws : List Inner) : Owned :=
  win (ws.map fun w => if ring then inner w else win (w.1.map u) w.2) 2 (if ring then 1 else 0)

inductive Step where
  | push
  | pop
  | add
  | take
  deriving DecidableEq, Repr

def run (i : Nat) : List Step → List Inner → Option (List Inner)
  | [], ws => some ws
  | .push :: ss, ws => do
    let (es, cap) ← ws[i]?
    if es.length < cap then run i ss (ws.set i (es ++ [9 + Int.ofNat ss.length], cap)) else none
  | .pop :: ss, ws => do
    let (es, cap) ← ws[i]?
    if es.isEmpty then none else run i ss (ws.set i (es.dropLast, cap))
  | .add :: ss, ws => if ws.length < 2 then run i ss (ws ++ [([5], 2)]) else none
  | .take :: ss, ws => if ws.isEmpty then none else run i ss ws.dropLast
def bodies : Nat → List (List Step)
  | 0 => [[]]
  | n + 1 => [] :: (bodies n).flatMap fun ss => [.push, .pop, .add, .take].map (· :: ss)
def at_ : SPath := [.index "i"]
def rowOf (ss : List Step) : Row :=
  let has := fun s => ss.contains s
  (if has .take then [last] else []) ++ (if has .take || has .add then [len] else []) ++ (if has .add then [next] else []) ++
    (if has .pop then [last at_] else []) ++ (if has .push || has .pop then [len at_] else []) ++
      (if has .push then [next at_] else [])

def starts : List (List Inner) := [[([1], 3)], [([1], 3), ([2, 3], 3)]]
def runs (size : Nat) : List (Row × Nat × List Inner × List Inner) :=
  ((bodies size).filter (!·.isEmpty)).flatMap (fun ss => starts.flatMap fun ws => (List.range ws.length).filterMap fun i =>
    (run i ss ws).map fun ws' => (rowOf ss, i, ws, ws')) |>.eraseDups

def wrong (row : Row) (i : Nat) (old post : Owned) : List String :=
  let σ := setting true [] row
  let ref := T.ref lists
  failing (owner σ lists u64 [.form "rv" "v" [] (T.ref lists) none]) (call σ "rv" ref u64) (valuation old post i)
    (arrival [rootOf "w"] old old i) (arrival [rootOf "w"] old post i)
    [{ name := "w", root := rootOf "w", held := .ref (pl "v"), ty := ref },
      { name := "i", root := rootOf "i", held := o i, ty := u64 }] old post

-- A changed window that is then taken, and one put in its place, are among the runs.
#guard (runs 3).any (fun (row, i, ws, ws') => i == 0 && ws.length == 1 && ws' == [] && row.contains (next at_)) &&
  (runs 3).any fun (row, i, ws, ws') => i == 0 && ws.length == 1 && ws' == [([5], 2)] && row.contains (next at_)

#eval show IO Unit from do
  let mut bad : List String := []
  for (row, i, ws, ws') in runs 3 do
    for row in [row, row.reverse] do
      let found := wrong row i (outer true ws) (outer true ws')
      unless found.isEmpty do
        bad := bad ++ [s!"{repr (row.map (·.2.selection))} at {i}, {ws} to {ws'}: {found}"]
  report "returns of nested runs" bad

-- The window beside the one the callee changes stays, and so does an element an append leaves.
#guard (wrong [len at_, next at_] 0 (outer true [([1], 3), ([2], 3)]) (outer true [([1, 9, 8], 3), ([2], 3)])).isEmpty
#guard (wrong [len at_, next at_] 0 (outer true [([1], 3), ([2], 3)]) (outer true [([1, 9, 8], 3), ([2, 9], 3)])).contains "outside"
#guard (wrong [len at_, next at_] 0 (outer true [([1], 3), ([2], 3)]) (outer true [([4, 9, 8], 3), ([2], 3)])).contains "outside"

end Nested

/-! ## The window at an index of a range -/

namespace Ranged

open Nested (Inner lists outer at_)

def held : Held := .range (pl "v").run ((List.range 2).map fun k => (pl "v").below [Layout.slots, k])
def wrong (row : Row) (i : Nat) (old post : List Inner) : List String :=
  let σ := setting false [] row
  let (old, post, ref) := (outer false old, outer false post, T.ref lists)
  failing (owner σ lists u64 [.form "rs" "v" [] (T.ref lists) (some (lit 2))]) (call σ "rs" ref u64)
    (valuation old post i (some held)) (arrival [rootOf "w"] old old i) (arrival [rootOf "w"] old post i)
    [{ name := "w", root := rootOf "w", held := held, ty := ref },
      { name := "i", root := rootOf "i", held := o i, ty := u64 }] old post

#eval show IO Unit from do
  let mut bad : List String := []
  for ss in Nested.bodies 3 do
    unless ss.isEmpty || ss.contains .add || ss.contains .take do
      for i in [0, 1] do
        let ws : List Inner := [([1], 3), ([2, 3], 3)]
        if let some ws' := Nested.run i ss ws then
          let found := wrong (Nested.rowOf ss) i ws ws'
          unless found.isEmpty do bad := bad ++ [s!"{repr ss} at {i}, to {ws'}: {found}"]
  report "returns of runs through a range" bad
#guard (wrong [len at_, next at_] 1 [([1], 3), ([2], 3)] [([1, 9], 3), ([2, 9, 8], 3)]).contains "outside"

end Ranged

end ReachedSlotsTesting
