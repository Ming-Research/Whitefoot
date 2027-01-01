import Whitefoot.DescriptorFormation
import Fixtures.PageSelectors
import Whitefoot.OperandMoves
import Whitefoot.DescribeProof.Forms.Evaluating

namespace Kernel.DescriptorTests

open PageSelectors (word pageRef setting cells)

def parsed (ty expr : String) (direct := false) : Option Tree := do
  let rhs := if direct then "use_run(x: " ++ expr ++ ")" else expr
  let s := readSource (.node "program" (judgedItems (linesBytes [
    "fn f(s: &" ++ ty ++ "<u64>, i: u64) -> result: unit reads(s) {",
    "  let r = " ++ rhs ++ ";", "  return unit;", "}"])))
  let f ← s.fn? "f"
  (typedExprs f).findSome? fun (_, e) => match e.kids with
    | [.node "atom" [.node "borrow_expr" [o,p]]] => some (.node "atom" [.node "borrow_expr" [o,p]])
    | _ => none

def binding (x : String) := Place.binding ([], 0) x
def names := [("s","s"), ("i","i"), ("r","r")]
def sub : Subscript := ⟨true, false, fun _ _ i => i⟩
def params : RowParams := { PageSelectors.prm with subscript := fun _ _ => some sub }

def store (v : Owned) (i : Nat) : Store :=
  { acts := [([],0)], roots := [((binding "s").root, .ref (binding "owner")),
    ((binding "owner").root, .owned v), ((binding "i").root, .owned (u64V i))] }

def evaluate (prm : RowParams) (st : Store) (a : Tree) : Option (Held × List Place) := do
  let row : Row Unit := withAtom prm default ([],0) names 32 a fun h =>
    .write (binding "r") h (.finish (.goto ()))
  let .ok s es _ := execRow {} row st [] | none
  return (← s.get? (binding "r"), ((RowEvent.accesses es).filter (·.kind == .read)).map (·.place))

def walk (prm : RowParams) (a : Tree) (tape : Tape MT) : Option (Kind MT) :=
  let types : SourceTypes MT :=
    { literal := fun _ => some word, truth := word, row := fun _ _ _ => none,
      construction := fun _ => none, runs := fun _ _ => none }
  match Walk.run (Walk.atom types cells prm default names .start 32 a) tape with
  | .ok (k, []) => some k
  | _ => none

def rd : ActReads setting :=
  { names, referent := fun _ => some "owner", litTy := fun _ => some word, exprTy := fun _ => some pageRef }

def segs := L3.segmentsMake [2,0,3] (u64V 7)
def examples := [("Segments","&s^[i]"), ("Segments","&s^.all"), ("Paged","&s^.pages[i]")]

def before (t : String × String) : Option (Bool × Bool × Bool) := do
  let a ← parsed t.1 t.2
  let es := if t.2 == "&s^.all" then [] else [some (.value word : Kind MT)]
  let (as, _) ← atomActs rd "r" 32 a
  return ((evaluate params (store segs 2) a).any fun h => match h.1 with | .ref .. => true | _ => false,
    (walk params a (some .ref :: es)).any fun k => match k with | .ref => true | _ => false,
    as.any fun | .form .. => true | _ => false)

-- With only an ordinary subscript cell, the first index gives one
-- reference. The other two names cannot be reached as fields.
#guard examples.map before == [some (true,true,true), some (false,false,true), some (false,false,true)]

def paged := Owned.arrayParts 6 (Parts.ofList ((List.range 6).map fun i => some (u64V i)))

def segTy : MT := .owned (Ty.prelude "Segments" [.int 64 false])
def table : TypeCells MT :=
  { cells with
    elem := fun t => if t == segTy then some word else cells.elem t
    segmented := fun t => t == segTy
    segmentExtent := fun _ => L3.checkedExtent L3.segmentsLengths
    subscript := fun t => if t == segTy then sub else cells.subscript t
    rangeKind := fun t => if t == PageSelectors.paged then some .run else cells.rangeKind t }

def storage (seg : Bool) (p : Tree) : Option SelectorCells :=
  if p.tokens.map (·.text) == ["s","^"] then
    some (table.selectorCells (if seg then segTy else PageSelectors.paged))
  else none

/-- A run keeps the offset `start` of its first slot, and an empty run the
offset it was formed at. -/
def check (ty expr : String) (i start : Nat) (want : List Nat) (sel : Capture)
    (reads : List Nat) (tape : Tape MT) : Bool := Id.run do
  let some a := parsed ty expr | return false
  let seg := ty == "Segments"
  let prm := { params with storage := fun _ => storage seg }
  let st := store (if seg then segs else paged) i
  let p := binding "owner"
  let h := Held.range (p.run.advance start) (want.map fun j => p.below (Layout.slotPath j)) []
  let index := if expr == "&s^.all" then [] else [binding "i"]
  let places := [binding "s"] ++ index ++ reads.map fun j => p.below [j]
  unless evaluate prm st a == some (h, places) do return false
  unless walk prm a (some .ref :: tape) == some (.run false) do return false
  let some (as, _) := atomActs { rd with storage := storage seg } "r" 32 a | return false
  unless as.all DescribeProof.Formed.argumentAct && as.all DescribeProof.Formed.sourceShape do return false
  let some (.formRange _ _ "owner" [] _ got (.name "r extent")) := as.getLast? | return false
  unless got == sel do return false
  let some arg := parsed ty expr true | return false
  let row : Row Unit := withArgs prm default ([],0) names 32 [("x",arg)] fun vs =>
    match vs with
    | [("x",v)] => .write (binding "r") v (.finish (.goto ()))
    | _ => .outside "missing argument"
  let .ok out _ _ := execRow {} row st [] | return false
  unless out.get? (binding "r") == some h do return false
  return derefStep h .len == some (.inr want.length) && want.zipIdx.all fun (j,n) =>
    derefStep h (.index n) == some (.inl (p.below (Layout.slotPath j)))

def w : Option (Kind MT) := some (.value word)
#guard check "Segments" "&s^[i]" 2 2 [2,3,4] (.segment "r offset 0") [Layout.bounds] [w,none]
#guard check "Segments" "&s^[i]" 1 2 [] (.segment "r offset 0") [Layout.bounds] [w,none]
#guard check "Segments" "&s^.all" 0 0 [0,1,2,3,4] .all [Layout.cap] [w]
#guard check "Paged" "&s^.pages[i]" 1 4 [4,5] (.page "r offset 1") [Layout.len,Layout.head,Layout.cap] [w,w,w,w]
-- The base of an empty run names where it starts too.
#guard !(check "Segments" "&s^[i]" 1 0 [] (.segment "r offset 0") [Layout.bounds] [w,none])

/-- Reading the first element of the bound run after replacing the
original offset must use the captured position. -/
def reuse (ty expr : String) (v : Owned) (idx expected : Nat) : Bool := Id.run do
  let s := readSource (.node "program" (judgedItems (linesBytes [
    "fn f(s: &" ++ ty ++ "<u64>, i: u64) -> result: u64 reads(s) {",
    "  let r = " ++ expr ++ ";", "  let a = r^[0_u64];", "  return a;", "}"])))
  let some f := s.fn? "f" | return false
  let some use := (typedExprs f).findSome? (fun (_, e) => match e.kids with
    | [.node "atom" [p]] => if p.tokens.map (·.text) == ["r","^","[","0_u64","]"] then
        some (Tree.node "atom" [p]) else none
    | _ => none) | return false
  let some borrow := parsed ty expr | return false
  let prm := { params with storage := fun _ => storage (ty == "Segments") }
  let row : Row Unit := withAtom prm default ([],0) names 32 borrow fun h =>
    .write (binding "r") h (.write (binding "i") (.owned (u64V 0))
      (withAtom prm default ([],0) names 32 use fun x => .write (binding "a") x (.finish (.goto ()))))
  let .ok out es _ := execRow {} row (store v idx) [] | return false
  let some last := ((RowEvent.accesses es).filter (·.kind == .read)).getLast? | return false
  let slot := (binding "owner").below (Layout.slotPath expected)
  return last.place == slot && out.get? (binding "a") == (store v idx).get? slot

#guard reuse "Segments" "&s^[i]" segs 2 2
#guard reuse "Segments" "&s^.all" segs 1 0
#guard reuse "Paged" "&s^.pages[i]" paged 1 4

def stopped (ty expr : String) (v : Owned) (i : Nat) : Bool :=
  (parsed ty expr).any fun a =>
    (evaluate { params with storage := fun _ => storage (ty == "Segments") } (store v i) a).isNone

#guard stopped "Segments" "&s^[i]" segs 3
#guard stopped "Paged" "&s^.pages[i]" paged 2
#guard stopped "Paged" "&s^.pages[i]" (.arrayParts 0 .nil) 0

def ordinary (ty expr : String) (params : RowParams) (want : Held) : Bool :=
  (parsed ty expr).any fun a =>
    (evaluate params (store paged 1) a).any fun (h,_) => h == want

#guard ordinary "Paged" "&s^[i]" { params with storage := fun _ => storage false }
  (.ref ((binding "owner").below (Layout.slotPath 1)))
#guard ordinary "Paged" "&s^[1_u64..3_u64]" { params with storage := fun _ => storage false }
  (.range ((binding "owner").run.advance 1) ([1,2].map fun i => (binding "owner").below (Layout.slotPath i)) [])
#guard ordinary "Record" "&s^.all" { params with step := fun _ _ => some 1 }
  (.ref ((binding "owner").below [1]))
#guard ordinary "Record" "&s^.pages[i]" { params with step := fun _ _ => some 1 }
  (.ref ((binding "owner").below ([1] ++ Layout.slotPath 1)))

#guard (parsed "Segments" "&s^[i]").any fun a =>
  (walk { params with storage := fun _ => storage true } a [some .ref,some .ref,none]).isNone
#guard (parsed "Paged" "&s^.pages[i]").any fun a =>
  (walk { params with storage := fun _ => storage false } a [some .ref,w,some .ref,w,w]).isNone
#guard (RunSelector.page 4).extent 1 (.owned (u64V 4)) == none
#guard (RunSelector.page 4).extent 0 (.owned (u64V 4)) == some (0,4)
#guard RunSelector.segment.extent 0 (.owned (.agg false 0 (.full (u64V 2) (.full (u64V 1) .nil)))) == none
#guard RunSelector.all.extent 0 (.owned (u64V 0)) == some (0,0)
#guard RunSelector.all.extent 0 (.owned (.int 8 false 1)) == none
#guard selectorWord (.owned (.int 64 false (-1))) == none

def compare (ty expr : String) (v : Owned) (i : Nat) (cap : Capture) : Bool :=
  (parsed ty expr).any fun a =>
    let seg := ty == "Segments"
    let prm := { params with storage := fun _ => storage seg }
    let st := store v i
    let t := if seg then segTy else PageSelectors.paged
    let h := selectionAt table st (binding "owner") t (fun _ => some (.owned (u64V i))) cap
    h.isSome && (evaluate prm st a).map Prod.fst == h &&
      h.any fun run => captureTyped setting PageSelectors.page cap.mode? st (binding "owner") run

#guard compare "Segments" "&s^[i]" segs 2 (.segment "i")
#guard compare "Segments" "&s^[i]" segs 1 (.segment "i")
#guard compare "Segments" "&s^.all" segs 0 .all
#guard compare "Segments" "&s^.all" (L3.segmentsMake [] (u64V 0)) 0 .all
#guard compare "Paged" "&s^.pages[i]" paged 1 (.page "i")
#guard !(compare "Segments" "&s^[i]" (L3.segmentsMake [1] (.int 8 false 4)) 0 (.segment "i"))
#guard !(compare "Paged" "&s^.pages[i]" (.arrayParts 1 (.vacant .nil)) 0 (.page "i"))
#guard !(compare "Paged" "&s^.pages[i]" paged 1 (.interval .contiguous "i" "i" none))

-- An interval of the paged owner needs its run mode. One page is
-- contiguous. Its elements are still visited in logical slot order.
def interval (mode : RangeMode) : Option Held :=
  selectionAt table (store paged 0) (binding "owner") PageSelectors.paged
    (fun x => some (.owned (u64V (if x == "l" then 1 else 3)))) (.interval mode "l" "h" none)

#guard interval .contiguous == none
#guard interval .run == some (.range ((binding "owner").run.advance 1)
  ([1,2].map fun i => (binding "owner").below (Layout.slotPath i)) [])
#guard (RunSelector.page 4).extent 2 (.owned (u64V 8)) == none
#guard RunSelector.segment.extent 0 (.owned (.agg false 0 (.full (u64V 0) (.vacant .nil)))) == none
#guard !(compare "Paged" "&s^.pages[i]" (.fullArray [.int 8 false 0]) 0 (.page "i"))
#guard compare "Paged" "&s^.pages[i]" (.fullArray [u64V 0]) 0 (.page "i")

-- The final index has the atom's remaining fuel even when walking
-- all the steps of the original place would run out of fuel first.
#guard (parsed "Segments" "&s^[move i]").any fun a => !atomKeepsStore 2 a
#guard (parsed "Segments" "&s^[i]").any fun a => atomKeepsStore 2 a
#guard (parsed "Paged" "&s^.pages[move i]").any fun a => !atomKeepsStore 2 a

def indirect (path : SPath) : PlaceAt :=
  {root := none, path := [.index "i"], referent := some {root := "owner", path}}

#guard (indirect [.field "data"]).storageRoot == some ("owner", [.field "data",.index "i"])
#guard (indirect [.index "*"]).storageRoot == none
#guard RunSelector.segment.target [.field "data",.index "i"] == some ([.field "data"],"i")
#guard (RunSelector.page 4).target [.field "data",.index "i"] == none
#guard (RunSelector.page 4).target [.field "data",.field "pages",.index "i"] == some ([.field "data"],"i")

-- Check the exact source evidence demanded by the final formation act.
-- In particular equal lengths alone do not justify permuting the slots.
def evidence (v : Owned) (ty : MT) (sel : RunSelector) (index start : Nat) (slots : List Nat)
    (extent : Nat) (wrongType := false) : Bool :=
  let tc := if wrongType then { table with elem := fun _ => some (.owned (.int 8 false)) } else table
  let σ : StateSetting := { setting with rangeCells := some tc }
  let p := binding "owner"
  let st : State σ :=
    { roots := [("owner","v")],
      nodes := [⟨"v",.ver .base,ty⟩,⟨"i",.val .own,word⟩] }
  let acts := descriptorActs (σ := σ) "r" "owner" [] pageRef sel "i"
  let place := fun x : String => if x == "owner" then some p else none
  let a : ArrivalAt σ :=
    { store := store v index, entry := store v index,
      place, took := fun _ => none, history := ([] : ValidityDigest)}
  let run := Held.range (p.run.advance start) (slots.map fun j => p.below (Layout.slotPath j)) []
  let val : SValuation :=
    { base := fun _ => some v, place, took := a.took,
      own := fun x => ([("r",run),("i",.owned (u64V index)),("r extent",.owned (u64V extent))] :
        List (String × Held)).lookup x}
  let cut := st.applyAll (acts.take 1)
  st.actsFormed acts && rangeAt σ cut val a "r" "owner" [] pageRef (sel.capture "i") (.name "r extent")

#guard evidence segs segTy .segment 1 2 [] 0
#guard !(evidence segs segTy .segment 1 2 [] 0 true)
#guard !(evidence segs segTy .segment 1 0 [] 0)
#guard evidence segs segTy .segment 2 2 [2,3,4] 3
#guard !(evidence segs segTy .segment 2 0 [2,3,4] 3)
#guard !(evidence segs segTy .segment 2 2 [4,3,2] 3)
#guard !(evidence segs segTy .segment 2 2 [2,3,4] 2)
#guard !(evidence segs segTy .segment 3 5 [] 0)
#guard evidence segs segTy .all 0 0 [0,1,2,3,4] 5
#guard evidence paged PageSelectors.paged (.page 4) 1 4 [4,5] 2
#guard !(evidence paged PageSelectors.paged (.page 4) 1 4 [0,1] 2)
#guard !(evidence paged PageSelectors.paged (.page 4) 2 8 [] 0)

end Kernel.DescriptorTests
