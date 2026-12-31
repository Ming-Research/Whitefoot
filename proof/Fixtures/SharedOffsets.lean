import Whitefoot.CertProofs
import Fixtures.DerivedSites
import Whitefoot.SiteLaunches
import Whitefoot.SiteProductProof
import Whitefoot.LaunchObservations

/-! # Offsets that are one value have one number

Two iterations each form the run `&a[m..hi]` and write its element at the
binder. Where `m` is `lo + 1`, the judges take the two starts as one value, and
the two ends (`sameOffsets`); where it is `i + 1`, only the ends. Each iteration
is run alone from the loop's launch, and what it reads of each offset is
compared: that two offsets that are one value have one number is what
`SiteAnswersHold` asks of offsets a member reads. -/

namespace SharedOffsets

open Kernel DerivedSites

def env : Env := { overlap := fun _ _ => true }

/-- The machine at which a frame launches a site, with that frame, looked for
along the root's own steps. -/
def launchFrom (code : SiteCode) : Nat → Machine SourcePt → Option (Machine SourcePt × Frame SourcePt)
  | 0, _ => none
  | n + 1, m =>
    let launching : Option (Frame SourcePt) :=
      (m.strand? []).bind fun st => st.frames.head?.filter fun f =>
        match execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
        | .ok _ _ (.overlap ..) => true
        | _ => false
    match launching with
    | some f => some (m, f)
    | none => (stepBy code env m []).bind (launchFrom code n)

/-- `main` calls `part` with the offsets 1 and 5, and `m` is one more than
`from_`. -/
def program (from_ : String) : Source :=
  programOf (["alias exit_status = std::process::exit_status;"] ++
    part (times 2 [s!"    let m = {from_} + 1_u64;", "    let q = &a[m..hi];", "    set q^[i] = i;"]) ++
    ["fn main() -> status: std::process::ExitStatus pure {", "  part(lo: 1_u64, hi: 5_u64);",
      "  return exit_status(code: 0_u8);", "}"])

def loop : SourceSite := { fn := "part", first := [4], form := .loop }

/-- The program with its loop as the one site, whether or not that is
permitted. -/
def codeOf (from_ : String) : SiteCode := ⟨{ source := program from_, params := secondCaseParams }, [loop]⟩

#guard (sitesOf secondCaseParams (program "lo")).contains loop
#guard !(sitesOf secondCaseParams (program "i")).contains loop

def launched (c : SiteCode) : Option (Machine SourcePt × Frame SourcePt) := launchFrom c 200 (Machine.start c)

/-- The element of the run as the view of an iteration names it, with the
offsets `m`, `hi` and `i`. -/
def element (c : SiteCode) : Option SitePlace :=
  (launched c).bind fun (_, f) =>
    ((c.launchView f.point).member 0).accesses.findSome? fun a => a.place.filter (·.ranged)

/-- What strand `y`, run alone, has read of each offset of a place where it
makes the access. -/
def alone (c : SiteCode) (y : StrandId) (p : SitePlace) : Nat → Machine SourcePt → List (Option Nat) →
    Option (List (Option Nat))
  | 0, _, _ => none
  | n + 1, m, seen =>
    if standsAt y p.fn p.here m then some seen
    else (stepBy c env.solo m y).bind fun m' => alone c y p n m' (seenAt y p.fn p.offsets m' seen)

/-- What iteration `k` reads of the offsets of its element. -/
def readBy (c : SiteCode) (k : Nat) : Option (List (Option Nat)) := do
  let (m, _) ← launched c
  let p ← element c
  let start ← stepBy c env m []
  let (y, _) ← start.members.find? fun x => !m.members.contains x && x.2.taken && x.2.index == k
  alone c y p 60 start (seenAt y p.fn p.offsets start [])

/-- The offsets of the element in two iterations that the judges take as one
value: for each of the second, the one of the first. -/
def same (c : SiteCode) : Option (List (Option Nat)) := (element c).map fun p => c.same p p

/-- Whether each two offsets that `same` pairs have one number in what two
iterations read. -/
def agree (same first second : List (Option Nat)) : Bool :=
  same.zipIdx.all fun (i, j) => i.all fun i => (first[i]?.join).isSome && first[i]? == second[j]?

/-- Whether the offsets that the judges pair agree in the two iterations. -/
def paired (c : SiteCode) : Bool :=
  match same c, readBy c 0, readBy c 1 with
  | some s, some first, some second => agree s first second
  | _, _, _ => false

#guard same (codeOf "lo") == some [some 0, some 1, none]
#guard readBy (codeOf "lo") 0 == some [some 2, some 5, some 0]
#guard readBy (codeOf "lo") 1 == some [some 2, some 5, some 1]
#guard paired (codeOf "lo")

-- Check the actual numbers, including the computed read of lo + 1.
-- Replacing a common endpoint, dropping it, or pairing private binders
-- must fail on the very same two observations.
def jointReads : Option Bool := do
  let c := codeOf "lo"
  let p ← element c
  let left ← readBy c 0
  let right ← readBy c 1
  let pairedAt ← same c
  let (xs, ys) := LaunchFrame.numbers (memberReads c.base.params c.base.source) p p
  let some (some n) := xs[0]? | return false
  let some o := p.offsets[0]? | return false
  return o.isRead && ys[0]? == some (some n) &&
    xs[2]? == some none && ys[2]? == some none &&
    agree pairedAt left right && !agree pairedAt left (right.set 0 (some 3)) &&
    !agree pairedAt left (right.set 0 none) && !agree (pairedAt.set 2 (some 2)) left right

#guard jointReads == some true

-- A start that is each iteration's own is paired with none.
#guard same (codeOf "i") == some [none, some 1, none]
#guard readBy (codeOf "i") 0 == some [some 1, some 5, some 0]
#guard readBy (codeOf "i") 1 == some [some 2, some 5, some 1]
#guard paired (codeOf "i")

-- Had it been paired, the numbers would have differed.
#guard !agree [some 0, some 1, none] [some 1, some 5, some 0] [some 2, some 5, some 1]

/-- Read an indexed parameter access where its iteration makes it. -/
def parameterAt (c : SiteCode) (start : Machine SourcePt) (f : Frame SourcePt)
    (k : Nat) (name : String) : Option (SitePlace × Nat) := do
  let (y, _) ← start.members.find? fun x => x.2.taken && x.2.index == k
  let p ← ((c.launchView f.point).member k).accesses.findSome? fun a =>
    a.place.filter fun p => p.place.root == .refParam name && p.offsets.length == 1
  let [some i] ← alone c y p 60 start (seenAt y p.fn p.offsets start []) | none
  return (p, i)

/-- Take the derived loop as the first overlap. Check the actual slots too:
the two arrays are apart even if both sides mistakenly use the first index. -/
def copySlots : Option Bool := do
  let site : SourceSite := { fn := "pour", first := [0], form := .loop }
  guard ((sitesOf secondCaseParams copyParameters).contains site)
  let c : SiteCode := ⟨{ source := copyParameters, params := secondCaseParams }, [site]⟩
  let (m, f) ← launched c
  guard (m.members.all fun x => !x.2.taken)
  let start ← stepBy c env m []
  let (p, i) ← parameterAt c start f 0 "b"
  let (q, j) ← parameterAt c start f 1 "a"
  guard (i == 0 && j == 1 && rowSeparates copyParameters p q)
  let st := launchStore m f
  let some (.one b) := rootSel st f.act (.refParam "b") | none
  let some (.one a) := rootSel st f.act (.refParam "a") | none
  let sides := c.same p q
  let ps := comparedPaths (p.loc.mapSyms (siteSide sides false)) (q.loc.mapSyms (siteSide sides true))
  let v := joinSides (fun _ => i) (fun _ => j)
  let .one x ← concretize siteCells v st f.act ps.1 | none
  let .one y ← concretize siteCells v st f.act ps.2 | none
  -- Probe the representation in the same store. The slots field contains
  -- the selected element, and an empty range still depends on its base.
  let [.index t _] := p.place.steps | none
  let slots : RPlace String := ⟨p.place.root, [.field Layout.slots]⟩
  let empty : RPlace String := ⟨p.place.root, [.range t (.at 0) (.at 0)]⟩
  let .elems _ [] ← concretize siteCells v st f.act empty | none
  let .one field ← concretize siteCells v st f.act slots | none
  guard (field == b.below [Layout.slots])
  let apart := fun r s => (Query.apart r s).holds siteCells (fun _ => i) st f.act
  let .one other ← concretize siteCells (fun _ => i) st f.act q.place | none
  guard (other == a.below (Layout.slotPath 0) && apart p.place q.place)
  guard (!apart slots p.place && apart slots q.place)
  guard (!apart (p.place.take 0) empty && apart (q.place.take 0) empty)
  return x == b.below (Layout.slotPath 0) && y == a.below (Layout.slotPath 1) &&
    (Query.apart ps.1 ps.2).holds siteCells v st f.act

#guard copySlots == some true

/-- At the read through `saved`, the assignment to `r` has already run.
Read the endpoints from the member's header, in each of its two rounds. -/
def innerReads (c : SiteCode) (y : StrandId) (p : SitePlace) (flow : Option RefFlow) :
    Nat → Machine SourcePt → Ledger → List (List (Option Nat))
  | 0, _, _ => []
  | n + 1, m, L =>
    let here := if standsAt y p.fn p.here m then
        [p.offsets.zipIdx.map fun (o, i) => memberOffset c.base.params c.base.source m L y [] i o]
      else []
    match stepBy c env.solo m y with
    | none => here
    | some u => here ++ innerReads c y p flow n u
        (L.stepIn c (fun pt => if pt.fn == p.fn then flow else flowOf params c.base.source pt) m (.strand y) u)

def savedReads : Option (List (List (Option Nat))) := do
  let src := localLoop "c"
  let c : SiteCode := ⟨{ source := src, params }, [{ fn := "main", first := [2], form := .loop }]⟩
  let (m, f) ← launched c
  let start ← stepBy c env m []
  let (y, _) ← start.members.find? fun x => x.2.taken && x.2.index == 1
  let p ← element c
  guard (p.offsets.take 2 |>.all (fun o => p.localOffset o && !o.isRead))
  guard (c.same p p == [none, none, some 2])
  let L := ({} : Ledger).step c m (.strand []) start
  return innerReads c y p (flowOf params src f.point) 60 start L

#guard savedReads == some [[some 0, some 4, some 0], [some 1, some 5, some 0]]

/-- The first statement of a plain loop reads the reference on arrival.
The second read ends the loop, so there is no later visit to supply it. -/
def firstReads : Option (List (List (Option Nat))) := do
  let src := mainOf ([array "c" 2, "  set c[1_u64] = 1_u64;"] ++ times 2 [
    "    let r = &c[0_u64];", "    loop {", "      let x = r^;",
    "      if x == 1_u64 {", "        break;", "      }",
    "      set r = &c[1_u64];", "    }"])
  let c : SiteCode := ⟨{ source := src, params }, [{ fn := "main", first := [2], form := .loop }]⟩
  let (m, f) ← launched c
  let start ← stepBy c env m []
  let (y, _) ← start.members.find? fun x => x.2.taken && x.2.index == 1
  let p ← ((c.launchView f.point).member 1).accesses.findSome? fun a =>
    a.place.filter fun p => p.offsets.any fun o => p.localOffset o && !o.isRead
  let L := ({} : Ledger).step c m (.strand []) start
  return innerReads c y p (flowOf params src f.point) 60 start L

#eval show IO Unit from do
  let reads := firstReads
  unless reads == some [[some 0], [some 1]] do
    throw <| IO.userError s!"plain loop first statement offsets {repr reads}"

/-- Two incoming paths name the same product in opposite orders.
Withholding the second row leaves its result but removes its equality
and the product that would otherwise survive the join. -/
private def productCheck (withheld : Bool) : Bool :=
  let src : Source := { aliases := [], fns := [] }
  let ty := MT.owned Ty.u64
  let s : SiteState src := siteActs {} [.lit "a" (.int 64 false 2) ty, .lit "b" (.int 64 false 3) ty]
  let p : SPt := { fn := "probe", pos := [0] }
  let q : SPt := { fn := "probe", pos := [1] }
  let left : Act (siteStateSetting src) := .row "left" "*" ["a", "b"] ty
  let right : Act (siteStateSetting src) := .row "right" "*" ["b", "a"] ty
  let act := right.withholding (if withheld then ["right"] else [])
  let out := siteAct s act
  let app := out.facts.any fun f => f.id == "right:application0"
  let made := productsInto src [(p, s), (q, s)] [] (.join "j" p [(p, [left]), (q, [act])])
  if withheld then !app && made.isEmpty && out.has "right"
  else app && made == [("a", "b", "left")]

#guard productCheck true
#guard productCheck false

example {src : Source} {states : List (SPt × SiteState src)} {available : List (SPt × HeldProducts)}
    {j : String} {fork p : SPt} {inputs : List (SPt × List (Act (siteStateSetting src)))}
    {acts : List (Act (siteStateSetting src))} {x y v : String}
    (product : (x, y, v) ∈ productsInto src states available (.join j fork inputs))
    (chosen : (p, acts) ∈ inputs) :
    ∃ st, states.lookup p = some st ∧ ∃ w,
      (x, y, w) ∈ productsAfter src st acts ((available.lookup p).getD []) ∨
      (y, x, w) ∈ productsAfter src st acts ((available.lookup p).getD []) :=
  SiteProductProof.join_input product chosen

end SharedOffsets

namespace SharedOffsets
open Kernel SiteProductProof

/-- The product table can refer to internal node names. Only the written
multiplicity, the leaf and the returned binding need frame readings. -/
example {src : Source} (made : HeldProducts) (st : SiteState src)
    (fr : RelFrame (siteStateSetting src).toRelSetting) (m : String) (e : Term)
    (values : String → Option Int) (products : ValidProducts values made)
    (canonical : ∀ x y r, (x, y, r) ∈ made →
      valueNamed st (.name x) = some x ∧ valueNamed st (.name y) = some y)
    (scale : ReadsNode st fr values (.name m))
    (leaves : ∀ t, FoldLeaf (siteStateSetting src).toRelSetting e t → ReadsNode st fr values t)
    (result : ∀ t, FoldLeaf (siteStateSetting src).toRelSetting e t → ∀ r,
      foldValue (stepSetting src made) st m t = some (.name (heldName r)) →
      evalInt _ fr (.name (heldName r)) = values r) :
    FoldInputs (stepSetting src made) st fr m e :=
  fold_inputs products canonical scale leaves result

end SharedOffsets

namespace SharedOffsets
open Kernel SiteProductProof

/-- A continuation can establish a product on either side of the call.
The after list starts with the referent versions delivered by the call. -/
example {src : Source} (states : List (SPt × SiteState src)) (available : List (SPt × HeldProducts))
    (p : SPt) (before after : List (Act (siteStateSetting src))) (info : CallInfo (siteStateSetting src))
    (values : String → Option Int) (st : SiteState src) (found : states.lookup p = some st)
    (old : ValidProducts values ((available.lookup p).getD []))
    (args : CheckedRows values st before)
    (results : CheckedRows values (callContinuation _ (siteActs st before) info) after) :
    ValidProducts values (productsInto src states available (.continuation p before info after)) :=
  continuation_valid found old args results

end SharedOffsets

namespace SharedOffsets
open Kernel SiteProductProof

/-- The representative can be named by an untaken arm and can compute
the operands in reverse order. No equality of the two results is given. -/
example {src : Source} (st : SiteState src) (sv : SValuation) (wf : st.WellFormed = true)
    (x y first taken r s : String) (ty : (siteStateSetting src).Ty) (ts : List String)
    (lhs : rowKeyParts r = ("*", ts)) (rhs : rowKeyParts s = ("*", ts))
    (rep : ⟨first, .val (.row r [x,y]), ty⟩ ∈ st.nodes)
    (actual : ⟨taken, .val (.row s [y,x]), ty⟩ ∈ st.nodes) :
    contentIndex (evalAll _ sv st) first = contentIndex (evalAll _ sv st) taken :=
  representative wf sv lhs rhs rep actual

end SharedOffsets

namespace SharedOffsets
open Kernel SiteProductProof

/-- The selected node need only have content. Its integer value must
follow from the stored operation and the two actual operand values. -/
example {src : Source} (st : SiteState src) (sv : SValuation) (wf : st.WellFormed = true)
    (x y v r : String) (ty : (siteStateSetting src).Ty) (key : (rowKeyParts r).1 = "*")
    (node : ⟨v, .val (.row r [x,y]), ty⟩ ∈ st.nodes)
    (present : ∃ w, contentValue (evalAll _ sv st) v = some w) :
    ValidProducts (contentIndex (evalAll _ sv st)) [(x,y,v)] :=
  defined_product wf sv key node present

end SharedOffsets
