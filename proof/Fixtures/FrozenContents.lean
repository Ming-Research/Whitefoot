import Whitefoot.OwnProofs.CreationTrail
import Whitefoot.OwnProofs.RowFormedStep
import Whitefoot.OwnProofs.RowEntriesTyped
import Whitefoot.OwnProofs.RowTyped
import Whitefoot.CallProof.KeptPaths
import Whitefoot.StateCode
import Fixtures.Examples
import Fixtures.Lowering
import Whitefoot.OwnProofs.Common
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.ExitBinderSet
import Whitefoot.OwnProofs.Store

/-!
# The value of a frozen object in the ownership analysis (#2121)

A program reads the value of a frozen object without an atomic statement
[EXEC-2, SHARE-1]. Each program below makes such a read and runs to its end on
the machine: directly, through a reference to a part of the value, and through
a second handle that lies in the value.
-/

namespace Probe.FrozenContents

open Kernel Probe

/-- The root of a frozen object's value. -/
def objectRoot : Root → Bool
  | .frozen _ => true
  | _ => false

section
variable {C P : Type} [Code C P]

/-- Whether the root context's next row makes an access into a frozen value. -/
def contentStep (c : C) (m : Machine P) : Bool :=
  match m.strand? [] with
  | some st =>
    match st.frames with
    | f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ evs _ => (RowEvent.accesses evs).any fun a => objectRoot a.place.root
      | .stuck _ => false
    | [] => false
  | none => false

/-- The first machine on the root context's steps whose next row does so. -/
def contentAt (c : C) : Nat → Machine P → Option (Machine P)
  | 0, _ => none
  | k + 1, m => if contentStep c m then some m else (stepAt c {} m (.strand [])).bind (contentAt c k)

end

private def cells : TypeCells String :=
  { OwnFixture.cells with
    handle := fun t => t == "Frozen<ByteLink>" || t == "Frozen<u8>" || t == "Shared<u8>"
    object := fun t => match t with
      | "Frozen<ByteLink>" => some (.frozen, "ByteLink")
      | "Frozen<u8>" => some (.frozen, "u8")
      | "Shared<u8>" => some (.shared, "u8")
      | _ => none
    fields := fun t => if t == "ByteLink" then ["Frozen<u8>"] else [] }

/-- `f = frozen_new(7); x = f.inner`: a read of the frozen value. -/
def readsFrozen : Script := ⟨[
  [ fun a => .finish (.create .frozen (releaseWalk cells "u8") (u8 7) (v a "f") (0, 1)),
    fun a => .read (v a "f") (handleOf fun o => .read ⟨.frozen o, []⟩ fun x =>
      .write (v a "x") x (.finish (.goto (0, 2)))),
    fun a => .read (v a "x") fun x =>
      match x with
      | .owned (.int _ _ n) => .finish (.scopeExit ["f", "x"] [(v a "f", releaseWalk cells "Frozen<u8>")] (0, if n == 7 then 3 else 4))
      | _ => .outside "not a u8",
    fun _ => .finish (.ret [statusOwned 0]),
    fun _ => .finish (.ret [statusOwned 1]) ] ]⟩

/-- `f = frozen_new(Pair(3, 7)); r = &f.inner.second; x = r^`: a read through a
reference to a part of the frozen value. -/
def readsThroughReference : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (.agg false 0 (.full (u8 3) (.full (u8 7) .nil))) (v a "f") (0, 1)),
    fun a => .read (v a "f") (handleOf fun o => .write (v a "r") (.ref ⟨.frozen o, [1]⟩ [v a "f"]) (.finish (.goto (0, 2)))),
    fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p fun x => .write (v a "x") x (.finish (.goto (0, 3)))
      | _ => .outside "not a reference",
    fun a => .read (v a "x") fun x =>
      .finish (.scopeExit ["f", "r", "x"] [(v a "f", Owned.handles)] (0, if x == .owned (u8 7) then 4 else 5)),
    fun _ => .finish (.ret [statusOwned 0]),
    fun _ => .finish (.ret [statusOwned 1]) ] ]⟩

namespace DirectRead

private def creation : Ev String := .share "f" (.leaf (.lit (u8 7))) "u8"

private def walkAt (p : Pt) : Control Pt → Prop
  | .create _ w _ _ _ => p = (0, 0) ∧ w = releaseWalk cells "u8"
  | _ => True

-- Check every continuation, including the two failure exits and the
-- response to a read returning a value of the wrong shape.
private theorem finishes (p : Pt) (a : ActId) :
    RowFinishes (walkAt p) (Code.rowAt readsFrozen p a) := by
  change RowFinishes (walkAt p) (readsFrozen.rowOf p a)
  rcases p with ⟨_ | fn, j⟩
  · rcases j with _ | _ | _ | _ | _ | j <;>
      simp only [Script.rowOf, readsFrozen, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil]
    · exact .finish _ ⟨rfl, rfl⟩
    · apply RowFinishes.read
      intro h
      unfold handleOf
      split
      · exact .read _ _ fun _ => .write _ _ _ (.finish _ trivial)
      · exact .outside _
    · apply RowFinishes.read
      intro h
      split
      · exact .finish _ trivial
      · exact .outside _
    · exact .finish _ trivial
    · exact .finish _ trivial
    · exact .outside _
  · simp only [Script.rowOf, readsFrozen, List.getElem?_cons_succ, List.getElem?_nil]
    exact .outside _

/-- Only the first node creates an object. The remaining nodes need no
restriction on their source events for this particular obligation. -/
theorem creation_walk (env : Env) {b : Body String} {node : Node String}
    (first : b.nodes[0]? = some node) (last : node.evs.getLast? = some creation) :
    CreationsWalkTheirType readsFrozen env cells [b] { node := some } := by
  intro m s st f store evs k w value dest next _ result
  have check : f.point = (0, 0) ∧ w = releaseWalk cells "u8" :=
    own_execRow_finishes st.reach (finishes f.point f.act) result
  exact ⟨"u8", NodeMap.creationType_of_share (congrArg some check.1) rfl first last _, check.2⟩

-- Comparing the result on the created byte alone misses the wrong walk.
example : Owned.handles (u8 7) = releaseWalk cells "u8" (u8 7) ∧
    Owned.handles ≠ releaseWalk cells "u8" := by
  refine ⟨rfl, fun eq => ?_⟩
  have same := congrFun eq (.agg false 0 (.full (.handle ([], 0)) .nil))
  change [(([], 0) : ObjId)] = [] at same
  cases same

end DirectRead

/-- `g = frozen_new(7); f = frozen_new(move g); x = f.inner.inner`: a read
through a handle that lies in a frozen value. -/
def readsNested : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "g") (0, 1)),
    fun a => .consume (v a "g") fun g =>
      match g with
      | .owned g => .finish (.create .frozen Owned.handles g (v a "f") (0, 2))
      | _ => .outside "not a handle",
    fun a => .read (v a "f") (handleOf fun o => .read ⟨.frozen o, []⟩ (handleOf fun i =>
      .read ⟨.frozen i, []⟩ fun x => .write (v a "x") x (.finish (.goto (0, 3))))),
    fun a => .read (v a "x") fun x =>
      .finish (.scopeExit ["g", "f", "x"] [(v a "f", Owned.handles)] (0, if x == .owned (u8 7) then 4 else 5)),
    fun _ => .finish (.ret [statusOwned 0]),
    fun _ => .finish (.ret [statusOwned 1]) ] ]⟩

/-- The contrast: the same frame reads its own binding. -/
def readsBinding : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .read (v a "x") fun _ => .finish (.goto (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ] ]⟩

-- Each program runs to its end, and each but the contrast reaches such a step.
#guard [readsFrozen, readsThroughReference, readsNested, readsBinding].all fun c => exitOf (run c) == some 0
#guard [readsFrozen, readsThroughReference, readsNested].all fun c => (contentAt c 8 (Machine.start c)).isSome
#guard (contentAt readsBinding 8 (Machine.start readsBinding)).isNone

-- The direct read reaches the object without a parameter entry binding.
-- A proof excluding all frozen reads from covered rows used to rely on
-- physical containment. A content step now names the new root explicitly.
#guard (contentAt readsFrozen 8 (Machine.start readsFrozen)).any fun m =>
  m.store.roots.all fun (r, _) => match r with
    | .binding _ x => x.toList.head? != some '$'
    | _ => true

/-! ## Two handles with one value

Here `f.inner.child.inner` and `g.inner.child.inner` name one byte. A
reference into it depends on the handle at its own binding. The handle in
the link is itself in a frozen value and needs no second selector. -/

private def ctx : Ctx String :=
  { tc := cells, node := 0, pr := fun _ _ => false
    body := { locals := [("f", "Frozen<ByteLink>", .own), ("g", "Frozen<ByteLink>", .own), ("r", "u8", .ref)] } }

private def act : ActId := ([], 0)
private def link : ObjId := ([], 1)
private def child : ObjId := ([], 2)
private def other : ObjId := ([], 3)
private def byte (o : ObjId) : Place := ⟨.frozen o, []⟩
private def store : Store :=
  { acts := [act]
    roots := [(.binding act "f", .owned (.handle link)), (.binding act "g", .owned (.handle link)),
      (.frozen link, .owned (.agg false 0 (.full (.handle child) .nil))),
      (.frozen child, .owned (u8 7)), (.frozen other, .owned (u8 7))] }

private def declared : Root → Option String
  | .binding _ "f" | .binding _ "g" => some "Frozen<ByteLink>"
  | _ => none

private def via (x : String) : RPlace String := ⟨.binding x, [.content, .field 0, .content]⟩
private def cursor : Loc String := .cover (wholeOf "f") (0, "r") [] { content := true }

-- A raw path can follow a stored handle without the object having a
-- record. These local comparisons alone do not establish registration.
private def unregistered : Store := { acts := [act], roots := [(.binding act "f", .owned (.handle link))] }
private def rawCrossing : RPlace String := ⟨.binding "f", [.content]⟩

#guard (unregistered.root? (.frozen link)).isNone
#guard (selPlaces cells (fun _ => 0) unregistered act rawCrossing) == [byte link]
#guard argLocHolds cells (fun _ => 0) unregistered act (.path rawCrossing) [byte link] none
#guard concretizesB cells (fun _ => 0) unregistered act cursor (byte link)

-- Losing the binding later cannot justify the earlier cut. Both stores
-- give the same address type, but only one holds the object at that cut.
private def temporary (s : Store) :=
  s.setRoot (.binding act "r") (some (.ref (byte link) [Place.binding act "f"]))

private def overwritten (s : Store) :=
  ((temporary s).setRoot (.binding act "r") none).setRoot (.binding act "f") none

#guard [unregistered, store].all fun s =>
  RowEdit.addressTy cells (temporary s)
    (RowEdit.reachTy cells (temporary s) declared [Place.binding act "f"]) (byte link) == some "ByteLink" &&
  ((overwritten s).root? (.binding act "r")).isNone &&
  (RowEdit.reachTy cells (overwritten s) declared [Place.binding act "f"] (.frozen link)).isNone

#guard ((temporary store).root? (.frozen link)).isSome
#guard ((temporary unregistered).root? (.frozen link)).isNone

example : ¬ FrozenFits cells declared (temporary unregistered) := by
  intro fit
  obtain ⟨_, present, _⟩ := fit.of_reachTy [Place.binding act "f"] link "ByteLink" (by decide +kernel)
  have missing : (temporary unregistered).root? (.frozen link) = none := by decide +kernel
  rw [missing] at present
  cases present

/-! ## The type of a particular nested crossing

A local store, with no claim that a run creates it. The child occurs
twice in the same parent. The second field calls it storage, though the
first calls it a byte. A lookup by object number visits the byte first. -/

namespace NestedTypes

private def tc : TypeCells String :=
  { cells with
    fields := fun t => if t == "Pair" then ["Frozen<u8>", "Frozen<Bytes>"] else []
    elem := fun t => if t == "Bytes" then some "u8" else none
    handle := fun t => t == "Frozen<Pair>" || t == "Frozen<u8>" || t == "Frozen<Bytes>"
    object := fun t => match t with
      | "Frozen<Pair>" => some (.frozen, "Pair")
      | "Frozen<u8>" => some (.frozen, "u8")
      | "Frozen<Bytes>" => some (.frozen, "Bytes")
      | _ => none }

private def pair : Owned := .agg false 0 (.full (.handle child) (.full (.handle child) .nil))
private def sample : Store :=
  { acts := [act], roots := [(.binding act "f", .owned (.handle link)),
      (.frozen link, .owned pair), (.frozen child, .owned (u8 7))] }

private def rt (r : Root) : Option String :=
  if r = .binding act "f" then some "Frozen<Pair>" else none

private def second : Place := (byte link).below [1]

#guard frozenHandles tc "Pair" pair == [(child, "u8"), (child, "Bytes")]
#guard RowEdit.reachTy tc sample rt [Place.binding act "f"] (.frozen child) == some "u8"
#guard RowEdit.handleHead tc sample (RowEdit.reachTy tc sample rt [Place.binding act "f"]) second ==
  some (child, "Bytes")
example : selStep tc (fun _ => 0) sample (.one second) .content = some (.one (byte child)) := by rfl
#guard fitsTy tc "Pair" pair && fitsTy tc "u8" (u8 7) && !fitsTy tc "Bytes" (u8 7)

private theorem onlyHead {q : Place} {x : ObjId} {t : String}
    (head : RowEdit.handleHead tc sample rt q = some (x, t)) :
    (x, t) = (link, "Pair") := by
  obtain ⟨r, path⟩ := q
  have address : ∃ u, RowEdit.addressTy tc sample rt ⟨r, path⟩ = some u := by
    have check := head
    unfold RowEdit.handleHead at check
    split at check
    · rename_i _ _ _ typed
      obtain ⟨u, ok, _⟩ := Option.bind_eq_some_iff.mp typed
      exact ⟨u, ok⟩
    · cases check
  obtain ⟨u, ok⟩ := address
  by_cases same : r = .binding act "f"
  · subst r
    cases path with
    | nil =>
      have first : RowEdit.handleHead tc sample rt (Place.binding act "f") = some (link, "Pair") := by
        decide +kernel
      exact Option.some.inj (head.symm.trans first)
    | cons i tail =>
      have none : RowEdit.addressTy tc sample rt ⟨.binding act "f", i :: tail⟩ = none := by
        simp [RowEdit.addressTy, rt, RowEdit.route, show tc.handle "Frozen<Pair>" = true by decide +kernel]
      rw [none] at ok
      cases ok
  · have none : RowEdit.addressTy tc sample rt ⟨r, path⟩ = none := by
      simp [RowEdit.addressTy, rt, same]
    rw [none] at ok
    cases ok

-- Even quantifying over all lists of initial places cannot expose
-- the second field as an independent head under the original root types.
private def LookupFits (s : Store) : Prop :=
  ∀ hs o T, RowEdit.reachTy tc s rt hs (.frozen o) = some T →
    ∃ v, s.root? (.frozen o) = some (.owned v) ∧ fitsTy tc T v = true

private theorem sampleFits : LookupFits sample := by
  intro hs o T typed
  rw [RowEdit.reachTy, contentTy] at typed
  obtain ⟨_, ⟨x, t⟩, _, parts, hit, _⟩ := List.findSome?_eq_some_iff.mp typed
  obtain ⟨q, _, head⟩ := List.mem_filterMap.mp (show (x, t) ∈ hs.filterMap
    (RowEdit.handleHead tc sample rt) by rw [parts]; simp)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (onlyHead head)
  dsimp only at hit
  split at hit
  · rename_i same
    obtain rfl := eq_of_beq same
    obtain rfl := Option.some.inj hit
    exact ⟨pair, by decide +kernel, by decide +kernel⟩
  · change contentTy tc sample 2 [(child, "u8"), (child, "Bytes")] o = some T at hit
    by_cases same : child = o
    · subst o
      have first : contentTy tc sample 2 [(child, "u8"), (child, "Bytes")] child = some "u8" := by
        decide +kernel
      obtain rfl := Option.some.inj (hit.symm.trans first)
      exact ⟨u8 7, by decide +kernel, by decide +kernel⟩
    · have root : sample.root? (.frozen child) = some (.owned (u8 7)) := by decide +kernel
      have empty (t : String) : frozenHandles tc t (u8 7) = [] := rfl
      simp [contentTy, List.findSome?, same, root, empty] at hit

example (hs : List Place) : RowEdit.reachTy tc sample rt hs (.frozen child) ≠ some "Bytes" := by
  intro ty
  obtain ⟨v, root, fit⟩ := sampleFits hs child "Bytes" ty
  have actual : sample.root? (.frozen child) = some (.owned (u8 7)) := by decide +kernel
  have eq : v = u8 7 := Held.owned.inj (Option.some.inj (root.symm.trans actual))
  subst v
  exact absurd fit (by decide +kernel)

private theorem parent : RowEdit.FrozenOccurrence tc sample rt link "Pair" :=
  .head (q := Place.binding act "f") (by decide +kernel)

example : RowEdit.FrozenOccurrence tc sample rt child "u8" :=
  .nested (v := pair) (l := [0]) (e := "Frozen<u8>") parent rfl rfl rfl rfl

private theorem secondBytes : RowEdit.FrozenOccurrence tc sample rt child "Bytes" :=
  .nested (v := pair) (l := [1]) (e := "Frozen<Bytes>") parent rfl rfl rfl rfl

example : LookupFits sample ∧ ¬ FrozenFits tc rt sample := by
  refine ⟨sampleFits, fun fit => ?_⟩
  obtain ⟨v, root, ok⟩ := fit child "Bytes" secondBytes
  have actual : sample.root? (.frozen child) = some (.owned (u8 7)) := by decide +kernel
  have eq := Held.owned.inj (Option.some.inj (root.symm.trans actual))
  subst v
  exact absurd ok (by decide +kernel)

private def reversed : TypeCells String :=
  { tc with fields := fun t => if t == "Pair" then ["Frozen<Bytes>", "Frozen<u8>"] else [] }

#guard RowEdit.reachTy reversed sample rt [Place.binding act "f"] (.frozen child) == some "Bytes"

example : ¬ FrozenFits reversed rt sample := by
  intro fit
  have first : RowEdit.FrozenOccurrence reversed sample rt child "Bytes" :=
    .nested (x := link) (t := "Pair") (v := pair) (l := [0]) (e := "Frozen<Bytes>")
      (.head (q := Place.binding act "f") rfl) rfl rfl rfl rfl
  obtain ⟨v, root, ok⟩ := fit child "Bytes" first
  have actual : sample.root? (.frozen child) = some (.owned (u8 7)) := by decide +kernel
  have eq := Held.owned.inj (Option.some.inj (root.symm.trans actual))
  subst v
  exact absurd ok (by decide +kernel)

private def twoArrays : TypeCells String :=
  { tc with fields := fun t => if t == "Pair" then ["Frozen<Bytes>", "Frozen<Bytes>"] else [] }

private def bytes := OwnFixture.storage 1 1 0 [some (u8 7)]

private def sharedChild : Store :=
  { sample with roots := [(.binding act "f", .owned (.handle link)),
    (.frozen link, .owned pair), (.frozen child, .owned bytes)] }

private theorem sharedFits : FrozenFits twoArrays rt sharedChild :=
  HandleTypes.fits_of_closed (claims := [(link, "Pair"), (child, "Bytes")]) (by decide +kernel)

-- A value may fit two distinct record or storage types. This local
-- store tests what occurrence fit alone implies, without creation facts.
private def sameLayout : TypeCells String :=
  { tc with
    fields := fun t => if t == "Pair" then ["Frozen<Bytes>", "Frozen<Buffer>"] else []
    elem := fun t => if t == "Buffer" then some "u8" else tc.elem t
    handle := fun t => t == "Frozen<Buffer>" || tc.handle t
    object := fun t => if t == "Frozen<Buffer>" then some (.frozen, "Buffer") else tc.object t }

example : FrozenFits sameLayout rt sharedChild ∧
    ¬ ∃ types : Root → Option String, ∀ t,
      RowEdit.FrozenOccurrence sameLayout sharedChild rt child t → types (.frozen child) = some t := by
  refine ⟨HandleTypes.fits_of_closed
    (claims := [(link, "Pair"), (child, "Bytes"), (child, "Buffer")]) (by decide +kernel), ?_⟩
  rintro ⟨types, all⟩
  have top : RowEdit.FrozenOccurrence sameLayout sharedChild rt link "Pair" :=
    .head (q := Place.binding act "f") rfl
  have left := all "Bytes" (.nested (v := pair) (l := [0]) (e := "Frozen<Bytes>") top rfl rfl rfl rfl)
  have right := all "Buffer" (.nested (v := pair) (l := [1]) (e := "Frozen<Buffer>") top rfl rfl rfl rfl)
  exact absurd (Option.some.inj (left.symm.trans right)) (by decide +kernel)

-- Two arguments naming the whole child cannot use the descriptor
-- alternative. Even when both layouts fit, the declaration fixes one type.
private def callTypes := HandleTypes.withFrozen rt [(child, .frozen, "Bytes"), (link, .frozen, "Pair")]

#guard RowEdit.selectionPlaced sameLayout sharedChild callTypes "Bytes" (.one (byte child))
#guard !RowEdit.selectionPlaced sameLayout sharedChild callTypes "Buffer" (.one (byte child))
#guard !RowEdit.selectionPlaced sameLayout sharedChild rt "Bytes" (.one (byte child))
#guard RowEdit.selectionTyped sameLayout sharedChild callTypes "Pair" (.one (byte link))
#guard RowEdit.selectionTyped sameLayout sharedChild callTypes "Frozen<Pair>" (.one (Place.binding act "f"))
#guard HandleTypes.withFrozen rt [(child, .shared, "Bytes")] (.frozen child) == none

example (types : Root → Option String) :
    ¬ (RowEdit.selectionPlaced sameLayout sharedChild types "Bytes" (.one (byte child)) = true ∧
       RowEdit.selectionPlaced sameLayout sharedChild types "Buffer" (.one (byte child)) = true) := by
  have whole (t : String) : RowEdit.selectionPlaced sameLayout sharedChild types t (.one (byte child)) = true →
      types (.frozen child) = some t := by
    intro placed
    rcases Bool.or_eq_true_iff.mp placed with data | word
    · have address := eq_of_beq (show (RowEdit.addressTy sameLayout sharedChild types (byte child) == some t) = true from data)
      have same : RowEdit.addressTy sameLayout sharedChild types (byte child) = types (byte child).root := by
        unfold RowEdit.addressTy
        cases types (byte child).root <;> rfl
      exact same.symm.trans address
    · have pos : RowEdit.wordPos sameLayout sharedChild types (byte child) = true :=
        (Bool.and_eq_true_iff.mp word).2
      change false = true at pos
      cases pos
  rintro ⟨left, right⟩
  exact absurd (Option.some.inj ((whole _ left).symm.trans (whole _ right))) (by decide +kernel)

-- Use the second occurrence even though the first also finds the child.
example : ∃ v, sharedChild.root? (.frozen child) = some (.owned v) ∧ fitsTy twoArrays "Bytes" v = true :=
  sharedFits child "Bytes" (.nested (x := link) (t := "Pair") (v := pair) (l := [1])
    (e := "Frozen<Bytes>") (.head (q := Place.binding act "f") rfl) rfl rfl rfl rfl)

example : ∃ p v, Sel.one (byte child) = .one p ∧
    EntriesTyped.SupportedRoute twoArrays sharedChild rt p "Bytes" ∧
    sharedChild.get? p = some (.owned v) ∧ fitsTy twoArrays "Bytes" v = true := by
  have parentRoute : EntriesTyped.SupportedRoute twoArrays sharedChild rt (byte link) "Pair" :=
    ⟨"Pair", .inr ⟨link, rfl, .head (q := Place.binding act "f") rfl⟩, rfl⟩
  have atSecond : EntriesTyped.SupportedRoute twoArrays sharedChild rt second "Frozen<Bytes>" :=
    parentRoute.extend (l := [1]) rfl
  exact atSecond.content (val := fun _ => 0) sharedFits rfl rfl

-- The formation type must reach the base even when no element is selected.
private def childRange (es : List Place) : Sel := .elems (byte child).run es

example : EntriesTyped.SupportedPosition twoArrays sharedChild rt "Bytes" (childRange []) :=
  .of_placed (hs := [Place.binding act "f"]) (by decide +kernel)

example : EntriesTyped.SupportedPosition twoArrays sharedChild rt "Bytes"
    (childRange [(byte child).below (Layout.slotPath 0)]) :=
  .of_placed (hs := [Place.binding act "f"]) (by decide +kernel)

private def capturedRange (es : List Place) : Store :=
  sharedChild.setRoot (.binding act "r")
    (some ((childRange es).capture [Place.binding act "f"]))

-- The same outer address supplies the nested base after recording the
-- range. An empty range still needs the route through both objects.
private theorem capturedBinding (es : List Place)
    (placed : RowEdit.selectionPlaced twoArrays sharedChild
      (RowEdit.reachTy twoArrays sharedChild rt [Place.binding act "f"]) "Bytes" (childRange es) = true)
    (shape : (childRange es).wellFormed = true) :
    EntriesTyped.FrozenBinding twoArrays (capturedRange es) rt act "r" "Bytes" := by
  obtain ⟨q, mem, k, t, head, replay⟩ := RowFormedStep.replay_position
    (o := child) sharedFits placed rfl
  obtain rfl := List.mem_singleton.mp mem
  refine EntriesTyped.FrozenBinding.of_selection
    (h := (childRange es).capture [Place.binding act "f"]) rfl rfl shape ?_
  intro _
  have current := RowEdit.handleHead_root (tc := twoArrays) (s := sharedChild) (u := capturedRange es)
    (rt := rt) (rt' := rt) (q := Place.binding act "f") rfl rfl
  have prior : EntriesTyped.PositionAt twoArrays sharedChild rt (Place.binding act "f") k t
      "Bytes" (childRange es) := ⟨head, replay⟩
  have recorded := prior.moved (u := capturedRange es) (.of_roots rfl) rfl (current.trans head)
  exact recorded.current

example : EntriesTyped.FrozenBinding twoArrays (capturedRange []) rt act "r" "Bytes" :=
  capturedBinding [] (by decide +kernel) (by decide +kernel)

example : EntriesTyped.FrozenBinding twoArrays
    (capturedRange [(byte child).below (Layout.slotPath 0)]) rt act "r" "Bytes" :=
  capturedBinding _ (by decide +kernel) (by decide +kernel)

#guard !RowEdit.selectionPlaced twoArrays sharedChild
  (RowEdit.reachTy twoArrays sharedChild rt []) "Bytes" (childRange [])

private def indexed : RPlace String :=
  ⟨.binding "f", [.content, .field 1, .content, .index "Bytes" 0]⟩

example : concretize twoArrays (fun _ => 0) sharedChild act indexed =
    some (.one ((byte child).below (Layout.slotPath 0))) := by rfl
#guard sharedChild.get? ((byte child).below (Layout.slotPath 0)) == some (.owned (u8 7))

private def distinctChildren : Store :=
  { sample with roots := [(.binding act "f", .owned (.handle link)),
    (.frozen link, .owned (.agg false 0 (.full (.handle child) (.full (.handle other) .nil)))),
    (.frozen child, .owned (u8 7)), (.frozen other, .owned bytes)] }

example : FrozenFits tc rt distinctChildren :=
  HandleTypes.fits_of_closed (claims := [(link, "Pair"), (child, "u8"), (other, "Bytes")])
    (by decide +kernel)

example : concretize tc (fun _ => 0) distinctChildren act indexed =
    some (.one ((byte other).below (Layout.slotPath 0))) := by rfl

end NestedTypes

-- Each explicit crossing reads its own prefix. A shortened cursor does
-- not reread the handle hidden by its target.
#guard (Loc.path (via "f")).handleReads ==
  [.path (wholeOf "f"), .path ((via "f").take 2)]
#guard cursor.handleReads.isEmpty
#guard (cursor.extend [.field 0, .content]).handleReads == [cursor.extend [.field 0]]
#guard (Loc.cover (via "f") (0, "r") [.content] { content := true }).handleReads ==
  [.path (wholeOf "f"), .path ((via "f").take 2), .cover (via "f") (0, "r") [] { content := true }]

private def replaceLink (name : String) := store.setRoot (.binding act name) (some (.owned (.handle other)))

#guard store.keepsHandle (replaceLink "g") (.binding act "f")
#guard !store.keepsHandle (replaceLink "f") (.binding act "f")
#guard !store.keepsHandle (store.setRoot (.binding act "f") none) (.binding act "f")

/-- The hidden chain uses the recorded handle at f and the intermediate
link. Replacing g, another handle of that link, keeps this chain. -/
theorem sibling_chain : EnteredO (replaceLink "g") (some (.one (.binding act "f"))) (byte child) := by
  apply CallProof.chain_entered (s := store)
  refine ⟨.binding act "f", List.mem_cons_self, .binding act "f", link, [link], child,
    ov_covers_refl _, rfl, rfl, rfl, ?_, ?_⟩
  · exact .past (x := link) ⟨.handle link, rfl, List.mem_cons_self⟩
      (.last ⟨.agg false 0 (.full (.handle child) .nil), rfl, List.mem_cons_self⟩)
  · intro z hz
    rw [List.mem_singleton.mp hz]
    rfl

#guard judge cells (fun _ => false) (via "f") (via "g") == .disjoint
#guard [via "f", via "g"].all fun p =>
  (concretize cells Sym.own store act p).any fun z => z.places == [byte child]
#guard (byte child).overlaps (byte child)
#guard Query.holds cells Sym.own store act (.apart (via "f") (via "g"))
#guard !(Query.holds cells Sym.own store act (.apart (wholeOf "f") (wholeOf "f")))

#guard formedSelectors cells ctx.body Sym.own store act (via "f") == [Place.binding act "f"]
#guard RowEdit.reachTy cells store declared [Place.binding act "f"] (.frozen child) == some "u8"
#guard sourceTyped ctx Sym.own store store declared act [] (fun _ => none) (via "f") "u8"
#guard !(sourceTyped ctx Sym.own store store declared act [] (fun _ => none) (via "f") "u64")
#guard (stepTy cells "Shared<u8>" .content).isNone && (stepTy cells "ByteLink" .content).isNone
#guard (RowEdit.reachTy cells store declared [] (.frozen child)).isNone

private def readAt (l : Loc String) (o : ObjId) : Bool :=
  let a : Access := { kind := .read, place := byte o }
  let sa : SAccess String := ⟨.read, [l], false, some (via "f"), none⟩
  accessMatches cells Sym.own store store act [] a sa &&
    accessesHeld ctx Sym.own store (fun _ => some store) (fun _ => declared) act
      [.access a (store.get? a.place)] [sa]

-- Equal bytes in a different object cannot witness the read, even under a cover.
#guard [Loc.path (via "f"), cursor].all fun l => readAt l child && !readAt l other
#guard [Loc.path (via "f"), cursor].all fun l =>
  let r : Holder String := { name := "r", targets := [l] }
  r.endedBy ctx (.write (bindingLoc "f")) && r.endedBy ctx (.consume (bindingLoc "f")) &&
    !r.endedBy ctx (.write (bindingLoc "g"))

#guard (consumeRejection ctx (via "f")).map (·.rule) == some "SHARE-1"
#guard writesFrozen [] {} (.assign (via "f") (.leaf (.lit (u8 0))))
#guard !(writesFrozen [] {} (.read (via "f")))

/-! ## The handle captured at a loop head

The two slots of a window hold handles of one frozen object. The reference
was formed through slot zero. Selecting the right byte and checking the
layout alone cannot distinguish the two header valuations. -/

private def aliases : TypeCells String :=
  { cells with
    elem := fun t => if t == "Links" then some "Frozen<u8>" else none
    primitive := fun t => t == "u8" || t == "u64" }

private def slotBody : Body String :=
  { locals := [("a", "Links", .own), ("r", "u8", .ref)] }

private def firstSlot := (Place.binding act "a").below (Layout.slotPath 0)

private def sharedSlots : Store :=
  { acts := [act]
    roots := [(.binding act "a", .owned (OwnFixture.storage 2 2 0
      [some (.handle child), some (.handle child)])),
      (.binding act "r", .ref (byte child) [firstSlot]), (.frozen child, .owned (u8 7))] }

-- Two parameters refer to the same window. The descriptor read to
-- find its first handle is below the window, even though the final byte
-- is outside it. Compare the paths again at the handle.
private def ringCells : TypeCells String :=
  { aliases with subscript := fun _ => ⟨true, true, fun h c i => if c == 0 then 0 else (h + i) % c⟩ }

private def window := Place.binding act "a"
private def readerAct : ActId := ([], 1)
private def launchStore : Store :=
  ["p", "q"].foldl (fun s name =>
    s.setRoot (.binding readerAct (entryName name)) (some (.ref window [])))
    { sharedSlots with acts := [readerAct, act] }
private def selectedByte : RPlace String := ⟨.refParam "p", [.index "Links" 0, .content]⟩
private def wholeWindow : RPlace String := ⟨.refParam "q", []⟩
private def windowHead := window.below [Layout.head]

#guard heldWellFormed launchStore readerAct
#guard [selectedByte, wholeWindow].all fun p => p.heldAt ringCells Sym.own launchStore readerAct
#guard (concretize ringCells Sym.own launchStore readerAct selectedByte).any fun z => z.places == [byte child]
#guard (concretize ringCells Sym.own launchStore readerAct wholeWindow).any fun z => z.places == [window]
#guard ((Loc.path selectedByte).positionReads ringCells).any fun l =>
  (l.select ringCells Sym.own launchStore readerAct (fun _ => none)).any fun z => z.places == [windowHead]
#guard Query.holds ringCells Sym.own launchStore readerAct (.apart selectedByte wholeWindow)
#guard judge ringCells (fun q => q.holds ringCells Sym.own launchStore readerAct) selectedByte wholeWindow == .disjoint
#guard !windowHead.covers window && windowHead.overlaps window
#guard !(Query.holds ringCells Sym.own launchStore readerAct (.apart (selectedByte.take 1) wholeWindow))

-- Bare parameters can both select the frozen byte. A write flag in a
-- symbolic effect does not by itself supply write permission.
private def frozenArgs : Store :=
  [("p", firstSlot), ("q", window.below (Layout.slotPath 1))].foldl (fun s arg =>
    s.setRoot (.binding readerAct (entryName arg.1)) (some (.ref (byte child) [arg.2])))
    { sharedSlots with acts := [readerAct, act] }

private def bare (x : String) : RPlace String := ⟨.refParam x, []⟩

#guard heldWellFormed frozenArgs readerAct
#guard [bare "p", bare "q"].all fun p =>
  p.heldAt ringCells Sym.own frozenArgs readerAct &&
    (concretize ringCells Sym.own frozenArgs readerAct p).any fun z => z.places == [byte child]
#guard Query.holds ringCells Sym.own frozenArgs readerAct (.apart (bare "p") (bare "q"))
#guard (byte child).overlaps (byte child) && !(Access.admitted { kind := .write, place := byte child } [])

private def atHead : RPlace String :=
  RPlace.atHeader 1 "r" ⟨.binding "a", [.index "Links" 0, .content]⟩

private def rebound : Holder String := { name := "r", targets := [.path atHead] }

private def slotTypes : Root → Option String
  | .binding _ "a" => some "Links"
  | _ => none

#guard [0, 1].all fun i =>
  holderSelected aliases (fun _ => i) sharedSlots act rebound &&
    holderLocated aliases (fun _ => i) sharedSlots slotTypes act rebound

#guard formedSelectors aliases slotBody (fun _ => 0) sharedSlots act atHead == [firstSlot]
#guard formedSelectors aliases slotBody (fun _ => 1) sharedSlots act atHead ==
  [(Place.binding act "a").below (Layout.slotPath 1)]


private def secondSlot := (Place.binding act "a").below (Layout.slotPath 1)
private def slot (i : Sym) : Loc String := .path ⟨.binding "a", [.index "Links" i]⟩
private def indexed : Holder String :=
  { name := "r", targets := [.path ⟨.binding "a", [.index "Links" 0, .content]⟩] }
private def slotCtx : Ctx String :=
  { ctx with tc := aliases, body := slotBody, pr := fun _ q => q == .ne 0 1 }

-- Replacing the other slot preserves the recorded dependency. Static
-- separation also needs the inequality, lost at an opaque loop index.
#guard (Held.ref (byte child) [firstSlot]).endedBy (.write firstSlot)
#guard !(Held.ref (byte child) [firstSlot]).endedBy (.write secondSlot)
#guard indexed.endedBy slotCtx (.write (slot 0))
#guard !indexed.endedBy slotCtx (.write (slot 1))
#guard rebound.endedBy slotCtx (.write (slot 1))
#guard ({ rebound with targets := [.cover (wholeOf "a") (1, "r") [] { content := true }] }).endedBy
  slotCtx (.write (slot 1))

private def arrives (s : Store) (g : Holder String) (v : Valuation) :=
  HeaderLayouts aliases slotBody ["r"] { holders := [g] } v s slotTypes act

example : ¬ arrives sharedSlots rebound (fun _ => 1) := by
  intro h
  have hit := (h rebound (by simp) rfl (by simp [rebound])).2.1 (by decide +kernel) ⟨fun _ => 0, by decide +kernel⟩
  change holderWithHandle aliases slotBody (fun _ => 1) sharedSlots slotTypes act rebound = true at hit
  exact absurd hit (by decide +kernel)

private theorem arrives_of_joint {s : Store} {v : Valuation} {p : Place}
    (stored : s.root? (.binding act "r") = some (.ref (byte child) [p]))
    (handle : (Loc.path (atHead.take 1)).standsAt aliases slotBody v s slotTypes act p = true)
    (located : holderLocated aliases v s slotTypes act rebound = true)
    (joint : holderWithHandle aliases slotBody v s slotTypes act rebound = true) :
    arrives s rebound v := by
  intro x hx _ _
  obtain rfl : x = rebound := List.mem_singleton.mp hx
  refine ⟨fun _ _ => located, fun _ _ => joint, ?_⟩
  intro held here q mem _ _
  have eq : held = .ref (byte child) [p] := Option.some.inj (here.symm.trans stored)
  subst held
  obtain rfl : q = p := List.mem_singleton.mp mem
  exact .inr ⟨.path (atHead.take 1), by decide +kernel, v, KeyVals.refl _, handle⟩

example : arrives sharedSlots rebound (fun _ => 0) :=
  arrives_of_joint (p := firstSlot) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def retained : Holder String :=
  { rebound with targets := [.cover atHead (1, "r") [] { content := true }] }
private def hidden : Holder String :=
  { rebound with targets := [.cover (wholeOf "a") (1, "r") [] { content := true }] }
private def reboundStore := sharedSlots.setRoot (.binding act "r") (some (.ref (byte child) [secondSlot]))

example : arrives reboundStore rebound (fun _ => 1) :=
  arrives_of_joint (p := secondSlot) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#guard [rebound, retained].all fun g =>
  holderWithHandle aliases slotBody (fun _ => 0) sharedSlots slotTypes act g &&
    !holderWithHandle aliases slotBody (fun _ => 1) sharedSlots slotTypes act g &&
    holderWithHandle aliases slotBody (fun _ => 1) reboundStore slotTypes act g
#guard holderWithHandle aliases slotBody (fun _ => 1) sharedSlots slotTypes act hidden

-- The key-set identity is independent of the frame's value at that
-- symbol. The handle and the key set still have to agree on it.
private def keyCells : TypeCells String :=
  { aliases with
    elem := fun t => if t == "Links" then some "Frozen<KeySet>" else none
    handle := (· == "Frozen<KeySet>")
    object := fun t => if t == "Frozen<KeySet>" then some (.frozen, "KeySet") else none }

private def keyStore :=
  sharedSlots.setRoot (.frozen child) (some (.owned (Prelude.KeySet.mk 1 9 [[97]]).owned))

-- The key has its own frozen root even when the map is ordinary.
private def missingKey := keyStore.setRoot (.frozen child) none

#guard [keyStore, missingKey].all fun s =>
  RowEdit.reachTy keyCells s slotTypes [firstSlot] (.frozen child) == some "KeySet"

example : ¬ FrozenFits keyCells slotTypes missingKey := by
  intro fit
  obtain ⟨_, present, _⟩ := fit.of_reachTy [firstSlot] child "KeySet" (by decide +kernel)
  have missing : missingKey.root? (.frozen child) = none := by decide +kernel
  rw [missing] at present
  cases present

private def keyLoc : Loc String :=
  .path (RPlace.atHeader 1 "$keysr" ⟨.binding "a", [.index "Links" 0, .content]⟩)

private def keyHit (v : Valuation) (p : Place) :=
  keyLoc.selectsFrozenKey keyCells v keyStore slotTypes act (fun _ => none) [p, byte child] (byte child)

#guard keyHit (fun _ => 0) firstSlot
#guard !keyHit (fun _ => 1) firstSlot
#guard !keyHit (fun _ => 0) secondSlot
#guard keyHit (fun _ => 1) secondSlot

example : FrozenKeyAt keyCells (fun _ => 1) keyStore slotTypes act (fun _ => none)
    [firstSlot, byte child] (byte child) keyLoc := by
  refine ⟨fun i => if i.keyed then 0 else 1, ?_, by decide +kernel⟩
  intro i hi
  simp [hi]

/-! ## Successful cuts of rows that stop

The first row invents an object. The others move the existing handle, with
the destination either keeping its type or naming a different content type.
All three stop *after* writing the destination. -/

private def cutFrame : Frame Pt := { point := (0, 0), act, origin := [] }
private def cutStrand : Strand Pt := { id := [], frames := [cutFrame] }

private def stopped (moveHandle : Bool) (destTy : String) : OwnFixture.Lowered :=
  { prog := [{ locals := [("src", "Frozen<u8>", .own), ("dst", destTy, .own)] }]
    patch := [((0, 0), fun _ =>
      let write : Held → Row Pt := fun h => Row.write (v act "dst") h (.outside "after write")
      if moveHandle then .consume (v act "src") write else write (.owned (.handle other)))] }

private def cutMachine (L : OwnFixture.Lowered) : Machine Pt :=
  { Machine.start L with
    strands := [cutStrand]
    store := { acts := [act], roots := [(.binding act "src", .owned (.handle child)), (.frozen child, .owned (u8 7))] } }

private def checkedStop (L : OwnFixture.Lowered) (n : Nat) (o : ObjId) (t : String) : Bool :=
  let m := cutMachine L
  let row := L.rowAt cutFrame.point act
  match execRow cutStrand.reach row m.store [], rowStoreBefore L m cutStrand cutFrame n with
  | .stuck "after write", some u =>
    let rt := stackRootTy L.prog { node := some } cutStrand.frames u
    RowEdit.handleHead cells u rt (v act "dst") == some (o, t) &&
      (rowStoreBefore L m cutStrand cutFrame (n + 1)).isNone &&
      (if o == other then (u.root? (.frozen o)).isNone else (u.get? (v act "src")).isNone)
  | _, _ => false

private def rejectsOrigin (L : OwnFixture.Lowered) : Bool :=
  let m := cutMachine L
  let result := execRow cutStrand.reach (L.rowAt cutFrame.point act) m.store []
  (OwnFixture.premiseFindings cells {} L [] m cutStrand cutFrame "cut" result).contains ("PrefixHandleOrigins", "cut")

#guard checkedStop (stopped false "Frozen<u8>") 1 other "u8"
#guard checkedStop (stopped true "Frozen<u8>") 2 child "u8"
#guard checkedStop (stopped true "Frozen<ByteLink>") 2 child "ByteLink"
#guard !rejectsOrigin (stopped true "Frozen<u8>")
#guard rejectsOrigin (stopped false "Frozen<u8>")
#guard rejectsOrigin (stopped true "Frozen<ByteLink>")

/-! ## Resolving one operand

An attempted read must identify the handle's address even if the binding
is empty. Only a successful lookup supplies a result to compare. These
local stores need not satisfy the invariant of a reachable machine. -/

private def innerByte : RPlace String := ⟨.binding "f", [.content]⟩
private def readNode : Node String := { evs := [.read innerByte] }
private def reader (ty : String) : Body String :=
  { locals := [("f", ty, .own), ("g", "Frozen<u8>", .own)], nodes := [readNode] }

private def readOp (p : Place) : Access := { kind := .read, place := p }
private def readStore (val : Option Held) : Store :=
  Store.setRoot { acts := [act], roots := [(.frozen child, .owned (u8 7)),
    (.frozen other, .owned (u8 7))] } (.binding act "f") val

private def readCode (ty x : String) (next : Row Pt) : OwnFixture.Lowered :=
  { prog := [reader ty], patch := [((0, 0), fun _ => .read (v act x) fun _ => next)] }

private def checkRead (L : OwnFixture.Lowered) (s : Store) (ty : String) :=
  let m := { cutMachine L with store := s }
  attemptRealizes { ctx with body := reader ty } L.prog { node := some } cutStrand.reach
    cutStrand.frames Sym.own s act (rowStoreBefore L m cutStrand cutFrame) {} readNode

private def initialRead (ty x : String) (s : Store) : Bool :=
  let L := readCode ty x (.outside whyResults)
  checkRead L s ty (L.rowAt cutFrame.point act) s []

private def throughStop (s : Store) (next : Row Pt) : Bool :=
  let L := readCode "Frozen<u8>" "f" next
  (L.rowAt cutFrame.point act).attemptsAll cutStrand.reach (checkRead L s "Frozen<u8>") s []

#guard stuckOwner whyResults == some .calls
#guard
  let L := readCode "Frozen<u8>" "f" (.outside whyResults)
  let s := readStore none
  let m := { cutMachine L with store := s }
  let a := readOp (v act "f")
  let rt := stackRootTy L.prog { node := some } cutStrand.frames s
  RowEdit.addressTy cells s rt a.place == some "Frozen<u8>" &&
    s.placeExists a.place && a.admitted [] && (s.get? a.place).isNone && !a.defined s [] &&
    (rowStoreBefore L m cutStrand cutFrame 0).isSome && (rowStoreBefore L m cutStrand cutFrame 1).isNone &&
    match execRow cutStrand.reach (L.rowAt cutFrame.point act) s [] with
    | .stuck why => stuckOwner why == some .ownership
    | _ => false
-- Even a singleton run containing this same address is not a handle.
#guard
  let L := readCode "Frozen<u8>" "f" (.outside whyResults)
  let s := readStore none
  let rt := stackRootTy L.prog { node := some } cutStrand.frames s
  let q := v act "f"
  let check := handleAddress { ctx with body := reader "Frozen<u8>" } s rt (innerByte.take 0)
  check (.one q) q && !check (.elems q.run [q]) q && !check (.one (v act "g")) q
#guard initialRead "Frozen<u8>" "f" (readStore none)
#guard !initialRead "Frozen<u8>" "g" (readStore none)
#guard !initialRead "Shared<u8>" "f" (readStore none)

private def stoppedRead (h : Held) : Bool :=
  let L := readCode "Frozen<u8>" "f" (.outside whyResults)
  let s := readStore (some h)
  let m := { cutMachine L with store := s }
  let a := readOp (v act "f")
  let before := rowStoreBefore L m cutStrand cutFrame
  a.defined s [] && (before 1).isSome && foundAt before [a] 0 == some h &&
    match execRow cutStrand.reach (L.rowAt cutFrame.point act) s [] with
    | .stuck why => why == whyResults
    | _ => false

#guard [Held.owned (.handle child), .owned (u8 7)].all stoppedRead
#guard [Held.owned (.handle child), .owned (u8 7)].all fun h =>
  initialRead "Frozen<u8>" "f" (readStore (some h))
#guard throughStop (readStore (some (.owned (.handle child)))) (.outside whyResults)
#guard !throughStop (readStore (some (.owned (u8 7)))) (.outside whyResults)

private def dependentRead (o : ObjId) :=
  throughStop (readStore (some (.owned (.handle child)))) (.read (byte o) fun _ => .outside whyResults)

#guard dependentRead child
#guard !dependentRead other

private def ordered (frame : ActId) (c : Ctx String) (st : AState String) (s : Store) (p : RPlace String)
    (ps : List Place) : Bool :=
  accessesMatch cells Sym.own s (fun _ => some s) frame [] (ps.map readOp)
    (nodeAccesses oneRead c st [.read p])

#guard ordered act ctx {} store (via "f") [v act "f", (byte link).below [0], byte child]
#guard !ordered act ctx {} store (via "f") [byte child]
#guard !ordered act ctx {} store (via "f") [v act "g", (byte link).below [0], byte child]

-- A plain binding cannot name the frozen byte. A captured reference
-- names it directly and reads only the reference binding on the way.
#guard !ordered act ctx {} store (wholeOf "f") [byte child]
private def capturedRead :=
  let s := store.setRoot (.binding act "r") (some (.ref (byte child) [v act "f"]))
  let st : AState String := { holders := [{ name := "r", targets := [.path (via "f")] }] }
  ordered act ctx st s ⟨.binding "r", [.deref]⟩

#guard capturedRead [v act "r", byte child]
#guard !capturedRead [v act "r", v act "f", (byte link).below [0], byte child]

private def formalCtx : Ctx String :=
  { ctx with body := { params := [("p", "Frozen<u8>", .ref)] } }
private def formalState : AState String :=
  { holders := [{ name := "p", targets := [.path ⟨.refParam "p", []⟩] }] }
private def formalStore : Store :=
  let s := (readStore (some (.owned (.handle child)))).setRoot (.binding act "g") (some (.owned (.handle child)))
  let h := Held.ref (v act "f") []
  let frames := { s with acts := [readerAct, act] }
  (frames.setRoot (.binding readerAct (entryName "p")) (some h)).setRoot (.binding readerAct "p") (some h)

#guard heldWellFormed formalStore readerAct
private def formalRead := ordered readerAct formalCtx formalState formalStore ⟨.binding "p", [.deref, .content]⟩

#guard formalRead [v readerAct "p", v act "f", byte child]
#guard !formalRead [v readerAct "p", byte child]
#guard !formalRead [v readerAct "p", v act "g", byte child]
#guard !formalRead [v readerAct "p", v act "f", v act "f", byte child]
#guard !formalRead [v readerAct "p", byte child, v act "f"]

-- Neither input to this comparison is computed from the other.
private def association (result target : ObjId) : Bool :=
  crossingResult { ctx with body := reader "Frozen<u8>" } innerByte 0
    (some (.owned (.handle result))) (some (.one (byte target)))

#guard association child child
#guard association other other
#guard !association child other
#guard !association other child
#guard crossingResult ctx (via "f") 0 (some (.owned (.handle link))) (some (.one (byte link)))
#guard !crossingResult ctx (via "f") 0 (some (.owned (.handle link))) (some (.one (byte child)))
#guard crossingResult ctx (via "f") 2 (some (.owned (.handle child))) (some (.one (byte child)))
#guard crossingResult ctx (via "f") 0 (some (.owned (.handle link))) none
#guard !crossingResult ctx (via "f") 0 (some (.owned (u8 7))) none

private def guardAttempt (h : Held) (next : Test) : Bool :=
  let s := readStore (some h)
  let node : Node String := { evs := [.atomicBegin "state" (wholeOf "shared") { guard := [innerByte] }] }
  let b := { reader "Frozen<u8>" with nodes := [node], locals :=
    [("f", "Frozen<u8>", .own), ("shared", "Shared<u8>", .own)] }
  let check := guardRealizes { ctx with body := b } [b] { node := some }
    cutStrand.frames Sym.own s act {} node
  Test.attemptsAll [] check (.read (v act "f") fun _ => next) s []

#guard guardAttempt (.owned (.handle child)) (.result true)
#guard !guardAttempt (.owned (u8 7)) (.result true)
#guard guardAttempt (.owned (.handle child)) (.read (byte child) fun _ => .result true)
#guard !guardAttempt (.owned (.handle child)) (.read (byte other) fun _ => .result true)

/-! The same member calls the creator in both schedules. Only the
environment changes. The incompatible value is a local machine probe. -/
namespace MemberCreation

private def env (taken : Bool) : Env := { overlap := fun _ _ => taken }
private def sid (taken : Bool) : StrandId := if taken then [0] else []
private def creator : ActId := ([0], 1)
private def number : ObjId := ([0], 0)
private def dest := v creator "f"
private def bad : Owned := .int 64 false 7

private def make (x : Owned) (a : ActId) : Control Pt :=
  .create .frozen (releaseWalk cells "u8") x (v a "f") (3, 1)

private def script (x : Owned) : Script := ⟨[
  [fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
   fun _ => .finish (.ret [statusOwned 0])],
  [fun _ => .finish (.call (3, 0) [] [] (1, 1)), fun _ => .finish (.ret [])],
  [fun _ => .finish (.ret [])],
  [fun a => .finish (make x a),
   fun a => .finish (.scopeExit ["f"] [(v a "f", releaseWalk cells "Frozen<u8>")] (3, 2)),
   fun _ => .finish (.ret [])]]⟩

private def launched (x : Owned) (b : Bool) : Machine Pt :=
  (stepAt (script x) (env b) (Machine.start (script x)) (.strand [])).get (by cases b <;> rfl)

private def called (x : Owned) (b : Bool) : Machine Pt :=
  (stepAt (script x) (env b) (launched x b) (.strand (sid b))).get (by cases b <;> rfl)

private def installed (x : Owned) (b : Bool) : Machine Pt :=
  (stepAt (script x) (env b) (called x b) (.strand (sid b))).get (by cases b <;> rfl)

private def current (x : Owned) (b : Bool) : Strand Pt :=
  ((called x b).strand? (sid b)).get (by cases b <;> rfl)

private def frame : Frame Pt := { point := (3, 0), act := creator, origin := [0] }

example (x : Owned) (b : Bool) : OrderedAt (script x) (env b) (Machine.start (script x)) :=
  ⟨.refl _, by intro a h; cases h⟩

example (x : Owned) (b : Bool) : (launched x b).members =
    [([0], ⟨[], 0, 0, b⟩), ([1], ⟨[], 0, 1, b⟩)] := by cases b <;> rfl

private theorem running (x : Owned) (b : Bool) :
    RunningFrame (script x) (env b) (called x b) (sid b) (current x b) frame := by
  refine ⟨.step _ (launched x b) _ (.strand []) ?_
    (.step _ (called x b) _ (.strand (sid b)) ?_ (.refl _)), ?_, ?_, ?_, ?_, ?_⟩
  all_goals cases b <;> first | rfl | exact ⟨_, rfl⟩

private theorem orderedCall (x : Owned) : OrderedFrame (script x) (env false) (called x false) [] (current x false) frame := by
  refine ⟨running x false, ?_⟩
  intro a h
  change a ∈ [([0], ⟨[], 0, 0, false⟩), ([1], ⟨[], 0, 1, false⟩)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

private theorem takenCall (x : Owned) : ¬ NoneTaken (called x true) := by
  intro ordered
  have h := ordered ([0], ⟨[], 0, 0, true⟩) (.head _)
  cases h

example (x : Owned) (b : Bool) :
    execRow (current x b).reach (Code.rowAt (script x) frame.point frame.act) (called x b).store [] =
      .ok (called x b).store [] (make x creator) := by rfl

example (x : Owned) (b : Bool) :
    stepAt (script x) (env b) (called x b) (.strand (sid b)) = some (installed x b) := by
  cases b <;> rfl

private theorem cut (x : Owned) (b : Bool) (n : Nat) :
    rowStoreBefore (script x) (called x b) (current x b) frame n = some (called x b).store := by
  cases n <;> rfl

example (x : Owned) (b : Bool) (n : Nat) (s : Store) (rt : Store → Root → Option String)
    (q : Place) (o : ObjId) (t : String)
    (atCut : rowStoreBefore (script x) (called x b) (current x b) frame n = some s)
    (head : RowEdit.handleHead cells s (rt s) q = some (o, t)) :
    ∃ p, RowEdit.handleHead cells (called x b).store (rt (called x b).store) p = some (o, t) := by
  rw [cut] at atCut
  cases atCut
  exact ⟨q, head⟩

private def events : List (Ev String) := [.share "f" (.leaf (.lit (u8 7))) "u8"]

private def body : Body String :=
  { locals := [("f", "Frozen<u8>", .own)]
    nodes := [{ evs := events, succ := [1] }, {}, {}] }

private def prog : OwnProgram String := [{}, {}, {}, body]
private def points : NodeMap Pt String := { node := some }

private def matchesCreation (x : Owned) (b : Bool) :=
  controlMatches { ctx with body := body } 3 prog points Sym.own {} events
    (called x b).store creator (make x creator)

private def afterTypes (x : Owned) (b : Bool) :=
  let m := installed x b
  stackRootTy prog points ((m.strand? (sid b)).map Strand.frames |>.getD []) m.store

private def transition (x : Owned) (b : Bool) : Bool :=
  let m := called x b
  let st := current x b
  let u := installed x b
  m.store.placeExists dest && (m.store.get? dest).isNone && st.reached dest == dest &&
    (m.counts [0]).creations == 0 && (m.obj? number).isNone &&
    (u.counts [0]).creations == 1 && u.obj? number == some { kind := .frozen, handles := 1 } &&
    u.store.root? (.frozen number) == some (.owned x) &&
    u.store.get? dest == some (.owned (.handle number)) &&
    RowEdit.handleHead cells u.store (afterTypes x b) dest == some (number, "u8")

#guard !fitsTy cells "u8" bad
#guard fitsTy cells "u8" (u8 7)
#guard [false, true].all fun b =>
  transition bad b && transition (u8 7) b && !matchesCreation bad b && matchesCreation (u8 7) b

example (b : Bool) : ¬ FrozenFits cells (afterTypes bad b) (installed bad b).store := by
  intro fit
  have head : RowEdit.handleHead cells (installed bad b).store (afterTypes bad b) dest =
      some (number, "u8") := by cases b <;> rfl
  obtain ⟨v, root, ok⟩ := fit number "u8" (.head head)
  have stored : (installed bad b).store.root? (.frozen number) = some (.owned bad) := by
    cases b <;> rfl
  have eq := Held.owned.inj (Option.some.inj (root.symm.trans stored))
  subst v
  exact absurd ok (by decide +kernel)

private def rows (b : Bool) :=
  RowsRealizeAt (script bad) (env b) cells (fun _ _ _ => false) prog points
    (fun _ _ => Sym.own) (called bad b)

-- Both guarded comparisons lose their ordered antecedent at this launch.
example : rows true := by
  constructor
  · intro h
    exact (takenCall bad h).elim
  · intro _ _ _ _ _ h
    exact (takenCall bad h.2).elim

example : CreationsWalkAt (script bad) (env true) cells prog points (called bad true) := by
  intro _ _ _ _ _ _ _ _ _ _ h
  exact (takenCall bad h.2).elim

example : ¬ rows false := by
  intro h
  have ordered := orderedCall bad
  let st := current bad false
  let m := called bad false
  have frames : st.frames = frame :: st.frames.tail := by rfl
  have check := (h.1 ordered.2 [] st frame st.frames.tail ordered.1 frames).2
  rcases check with ⟨fn, j, pt, ok, _⟩ | ⟨below, tail, _, ends⟩
  · change some (3, 0) = some (fn, j) at pt
    cases pt
    have refused : frameRealizes cells Sym.own prog points (fun _ _ _ => false) 3 0 m.store
        (rowStoreBefore (script bad) m st frame) frame st.frames.tail (m.counts frame.origin).started
        (execRow st.reach (Code.rowAt (script bad) frame.point frame.act) m.store []) = false := by
      decide +kernel
    exact Bool.noConfusion (refused.symm.trans ok)
  · change false = true at ends
    cases ends

example (b : Bool) : FrozenFits cells (afterTypes (u8 7) b) (installed (u8 7) b).store := by
  apply HandleTypes.fits_of_closed (claims := [(number, "u8")])
  cases b <;> decide +kernel

private def completed (b : Bool) : Bool :=
  match run (script (u8 7)) (env b) 40 with
  | .ended xs m => xs == [status 0] && m.members.contains ([0], ⟨[], 0, 0, b⟩) &&
      m.members.contains ([1], ⟨[], 0, 1, b⟩)
  | _ => false

#guard completed false
#guard completed true

end MemberCreation

end Probe.FrozenContents
