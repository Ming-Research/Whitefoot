module

public import Whitefoot.ReadyArrivals
public import Whitefoot.Realize
public import Whitefoot.SelectionNames
public import Whitefoot.ViewsAgree

/-!
# What an activation keeps of the paths it was passed [EFF-5, REF-1]

EFF-5 judges the arguments of a call on the paths of the caller's code. The
places the callee's row and contract name are read in the store of the machine
in question, where a window part may have moved since the call. So the call's
verdict is applied to that store: the argument's path, under the caller's
values at the call, still selects there what was passed
(`ArgumentsStillSelectAt`), and the callee's steps go on from it as the steps
the call substituted do (`PathsResolveByStep`, `CoverPositionsKeptAt`).

`CoversApart` is what then holds of an activation: two of its covers at
different reference parameters, one a write, select storage apart in the
present store. `RowApartOn` is what the answer of a node of its function
(`rowApart`) says of it.

Where members of a parallel run overlap, both speak only of the parameters the
function's row names (`ParamKept`). PAR-1 compares the members by the rows of
their calls, so a member may move or end what only another's contract reads.

The caller may have gone on, or ended, since the call. Its references are read
as they were at the call and every other root in the present store
(`Store.recall`).
-/

@[expose] public section


namespace Kernel

variable {T K C P : Type}

/-- Whether a footprint step is an unknown descendant. -/
def FootStep.isBelow : FootStep → Bool
  | .plain s | .position s _ => s.isBelow

/-- Whether no path of a boundary's row or contract names an unknown
descendant, which no source writes [EFF-1]. The reading of a program (#762)
proves it of the boundaries it reads. -/
def Boundary.NamesNoSummary [TypeSys T] [ContractReads K] (b : Boundary T K) : Prop :=
  (∀ e ∈ b.row, e.steps.any RStep.isBelow = false) ∧
    ∀ x ∈ b.contractReads, x.read.steps.any FootStep.isBelow = false

/-! ## Two lists of steps read alike -/

/-- A step with the symbols its positions captured left out: its kind, its
field, payload, part or measure, and its base type. -/
def StepR.shape : StepR T → StepR T
  | .index t _ => .index t 0
  | .key _ => .key 0
  | .keys _ => .keys 0
  | .segment t _ => .segment t 0
  | .range t _ _ => .range t 0 0
  | .page t _ => .page t 0
  | s => s

/-- The steps have one shape, each as the step at its place. -/
def SameShapes (ts us : List (StepR T)) : Prop := ts.map StepR.shape = us.map StepR.shape

/-- Whether a step selects a range of elements or a set of entries. -/
def StepR.many : StepR T → Bool
  | .keys _ | .segment .. | .range .. | .segAll _ | .page .. | .part .. => true
  | _ => false

/-- Both steps subscript, or both take a part by its ends. From a range's
elements neither reads the base type it names (`selStep`). -/
def StepR.bothSlice : StepR T → StepR T → Bool
  | .index .., .index .. | .range .., .range .. => true
  | _, _ => false

/-- The steps have one shape, each as the step at its place, but that a
subscript or a part taken of a range (`many`) may name another base type: a
callee that takes a range names the range's own type [TYPE-8, REF-4], where the path of
its argument goes on from the storage the range was taken of. -/
def SameFrom : Bool → List (StepR T) → List (StepR T) → Prop
  | _, [], [] => True
  | many, a :: ts, b :: us => (a.shape = b.shape ∨ many = true ∧ a.bothSlice b = true) ∧ SameFrom a.many ts us
  | _, _, _ => False

/-- Whether a location ends in a step that selects a range or a set. -/
def Loc.endsMany : Loc T → Bool
  | .path p => p.steps.getLast?.any StepR.many
  | .cover _ _ suffix _ => suffix.getLast?.any StepR.many

/-- Each position of the first steps under the first valuation has the value of
the position at its place in the second steps under the second. -/
def SamePositions (v w : Valuation) (ts us : List (StepR T)) : Prop :=
  ts.map (fun s => s.syms.map v) = us.map (fun s => s.syms.map w)

/-- A resolved place meets its bounds and shapes in a store (`RPlace.heldAt`)
and selects `x` there. -/
def RPlace.Stands [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId) (p : RPlace T)
    (x : Sel) : Prop :=
  p.heldAt tc val st act = true ∧ concretize tc val st act p = some x

/-- Every place a selection holds, and the base of its range, has a root of
which `ok` holds. -/
def Sel.RootsIn (x : Sel) (ok : Root → Prop) : Prop :=
  (∀ p ∈ x.places, ok p.root) ∧ ∀ b ∈ x.base?, ok b.root

/-- Whether a step names a window's part or a measure. A row names both, and a
reference is formed of neither [WIN-2, TYPE-10, REF-1]. -/
def StepR.isNamed : StepR T → Bool
  | .part .. | .measure _ => true
  | _ => false

/-- Steps a reference is formed by: none names a window's part or a measure. -/
def PlainSteps (ss : List (StepR T)) : Prop := ∀ a ∈ ss, a.isNamed = false

/-- Whether a window's part holds its last element, so that a write of it
stands for every removal from the window's end [WIN-2]. -/
def WinPart.holdsLast : WinPart → Bool
  | .last | .filled => true
  | _ => false

/-- A selection lies nowhere below the storage at `w` and is no range of its
elements, an empty one included: it keeps what it selects when elements of a
window at `w` leave or move. It may be that storage itself. -/
def Sel.Outside (x : Sel) (w : Place) : Prop :=
  (w.covers x.storage = true → x.storage = w) ∧ ∀ b ∈ x.base?, b.toPlace ≠ w

/-! ## The references of an activation as they were -/

/-- Whether a root holds a reference. -/
def Store.holdsReference (s : Store) (r : Root) : Bool := (s.root? r).any (·.targets.isSome)

/-- Whether `Store.recall` reads root `r` in the earlier store: a binding of
the activation that holds a reference in one of the two. -/
def Store.recalls (before now : Store) (act : ActId) : Root → Bool
  | .binding a x => a == act &&
      (before.holdsReference (.binding a x) || now.holdsReference (.binding a x))
  | _ => false

/-- The store `now` with the references of activation `act` as they were in
`before`: each binding of it that holds a reference in either holds what it
held in `before`. Every other root, the activation's own storage included,
holds what it does now. -/
def Store.recall (before now : Store) (act : ActId) : Store :=
  { now with
    roots := (now.roots.filter fun e => !before.recalls now act e.1) ++
      before.roots.filter fun e => before.recalls now act e.1 }

/-! ## A cover and the paths a call substitutes for it -/

/-- The path `ch` gives each parameter of `xs` a reference argument supplies. -/
def Boundary.chosenPaths (callee : Boundary T K) (args : List CallArg) (ch : String → CodePath) (xs : List String) :
    List (String × CodePath) :=
  xs.filterMap fun x =>
    match callee.argument args x with
    | some (.ref _) => some (x, ch x)
    | _ => none

/-- `ComparedAs callee args ch w c q`: the call compares path `q` for the
callee's cover `c`, a write where `w` says so (`comparedCovers`), where `ch`
gives the path of each reference argument: an entry of the row substituted
(`Boundary.substRow`), or a read of the contract (`footprint`). -/
inductive ComparedAs [TypeSys T] [ContractReads K] (callee : Boundary T K) (args : List CallArg) (ch : String → CodePath) :
    Bool → CodePath → CodePath → Prop
  | row (e : Entry) : e ∈ callee.row →
      ComparedAs callee args ch (e.cat == .writes) { root := .refParam e.root, steps := e.steps }
        { ch e.root with steps := (ch e.root).steps ++ e.steps.map (substStep callee args) }
  | read (rd : ContractRead) (own : List (String × CodePath)) : rd ∈ callee.contractReads →
      rd.read.isCapturedLength callee.params = false → own ∈ pathChoices callee (selfArgs callee) rd.others →
      ComparedAs callee args ch false
        { root := .refParam rd.read.param,
          steps := rd.stepsAt true callee (selfArgs callee) ((rd.read.param, ⟨.refParam rd.read.param, []⟩) :: own) }
        { ch rd.read.param with
          steps := (ch rd.read.param).steps ++
            rd.stepsAt false callee args ((rd.read.param, ch rd.read.param) :: callee.chosenPaths args ch rd.others) }

/-! ## The parameters whose arguments are kept -/

/-- An entry of the function's row, a read or a write, starts at parameter
`x`. -/
def Boundary.RowNames (b : Boundary T K) (x : String) : Prop := ∃ e ∈ b.row, e.root = x

/-- The parameters of a function whose arguments keep what they were passed up
to machine `m`: every one where no group's permission was taken, and those its
row names otherwise. Members are compared by the rows of their calls [PAR-1],
which leave out what only a contract reads, so another member may take that
away once the call's requirements were proved [EFF-5]. -/
def ParamKept (m : Machine P) (b : Boundary T K) (x : String) : Prop := b.RowNames x ∨ NoneTaken m

/-- Where two places both start at reference parameters, `ok` holds of the
two. -/
def RootsKept (ok : String → Prop) (a b : SRoot) : Prop := ∀ x y, a = .refParam x → b = .refParam y → ok x ∧ ok y

/-! ## What holds of an activation -/

/-- A cover of the function's own paths at parameter `x`, with the steps it
resolves to at the point. -/
def OverlapAt.CoverAt [TypeSys T] [ContractReads K] (o : OverlapAt T) (self : Boundary T K) (w : Bool) (x : String)
    (ts : List (StepR T)) : Prop :=
  ∃ c, (w, c) ∈ comparedCovers self ∧ c.root = .refParam x ∧ o.resolve c = some (.path ⟨.refParam x, ts⟩)

/-- What a range from `lo` up to `hi` of a selection holds below the
selection's present length, whether `hi` is at or below that length or past it.
Where a window lost elements since the range was accepted, the range no longer
meets its bound (`Sel.stepBound`), and these are the elements of it that are
still there. -/
def Sel.rangeBelow (tc : TypeCells T) (st : Store) (t : T) (lo hi : Nat) : Sel → Option Sel
  | .one q => (descriptor st q).bind fun (n, h, c) =>
      if !tc.segmented t && decide (n ≤ c) then
        some (.elems (q.run.advance lo) (slotPlaces (tc.subscript t) q h c (offsets lo (min hi n))))
      else none
  | .elems b es => if b.keyed then none else some (.elems (b.advance lo) ((es.drop lo).take (hi - lo)))

/-- A place that ends in a range selects `x` below the present length: the
steps before the range meet their bounds and shapes (`RPlace.Stands`), and `x`
is what the range holds there (`Sel.rangeBelow`). -/
def RPlace.StandsBelow [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (p : RPlace T) (x : Sel) : Prop :=
  ∃ front t lo hi z, p.steps = front ++ [.range t lo hi] ∧ (⟨p.root, front⟩ : RPlace T).Stands tc val st act z ∧
    z.rangeBelow tc st t (val lo) (val hi) = some x

/-- A standing selection or the part of a terminal range still present. -/
def RPlace.Present [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (p : RPlace T) (x : Sel) : Prop :=
  p.Stands tc val st act x ∨ p.StandsBelow tc val st act x

/-- The covers a caller of `bnd` compares keep apart in a store, for
activation `act`, as they resolve at a point (`o`): the caller compared
exactly these across two arguments [EFF-5]. The first two speak of the
parameters `ok` holds of.

- `reached`: two covers at different reference parameters, one a write, that
  select storage, including the part of a range below the current length,
  select it apart, bases of ranges and the
  numbers of selected entries included (`Sel.Apart`). Where one of the two ends
  sooner, what the other selects clears the storage it ends at (`Sel.clears`).
  Each may be read as a call reaches it, a last `next` as `free` and a last
  `last` as `filled` (`stepsDuringCall`): the judgment tells the two parts
  apart from what it tells the slot of the moment apart from [WIN-2].
- `removed`: where one of the two ends in the last or filled part of a window
  outside frozen values, whose elements no step removes, what the other selects lies nowhere below the window and is no range of its
  elements, an empty one included (`Sel.Outside`), the whole of it is apart
  from the window, and it takes no step from the window's storage.
- `constant`: a parameter the row writes refers to no named constant. -/
structure CoversApart [DecidableEq T] [TypeSys T] [ContractReads K] (ok : String → Prop) (bnd : Boundary T K)
    (o : OverlapAt T) (val : Valuation) (now : Store) (act : ActId) : Prop where
  reached : ∀ v w x y xs ys xs' ys', o.CoverAt bnd v x xs → o.CoverAt bnd w y ys → StepsReached xs xs' →
    StepsReached ys ys' → x ≠ y → ok x → ok y → (v || w) = true → ∀ Y,
    (⟨.refParam y, ys'⟩ : RPlace T).Present o.tc val now act Y →
    (∀ X, (⟨.refParam x, xs'⟩ : RPlace T).Present o.tc val now act X → X.Apart Y) ∧
      ∀ k Z, (⟨.refParam x, xs'.take k⟩ : RPlace T).Stands o.tc val now act Z → Y.clears Z
  removed : ∀ v w x y xs ys t a, o.CoverAt bnd v x xs → o.CoverAt bnd w y (ys ++ [.part t a]) → x ≠ y →
    ok x → ok y → (v || w) = true → a.holdsLast = true → ∀ W, W.root.isFrozen = false → (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val now act (.one W) →
    (∀ k Z, PlainSteps (xs.take k) → (⟨.refParam x, xs.take k⟩ : RPlace T).Stands o.tc val now act Z → Z.Outside W) ∧
      (∀ X, PlainSteps xs → (⟨.refParam x, xs⟩ : RPlace T).Stands o.tc val now act X → X.Apart (.one W)) ∧
        ∀ k, k < xs.length → PlainSteps (xs.take (k + 1)) →
          ¬ (⟨.refParam x, xs.take k⟩ : RPlace T).Stands o.tc val now act (.one W)
  constant : ∀ e ∈ bnd.row, e.cat = .writes → ∀ u, rootSel now act (.refParam e.root) = some u →
    u.RootsIn fun R => ∀ k, R ≠ .constant k

/-- What a node's answer that two places of different roots are apart
(`rowApart`) says of a store: a place that meets its bounds and shapes is
apart from the other where that one does too (`Sel.Apart`), and clears the
storage of every part of the other's path that does. It says so of each path as
a call reaches it too (`stepsDuringCall`): a call whose row names a window's
last element, or the slot after it, removes or appends more than one. Of two
places at reference parameters it speaks where `ok` holds of both. -/
def RowApartOn [DecidableEq T] [TypeSys T] [ContractReads K] (ok : String → Prop) (self : Boundary T K) (o : OverlapAt T)
    (val : Valuation) (now : Store) (act : ActId) : Prop :=
  ∀ (p q : RPlace T) (ps qs : List (StepR T)) (y : Sel), RootsKept ok p.root q.root →
    (rowApart self o p q = true ∨ rowApart self o q p = true) →
    StepsReached p.steps ps → StepsReached q.steps qs →
    (⟨q.root, qs⟩ : RPlace T).Stands o.tc val now act y →
    (∀ x, (⟨p.root, ps⟩ : RPlace T).Stands o.tc val now act x → x.Apart y) ∧
      ∀ k z, (⟨p.root, ps.take k⟩ : RPlace T).Stands o.tc val now act z → y.clears z

/-- What a node's answer that two places of different roots are apart
(`rowApart`) says of a range whose upper end the window's length may have
passed, of which `RowApartOn` says nothing: what the range holds below the
present length is apart from what the other place selects, and clears the
storage of every part of the other's path that meets its bounds, also where the
whole path does not. The other may be such a range too. It says so of each path
as a call reaches it too (`stepsDuringCall`), as `RowApartOn` does. -/
def RowRangesApartOn [DecidableEq T] [TypeSys T] [ContractReads K] (self : Boundary T K) (o : OverlapAt T)
    (val : Valuation) (now : Store) (act : ActId) : Prop :=
  ∀ (p q : RPlace T) (ps qs : List (StepR T)) (x : Sel), (rowApart self o p q = true ∨ rowApart self o q p = true) →
    StepsReached p.steps ps → StepsReached q.steps qs →
    (⟨p.root, ps⟩ : RPlace T).StandsBelow o.tc val now act x →
    (∀ y, ((⟨q.root, qs⟩ : RPlace T).Stands o.tc val now act y ∨
        (⟨q.root, qs⟩ : RPlace T).StandsBelow o.tc val now act y) → x.Apart y) ∧
      ∀ k z, (⟨q.root, qs.take k⟩ : RPlace T).Stands o.tc val now act z → x.clears z

/-- The position bound used to separate an index or range from next or free
[WIN-2]. A page or segment has no such index comparison. -/
def StepR.beforeGrowth (val : Valuation) (n : Nat) : StepR T → Bool
  | .index _ i => decide (val i < n)
  | .range _ lo hi => decide (val hi ≤ val lo ∨ val hi ≤ n)
  | _ => true

/-- At a window shared by two compared parameters, a write to next or free
requires the other path's captured position to clear the growth. The window
lies outside frozen values, whose lengths never change. Only the
prefixes up to the window must stand. Requiring the index to stand would
assume the very bound needed to exclude a newly visible element. -/
def RowWindowsApartOn [DecidableEq T] [TypeSys T] [ContractReads K] (self : Boundary T K) (o : OverlapAt T)
    (val : Valuation) (now : Store) (act : ActId) : Prop :=
  ∀ v x y xs ys step rest t part w n head cap,
    o.CoverAt self v x (xs ++ step :: rest) → o.CoverAt self true y (ys ++ [.part t part]) →
    x ≠ y → (part = .next ∨ part = .free) → w.root.isFrozen = false →
    (⟨.refParam x, xs⟩ : RPlace T).Stands o.tc val now act (.one w) →
    (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val now act (.one w) →
    descriptor now w = some (n, head, cap) → step.beforeGrowth val n = true

/-- Steps `xs` and `ys` are those of two entries of the function's row at its
parameter `x` whose declared paths do not overlap at every position, which
EFF-5 compares although one argument supplies both. `v` and `w` say which of
the two writes. -/
def OverlapAt.OwnEntries (o : OverlapAt T) (self : Boundary T K) (x : String) (v w : Bool)
    (xs ys : List (StepR T)) : Prop :=
  ∃ e ∈ self.row, ∃ e' ∈ self.row, e.root = x ∧ e'.root = x ∧ (e.cat == .writes) = v ∧ (e'.cat == .writes) = w ∧
    overlapEverywhere e.steps e'.steps = false ∧ overlapEverywhere e'.steps e.steps = false ∧
    o.resolve ⟨.refParam x, e.steps⟩ = some (.path ⟨.refParam x, xs⟩) ∧
    o.resolve ⟨.refParam x, e'.steps⟩ = some (.path ⟨.refParam x, ys⟩)

/-- What EFF-5's judgment of the call that began an activation says of two
entries of its row at one parameter (`OverlapAt.OwnEntries`), one of them a
write: a place the first selects, or holds below the present length where it
ends in a range past it, overlaps none of the other's and covers no storage a
standing part of the other's path ends at, outside frozen storage [SHARE-1].
The function's own body is judged
against each entry alone [EFF-2], so nothing a node of it answers says this
(`rowApart` speaks of two parameters). -/
def OwnEntriesApart [DecidableEq T] (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (now : Store)
    (act : ActId) : Prop :=
  ∀ x v w xs ys, o.OwnEntries self x v w xs ys → (v || w) = true → ∀ X,
    ((⟨.refParam x, xs⟩ : RPlace T).Stands o.tc val now act X ∨
      (⟨.refParam x, xs⟩ : RPlace T).StandsBelow o.tc val now act X) → ∀ p ∈ X.places,
    (∀ Y, ((⟨.refParam x, ys⟩ : RPlace T).Stands o.tc val now act Y ∨
        (⟨.refParam x, ys⟩ : RPlace T).StandsBelow o.tc val now act Y) → ∀ q ∈ Y.places, p.clashes q = false) ∧
      ∀ k z, (⟨.refParam x, ys.take k⟩ : RPlace T).Stands o.tc val now act z → p.strikes z.storage = false

/-- Answers that `pr` gives and that are true of store `st`, those whether two
places are apart left aside, from which OWN-7's judgment separates two
locations. A verdict stands on the answers it uses, so it stands where another
answer given with them is no longer true. -/
def SeparatedByTrue [DecidableEq T] (tc : TypeCells T) (pr : Query T → Bool) (val : Valuation) (st : Store)
    (act : ActId) (l l' : Loc T) : Prop :=
  ∃ ans : Query T → Bool,
    (∀ q, ans q = true → pr q = true ∧ (q.isApart = false → q.holds tc val st act = true)) ∧
      judgeLoc tc ans l l' = .disjoint

/-! ## The names a frame reads -/

/-- For a frame at a point of activation `a`: the activation whose binding
each name of its code stands for (`home`). A member of an overlap site is a
statement of the function that reached the site. It names what that function was
passed, which the member's own activation does not hold, and may name a
variable declared outside it [PAR-1, REF-1]. `saved` is the one activation that
keeps what the function was passed on entry (`entryName`).

The other fields read the machine under those names, each root a name stands
for exchanged with the frame's own of the same name (`swapOwner`): a root, a
store, a selection and the targets a loop header recorded. Nothing on the
machine changes, and an exchange is its own inverse, so places apart under the
names are apart in the machine. -/
class FrameNaming (P : Type) where
  home : P → ActId → String → ActId
  saved : P → ActId → ActId
  root : P → ActId → Root → Root
  view : P → ActId → Store → Store
  sel : P → ActId → Sel → Sel
  targets : P → ActId → (Nat × String → Option Sel) → Nat × String → Option Sel
  saved_eq : ∀ p a x, home p a (entryName x) = saved p a
  root_eq : ∀ p a, root p a = swapOwner a (home p a)
  view_eq : ∀ p a s, view p a s = s.renamed (swapOwner a (home p a))
  sel_eq : ∀ p a, sel p a = MemberSelections.renamed (swapOwner a (home p a))
  targets_eq : ∀ p a tg t, targets p a tg t = (tg t).map (MemberSelections.renamed (swapOwner a (home p a)))

/-- Each name stands for the frame's own binding, as in code whose sites have
no members. -/
@[reducible] instance (priority := low) FrameNaming.own (P : Type) : FrameNaming P where
  home _ a _ := a
  saved _ a := a
  root _ _ r := r
  view _ _ s := s
  sel _ _ u := u
  targets _ _ tg := tg
  saved_eq _ _ _ := rfl
  root_eq _ a := (swapOwner_same a (fun _ => a) fun _ => rfl).symm
  view_eq _ a s :=
    ((congrArg (fun g => Store.renamed g s) (swapOwner_same a (fun _ => a) fun _ => rfl)).trans (Store.renamed_id s)).symm
  sel_eq _ a :=
    ((congrArg MemberSelections.renamed (swapOwner_same a (fun _ => a) fun _ => rfl)).trans
      (funext MemberSelections.renamed_id)).symm
  targets_eq _ a tg t :=
    ((congrArg (fun g => (tg t).map (MemberSelections.renamed g)) (swapOwner_same a (fun _ => a) fun _ => rfl)).trans
      (by cases tg t with
        | none => rfl
        | some u => exact congrArg some (MemberSelections.renamed_id u))).symm

section
variable [FrameNaming P]

/-- The activation whose binding a name of the frame's code stands for. -/
@[reducible] def Frame.home (f : Frame P) (x : String) : ActId := FrameNaming.home f.point f.act x

/-- The activation that keeps what the frame's function was passed. -/
@[reducible] def Frame.savedAct (f : Frame P) : ActId := FrameNaming.saved f.point f.act

/-- A root under the frame's names. -/
@[reducible] def Frame.rooted (f : Frame P) (r : Root) : Root := FrameNaming.root f.point f.act r

/-- A store under the frame's names. -/
@[reducible] def Frame.view (f : Frame P) (s : Store) : Store := FrameNaming.view f.point f.act s

/-- A machine selection under the frame's names. -/
@[reducible] def Frame.seen (f : Frame P) (u : Sel) : Sel := FrameNaming.sel f.point f.act u

/-- The recorded targets under the frame's names. -/
@[reducible] def Frame.seenTargets (f : Frame P) (tg : Nat × String → Option Sel) : Nat × String → Option Sel :=
  FrameNaming.targets f.point f.act tg

/-- The store `now` under the frame's names, each reference a name stands for
as it was in `before`. One recall serves every path of the frame. -/
@[reducible] def Frame.recalled (f : Frame P) (before now : Store) : Store :=
  (f.view before).recall (f.view now) f.act

/-- Whether `Frame.recalled` reads machine root `r` in the earlier store. -/
@[reducible] def Frame.recalls (f : Frame P) (before now : Store) (r : Root) : Bool :=
  (f.view before).recalls (f.view now) f.act (f.rooted r)

end

/-- What path `a` of frame `fr` selects at machine `m`, under the frame's
names. -/
def Realization.selectedSeen [FrameNaming P] [DecidableEq T] (r : Realization T P) (m : Machine P) (fr : Frame P)
    (fn : String) (i : Nat) (a : CodePath) : Option Sel :=
  (r.states fn i).selected (r.val m fr) (fr.view m.store) fr.act (fr.seenTargets (r.targets m fr)) a

/-! ## The premises -/

/-- Point `pt` is at node `k` of function `gn`, which has body `b`. -/
structure AtNode (prog : Prog T K) (r : Realization T P) (pt : P) (gn : String) (k : Nat) (g : Fn T K)
    (b : BodyView T) : Prop where
  site : r.site pt = some (gn, k)
  fn : prog.fn? gn = some g
  body : g.body = some b

/-- Where a running frame of machine `m` stands at a call node, each pair of
paths EFF-5 compares there and separates, by the state's answers and those of
the function's row, is separated by answers of theirs that are true at `m`
(`SeparatedByTrue`). `CallProof.callsJudgedTruly` derives it where every
answer of the state is true (`AnswersHoldAt`). Where members of a run overlap,
one of them may end an answer another's state still gives [PAR-1], and only
the answers that separate the arguments are asked for. #1967 owes it of a
machine at which no permission was taken (`NoneTaken`), and #2118 of every
machine of an execution that took one, after the members' join too. -/
def CallsJudgedTrulyAt [FrameNaming P] [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T)
    (site : CallSite) (callee : Boundary T K) (x y : CallEffect) (l l' : Loc T),
    RunningFrame c env m s st fr → AtNode prog r fr.point fn i f b → (b.node i).callSite? = some site →
    boundaryOf prog site.callee = some callee →
    (x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) →
    (x.access.write || y.access.write) = true →
    (r.states fn i).resolve x.access.path = some l → (r.states fn i).resolve y.access.path = some l' →
    judgeLoc (r.states fn i).tc ((r.states fn i).withRow f.boundary).pr l l' = .disjoint →
    SeparatedByTrue (r.states fn i).tc ((r.states fn i).withRow f.boundary).pr (r.val m fr) (fr.view m.store) fr.readAct l l'

/-! From here on the activations are the machine's, each frame's own: a call, a
start and a launch each begin one, and what it was passed is read from there. -/

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

/-- The step of strand `s` at machine `m₀` runs a row of frame `g` and gives
machine `m₁`, in which activation `act` has begun: no frame of `m₀` is of it
and one of `m₁` is. -/
structure BeginsAt [Code C P] (c : C) (env : Env) (m₀ : Machine P) (s : StrandId) (st : Strand P) (g : Frame P)
    (m₁ : Machine P) (act : ActId) : Prop where
  running : RunningFrame c env m₀ s st g
  step : stepBy c env m₀ s = some m₁
  fresh : ∀ y ∈ m₀.strands, ∀ h ∈ y.frames, h.act ≠ act
  begun : ∃ y ∈ m₁.strands, ∃ h ∈ y.frames, h.act = act

/-- The frame an execution begins with, that of the entry's activation. -/
def startFrame [Code C P] (c : C) : Frame P :=
  (((Machine.start c : Machine P).strands.head?).bind (·.frames.head?)).getD
    { point := Code.entry c, act := ([], 0), origin := [] }

/-- The two resolutions of a cut before and after replacing occurrence
names by entry names. Distinct capture symbols may denote the same value. -/
def ProjectedCut (o : OverlapAt T) (v : Valuation) (p q : CodePath) : Prop :=
  o.resolve p = o.resolve q ∨
    ∃ root ts us, o.resolve p = some (.path ⟨root, ts⟩) ∧ o.resolve q = some (.path ⟨root, us⟩) ∧
      SameShapes ts us ∧ SamePositions v v ts us

/-- The reader owes the shape and position values of every renamed prefix,
including those formed by substitution. No relation on symbols is inferred
from the spelling of an entry. -/
def ProjectionAgrees (prog : Prog T K) (r : Realization T P) : Prop :=
  ∀ fn f b i, prog.fn? fn = some f → f.body = some b →
    ∀ (m : Machine P) (fr : Frame P), r.site fr.point = some (fn, i) →
    ∀ a ∈ nodeContributes prog b i, ∀ x, a.path.root = .refParam x →
    ∀ n ≤ (anchorSteps a.path.steps).length,
      ProjectedCut (r.states fn i) (r.val m fr) (a.path.upTo n) ((b.rowAccess i a).path.upTo n)

/-- Owed by the reading of a program (#2170): what place resolution [REF-1] and
the reading's names give of the paths chapter 9 compares, at the points of a
function's body its entry reaches.

- `cells`: the points read one table of the types' cells.
- `rooted`: a resolved path keeps its root.
- `resolved`: a location's known prefix holds no referent step.
- `appended`: steps appended to a path, none an unknown descendant, are
  appended to its location, one for each.
- `cut`: a path that ends sooner resolves, to the location cut short.
- `covers`: a cover that names no unknown descendant resolves at every point of
  the function.
- `own`: a cover resolves to a path from its reference parameter, with steps
  of the same shapes at every point of the function.
- `call`: the path a call compares for a cover of its callee resolves to the
  argument's location with steps of the shapes the cover has in the callee, the
  base type of a step from a range apart (`SameFrom`).
- `called`: where an entry of the callee's row resolves in the callee, and a
  path of the argument passed for the entry's parameter resolves at the call,
  the path the call substitutes resolves too.
- `passed`: the path of a reference argument takes no part of a window and no
  measure, since a reference is formed of neither [WIN-2, TYPE-10].
- `opened`: a state that the path of a reference argument starts at is one an
  atomic statement around the call opens, since its name ends with the
  statement [SHARE-2].
- `selfTail`: a self-tail transfer names its own function. -/
structure PathsResolveByStep [DecidableEq T] [TypeSys T] [ContractReads K] (prog : Prog T K) (r : Realization T P) : Prop where
  cells : ∀ fn i gn k, (r.states fn i).tc = (r.states gn k).tc
  rooted : ∀ fn i (a : CodePath) l, (r.states fn i).resolve a = some l → l.known.root = a.root
  resolved : ∀ fn i (a : CodePath) l, (r.states fn i).resolve a = some l → l.known.hasDeref = false
  appended : ∀ fn i (a : CodePath) (ss : List RStep) l, ss.any RStep.isBelow = false →
    (r.states fn i).resolve { a with steps := a.steps ++ ss } = some l →
    ∃ l' ts, (r.states fn i).resolve a = some l' ∧ l = l'.extend ts ∧ ts.length = ss.length
  cut : ∀ fn i (a : CodePath) n l, (r.states fn i).resolve a = some l →
    ∃ l', (r.states fn i).resolve { a with steps := a.steps.take n } = some l' ∧ l'.CutOf l
  covers : ∀ fn f b i w c, prog.fn? fn = some f → f.body = some b → i ∈ reachableVertices b →
    (w, c) ∈ comparedCovers f.boundary → c.steps.any RStep.isBelow = false → ∃ l, (r.states fn i).resolve c = some l
  own : ∀ fn f b i w c x l, prog.fn? fn = some f → f.body = some b → i ∈ reachableVertices b →
    (w, c) ∈ comparedCovers f.boundary → c.root = .refParam x → (r.states fn i).resolve c = some l →
    ∃ ts, l = .path ⟨.refParam x, ts⟩ ∧ ∀ j ∈ reachableVertices b,
      ∃ us, (r.states fn j).resolve c = some (.path ⟨.refParam x, us⟩) ∧ SameShapes ts us
  call : ∀ gn g gb k site f b i ch w c q x ts l, prog.fn? gn = some g → g.body = some gb →
    k ∈ reachableVertices gb → (gb.node k).callSite? = some site → prog.fn? site.callee = some f →
    f.body = some b → i ∈ reachableVertices b → ComparedAs f.boundary site.args ch w c q →
    c.root = .refParam x → (∀ y paths, f.boundary.argument site.args y = some (.ref paths) → ch y ∈ paths) →
    (r.states site.callee i).resolve c = some (.path ⟨.refParam x, ts⟩) → (r.states gn k).resolve q = some l →
    ∃ l' us, (r.states gn k).resolve (ch x) = some l' ∧ l = l'.extend us ∧ SameFrom l'.endsMany ts us
  called : ∀ gn g gb k site f b i paths a e l l', prog.fn? gn = some g → g.body = some gb → k ∈ reachableVertices gb →
    (gb.node k).callSite? = some site → prog.fn? site.callee = some f → f.body = some b → i ∈ reachableVertices b →
    e ∈ f.boundary.row → f.boundary.argument site.args e.root = some (.ref paths) → a ∈ paths →
    (r.states site.callee i).resolve ⟨.refParam e.root, e.steps⟩ = some l →
    (r.states gn k).resolve a = some l' →
    ∃ l'', (r.states gn k).resolve { a with steps := a.steps ++ e.steps.map (substStep f.boundary site.args) } = some l''
  passed : ∀ gn g gb k site paths a l, prog.fn? gn = some g → g.body = some gb → k ∈ reachableVertices gb →
    (gb.node k).callSite? = some site → .ref paths ∈ site.args → a ∈ paths → (r.states gn k).resolve a = some l →
    PlainSteps l.allSteps
  opened : ∀ gn g gb k site paths a s, prog.fn? gn = some g → g.body = some gb → k ∈ reachableVertices gb →
    (gb.node k).callSite? = some site → .ref paths ∈ site.args → a ∈ paths → a.root = .state s →
    (r.states gn k).openedNames.contains s = true
  selfTail : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
    facts.directSelf = true → site.callee = gn
  projection : ProjectionAgrees prog r

/-- `ch` names, for each reference argument of a call, the path of its set that
the reference passed was formed from: what the parameter's referent is in the
store after the call begins what the path selected at the call [REF-1]. A
reference to a page holds the elements the page had when it was formed, and its
path selects those placed since as well [REF-4]. -/
def PassedPaths [FrameNaming P] [DecidableEq T] (r : Realization T P) (m₀ : Machine P) (g : Frame P) (gn : String) (k : Nat)
    (callee : Boundary T K) (args : List CallArg) (m₁ : Machine P) (act : ActId) (ch : String → CodePath) : Prop :=
  ∀ x paths, callee.argument args x = some (.ref paths) → ch x ∈ paths ∧
    ∃ u u', r.selectedSeen m₀ g gn k (ch x) = some u' ∧ rootSel m₁.store act (.refParam x) = some u ∧
      (g.seen u).IsPrefix u'

/-- Path `a` of frame `g`, at node `k` of function `gn`, goes on selecting `u`
in the store `now`: under the values the frame has at machine `m₀`, and with
its references as they are there (`Store.recall`), the path meets its bounds
and shapes and selects what `u`, under the frame's names, begins (`Sel.IsPrefix`). A page's path selects
the elements placed at the window's end since as well [REF-4, OP-10]. -/
def Realization.StillSelects [FrameNaming P] [DecidableEq T] (r : Realization T P) (m₀ : Machine P) (g : Frame P) (gn : String)
    (k : Nat) (now : Store) (a : CodePath) (u : Sel) : Prop :=
  ∃ l u', (r.states gn k).resolve a = some l ∧
    l.heldAt (r.states gn k).tc (r.val m₀ g) (g.recalled m₀.store now) g.act (g.seenTargets (r.targets m₀ g)) = true ∧
    l.targetHeld (r.states gn k).tc (r.val m₀ g) (g.recalled m₀.store now) g.act (g.seenTargets (r.targets m₀ g)) = true ∧
    l.select (r.states gn k).tc (r.val m₀ g) (g.recalled m₀.store now) g.act (g.seenTargets (r.targets m₀ g)) = some u' ∧
    (g.seen u).IsPrefix u'

/-- What a call at node `k` of frame `g` at machine `m₀` passed the activation
`act` that it leaves in `m₁`: each reference argument was formed from a path of
its set that selects it in `m₁`, for each parameter whose argument is kept, and
only a reference argument gives a parameter a referent. -/
abbrev PassedPathsStand [FrameNaming P] [DecidableEq T] (r : Realization T P) (m₀ : Machine P) (g : Frame P) (gn : String) (k : Nat)
    (callee : Boundary T K) (args : List CallArg) (m₁ : Machine P) (act : ActId) : Prop :=
  (∃ ch, PassedPaths r m₀ g gn k callee args m₁ act ch ∧
    ∀ x paths, callee.argument args x = some (.ref paths) →
      ∃ u, rootSel m₁.store act (.refParam x) = some u ∧
        (ParamKept m₁ callee x → r.StillSelects m₀ g gn k m₁.store (ch x) u)) ∧
  ∀ x u, rootSel m₁.store act (.refParam x) = some u → ∃ paths, callee.argument args x = some (.ref paths)

/-- Owed by part L4 [REF-1, OP-4]: where a step before machine `m` began an
activation at a call node, each reference passed was formed from a path of its
argument's set (`PassedPaths`) that selects it in the store the step leaves,
within its bounds and shapes (`Realization.StillSelects`). A reference is
formed within its bounds and ends when an operation takes its storage away, the
call's other arguments among them, and chapter 9 judges neither. Where a member
overlaps the caller, the path selects it there for each parameter the callee's
row names (`ParamKept`). Only a reference argument gives a parameter a
referent. -/
def PassedPathsStandAt [FrameNaming P] [DecidableEq T] [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (s : StrandId) (st : Strand P) (g : Frame P) (m₁ : Machine P) (act : ActId) (gn : String)
    (k : Nat) (gf : Fn T K) (gb : BodyView T) (site : CallSite) (callee : Boundary T K),
    BeginsAt c env m₀ s st g m₁ act → Reaches c env m₁ m → AtNode prog r g.point gn k gf gb →
    (gb.node k).callSite? = some site → boundaryOf prog site.callee = some callee →
    PassedPathsStand r m₀ g gn k callee site.args m₁ act

/-- The part of `PassedPathsStandAt` about the steps that arrive at `m`: each
call that begins an activation there passed it paths that stand. -/
def PassedPathsArriveAt [FrameNaming P] [DecidableEq T] [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (s : StrandId) (st : Strand P) (g : Frame P) (act : ActId) (gn : String) (k : Nat)
    (gf : Fn T K) (gb : BodyView T) (site : CallSite) (callee : Boundary T K),
    BeginsAt c env m₀ s st g m act → AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site →
    boundaryOf prog site.callee = some callee → PassedPathsStand r m₀ g gn k callee site.args m act

/-- Owed by part L4's frame invariant (#814): at each frame of machine `m`, one
that waits or owes releases included, the references the store holds are well
formed for its activation (`heldWellFormed`), under the names of the frame's
code (`FrameNaming`). -/
def FramesHoldReferencesAt [FrameNaming P] (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, ∀ h ∈ y.frames, heldWellFormed (h.view m.store) h.act = true

/-- Owed by the reading's valuation (#762) and part L4's of a frame's captured
symbols [EFF-1, STATE-6]: at each running frame of machine `n`, each position
of a cover of its function, whatever term it is, has the value it had where the
frame's activation began. Where a step at a call node began it, that is the
value the caller gave the position the call put for it; where another step did,
an overlapped run's start of its members [WAIT-2], the value for the starter;
and in the entry's first activation, the value at the body's entry node.
Where the body assigns a value parameter that a position names, the reading
names the assigned value apart. -/
def CoverPositionsBy [FrameNaming P] [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (n : Machine P) (earlier : Machine P → StrandId → Machine P → Prop) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T),
    RunningFrame c env n s st fr → AtNode prog r fr.point fn i f b →
    (∀ m₀ s₀ st₀ g m₁ gn k gf gb site ch w cv q x ts l us, BeginsAt c env m₀ s₀ st₀ g m₁ fr.act →
      earlier m₀ s₀ m₁ → AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site →
      site.callee = fn → PassedPaths r m₀ g gn k f.boundary site.args m₁ fr.act ch →
      ComparedAs f.boundary site.args ch w cv q → cv.root = .refParam x →
      (r.states fn i).resolve cv = some (.path ⟨.refParam x, ts⟩) →
      (r.states gn k).resolve (ch x) = some l → (r.states gn k).resolve q = some (l.extend us) →
      SamePositions (r.val n fr) (r.val m₀ g) ts us) ∧
    (∀ m₀ s₀ st₀ g m₁ k w cv x ts us, BeginsAt c env m₀ s₀ st₀ g m₁ fr.act → earlier m₀ s₀ m₁ →
      AtNode prog r g.point fn k f b → (b.node k).callSite? = none → (w, cv) ∈ comparedCovers f.boundary →
      (r.states fn i).resolve cv = some (.path ⟨.refParam x, ts⟩) →
      (r.states fn k).resolve cv = some (.path ⟨.refParam x, us⟩) →
      SamePositions (r.val n fr) (r.val m₀ g) ts us) ∧
    (fr.act = (startFrame (P := P) c).act → ∀ j, r.site (Code.entry c) = some (fn, j) → ∀ w cv x ts us, (w, cv) ∈ comparedCovers f.boundary →
      (r.states fn i).resolve cv = some (.path ⟨.refParam x, ts⟩) →
      (r.states fn j).resolve cv = some (.path ⟨.refParam x, us⟩) →
      SamePositions (r.val n fr) (r.val (Machine.start c) (startFrame c)) ts us)

def CoverPositionsFrom [FrameNaming P] [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (n : Machine P) (earlier : Machine P → Machine P → Prop) : Prop :=
  CoverPositionsBy c env prog r n fun u _ v => earlier u v

def CoverPositionsKeptAt [FrameNaming P] [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (n : Machine P) : Prop :=
  CoverPositionsFrom c env prog r n (fun _ m₁ => Reaches c env m₁ n)

/-- Whether the covers' parameters refer, in activation `act` of store
`later`, to what they did in activation `first` of store `before`, and what
they refer to holds no reference of either activation. -/
def SameReferents [TypeSys T] [ContractReads K] (self : Boundary T K) (now later : Store) (act : ActId) (before : Store)
    (first : ActId) : Prop :=
  ∀ w cv x u, (w, cv) ∈ comparedCovers self → cv.root = .refParam x → rootSel later act (.refParam x) = some u →
    rootSel before first (.refParam x) = some u ∧
      u.RootsIn fun R => later.recalls now act R = false ∧ before.recalls now first R = false

/-- `SameReferents` of a frame of an overlapped run's member and the frame that
started it, each parameter read where its function keeps what it was passed
(`Frame.savedAct`), and each frame's references under its own names
(`Frame.recalls`). -/
def SameArguments [FrameNaming P] [TypeSys T] [ContractReads K] (self : Boundary T K) (now later : Store) (fr : Frame P)
    (before : Store) (first : Frame P) : Prop :=
  ∀ w cv x u, (w, cv) ∈ comparedCovers self → cv.root = .refParam x →
    rootSel later fr.savedAct (.refParam x) = some u →
    rootSel before first.savedAct (.refParam x) = some u ∧
      u.RootsIn fun R => fr.recalls later now R = false ∧ first.recalls before now R = false

/-! ## One execution -/

/-- `ms` gives the machines of one execution up to its turn `p`: the start,
and after each turn before `p` the machine one step leaves. An activation's
beginning and what became of it since are read along one execution, since two
executions that arrive at one machine may have begun its activations by
different steps. -/
def RunTo [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ms 0 = Machine.start c ∧ ∀ i, i < p → ∃ src, stepAt c env (ms i) src = some (ms (i + 1))

/-- An activation that a chain of steps begun in activation `act`, each before
turn `p`, ends in: `act` itself, or one that a step of a frame of such an
activation began. -/
inductive BegunFrom [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (act : ActId) : ActId → Prop
  | self : BegunFrom c env ms p act act
  | step {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {next : ActId} :
      BegunFrom c env ms p act g.act → BeginsAt c env (ms j) s st g (ms (j + 1)) next → j < p →
      BegunFrom c env ms p act next

/-- Activation `act` has not ended for good at turn `p`: it, or an
activation begun from it, has a frame there. An activation that called or
started one with a frame waits for it or has yet to join it [WAIT-3], and one
that ended by a self-tail transfer left its reference arguments to the
activation the transfer began [FN-10]. Once `act` and all it began have ended,
its caller may write what it lent. -/
def InUse [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (act : ActId) : Prop :=
  ∃ y ∈ (ms p).strands, ∃ h ∈ y.frames, BegunFrom c env ms p act h.act

/-- What the references activation `act` was passed select in the store of
turn `p`: at each running frame of the activation up to that turn,
they are what the paths that named them still select in that store.

Where a step at a call node began the activation, the path of each argument
that a cover names selects, under the caller's values at the step and with its
references as they were then, a selection the parameter's referent begins,
within its bounds and shapes (`Realization.StillSelects`), for each parameter
whose argument is kept (`ParamKept`). The
references of that store are well formed for the caller. An overlapped run's
member has its starter's referents [WAIT-2], and the entry's first activation
those it began with. -/
def ActivationKeepsArguments [FrameNaming P] [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (p : Nat) (act : ActId) : Prop :=
  ∀ (q : Nat) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T), q ≤ p → RunningFrame c env (ms q) s st fr → fr.act = act →
    AtNode prog r fr.point fn i f b →
    (∀ j s₀ st₀ g gn k gf gb site, BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act → j < q →
      AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site → site.callee = fn →
      heldWellFormed (g.recalled (ms j).store (ms p).store) g.act = true ∧
      ∃ ch, PassedPaths r (ms j) g gn k f.boundary site.args (ms (j + 1)) fr.act ch ∧
        ∀ w cv x u, (w, cv) ∈ comparedCovers f.boundary → cv.root = .refParam x →
          rootSel (ms q).store fr.act (.refParam x) = some u →
          (∃ paths, f.boundary.argument site.args x = some (.ref paths)) ∧
          (u.RootsIn fun R => (ms q).store.recalls (ms p).store fr.act R = false ∧
            g.recalls (ms j).store (ms p).store R = false) ∧
          (ParamKept (ms p) f.boundary x → r.StillSelects (ms j) g gn k (ms p).store (ch x) u)) ∧
    (∀ j s₀ st₀ g k, BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act → j < q →
      AtNode prog r g.point fn k f b → (b.node k).callSite? = none →
      SameArguments f.boundary (ms p).store (ms q).store fr (ms j).store g) ∧
    (fr.act = (startFrame (P := P) c).act →
      SameReferents f.boundary (ms p).store (ms q).store fr.act (Machine.start c : Machine P).store (startFrame (P := P) c).act)

/-- The paths a call passed for activation `act` select in the store of turn
`p` what each parameter a cover names was passed when the activation began
(`Realization.StillSelects`), where the parameter's argument is kept
(`ParamKept`). It speaks of an activation a call node began,
whether or not one of its frames has run. -/
def ActivationPathsKept [FrameNaming P] [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (p : Nat) (act : ActId) : Prop :=
  ∀ j s st g gn k gf gb site f b, BeginsAt c env (ms j) s st g (ms (j + 1)) act → j < p →
    AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site → prog.fn? site.callee = some f →
    f.body = some b →
    ∃ ch, PassedPaths r (ms j) g gn k f.boundary site.args (ms (j + 1)) act ch ∧
      ∀ w cv x u, (w, cv) ∈ comparedCovers f.boundary → cv.root = .refParam x →
        rootSel (ms (j + 1)).store act (.refParam x) = some u → ParamKept (ms p) f.boundary x →
        r.StillSelects (ms j) g gn k (ms p).store (ch x) u

/-! ## The call that starts an execution [PROG-3] -/

/-- The caller of the entry: no function of the program, it has no reference
parameter, so no row of its own holds two places apart (`rowApart`). -/
def Boundary.outside : Boundary T K :=
  { params := [], results := [], row := [], waits := false, requires := [], ensures := [], supplied := false }

/-- The ordinary call that starts an execution [PROG-3], as its caller states
it: the call, with the paths of its arguments; what the caller's state answers
and resolves at it; the values of its positions; the activation whose bindings
its paths are rooted at; and the path each reference passed was formed from. -/
structure EntryCall (T : Type) where
  site : CallSite
  state : OverlapAt T
  val : Valuation
  act : ActId
  passed : String → CodePath

/-- What a call that passed the referents of activation `act` in store `start`
still selects in store `now`, read as `ActivationKeepsArguments` reads a call
of the program: the path of each argument a cover names selects, within its
bounds and shapes, what the parameter's referent begins, for the parameters
`ok` holds of, and the caller's references are well formed. -/
def EntryCall.Selects [DecidableEq T] [TypeSys T] [ContractReads K] (e : EntryCall T) (ok : String → Prop)
    (callee : Boundary T K) (start : Store) (act : ActId) (now : Store) : Prop :=
  heldWellFormed (start.recall now e.act) e.act = true ∧
  ∀ w cv x u, (w, cv) ∈ comparedCovers callee → cv.root = .refParam x → rootSel start act (.refParam x) = some u →
    (∃ paths, callee.argument e.site.args x = some (.ref paths)) ∧
    (u.RootsIn fun R => start.recalls now act R = false ∧ start.recalls now e.act R = false) ∧
    (ok x → ∃ l u', e.state.resolve (e.passed x) = some l ∧
      l.heldAt e.state.tc e.val (start.recall now e.act) e.act (fun _ => none) = true ∧
      l.targetHeld e.state.tc e.val (start.recall now e.act) e.act (fun _ => none) = true ∧
      l.select e.state.tc e.val (start.recall now e.act) e.act (fun _ => none) = some u' ∧ u.IsPrefix u')

/-- The start is the ordinary call `e` of a function with boundary `callee`,
which reads its paths as `o` and its positions as `v` at its entry node, and
whose activation `act` begins in store `start`. PROG-3 has the implementation
establish what any caller must; each clause names the rule it is of.

- `judged`: every compared pair of the substituted row and contract reads, one
  a write, is proved disjoint [EFF-5].
- `answers`: what that proof takes of the caller's state is true [EFF-5].
- `chosen`, `selects`: each reference passed is formed from a path of its
  argument, within its bounds, and selects its storage [REF-1, REF-4].
- `owned`: the caller passes storage of its own bindings, or a named constant
  for a parameter the row does not write [CONST-2].
- `unopened`: the caller is no code of the program, so it opens no state.
- `plain`: a reference is formed of no window part and no measure [WIN-2,
  TYPE-10].
- `cells`, `rooted`, `steps`: the caller and the callee read one table of cells
  and resolve paths step by step, as `PathsResolveByStep` says of a call of the
  program, and a position the call substituted has the callee's value
  [EFF-1, EFF-5]. -/
structure EntryCall.Made [DecidableEq T] [TypeSys T] [ContractReads K] (e : EntryCall T) (callee : Boundary T K)
    (o : OverlapAt T) (v : Valuation) (start : Store) (act : ActId) : Prop where
  judged : eff5Check (e.state.withRow (Boundary.outside : Boundary T K)) callee e.site = none
  answers : ∀ q, e.state.pr q = true → q.holds e.state.tc e.val start e.act = true
  chosen : ∀ y paths, callee.argument e.site.args y = some (.ref paths) → e.passed y ∈ paths
  selects : e.Selects (fun _ => True) callee start act start
  owned : ∀ y, (∃ x, (e.passed y).root = .binding x) ∨
    (∃ k, (e.passed y).root = .constant k) ∧ ∀ w ∈ callee.row, w.root = y → w.cat ≠ .writes
  unopened : e.state.opened = []
  plain : ∀ y l, e.state.resolve (e.passed y) = some l → PlainSteps l.allSteps
  cells : o.tc = e.state.tc
  rooted : ∀ a l, e.state.resolve a = some l → l.known.root = a.root
  steps : ∀ w cv q x ts l', ComparedAs callee e.site.args e.passed w cv q → (w, cv) ∈ comparedCovers callee →
    cv.root = .refParam x → o.resolve cv = some (.path ⟨.refParam x, ts⟩) → e.state.resolve q = some l' →
    .deref ∉ ts ∧ ∃ l us, e.state.resolve (e.passed x) = some l ∧ l' = l.extend us ∧
      SameFrom l.endsMany ts us ∧ SamePositions v e.val ts us

/-- A condition on the trusted base that starts the entry [PROG-3]: the start
is the ordinary call `e` of the entry (`EntryCall.Made`). It speaks of the
start alone. -/
def EntryCallMade [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (prog : Prog T K) (r : Realization T P)
    (e : EntryCall T) : Prop :=
  ∀ (fn : String) (f : Fn T K) (b : BodyView T) {j : Nat}, AtNode prog r (Code.entry c : P) fn j f b →
    e.Made f.boundary (r.states fn j) (r.val (Machine.start c) (startFrame c)) (Machine.start c : Machine P).store
      (startFrame (P := P) c).act

/-- What the entry was passed is still what the paths of the call `e` select in
the store of turn `p` of an execution, while the entry's activation is in use
there: what `ActivationKeepsArguments` says of a call of the program, of the
same parameters (`ParamKept`). No step
takes that storage away, for the reason it takes none of another call's
arguments: the call judged the entry's row against them. -/
def EntryCallKeptAt [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (e : EntryCall T) (ms : Nat → Machine P) (p : Nat) : Prop :=
  InUse c env ms p (startFrame (P := P) c).act →
    ∀ (fn : String) (f : Fn T K) (b : BodyView T) {j : Nat}, AtNode prog r (Code.entry c : P) fn j f b →
      e.Selects (ParamKept (ms p) f.boundary) f.boundary (Machine.start c : Machine P).store (startFrame (P := P) c).act
        (ms p).store

/-- What `ArgumentsStillSelect` says of the store of one turn `p` of an
execution that call `e` starts: each activation in use there (`InUse`) keeps
its arguments (`ActivationKeepsArguments`), and the entry those of `e`
(`EntryCallKeptAt`). -/
structure ArgumentsStillSelectAt [FrameNaming P] [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (e : EntryCall T) (ms : Nat → Machine P) (p : Nat) : Prop where
  called : ∀ act, InUse c env ms p act → ActivationKeepsArguments c env prog r ms p act
  entry : EntryCallKeptAt c env prog r e ms p

/-- Owed by #1225, from the reading of a body (#762) and part L4 [SHARE-2,
WAIT-1]: at a running frame of machine `m`, what a reference parameter of its
function refers to has other roots than the state an atomic statement of the
function opens. It speaks of no other state root: a parameter may name a state
its caller opened. Part L4's `ParameterStateApart` proves it of the steps of
chapter 7's view of the same program. `RowApartSound` takes it for the case of
a reference parameter beside an opened state (`besideOpened`), which no call
compared. -/
def ParametersMissOpenedStatesAt [FrameNaming P] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K) (x a : String) (u v : Sel),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    f.boundary.refParams.contains x = true → (r.states fn i).openedNames.contains a = true →
    rootSel (fr.view m.store) fr.act (.refParam x) = some u → rootSel (fr.view m.store) fr.act (.state a) = some v →
    u.RootsIn fun R => v.RootsIn fun R' => R ≠ R'

/-- Owed by #1225, from the reading of a body (#762) and part L4 [SHARE-1,
SHARE-2]: at a running frame of machine `m`, two states of different declared
types that atomic statements of the function open have different roots, since an
object keeps the type it was created with. Two states of one type may be one
object. Part L4's `apartGround` accepts the same pairs in chapter 7's view of
the same program. `RowApartSound` takes it for the case of two opened states
(`statesApart`), which no call compared. -/
def OpenedStatesApartAt [FrameNaming P] [Code C P] (c : C) (env : Env) (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (a a' : String) (t t' : T) (u v : Sel),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) →
    (a, t) ∈ (r.states fn i).opened → (a', t') ∈ (r.states fn i).opened → t ≠ t' →
    rootSel (fr.view m.store) fr.act (.state a) = some u → rootSel (fr.view m.store) fr.act (.state a') = some v →
    u.RootsIn fun R => v.RootsIn fun R' => R ≠ R'

end Kernel

namespace Kernel

attribute [local instance] PointReading.own

set_option allowUnsafeReducibility true

attribute [local reducible] Frame.readAct

namespace CallProof

theorem roots_and {x : Sel} {A B : Root → Prop} (h : x.RootsIn A) (k : x.RootsIn B) :
    x.RootsIn fun R => A R ∧ B R :=
  ⟨fun p hp => ⟨h.1 p hp, k.1 p hp⟩, fun b hb => ⟨h.2 b hb, k.2 b hb⟩⟩

theorem recalls_none {before now : Store} {act : ActId} {R : Root} (h : before.holdsReference R = false)
    (k : now.holdsReference R = false) : before.recalls now act R = false := by
  cases R with
  | binding a x => simp [Store.recalls, h, k]
  | _ => rfl

end CallProof

end Kernel
