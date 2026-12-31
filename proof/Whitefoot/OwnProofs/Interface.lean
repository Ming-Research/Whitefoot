module

public import Whitefoot.StatementHeaders
public import Whitefoot.OwnProofs.HostCalls
public import Whitefoot.RowPrefix
public import Whitefoot.OwnProofs.Strands

/-!
# The frame invariant of part L4 and its induction

Thirteen statements of part L4 say that at a frame of a realized run the
machine agrees with what the checker judged at the frame's node. They share
one invariant of every machine the run reaches (`FramesAgree`): each frame of
each strand agrees with the analysis's state on entry to its node
(`frameAgrees`), the running frame with that state, but at the places whose
releases its strand owes, and a frame waiting on a call with the state on
entry to the node it resumes at, but at the places the frames above it write
on their return (`Frame.dests`). Each waiting frame covers the possible writes of the frame above it,
protects its dead bindings and reserved destinations from them, and protects
its valid references from the structural ones (`WaitsHeldAt`).

`framesAgree_of_obligations` proves the invariant from one obligation per
kind of step a realized run takes, each a statement of its own that a block
of the proofs proves: the start (`StartAgrees`), a step a strand owes after
a scope exit or a close (`OwedStepAgrees`), a row step that goes on at a node, leaves
scopes, creates an object, calls, returns, starts a strand
(`StartStepAgrees`), joins (`JoinStepAgrees`), gives a further handle
(`ShareStepAgrees`), closes a handle (`CloseStepAgrees`), or begins or completes an atomic statement
(`AtomicBeginStepAgrees`, `AtomicEndStepAgrees`), the other steps: the
step of a strand that joins, the steps of a strand whose atomic statement has
begun and not taken effect, and those that give no machine
(`OtherStepsAgree`), and a step of the host (`HostStepsAgree`). Lean checks
that the kinds are all the steps there are. The same induction keeps a
second invariant beside it, what each target identity of a frame stands for
(`Realized.AllShare`), by obligations of its own, one per kind of step
(`StartShares` to `AtomicEndStepShares`, and `HostStepsShare`), and each
strand step's obligation has both at the step's machine
(`SeqRun.StepFrom`). The obligations read four
statements that hold between them: a row's events take agreement with the
state on entry to the node to agreement with the state after it
(`RowEventsAgreeShared`, which reads the second invariant on entry, and
`RowEventsAgree`, which follows from it at reached machines), an edge keeps it
(`EdgeKeepsAgreement`), a row step keeps the waiting frames in agreement
(`SuspendedFramesAgree`), and so do a creation's two writes after its row
(`CreateKeepsSuspended`).
`research/investigations/spec-redesign/LEAN-L4.md` gives each to its block.
-/

@[expose] public section


namespace Kernel

section
variable {Ty : Type} [DecidableEq Ty]

theorem rowSels_none (steps : List RowStep) : rowSels steps none = none := by
  induction steps with
  | nil => rfl
  | cons s ss ih => exact ih

theorem rowSels_one (steps : List RowStep) (q : Place) :
    rowSels steps (some (.one q)) = some (.one (q.below (steps.map RowStep.part))) := by
  induction steps generalizing q with
  | nil => simp [rowSels, Place.below]
  | cons s ss ih =>
    change rowSels ss (some (.one (q.below [s.part]))) = _
    rw [ih]
    simp [Place.below]

@[simp] theorem heldRowPlaces_none (path : RowPath) : heldRowPlaces path none = [] := by
  simp [heldRowPlaces, rowSels_none]

@[simp] theorem heldRowPlaces_owned (path : RowPath) (v : Owned) :
    heldRowPlaces path (some (.owned v)) = [] := by
  simp [heldRowPlaces, Held.sel?, rowSels_none]

theorem heldRowPlaces_ref (path : RowPath) (q : Place) {ks : List Place} :
    heldRowPlaces path (some (.ref q ks)) = [q.below path.below] := by
  simp [heldRowPlaces, Held.sel?, rowSels_one, Sel.places, RowPath.below]

theorem heldRowPlaces_range (path : RowPath) (b : RunBase) (es : List Place) {ks : List Place} :
    heldRowPlaces path (some (.range b es ks)) = if path.steps.isEmpty then es else [] := by
  unfold heldRowPlaces
  cases path.steps with
  | nil => rfl
  | cons s ss =>
    change ((rowSels ss none).map Sel.places).getD [] = []
    rw [rowSels_none]
    rfl

/-- A selected write starts at a passed target. The converse would
incorrectly turn a measure on a range into a part of each element. -/
theorem heldRowPlaces_target {path : RowPath} {v : Held} {q : Place}
    (hq : q ∈ heldRowPlaces path (some v)) :
    ∃ x ∈ v.targets.getD [], q = x.below path.below := by
  cases v with
  | owned => simp at hq
  | ref x => exact ⟨x, by simp [Held.targets], by simpa [heldRowPlaces_ref] using hq⟩
  | range b es =>
    rw [heldRowPlaces_range] at hq
    cases h : path.steps with
    | nil => exact ⟨q, by simpa [h, Held.targets] using hq, by simp [RowPath.below, h, Place.below]⟩
    | cons => simp [h] at hq

namespace HostCalls

omit [DecidableEq Ty] in
/-- A place the host writes is one a `writes` entry of the host function's row
selects of the value its parameter is passed, and takes a value of the entry's
type, or of its element's type for a range [EFF-1, HOST-2]. -/
theorem write_target {tc : TypeCells Ty} {cb : Body Ty} {hs : List Held} {y : Place × Option Ty}
    (h : y ∈ hostWriteTargets tc cb hs) : ∃ e ∈ cb.row, e.cat = .writes ∧ ∃ i v,
      cb.params.findIdx? (·.1 == e.path.param) = some i ∧ hs[i]? = some v ∧ y.1 ∈ heldRowPlaces e.path (some v) ∧
      y.2 = (match v with
        | .range .. => (cb.placeTy tc e.path.place).bind tc.rangeElem?
        | _ => cb.placeTy tc e.path.place) := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
  by_cases cat : e.cat = .writes
  · simp only [cat, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    refine ⟨e, he, cat, ?_⟩
    cases index : cb.params.findIdx? (·.1 == e.path.param) with
    | none => simp [index, heldRowPlaces, rowSels_none] at hq
    | some i =>
      cases held : hs[i]? with
      | none => simp [index, held, heldRowPlaces, rowSels_none] at hq
      | some v =>
        refine ⟨i, v, rfl, held, by simpa [index, held] using hq, ?_⟩
        simp only [Option.bind_some, held]
        cases v <;> rfl
  · simp [cat] at h

end HostCalls

namespace RowComparison

omit [DecidableEq Ty] in
/-- A row suffix never starts a new dereference. It extends the path
or the relative suffix of each location of the actual. -/
theorem resolve_row_subst (sa : AState Ty) (p : RPlace Ty) (d : RowPath) :
    resolve sa (d.subst p) =
      (resolve sa p).map (·.extend (d.steps.map RowStep.toStepR)) := by
  obtain ⟨r, xs⟩ := p
  cases r with
  | binding x =>
    cases xs with
    | nil =>
      cases hd : d.steps with
      | nil => simp [RowPath.subst, RPlace.extend, hd, resolve, Loc.extend]
      | cons a rest =>
        cases a <;> simp [RowPath.subst, RPlace.extend, hd, resolve, Loc.extend, RowStep.toStepR]
    | cons a rest =>
      cases a with
      | deref =>
        simp only [RowPath.subst, RPlace.extend, List.cons_append, resolve]
        cases sa.holders.find? (·.name == x) with
        | none => rfl
        | some g =>
          rw [List.map_map]
          apply congrArg (fun f : Loc Ty → Loc Ty => g.targets.map f)
          funext l
          cases l <;> simp [Function.comp_apply, Loc.extend, RPlace.extend, List.append_assoc]
      | _ => rfl
  | _ => rfl

end RowComparison

/-- Whether the reference `held` that reference variable `x` of body `b` holds
selects places of `x`'s declared referent type's shape, or elements of its
element type's, but at the places of `holes` (`selFitsExcept`), with each
selecting key set still backed by live storage. At an external entry
the caller's handle is proved separately from the recorded selectors. -/
def heldFits (tc : TypeCells Ty) (store : Store) (holes : List Place) (b : Body Ty) (x : String) (held : Held)
    (backing : Held → Bool := selectorRootsLive store) : Bool :=
  match b.decl? x with
  | some (t, .ref) => selFitsExcept tc store holes t held.sel? && backing held
  | _ => false

/-- The typed-position test for one reference binding, an entry target
included. -/
def bindingTyped (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (act : ActId)
    (t : Ty) (x : String) : Bool :=
  match store.root? (.binding act x) with
  | some (.ref q _) => typedAt tc store rootTy t q
  | some (.range _ es _) =>
    match tc.elem t with
    | some e => es.all (typedAt tc store rootTy e)
    | none => false
  | _ => true

/-- Whether one reference binding holds a reference to a descriptor word. -/
def bindingWord (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (act : ActId)
    (t : Ty) (x : String) : Bool :=
  match store.root? (.binding act x) with
  | some (.ref q _) => wordTyped tc store rootTy t q
  | _ => false

/-- What the binding `n`, which holds the argument of the parameter `x` of
type `t`, selects: a part of the type, or a descriptor word where the row of
`b` does not write through `x`. -/
def argTyped (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (b : Body Ty) (act : ActId)
    (x : String) (t : Ty) (n : String) : Bool :=
  bindingTyped tc store rootTy act t n || (!b.writesParam x && bindingWord tc store rootTy act t n)

/-- The parameter part of `refsTyped`. What a parameter the row
does not write selects may be a descriptor word; what a written one selects is
a part of its root's type. -/
def entriesTyped (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (b : Body Ty) (act : ActId) :
    Bool :=
  (List.range b.params.length).all fun k =>
    match b.params[k]? with
    | some (x, t, .ref) =>
      !b.inRow x || argTyped tc store rootTy b act x t (entryName x)
    | _ => true

/-- The typed positions of a valid holder. It may refer to a descriptor word
only where one of its locations says so (`Loc.mayWord`). -/
def holderTyped (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (b : Body Ty) (act : ActId)
    (h : Holder Ty) : Bool :=
  match b.decl? h.name with
  | some (t, .ref) => bindingTyped tc store rootTy act t h.name ||
    (h.targets.any (Loc.mayWord b) && bindingWord tc store rootTy act t h.name)
  | _ => true

/-- Whether each place a reference of activation `act` of body `b` selects is
the part of the reference's type in the root it lies under (`typedAt`), or a
descriptor word where the reference may name one (`wordTyped`): a parameter's
where the row does not write through it (`argTyped`), a reference variable's
where one of its locations may name a measure (`holderTyped`). It asks this of
the entry target of each reference parameter the row reaches (`Body.inRow`) and
the target of each reference variable the state `a` holds valid; a range's elements, of
its element type, which the reference's type must have, as `selFitsExcept`
asks. A binding that holds no reference selects nothing. A value of one type's shape may be of another's too (a
window with no element is of every window type's shape), so the fit of a
selected place does not give that a value of the reference's type written
there keeps the values that contain it of their types' shapes; this does,
where the place is a part. A descriptor word is only read: the judgment refuses
a write that may cross a measure (`writesMeasure`), and `rowsCover` one through
a parameter the row does not write [TYPE-2]. -/
def refsTyped (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (b : Body Ty) (act : ActId)
    (a : AState Ty) : Bool :=
  entriesTyped tc store rootTy b act &&
    a.holders.all fun h => h.invalid.isSome || holderTyped tc store rootTy b act h

/-- Whether, in activation `act` of body `b`, a value whose release does work
(`Held.releaseWork`) is held only where the frame owns it: by an own-mode
binding live in `a`, or at the root of a place
of `releasing`, whose release the strand owes; and whether no place of
`holes` in the activation, which a control writes later, holds one. A binding
the analysis holds dead thus owns nothing: the program's form keeps that
across edges (`scopesClosed`) and where a control's result lands
(`resultsLandDead`; for a copied update target, `pendingFit`), and the owner chose to state it here, for the blocks
that prove the invariant to keep it step by step. -/
def ownersLive (store : Store) (b : Body Ty) (act : ActId) (holes releasing : List Place) (a : AState Ty) :
    Bool :=
  ((store.activationRoots act).all fun r =>
    match r, store.root? r with
    | .binding _ x, some h =>
      !h.releaseWork ||
        (match b.decl? x with
         | some (_, .own) => a.live.contains x
         | _ => false) ||
        releasing.any (·.root == r)
    | _, _ => true) &&
  holes.all fun q =>
    match q.root with
    | .binding a' _ =>
      a' != act ||
        (match store.get? q with
         | some h => !h.releaseWork
         | none => true)
    | _ => true

/-- The new binder at a begin waits for this object. No other control
defers a content check past the row. -/
def Control.waitingBinder {P : Type} (ctl : Control P) (node : Node Ty) : List (String × Place) :=
  match ctl with
  | .atomicBegin o hd _ =>
    match node.evs with
    | [.atomicBegin x _ g] => (x, ⟨.state o, []⟩) :: (g.beside.zip hd.beside).map fun ((y, _), i) => (y, ⟨.state i, []⟩)
    | _ => []
  | _ => []

/-- Only the new binders can defer the fit of the captured objects. This
list is used for referent contents alone, never ownership or effects. -/
abbrev referentHoles (waiting : List (String × Place)) (name : String) (holes : List Place) : List Place :=
  (waiting.filterMap fun (x, q) => if x == name then some q else none) ++ holes

/-- Whether the frame of activation `act` agrees with the analysis's state
`a` at a node of body `b`, in a store and a trace, but at the places `holes`
that steps pending above the frame write and the places `releasing` whose
releases its strand owes: its values are of their types' shapes (`fitsIn`:
live own-mode bindings, the entry targets of the reference parameters its row
reaches); it holds a value whose release does work only
where it owns one, and none at its holes (`ownersLive`); its reference
parameters' entries are apart where one writes (`rowsApartHeld`); each place
its references select is the part of the reference's type in its root, whose
declared type `rootTy` gives, or a descriptor word where the reference may name
one (`refsTyped`); the targets its reference
parameters were passed, and a passed range's base, lie outside its activation, and every range reference holds
distinct slots of its base (`heldWellFormed`), which the overlap judgment
reads; and each reference variable `a` holds valid holds a reference
that one of its locations selects (`locHolds`), to places that exist, valid
by the trace (`refValid`), whose place, or each of whose elements, holds a
value of the variable's declared referent or element type (`heldFits`).
Only a begin's row result supplies `waiting`. A waiting machine checks
ordinary agreement with the state on entry to the node. -/
def frameAgrees (tc : TypeCells Ty) (val : Valuation) (store : Store) (trace : History)
    (rootTy : Root → Option Ty) (b : Body Ty) (act : ActId) (holes releasing : List Place) (a : AState Ty)
    (waiting : List (String × Place) := []) (backing : Held → Bool := selectorRootsLive store) :
    Bool :=
  fitsIn tc store b act holes a &&
  ownersLive store b act holes releasing a &&
  (rowsApartHeld store b act && refsTyped tc store rootTy b act a && heldWellFormed store act) &&
  (a.holders.all fun h =>
    h.invalid.isSome ||
      (match store.root? (.binding act h.name) with
       | some held =>
         (match held.targets with
          | some ts =>
            h.targets.any (fun l => locHolds tc val store act l ts held.base) &&
              ts.all store.placeExists && refValid trace (.binding act h.name) &&
              heldFits tc store (referentHoles waiting h.name holes) b h.name held backing
          | none => false)
       | none => false))

/-- What the frame invariant says of a reference variable the state holds
valid: it holds a reference one of its locations selects, to places that
exist, valid by the trace, of its declared type's shape. -/
theorem holder_of_frameAgrees {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace : History}
    {rootTy : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty}
    {h : Holder Ty} {backing : Held → Bool}
    (hag : frameAgrees tc val store trace rootTy b act holes releasing a [] backing = true) (hm : h ∈ a.holders)
    (hv : h.invalid = none) :
    ∃ held ts, store.root? (.binding act h.name) = some held ∧ held.targets = some ts ∧
      h.targets.any (fun l => locHolds tc val store act l ts held.base) = true ∧
      ts.all store.placeExists = true ∧ refValid trace (.binding act h.name) = true ∧
      heldFits tc store holes b h.name held backing = true := by
  unfold frameAgrees at hag
  simp only [Bool.and_eq_true, List.all_eq_true] at hag
  have hx := hag.2 h hm
  rw [hv] at hx
  simp only [Option.isSome_none, Bool.false_or] at hx
  cases hr : store.root? (.binding act h.name) with
  | none => simp [hr] at hx
  | some held =>
    cases ht : held.targets with
    | none => simp [hr, ht] at hx
    | some ts =>
      simp only [hr, ht, Bool.and_eq_true] at hx
      exact ⟨held, ts, rfl, ht, hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩

/-! ## What a target identity stands for in a frame

A loop head describes a reference variable it rebinds by a cover with a
target identity of the head and the variable [REF-1], and the judgment
compares two covers of one identity by their suffixes alone (`judgeLoc`,
`mayProperPrefix`). `frameAgrees` says of a cover only that the reference
lies under its anchor (`locSelects`). The fact here says what the suffixes
are read from: a frame has a map of what each of its target identities
stands for, the selection the identity's reference variable held when the
frame last arrived at the identity's head, and each reference variable the
state holds valid has a location that selects its reference and reads below
its target under that map (`targetsShared`). The map is renewed as a frame
arrives at a head, while `EdgeKeepsAgreement` holds the two states of an edge
in one store, so the fact is a second invariant beside `frameAgrees`
(`Realized.AllShare`), kept by the same induction. -/

/-- What each target identity of a frame stands for: the selection the
identity's reference variable held when the frame last arrived at the
identity's loop head. -/
abbrev TargetMap := Nat × String → Option Sel

/-- What the steps `suf` select from selection `sel` in a store, each taken
as a formation takes it (`formationStep`): a subscript below, and a range's
end at most, the `len` it steps from [OP-4], and the shape conditions of
`Sel.stepShaped` at the selection it steps from. -/
def stepsFrom (tc : TypeCells Ty) (val : Valuation) (store : Store) (sel : Sel) (suf : List (StepR Ty)) :
    Option Sel :=
  suf.foldl (fun acc s => acc.bind fun x => formationStep tc val store x s) (some sel)

/-- Whether location `l` of a reference `held` reads below its target under
the map `G`. A cover requires a well-formed starting selection whose suffix
steps (`stepsFrom`) match the held capture. A path always qualifies. -/
def Loc.readsBelow (tc : TypeCells Ty) (val : Valuation) (store : Store) (G : TargetMap) (l : Loc Ty)
    (held : Held) : Bool :=
  match l with
  | .path _ => true
  | .cover _ t suf _ =>
    match G t with
    | some sel => sel.wellFormed &&
      match stepsFrom tc val store sel suf with
      | some s => (held.targets).any fun ts => s.matchesCapture suf ts held.base
      | none => false
    | none => false

/-- The mapped selection is the starting point of the second walk.
It can be below a shorter known prefix, on another branch of a join. -/
def Loc.typedBelow (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (G : TargetMap) (held : Held) (l : Loc Ty) : Bool :=
  l.readsBelow tc val s G held &&
    match l with
    | .path _ => true
    | .cover _ t suf _ => basesTyped tc val s rt (G t) suf

/-- Whether every reference variable the state `a` of activation `act` holds
valid holds a reference that one of its locations selects (`locHolds`) and
reads below its target under the map `G` (`Loc.readsBelow`). Two reference
variables that read below one target identity so are two walks from one
selection, which the comparison of their suffixes speaks of. It asks for one
location: after a join, a cover of a reference variable can select its
reference, under its anchor, without reading below its target. The same
location checks the physical storage at every slot step on both walks.
The final selection is checked once against the holder declaration. A
reference into a frozen value needs no location: no access writes what it
selects, and what it depends on is the handles it records (`keysShared`)
[SHARE-1]. -/
def targetsShared (tc : TypeCells Ty) (val : Valuation) (store : Store) (rt : Root → Option Ty)
    (b : Body Ty) (act : ActId) (G : TargetMap) (a : AState Ty) : Bool :=
  a.holders.all fun h =>
    h.invalid.isSome ||
      (match store.root? (.binding act h.name) with
       | some held =>
         (match held.targets with
          | some ts =>
            (held.intoFrozen && b.isRef h.name) ||
              (held.qualified tc store rt b h && h.targets.any fun l =>
                (locHolds tc val store act l ts held.base && l.knownTyped tc val store rt act) &&
                  l.typedBelow tc val store rt G held)
          | none => false)
       | none => false)

/-! ## What a key set's identity stands for in a frame

A reference also depends on each key set that selected the entries it reaches
[PRE-1], and the judgment compares a write with the location of each. A head
that rebinds the reference describes all those key sets by one identity,
named apart from every target's (`machineName`), so the identity and the
symbols it names have no one meaning for two key sets of one reference. Each
key set is read under a valuation of its own, which agrees with the frame's
on every other symbol (`KeyVals`), and stands for its own identity
(`TargetMap.atKey`). A key set that selected the entries a parameter's
argument reaches has no location in the body: the parameter's entry binding
holds it. -/

/-- The target map read at one key set `q`: an identity of a key set stands
for `q`, and any other for what it does. -/
def TargetMap.atKey (G : TargetMap) (q : Place) : TargetMap :=
  fun t => if machineName t.2 then some (.one q) else G t

/-- Whether location `l`, read under valuation `v`, selects the key set at
`q`, reads below its target under the map `G`, and `q` has the type of a key set
[PRE-1] or of a handle of a frozen object [SHARE-1]. -/
def Loc.selectsKey (tc : TypeCells Ty) (v : Valuation) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (G : TargetMap) (q : Place) (l : Loc Ty) : Bool :=
  (l.known.steps.all StepR.placed && (match l with
    | .path _ => true
    | .cover _ _ suf _ => suf.all StepR.placed)) &&
    ((locHolds tc v s act l [q] none && l.knownTyped tc v s rt act) &&
      (l.typedBelow tc v s rt (G.atKey q) (.ref q []) && (RowEdit.addressTy tc s rt q).any tc.selects))

/-- `Loc.selectsKey` under some valuation of the key set's own. -/
def KeyAt (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (G : TargetMap) (q : Place) (l : Loc Ty) : Prop :=
  ∃ v, KeyVals val v ∧ l.selectsKey tc v s rt act G q = true

/-- A location in the state of an object names it by the binding of an atomic
statement of body `b` [SHARE-2]. -/
def Loc.stateIn (b : Body Ty) (l : Loc Ty) : Prop :=
  ∀ n, l.known.root = .state n → n ∈ b.atomicBinders

/-- Location `l` leads to the frozen value the reference `held` selects places
in: its root is a parameter whose argument is in a frozen value already, or it
crosses a handle the reference depends on, which its part up to the handle
selects, and the places are in the values that handle leads to [SHARE-1,
REF-1]. -/
def Loc.crossesTo (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (b : Body Ty) (act : ActId) (G : TargetMap) (held : Held) (l : Loc Ty) : Prop :=
  (∃ z, rootSel s act l.known.root = some z ∧ (z.capture []).intoFrozen = true) ∨
    ∃ k q, l.handlePart = some k ∧ q ∈ held.selectors ∧ k.stateIn b ∧ k.selectsKey tc val s rt act G q = true ∧
      (RowEdit.addressTy tc s rt q).any tc.handle = true ∧
      ∀ p, p ∈ held.targets.getD [] ∨ held.basePlace = some p → q.enters s p = true

/-- A location of the reference variable `h` selects its reference `held` into a
frozen value, through a handle the reference depends on. -/
def FrozenAt (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (b : Body Ty) (act : ActId) (G : TargetMap) (h : Holder Ty) (held : Held) : Prop :=
  ∃ l ∈ h.targets, locHolds tc val s act l (held.targets.getD []) held.base = true ∧
    l.crossesTo tc val s rt b act G held

/-- A frozen key set and the handle that selects it use one assignment
of the dependency's identities [PRE-1, REF-1]. The map itself can be
outside frozen storage. The handle is one of the places `hs` the reference
records, and it leads to the key set. A location that starts in a frozen
value inherits its handle from an argument. -/
def Loc.selectsFrozenKey (tc : TypeCells Ty) (v : Valuation) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (G : TargetMap) (hs : List Place) (q : Place) (l : Loc Ty) : Bool :=
  ((l.known.steps.all fun | .deref => false | _ => true) && locHolds tc v s act l [q] none) &&
    ((rootSel s act l.known.root).any (fun z => (z.capture []).intoFrozen) ||
      l.handlePart.any fun k => hs.any fun p =>
        (k.selectsKey tc v s rt act G p && (RowEdit.addressTy tc s rt p).any tc.handle) && p.enters s q)

/-- Each dependency has its own keyed symbols. Its other symbols retain
the frame's values, including any used to reach its handle. -/
def FrozenKeyAt (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (G : TargetMap) (hs : List Place) (q : Place) (l : Loc Ty) : Prop :=
  ∃ v, KeyVals val v ∧ l.selectsFrozenKey tc v s rt act G hs q = true

/-- Every key set and handle the reference variable `h` depends on is one of
the activation's arguments' or is selected by a dependency the analysis holds
of the variable or by the part of a location that leads to a handle
(`Holder.supports`), or is a frozen key set selected through its recorded handle
[PRE-1, SHARE-1]. A reference into a frozen value is selected through such a
handle (`FrozenAt`), which no access the reference survives writes [REF-2]. -/
def HolderKeys (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (b : Body Ty) (act : ActId) (G : TargetMap) (h : Holder Ty) : Prop :=
  ∀ held, s.root? (.binding act h.name) = some held →
    (∀ q ∈ held.selectors, EntryKey s b act q ∨
      if q.root.isFrozen then
        ∃ d ∈ h.dependencies, d.selector.stateIn b ∧ FrozenKeyAt tc val s rt act G held.selectors q d.selector
      else ∃ l ∈ h.supports, l.stateIn b ∧ KeyAt tc val s rt act G q l) ∧
    (held.intoFrozen = true → b.isRef h.name = true → FrozenAt tc val s rt b act G h held)

/-- `HolderKeys` of each valid reference variable. -/
def keysShared (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (b : Body Ty) (act : ActId) (G : TargetMap) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → HolderKeys tc val s rt b act G h

/-- What the second invariant asks of a frame under one map of its target
identities: its valid references read below their targets (`targetsShared`),
each key set they depend on is one the analysis holds of them or an
argument's (`keysShared`), and an argument's is apart from what the
activation may write outside itself (`entryKeysApart`). -/
def frameShared (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty)
    (b : Body Ty) (act : ActId) (G : TargetMap) (a : AState Ty) : Prop :=
  targetsShared tc val s rt b act G a = true ∧ keysShared tc val s rt b act G a ∧ entryKeysApart s b act

/-- Shape at each bounded step of a suffix from a captured selection. -/
def shapedFrom (tc : TypeCells Ty) (val : Valuation) (store : Store) : Sel → List (StepR Ty) → Bool
  | _, [] => true
  | sel, x :: rest =>
    sel.stepShaped tc val store x &&
      match formationStep tc val store sel x with
      | some y => shapedFrom tc val store y rest
      | none => true

/-- One possible write of the frame above is local to the waiting
activation or is covered by its own writes. In the state of a shared object
the waiting frame can also have a statement open (`opened`), which holds the
object: no frame below then reads a state, so nothing further down needs the
cover. A write rooted at a named constant is covered only by a write of the
frame below, and a strand's first frame writes at most the storage of the
entry's caller, so no frame writes a constant or a frozen value [CONST-2, SHARE-1]. A root of another kind holds no place a frame names. -/
def coverHeld (act : ActId) (opened : Bool) (writes : List Place) (q : Place) : Bool :=
  (match q.root with
   | .binding a _ => a == act
   | .constant _ | .frozen _ => false
   | .state _ => opened
   | _ => true) || writes.any (·.covers q)

/-- The selections of the references the waiting frame holds valid. -/
def waitingRefs (store : Store) (a : AState Ty) (act : ActId) : List Held :=
  a.holders.filterMap fun h =>
    if h.invalid.isSome then none else store.root? (.binding act h.name)

/-- A structural write may hit the selected place itself. For a range, even
an empty one, the base is a proper prefix of its path [REF-2]. A write of a
key set the reference was selected by, or above one, ends it [PRE-1]. -/
def protectHeld (refs : List Held) (q : Place) : Bool :=
  refs.all fun h =>
    (h.targets.getD []).all (fun t => !machineRel.properPrefix q t) &&
      !(h.base.any (fun b => q.covers b.toPlace)) && !(h.selectors.any q.covers)

/-- A write rooted in the waiting activation is in a live binding. -/
def liveHeld (act : ActId) (live : List String) (q : Place) : Bool :=
  match q.root with
  | .binding a x => a != act || live.contains x
  | _ => true

/-- Strict separation of one possible write from every saved return place. -/
def apartFromDest (dests : List Place) (q : Place) : Bool :=
  dests.all fun d => !d.overlaps q

/-- For an ordinary result in a whole local primitive binding, `ownersLive`
already excludes release work there. A real update also proves strict
separation at its call, including when the result has that shape [OP-12].
The resume point alone cannot distinguish the two calls. -/
def protectedDest (tc : TypeCells Ty) (b : Body Ty) (act : ActId)
    (dests : List Place) : List Place :=
  dests.filter fun d =>
    match d with
    | ⟨.binding a x, []⟩ =>
      match b.decl? x with
      | some (t, .own) => !(a == act && tc.primitive t)
      | _ => true
    | _ => true

/-- The part of the waiting frame needed for checking an upper write. -/
structure WaitingView where
  act : ActId
  opened : Bool
  writes : List Place
  /-- The places of its structural `writes` entries (`Body.structuralRow`). -/
  structural : List Place
  refs : List Held
  live : List String
  dests : List Place

/-- What the waiting frame asks of every possible write of the frame above. -/
def WaitingView.allows (v : WaitingView) (q : Place) : Bool :=
  coverHeld v.act v.opened v.writes q && liveHeld v.act v.live q && apartFromDest v.dests q

/-- What it asks besides of a structural one. A structural write of the frame
above the next lies under one of the next frame's, so a frame lower in the
stack is protected from it by the same clause. A write to a primitive asks no
prefix question [REF-2]: it can hit storage above another variant's payload,
whose part has the same index, and changes no tag. -/
def WaitingView.allowsStructural (v : WaitingView) (q : Place) : Bool :=
  coverHeld v.act v.opened v.structural q && protectHeld v.refs q

/-- The caller can resume at `r` from a call to `fa`, and protects its bindings and saved results against
each possible write of the frame above it, and its references against each
structural one. The edge witnesses resumption only. The destinations come
from the actual pushed frame. -/
def waitsHeld (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool) (store : Store)
    (fn r : Nat) (actg : ActId) (fa : Nat) (acta : ActId) (dests : List Place) : Bool :=
  match prog[fn]?, prog[fa]? with
  | some bg, some ba =>
    let calls : Bool :=
      (List.range bg.nodes.length).any fun j =>
        match bg.nodes[j]? with
        | some node =>
          (node.succ.contains r || node.back == some r) &&
            (match node.evs.getLast? with
             | some (.call f _ _ _ false) => f == fa
             | some (.update _ f _ _) => f == fa
             | _ => false)
        | none => false
    calls &&
      (match ((analyzeBody tc (pr fn) bg).pass.ins[r]?).bind id with
       | some a =>
         let v : WaitingView := ⟨actg, (bg.openBinder r).isSome, writeEntryPlaces store bg actg,
           writeEntryPlaces store (bg.structuralRow tc) actg, waitingRefs store a actg,
           a.live, protectedDest tc bg actg dests⟩
         (writeEntryPlaces store ba acta).all v.allows &&
           (writeEntryPlaces store (ba.structuralRow tc) acta).all v.allowsStructural
       | none => false)
  | _, _ => false

/-! ## What one access of a row keeps of a reference's selection

The decidable content of the statements of block D's parts 4 to 6 on one
reference variable along a row, defined over plain data, as `frameAgrees`
is, so that the statements and the fixtures' checks of them read one
definition (`RowSelected`, `RowAccess.Keeps`, and `rowFindings` in the
fixtures). -/

/-- One witness for all the clauses about a holder: the reference its
binding holds, the places it selects, and the location of the holder that
selects them. A range keeps its base in `held` even when its target list is
empty. -/
structure RowSelection (Ty : Type) where
  held : Held
  targets : List Place
  loc : Loc Ty

/-- The places in store `s` whose values the selection of location `l` is read
from (`locHolds`): the binding `rootSel` reads for the location's root, a
reference parameter's entry binding or an atomic statement's binding; and, along the
location's known prefix, at each prefix that selects one place `q`, the three
descriptor words of `q` before an index, range, page, `all`, segment, part,
byte-key or key-set step, which `selStep` and `Loc.boundedAt` read or a keyed
lookup reads for the map's capacity, and `q` itself before a referent, keyed
or segment step. A write elsewhere leaves the selection as it is, whatever the
write's place has in common with what is selected. -/
def selectionReads (tc : TypeCells Ty) (val : Valuation) (s : Store) (act : ActId) (l : Loc Ty) :
    List Place :=
  let p := l.known
  let root : List Place :=
    match p.root with
    | .refParam x => [Place.binding act (entryName x)]
    | .state x => [Place.binding act x]
    | _ => []
  root ++ (List.range p.steps.length).flatMap fun n =>
    match concretize tc val s act (p.take n), p.steps[n]? with
    | some (.one q), some step =>
      let words := [q.below [Layout.len], q.below [Layout.head], q.below [Layout.cap]]
      match step with
      | .index .. | .range .. | .page .. | .segAll _ | .part .. => words
      | .segment .. | .key _ | .keys _ => words ++ [q]
      | .deref => [q]
      | _ => []
    | _, _ => []

/-- The REF-2 tests of access `a`, of strand `strand` with origin `origin`,
against the targets, the range base and the selecting key sets, using
`invalidates` over `machineRel` and `RefSupport.endedBy`, with a marked
consumption read as the trace reads it, a write [OP-12]. -/
def keepsTests (strand origin : StrandId) (a : Access) (w : RowSelection Ty) : Bool :=
  match invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ with
  | some inv => !(w.targets.any (invalidates machineRel inv)) && !(w.held.support.endedBy inv)
  | none => true

/-- Replaying a location uses only its targets and range base. The
separate validity judgment also protects the selecting key sets. -/
def keepsPathTests (strand origin : StrandId) (a : Access) (w : RowSelection Ty) : Bool :=
  match invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ with
  | some inv => !(w.targets.any (invalidates machineRel inv)) && !(w.held.base.any (fun b => rangePathEnds inv b.toPlace))
  | none => true

omit [DecidableEq Ty] in
/-- The tests of a path and that of its selecting key sets and handles are those
of the reference. -/
theorem keepsTests_of_path {strand origin : StrandId} {a : Access} {w : RowSelection Ty}
    (tests : keepsPathTests strand origin a w = true)
    (safe : a.writes = true → w.held.selectors.any a.place.covers = false) :
    keepsTests strand origin a w = true := by
  cases hk : a.kind with
  | read => simp [keepsTests, invEvOf, hk]
  | write | consume =>
    have sel := safe (by simp [Access.writes, hk])
    cases hu : a.updateTarget <;> cases hb : w.held.base <;>
      simpa [keepsTests, keepsPathTests, invEvOf, hk, hu, RefSupport.endedBy,
        RefSupport.places, Held.support, hb, List.any_append,
        show rangePathEnds (.write a.place) = a.place.covers from rfl,
        show rangePathEnds (.consume a.place) = a.place.covers from rfl, sel] using tests

omit [DecidableEq Ty] in
theorem keepsPathTests_of_keepsTests {strand origin : StrandId} {a : Access} {w : RowSelection Ty}
    (h : keepsTests strand origin a w = true) : keepsPathTests strand origin a w = true := by
  unfold keepsTests at h
  unfold keepsPathTests
  split at h
  · rename_i inv _
    refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h).1, ?_⟩
    have kept := (Bool.and_eq_true_iff.mp h).2
    cases hb : w.held.base with
    | none => rfl
    | some b =>
      cases inv <;> simp [RefSupport.endedBy, RefSupport.places, Held.support, hb,
        rangePathEnds] at kept ⊢ <;> grind
  · rfl

/-- Whether access `a`, made in store `before`, writes neither the binding of
reference variable `name` of activation `act` nor a place the selection's
location is read at in that store (`selectionReads`): a read changes no
value, and a write or a consumption changes the values at and under its
place only. -/
def wordsKept (tc : TypeCells Ty) (val : Valuation) (before : Store) (act : ActId) (name : String)
    (a : Access) (w : RowSelection Ty) : Bool :=
  a.kind == .read ||
    !(a.place.covers (Place.binding act name) || (selectionReads tc val before act w.loc).any a.place.covers)

/-- The descriptor words, `len`, `head` and `cap`, in store `s`, of each
storage a cover location's selection `w` holds a slot of, and of its range's
base: those that count the slot filled [WIN-1]. A place counts as a storage
only where its type there, from the roots' declared types `rt`, is one
(`RowEdit.storageAt`), since a record's fields can sit at the offsets of a
storage's words and slots. A path location's storages are read at their words
(`selectionReads`), and a slot that is itself a parameter's entry target is
the caller's to keep filled. -/
def slotWords (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (w : RowSelection Ty) : List Place :=
  let words := fun (q : Place) =>
    if (RowEdit.storageAt tc s rt q).isSome then [q.below [Layout.len], q.below [Layout.head], q.below [Layout.cap]]
    else []
  match w.loc with
  | .path _ => []
  | .cover .. =>
    (w.targets.flatMap fun q =>
      match q.path.reverse with
      | _ :: k :: rest => if k == Layout.slots then words ⟨q.root, rest.reverse⟩ else []
      | _ => []) ++ w.held.basePlace.toList.flatMap words

/-- Whether access `a`, made in store `before`, writes no descriptor word of a
storage the selection `w` holds a slot of through a cover, nor of its range's
base (`slotWords`), so the slot stays counted filled. -/
def slotWordsKept (tc : TypeCells Ty) (before : Store) (rt : Root → Option Ty) (a : Access)
    (w : RowSelection Ty) : Bool :=
  a.kind == .read || !(slotWords tc before rt w).any a.place.covers

/-- Whether access `a` keeps a selection of reference variable `name`: it
passes the REF-2 tests (`keepsTests`), writes neither the variable's
binding nor a place the selection is read at (`wordsKept`), and writes no
descriptor word of a storage a cover selects a slot of, or of a cover's range
base, typed by the roots' declared types `rt` (`slotWordsKept`). Among the
events of a node only an end take writes a descriptor word, its `len`, and it
ends every reference into its window [OP-10], and a write of a whole storage
fails the first test, so a run of an accepted program meets the second and the
third tests wherever it meets the first; an operation that places a value at a
window's end, were it an event of a node, would write a `len` that keeps every
live subscript below it, and the second test would then admit such a write. -/
def keepsAccess (tc : TypeCells Ty) (val : Valuation) (before : Store) (rt : Root → Option Ty) (act : ActId)
    (strand origin : StrandId) (name : String) (a : Access) (w : RowSelection Ty) : Bool :=
  keepsTests strand origin a w && wordsKept tc val before act name a w && slotWordsKept tc before rt a w

/-- Whether place `q` of store `s`, where it is a slot of a storage (its path
ends in the slots component and an offset, under a place of a storage type
from the roots' declared types `rt`, `RowEdit.storageAt`), is among that
storage's filled slots by its descriptor: the offsets below `filledEnd`
through the subscript cell's slot map, as `windowShapedExcept` reads them
[WIN-1]. A map's every key names a slot, whatever its capacity, so each
slot of a keyed storage passes [PRE-1]. Any other place passes. -/
def slotFilled (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (q : Place) : Bool :=
  match q.path.reverse with
  | j :: k :: rest =>
    if k != Layout.slots then true else
    let base : Place := ⟨q.root, rest.reverse⟩
    match RowEdit.storageAt tc s rt base with
    | none => true
    | some t =>
      tc.keyed t ||
      match descriptor s base with
      | some (n, h, c) => ((offsets 0 (filledEnd tc t n c)).map ((tc.subscript t).slot h c)).contains j
      | none => false
  | _ => true

/-- Whether the last step of place `q`'s path names a part of the value it
steps into, whether or not the part holds one. Where the root of `q` exists
too, the place does (`Store.placeExists`). -/
def lastPart (s : Store) (q : Place) : Bool :=
  match q.path.getLast? with
  | none => true
  | some i =>
    match s.get? ⟨q.root, q.path.dropLast⟩ with
    | some (.owned (.agg _ _ ps)) => decide (i < ps.length)
    | some (.owned (.keyed _)) => true
    | _ => false

/-- A waiting call can install a result of type `t` here. The place must
still be a part of the value above it, and a slot must still belong to its
storage's window, even while the update has taken its contents [FN-3, OP-12,
WIN-1]. No result is installed in a frozen value [TYPE-2]. -/
def pendingPosition (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (t : Ty) (d : Place) : Bool :=
  typedAt tc s rt t d && (slotFilled tc s rt d && (lastPart s d && !d.root.isFrozen))

/-- The places a row of activation `act` of body `b` may leave without a value
of its type's shape outside the activation: the places `dests` its control
writes later, and the targets each reference parameter its row reaches was
passed on entry, in the store `entry` the row started from. `WritesUnderRow`
covers writes to bindings of other activations. A local statement's object
is not an entry target merely because the statement holds it. -/
def rowHoles (entry : Store) (b : Body Ty) (act : ActId) (dests : List Place) : List Place :=
  dests ++ b.params.flatMap fun (x, _, m) =>
    if m == .ref && b.inRow x then heldTargets entry (.binding act (entryName x)) else []

/-- The places whose contents can change partway through a row. Only
strict descendants of these entry targets need the extra occupancy
argument. Every state of the open statement is one, a state it only reads
included. A waiting begin has no open state on entry. -/
def rowEntryTargets (entry : Store) (b : Body Ty) (act : ActId) (j : Nat) : List Place :=
  rowHoles entry b act [] ++ b.openState j entry act

/-- The places a row's occupancy is asked of (`slotFilled`): those in its
activation, and those strictly under a reached entry target or a state of
the statement open on entry. The shape of what a reference selects elsewhere
outside the activation says it is there. -/
def OccupancyAsked (entry : Store) (b : Body Ty) (act : ActId) (j : Nat) (q : Place) : Prop :=
  outsideAct act q = false ∨ ∃ t ∈ rowEntryTargets entry b act j, t.covers q = true ∧ t ≠ q

/-- At an intermediate cut, the open statement may still be restoring
its state. The row's end checks that state via `openStateFit`. -/
def selectionHoles {P : Type} (entry : Store) (b : Body Ty) (act : ActId) (j : Nat)
    (node : Node Ty) (ctl : Control P) (name : String) : List Place :=
  rowHoles entry b act ctl.pendingDest ++
    referentHoles (ctl.waitingBinder node) name (b.openState j entry act)

/-- Whether the reference variable `h` of activation `act` of body `b` has the
selection `w` in store `s` and trace `trace`: its binding holds `w.held`,
which selects `w.targets`; `w.loc`, one of its locations, selects them
(`locHolds`); they exist; the trace keeps it valid (`refValid`); its places
are of its type's parts in their roots, or a descriptor word where one of its
locations may name one (`holderTyped`) [TYPE-2]; and, where
they and a range's base lie outside the activation, they hold values of its
type's shape but at the places `holes` (`heldFits`). Within the activation a
row may write part of such a value before the rest [OP-10], so the shape is
asked of what the row leaves alone (`RowHeldFit`). -/
def selectedIn (tc : TypeCells Ty) (val : Valuation) (s : Store) (trace : History) (rootTy : Root → Option Ty)
    (b : Body Ty) (act : ActId) (holes : List Place) (h : Holder Ty) (w : RowSelection Ty) : Bool :=
  decide (s.root? (.binding act h.name) = some w.held) && decide (w.held.targets = some w.targets) &&
    decide (w.loc ∈ h.targets) && locHolds tc val s act w.loc w.targets w.held.base &&
    w.targets.all s.placeExists && refValid trace (.binding act h.name) && holderTyped tc s rootTy b act h &&
    (!(w.targets.all (outsideAct act) && w.held.base.all (fun b => outsideAct act b.toPlace)) ||
      heldFits tc s holes b h.name w.held)

/-- The clauses `selectedIn` holds. -/
theorem selectedIn_iff {tc : TypeCells Ty} {val : Valuation} {s : Store} {trace : History}
    {rootTy : Root → Option Ty} {b : Body Ty} {act : ActId} {holes : List Place} {h : Holder Ty}
    {w : RowSelection Ty} :
    selectedIn tc val s trace rootTy b act holes h w = true ↔
      s.root? (.binding act h.name) = some w.held ∧ w.held.targets = some w.targets ∧ w.loc ∈ h.targets ∧
        locHolds tc val s act w.loc w.targets w.held.base = true ∧ w.targets.all s.placeExists = true ∧
        refValid trace (.binding act h.name) = true ∧ holderTyped tc s rootTy b act h = true ∧
        ((w.targets.all (outsideAct act) && w.held.base.all (fun b => outsideAct act b.toPlace)) = true →
          heldFits tc s holes b h.name w.held = true) := by
  unfold selectedIn
  constructor
  · intro hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hs
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ho => ?_⟩
    rw [ho] at h8
    simpa using h8
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ?_⟩
    cases ho : (w.targets.all (outsideAct act) && w.held.base.all (fun b => outsideAct act b.toPlace)) with
    | false => rfl
    | true => simpa using h8 ho

end

/-- The places whose values a step's control ends, after its row: those a
scope exit or self-tail transfer leaves to the strand to release, and the handle a close consumes
itself [EXEC-2]. -/
def Control.releasedPlaces {P : Type} : Control P → List Place
  | .scopeExit _ rel _ | .tail _ _ rel => rel.map (·.1)
  | .close handle _ _ => [handle]
  | _ => []

/-- The places of the releases a strand owes. An end of life and the drop of
an activation a self-tail call replaced owe no release of a place. -/
def pendingPlaces (ps : List Pending) : List Place :=
  ps.filterMap fun p =>
    match p with
    | .release q _ => some q
    | .endOfLife .. => none
    | .drop _ => none

/-- The place the outcome of the host call a strand waits on goes to when it
resumes: until then the frame that made the call, already at the point it goes
on at, does not hold the value its state gives that place [HOST-2, WAIT-2]. -/
def Strand.awaited {P : Type} (st : Strand P) : List Place :=
  match st.mode with
  | .host _ dest _ _ _ => [dest]
  | _ => []

theorem Strand.awaited_run {P : Type} {st : Strand P} (h : st.mode = .run) : st.awaited = [] := by
  unfold Strand.awaited
  rw [h]

theorem Strand.awaited_mode {P : Type} {x y : Strand P} (h : x.mode = y.mode) : x.awaited = y.awaited := by
  unfold Strand.awaited
  rw [h]

/-- A strand that owes a step waits for no outcome of the host. -/
theorem Strand.awaited_owing {Ty : Type} [DecidableEq Ty] {C P : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over) {m : Machine P}
    (reach : R.At m) {st : Strand P} (mem : st ∈ m.strands)
    (owes : st.pending ≠ []) (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) :
    st.awaited = [] := by
  unfold Strand.awaited
  split
  · rename_i mode
    exact absurd (HostCalls.idle hreal reach mem ⟨_, _, _, _, _, mode⟩) owes
  · rfl

/-- Whether reference `x` selects a place strictly inside place `d`, or a
range whose base lies under it: what a write of a new value at `d` would leave
selecting the old contents [OP-12]. -/
def Held.selectsInside (d : Place) : Held → Bool
  | .owned _ => false
  | .ref q _ => d.covers q && q != d
  | .range q _ _ => d.covers q

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

namespace SeqRun

/-- The analysis's state after the events of node `j` of function `fn`. -/
def _root_.Kernel.Realized.outAt (R : Realized C P Ty) (fn j : Nat) : Option (AState Ty) :=
  (R.analysis fn).bind fun an => (an.pass.outs[j]?).bind id

omit [Code C P] in
/-- The analysis's state after the events of node `j` of function `fn`, read
from its pass. -/
theorem outAt_of {R : SeqRun C P Ty} {fn j : Nat} {b : Body Ty} {o : AState Ty}
    (hb : R.prog[fn]? = some b) (ho : (analyzeBody R.tc (R.pr fn) b).pass.outs[j]? = some (some o)) :
    R.outAt fn j = some o := by
  simp [Realized.outAt, Realized.analysis, hb, ho]

/-- Look up the root's declared type using the stack and the statement
bindings present in this store (`stackRootTy`). -/
def rootTy (R : SeqRun C P Ty) (frames : List (Frame P)) (store : Store) : Root → Option Ty :=
  stackRootTy R.prog R.nodeOf frames store

/-- Frame `f` of `m`, of the stack `frames`, agrees with the analysis's state
on entry to its node (`frameAgrees`), but at the places `holes` and
`releasing`. -/
def FrameAgreesAt (R : SeqRun C P Ty) (m : Machine P) (frames : List (Frame P)) (f : Frame P)
    (holes releasing : List Place) : Prop :=
  ∃ fn j b a, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy frames m.store) b f.act holes releasing a = true

/-- Frame `g` of `m` waits on the call that runs frame `above`, and what
`above` may write is covered, avoids dead bindings and respects the result
places saved in `above.dests`; what it may write at a structural path is also
covered by `g`'s structural entries and preserves `g`'s valid references
(`waitsHeld`). -/
def WaitsHeldAt (R : SeqRun C P Ty) (m : Machine P) (g above : Frame P) : Prop :=
  ∃ fn r fa ja, R.nodeOf g.point = some (fn, r) ∧ R.nodeOf above.point = some (fa, ja) ∧
    waitsHeld R.tc R.prog R.pr m.store fn r g.act fa above.act above.dests = true

/-- Frame `g` of `m`, with the frames `rest` below it, waits below frames
that write the places `holes` on their return: no reference its state holds
valid selects anything strictly inside one of them (`Held.selectsInside`), and
each place the frame `above` it writes has the type of that function's result
at its position [FN-1] and, for a slot, belongs to its current window. The check uses the declarations
of `g` and the frames below it (`pendingPosition`) [OP-12, FN-3, WIN-1].
The places are at distinct roots, so a value written at one leaves the others
ready. The call that saves the places gives these facts and the return uses
them. -/
def PendingHeld (R : SeqRun C P Ty) (m : Machine P) (g : Frame P) (rest : List (Frame P))
    (holes : List Place) (above : Frame P) : Prop :=
  (∃ fn j b a, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    ∀ z ∈ a.holders, z.invalid = none → ∀ x, m.store.root? (.binding g.act z.name) = some x →
      holes.all (fun d => !x.selectsInside d) = true) ∧
  (∀ (i : Nat) d, above.dests[i]? = some d → ∃ fa ja b t, R.nodeOf above.point = some (fa, ja) ∧
      R.prog[fa]? = some b ∧ b.results[i]? = some t ∧
        pendingPosition R.tc m.store (R.rootTy (g :: rest) m.store) t d = true) ∧
  above.dests.Pairwise fun p q => p.root ≠ q.root

omit [Code C P] in
/-- Each place the frame above writes on its return is ready for one of its
function's results. -/
theorem PendingHeld.ready {R : SeqRun C P Ty} {m : Machine P} {g above : Frame P} {rest : List (Frame P)}
    {holes : List Place} (h : R.PendingHeld m g rest holes above) : ∀ q ∈ above.dests,
      ∃ fa ja b t, R.nodeOf above.point = some (fa, ja) ∧ R.prog[fa]? = some b ∧ t ∈ b.results ∧
        pendingPosition R.tc m.store (R.rootTy (g :: rest) m.store) t q = true := by
  intro q hq
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
  obtain ⟨fa, ja, b, t, point, body, result, position⟩ := h.2.1 i q hi
  exact ⟨fa, ja, b, t, point, body, List.mem_of_getElem? result, position⟩

/-- The frames of the stack `frames` below `above` wait on calls and agree,
each but at the places `holes` the frames above it write on their return, and
each holds what the frame above it may write (`WaitsHeldAt`) and keeps those
places ready for their results (`PendingHeld`). -/
def SuspendedAgree (R : SeqRun C P Ty) (m : Machine P) (frames : List (Frame P)) :
    List Place → Frame P → List (Frame P) → Prop
  | _, _, [] => True
  | holes, above, g :: rest =>
    R.FrameAgreesAt m frames g (holes ++ above.dests) [] ∧ R.WaitsHeldAt m g above ∧
      R.PendingHeld m g rest (holes ++ above.dests) above ∧
      SuspendedAgree R m frames (holes ++ above.dests) g rest

/-- A strand's frames agree: its first one, but at the places `holes` a step
of the strand writes before the frame's node runs (`Strand.awaited`) and at the
places `releasing` whose releases the strand owes, and those waiting on calls. -/
def StackAgrees (R : SeqRun C P Ty) (m : Machine P) (holes releasing : List Place)
    (frames : List (Frame P)) : Prop :=
  match frames with
  | [] => True
  | f :: rest => R.FrameAgreesAt m frames f holes releasing ∧ R.SuspendedAgree m frames holes f rest

/-- The invariant of a machine of a realized run: it keeps its trace, and
while the execution has not ended every strand's frames agree, the first
frame but at the place a host call's outcome goes to while the strand waits for
it, and at the places of the releases the strand owes. -/
def AllAgree (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  m.record = true ∧
    (m.ended = none → ∀ s st, m.strand? s = some st → R.StackAgrees m st.awaited (pendingPlaces st.pending) st.frames)

/-- Checks used to put a frame at the first node of its body. -/
structure BodyChecks (R : SeqRun C P Ty) : Prop where
  accepted : Kernel.accepted R.tc R.pr R.prog = true
  formed : programFormed R.tc R.pr R.prog = true
  names : namesFormed R.prog = true

/-- The actual entry has a first node. A signature alone need not have one. -/
structure EntryChecks (R : SeqRun C P Ty) : Prop extends R.BodyChecks where
  point : R.nodeOf (Code.entry R.code) = some (0, 0)
  arguments : EntryRealized R.code R.tc R.prog R.nodeOf
  first : ∃ b, R.prog[0]? = some b ∧ 0 < b.nodes.length

theorem bodyChecks_of_realizes {R : SeqRun C P Ty} {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop}
    (h : R.RealizesOn on over) : R.BodyChecks :=
  ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- The entry has a body with a first node (`EntryChecks.first`). -/
abbrev EntryBody (R : SeqRun C P Ty) : Prop := ∃ b, R.prog[0]? = some b ∧ 0 < b.nodes.length

/-- The row at the start witnesses it. -/
theorem entryBody_of_realizes {R : SeqRun C P Ty} {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop}
    (h : R.RealizesOn on over) (reach : R.At (Machine.start R.code)) (here : on (Machine.start R.code)) :
    R.EntryBody := by
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := h.2.2.2.2.2.2.2.2.2.1
  have run : R.Running (Machine.start R.code : Machine P) []
      { id := [], frames := [{ point := Code.entry R.code, act := (Code.entryStart R.code).act, origin := [] }] }
      { point := Code.entry R.code, act := (Code.entryStart R.code).act, origin := [] } :=
    ⟨⟨reach, reach.idles.entry, reach.calm_start⟩, rfl, rfl, rfl, rfl, [], rfl⟩
  obtain ⟨fn, j, at_, step⟩ := realizes_at h run (fun _ => here)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at_))
  unfold stepRealizes stepRealizesAt at step
  split at step
  · cases step
  · rename_i c a node hat
    obtain ⟨b, hb, _, hnode, _⟩ := nodeAt?_some hat
    exact ⟨b, hb, (List.getElem?_eq_some_iff.mp hnode).1⟩

/-- The part of realization that can be checked without following any path. -/
structure Static (R : SeqRun C P Ty) : Prop extends R.EntryChecks where
  apart : programArgsApart R.tc R.pr R.prog = true
  calls : callsTyped R.tc R.prog = true
  tails : tailArgsFromParams R.tc R.pr R.prog = true
  cover : rowsCover R.tc R.pr R.prog = true
  writes : writesFromRows R.prog = true
  refs : refArgsApart R.tc R.pr R.prog = true
  cells : LawfulCells R.tc

/-- The obligations of the rows at one source, including the walk and the
host values only where the corresponding control occurs. -/
structure RealizesAt (R : SeqRun C P Ty) (m : Machine P) : Prop where
  rows : R.rowsRealizeAt m
  walks : R.creationsWalkAt m
  values : R.hostValuesFitAt m

abbrev AnswersAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  R.provesHoldsAt m

abbrev Carries (R : SeqRun C P Ty) (m : Machine P) (src : StepSource) (n : Machine P) : Prop :=
  R.capturesKeptOn m n src

theorem Static.realizes {R : SeqRun C P Ty} (h : R.Static) {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop}
    (rows : ∀ m, on m → R.RealizesAt m) (edges : ∀ m src n, over m src n → R.Carries m src n) :
    R.RealizesOn on over :=
  ⟨h.accepted, h.formed, h.apart, h.calls, h.tails, h.cover, h.writes, h.refs, h.names, h.point,
    h.arguments, fun m at_ => (rows m at_).rows,
    ⟨fun m at_ => (rows m at_).walks, fun m at_ => (rows m at_).values⟩,
    fun m n src cross => edges m src n cross, h.cells⟩

/-- What realization says of a machine it speaks of. -/
theorem realizesAt_of {R : SeqRun C P Ty} {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop}
    (h : R.RealizesOn on over) {m : Machine P} (here : on m) :
    R.RealizesAt m :=
  have rows := h.2.2.2.2.2.2.2.2.2.2.2
  ⟨rows.1 m here, rows.2.1.1 m here, rows.2.1.2 m here⟩

/-- A running frame mapped to a function's entry has an actual node, whether a
row runs there or not (`idle`). Only the incoming edge needs this witness, even
for a callee whose first row will get stuck. -/
def EntryNodes (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ {s : StrandId} {st : Strand P} {f : Frame P} {rest : List (Frame P)} {fn : Nat} {b : Body Ty},
    m.ended = none → m.strand? s = some st → st.pending = [] → st.mode = .run → st.frames = f :: rest →
    R.nodeOf f.point = some (fn, 0) → R.prog[fn]? = some b → 0 < b.nodes.length

omit [Code C P] [DecidableEq Ty] in
/-- Where no body of the program is empty, every edge has its witness. -/
theorem EntryNodes.of_bodies {R : SeqRun C P Ty} (all : R.prog.all (fun b => decide (0 < b.nodes.length)) = true)
    (m : Machine P) : R.EntryNodes m := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ body
  exact of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_of_getElem? body))

/-- Facts at strict predecessors, on every path to this machine. The edge is
explicit so that a caller can use its source without asking anything of the
row at the destination. -/
def Before (R : SeqRun C P Ty) (K : Machine P → Prop) (m : Machine P) : Prop :=
  ∀ u v src, R.At u →
    R.Goes u src v → R.Passes v m → K u

omit [DecidableEq Ty] in
theorem Before.inclusive {R : SeqRun C P Ty} {K : Machine P → Prop} {m : Machine P}
    (past : R.Before K m) (now : K m) :
    ∀ u, R.At u → R.Passes u m → K u := by
  intro u reach path
  cases path with
  | refl => exact now
  | step u v _ src step rest => exact past u v src reach step rest

/-- A machine the run reaches. The rows stepped from before it realize their
nodes and the edges crossed carry their valuations; its own row does so where
`now` holds. `K` is known of it and of every machine before it, on every path.
Nothing is asked of a later machine. -/
def ReachedOver (R : SeqRun C P Ty) (now : Prop) (K : Machine P → Prop) (m : Machine P) : Prop :=
  R.RealizesOn (R.PassedBy now m) (R.Crossed m) ∧
    K m ∧ R.At m ∧
    constantsHeld R.tc R.prog (Machine.start R.code).store = true ∧ R.Before K m ∧ R.EntryBody

/-- A machine ready to step: its own row realizes its node too. -/
def ReachedWith (R : SeqRun C P Ty) (K : Machine P → Prop) (m : Machine P) : Prop :=
  R.ReachedOver True K m

/-- A machine just reached, before anything is known of its own row, its
answers or its shared objects. -/
def Arrived (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  R.ReachedOver False (fun _ => True) m

/-- The facts about shared objects at a machine of the run (`MachineFacts`). -/
abbrev facts (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  R.MachineFacts m

/-- Answers at a source belong with its local facts. Neither is needed
to project frame agreement on arrival. -/
structure SourceFacts (R : SeqRun C P Ty) (m : Machine P) : Prop extends
    R.MachineFacts m where
  answers : R.AnswersAt m

abbrev Reached (R : SeqRun C P Ty) (m : Machine P) : Prop := R.ReachedWith R.SourceFacts m

theorem ReachedWith.of_all {R : SeqRun C P Ty} {K : Machine P → Prop} {m : Machine P}
    (real : R.RealizesOn (R.UpTo m) (R.Crossed m))
    (reach : R.At m)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (all : ∀ u, R.At u → R.Passes u m → K u) :
    R.ReachedWith K m :=
  ⟨real, all m reach (.refl _), reach, constants,
    fun u v src start step rest => all u start (.step u v m src step rest),
    entryBody_of_realizes real reach.start (.of_path reach.start reach.2)⟩

/-- Arrival needs the sources before the machine and the edges crossed. -/
theorem Arrived.of_past {R : SeqRun C P Ty} {m : Machine P} (checks : R.Static)
    (reach : R.At m)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (rows : ∀ u, R.StrictlyBefore m u → R.RealizesAt u)
    (edges : ∀ u src v, R.Crossed m u src v → R.Carries u src v) : R.Arrived m :=
  ⟨checks.realizes (fun u at_ => at_.elim (rows u) fun h => h.1.elim) edges, trivial, reach, constants,
    fun _ _ _ _ _ _ => trivial, checks.first⟩

/-- With the facts at each source before it and its own, an arrival is ready
to step. -/
theorem Arrived.source {R : SeqRun C P Ty} {K : Machine P → Prop} {m : Machine P} (h : R.Arrived m)
    (row : R.RealizesAt m) (now : K m) (past : R.Before K m) : R.ReachedWith K m := by
  obtain ⟨real, _, reach, constants, _, first⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rows, ⟨walks, values⟩, edges, cells⟩ := real
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ⟨?_, ?_⟩, edges, cells⟩, now, reach, constants, past, first⟩
  · rintro u (before | ⟨_, rfl⟩)
    · exact rows u (.inl before)
    · exact row.rows
  · rintro u (before | ⟨_, rfl⟩)
    · exact walks u (.inl before)
    · exact row.walks
  · rintro u (before | ⟨_, rfl⟩)
    · exact values u (.inl before)
    · exact row.values

theorem ReachedWith.passedFacts {R : SeqRun C P Ty} {m : Machine P} (h : R.Reached m) :
    R.passedFacts m :=
  fun u start rest => (h.2.2.2.2.1.inclusive h.2.1 u start rest).toMachineFacts

/-- The whole-run adapter can extract an entry witness from the row.
A local step instead supplies it directly from the incoming control edge. -/
theorem ReachedWith.entryNodes {R : SeqRun C P Ty} {K : Machine P → Prop} {m : Machine P}
    (h : R.ReachedWith K m) : R.EntryNodes m := by
  intro s st f rest fn b live found pending mode frames point body
  obtain ⟨i, j, b', here, body', inside⟩ := running_node h.1 h.2.2.1 live found pending mode frames
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (here.symm.trans point))
  obtain rfl := Option.some.inj (body'.symm.trans body)
  exact inside

/-- The part of the run premises used before reasoning about the trace. -/
theorem reached_of_premises {R : SeqRun C P Ty} {m : Machine P} (h : R.premises m) : R.Reached m := by
  obtain ⟨hreal, hproves, hreach, _, _, hconst, hfacts⟩ := h
  exact ReachedWith.of_all hreal hreach hconst fun u start rest =>
    ⟨hfacts u start rest, hproves u (.of_path start rest)⟩

/-- A reached machine whose trace is kept and has no race meets the premises of
the statements about runs. -/
theorem ReachedWith.premises {R : SeqRun C P Ty} {m : Machine P} (h : R.ReachedWith R.SourceFacts m)
    (kept : m.record = true) (clean : ¬ Race m.trace) : R.premises m :=
  ⟨h.1, fun u at_ => at_.elim
      (fun ⟨start, v, src, step, rest⟩ => (h.2.2.2.2.1 u v src start step rest).answers) (fun ⟨_, eq⟩ => eq ▸ h.2.1.answers),
    h.2.2.1, kept, clean, h.2.2.2.1, h.passedFacts⟩

/-- What is known of the machines passed holds at the one reached. -/
theorem ReachedWith.known {R : SeqRun C P Ty} {K : Machine P → Prop} {m : Machine P}
    (h : R.ReachedWith K m) : K m :=
  h.2.1

/-- A reached machine with nothing said of the machines passed. -/
theorem ReachedWith.bare {R : SeqRun C P Ty} {K : Machine P → Prop} {m : Machine P}
    (h : R.ReachedWith K m) : R.ReachedWith (fun _ => True) m :=
  ⟨h.1, trivial, h.2.2.1, h.2.2.2.1, fun _ _ _ _ _ _ => trivial, h.2.2.2.2.2⟩

/-- Forget what is known of the machine's own row, answers and objects. -/
theorem ReachedOver.arrived {R : SeqRun C P Ty} {now : Prop} {K : Machine P → Prop} {m : Machine P}
    (h : R.ReachedOver now K m) : R.Arrived m :=
  ⟨h.1.mono (fun _ at_ => at_.elim .inl fun h => h.1.elim) (fun _ _ _ at_ => at_), trivial, h.2.2.1, h.2.2.2.1,
    fun _ _ _ _ _ _ => trivial, h.2.2.2.2.2⟩

/-- At a reached machine the objects atomic statements hold or have begun on
live. -/
theorem ReachedWith.statementsLive {R : SeqRun C P Ty} {m : Machine P} (h : R.ReachedWith R.SourceFacts m) : m.statementsLive :=
  h.known.statementsLive

/-- Forget what is known of the machine's own row. -/
theorem ReachedOver.landed {R : SeqRun C P Ty} {now : Prop} {K : Machine P → Prop} {m : Machine P}
    (h : R.ReachedOver now K m) : R.ReachedOver False K m :=
  ⟨h.1.mono (fun _ at_ => at_.elim .inl fun h => h.1.elim) (fun _ _ _ at_ => at_), h.2⟩

/-- A machine passed on the way to a reached one is reached. -/
theorem ReachedOver.earlier {R : SeqRun C P Ty} {now : Prop} {K : Machine P → Prop} {m₀ m : Machine P}
    (h : R.ReachedOver now K m) (reach : R.At m₀) (path : R.Passes m₀ m) : R.ReachedOver now K m₀ := by
  have before : ∀ u, R.StrictlyBefore m₀ u → R.StrictlyBefore m u :=
    fun u ⟨start, v, src, step, rest⟩ => ⟨start, v, src, step, Passes.trans rest path⟩
  refine ⟨h.1.mono ?_ fun u src v ⟨start, step, rest⟩ => ⟨start, step, Passes.trans rest path⟩,
    h.2.2.2.2.1.inclusive h.2.1 m₀ reach path, reach, h.2.2.2.1,
    fun u v src start step rest => h.2.2.2.2.1 u v src start step (Passes.trans rest path), h.2.2.2.2.2⟩
  rintro u (old | ⟨here, rfl⟩)
  · exact .inl (before u old)
  · cases path with
    | refl => exact .inr ⟨here, rfl⟩
    | step _ v _ src step rest => exact .inl ⟨reach, v, src, step, rest⟩

theorem ReachedWith.earlier {R : SeqRun C P Ty} {K : Machine P → Prop} {m₀ m : Machine P}
    (h : R.ReachedWith K m) (reach : R.At m₀) (path : R.Passes m₀ m) : R.ReachedWith K m₀ :=
  ReachedOver.earlier h reach path

/-- A source before a machine is ready to step: its row, its facts and those
of its own past are among what the machine's history holds. -/
theorem ReachedOver.passed {R : SeqRun C P Ty} {now : Prop} {K : Machine P → Prop} {m₀ v m : Machine P}
    {src : StepSource} (h : R.ReachedOver now K m) (reach : R.At m₀)
    (step : R.Goes m₀ src v) (rest : R.Passes v m) : R.ReachedWith K m₀ := by
  have path : R.Passes m₀ m := .step _ _ _ src step rest
  have old := h.earlier reach path
  refine ⟨h.1.mono ?_ fun u src v ⟨start, step, rest⟩ => ⟨start, step, Passes.trans rest path⟩, old.2⟩
  rintro u (⟨start, w, src', first, later⟩ | ⟨_, rfl⟩)
  · exact .inl ⟨start, w, src', first, Passes.trans later path⟩
  · exact .inl ⟨reach, v, src, step, rest⟩

/-- The machine a step to a reached one is taken from is reached. -/
theorem ReachedOver.before {R : SeqRun C P Ty} {now : Prop} {K : Machine P → Prop} {m m' : Machine P}
    {src : StepSource} (h : R.ReachedOver now K m') (reach : R.At m)
    (step : R.Goes m src m') : R.ReachedWith K m :=
  h.passed reach step (.refl _)

/-- What the start has and each step between reached machines keeps holds at
a reached machine. A step's source is ready to step; of its destination only
the arrival is given. -/
theorem ReachedOver.invariant {R : SeqRun C P Ty} {now : Prop} {K : Machine P → Prop} {m : Machine P}
    (h : R.ReachedOver now K m) (Q : Machine P → Prop) (start : Q (Machine.start R.code))
    (keep : ∀ (m₁ m₂ : Machine P) (src : StepSource), R.ReachedWith K m₁ → R.ReachedOver False K m₂ → Q m₁ →
      R.Goes m₁ src m₂ → Q m₂) : Q m := by
  refine h.2.2.1.invariant (fun x => (∃ now', R.ReachedOver now' K x) → Q x) (fun _ => start) ?_ ⟨now, h⟩
  rintro m₁ m₂ src path old step ⟨_, after⟩
  have here := after.before path step
  exact keep m₁ m₂ src here after.landed (old ⟨_, here⟩) step

/-- The same where each destination is a source as well. -/
theorem ReachedWith.along {R : SeqRun C P Ty} {K : Machine P → Prop} {m : Machine P}
    (h : R.ReachedWith K m) (Q : Machine P → Prop) (start : Q (Machine.start R.code))
    (keep : ∀ (m₁ m₂ : Machine P) (src : StepSource), R.ReachedWith K m₁ → R.ReachedWith K m₂ → Q m₁ →
      R.Goes m₁ src m₂ → Q m₂) : Q m := by
  refine h.2.2.1.invariant (fun x => R.ReachedWith K x → Q x) (fun _ => start) ?_ h
  intro m₁ m₂ src path old step after
  have here := ReachedOver.before after path step
  exact keep m₁ m₂ src here after (old here) step

/-- Frame `f` of `m` has a map of what its target identities stand for under
which the state on entry to its node reads below them, and the key sets its
references depend on are those the analysis holds of them or its arguments'
(`frameShared`). -/
def SharesAt (R : SeqRun C P Ty) (m : Machine P) (frames : List (Frame P)) (f : Frame P) : Prop :=
  ∃ fn j b a G, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    frameShared R.tc (R.val m f) m.store (R.rootTy frames m.store) b f.act G a

/-- The invariant beside `AllAgree` of a machine of a realized run: while the
execution has not ended, every frame of every strand, the frames that wait on
calls and those of a strand that owes releases among them, has a map of what
its target identities stand for (`SharesAt`). -/
def AllShare (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  m.ended = none → ∀ s st, m.strand? s = some st → ∀ f ∈ st.frames,
    R.SharesAt m st.frames f

/-- Frame `g`, of body `b`, is inside the statement that binds `x`. -/
def OpenIn (R : SeqRun C P Ty) (g : Frame P) (b : Body Ty) (x : String) : Prop :=
  ∃ fn j, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.hasAtomic = true ∧
    (b.opensOnEntry[j]?).bind id = some (some x)

/-- A statement binding of a frame of `m` holds a reference to the whole state
of `o` and is declared a reference to type `t`. -/
def StateNamed (R : SeqRun C P Ty) (m : Machine P) (o : ObjId) (t : Ty) : Prop :=
  ∃ y ∈ m.strands, ∃ g ∈ y.frames, ∃ fn j b x, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
    x ∈ b.atomicBinders ∧ m.store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩) ∧ b.decl? x = some (t, .ref)

/-- In store `s` the state of each object of `objects` has its type under
`types`, where a frame of `frames` is inside a statement, but at the places
`holes` and those the frames above that one write on their return. -/
def StackStatesFit (R : SeqRun C P Ty) (types : ObjId → Ty → Prop) (s : Store) (frames : List (Frame P))
    (objects : List ObjId) (holes : List Place) : Prop :=
  ∀ younger g older, frames = younger ++ g :: older → (∃ b x, OpenIn R g b x) → ∀ o ∈ objects,
    ∃ t, types o t ∧ holdsFitExcept R.tc s t ⟨.state o, []⟩ (holes ++ younger.flatMap (·.dests)) = true

/-- A strand that is read-only is inside statements on read-only handles only,
where the header each guard takes effect with is its statement's. -/
def HeaderFit (R : SeqRun C P Ty) (frames : List (Frame P)) (readOnly : Bool) : Prop :=
  R.HeadersReadOnly → readOnly = true →
    ∀ g ∈ frames, ∀ b x, OpenIn R g b x → b.readsOnly R.tc x = true

/-- The state of every object a strand holds has the type of the statement
bindings that name it (`StateNamed`), but at the places the frames called from
inside the statement write on their return and the place the outcome of a host call the strand waits on goes to, and the
strand is read-only only as its statement's handle is. -/
def OpenFit (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, StackStatesFit R (R.StateNamed m) m.store y.frames y.holding y.awaited ∧ HeaderFit R y.frames y.readOnly

/-- The binding `x` of the entry's caller. -/
abbrev _root_.Kernel.callerRoot (x : String) : Root := .binding ([], 0) x

/-- What a stack keeps of the caller's storage: the frame the strand began
with returns to no place, and where the strand is the root context each
binding of the caller holds a value of its type but at the places `holes` and
those the frames write on their return; the root context keeps a frame. -/
structure CallerKept (R : SeqRun C P Ty) (s : Store) (root : Prop) (frames : List (Frame P)) (holes : List Place) :
    Prop where
  bottom : ∀ k, frames.getLast? = some k → k.dests = []
  fit : frames ≠ [] → root → ∀ x t, R.nodeOf.callerTy (callerRoot x) = some t →
    holdsFitExcept R.tc s t ⟨callerRoot x, []⟩ (holes ++ frames.flatMap (·.dests)) = true
  framed : root → frames ≠ []

/-- Every strand keeps the caller's storage, but at the place the outcome of a
host call it waits on goes to. -/
def CallerFit (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, CallerKept R m.store (y.id = []) y.frames y.awaited

/-- Both invariants hold of `m` and of every machine a run from the start
passed on its way to `m`, and the states its strands hold have their
statements' types there (`OpenFit`), as the storage of the entry's caller has
its (`CallerFit`). A fact of the run whose proof needs
agreement at an earlier machine is proved by induction on it. The fit of the
states and of the caller's storage is part of the run itself: that a host
call's writes keep it rests on
what a call's arguments select, which is proved from the fit at the call.
The step obligations only pass it on: a frame that waits keeps what its
return needs in `AllAgree` itself (`PendingHeld`). -/
inductive AgreedRun (R : SeqRun C P Ty) : Machine P → Prop
  | start {here : R.At (Machine.start R.code)} : R.AllAgree (Machine.start R.code) → R.AllShare (Machine.start R.code) →
      AgreedRun R (Machine.start R.code)
  | step {m m' : Machine P} (src : StepSource) : AgreedRun R m → R.Goes m src m' →
      R.AllAgree m' → R.AllShare m' → R.OpenFit m' ∧ R.CallerFit m' → AgreedRun R m'

theorem AgreedRun.agree {R : SeqRun C P Ty} {m : Machine P} (h : R.AgreedRun m) : R.AllAgree m := by
  cases h <;> assumption

theorem AgreedRun.share {R : SeqRun C P Ty} {m : Machine P} (h : R.AgreedRun m) : R.AllShare m := by
  cases h <;> assumption

theorem AgreedRun.fits {R : SeqRun C P Ty} {m : Machine P} (h : R.AgreedRun m) : R.OpenFit m := by
  cases h with
  | start _ _ =>
    intro y hy
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    exact ⟨fun _ _ _ _ _ _ ho => (by cases ho), fun _ set => (by cases set)⟩
  | step _ _ _ _ _ fits => exact fits.1

/-- Evidence available on crossing this particular edge, before the
destination supplies a row or answers. -/
structure Edge (R : SeqRun C P Ty) (m : Machine P) (src : StepSource) (n : Machine P) : Prop where
  captures : R.Carries m src n
  arrived : R.Arrived n
  entries : R.EntryNodes n
  live : n.statementsLive

theorem ReachedWith.edge {R : SeqRun C P Ty} {m n : Machine P} {src : StepSource}
    (h : R.Reached n) (reach : R.At m)
    (step : R.Goes m src n) : R.Edge m src n :=
  ⟨capturesKept_of_realizes h.1 ⟨reach, step, .refl _⟩, ReachedOver.arrived h, h.entryNodes, h.statementsLive⟩

/-- A step of strand `s`, which is `st`, from a reached machine at which both
invariants hold, as at every machine before it (`AgreedRun`). The destination
needs only its entry witnesses and liveness, independent of its outgoing row. -/
def StepFrom (R : SeqRun C P Ty) (m : Machine P) (s : StrandId) (st : Strand P) (m' : Machine P) : Prop :=
  R.Reached m ∧ R.AllAgree m ∧ m.strand? s = some st ∧ stepBy R.code R.env m s = some m' ∧ R.AllShare m ∧
    R.AgreedRun m ∧ R.Edge m (.strand s) m' ∧ R.Goes m (.strand s) m'

/-- Such a step moves the frame of its strand on. -/
theorem StepFrom.goes_on {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (h : R.StepFrom m s st m') : ¬ R.Stays m m' (.strand s) s st :=
  h.1.2.2.1.goes_on h.2.2.2.1 h.2.2.1

theorem StepFrom.goes {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (h : R.StepFrom m s st m') : R.Goes m (.strand s) m' :=
  h.2.2.2.2.2.2.2

theorem StepFrom.edge {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (h : R.StepFrom m s st m') : R.Edge m (.strand s) m' :=
  h.2.2.2.2.2.2.1

theorem StepFrom.entryNodes {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (h : R.StepFrom m s st m') : R.EntryNodes m' :=
  h.edge.entries

theorem StepFrom.carries {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (h : R.StepFrom m s st m') : R.Carries m (.strand s) m' :=
  h.edge.captures

theorem StepFrom.next_live {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (h : R.StepFrom m s st m') : m'.statementsLive :=
  h.edge.live

/-- Structural facts do not need the next row's machine facts. -/
theorem StepFrom.next_reached {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (h : R.StepFrom m s st m') : R.Arrived m' :=
  h.edge.arrived

/-- The running frame of a machine at which `AllShare` holds has a map under
which it and the state on entry to its node share what they name. -/
theorem shares_of_running {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {fn j : Nat} {a : AState Ty} (hsh : R.AllShare m)
    (hrun : R.Running m s st f) (hp : R.nodeOf f.point = some (fn, j))
    {b : Body Ty} (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    ∃ G, frameShared R.tc (R.val m f) m.store (R.rootTy st.frames m.store) b f.act G a := by
  unfold SeqRun.Running at hrun
  obtain ⟨_, hend, hs, _, _, rest, hfr⟩ := hrun
  have hf : f ∈ st.frames := by
    rw [hfr]
    exact List.mem_cons_self
  obtain ⟨fn', j', b', a', G, hp', hb', ha', hG⟩ := hsh hend s st hs f hf
  rw [hp] at hp'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
  obtain rfl := Option.some.inj (hb'.symm.trans hb)
  rw [ha] at ha'
  obtain rfl := Option.some.inj ha'
  exact ⟨G, hG⟩

/-- The realized run with every machine's frames valued as at machine `m`: a
statement about the machine just after a row (`Machine.afterRow`), which no
run reaches, judges its frames under the valuation of the step's own machine.
-/
def valuedAt (R : SeqRun C P Ty) (m : Machine P) : SeqRun C P Ty :=
  { R with val := fun _ g => R.val m g }

end SeqRun

end

/-! ## The valuation across a step

A frame's agreement reads the valuation only through the locations of the
references the state holds valid (`holderSelected`). A realized run's step
carries the valuation of the first frame of each strand, and of a frame a
call leaves waiting, to one under which each variable the frame's node may
rebind, as a loop head may, still has a location that selects what it holds,
and keeps the value of every other valid reference's symbols
(`CapturesCarried`); it keeps every symbol of a frame that waits before and
after it (`CapturesKept`). So agreement under the valuation of the machine a
step starts from gives agreement under the next machine's, and the statements
about the machine just after a row (`RowEventsAgree`, `SuspendedFramesAgree`)
are stated under the former. -/

section
variable {Ty : Type} [DecidableEq Ty]

/-- A frame that agrees with a state under one valuation agrees with it under
another that carries it (`CapturesCarried`): a variable the state holds valid
that may be rebound has a location that selects what it holds under the
first, so under the second, and every other variable's locations name symbols
whose values the second keeps. -/
theorem frameAgrees_of_carried {tc : TypeCells Ty} {v w : Valuation} {store : Store} {trace : History}
    {rootTy : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty}
    {rb : List String} (hc : CapturesCarried tc rb a v w store act)
    (h : frameAgrees tc v store trace rootTy b act holes releasing a = true) :
    frameAgrees tc w store trace rootTy b act holes releasing a = true := by
  unfold frameAgrees at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, List.all_eq_true.mpr ?_⟩
  intro x hx
  have hr := List.all_eq_true.mp h.2 x hx
  cases hinv : x.invalid with
  | some _ => simp
  | none =>
    obtain ⟨hreb, hkeep⟩ := hc x hx hinv
    simp only [hinv, Option.isSome_none, Bool.false_or] at hr ⊢
    cases he : store.root? (.binding act x.name) with
    | none => simp [he] at hr
    | some held =>
      cases hs : held.targets with
      | none => simp [he, hs] at hr
      | some ts =>
        simp only [he, hs, Bool.and_eq_true] at hr ⊢
        refine ⟨⟨⟨?_, hr.1.1.2⟩, hr.1.2⟩, hr.2⟩
        by_cases hm : x.name ∈ rb
        · have hsel := hreb hm ⟨v, by simp only [holderSelected, he, hs]; exact hr.1.1.1⟩
          simpa only [holderSelected, he, hs] using hsel
        · have heq : x.targets.any (fun l => locHolds tc w store act l ts held.base) =
              x.targets.any (fun l => locHolds tc v store act l ts held.base) := by
            apply own_any_congr
            intro l hl
            apply locHolds_congr
            intro i hi
            exact (hkeep hm).1 l hl i (Loc.mem_syms_of_known hi)
          rw [heq]
          exact hr.1.1.1

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Across a step of a realized run, the first frame of a strand that agrees
with the state on entry to its node under the valuation the frame of its
activation had in the machine the step starts from agrees with it under the
next machine's valuation (`CapturesKept`, `frameAgrees_of_carried`). -/
theorem frameAgrees_of_capturesKept {R : SeqRun C P Ty}
    {m m' : Machine P} {s t t' : StrandId} {st st' : Strand P} {g g' : Frame P} {rest : List (Frame P)}
    (hreal : R.Carries m (.strand s) m')
    (hreach : R.At m) (hstep : R.Goes m (.strand s) m')
    (hst : m.strand? t = some st) (hg : g ∈ st.frames) (hst' : m'.strand? t' = some st')
    (hfr : st'.frames = g' :: rest) (hact : g'.act = g.act) {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (hn : R.nodeOf g'.point = some (fn, j)) (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a)
    {trace : History} {rootTy : Root → Option Ty} {holes releasing : List Place}
    (h : frameAgrees R.tc (R.val m g) m'.store trace rootTy b g'.act holes releasing a = true) :
    frameAgrees R.tc (R.val m' g') m'.store trace rootTy b g'.act holes releasing a = true := by
  rcases (capturesKept_step m m' s hreal t t' st st' g g' hreach hstep hst hg hst' hact).1 rest hfr with
    ⟨_, same⟩ | carried
  · rw [same]
    exact h
  · exact frameAgrees_of_carried (carried fn j b a hn hb (Realized.ins_of_stateAt hb ha)).1 h

namespace SeqRun

/-- A frame agrees at machine `x` under the valuations of machine `m`
(`valuedAt`) exactly when it agrees at a machine `y` of `x`'s store and trace,
where `y` gives the frame `m`'s valuation. -/
theorem frameAgreesAt_valuedAt {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {R : SeqRun C P Ty} {m x y : Machine P} {frames : List (Frame P)} {g : Frame P}
    {holes releasing : List Place} (hs : y.store = x.store) (ht : y.trace = x.trace) (hv : R.val y g = R.val m g) :
    (R.valuedAt m).FrameAgreesAt x frames g holes releasing ↔ R.FrameAgreesAt y frames g holes releasing := by
  unfold FrameAgreesAt valuedAt
  rw [hs, ht, hv] <;> exact Iff.rfl

/-- A frame that waits covers, and keeps apart, what the frame above it may
write at machine `x` under the valuations of machine `m` exactly when it does
at a machine `y` of `x`'s store: the clause reads no valuation
(`waitsHeld`). -/
theorem waitsHeldAt_valuedAt {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {R : SeqRun C P Ty} {m x y : Machine P} {g above : Frame P}
    (hs : y.store = x.store) :
    (R.valuedAt m).WaitsHeldAt x g above ↔ R.WaitsHeldAt y g above := by
  unfold WaitsHeldAt valuedAt
  rw [hs] <;> exact Iff.rfl

/-- The pending places of a frame that waits are held at machine `x` under
the valuations of machine `m` exactly when they are at a machine `y` of `x`'s
store: the clause reads no valuation (`PendingHeld`). -/
theorem pendingHeld_valuedAt {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {R : SeqRun C P Ty} {m x y : Machine P} {g above : Frame P} {rest : List (Frame P)}
    {holes : List Place} (hs : y.store = x.store) :
    (R.valuedAt m).PendingHeld x g rest holes above ↔ R.PendingHeld y g rest holes above := by
  unfold PendingHeld valuedAt
  rw [hs] <;> exact Iff.rfl

/-- The frames that wait agree at machine `x` under the valuations of machine
`m` exactly when they agree at a machine `y` of `x`'s store and trace that
gives each of them `m`'s valuation, as a step keeps a waiting frame's
(`CapturesKept`). -/
theorem suspendedAgree_valuedAt {R : SeqRun C P Ty} {m x y : Machine P} {frames : List (Frame P)}
    (hs : y.store = x.store) (ht : y.trace = x.trace) :
    ∀ (holes : List Place) (above : Frame P) (callers : List (Frame P)),
      (∀ g ∈ callers, R.val y g = R.val m g) →
      ((R.valuedAt m).SuspendedAgree x frames holes above callers ↔ R.SuspendedAgree y frames holes above callers)
  | _, _, [], _ => by simp [SuspendedAgree]
  | holes, above, g :: rest, hv => by
    simp only [SuspendedAgree]
    rw [frameAgreesAt_valuedAt hs ht (hv g List.mem_cons_self), waitsHeldAt_valuedAt hs,
      pendingHeld_valuedAt hs, suspendedAgree_valuedAt (frames := frames) hs ht _ g rest (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))]

end SeqRun

end

/-! ## The invariant -/

/-- Every machine of a realized run agrees with the analysis at every frame
of every strand (`Realized.AllAgree`). Part L4's block Z (#814) proves it
from the obligations below (`framesAgree_of_obligations`). -/
def FramesAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P),
    R.premises m → R.AllAgree m

/-! ## The statements between the obligations -/

/-- Block D (#817): a realized row's events take a running frame that agrees
with the state on entry to its node to the machine after the events, where
it agrees with the state after the node, but at the place the step's control
writes later (`Control.pendingDest`) and the places it releases
(`Control.releasedPlaces`), under the valuation of the step's machine: the
machine after the row is no machine a run reaches, and the step carries the
valuation the agreement reads to the next machine's (`CapturesKept`,
`frameAgrees_of_capturesKept`, `EdgeKeepsAgreement`). A begin defers only
the new binder's content fit until the guard can read it [SHARE-3]. -/
def RowEventsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (node : Node Ty) (a o : AState Ty) (store : Store)
    (evs : List RowEvent) (ctl : Control P),
    R.Reached m → R.Running m s st f → R.nodeOf f.point = some (fn, j) →
    R.prog[fn]? = some b → b.nodes[j]? = some node →
    R.stateAt fn j = some a → R.outAt fn j = some o →
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true →
    R.result m st f = .ok store evs ctl →
    frameAgrees R.tc (R.val m f) store (m.afterRow s store evs).trace (R.rootTy st.frames store) b f.act
      ctl.pendingDest ctl.releasedPlaces o (ctl.waitingBinder node) = true

/-- Block D: `RowEventsAgree` with the running frame's map of what its target
identities stand for on entry to the row and the key sets its holders depend
on (`frameShared`), which a reached machine's second invariant gives
(`Realized.AllShare`), and with both invariants at every machine before the
row (`Realized.AgreedRun`), from which the shape of a state open on the row's
entry follows. Block D's parts prove this form (`rowEventsAgree_of_obligations`), and the derivations of the step
obligations take it with the hypotheses from `SeqRun.StepFrom`;
`rowEventsAgree_of_shared` gives `RowEventsAgree` back once every reached
machine has such a run. -/
def RowEventsAgreeShared : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (node : Node Ty) (a o : AState Ty) (store : Store)
    (evs : List RowEvent) (ctl : Control P),
    R.Reached m → R.Running m s st f → R.nodeOf f.point = some (fn, j) →
    R.prog[fn]? = some b → b.nodes[j]? = some node →
    R.stateAt fn j = some a → R.outAt fn j = some o →
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true →
    (∃ G, frameShared R.tc (R.val m f) m.store (R.rootTy st.frames m.store) b f.act G a) →
    R.AgreedRun m →
    R.result m st f = .ok store evs ctl →
    frameAgrees R.tc (R.val m f) store (m.afterRow s store evs).trace (R.rootTy st.frames store) b f.act
      ctl.pendingDest ctl.releasedPlaces o (ctl.waitingBinder node) = true

/-- `RowEventsAgree` from its form with the map of target identities and the
run before the row, where both invariants hold along the run to every reached
machine: the running frame's map is `AllShare`'s. The release block reads `RowEventsAgree` at reached machines
(`Realized.ReachableFrames`), and the final composition gives it so. -/
theorem rowEventsAgree_of_shared (row : RowEventsAgreeShared)
    (history : ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P),
      R.Reached m → R.AgreedRun m) :
    RowEventsAgree := by
  intro C P Ty _ _ R m s st f fn j b node a o store evs ctl hr hrun hp hb hn ha ho hag hok
  exact row C P Ty R m s st f fn j b node a o store evs ctl hr hrun hp hb hn ha ho hag
    (SeqRun.shares_of_running (history C P Ty R m hr).share hrun hp hb ha) (history C P Ty R m hr) hok

/-! ## Block D, the row and its obligations

A row has one access per instruction before its finish. A write and its
possible binding are one transition. The event list therefore has two
different indices, the record index used by the trace and the access index
used by the static judgment. -/

/-- `rowStoreBefore` of any row: the store after the first `n` accesses of
`start`, run from `entry` [EXEC-5]. -/
def Row.storeBefore {P : Type} (r : StrandReach) (point : P) (start : Row P) (entry : Store) (n : Nat) :
    Option Store :=
  if n == 0 then some entry
  else
    let prefixRow := Row.beforeAccess point n start
    match execRow r prefixRow entry [] with
    | .ok s _ _ => some s
    | .stuck _ => none

/-- Whether each access of a row is its node's: at a place the static access
at its index selects (`accessesMatch`), its written place as resolved then
(`accessesHeld`), with the sources of the references the events form
(`rowSources`), and leaving what its event writes (`writesMatchSources`). A
reference an access writes is not judged here: the row's records say which it
is (`RowRun.records`). -/
def rowCompared {P Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (prog : OwnProgram Ty)
    (nodeOf : NodeMap P Ty) (frames : List (Frame P)) (val : Valuation) (entry : Store) (act : ActId)
    (before : Nat → Option Store) (st0 : AState Ty) (evs : List (Ev Ty)) (events : List RowEvent)
    (ctl : Control P) : Bool :=
  accessesHeld c val entry before (stackRootTy prog nodeOf frames) act events
      (nodeAccesses (keyWidths val) c st0 evs) &&
    accessesMatch c.tc val entry before act ctl.pendingDest (RowEvent.accesses events)
      (nodeAccesses (keyWidths val) c st0 evs) &&
    rowSources c prog val entry (stackRootTy prog nodeOf frames) act before ⟨st0, 0, 0, []⟩ evs &&
    writesMatchSources (keyWidths val) c before (RowEvent.accesses events) st0 evs ctl

/-- A row of a realized run up to a cut between two events of its node: the
data, and what holds of the accesses made, whether the row completes
(`RowWhole`) or stops after the cut. `whole` is the program's node and `node`
the same node with the events made alone. `start` is the row up to the cut:
it makes the accesses made and ends, so `result` says that it runs, and
nothing says that the row of the frame's point does. `store`, `events` and
`output` are those at the cut.

What is known of the accesses made: `compared`, each is its node's;
`records`, the references recorded are those the node forms, in order; and
`claims`, a claim stored no reference. A begin is its node's one event, so a row that made one is
whole (`begun`). It says that its machine is reached (`runs`), and nothing of
the facts of the machines passed, since a proof of those facts runs a row
too. -/
structure RowRun (C P Ty : Type) [Code C P] [DecidableEq Ty] where
  R : SeqRun C P Ty
  m : Machine P
  strand : StrandId
  st : Strand P
  f : Frame P
  fn : Nat
  j : Nat
  b : Body Ty
  whole : Node Ty
  node : Node Ty
  input : AState Ty
  output : AState Ty
  start : Row P
  store : Store
  events : List RowEvent
  ctl : Control P
  runs : R.ReachedWith (fun _ => True) m
  running : R.Running m strand st f
  point : R.nodeOf f.point = some (fn, j)
  body : R.prog[fn]? = some b
  atWhole : b.nodes[j]? = some whole
  within : node.evs <+: whole.evs
  state : R.stateAt fn j = some input
  leaves : output = node.evs.foldl (fun s e => (evStep (ctxAt R.tc (R.pr fn) b j) s e).1) input
  result : execRow st.reach start m.store [] = .ok store events ctl
  compared : rowCompared (ctxAt R.tc (R.pr fn) b j) R.prog R.nodeOf st.frames (R.val m f) m.store f.act
    (start.storeBefore st.reach f.point m.store) input node.evs events ctl = true
  records : atomicBindingRecorded f.act node.evs store events = true ∧
    matchRefRecords R.tc (R.val m f) m.store f.act
      (atomicBindMatches f.act node.evs)
      (nodeCaptures (ctxAt R.tc (R.pr fn) b j) (R.val m f) f.act (start.storeBefore st.reach f.point m.store)
        input node.evs) events = true
  claims : ∀ a value, RowEvent.access a value ∈ events → a.claim = true → (value.bind Held.targets).isNone = true
  begun : node.beginsAtomic = true → whole = node ∧ start = Code.rowAt R.code f.point f.act

/-- `RowRun` with the facts of the machines passed, the running frame's
agreement and sharing on entry, and both invariants at the machines before the
row. `apart` says that no statement binding of the activation names a state a
parameter was passed, and `contents` that between the row's accesses the values
of the frozen objects fit the types their handles name. -/
structure RowContext (C P Ty : Type) [Code C P] [DecidableEq Ty] extends RowRun C P Ty where
  reached : R.Reached m
  runs := reached.bare
  apart : ∀ (x : String) (t : Ty) (mode : BindMode) (v : Held) (q : Place) (o : ObjId), (x, t, mode) ∈ b.params →
    m.store.root? (.binding f.act (entryName x)) = some v →
    (mode = .ref ∧ (q ∈ v.targets.getD [] ∨ v.basePlace = some q)) ∨ q ∈ v.selectors → q.root = .state o →
    b.stateApart f.act m.store o = true
  agrees : frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] input = true
  shared : ∃ G, frameShared R.tc (R.val m f) m.store (R.rootTy st.frames m.store) b f.act G input
  history : R.AgreedRun m
  contents : ∀ {row : Row P} {s : Store} {es : List RowEvent}, RowPrefix st.reach start m.store row s es →
    FrozenFits R.tc (R.rootTy st.frames s) s

/-- A row that completed: every event of its node was made, by the row of the
frame's point. -/
structure RowWhole (C P Ty : Type) [Code C P] [DecidableEq Ty] extends RowRun C P Ty where
  full : whole = node
  starts : start = Code.rowAt R.code f.point f.act

/-- A completed row with the running frame's agreement and sharing. -/
structure RowDone (C P Ty : Type) [Code C P] [DecidableEq Ty] extends RowContext C P Ty, RowWhole C P Ty

/-- The data and hypotheses of `RowEventsAgreeShared` that say what the
step ran, before its conclusion: every one but the facts of the machines
passed and the running frame's agreement and sharing on entry, which
`StepRowContext` adds. `StepRow.whole` gives the
completed row. -/
structure StepRow (C P Ty : Type) [Code C P] [DecidableEq Ty] where
  R : SeqRun C P Ty
  m : Machine P
  strand : StrandId
  st : Strand P
  f : Frame P
  fn : Nat
  j : Nat
  b : Body Ty
  node : Node Ty
  input : AState Ty
  output : AState Ty
  store : Store
  events : List RowEvent
  ctl : Control P
  runs : R.ReachedWith (fun _ => True) m
  running : R.Running m strand st f
  point : R.nodeOf f.point = some (fn, j)
  body : R.prog[fn]? = some b
  atNode : b.nodes[j]? = some node
  state : R.stateAt fn j = some input
  out : R.outAt fn j = some output
  result : R.result m st f = .ok store events ctl

/-- Exactly the data and hypotheses of `RowEventsAgreeShared`, before its
conclusion. -/
structure StepRowContext (C P Ty : Type) [Code C P] [DecidableEq Ty] extends StepRow C P Ty where
  reached : R.Reached m
  runs := reached.bare
  agrees : frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] input = true
  shared : ∃ G, frameShared R.tc (R.val m f) m.store (R.rootTy st.frames m.store) b f.act G input
  history : R.AgreedRun m

/-- The machine a row runs from is reached, whatever is known of the machines
passed. -/
theorem RowRun.reached {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowRun C P Ty) :
    d.R.ReachedWith (fun _ => True) d.m :=
  d.runs

theorem StepRow.reached {C P Ty : Type} [Code C P] [DecidableEq Ty] (s : StepRow C P Ty) :
    s.R.ReachedWith (fun _ => True) s.m :=
  s.runs

/-- The part of the second invariant that speaks of the targets alone. -/
theorem RowContext.shares {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) :
    ∃ G, targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true :=
  d.shared.imp fun _ h => h.1

instance {C P Ty : Type} [Code C P] [DecidableEq Ty] : Coe (RowContext C P Ty) (RowRun C P Ty) :=
  ⟨RowContext.toRowRun⟩

instance {C P Ty : Type} [Code C P] [DecidableEq Ty] : Coe (RowWhole C P Ty) (RowRun C P Ty) :=
  ⟨RowWhole.toRowRun⟩

instance {C P Ty : Type} [Code C P] [DecidableEq Ty] : Coe (RowDone C P Ty) (RowContext C P Ty) :=
  ⟨RowDone.toRowContext⟩

instance {C P Ty : Type} [Code C P] [DecidableEq Ty] : Coe (RowDone C P Ty) (RowWhole C P Ty) :=
  ⟨RowDone.toRowWhole⟩

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- An access between a prefix and a continuation of this very execution. -/
structure RowAccess (d : RowRun C P Ty) where
  row : Row P
  before : Store
  prior : List RowEvent
  access : Access
  added : List RowEvent
  next : Row P
  after : Store
  path : RowPrefix d.st.reach d.start d.m.store row before prior
  advance : RowAdvance d.st.reach row before access added next after
  rest : execRow d.st.reach next after (prior ++ added) = .ok d.store d.events d.ctl

omit [Code C P] [DecidableEq Ty] in
/-- A place with a declared type is of no frozen value. -/
theorem SeqRun.unfrozen_of_type {R : SeqRun C P Ty} {frames : List (Frame P)} {s : Store} {q : Root}
    {t : Ty} (h : R.rootTy frames s q = some t) : q.isFrozen = false := by
  cases q with
  | frozen o => cases h
  | _ => rfl

omit [Code C P] [DecidableEq Ty] in
theorem SeqRun.unfrozen_of_address {R : SeqRun C P Ty} {tc : TypeCells Ty} {frames : List (Frame P)}
    {s u : Store} {q : Place} {t : Ty} (h : RowEdit.addressTy tc s (R.rootTy frames u) q = some t) :
    q.root.isFrozen = false := by
  unfold RowEdit.addressTy at h
  cases e : R.rootTy frames u q.root with
  | none => simp [e] at h
  | some u => exact SeqRun.unfrozen_of_type e

/-- Only a read is made at a place of a frozen value [SHARE-1]. -/
theorem RowAdvance.unfrozen {r : StrandReach} {row next : Row P} {s t : Store} {a : Access}
    {added : List RowEvent} (h : RowAdvance r row s a added next t) (k : a.kind ≠ .read) :
    a.place.root.isFrozen = false := by
  have adm : a.admitted r.writeHolding = true := by
    cases h with
    | read ha _ _ => exact absurd (by rw [ha]) k
    | consume ha hd _ _ => exact (Bool.and_eq_true_iff.mp hd).2
    | write ha hd _ => exact (Bool.and_eq_true_iff.mp hd).2
    | claim ha hd _ _ _ => exact (Bool.and_eq_true_iff.mp hd).2
  cases e : a.place.root with
  | frozen o => simp [Access.admitted, e, k] at adm
  | _ => rfl

theorem RowAccess.unfrozen {d : RowRun C P Ty} (x : RowAccess d) (k : x.access.kind ≠ .read) :
    x.access.place.root.isFrozen = false :=
  x.advance.unfrozen k

/-- An access changes nothing, or is at a place of no frozen value. -/
theorem RowAccess.unmoved_or_unfrozen {d : RowRun C P Ty} (x : RowAccess d) :
    x.before = x.after ∨ x.access.place.root.isFrozen = false := by
  by_cases k : x.access.kind = .read
  · exact .inl (x.advance.read_store k).symm
  · exact .inr (x.unfrozen k)

theorem Access.not_read {a : Access} (h : a.writes = true) : a.kind ≠ .read := by
  intro k
  simp [Access.writes, k] at h

/-- The number of bytes each key has in the step, which its accesses read
one by one (`keyAccesses`). -/
abbrev RowRun.widths (d : RowRun C P Ty) : ReadWidths := keyWidths (d.R.val d.m d.f)

/-- The access index counts only accesses. In the static list it falls
inside the event after `pre`, at the offset given by `left`. The access is at
a place a location of that static access selects (`accessMatches`), and at
its written place as the step resolves it after the records before it
(`accessHeld`), both in the store before the access, a reference parameter's
root in the store on entry [REF-1, EXEC-5]. -/
def RowAccess.Matched {d : RowRun C P Ty} (x : RowAccess d) : Prop :=
  let c := ctxAt d.R.tc (d.R.pr d.fn) d.b d.j
  ∃ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty))
      (left : List (SAccess Ty)) (sa : SAccess Ty) (right : List (SAccess Ty)),
    d.node.evs = pre ++ e :: post ∧
    evAccesses d.widths c (pre.foldl (fun s ev => (evStep c s ev).1) d.input) pre.length e = left ++ sa :: right ∧
    (RowEvent.accesses x.prior).length = (nodeAccesses d.widths c d.input pre).length + left.length ∧
    accessMatches d.R.tc (d.R.val d.m d.f) d.m.store x.before d.f.act d.ctl.pendingDest x.access sa = true ∧
    accessHeld c (d.R.val d.m d.f) d.m.store x.before (d.R.rootTy d.st.frames x.before) d.f.act x.prior x.access sa = true

/-- A binding in the records of one access, or in a suffix. -/
def BindsRoot (r : Root) (es : List RowEvent) : Prop :=
  ∃ ts base, RowEvent.refBind r ts base ∈ es

def RowRun.context (d : RowRun C P Ty) : Ctx Ty :=
  ctxAt d.R.tc (d.R.pr d.fn) d.b d.j

def RowRun.snapshot (d : RowRun C P Ty) : Nat → Option Store :=
  d.start.storeBefore d.st.reach d.f.point d.m.store

def RowRun.captures (d : RowRun C P Ty) (pre : List (Ev Ty)) : CaptureState Ty :=
  capturesThrough d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input pre

/-- The types of roots written place `p` is judged at in store `s`, after the
records `prior` of the row (`RowEdit.writtenTy`). -/
def RowRun.typesAfter (d : RowRun C P Ty) (s : Store) (prior : List RowEvent) (p : RPlace Ty) : Root → Option Ty :=
  RowEdit.writtenTy d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act
    (boundSoFar d.f.act prior) (boundSelectors d.f.act prior) p

/-- The same with the bindings the events before captured. -/
def RowRun.typesIn (d : RowRun C P Ty) (s : Store) (a : CaptureState Ty) (p : RPlace Ty) : Root → Option Ty :=
  RowEdit.writtenTy d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act a.refs a.selectors p

/-- An actual prefix ending between events. Two consecutive events may
have the same access count. Neither their indices nor their states need
agree. The continuation fixes the records to this execution. -/
def RowRun.boundary (d : RowRun C P Ty) (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent) :
    Prop :=
  pre <+: d.node.evs ∧
  (RowEvent.accesses prior).length = (nodeAccesses d.widths d.context d.input pre).length ∧
  ∃ row, RowPrefix d.st.reach d.start d.m.store row s prior ∧
    execRow d.st.reach row s prior = .ok d.store d.events d.ctl

/-- The holder is valid at an event boundary at or after the access, and
no access between the two rebinds it. The boundary may be the one right
after the access, a last binding at this very access included. At the
final boundary the holder is valid in the output; a holder that the node's
last event invalidates survives to the boundary before it. -/
def RowAccess.SurvivesTo {d : RowRun C P Ty} (x : RowAccess d) (h : Holder Ty) : Prop :=
  ∃ pre s prior, d.boundary pre s prior ∧ h ∈ (d.captures pre).input.holders ∧ h.invalid = none ∧
    ∃ tail, prior = (x.prior ++ x.added) ++ tail ∧ ¬ BindsRoot (.binding d.f.act h.name) tail

/-- The selected reference after a prefix of the row whose records are `es`,
in the store `s` it leaves (`selectedIn`), valued as at the step's machine
and with the content exemptions of the row (`selectionHoles`). It holds at every prefix after
the reference's last binding, or from the row's start where the row does not
bind it: its place's typed position, which an access that does not end the
reference keeps; and, outside the activation, the shape of what the row
leaves alone. The shape of the rest is asked at the row's end
(`RowHeldFit`): a prefix may end between the writes of one value, or before
the row initializes a binding live on exit. -/
def RowSelected (d : RowRun C P Ty) (h : Holder Ty) (s : Store) (es : List RowEvent)
    (w : RowSelection Ty) : Prop :=
  selectedIn d.R.tc (d.R.val d.m d.f) s (d.m.afterRow d.strand s es).trace (d.R.rootTy d.st.frames s) d.b d.f.act
    (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) h w = true ∧
  w.held.qualified d.R.tc s (d.R.rootTy d.st.frames s) d.b h = true ∧
  w.loc.knownTyped d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act = true

namespace RowSelected

variable {d : RowRun C P Ty} {h : Holder Ty} {s : Store} {es : List RowEvent} {w : RowSelection Ty}

/-- A selection from its clauses. -/
theorem intro (root : s.root? (.binding d.f.act h.name) = some w.held)
    (places : w.held.targets = some w.targets) (member : w.loc ∈ h.targets)
    (selection : locHolds d.R.tc (d.R.val d.m d.f) s d.f.act w.loc w.targets w.held.base = true)
    (existsAt : w.targets.all s.placeExists = true)
    (valid : refValid (d.m.afterRow d.strand s es).trace (.binding d.f.act h.name) = true)
    (typed : holderTyped d.R.tc s (d.R.rootTy d.st.frames s) d.b d.f.act h = true)
    (fits : (w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true →
      heldFits d.R.tc s (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) d.b h.name w.held = true)
    (qualified : w.held.qualified d.R.tc s (d.R.rootTy d.st.frames s) d.b h = true)
    (known : w.loc.knownTyped d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act = true) :
    RowSelected d h s es w :=
  ⟨selectedIn_iff.mpr ⟨root, places, member, selection, existsAt, valid, typed, fits⟩, qualified, known⟩

theorem root (hs : RowSelected d h s es w) : s.root? (.binding d.f.act h.name) = some w.held :=
  (selectedIn_iff.mp hs.1).1

theorem places (hs : RowSelected d h s es w) : w.held.targets = some w.targets :=
  (selectedIn_iff.mp hs.1).2.1

theorem member (hs : RowSelected d h s es w) : w.loc ∈ h.targets :=
  (selectedIn_iff.mp hs.1).2.2.1

theorem selection (hs : RowSelected d h s es w) :
    locHolds d.R.tc (d.R.val d.m d.f) s d.f.act w.loc w.targets w.held.base = true :=
  (selectedIn_iff.mp hs.1).2.2.2.1

theorem existsAt (hs : RowSelected d h s es w) : w.targets.all s.placeExists = true :=
  (selectedIn_iff.mp hs.1).2.2.2.2.1

theorem valid (hs : RowSelected d h s es w) :
    refValid (d.m.afterRow d.strand s es).trace (.binding d.f.act h.name) = true :=
  (selectedIn_iff.mp hs.1).2.2.2.2.2.1

theorem typed (hs : RowSelected d h s es w) :
    holderTyped d.R.tc s (d.R.rootTy d.st.frames s) d.b d.f.act h = true :=
  (selectedIn_iff.mp hs.1).2.2.2.2.2.2.1

theorem fits (hs : RowSelected d h s es w)
    (ho : (w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true) :
    heldFits d.R.tc s (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) d.b h.name w.held = true :=
  (selectedIn_iff.mp hs.1).2.2.2.2.2.2.2 ho

end RowSelected

/-- The reference variable `h` holds `held`, which selects places in a frozen
object's value, after a prefix of the row. No access writes there, so the
places stay, and their values keep the shape they had [SHARE-1, REF-1]. The
location that selects them is the handle's, which the reference depends on
(`keysShared`). -/
structure RowFrozen (d : RowRun C P Ty) (h : Holder Ty) (s : Store) (es : List RowEvent) (held : Held) : Prop where
  root : s.root? (.binding d.f.act h.name) = some held
  inside : held.intoFrozen = true
  ref : d.b.isRef h.name = true
  existsAt : (held.targets.getD []).all s.placeExists = true
  valid : refValid (d.m.afterRow d.strand s es).trace (.binding d.f.act h.name) = true
  typed : holderTyped d.R.tc s (d.R.rootTy d.st.frames s) d.b d.f.act h = true
  fits : heldFits d.R.tc s (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) d.b h.name held = true

/-- What a valid reference variable selects at a boundary of a row, in a frozen
object's value or outside: a location selects it (`selectedIn`), and outside
every frozen value its final selection and its location's walk are typed. -/
def RowHolds (d : RowRun C P Ty) (h : Holder Ty) (s : Store) (es : List RowEvent)
    (w : RowSelection Ty) : Prop :=
  selectedIn d.R.tc (d.R.val d.m d.f) s (d.m.afterRow d.strand s es).trace (d.R.rootTy d.st.frames s) d.b d.f.act
    (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) h w = true ∧
  (w.held.intoFrozen = true ∧ d.b.isRef h.name = true ∨
    w.held.qualified d.R.tc s (d.R.rootTy d.st.frames s) d.b h = true ∧
      w.loc.knownTyped d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act = true)

theorem RowSelected.holds {d : RowRun C P Ty} {h : Holder Ty} {s : Store} {es : List RowEvent}
    {w : RowSelection Ty} (hs : RowSelected d h s es w) : RowHolds d h s es w :=
  ⟨hs.1, .inr hs.2⟩

namespace RowHolds

variable {d : RowRun C P Ty} {h : Holder Ty} {s : Store} {es : List RowEvent} {w : RowSelection Ty}

theorem root (hs : RowHolds d h s es w) : s.root? (.binding d.f.act h.name) = some w.held :=
  (selectedIn_iff.mp hs.1).1

theorem places (hs : RowHolds d h s es w) : w.held.targets = some w.targets :=
  (selectedIn_iff.mp hs.1).2.1

theorem member (hs : RowHolds d h s es w) : w.loc ∈ h.targets :=
  (selectedIn_iff.mp hs.1).2.2.1

theorem selection (hs : RowHolds d h s es w) :
    locHolds d.R.tc (d.R.val d.m d.f) s d.f.act w.loc w.targets w.held.base = true :=
  (selectedIn_iff.mp hs.1).2.2.2.1

theorem existsAt (hs : RowHolds d h s es w) : w.targets.all s.placeExists = true :=
  (selectedIn_iff.mp hs.1).2.2.2.2.1

theorem valid (hs : RowHolds d h s es w) :
    refValid (d.m.afterRow d.strand s es).trace (.binding d.f.act h.name) = true :=
  (selectedIn_iff.mp hs.1).2.2.2.2.2.1

theorem typed (hs : RowHolds d h s es w) :
    holderTyped d.R.tc s (d.R.rootTy d.st.frames s) d.b d.f.act h = true :=
  (selectedIn_iff.mp hs.1).2.2.2.2.2.2.1

theorem fits (hs : RowHolds d h s es w)
    (ho : (w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true) :
    heldFits d.R.tc s (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) d.b h.name w.held = true :=
  (selectedIn_iff.mp hs.1).2.2.2.2.2.2.2 ho

/-- A reference into a frozen value that a location selects. -/
theorem of_frozen {held : Held} {l : Loc Ty} (frozen : RowFrozen d h s es held) (member : l ∈ h.targets)
    (selection : locHolds d.R.tc (d.R.val d.m d.f) s d.f.act l (held.targets.getD []) held.base = true) :
    RowHolds d h s es ⟨held, held.targets.getD [], l⟩ := by
  have places : held.targets = some (held.targets.getD []) := by
    have inside := frozen.inside
    cases held with
    | owned => cases inside
    | ref => rfl
    | range => rfl
  exact ⟨selectedIn_iff.mpr ⟨frozen.root, places, member, selection, frozen.existsAt, frozen.valid, frozen.typed,
    fun _ => frozen.fits⟩, .inl ⟨frozen.inside, frozen.ref⟩⟩

/-- Outside every frozen value a selection carries the types of its walk. -/
theorem selected (hs : RowHolds d h s es w) (nf : w.held.intoFrozen = false) : RowSelected d h s es w := by
  refine ⟨hs.1, ?_⟩
  rcases hs.2 with ⟨inside, _⟩ | typed
  · rw [nf] at inside
    cases inside
  · exact typed

end RowHolds

/-- The access keeps the selection `w` of reference variable `h`
(`keepsAccess`): it passes REF-2's tests for the places selected and a
range's path, a marked consumption read as the trace reads it, writes
neither `h`'s binding nor a place the selection is read at in the store it is
made in (`selectionReads`), and writes no descriptor word of a storage a
cover selects a slot of, or of a cover's range base (`slotWordsKept`), so the
slot stays counted filled. Part 5 proves it of an access after the last
binding of a reference the analysis keeps valid, the second and third clauses
from [TYPE-2]'s measures and [OP-10]'s end take, and part 6 reads it of stores
alone. -/
def RowAccess.Keeps {d : RowRun C P Ty} (x : RowAccess d) (h : Holder Ty) (w : RowSelection Ty) : Prop :=
  keepsAccess d.R.tc (d.R.val d.m d.f) x.before (d.R.rootTy d.st.frames x.before) d.f.act d.strand
    (d.m.originOf d.strand) h.name x.access w = true

/-- The part of preservation used to replay a path. A path witness gives
the targets, base and descriptor reads. Two unrelated key sets can give
exactly that witness, so their validity is a separate REF-2 test. -/
def RowAccess.KeepsPath {d : RowRun C P Ty} (x : RowAccess d) (h : Holder Ty)
    (w : RowSelection Ty) : Prop :=
  keepsPathTests d.strand (d.m.originOf d.strand) x.access w = true ∧
  wordsKept d.R.tc (d.R.val d.m d.f) x.before d.f.act h.name x.access w = true ∧
  slotWordsKept d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access w = true

/-- The one additional test for full validity concerns exactly the
selectors of the held reference, including those of empty selections. -/
theorem RowAccess.KeepsPath.keeps {d : RowRun C P Ty} {x : RowAccess d}
    {h : Holder Ty} {w : RowSelection Ty} (path : x.KeepsPath h w)
    (safe : x.access.writes = true → w.held.selectors.any x.access.place.covers = false) :
    x.Keeps h w :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨keepsTests_of_path path.1 safe, path.2.1⟩, path.2.2⟩

/-- An access which preserves a selection also preserves the storage
backing each of that selection's key sets [PRE-1]. -/
def RowSelectorRootsKept : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) (x : RowAccess d.toRowRun)
    (h : Holder Ty) (w : RowSelection Ty), x.Keeps h w →
    selectorRootsLive x.before w.held = true → selectorRootsLive x.after w.held = true

/-- The static access the access matches, by the witnesses of
`RowAccess.Matched`, has a location that is a cover of a target identity one
of `h`'s locations is a cover of: the judgment compared the two by their
suffixes alone. -/
def RowAccess.SharesCover {d : RowRun C P Ty} (x : RowAccess d) (h : Holder Ty) : Prop :=
  let c := ctxAt d.R.tc (d.R.pr d.fn) d.b d.j
  ∃ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty))
      (left : List (SAccess Ty)) (sa : SAccess Ty) (right : List (SAccess Ty)),
    d.node.evs = pre ++ e :: post ∧
    evAccesses d.widths c (pre.foldl (fun s ev => (evStep c s ev).1) d.input) pre.length e = left ++ sa :: right ∧
    (RowEvent.accesses x.prior).length = (nodeAccesses d.widths c d.input pre).length + left.length ∧
    ∃ (a a' : RPlace Ty) (t : Nat × String) (s s' : List (StepR Ty)) (crossed crossed' : PathCrossings),
      Loc.cover a t s crossed ∈ sa.locs ∧ Loc.cover a' t s' crossed' ∈ h.targets

end

/-! ### Part 2 (#1010), the entry case -/

/-- A reference whose selection fits on entry still fits when places are
exempted, including a pending destination [REF-4, WIN-1, OP-12]. -/
def HeldFitsWithHoles : Prop :=
  ∀ (Ty : Type) [DecidableEq Ty] (tc : TypeCells Ty) (s : Store) (holes : List Place)
    (b : Body Ty) (x : String) (v : Held),
    heldFits tc s [] b x v = true → heldFits tc s holes b x v = true

/-! ### Part 4a (#921), the facts the row establishes

`OwnProofs/RowEstablished.lean` proves the three fits and `RowHeldWellFormed`,
the last from `RowPrefixReferences`. Part 4b proves `RowOwnersLive` (#1013)
and `RowEntryHolder` (#1515). -/

/-- Each live own-mode binding fits its declared type after the row, apart
from the pending destination [OWN-17, WIN-1, OP-12]. -/
def RowLiveFit : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    liveFit d.R.tc d.store d.b d.f.act d.ctl.pendingDest d.output = true

/-- Entry targets of reference parameters reached by the effect row retain
their declared shapes outside the pending destination [FN-1, EFF-1, REF-4]. -/
def RowEntryTargetsFit : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    entryTargetsFit d.R.tc d.store d.b d.f.act d.ctl.pendingDest = true

/-- After the row, different parameters' effect paths remain apart where
one writes [EFF-5]. -/
def RowEntriesApart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    rowsApartHeld d.store d.b d.f.act = true

/-- Reached entry references select parts of the declared referent or element
type [TYPE-8, REF-4]. -/
def RowEntriesTyped : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    entriesTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act = true

/-- After the row, the targets entry bindings hold, and a passed range's
base, lie outside the current activation
(`passedRefsOutside`), and every stored range selects distinct slots of its
base [REF-1, REF-4]. It follows from part 5c4c3's
`RowPrefixReferences` at the row's end. -/
def RowHeldWellFormed : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    heldWellFormed d.store d.f.act = true

/-- A valid output holder with no binding record in this row was already
present with the same description on entry [REF-1, REF-2]. -/
def RowEntryHolder : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    ∀ h ∈ d.output.holders, h.invalid = none →
    ¬ BindsRoot (.binding d.f.act h.name) d.events → h ∈ d.input.holders

/-- Immediately after the access that last binds a holder valid at a later
event boundary (`RowAccess.SurvivesTo`), some selection meets the bounds,
existence, trace validity, typed position and shape conditions of
`RowSelected`, or the reference is into a frozen value (`RowFrozen`). A
payload must belong to the variant the scrutinee holds
[REF-1, REF-2, REF-4, OP-4, TYPE-2, SHARE-1]. -/
def RowLastBinding : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    ∀ (x : RowAccess d.toRowRun) (h : Holder Ty), x.Matched → x.SurvivesTo h →
    BindsRoot (.binding d.f.act h.name) x.added →
    (∃ w, RowSelected d.toRowRun h x.after (x.prior ++ x.added) w) ∨
      ∃ held, RowFrozen d.toRowRun h x.after (x.prior ++ x.added) held

/-- For every selection at the last binding of a holder valid at a later
event boundary, as in `RowLastBinding`, each place it holds that is a slot
of a storage in the activation,
or strictly under a reached entry target or the open statement's captured
state (`rowEntryTargets`), is among the storage's filled slots by its
descriptor in the store the binding leaves (`slotFilled`) [WIN-1, OP-4]. A
path location's selection gives it by `RowSelected`'s own bounds, which read
the descriptor at each slot step of the known path; its content is a slot
below a cover's known prefix, which a selection through another reference
reaches. -/
def RowBindingOccupied : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    ∀ (x : RowAccess d.toRowRun) (h : Holder Ty) (w : RowSelection Ty), x.Matched → x.SurvivesTo h →
    BindsRoot (.binding d.f.act h.name) x.added →
    RowSelected d.toRowRun h x.after (x.prior ++ x.added) w →
    ∀ q ∈ w.targets,
      (outsideAct d.f.act q = false ∨ ∃ t ∈ rowEntryTargets d.m.store d.b d.f.act d.j,
        t.covers q = true ∧ t ≠ q) →
      slotFilled d.R.tc x.after (d.R.rootTy d.st.frames x.after) q = true

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- At the access `x` of row `d`, where it writes the record of a reference
variable a node's event binds, the places the record selects exist in the
store before the access, a whole root among them holding an owned value, the key
sets the reference depends on lie outside the variable's own binding, and where the places and a range's base lie outside
the activation they hold values of the variable's declared shape, but at the
places the row exempts (`selectionHoles`), and the key sets are backed [REF-1,
REF-4, OP-4, WIN-1, PRE-1]. The record is the selection the event formed,
which `RowAccess.sourceAt` ties to the access. -/
def FormedPlacesPresentAt (d : RowContext C P Ty) (x : RowAccess d.toRowRun) : Prop :=
  ∀ (name : String) (ts : List Place) (support : RefSupport) (held : Held),
    name ∈ d.node.evs.flatMap Ev.boundRefs →
    .refBind (.binding d.f.act name) ts support ∈ x.added →
    held.targets = some ts → held.support = support →
    ts.all x.before.borrowedThere = true ∧
    (∀ q ∈ support.selectors, q.root ≠ .binding d.f.act name) ∧
    ((ts.all (outsideAct d.f.act) && support.base.all (fun b => outsideAct d.f.act b.toPlace)) = true →
      heldFits d.R.tc x.before (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl name)
        d.b name held = true)

end

/-- `FormedPlacesPresentAt` at every access of every realized row. -/
def RowFormedPlacesPresent : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty) (x : RowAccess d.toRowRun),
    FormedPlacesPresentAt d.toRowContext x

/-! ### Part 4b (#1013), ownership after a row -/

/-- Only live owners and places owed release hold
release work in this frame, and its pending destination holds none
[OWN-17, STOR-3, OP-12]. -/
def RowOwnersLive : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    ownersLive d.store d.b d.f.act d.ctl.pendingDest d.ctl.releasedPlaces d.output = true

/-! ### Part 5 (#922, #1139, #1140), survival in the analysis implies survival at this access -/

/-- If the analysis keeps a holder valid, a matching access after its
last binding invalidates neither a selected place nor its range path, and
writes neither the holder's binding, a place its selection is read at, nor a
descriptor word of a storage a cover selects a slot of or of a cover's range
base (`RowAccess.KeepsPath`) [REF-2, REF-4, OP-12, TYPE-2, OP-10, WIN-1]: only
an end take writes such a word, and it ends every reference into its window,
while a write of a whole storage fails REF-2's tests. Item 1139 proves
it (`RowInvalidation.rowInvalidationSound`) from part 5c's node induction,
the case of two covers of one target identity included. The key sets the
selection depends on are `RowSelectorsApart`'s. -/
def RowInvalidationSound : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    ∀ (x : RowAccess d.toRowRun) (h : Holder Ty) (w : RowSelection Ty), x.Matched → x.SurvivesTo h →
    ¬ BindsRoot (.binding d.f.act h.name) x.added →
    RowSelected d.toRowRun h x.before x.prior w → x.KeepsPath h w

/-- If the analysis keeps a holder valid, a matching access after its last
binding that writes covers no key set its selection depends on, an empty
selection's included [REF-2, PRE-1]. With `RowInvalidationSound` it gives
`RowAccess.Keeps` (`RowAccess.KeepsPath.keeps`). -/
def RowSelectorsApart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    ∀ (x : RowAccess d.toRowRun) (h : Holder Ty) (held : Held), x.Matched → x.SurvivesTo h →
    ¬ BindsRoot (.binding d.f.act h.name) x.added →
    x.before.root? (.binding d.f.act h.name) = some held →
    x.access.writes = true → held.selectors.any x.access.place.covers = false

/-! ### Part 5c (#1140 and the four items after it), what a target identity stands for

The statements of the second invariant (`targetsShared`, `Realized.AllShare`)
that block D's part 5c proves in five parts:
`research/investigations/spec-redesign/LEAN-L4.md`, "Block D's parts", gives
each to its part. Part 5c1 states them; the obligations that keep the
invariant at each kind of step are with the frame invariant's below. -/

/-- Part 5c2: the target identities a settled state holds. On entry to or
after node `j` of an accepted, formed program a state holds no cover of an
identity of a head after `j`, and on entry to node `j` a cover of an
identity `(j, n)` is held by `n` alone, with no suffix [REF-1]. So a frame
that arrives at a head may take the head's identities anew without changing
what any other location reads below (`EdgeKeepsSharing`). -/
def TargetIdentitiesOwn : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (fn j : Nat) (a : AState Ty),
    accepted R.tc R.pr R.prog = true → programFormed R.tc R.pr R.prog = true →
    (R.stateAt fn j = some a ∨ R.outAt fn j = some a) →
    ∀ h ∈ a.holders, ∀ (anchor : RPlace Ty) (t : Nat × String) (suf : List (StepR Ty)) (crossed : PathCrossings),
      Loc.cover anchor t suf crossed ∈ h.targets →
      t.1 ≤ j ∧ (R.stateAt fn j = some a → t.1 = j → t.2 = h.name ∧ suf = [])

/-- Part 5c2: an edge keeps the second invariant, as `EdgeKeepsAgreement`
keeps the first, in the same store and under the same two valuations: the
frame's before the step, under which it agrees with the state after its node
and reads below its identities, and the one the step carries it to
(`CapturesCarried`), which gives the opaque identities a head names in place
of the captured symbols of a variable its loop may rebind values under which
a location selects what the variable holds. For other valid variables the
step keeps the symbols of both the anchor and the suffix of each cover,
so `Loc.readsBelow` can read the same projections. The map the frame arrives with,
its entries for the identities of a head it arrives at taken anew from what
their reference variables hold, is one under which the state on entry to the
node the edge reaches reads below its target identities. -/
def EdgeKeepsSharing : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (fn j k : Nat) (b : Body Ty)
    (node : Node Ty) (o a : AState Ty) (val val' : Valuation) (store : Store) (trace : History)
    (rootTy : Root → Option Ty) (act : ActId) (holes releasing : List Place) (G : TargetMap),
    accepted R.tc R.pr R.prog = true → programFormed R.tc R.pr R.prog = true → R.prog[fn]? = some b →
    b.nodes[j]? = some node → (k ∈ node.succ ∨ node.back = some k) → R.outAt fn j = some o →
    R.stateAt fn k = some a → CapturesCarried R.tc (reboundAt b k) a val val' store act →
    frameAgrees R.tc val store trace rootTy b act holes releasing o = true →
    HeaderLayouts R.tc b (reboundAt b k) a val' store rootTy act →
    targetsShared R.tc val store rootTy b act G o = true →
    ∃ G', targetsShared R.tc val' store rootTy b act G' a = true

/-- Part 5c3: the comparison of two covers of one target identity by their
suffixes is sound. Where the judgment answers that the first's suffix `s` may
not be a proper prefix of, may not be a prefix of or equal to, or does not
overlap the second's `s'`, and both suffixes step, each step bounded
(`stepsFrom`), from one well-formed selection `sel`, each step meeting the
shape conditions at the selection it steps from (`shapedFrom`,
`Sel.stepShaped`): a slot selected by length under a descriptor whose `len`
is at most its `cap`, other slots possibly vacant, a range's ends in order, a
positive page size, and a segment's extent ordered within the element total;
in a store whose ranges are
well formed and the cells are lawful, using answers from the entry store
under the same valuation, no place the first selects is a proper
prefix of, a prefix of or equal to, or overlaps a place the second selects,
and none covers the second's range base, outside the value of a frozen object,
which the two may name through two handles [OWN-7, REF-2, SHARE-1]. -/
def SuffixComparison {Ty : Type} [DecidableEq Ty] (tc : TypeCells Ty) (pr : Query Ty → Bool)
    (val : Valuation) (entry store : Store) : Prop :=
  ∀ (act : ActId) (sel x y : Sel) (a b : RPlace Ty) (t : Nat × String)
    (s s' : List (StepR Ty)) (crossed crossed' : PathCrossings),
    LawfulCells tc → rangesWellFormed store = true → (∀ q, pr q = true → q.answerHolds tc val entry act = true) →
    sel.wellFormed = true →
    shapedFrom tc val store sel s = true → shapedFrom tc val store sel s' = true →
    stepsFrom tc val store sel s = some x → stepsFrom tc val store sel s' = some y →
    (mayProperPrefix tc pr (.cover a t s crossed) (.cover b t s' crossed') = false →
      ∀ w ∈ x.places, (∀ q ∈ y.places, (machineRel.properPrefix w q && !w.root.isFrozen) = false) ∧
        ∀ c ∈ y.base?, w.strikes c = false) ∧
    (mayPrefixOrSelf tc pr (.cover a t s crossed) (.cover b t s' crossed') = false →
      ∀ w ∈ x.places, (∀ q ∈ y.places, w.strikes q = false) ∧ ∀ c ∈ y.base?, w.strikes c = false) ∧
    (overlapsLoc tc pr (.cover a t s crossed) (.cover b t s' crossed') = false →
      ∀ w ∈ x.places, (∀ q ∈ y.places, w.clashes q = false) ∧ ∀ c ∈ y.base?, w.strikes c = false)

/-- The answer store and the store used to select the two suffixes may differ. -/
def SuffixJudgmentAtAccess : Prop :=
  ∀ (Ty : Type) [DecidableEq Ty] (tc : TypeCells Ty) (pr : Query Ty → Bool) (val : Valuation)
    (entry store : Store), SuffixComparison tc pr val entry store

/-- Comparison in the store where the questions were answered. -/
def SuffixJudgmentSound : Prop :=
  ∀ (Ty : Type) [DecidableEq Ty] (tc : TypeCells Ty) (pr : Query Ty → Bool) (val : Valuation)
    (store : Store), SuffixComparison tc pr val store store

/-! ### Part 5c4b, two actual selections

The location used below is chosen once. Keeping two existential witnesses,
one for the anchor and another for the suffix, would lose the connection
at a join. A selection includes the base even when it has no elements. -/

section
variable {Ty : Type} [DecidableEq Ty]

def RowSelection.Known (tc : TypeCells Ty) (val : Valuation) (act : ActId)
    (now : Store) (rt : Root → Option Ty) (b : Body Ty) (h : Holder Ty) (w : RowSelection Ty) : Prop :=
  now.root? (.binding act h.name) = some w.held ∧ w.held.targets = some w.targets ∧
  w.loc ∈ h.targets ∧ locHolds tc val now act w.loc w.targets w.held.base = true ∧
  w.held.qualified tc now rt b h = true ∧ w.loc.knownTyped tc val now rt act = true

def RowSelection.Witness (tc : TypeCells Ty) (val : Valuation) (act : ActId) (G : TargetMap)
    (now : Store) (rt : Root → Option Ty) (b : Body Ty) (h : Holder Ty) (w : RowSelection Ty) : Prop :=
  w.Known tc val act now rt b h ∧ w.loc.typedBelow tc val now rt G w.held = true

/-- The reference of holder `h` selects places in a frozen object's value. No
access writes there, so nothing is asked of a location that selects them
(`targetsShared`) [SHARE-1]. -/
def HeldFrozen (now : Store) (act : ActId) (b : Body Ty) (h : Holder Ty) : Prop :=
  ∃ held, now.root? (.binding act h.name) = some held ∧ held.intoFrozen = true ∧ b.isRef h.name = true

/-- A selection that lies outside every frozen object's value [SHARE-1]. The
edits of a row are of such places, so what a row keeps of a reference is said
of these selections, and a reference into a frozen value stands on the handle
it was formed through (`HeldFrozen`). -/
def RowSelection.Outside (w : RowSelection Ty) : Prop :=
  (∀ q ∈ w.targets, q.root.isFrozen = false) ∧ ∀ b ∈ w.held.base, b.root.isFrozen = false

/-- Declared types of roots that give a frozen object's value none: such a value
is typed from the handle that leads to it [SHARE-1]. -/
def RowEdit.ClosedTypes (rt : Root → Option Ty) : Prop := ∀ o, rt (.frozen o) = none

theorem RowSelection.Witness.reads {tc : TypeCells Ty} {val : Valuation} {act : ActId} {G : TargetMap}
    {s : Store} {rt : Root → Option Ty} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    (hw : w.Witness tc val act G s rt b h) : w.loc.readsBelow tc val s G w.held = true :=
  (Bool.and_eq_true_iff.mp hw.2).1

/-- The map supplies a selection, so the remaining steps are all projections. -/
def Loc.suffixResolved : Loc Ty → Prop
  | .path _ => True
  | .cover _ _ ss _ => .deref ∉ ss

/-- The same choice for an operand, after appending the steps written
through a reference. A cover's suffix runs from the mapped selection. -/
def Loc.selectsUnder (tc : TypeCells Ty) (val : Valuation) (now : Store) (act : ActId)
    (G : TargetMap) (l : Loc Ty) (x : Sel) : Prop :=
  l.known.hasDeref = false ∧ locHolds tc val now act l x.places x.base? = true ∧
  match l with
  | .path _ => True
  | .cover _ t suf _ => .deref ∉ suf ∧ ∃ start, G t = some start ∧ start.wellFormed = true ∧
      ∃ walk, stepsFrom tc val now start suf = some walk ∧
        walk.matchesCapture suf x.places x.base? = true

/-- A question may be on the full path, a cut of its known prefix,
or the filled part appended to the window. In that last case the result
to enclose is the window itself, before the part step [WIN-2]. -/
def AtComparedCut (tc : TypeCells Ty) (val : Valuation) (entry now : Store) (act : ActId)
    (p : RPlace Ty) (x : Sel) : Prop :=
  ∃ l : Loc Ty, l.known.hasDeref = false ∧
    locHolds tc val (formationStore entry now act l.known.root) act l x.places x.base? = true ∧
    ((p.root = l.known.root ∧ p.steps <+: l.known.steps) ∨
      ∃ t, p = l.known.extend [.part t .filled])

/-- The row entry (or constant) behind one side of the question. The
very same selection is available at entry and at this access. An
extension can retain the base of a range without selecting any element. An
effect path ends at a handle of a frozen object, so what a path selects in such
an object's value is under no entry's selection, and nothing writes there. -/
def CoveringSelection (c : Ctx Ty) (val : Valuation) (entry now : Store) (act : ActId)
    (p : RPlace Ty) (x : Sel) (r : RPlace Ty) (write : Bool) (outer : Sel) : Prop :=
  (match p.root with
   | .refParam name => ∃ e ∈ c.body.row, entryCovers c.tc c.proves name write p e = true ∧ r = e.path.place
   | .constant name => write = false ∧ r = ⟨.constant name, []⟩
   | _ => False) ∧
  concretize c.tc val entry act r = some outer ∧
  concretize c.tc val (formationStore entry now act r.root) act r = some outer ∧
  (∀ q ∈ x.places, q.root.isFrozen = false → outer.holds q = true) ∧
  (∀ b ∈ x.base?, b.root.isFrozen = false → outer.base? = some b ∨ outer.holds b = true)

/-- The roots are states two bindings of the body's atomic statements open,
declared with different types: an object keeps the type it was created with
[SHARE-1], so the bindings name different objects. -/
def StatesBeside (b : Body Ty) (p q : SRoot) : Prop :=
  ∃ x y, p = .state x ∧ q = .state y ∧ x ∈ b.atomicBinders ∧ y ∈ b.atomicBinders ∧ b.decl? x ≠ b.decl? y

/-- One of two roots is a reference parameter's referent and the other the
state an atomic statement of the body opens. -/
def ParameterBesideState (p q : SRoot) : Prop :=
  (∃ name binder, p = .refParam name ∧ q = .state binder) ∨
    ∃ name binder, p = .state binder ∧ q = .refParam name

/-- What the roots of two paths select, each in the store its formation reads
it from, lies in different storage, the base of a range included. -/
def RootsBeside (entry now : Store) (act : ActId) (p q : SRoot) : Prop :=
  ∀ u v, rootSel (formationStore entry now act p) act p = some u →
    rootSel (formationStore entry now act q) act q = some v →
    ∀ a, a ∈ u.places ∨ u.base?.map RunBase.toPlace = some a →
      ∀ b, b ∈ v.places ∨ v.base?.map RunBase.toPlace = some b → a.root ≠ b.root

/-- No reference parameter of the body was passed a place in a state that a
statement binding of the activation names in the store `now` [WAIT-1]. -/
def ParametersOpened (b : Body Ty) (entry now : Store) (act : ActId) : Prop :=
  ∀ name t binder o ks v z, (name, t, .ref) ∈ b.params → binder ∈ b.atomicBinders →
    now.root? (.binding act binder) = some (.ref ⟨.state o, []⟩ ks) →
    entry.root? (.binding act (entryName name)) = some v →
    (z ∈ v.targets.getD [] ∨ v.basePlace = some z) → z.root ≠ .state o

/-- What the statement bindings of the activation name in the store `now`: no
state a reference parameter was passed a place in (`ParametersOpened`), and one
object only by bindings declared alike [SHARE-1]. -/
def StatesOpened (b : Body Ty) (entry now : Store) (act : ActId) : Prop :=
  ParametersOpened b entry now act ∧
    ∀ x ∈ b.atomicBinders, ∀ y ∈ b.atomicBinders, ∀ o kx ky,
      now.root? (.binding act x) = some (.ref ⟨.state o, []⟩ kx) →
      now.root? (.binding act y) = some (.ref ⟨.state o, []⟩ ky) → b.decl? x = b.decl? y

/-- Part 5c4c supplies the two entries for the actual question, in the
order asked by `judge`, including `separatedBefore`'s cuts. A reference
parameter beside the state a statement of the body opens is read from no
entry: their roots select different storage. -/
def RowComparisons (c : Ctx Ty) (val : Valuation) (entry now : Store) (act : ActId) : Prop :=
  ∀ p q x y, c.proves (.apart p q) = true →
    AtComparedCut c.tc val entry now act p x → AtComparedCut c.tc val entry now act q y →
    p.root ≠ q.root ∧
      ((∃ r s a b u v, CoveringSelection c val entry now act p x r a u ∧
        CoveringSelection c val entry now act q y s b v ∧ (a = true ∨ b = true) ∧
        (Query.apart r s).holds c.tc val entry act = true) ∨
      ((ParameterBesideState p.root q.root ∨ StatesBeside c.body p.root q.root) ∧ RootsBeside entry now act p.root q.root))

/-- One comparison handles two paths, either mixed order and two
covers. Only the arithmetic questions use the entry valuation alone.
For a positive apart answer the enclosing pair protects both bases.
In particular the first clause with x the window covers the
case where y has an empty list of places. -/
def CompareAt (c : Ctx Ty) (val : Valuation) (entry now : Store) (act : ActId) : Prop :=
  (∀ p q x y, c.proves (.apart p q) = true →
    AtComparedCut c.tc val entry now act p x → AtComparedCut c.tc val entry now act q y →
    x.Apart y) ∧
  (∀ G l r x y, Loc.selectsUnder c.tc val now act G l x → Loc.selectsUnder c.tc val now act G r y →
    (mayProperPrefixAt c l r = false →
      (∀ w ∈ x.places, ∀ z ∈ y.places, (machineRel.properPrefix w z && !w.root.isFrozen) = false) ∧
        x.missesBase y) ∧
    (mayPrefixOrSelf c.tc c.proves l r = false →
      (∀ w ∈ x.places, ∀ z ∈ y.places, w.strikes z = false) ∧ x.missesBase y) ∧
    (overlapsLoc c.tc c.proves l r = false → x.beside y))

end

def RowComparisonSound : Prop :=
  ∀ (Ty : Type) [DecidableEq Ty] (c : Ctx Ty) (val : Valuation) (entry now : Store) (act : ActId),
    LawfulCells c.tc → heldWellFormed entry act = true → heldWellFormed now act = true →
    (∀ name, rootSel now act (.refParam name) = rootSel entry act (.refParam name)) →
    (∀ q, c.proves q = true → q.answerHolds c.tc val entry act = true) →
    (∀ p q, c.proves (.apart p q) = true →
      apartGround c.tc c.proves c.body val entry act p q = true) →
    RowComparisons c val entry now act → CompareAt c val entry now act

/-- Part 5c4b: at a frame that agrees with the state on entry to its node and
reads below its target identities under `G` in a store where the judgment's
answers hold, where the judgment at the node answers that no location of a
written place `p` (`resolve`) may be a proper prefix of a location of a valid
reference variable `h` [REF-2], the place as the store resolves it, each step
bounded (`formationStep`), through the reference variable it is written
through, which the state holds valid, is a proper prefix of no place `h`'s
reference selects and covers no base of it, unless it is in the value of a
frozen object, which nothing writes. This single-store statement
uses an admitted operand and grounded answers in that store. Later
accesses and call arguments use the two stores of `CompareAt`. -/
def SharedTargetsApart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (f : Frame P)
    (fn j : Nat) (b : Body Ty) (a : AState Ty) (store : Store) (trace : History) (rootTy : Root → Option Ty)
    (holes releasing : List Place) (G : TargetMap) (p : RPlace Ty) (sel : Sel) (h : Holder Ty)
    (held : Held) (ts : List Place),
    R.Reached m → R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
    (∀ q, R.pr fn j q = true → q.answerHolds R.tc (R.val m f) store f.act = true) →
    (∀ u v, R.pr fn j (.apart u v) = true →
      apartGround R.tc (R.pr fn j) b (R.val m f) store f.act u v = true) →
    frameAgrees R.tc (R.val m f) store trace rootTy b f.act holes releasing a = true →
    targetsShared R.tc (R.val m f) store rootTy b f.act G a = true →
    stepsTyped R.tc b p = true → layoutTyped R.tc b p = true →
    .deref ∉ (writtenSteps (ctxAt R.tc (R.pr fn) b j) p).2 →
    (holderOf (ctxAt R.tc (R.pr fn) b j) p).all
      (fun r => (a.holders.find? (·.name == r)).any (·.invalid.isNone)) = true →
    resolvePlaceWith (formationStep R.tc (R.val m f) store) b store f.act [] p = some sel →
    h ∈ a.holders → h.invalid = none → store.root? (.binding f.act h.name) = some held →
    held.targets = some ts →
    (∀ lw ∈ resolve a p, ∀ l ∈ h.targets, mayProperPrefixAt (ctxAt R.tc (R.pr fn) b j) lw l = false) →
    ∀ w ∈ sel.places, (∀ q ∈ ts, (machineRel.properPrefix w q && !w.root.isFrozen) = false) ∧
      ∀ c ∈ held.base, w.strikes c = false

/-! ### Part 5c4c, correspondence at event and access boundaries -/

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- All source bindings in this event, including the payload binders
of a select, use the same snapshot and the same earlier references. -/
def RowRun.formations (d : RowRun C P Ty) (pre : List (Ev Ty)) (e : Ev Ty)
    (s : Store) (prior : List RowEvent) : Prop :=
  let a := d.captures pre
  let val := d.R.val d.m d.f
  ∀ name ∈ e.boundRefs, ∃ p sel reads,
    e.formedPlace d.context name = some p ∧
    captureSelection d.context val d.f.act a (some s) e name = some (s, sel, reads) ∧
    resolveFormation d.context val s d.f.act (boundSoFar d.f.act prior) p = some sel ∧
    (d.captures (pre ++ [e])).refs.lookup name = some (some sel) ∧
    (∃ t, d.b.decl? name = some (t, .ref) ∧
      sourcePlaced d.R.tc s (d.typesIn s a p) d.b p t sel = true) ∧
    RowEdit.fresh d.context val d.m.store s (d.typesIn s a p) d.f.act a.refs p = some sel ∧
    RowEdit.fresh d.context val d.m.store s (d.typesIn s a p) d.f.act (boundSoFar d.f.act prior) p = some sel

/-- One OP-10 event. The six accesses after address evaluation have
one window. The length write follows the take at once, and the result
binding is written after it. -/
def RowRun.endTake (d : RowRun C P Ty) (pre : List (Ev Ty)) (p : RPlace Ty)
    (dest : String) (s : Store) (prior : List RowEvent) : Prop :=
  let a := d.captures pre
  let val := d.R.val d.m d.f
  let n := a.accesses + (resolveAccesses d.widths d.context a.input p).length
  ∃ (t : Ty) (q : Place) (last : Sel) (len head cap take shorten put : Access),
    d.b.placeTy d.R.tc p = some t ∧
    resolvePlaceWith (formationStep d.R.tc val s) d.b (formationStore d.m.store s d.f.act p.root)
      d.f.act (boundSoFar d.f.act prior) p = some (.one q) ∧
    formationStep d.R.tc val s (.one q) (.part t .last) = some last ∧
    ((RowEvent.accesses d.events).drop n).take 6 = [len, head, cap, take, shorten, put] ∧
    len.place = q.below [Layout.len] ∧ head.place = q.below [Layout.head] ∧
    cap.place = q.below [Layout.cap] ∧ take.kind = .consume ∧ take.updateTarget = false ∧
    take.place ∈ last.places ∧ put.place = Place.binding d.f.act dest ∧
    shorten.kind = .write ∧ shorten.place = q.below [Layout.len]

def RowRun.prefixFacts (d : RowRun C P Ty) (pre : List (Ev Ty)) (s : Store)
    (prior : List RowEvent) : Prop :=
  let c := d.context
  let a := d.captures pre
  a.index = pre.length ∧ a.accesses = (RowEvent.accesses prior).length ∧
  a.input = pre.foldl (fun st e => (evStep c st e).1) d.input ∧
  d.snapshot a.accesses = some s ∧
  (∀ name ∈ pre.flatMap Ev.boundRefs, (boundSoFar d.f.act prior).lookup name = a.refs.lookup name) ∧
  (∀ tail, d.node.evs = pre ++ tail →
    nodeAccesses d.widths c d.input d.node.evs = nodeAccesses d.widths c d.input pre ++ nodeAccessesFrom d.widths c a.index a.input tail) ∧
  (∀ e post, d.node.evs = pre ++ e :: post →
    d.formations pre e s prior ∧
    (post = [] → a.input = stateBeforeLast c d.input d.node.evs) ∧
    ∀ p dest, e = .pop p dest → d.endTake pre p dest s prior)

/-- A particular access within an event. Keep the static alternatives
intact through the correspondence, even when two share an identity. -/
def RowAccess.atEvent {d : RowRun C P Ty} (x : RowAccess d) (pre : List (Ev Ty))
    (e : Ev Ty) (sa : SAccess Ty) : Prop :=
  let a := d.captures pre
  ∃ (post : List (Ev Ty)) (left right : List (SAccess Ty)), d.node.evs = pre ++ e :: post ∧
    evAccesses d.widths d.context a.input pre.length e = left ++ sa :: right ∧
    (RowEvent.accesses x.prior).length = a.accesses + left.length

/-- The checked operand and its projection for comparisons select the
same places in the store immediately before this access. -/
def RowAccess.operandAt {d : RowRun C P Ty} (x : RowAccess d) (sa : SAccess Ty) : Prop :=
  let val := d.R.val d.m d.f
  let act := d.f.act
  ∀ p, sa.place = some p → ∃ sel,
    resolvePlaceWith (formationStep d.R.tc val x.before) d.b (formationStore d.m.store x.before act p.root)
      act (boundSoFar act x.prior) p = some sel ∧ x.access.place ∈ sel.places ∧
    RowEdit.fresh d.context val d.m.store x.before (d.typesAfter x.before x.prior p) act
      (boundSoFar act x.prior) p = some sel ∧
    RowEdit.editTyped d.context x.before (d.typesAfter x.before x.prior p) x.access p = true

def RowAccess.factsAt {d : RowRun C P Ty} (x : RowAccess d) (sa : SAccess Ty) : Prop :=
  let val := d.R.val d.m d.f
  let act := d.f.act
  d.snapshot (RowEvent.accesses x.prior).length = some x.before ∧
  accessMatches d.R.tc val d.m.store x.before act d.ctl.pendingDest x.access sa = true ∧
  accessHeld d.context val d.m.store x.before (d.R.rootTy d.st.frames x.before) act x.prior x.access sa = true ∧
  x.operandAt sa ∧
  (∀ name, rootSel x.before act (.refParam name) = rootSel d.m.store act (.refParam name)) ∧
  heldWellFormed x.before act = true ∧
  RowComparisons d.context val d.m.store x.before act

end

/-- The comparison at the access uses entry answers and the current
selections. Only the enclosing row steps are store independent. -/
def RowPrefixCorrespondence : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    (∀ pre, pre <+: d.node.evs → ∃ s prior, d.boundary pre s prior) ∧
    (∀ pre s prior, d.boundary pre s prior → d.prefixFacts pre s prior) ∧
    (∀ x : RowAccess d.toRowRun, (∃ pre e sa, x.atEvent pre e sa) ∧
      ∀ pre e sa, x.atEvent pre e sa → x.factsAt sa) ∧
    RowComparisons d.context (d.R.val d.m d.f) d.m.store d.store d.f.act

/-! ### Parts 5c4c1 to 5c4c4, the inputs to the correspondence proof -/

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The position clauses of `prefixFacts`. A final call sees the state
after every preceding event, including events with no accesses. -/
def RowRun.prefixPosition (d : RowRun C P Ty) (pre : List (Ev Ty)) (s : Store)
    (prior : List RowEvent) : Prop :=
  let a := d.captures pre
  a.index = pre.length ∧ a.accesses = (RowEvent.accesses prior).length ∧
  a.input = pre.foldl (fun st e => (evStep d.context st e).1) d.input ∧
  d.snapshot a.accesses = some s ∧
  (∀ tail, d.node.evs = pre ++ tail → nodeAccesses d.widths d.context d.input d.node.evs =
    nodeAccesses d.widths d.context d.input pre ++ nodeAccessesFrom d.widths d.context a.index a.input tail) ∧
  (∀ e, d.node.evs = pre ++ [e] → a.input = stateBeforeLast d.context d.input d.node.evs)

/-- The first four clauses of `factsAt`, for the static access with
all its alternatives. -/
def RowAccess.positionFacts {d : RowRun C P Ty} (x : RowAccess d) (sa : SAccess Ty) : Prop :=
  let val := d.R.val d.m d.f
  let act := d.f.act
  d.snapshot (RowEvent.accesses x.prior).length = some x.before ∧
  accessMatches d.R.tc val d.m.store x.before act d.ctl.pendingDest x.access sa = true ∧
  accessHeld d.context val d.m.store x.before (d.R.rootTy d.st.frames x.before) act x.prior x.access sa = true ∧
  x.operandAt sa

/-- The binding written at offset `i` of the final batch. Every binder
uses the incoming snapshot for both the selection and the key sets it
depends on, even after a write to the same name. -/
def RowAccess.sourceAt {d : RowRun C P Ty} (x : RowAccess d) (pre : List (Ev Ty))
    (e : Ev Ty) (i : Nat) (name : String) (ts : List Place) (support : RefSupport) : Prop :=
  let a := d.captures pre
  let stop := (d.captures (pre ++ [e])).accesses
  a.accesses + e.boundRefs.length ≤ stop ∧
  (RowEvent.accesses x.prior).length = stop - e.boundRefs.length + i ∧
  .refBind (.binding d.f.act name) ts support ∈ x.added ∧
  ∃ s sel reads, d.snapshot a.accesses = some s ∧
    captureSelection d.context (d.R.val d.m d.f) d.f.act a (some s) e name = some (s, sel, reads) ∧
    recordSel ts support.base = some sel ∧
    support.selectors = captureSelectors d.context (d.R.val d.m d.f) d.f.act a (some s) e name

/-- The record fact used by the reference proof. Each source binder
has its write, and every other binding record is accounted for by the
binding of an atomic statement. -/
def RowRun.sourceRecords (d : RowRun C P Ty) : Prop :=
  (∀ pre (e : Ev Ty) post, d.node.evs = pre ++ e :: post →
    ∀ (i : Nat) name, e.boundRefs[i]? = some name →
      ∃ (x : RowAccess d) (ts : List Place) (support : RefSupport), x.sourceAt pre e i name ts support) ∧
  (∀ (x : RowAccess d) r ts support, .refBind r ts support ∈ x.added →
    atomicBindMatches d.f.act d.node.evs r ts support = true ∨
    ∃ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (i : Nat) (name : String),
      d.node.evs = pre ++ e :: post ∧ e.boundRefs[i]? = some name ∧
      r = .binding d.f.act name ∧ x.sourceAt pre e i name ts support)

end

/-- Part 5c4c1. The same cut may witness several event boundaries. -/
def RowPrefixPositions : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    (∀ pre, pre <+: d.node.evs → ∃ s prior, d.boundary pre s prior) ∧
    (∀ pre s prior, d.boundary pre s prior → d.prefixPosition pre s prior) ∧
    (∀ x : RowAccess d.toRowRun, (∃ pre e sa, x.atEvent pre e sa) ∧
      ∀ pre e sa, x.atEvent pre e sa → x.positionFacts sa)

/-- Part 5c4c2. Include the lookup before a name's first binding. -/
def RowPrefixBindings : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    d.sourceRecords ∧
    ∀ pre s prior, d.boundary pre s prior →
      (∀ name ∈ d.node.evs.flatMap Ev.boundRefs,
        (boundSoFar d.f.act prior).lookup name = (d.captures pre).refs.lookup name) ∧
      (∀ e post, d.node.evs = pre ++ e :: post → d.formations pre e s prior)

/-- Part 5c4c3 needs only the record clause from part 5c4c2. The entry
selections and `heldWellFormed` hold in the store before every access and
in the store the row leaves, which part 4's `RowHeldWellFormed`,
`RowEntriesApart` and `RowEntriesTyped` read. -/
def RowPrefixReferences : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty), d.sourceRecords →
    (∀ x : RowAccess d.toRowRun,
      (∀ name, rootSel x.before d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name)) ∧
      heldWellFormed x.before d.f.act = true) ∧
    (∀ name, rootSel d.store d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name)) ∧
    heldWellFormed d.store d.f.act = true

/-- At a defined step of a running frame, a path below a reference parameter
and a path below the state an atomic statement of the function opens select
storage apart, whether or not the row reaches the parameter [OWN-7]: nothing
passed to the function names a state it opens [SHARE-2, WAIT-1]. The answer
`Query.apart` gives of them is true in the store the step starts from, in
either order. The run says so, whatever is known of the machines passed
(`OpenBelow.entry_apart`); no answer of the judgment is taken for it. -/
def ParameterStateApart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowRun C P Ty) (name : String) (t : Ty)
    (binder : String) (p q : RPlace Ty),
    (name, t, .ref) ∈ d.b.params → binder ∈ d.b.atomicBinders →
    p.root = .refParam name → q.root = .state binder → p.hasDeref = false → q.hasDeref = false →
    (Query.apart p q).holds d.R.tc (d.R.val d.m d.f) d.m.store d.f.act = true ∧
      (Query.apart q p).holds d.R.tc (d.R.val d.m d.f) d.m.store d.f.act = true

/-- Part 5c4c4. Compare in each intermediate store and after the row. -/
def RowPrefixWindows : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    (∀ pre s prior, d.boundary pre s prior → ∀ p dest post,
      d.node.evs = pre ++ .pop p dest :: post → d.endTake pre p dest s prior) ∧
    (∀ x : RowAccess d.toRowRun, RowComparisons d.context (d.R.val d.m d.f) d.m.store x.before d.f.act) ∧
    RowComparisons d.context (d.R.val d.m d.f) d.m.store d.store d.f.act

/-! ### Part 5c4d, a binding and a surviving edit -/

/-- The value is untouched or the change is confined to a slot, even
when the new slot value is a hole. Equal numbers of parts alone would
allow an edit of a boundary. -/
def SegmentSlotEdit (v v' : Owned) : Prop :=
  v = v' ∨ ∃ j rest w, v.setAt (Layout.slots :: j :: rest) w = some v'

theorem SegmentSlotEdit.extent {Ty : Type} {tc : TypeCells Ty} (h : LawfulCells tc)
    {t : Ty} (ht : tc.segmented t = true) {v v' : Owned} (edit : SegmentSlotEdit v v') (i : Nat) :
    tc.segmentExtent t v i = tc.segmentExtent t v' i := by
  rcases edit with rfl | ⟨j, rest, w, he⟩
  · rfl
  · exact h.segmentExtent_setAt t ht he i

section
variable {Ty : Type} [DecidableEq Ty]

/-- A re-slice from captured elements reads no descriptor. -/
def Loc.knownStorageStep (tc : TypeCells Ty) (val : Valuation) (s : Store) (act : ActId)
    (l : Loc Ty) (q : Place) (step : StepR Ty) : Prop :=
  step.isSlot = true ∧ ∃ n : Nat, l.known.steps[n]? = some step ∧
    concretize tc val s act (l.known.take n) = some (.one q)

/-- The two ways to reach a step whose base is one storage place. -/
def Loc.storageStep (tc : TypeCells Ty) (val : Valuation) (s : Store) (act : ActId)
    (G : TargetMap) (l : Loc Ty) (q : Place) (step : StepR Ty) : Prop :=
  l.knownStorageStep tc val s act q step ∨ (step.isSlot = true ∧
   (∃ (a : RPlace Ty) (t : Nat × String) (suf : List (StepR Ty)) (crossed : PathCrossings) (start : Sel) (n : Nat),
      l = .cover a t suf crossed ∧ G t = some start ∧
      suf[n]? = some step ∧ stepsFrom tc val s start (suf.take n) = some (.one q)))

/-- A keyed step reads the enclosing aggregate. Its sparse support can
change without moving the map or changing its shape. -/
def RowEdit.mapBaseKept (before after : Store) (q : Place) : StepR Ty → Prop
  | .key _ | .keys _ => ∃ h t ps ps', before.get? q = some (.owned (.agg h t ps)) ∧
      after.get? q = some (.owned (.agg h t ps'))
  | _ => True

/-- Protection is a conclusion about each step on both walks. In
particular a selection of no elements still depends on its base.
The edit classification licenses `SegmentSlotEdit.extent` [TYPE-12]. -/
def RowSelection.observedAt (tc : TypeCells Ty) (val : Valuation) (act : ActId)
    (uses : Place → StepR Ty → Prop)
    (before after : Store) (access : Access) (w : RowSelection Ty) : Prop :=
  rootSel before act w.loc.root = rootSel after act w.loc.root ∧
  ∀ q step, uses q step →
    ((∃ p ∈ w.targets, q.covers p = true) ∨ ∃ b ∈ w.held.base, q.covers b = true) ∧
    (access.kind ≠ .read → ∀ i ∈ [Layout.len, Layout.head, Layout.cap],
      access.place.covers (q.below [i]) = false) ∧
    wordAt after q Layout.len = wordAt before q Layout.len ∧
    wordAt after q Layout.head = wordAt before q Layout.head ∧
    wordAt after q Layout.cap = wordAt before q Layout.cap ∧
    RowEdit.mapBaseKept before after q step ∧
    ∀ t i, step = .segment t i → ∃ v v', before.get? q = some (.owned v) ∧
      after.get? q = some (.owned v') ∧ SegmentSlotEdit v v' ∧
      tc.segmentExtent t v (val i) = tc.segmentExtent t v' (val i)

def RowSelection.observations (tc : TypeCells Ty) (val : Valuation) (act : ActId) (G : TargetMap)
    (before after : Store) (access : Access) (w : RowSelection Ty) : Prop :=
  w.observedAt tc val act (w.loc.storageStep tc val before act G) before after access

/-- The physical change of a single access. A whole binding includes
reference bindings with no owned address type. Only a
length write can reach a descriptor. It must be at another window.
The update mark changes the prefix test in `keepsTests`, while
`RowAdvance.consume` still clears the selected position. -/
def RowEdit.classified (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (a : Access) (uses : Place → StepR Ty → Prop) : Prop :=
  a.kind = .read ∨ a.place.path = [] ∨ (∃ t, RowEdit.addressTy tc s rt a.place = some t) ∨
    (∃ (q : Place) (t : Ty), a.kind = .write ∧ a.place = q.below [Layout.len] ∧
      RowEdit.storageAt tc s rt q = some t ∧ ∀ step, ¬ uses q step)

/-- The bindings read before the first projection of a resolved walk. -/
def RowEdit.bindingsKept (act : ActId) (name : String) (r : SRoot) (a : Access) : Prop :=
  a.kind = .read ∨
    (a.place.root ≠ .binding act name ∧
      match r with
      | .refParam x => a.place.root ≠ .binding act (entryName x)
      | .state x => a.place.root ≠ .binding act x
      | _ => True)

end

/-- Replay under a fixed table of declarations. The first conclusion
uses the known path alone. The second also follows the selection from
the map, under the same identity. The access proof supplies the physical
edit, the binding and prefix protections and the length exclusion. -/
def RowEditWalk : Prop :=
  ∀ (P Ty : Type) [DecidableEq Ty] (tc : TypeCells Ty) (val : Valuation)
    (rt : Root → Option Ty) (b : Body Ty) (act : ActId) (strand origin : StrandId)
    (r : StrandReach) (row next : Row P) (s u : Store) (a : Access) (added : List RowEvent)
    (h : Holder Ty) (w : RowSelection Ty),
    LawfulCells tc → rangesWellFormed s = true → RowAdvance r row s a added next u →
    .deref ∉ w.loc.known.steps → RowEdit.bindingsKept act h.name w.loc.root a →
    keepsPathTests strand origin a w = true → w.Outside →
    (w.Known tc val act s rt b h →
      RowEdit.classified tc s rt a (w.loc.knownStorageStep tc val s act) →
      wordsKept tc val s act h.name a w = true ∧
      w.observedAt tc val act (w.loc.knownStorageStep tc val s act) s u a ∧
      w.Known tc val act u rt b h) ∧
    (∀ G, w.Witness tc val act G s rt b h → w.loc.suffixResolved →
      RowEdit.classified tc s rt a (w.loc.storageStep tc val s act G) →
      wordsKept tc val s act h.name a w = true ∧ w.observations tc val act G s u a ∧
      w.Witness tc val act G u rt b h)

/-- Only the running frame has its activation on the reached stack.
A write to one of its bindings therefore leaves every older frame's
statement bindings unchanged in the search by `stackRootTy`. -/
def FramesDistinct : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) {K : Machine P → Prop} (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P), R.ReachedWith K m → R.Running m s st f →
    ∀ g ∈ st.frames, g.act = f.act → g = f

/-- Use the pre-event witnesses, including the old value of a name
being rebound. Each valid new holder gets one coherent witness after
the event, extending the source chosen in the common snapshot. -/
def RowBindingShares : Prop :=
  FramesDistinct → ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    (pre : List (Ev Ty)) (e : Ev Ty) (s s' : Store) (prior later : List RowEvent) (G : TargetMap),
    let val := d.R.val d.m d.f
    let a := d.captures pre
    d.boundary pre s prior → d.boundary (pre ++ [e]) s' later →
    d.prefixFacts pre s prior → d.formations pre e s prior →
    targetsShared d.R.tc val s (d.R.rootTy d.st.frames s) d.b d.f.act G a.input = true →
    ∀ h ∈ (evStep d.context a.input e).1.holders, h.invalid = none → h.name ∈ e.boundRefs →
      ∃ (p : RPlace Ty) (sel : Sel), e.formedPlace d.context h.name = some p ∧
        resolveFormation d.context val s d.f.act a.refs p = some sel ∧
        (HeldFrozen s' d.f.act d.b h ∨
          ∃ w : RowSelection Ty, w.loc ∈ resolve a.input p ∧ w.held.selects sel = true ∧
            RowSelection.Witness d.R.tc val d.f.act G s' (d.R.rootTy d.st.frames s') d.b h w)

/-- No final survival hypothesis. The holder may be ended or rebound
in the very next event. A marked take uses the write test.
This statement covers the end take's reads and destination write, and the
path and handle reads of an atomic begin. `RowPopShares` handles the end
take's last-slot consumption and length write. The row induction handles the
write that installs an atomic binder.

Neither the tests nor the equality of descriptors are inputs. The access
kept (`RowAccess.Keeps`) also writes no descriptor word of a storage a cover
selects a slot of, nor of a cover's range base (`slotWordsKept`).

The selection of the access's own location in the store before the access
is a premise (`CompareAt` asks for it). The row induction (#1334) advances
through the accesses of one event, using the applicable access theorem at
each earlier access:
- an access after reads only, where the store is the boundary store, by
  `targetsShared` and `RowComparison.operand`;
- an assignment's write, after the consumption of its operands, which leave
  every descriptor word the selection reads as it was, because the holder of
  the written place survived them [SET-1, REF-2];
- an end take's last-slot consumption and length write are `RowPopShares`'s,
  which asks no such selection: both are at the window the take's first
  length read resolved at the event boundary (`RowPrefixWindows`);
- an exchange's second write: both reads leave the store as it is, and the
  argument premise (`exchangeKept`, [OP-11]'s exclusion of a possible
  ancestor) leaves the first write equal to or apart from each place the
  second operand may name. It is therefore above no place the second
  operand's reference selects, so the reference survives it and the second
  target still selects the address saved by its read.

Reads, including reads of atomic binders, preserve the store and hence its
declared root types. For writes and consumptions the row induction (#1334)
supplies root type equality using `FramesDistinct` and the protection of the
running activation's atomic binders proved from the matched event and access.
`stackRootTy` reads the type of an atomic statement's state from the binders
that hold it. The binder-installing write can change that lookup. -/
def RowEditShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    (pre : List (Ev Ty)) (e : Ev Ty) (s : Store) (prior : List RowEvent) (G : TargetMap)
    (x : RowAccess d.toRowRun) (sa : SAccess Ty) (h : Holder Ty) (w : RowSelection Ty),
    let val := d.R.val d.m d.f
    let a := (d.captures pre).input
    d.boundary pre s prior → d.prefixFacts pre s prior →
    x.atEvent pre e sa → x.factsAt sa →
    (∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none) →
    CompareAt d.context val d.m.store x.before d.f.act →
    (∃ (l : Loc Ty) (y : Sel), l ∈ sa.locs ∧ l.selectsUnder d.R.tc val x.before d.f.act G y ∧
      x.access.place ∈ y.places) →
    (x.access.kind ≠ .read → d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before) →
    (∀ n p guard, e = .atomicBegin n p guard → x.access.kind = .read) →
    targetsShared d.R.tc val s (d.R.rootTy d.st.frames s) d.b d.f.act G a = true →
    h ∈ a.holders → h ∈ (evStep d.context a e).1.holders → h.invalid = none → h.name ∉ e.boundRefs →
    w.Witness d.R.tc val d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h →
    x.KeepsPath h w ∧ w.observations d.R.tc val d.f.act G x.before x.after x.access ∧
    w.Witness d.R.tc val d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b h

/-- The two accesses of an end take that write a place of the window: its
consumption of the last slot and its length write. The window is no proper
ancestor of the surviving holder's selections, save a descriptor word of it,
and covers no range base (`RowPop.window_noProper`), so the consumed slot,
which lies below the window, covers none of them and no range base. It may lie inside a selected
place, as when the holder names the window itself. The length write needs
to exclude storage steps of the holder's location at the window, including
a step selecting an empty range. A step ending in `next` or `free` is apart from the filled slots
but [TYPE-10] rejects its formation. A positive `apart` answer used for an
empty range needs the comparison at the enclosing window and the holder's
range base. Separation from the filled slots alone only protects against the
consumption. The proof needs to connect the static survival answer to these
stronger protections without using `RowInvalidationSound`. Both accesses are
at the window the take's first length read resolved at the event boundary
(`RowPrefixWindows`), so the statement asks no selection of the access's own
location in the store before it. The result binding is written after the
length, so a window under that binding is shortened before it is replaced. -/
def RowPopShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    (pre : List (Ev Ty)) (e : Ev Ty) (s : Store) (prior : List RowEvent) (G : TargetMap)
    (x : RowAccess d.toRowRun) (sa : SAccess Ty) (h : Holder Ty) (w : RowSelection Ty),
    let val := d.R.val d.m d.f
    let a := (d.captures pre).input
    d.boundary pre s prior → d.prefixFacts pre s prior →
    x.atEvent pre e sa → x.factsAt sa →
    (∃ p dest, e = .pop p dest ∧ sa.kind ≠ .read ∧ sa.place ≠ none) →
    CompareAt d.context val d.m.store x.before d.f.act →
    (d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before ∧
      ∀ n ∈ d.b.atomicBinders, x.access.place ≠ Place.binding d.f.act n) →
    targetsShared d.R.tc val s (d.R.rootTy d.st.frames s) d.b d.f.act G a = true →
    h ∈ a.holders → h ∈ (evStep d.context a e).1.holders → h.invalid = none → h.name ∉ e.boundRefs →
    w.Witness d.R.tc val d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h →
    x.KeepsPath h w ∧ w.observations d.R.tc val d.f.act G x.before x.after x.access ∧
    w.Witness d.R.tc val d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b h

/-! ### Part 5c4e, the induction and its call projection -/

/-- Part 5c4e: a row keeps the running frame's map: a realized row whose frame
reads below its target identities under `G` on entry, in the store the step
starts from, has the state after its node read below them under `G` in the
store the row leaves. A frame arrives at no head within a row. -/
def RowKeepsSharing : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) (G : TargetMap),
    targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G d.input = true →
    targetsShared d.R.tc (d.R.val d.m d.f) d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act G d.output = true

/-- Part 5c4e: `RowInvalidationSound`'s tests in the case of two covers of one
target identity: where the static access an access
matches and the surviving holder have covers of one identity
(`RowAccess.SharesCover`), the access passes REF-2's tests for the places
the holder's selection selects and its range path (`keepsPathTests`). The test
of its selecting key sets, which `keepsTests` adds, is not a question of
covers: it stays with `RowInvalidationSound`. -/
def RowCoversApart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    ∀ (x : RowAccess d.toRowRun) (h : Holder Ty) (w : RowSelection Ty), x.Matched → x.SurvivesTo h →
    RowSelected d.toRowRun h x.before x.prior w → x.SharesCover h →
    keepsPathTests d.strand (d.m.originOf d.strand) x.access w = true

/-- The comparison needed by the waiting frame at a call or update.
The argument binding comes from the machine's call. Compare each
substituted write against every alternative before choosing witnesses.
Only a structural write is compared: a store to a primitive asks no prefix
question [REF-2], and the place it selects can be a proper prefix of a
holder's selection through another variant's payload. -/
def RowCallApart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty) (e : Ev Ty)
    (fn off i : Nat) (cb : Body Ty) (args : List (Arg Ty)) (ws : List (RPlace Ty))
    (entry : P) (bindings : List (String × Held)) (dest : List Place) (resume : P)
    (r : RowEntry) (p : RPlace Ty) (v : Held) (h : Holder Ty) (held : Held),
    let c := d.context
    let a := stateBeforeLast c d.input d.node.evs
    d.ctl = .call entry bindings dest resume → d.node.evs.getLast? = some e →
    e.callee = some (fn, ws) → d.R.prog[fn]? = some cb →
    (match e with
     | .call _ actual _ _ false => args = actual ∧ off = 0
     | .update _ _ actual _ => args = actual ∧ off = 1
     | _ => False) →
    args[i]? = some (.ref p) → bindings[i + off]? = some (r.path.param, v) →
    r ∈ cb.row → r.cat = .writes → (i, r.cat, r.path.subst p) ∈ substRow cb args off →
    h ∈ a.holders → h ∈ (evStep c a e).1.holders → h.invalid = none →
    d.store.root? (.binding d.f.act h.name) = some held →
    ((d.b.placeTy d.R.tc (r.path.subst p)).map d.R.tc.primitive).getD false = false →
    (∀ l ∈ resolve a p, ∀ t ∈ h.targets,
      mayProperPrefixAt c (l.extend (r.path.steps.map RowStep.toStepR)) t = false) →
    ∀ q ∈ heldRowPlaces r.path (some v), (∀ y ∈ held.targets.getD [],
      machineRel.properPrefix q y = false) ∧ ∀ b ∈ held.base, q.covers b = false

/-- Every event boundary keeps a common location witness for each
valid holder outside every frozen value, using the target map the frame had
on entry. -/
def RowBoundaryWitnesses : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) (G : TargetMap),
    targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G d.input = true →
    ∀ pre s prior, d.boundary pre s prior →
      ∀ h ∈ (d.captures pre).input.holders, h.invalid = none →
        HeldFrozen s d.f.act d.b h ∨
          ∃ w : RowSelection Ty, w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G s (d.R.rootTy d.st.frames s) d.b h

/-- The induction carries every currently valid holder at every
boundary. Its tests for the final survivors apply to an arbitrary
`RowSelected` witness, even if a different location supplied sharing. -/
def RowSharingInduction : Prop :=
  FramesDistinct → RowComparisonSound → RowPrefixCorrespondence → RowBindingShares → RowEditShares →
    RowPopShares →
    RowBoundaryWitnesses ∧
    RowKeepsSharing ∧ RowCoversApart ∧ RowCallApart

/-! ### Part 6, preservation under an access that ends no selection

Item 923 restated parts 4 to 6 (`RowAccess.Matched`, `RowSelected`,
`RowAccess.Keeps`). The shape at the finish uses two occupancy facts,
one for projecting a value and one for filling the holes in a value. -/

/-- A non-invalidating access after the holder's last binding keeps the
same selection and its bounds, existence, validity and typed position, and
the shape of what it selects outside the activation [REF-1, REF-2, REF-4,
WIN-1, TYPE-2]. -/
def RowSelectionKept : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    ∀ (x : RowAccess d.toRowRun) (h : Holder Ty) (w : RowSelection Ty), x.Matched → x.SurvivesTo h →
    ¬ BindsRoot (.binding d.f.act h.name) x.added →
    RowSelected d.toRowRun h x.before x.prior w → x.Keeps h w →
    RowSelected d.toRowRun h x.after (x.prior ++ x.added) w

/-- An access after the last binding of a reference into a frozen value that
writes at none of the handles and key sets it depends on keeps the reference,
its bounds, existence, validity and typed position, and the shape of what it
selects: no access writes in a frozen value [REF-1, REF-2, SHARE-1]. -/
def RowFrozenKept : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    ∀ (x : RowAccess d.toRowRun) (h : Holder Ty) (held : Held), x.Matched → x.SurvivesTo h →
    ¬ BindsRoot (.binding d.f.act h.name) x.added →
    RowFrozen d.toRowRun h x.before x.prior held →
    (x.access.writes = true → held.selectors.any x.access.place.covers = false) →
    RowFrozen d.toRowRun h x.after (x.prior ++ x.added) held

/-- At every boundary of a row a location of each valid reference variable
that holds a reference into a frozen value selects that reference: the part
of the location up to the handle it crosses selects the handle, which the
events the reference survived left in place (`FrozenAt`) [REF-1, SHARE-1]. -/
def RowFrozenLocated : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    ∀ pre s prior, d.boundary pre s prior →
      ∀ h ∈ (d.captures pre).input.holders, h.invalid = none →
        ∀ held, s.root? (.binding d.f.act h.name) = some held → held.intoFrozen = true →
          d.b.isRef h.name = true →
          ∃ l ∈ h.targets, locHolds d.R.tc (d.R.val d.m d.f) s d.f.act l (held.targets.getD []) held.base = true

/-- For projection from a live binding, a reached entry target or the
state of the statement open on entry (`rowEntryTargets`), a selected place
at the finish either holds a value or meets the descriptor's occupancy test
[WIN-1, OP-4, SHARE-3]. An exact entry target and the whole open state have
their own fits. A pending destination can still be empty. -/
def RowSelectedOccupied : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    ∀ (h : Holder Ty) (w : RowSelection Ty), h ∈ d.output.holders → h.invalid = none →
    RowHolds d.toRowRun h d.store d.events w →
    fitsIn d.R.tc d.store d.b d.f.act d.ctl.pendingDest d.output = true →
    let entries := rowEntryTargets d.m.store d.b d.f.act d.j
    ∀ q ∈ w.targets,
      (outsideAct d.f.act q = false ∨ ∃ e ∈ entries, e.covers q = true ∧ e ≠ q) →
      q ∉ entries → (∀ p ∈ d.ctl.pendingDest, p.covers q = false) →
      d.store.holds q = true ∨ slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = true

/-- To restore a larger external selection's shape, each outermost entry
target below it that is a slot must count as filled [WIN-1]. Its contents
alone cannot establish this. Repeated targets at the same place count as
one, and the control may still owe a write over the target [OP-12]. -/
def RowOuterEntryOccupied : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty),
    ∀ (h : Holder Ty) (w : RowSelection Ty), h ∈ d.output.holders → h.invalid = none →
    RowHolds d.toRowRun h d.store d.events w →
    fitsIn d.R.tc d.store d.b d.f.act d.ctl.pendingDest d.output = true →
    let entries := rowHoles d.m.store d.b d.f.act []
    ∀ q ∈ w.targets, outsideAct d.f.act q = true → (∀ x, q.root ≠ .constant x) →
      (∀ z ∈ entries, z.covers q = false) →
      ∀ e ∈ entries, q.covers e = true → q ≠ e →
      (∀ p ∈ d.ctl.pendingDest, p.covers e = false) →
      (∀ z ∈ entries, z.covers e = true → z = e) →
      slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) e = true

/-- A valid output holder selected at the row's end selects values of its
declared referent or element type's shape, but at the place the control
writes later, where the values the frame holds fit (`fitsIn`): within the
activation as parts of live bindings, at the entry targets as parts of them,
in the open state by `openStateFit`, and elsewhere by restoring the entry
targets in the shape `RowHolds` gives. The new begin binder awaits guard
evaluation [REF-4, WIN-1, OP-12, SHARE-3]. The two occupancy statements
above separate these uses of the descriptor. At a last binding,
`RowLastBinding` supplies a selection and `RowBindingOccupied` gives
occupancy for any such selection. -/
def RowHeldFit : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    ∀ (h : Holder Ty) (w : RowSelection Ty), h ∈ d.output.holders → h.invalid = none →
    RowHolds d.toRowRun h d.store d.events w →
    fitsIn d.R.tc d.store d.b d.f.act d.ctl.pendingDest d.output = true →
    heldFits d.R.tc d.store (referentHoles (d.ctl.waitingBinder d.node) h.name d.ctl.pendingDest)
      d.b h.name w.held = true

/-- At each event boundary of the row, each place of `rowEntryTargets`
outside the activation that is among its storage's filled slots
(`slotFilled`) in the store the row starts from still is: an access consumes
such a slot only through a write that would overlap the reached entry target
[WIN-1, EFF-5]. `entryOccupancyKept` proves this clause on its own
(`EntryOccupancyKept`). Each holder the analysis keeps valid has a selection
(`RowHolds`) in the store there. Each place it selects that is a slot of a
storage in the activation, or lies strictly under a reached entry target or
the open statement's captured state (`rowEntryTargets`), is among the
storage's filled slots. So is each place of `rowEntryTargets` strictly inside
a place it selects outside the activation, which its shape there exempts
[REF-1, REF-2, REF-4, WIN-1, OP-4]. Each key set the reference depends on is
live there [PRE-1, REF-2]. A reference into a frozen value fits with no
place exempt, since a row writes none there [SHARE-1]. A holder the node's last event
invalidates is included at the boundary before that event, where a call still
passes the reference it holds. The row's end is its last boundary, where
`RowHeldFit` reads the key sets for the liveness part of `heldFits`. -/
def RowBoundarySelected : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowDone C P Ty),
    ∀ pre s prior, d.boundary pre s prior →
      (∀ t ∈ rowEntryTargets d.m.store d.b d.f.act d.j, outsideAct d.f.act t = true →
        slotFilled d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) t = true →
        slotFilled d.R.tc s (d.R.rootTy d.st.frames s) t = true) ∧
      ∀ h ∈ (d.captures pre).input.holders, h.invalid = none →
        ∃ w, RowHolds d.toRowRun h s prior w ∧
          (∀ q ∈ w.targets,
            (outsideAct d.f.act q = false ∨ ∃ t ∈ rowEntryTargets d.m.store d.b d.f.act d.j,
              t.covers q = true ∧ t ≠ q) →
            slotFilled d.R.tc s (d.R.rootTy d.st.frames s) q = true) ∧
          (∀ q ∈ w.targets, outsideAct d.f.act q = true → ∀ t ∈ rowEntryTargets d.m.store d.b d.f.act d.j,
            q.covers t = true → t ≠ q → slotFilled d.R.tc s (d.R.rootTy d.st.frames s) t = true) ∧
          selectorRootsLive s w.held = true ∧
          (w.held.intoFrozen = true → heldFits d.R.tc s [] d.b h.name w.held = true)

/-- At a row's end, the declared type the stack gives an object whose state
the statement open on entry holds (`rootTy`) is the declared type of each of
the statement's bindings that names it [SHARE-2]. Each begin checks every statement binding on the
stack that names the object against its creation (`beginAtType`); this
carries that agreement to the end of a row the statement stays open
across. `RowHeldFit` reads it to type the places under the open state. -/
def OpenStateRootTyped : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) (x : String) (t : Ty) (q : Place),
    x ∈ d.b.openBinders d.j → d.b.decl? x = some (t, .ref) → boundState d.m.store d.f.act x = some q →
    d.R.rootTy d.st.frames d.store q.root = some t

/-- Part 6c3: in the input, output and every event prefix of a node
of an accepted, formed program, each location of a valid reference
variable rooted at an own-mode binding has that binding live [REF-1,
REF-2]. An earlier event of the same node can introduce a holder
that the final event invalidates. The projection uses it at a row's states
(`d.input`, `d.output`), where a value the binding held no longer fits once
the binding is dead. -/
def ValidRootsLive : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (fn j : Nat) (b : Body Ty)
    (a : AState Ty),
    accepted R.tc R.pr R.prog = true → programFormed R.tc R.pr R.prog = true → R.prog[fn]? = some b →
    (R.stateAt fn j = some a ∨ R.outAt fn j = some a ∨
      ∃ node input pre, b.nodes[j]? = some node ∧ R.stateAt fn j = some input ∧ pre <+: node.evs ∧
        a = pre.foldl (fun s e => (evStep (ctxAt R.tc (R.pr fn) b j) s e).1) input) →
    ∀ h ∈ a.holders, h.invalid = none → ∀ l ∈ h.targets, ∀ x, l.root = .binding x →
      b.isOwn x = true → x ∈ a.live

/-! ## Edges and waiting frames -/

/-- Block E (#926): agreement with the state after a node is agreement with
the state on entry to each node its edges reach, a successor or the loop
head its backedge returns to, whatever the declared types of the roots
(`rootTy`). A node's state joins its forward predecessors'; a loop head's
gives its reference variables the entering edges' descriptions joined with
what its summary holds of its backedges, validity meeting over both
(`enterHolders`), each variable its loop may rebind with the head's opaque
identities in place of its captured symbols (`Holder.atHeader`). So the
agreement after the edge is under the valuation the step carries the frame's
to (`CapturesCarried`), which gives those identities values under which a
location selects what the variable holds. The program is formed (`programFormed`): an edge is the
structural graph's (`Body.edgesFormed`), so the pass judged the state it
reaches against the node it leaves, and the scopes agree where the edges meet
(`scopesClosed`). -/
def EdgeKeepsAgreement : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (fn j k : Nat) (b : Body Ty)
    (node : Node Ty) (o a : AState Ty) (val val' : Valuation) (store : Store) (trace : History)
    (rootTy : Root → Option Ty) (act : ActId) (holes releasing : List Place),
    accepted R.tc R.pr R.prog = true → programFormed R.tc R.pr R.prog = true → R.prog[fn]? = some b →
    b.nodes[j]? = some node → (k ∈ node.succ ∨ node.back = some k) → R.outAt fn j = some o →
    R.stateAt fn k = some a → CapturesCarried R.tc (reboundAt b k) a val val' store act →
    frameAgrees R.tc val store trace rootTy b act holes releasing o = true →
    frameAgrees R.tc val' store trace rootTy b act holes releasing a = true

/-- At a cut just above `f`, older bindings cannot name its activation.
This includes entry copies and the base of an empty range. The result for an older caller is saved in the callee, so
the destination check starts at `f` itself. -/
def olderFramesOutside {P : Type} (store : Store) (f : Frame P) (older : List (Frame P)) : Bool :=
  let outside := outsideAct f.act
  (f :: older).all (fun g => g.dests.all outside) &&
    older.all fun g =>
      g.act != f.act && (store.activation g.act).all fun h =>
        (h.targets.getD []).all outside && h.base.toList.all (fun b => outside b.toPlace)

/-- The order of activations and references at every cut of a stack. -/
def StackOrdered {P : Type} (store : Store) (frames : List (Frame P)) : Prop :=
  ∀ younger f older, frames = younger ++ f :: older → olderFramesOutside store f older = true

/-- Block F (#1146): the order holds on reaching the machine and in the
store after a running row. Its new control destination has yet to be saved
and may belong to the running activation. -/
def WaitingStackOrder : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) {K : Machine P → Prop} (m : Machine P),
    R.ReachedWith K m →
    (∀ st ∈ m.strands, StackOrdered m.store st.frames) ∧
    (∀ s st f store evs ctl, R.Running m s st f →
      R.result m st f = .ok store evs ctl → StackOrdered store st.frames)

/-- An actual in-place update at the point that pushed the callee.
The two nodes are looked up before the call and at entry. A common
resume node does not identify which call ran. -/
structure UpdatePush {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) where
  before : Machine P
  after : Machine P
  strand : StrandId
  st : Strand P
  caller : Frame P
  callers : List (Frame P)
  store : Store
  events : List RowEvent
  callee : Frame P
  args : List (String × Held)
  dest : Place
  resume : P
  fn : Nat
  j : Nat
  fa : Nat
  ctx : Ctx Ty
  input : AState Ty
  node : Node Ty
  body : Body Ty
  target : RPlace Ty
  actuals : List (Arg Ty)
  written : List (RPlace Ty)
  step : R.StepFrom before strand st after
  pending : st.pending = []
  mode : st.mode = .run
  frames : st.frames = caller :: callers
  point : R.nodeOf caller.point = some (fn, j)
  lookup : nodeAt? R.tc R.prog R.pr fn j = some (ctx, input, node)
  last : node.evs.getLast? = some (.update target fa actuals written)
  result : R.result before st caller = .ok store events (.call callee.point args [dest] resume)
  entry : R.nodeOf callee.point = some (fa, 0)
  declared : R.prog[fa]? = some body
  pushed : ∃ st', after.strand? strand = some st' ∧
    st'.frames = callee :: { caller with point := resume } :: callers
  saved : callee.dests = [dest]

/-- The call proof establishes strict separation at the actual update,
including an update of a whole primitive binding [OP-12, EFF-5]. -/
def UpdateEntryApart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (u : UpdatePush R),
    (writeEntryPlaces u.after.store u.body u.callee.act).all (apartFromDest [u.dest]) = true

/-- The writes of one particular adjacent pair while the caller waits.
Its callee may have moved to another node or pushed a further frame. -/
def SeqRun.WaitingWrites {C P Ty : Type} (R : SeqRun C P Ty) (m : Machine P)
    (s : StrandId) (upper lower : ActId) (dest : Place) (ws : List Place) : Prop :=
  ∃ (st : Strand P) (younger : List (Frame P)) (f g : Frame P) (older : List (Frame P))
      (fn j : Nat) (b : Body Ty), m.strand? s = some st ∧
    st.frames = younger ++ f :: g :: older ∧ f.act = upper ∧ g.act = lower ∧
    f.dests = [dest] ∧ R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
    ws = writeEntryPlaces m.store b upper

/-- Block F (#1144): propagate separation for the saved destination as
long as the same pair waits, without reselecting the place at resumption. -/
def WaitingDestApart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P)
    (s : StrandId) (st : Strand P) (waiting : StrandId) (upper lower : ActId)
    (d : Place) (old new : List Place),
    R.StepFrom m s st m' → R.WaitingWrites m waiting upper lower d old →
    R.WaitingWrites m' waiting upper lower d new →
    old.all (apartFromDest [d]) = true → new.all (apartFromDest [d]) = true

/-- Block F, part 4 (#1144): a realized row step of a running frame that agrees
keeps the frames that wait on calls in agreement, but at the place the
step's control writes later. What the step writes to another activation's binding is
under a place a `writes` entry of the running frame's row selects
(`WritesUnderRow`), which lies, frame by frame down the stack, in a waiting
frame's activation, in the state of an object it has a statement open on, or
under one of its own `writes` entries' places, and is in no binding it holds
dead (`waitsHeld`). A structural write is also under a
structural entry of each frame's (`structuralWritesCovered`, `waitsHeld`), and
is no proper prefix of a place a reference the waiting frame holds valid
selects. `waitsHeld` says no such thing of a write to a primitive, which keeps
the references because no typed place lies below the one written. And the
written place is a part of the writer's parameter's type in every value that
contains it (`refsTyped`). A descriptor word on the way to a held target is
told apart from such a write by the storage types the second invariant gives
(`Realized.AllShare`), which holds at the last machine of the run before the
row (`Realized.AgreedRun`). The frames are valued as at the step's machine (`Realized.valuedAt`): a frame that
waits keeps every symbol's value across the step (`CapturesKept`). -/
def SuspendedFramesAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (ctl : Control P),
    R.Reached m → R.Running m s st f → st.frames = f :: callers →
    R.FrameAgreesAt m st.frames f [] [] → R.SuspendedAgree m st.frames [] f callers → R.AgreedRun m →
    R.result m st f = .ok store evs ctl →
    (R.valuedAt m).SuspendedAgree (m.afterRow s store evs) st.frames ctl.pendingDest f callers

/-- Block F, part 4 (#1145): a
realized row step that creates an object keeps the frames that wait on
calls in agreement once its control has made its two writes, the new object's
root and the handle's binding `d` of the running frame's activation,
which the agreement just after the row exempts (`SuspendedFramesAgree`, whose
conclusion is the premise here). The frames are judged with the stack of the
step's machine and valued as at it (`Realized.valuedAt`). `CreateStepAgrees`
takes it for the frames that wait. `createKeepsSuspended` proves it. -/
def CreateKeepsSuspended : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.create k w v d n) →
    (R.valuedAt m).SuspendedAgree (m.afterRow s store evs) st.frames [d] f callers →
    (R.valuedAt m).SuspendedAgree m' st.frames [] f callers

/-- Block F, part 2 (#929): at a reached machine whose running frame agrees
with the state on entry to its node, every write its row's step makes
to a binding of another activation lies under the place a `writes` entry `e` of
the frame's row selects below the target `e`'s parameter was passed on entry
(`entryName`): the step's accesses are at places its node's locations select
(`accessesMatch`), a location rooted at a reference parameter is selected
from that parameter's entry binding (`rootSel`), and the row covers each such
location of a write under a `writes` entry (`rowsCover`). -/
def WritesUnderRow : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (a : AState Ty) (store : Store)
    (evs : List RowEvent) (ctl : Control P),
    R.Reached m → R.Running m s st f → R.nodeOf f.point = some (fn, j) →
    R.prog[fn]? = some b → R.stateAt fn j = some a →
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true →
    R.result m st f = .ok store evs ctl →
    ∀ acc ∈ RowEvent.accesses evs, acc.writes = true → OutsideActivation f.act acc.place →
      ∃ e ∈ b.row, e.cat = .writes ∧
        ∃ q ∈ heldRowPlaces e.path (m.store.root? (.binding f.act (entryName e.path.param))),
          q.covers acc.place = true

/-! ## The obligations, one per kind of step -/

/-- Block E (#926): the machine a realized run starts with agrees: the
entry's arguments are bound as a call binds them (`EntryRealized`), and its
state on entry is the entry state, whose reference variables' descriptions
are joined with the header's summary where node 0 is a loop head
(`enterHolders`). -/
def StartAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty),
    R.Reached (Machine.start R.code) → R.AllAgree (Machine.start R.code)

/-- Block E (#1072): a step a strand owes after a scope exit or a close, a release
or an end of life, keeps the invariant. -/
def OwedStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending ≠ [] → R.AllAgree m'

/-- Block D (#817): a realized row step that goes on at a node of its
function keeps the invariant (`RowEventsAgreeShared`, `EdgeKeepsAgreement`,
`SuspendedFramesAgree`). -/
def GotoStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.goto n) → R.AllAgree m'

/-- Block E (#1071): a realized row step that leaves scopes keeps the
invariant: the bindings that leave scope, and the releases the strand then
owes. -/
def ScopeExitStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (es : List String) (rs : List (Place × (Owned → List ObjId))) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.scopeExit es rs n) → R.AllAgree m'

/-- Block D (#817): a realized row step that creates an object keeps
the invariant. -/
def CreateStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.create k w v d n) → R.AllAgree m'

/-- Block F, part 3 (#930): a realized row step that calls keeps the
invariant: the callee's frame agrees with its entry state, and the caller
waits on it. -/
def CallEntryAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (dests : List Place) (resume : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.call entry args dests resume) → R.AllAgree m'

/-- A realized row step that ends in a self-tail transfer keeps the
invariant: the activation that replaces the running one agrees with the
entry state of the function, and every frame below waits for it as it waited
for the replaced one. -/
def TailStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.tail entry args rel) → R.AllAgree m'

/-- Block F, part 3 (#930): a realized row step that returns keeps the
invariant: the caller resumes with its result written. -/
def ReturnAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (r : List Owned),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.ret r) → R.AllAgree m'

/-- Block D (#1514): a step of one strand, of whatever kind, leaves every
other strand of the machine as it was and its frames in agreement. -/
def OtherStrandsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s t : StrandId)
    (st other : Strand P),
    R.StepFrom m s st m' → m'.ended = none → t ≠ s → m.strand? t = some other →
    m'.strand? t = some other ∧ R.StackAgrees m' other.awaited (pendingPlaces other.pending) other.frames

/-- A realized row step that starts a strand keeps the invariant: the
starting frame goes on at its node's successor, its arguments moved or copied
into the started strand, whose one frame agrees with the state on entry to
its function [WAIT-3]. -/
def StartStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (dest : Option Place) (n : P) (walk : Option (Owned → List ObjId)),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.start entry args dest n walk) → R.AllAgree m'

/-- A realized row step that joins every strand its frame started, or the one
whose result goes to a binding, keeps the invariant: the strand waits at the
join's node, whose only event is the join (`nodeFormed`), its frame judged
against the state on entry to the node [WAIT-3]. -/
def JoinStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (ctl : Control P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs ctl → ((∃ n, ctl = .join n) ∨ ∃ d n, ctl = .joinOne d n) →
    R.AllAgree m'

/-- A realized row step that gives a further handle keeps the invariant: the
object the handle its node's event reads names gains a handle, written to the
event's binding [EXEC-2]. -/
def ShareStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (o : ObjId) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.share o d n) → R.AllAgree m'

/-- A realized row step that closes a handle keeps the invariant: the binding
of the handle is consumed, and the analysis holds valid no reference to it. -/
def CloseStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (handle dest : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.close handle dest n) → R.AllAgree m'

/-- A realized row step that begins an atomic statement keeps the invariant:
its binding holds the reference to the whole state of the object the handle
it read names, and the strand waits at the begin's node, whose only event is
the begin (`nodeFormed`), its frame judged against the state on entry to the
node, until the statement takes effect [SHARE-2, SHARE-3]. -/
def AtomicBeginStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (o : ObjId) (h : Atomic) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.atomicBegin o h n) → R.AllAgree m'

/-- A realized row step that completes an atomic statement keeps the
invariant: the strand no longer holds the object, whose life may end there if
the statement held its last handle, and the analysis ends every reference
rooted at the statement's state at the end (`evStep`), before the binding's
scope exit that follows (`Body.atomicsFormed`) [SHARE-3, EXEC-2]. -/
def AtomicEndStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.atomicEnd n) → R.AllAgree m'

/-- Block F, part 1 (#819): every other step keeps the invariant: a step of
a strand in the mode that joins, which writes each joined strand's result to
its binding and ends the joined strands' first activations [WAIT-3]; a step
of a strand whose atomic statement has begun and not taken effect, which reads
a guard's word, takes effect, holding the object, and goes on at the
statement's block, or starts its guard's reads again [SHARE-3]; and a step of
a strand with no frame or whose row is not defined, which gives no machine. The
resume of a strand that waited on the host is `HostResumeAgrees`'s. A
realized run reaches no overlap site: `controlMatches` admits no control that
does (`reached_strands`, `OwnProofs/Strands.lean`). -/
def OtherStepsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending = [] →
    ¬ (st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
        R.result m st f = .ok store evs ctl) →
    ¬ st.atHost → R.AllAgree m'

/-- A realized row step that takes an input keeps the invariant: the input's
value, of the shape of its binding's type, goes to the event's binding [EXEC-7]. -/
def InputStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.input d n) → R.AllAgree m'

/-- A realized row step whose host call ends the execution keeps the
invariant, which then asks only that the machine keep its trace [HOST-2]. -/
def EndExecutionStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (name : String) (args : List Owned) (status : Held) (d : Option Place),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.endExecution name args status d) → R.AllAgree m'

/-- A realized row step that calls a host function keeps the invariant. One
that waits leaves the frame at the point the call goes on at, but for the
place its outcome goes to (`Strand.awaited`); one that does not writes what
the host gives and its outcome in the same step [HOST-2, WAIT-2]. -/
def HostCallStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (name : String) (args : List Owned) (waits : Bool) (d : Place) (writes : List Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.host name args waits d writes n) → R.AllAgree m'

/-- The step in which a strand takes the outcome of its host call keeps the
invariant: the outcome fills the one place the strand's first frame did not
hold what its state gives it [HOST-2, WAIT-2]. -/
def HostResumeAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending = [] → st.atHost → R.AllAgree m'

/-- A step of the host keeps the invariant. The host produces the outcome of
a strand's waiting host call, which writes what the host gives through the
call's arguments, or terminates the execution [HOST-2], after which the
invariant asks only that the machine keep its trace. Both invariants hold of
every machine so far (`Realized.AgreedRun`), the one the call was made at
included. -/
def HostStepsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P)
    (src : StepSource),
    R.Reached m → R.AgreedRun m → R.Carries m src m' → (∀ s, src ≠ .strand s) → R.Goes m src m' →
    R.AllAgree m'

/-- Every step keeps the fit of the states strands hold with their
statements' types (`SeqRun.OpenFit`), and that of the storage of the entry's
caller with the types it gave (`SeqRun.CallerFit`). -/
def StepsKeepStates : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P)
    (src : StepSource),
    R.Reached m → R.Edge m src m' → R.AgreedRun m → R.Goes m src m' →
    R.OpenFit m' ∧ R.CallerFit m'

/-! ## The obligations of the second invariant, one per kind of step

Each takes the hypotheses of the frame invariant's obligation of its kind,
`SeqRun.StepFrom` holding both invariants at the step's machine, and
concludes the second invariant at the next machine (`Realized.AllShare`).
Block D's part 5c proves them: the start in part 5c2, the others in part
5c5. -/

/-- Part 5c2: the machine a realized run starts with has the second
invariant: its frame's state on entry reads below the identities of the head
node 0 is, if it is one, under the map those identities take there. -/
def StartShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty),
    R.Reached (Machine.start R.code) → R.AllShare (Machine.start R.code)

/-- Part 5c5: a step a strand owes after a scope exit or a close, a release or an
end of life, keeps the second invariant. -/
def OwedStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending ≠ [] → R.AllShare m'

/-- Part 5c5: a realized row step that goes on at a node of its function
keeps the second invariant (`RowKeepsSharing`,
and `EdgeKeepsSharing` under the frame's valuations before and after the
step, which `CapturesKept` relates by `CapturesCarried`). -/
def GotoStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.goto n) → R.AllShare m'

/-- Part 5c5: a realized row step that leaves scopes keeps the second
invariant. -/
def ScopeExitStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (es : List String) (rs : List (Place × (Owned → List ObjId))) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.scopeExit es rs n) → R.AllShare m'

/-- Part 5c5: a realized row step that creates an object keeps the
second invariant. -/
def CreateStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.create k w v d n) → R.AllShare m'

/-- Part 5c5: a realized row step that calls keeps the second invariant: the
callee's frame on entry to its body, and the caller, which waits while the
callee writes, at the node it resumes at. -/
def CallEntryShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (dests : List Place) (resume : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.call entry args dests resume) → R.AllShare m'

/-- A realized row step that ends in a self-tail transfer keeps the second
invariant: the new activation's frame on entry to its body, and every frame
below, which goes on waiting. -/
def TailStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.tail entry args rel) → R.AllShare m'

/-- Part 5c5: a realized row step that returns keeps the second invariant:
the caller resumes with its result written. -/
def ReturnShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (r : List Owned),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.ret r) → R.AllShare m'

/-- Part 5c5: every other step keeps the second invariant: a step of a
strand in the mode that joins, a step of a strand whose atomic statement has
begun and not taken effect, and a step that gives no machine. -/
def OtherStepsShare : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending = [] →
    ¬ (st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
        R.result m st f = .ok store evs ctl) →
    ¬ st.atHost → R.AllShare m'

/-- Part 5c5: a realized row step that starts a strand keeps the second
invariant: the starting frame at its node's successor, and the started
strand's one frame on entry to its function. -/
def StartStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (dest : Option Place) (n : P) (walk : Option (Owned → List ObjId)),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.start entry args dest n walk) → R.AllShare m'

/-- Part 5c5: a realized row step that joins every strand its frame started,
or the one whose result goes to a binding, keeps the second invariant. -/
def JoinStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (ctl : Control P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs ctl → ((∃ n, ctl = .join n) ∨ ∃ d n, ctl = .joinOne d n) →
    R.AllShare m'

/-- A realized row step that takes an input keeps the second invariant. -/
def InputStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.input d n) → R.AllShare m'

/-- A realized row step whose host call ends the execution keeps the second
invariant, which asks nothing of an execution that has ended. -/
def EndExecutionStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (name : String) (args : List Owned) (status : Held) (d : Option Place),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.endExecution name args status d) → R.AllShare m'

/-- A realized row step that calls a host function keeps the second
invariant. -/
def HostCallStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (name : String) (args : List Owned) (waits : Bool) (d : Place) (writes : List Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.host name args waits d writes n) → R.AllShare m'

/-- The step in which a strand takes the outcome of its host call keeps the
second invariant. -/
def HostResumeShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending = [] → st.atHost → R.AllShare m'

/-- A step of the host keeps the second invariant: what the host writes
through a call's arguments leaves every frame's references as they were, and
once the host has terminated the execution the invariant asks nothing of the
machine. -/
def HostStepsShare : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P)
    (src : StepSource),
    R.Reached m → R.AgreedRun m → R.Carries m src m' → (∀ s, src ≠ .strand s) → R.Goes m src m' →
    R.AllShare m'

/-- A realized row step that gives a further handle keeps the second
invariant. -/
def ShareStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (o : ObjId) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.share o d n) → R.AllShare m'

/-- A realized row step that closes a handle keeps the second invariant. -/
def CloseStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (handle dest : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.close handle dest n) → R.AllShare m'

/-- A realized row step that begins an atomic statement keeps the second
invariant: the strand waits at the begin's node. -/
def AtomicBeginStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (o : ObjId) (h : Atomic) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.atomicBegin o h n) → R.AllShare m'

/-- A realized row step that completes an atomic statement keeps the second
invariant. -/
def AtomicEndStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.atomicEnd n) → R.AllShare m'

/-- A shift (`SeqRun.Shift`) keeps the frame invariant. -/
def ShiftsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId),
    R.Reached m → R.AgreedRun m → R.Edge m (.strand s) m' → R.Goes m (.strand s) m' → R.Shift m s m' → R.AllAgree m'

/-- A shift (`SeqRun.Shift`) keeps the second invariant. -/
def ShiftsShare : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId),
    R.Reached m → R.AgreedRun m → R.Edge m (.strand s) m' → R.Goes m (.strand s) m' → R.Shift m s m' → R.AllShare m'

/-! ## The induction -/

/-- Preserve both invariants on one transition. The destination supplies
only the structural entry witnesses and liveness of held objects. -/
theorem agreedRun_step_of_obligations (hOwed : OwedStepAgrees)
    (hGoto : GotoStepAgrees) (hExit : ScopeExitStepAgrees) (hCreate : CreateStepAgrees)
    (hCall : CallEntryAgrees) (hTail : TailStepAgrees) (hRet : ReturnAgrees) (hOther : OtherStepsAgree)
    (hStartStep : StartStepAgrees) (hJoinStep : JoinStepAgrees) (hShareStep : ShareStepAgrees)
    (hCloseStep : CloseStepAgrees)
    (hBeginStep : AtomicBeginStepAgrees) (hEndStep : AtomicEndStepAgrees) (hHost : HostStepsAgree)
    (hInput : InputStepAgrees) (hEnd : EndExecutionStepAgrees) (hCallHost : HostCallStepAgrees)
    (hResume : HostResumeAgrees)
    (sOwed : OwedStepShares) (sGoto : GotoStepShares)
    (sExit : ScopeExitStepShares) (sCreate : CreateStepShares) (sCall : CallEntryShares)
    (sTail : TailStepShares) (sRet : ReturnShares) (sOther : OtherStepsShare) (sStartStep : StartStepShares)
    (sJoinStep : JoinStepShares) (sShareStep : ShareStepShares) (sCloseStep : CloseStepShares) (sBeginStep : AtomicBeginStepShares)
    (sEndStep : AtomicEndStepShares) (sHost : HostStepsShare)
    (sInput : InputStepShares) (sEnd : EndExecutionStepShares) (sCallHost : HostCallStepShares)
    (sResume : HostResumeShares) (hShift : ShiftsAgree) (sShift : ShiftsShare) (hStates : StepsKeepStates)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m₁ m₂ : Machine P) (src : StepSource)
    (hreached : R.Reached m₁) (hafter : R.Edge m₁ src m₂) (history : R.AgreedRun m₁)
    (hstep : R.Goes m₁ src m₂) : R.AgreedRun m₂ := by
  have hr := hreached.2.2.1
  have hq : R.AllAgree m₁ ∧ R.AllShare m₁ := ⟨history.agree, history.share⟩
  suffices both : R.AllAgree m₂ ∧ R.AllShare m₂ from
    .step src history hstep both.1 both.2 (hStates C P Ty R m₁ m₂ src hreached hafter history hstep)
  cases src with
  | host s =>
    exact ⟨hHost C P Ty R m₁ m₂ (.host s) hreached history hafter.captures (by intro _ h; cases h) hstep,
      sHost C P Ty R m₁ m₂ (.host s) hreached history hafter.captures (by intro _ h; cases h) hstep⟩
  | terminate =>
    exact ⟨hHost C P Ty R m₁ m₂ .terminate hreached history hafter.captures (by intro _ h; cases h) hstep,
      sHost C P Ty R m₁ m₂ .terminate hreached history hafter.captures (by intro _ h; cases h) hstep⟩
  | strand s =>
    have goes := hstep
    have went := hr.steps goes
    cases went with
    | shift sh =>
      exact ⟨hShift C P Ty R m₁ m₂ s hreached history hafter goes sh,
        sShift C P Ty R m₁ m₂ s hreached history hafter goes sh⟩
    | honest hstep =>
    have hstep : stepBy R.code R.env m₁ s = some m₂ := hstep
    obtain ⟨_, _, hn⟩ := stepBy_next hstep
    obtain ⟨hend, ⟨st, hs, _⟩, _⟩ := stepStrand_next_shape hn
    have hfrom : R.StepFrom m₁ s st m₂ := by
      unfold SeqRun.StepFrom
      exact ⟨hreached, hq.1, hs, hstep, hq.2, history, hafter, goes⟩
    by_cases hpend : st.pending = []
    · by_cases hrow : st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
          R.result m₁ st f = .ok store evs ctl
      · obtain ⟨hmode, f, callers, store, evs, ctl, hfr, hres⟩ := hrow
        have hrun : R.Running m₁ s st f := by
          unfold SeqRun.Running
          exact ⟨⟨hr, hr.still hstep hs hpend hmode hfr⟩, hend, hs, hpend, hmode, callers, hfr⟩
        obtain ⟨fn, j, _, hrz⟩ := realizes_at hreached.1 hrun
        have hres' := hres
        unfold Realized.result at hres'
        rw [hres'] at hrz
        have hk := stepRealizes_controls hrz
        cases ctl with
        | goto n =>
          exact ⟨hGoto C P Ty R m₁ m₂ s st f callers store evs n hfrom hpend hmode hfr hres,
            sGoto C P Ty R m₁ m₂ s st f callers store evs n hfrom hpend hmode hfr hres⟩
        | scopeExit es rs n =>
          exact ⟨hExit C P Ty R m₁ m₂ s st f callers store evs es rs n hfrom hpend hmode hfr hres,
            sExit C P Ty R m₁ m₂ s st f callers store evs es rs n hfrom hpend hmode hfr hres⟩
        | call entry args dests resume =>
          exact ⟨hCall C P Ty R m₁ m₂ s st f callers store evs entry args dests resume hfrom hpend hmode hfr hres,
            sCall C P Ty R m₁ m₂ s st f callers store evs entry args dests resume hfrom hpend hmode hfr hres⟩
        | tail entry args rel =>
          exact ⟨hTail C P Ty R m₁ m₂ s st f callers store evs entry args rel hfrom hpend hmode hfr hres,
            sTail C P Ty R m₁ m₂ s st f callers store evs entry args rel hfrom hpend hmode hfr hres⟩
        | ret r =>
          exact ⟨hRet C P Ty R m₁ m₂ s st f callers store evs r hfrom hpend hmode hfr hres,
            sRet C P Ty R m₁ m₂ s st f callers store evs r hfrom hpend hmode hfr hres⟩
        | create k w v d n =>
          exact ⟨hCreate C P Ty R m₁ m₂ s st f callers store evs k w v d n hfrom hpend hmode hfr hres,
            sCreate C P Ty R m₁ m₂ s st f callers store evs k w v d n hfrom hpend hmode hfr hres⟩
        | start entry args dest n walk =>
          exact ⟨hStartStep C P Ty R m₁ m₂ s st f callers store evs entry args dest n walk hfrom hpend hmode hfr hres,
            sStartStep C P Ty R m₁ m₂ s st f callers store evs entry args dest n walk hfrom hpend hmode hfr hres⟩
        | join n =>
          exact ⟨hJoinStep C P Ty R m₁ m₂ s st f callers store evs _ hfrom hpend hmode hfr hres (.inl ⟨n, rfl⟩),
            sJoinStep C P Ty R m₁ m₂ s st f callers store evs _ hfrom hpend hmode hfr hres (.inl ⟨n, rfl⟩)⟩
        | joinOne d n =>
          exact ⟨hJoinStep C P Ty R m₁ m₂ s st f callers store evs _ hfrom hpend hmode hfr hres
              (.inr ⟨d, n, rfl⟩),
            sJoinStep C P Ty R m₁ m₂ s st f callers store evs _ hfrom hpend hmode hfr hres
              (.inr ⟨d, n, rfl⟩)⟩
        | share o d n =>
          exact ⟨hShareStep C P Ty R m₁ m₂ s st f callers store evs o d n hfrom hpend hmode hfr hres,
            sShareStep C P Ty R m₁ m₂ s st f callers store evs o d n hfrom hpend hmode hfr hres⟩
        | close handle dest n =>
          exact ⟨hCloseStep C P Ty R m₁ m₂ s st f callers store evs handle dest n hfrom hpend hmode hfr hres,
            sCloseStep C P Ty R m₁ m₂ s st f callers store evs handle dest n hfrom hpend hmode hfr hres⟩
        | atomicBegin o h n =>
          exact ⟨hBeginStep C P Ty R m₁ m₂ s st f callers store evs o h n hfrom hpend hmode hfr hres,
            sBeginStep C P Ty R m₁ m₂ s st f callers store evs o h n hfrom hpend hmode hfr hres⟩
        | atomicEnd n =>
          exact ⟨hEndStep C P Ty R m₁ m₂ s st f callers store evs n hfrom hpend hmode hfr hres,
            sEndStep C P Ty R m₁ m₂ s st f callers store evs n hfrom hpend hmode hfr hres⟩
        | input d n =>
          exact ⟨hInput C P Ty R m₁ m₂ s st f callers store evs d n hfrom hpend hmode hfr hres,
            sInput C P Ty R m₁ m₂ s st f callers store evs d n hfrom hpend hmode hfr hres⟩
        | endExecution name args status d =>
          exact ⟨hEnd C P Ty R m₁ m₂ s st f callers store evs name args status d hfrom hpend hmode hfr hres,
            sEnd C P Ty R m₁ m₂ s st f callers store evs name args status d hfrom hpend hmode hfr hres⟩
        | host name args waits d writes n =>
          exact ⟨hCallHost C P Ty R m₁ m₂ s st f callers store evs name args waits d writes n hfrom hpend hmode hfr hres,
            sCallHost C P Ty R m₁ m₂ s st f callers store evs name args waits d writes n hfrom hpend hmode hfr hres⟩
        | _ => simp [Control.realizable, Control.concurrent] at hk
      · by_cases host : st.atHost
        · exact ⟨hResume C P Ty R m₁ m₂ s st hfrom hpend host, sResume C P Ty R m₁ m₂ s st hfrom hpend host⟩
        · exact ⟨hOther C P Ty R m₁ m₂ s st hfrom hpend hrow host,
            sOther C P Ty R m₁ m₂ s st hfrom hpend hrow host⟩
    · exact ⟨hOwed C P Ty R m₁ m₂ s st hfrom hpend, sOwed C P Ty R m₁ m₂ s st hfrom hpend⟩

/-- Both invariants hold of every machine of a realized run and of every
machine before it (`SeqRun.AgreedRun`), by induction on the run from its
start: each step is of one kind, and that kind's two
obligations keep them, each strand step's given both at the step's machine
(`SeqRun.StepFrom`), with the run so far. A step of the host is `HostStepsAgree`'s and
`HostStepsShare`'s, and the resume of a strand that waited on the host
`HostResumeAgrees`'s and `HostResumeShares`'s, a shift `ShiftsAgree`'s and
`ShiftsShare`'s. A row step's control is one a
realized step ends with, or one that starts or joins a strand, shares or closes a
handle, or begins or completes an atomic statement (`stepRealizes_controls`). -/
theorem allAgree_of_reached (hStart : StartAgrees) (hOwed : OwedStepAgrees)
    (hGoto : GotoStepAgrees) (hExit : ScopeExitStepAgrees) (hCreate : CreateStepAgrees)
    (hCall : CallEntryAgrees) (hTail : TailStepAgrees) (hRet : ReturnAgrees) (hOther : OtherStepsAgree)
    (hStartStep : StartStepAgrees) (hJoinStep : JoinStepAgrees) (hShareStep : ShareStepAgrees)
    (hCloseStep : CloseStepAgrees)
    (hBeginStep : AtomicBeginStepAgrees) (hEndStep : AtomicEndStepAgrees) (hHost : HostStepsAgree)
    (hInput : InputStepAgrees) (hEnd : EndExecutionStepAgrees) (hCallHost : HostCallStepAgrees)
    (hResume : HostResumeAgrees)
    (sStart : StartShares) (sOwed : OwedStepShares) (sGoto : GotoStepShares)
    (sExit : ScopeExitStepShares) (sCreate : CreateStepShares) (sCall : CallEntryShares)
    (sTail : TailStepShares) (sRet : ReturnShares) (sOther : OtherStepsShare) (sStartStep : StartStepShares)
    (sJoinStep : JoinStepShares) (sShareStep : ShareStepShares) (sCloseStep : CloseStepShares) (sBeginStep : AtomicBeginStepShares)
    (sEndStep : AtomicEndStepShares) (sHost : HostStepsShare)
    (sInput : InputStepShares) (sEnd : EndExecutionStepShares) (sCallHost : HostCallStepShares)
    (sResume : HostResumeShares) (hShift : ShiftsAgree) (sShift : ShiftsShare) (hStates : StepsKeepStates)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P)
    (hp : R.Reached m) : R.AgreedRun m := by
  have first : R.Reached (Machine.start R.code) := hp.earlier hp.2.2.1.start hp.2.2.1.2
  refine hp.along (fun m => R.AgreedRun m) (.start (here := hp.2.2.1.start) (hStart C P Ty R first) (sStart C P Ty R first)) ?_
  intro m₁ m₂ src hreached hafter history hstep
  exact agreedRun_step_of_obligations
    hOwed hGoto hExit hCreate hCall hTail hRet hOther
    hStartStep hJoinStep hShareStep hCloseStep hBeginStep hEndStep hHost hInput
    hEnd hCallHost hResume sOwed sGoto sExit sCreate sCall
    sTail sRet sOther sStartStep sJoinStep sShareStep sCloseStep sBeginStep
    sEndStep sHost sInput sEnd sCallHost sResume hShift sShift hStates
    R m₁ m₂ src hreached (hafter.edge hreached.2.2.1 hstep) history hstep

/-- The reachable-machine result also gives the statement over runs,
whose extra trace premises the induction does not need. -/
theorem framesAgree_of_obligations (hStart : StartAgrees) (hOwed : OwedStepAgrees)
    (hGoto : GotoStepAgrees) (hExit : ScopeExitStepAgrees) (hCreate : CreateStepAgrees)
    (hCall : CallEntryAgrees) (hTail : TailStepAgrees) (hRet : ReturnAgrees) (hOther : OtherStepsAgree)
    (hStartStep : StartStepAgrees) (hJoinStep : JoinStepAgrees) (hShareStep : ShareStepAgrees)
    (hCloseStep : CloseStepAgrees)
    (hBeginStep : AtomicBeginStepAgrees) (hEndStep : AtomicEndStepAgrees) (hHost : HostStepsAgree)
    (hInput : InputStepAgrees) (hEnd : EndExecutionStepAgrees) (hCallHost : HostCallStepAgrees)
    (hResume : HostResumeAgrees)
    (sStart : StartShares) (sOwed : OwedStepShares) (sGoto : GotoStepShares)
    (sExit : ScopeExitStepShares) (sCreate : CreateStepShares) (sCall : CallEntryShares)
    (sTail : TailStepShares) (sRet : ReturnShares) (sOther : OtherStepsShare) (sStartStep : StartStepShares)
    (sJoinStep : JoinStepShares) (sShareStep : ShareStepShares) (sCloseStep : CloseStepShares) (sBeginStep : AtomicBeginStepShares)
    (sEndStep : AtomicEndStepShares) (sHost : HostStepsShare)
    (sInput : InputStepShares) (sEnd : EndExecutionStepShares) (sCallHost : HostCallStepShares)
    (sResume : HostResumeShares) (hShift : ShiftsAgree) (sShift : ShiftsShare) (hStates : StepsKeepStates) : FramesAgree := by
  intro C P Ty _ _ R m hp
  exact (allAgree_of_reached hStart hOwed hGoto hExit hCreate hCall hTail hRet hOther hStartStep hJoinStep
    hShareStep hCloseStep hBeginStep hEndStep hHost hInput hEnd hCallHost hResume sStart sOwed sGoto sExit sCreate sCall sTail
    sRet sOther sStartStep
    sJoinStep sShareStep sCloseStep sBeginStep sEndStep sHost sInput sEnd sCallHost
    sResume hShift sShift hStates R m (SeqRun.reached_of_premises hp)).agree

end Kernel
