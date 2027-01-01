module

public import Whitefoot.References
public import Whitefoot.Contract
public import Whitefoot.Interface.Deref
public import Whitefoot.Execution

/-!
# What this part gives the relation language (part L7)

The relation language's setting (`RelSetting`) asks this part for two
things: the execution so far, `History`, and whether the reference a root
holds is valid there, `refValid`, which REF-2 defines and which this file
reads from the trace with the same event predicate as the static judgment
(`invalidates`), over the places a reference selects and, for a range, over
its path read from its base, so that a range selecting no element is ended
too. `RelSetting.withOwnership` puts both into a setting. A
place's context (`PlaceCtx`) asks this part, with part L6, for the bindings
live where a loop header invariant or a local invariant is written and for a
counted loop's binder, which `PlaceCtx.atNode` reads from the analysis. The
relation language reads through a reference by `derefStep`
(`Interface/Deref.lean`), which resolves a plain reference and a range
reference alike.

The questions the overlap judgment asks of the state (`Query` in
`Places.lean`) are answered by `pr`, which the one derivation of parts L8
and L9 gives. A relation of chapter 10 names its reads by source terms and
has no captured value, which a question compares, and no range, page or
window-part step, which a question's base may hold; so a question becomes a
relation only through the state's names for captured values, which those
parts define.
-/

@[expose] public section


namespace Kernel

/-- The execution so far, as the relation language reads it: the recorded
trace of events [EXEC-4]. -/
abbrev History := Array Event

/-- REF-2's relations over the machine's places: a write's place is a proper
prefix of a selected place when it has its root and a proper prefix of its
path; a consumption's place is the selected place or a prefix of it when it
covers it; and a place's ultimate root is its root. -/
def machineRel : PlaceRel Place Root where
  properPrefix w t :=
    w.root == t.root && decide (w.path.length < t.path.length) && w.path.isPrefixOf t.path
  prefixOrSelf c t := c.covers t
  rootIs t r := t.root == r

/-- REF-2's relations against the path `base[lo..hi]` of a range reference,
read from its base: every place at the base or above it is a proper prefix of
that path, and the path's ultimate root is the base's. So a write or a
consumption of the base or of a place above it, or the base's root leaving
scope, ends a range reference whatever elements it selects, none included. -/
def rangePathRel : PlaceRel Place Root where
  properPrefix w b := w.covers b
  prefixOrSelf c b := c.covers b
  rootIs b r := b.root == r

/-- Whether an event ends a range reference through its path, read from its
base by `rangePathRel`; a window-selection invalidation [OP-10] is read
against the elements it selects, as a reference into the window. -/
def rangePathEnds : InvEv Place Root → Place → Bool
  | .other _, _ => false
  | ev, b => invalidates rangePathRel ev b

/-- The event of REF-2 a trace event is, if any: a write, a consumption, a
release's consumption included, roots leaving scope, or a window-selection
invalidation, which `opInv` gives [OP-10]; part L5 states which window
operations make one and what they reach (`WinOp.invalidation`). The effect
of taking an in-place update's first argument is a write [OP-12]: the callee's
result fills the place again before the next node. The update's own later
arguments are evaluated before that, and the analysis judges them after a
consumption (`laterArgumentRejections`). -/
def invEvOf (opInv : Event → Option (Place → Bool)) (e : Event)
    (binding : Option (Root × List Place × RefSupport) := none) : Option (InvEv Place Root) :=
  match e.kind with
  | .access a =>
    match a.kind with
    | .write => some (.write a.place)
    | .consume =>
      -- The access remains a consumption. For a waiting holder the
      -- immediate comparison excludes equality with its exact target.
      -- Both tests still end a covered range base or selecting set.
      some (if (match binding with
          | none => a.updateTarget
          | some (r, _, _) => a.updateTarget || a.deferred.contains r) then
        .write a.place else .consume a.place)
    | .read => none
  | .scopeEnd roots => some (.scopeEnd roots)
  | .window b =>
    match binding with
    | none => some (.other (fun _ => false))
    | some (r, ts, support) =>
      if b.holders.contains r then some (.other (fun _ => b.ends r ts support)) else none
  | _ => (opInv e).map InvEv.other

/-- The last reference the trace put into root `r`: the index of its event,
the places it selects, its range base and its selecting key sets. -/
def lastBind (h : History) (r : Root) : Option (Nat × List Place × RefSupport) :=
  (List.range h.size).foldl (fun (acc : Option (Nat × List Place × RefSupport)) (i : Nat) =>
    match (h[i]? : Option Event) with
    | some e =>
      match e.kind with
      | .refBind r' ts b => if r' == r then some (i, ts, b) else acc
      | _ => acc
    | none => acc) none

-- REF-2 also ends the capture when its selecting set itself is written.
-- Window invalidation can affect a nested selector just as it can a target.
-- spec PRE-1 55d6688b3ba9e87f
def RefSupport.endedBy (b : RefSupport) (ev : InvEv Place Root) : Bool :=
  match ev with
  | .other hit => b.places.any hit
  | _ => b.places.any (rangePathEnds ev)

/-- The strand whose activation a binding belongs to; the other roots belong to
no activation. -/
def Root.strand? : Root → Option StrandId
  | .binding act _ => some act.1
  | _ => none

/-- Whether the event completes an atomic statement that a reference in root
`r`, which selects `ts` with the support `base`, was formed under [SHARE-2]:
the strand of the activation that holds `r` completes the statement on an
object, and the reference selects a place in the object's state, or its range
base or a selecting key set lies there. The completion ends the references of
its own strand alone. Another strand may hold a reference into the same state
at that moment: one that waits to begin its own statement on the object. -/
def completesState (r : Root) (ts : List Place) (base : RefSupport) (e : Event) : Bool :=
  match e.kind with
  | .atomicEnd o => r.strand? == some e.strand && (ts ++ base.places).any fun q => q.root == .state o
  | _ => false

/-- Survival of an existing binding across one event. A later binding
replaces it independently of the old binding's validity. -/
def survivesWith (opInv : Event → Option (Place → Bool)) (r : Root) (ts : List Place)
    (base : RefSupport) (e : Event) : Bool :=
  !(completesState r ts base e) &&
    match invEvOf opInv e (some (r, ts, base)) with
    | some ev =>
      !(ts.any (invalidates machineRel ev)) && !(base.endedBy ev) &&
        !(match ev with
          | .scopeEnd rs => rs.contains r
          | _ => false)
    | none => true

/-- Whether the reference root `r` holds is valid after the history `h`
[REF-2]: the trace put one into `r`, and no later event ends it, read by
`invalidates` over every place it selects and, for a range, over its path
from its base (`rangePathEnds`), invalidates a selecting key set, takes
`r` itself out of scope, or completes the atomic statement whose state the
reference lies in (`completesState`). -/
def refValidWith (opInv : Event → Option (Place → Bool)) (h : History) (r : Root) : Bool :=
  match lastBind h r with
  | none => false
  | some (i, ts, base) =>
    ((List.range h.size).filter (i < ·)).all fun (k : Nat) =>
      match (h[k]? : Option Event) with
      | some e => survivesWith opInv r ts base e
      | none => true

/-- The relation language's `refValid`: the validity of the reference a root
holds, including direct operations and the final bounds delivered at
ordinary returns [OP-10]. -/
def refValid (h : History) (r : Root) : Bool := refValidWith (fun _ => none) h r

/-- A relation setting whose execution so far is this part's recorded trace,
and whose reference validity is REF-2's read from it, with the
window-selection invalidations `opInv` that part L5 gives [OP-10]; every
other field is `σ`'s. -/
def RelSetting.withOwnership (σ : RelSetting) (opInv : Event → Option (Place → Bool) := fun _ => none) :
    RelSetting :=
  { σ with History := Kernel.History, refValid := refValidWith opInv }

variable {Ty : Type} [DecidableEq Ty]

/-- The roots a header invariant or a local invariant written at node `j` of
a body reads as live [REL-3], from the bindings in scope on arrival there:
`params` the live parameters, an own-mode one while it is live [OWN-17] and a
reference parameter always; `live` the other bindings, an own-mode local
while it is live and every reference variable in scope; and `counted` the
binder of the counted loop whose head `j` is [OWN-11], which `live` then
leaves out. Each takes its type in the setting by `tyIn`; every other field
is `c`'s. These are the names a relation may be formed over, a reference that
is not valid among them; `clauseRejections` judges what an invariant's relation
and its certificate's steps read through one [REF-2]. -/
def PlaceCtx.atNode {σ : RelSetting} (c : PlaceCtx σ) (tyIn : Ty → σ.Ty) (b : Body Ty)
    (a : Analysis Ty) (j : Nat) : PlaceCtx σ :=
  let st := ((a.pass.ins[j]?).bind id).getD {}
  let binder := (b.nodes[j]?).bind (·.counted)
  let typed := fun (x : String) => (b.decl? x).map fun (t, _) => (x, tyIn t)
  let isParam := fun (x : String) => b.params.any (·.1 == x)
  let held := st.holders.map (·.name)
  { c with
    params := b.params.filterMap fun (x, _, m) =>
      if (m == .own && st.live.contains x) || (m == .ref && held.contains x) then typed x else none
    live := ((st.live.filter fun x => !isParam x && binder != some x) ++
      held.filter fun x => !isParam x).filterMap typed
    counted := binder.bind typed }

end Kernel
