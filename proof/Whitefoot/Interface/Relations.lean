import Whitefoot.References

/-!
# What this part gives the relation language (part L7)

The relation language reads two things of this part: the execution so far,
`History`, and whether the reference a root holds is valid there,
`refValid`, which REF-2 defines and which this file reads from the trace with
the same event predicate as the static judgment (`invalidates`). It also reads
through a reference by `derefStep`, which resolves a plain reference and a
range reference alike.

The questions the overlap judgment asks of the state (`Query` in
`Places.lean`) are relations of the relation language, and `pr`, the answer,
is its one derivation (parts L8 and L9). Until that part merges, `Query` is
the interface layer's own set of questions; it then maps each to its relation.
Whichever of the two parts merges second fits them here and only here.
-/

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

/-- The event of REF-2 a trace event is, if any: a write, a consumption, a
release's consumption included, roots leaving scope, or a window-selection
invalidation, which `opInv` gives [OP-10]; part L5 states which window
operations make one and what they reach. -/
def invEvOf (opInv : Event → Option (Place → Bool)) (e : Event) : Option (InvEv Place Root) :=
  match e.kind with
  | .access a =>
    match a.kind with
    | .write => some (.write a.place)
    | .consume => some (.consume a.place)
    | .read => none
  | .scopeEnd roots => some (.scopeEnd roots)
  | _ => (opInv e).map InvEv.other

/-- The last reference the trace put into root `r`: the index of its event
and the places it selects. -/
def lastBind (h : History) (r : Root) : Option (Nat × List Place) :=
  (List.range h.size).foldl (fun (acc : Option (Nat × List Place)) (i : Nat) =>
    match (h[i]? : Option Event) with
    | some e =>
      match e.kind with
      | .refBind r' ts => if r' == r then some (i, ts) else acc
      | _ => acc
    | none => acc) none

/-- Whether the reference root `r` holds is valid after the history `h`
[REF-2]: the trace put one into `r`, and no later event ends it, read by
`invalidates` over every place it selects, or takes `r` itself out of
scope. -/
def refValidWith (opInv : Event → Option (Place → Bool)) (h : History) (r : Root) : Bool :=
  match lastBind h r with
  | none => false
  | some (i, ts) =>
    ((List.range h.size).filter (i < ·)).all fun (k : Nat) =>
      match (h[k]? : Option Event) with
      | some e =>
        match invEvOf opInv e with
        | some ev =>
          !(ts.any (invalidates machineRel ev)) &&
            !(match ev with
              | .scopeEnd rs => rs.contains r
              | _ => false)
        | none => true
      | none => true

/-- The relation language's `refValid`: the validity of the reference a root
holds, with the window-selection invalidations of [OP-10] that part L5 gives;
until it does, none. -/
def refValid (h : History) (r : Root) : Bool := refValidWith (fun _ => none) h r

/-- What a read through a reference selects next: the whole referent, an
element of a range by its offset, or the one measure `len` of a range. -/
inductive DerefSel where
  | whole
  | index (i : Nat)
  | len
  deriving DecidableEq, Repr

/-- One step through what a reference variable holds [REF-1]: a plain
reference's referent is its one place; a range reference's referent is
reached only as the base of a subscript, which selects the element at that
offset in logical order, or of its `len`, the number of its elements
[REF-4]. -/
def derefStep : Held → DerefSel → Option (Place ⊕ Nat)
  | .ref p, .whole => some (.inl p)
  | .range es, .index i => (es[i]?).map Sum.inl
  | .range es, .len => some (.inr es.length)
  | _, _ => none

end Kernel
