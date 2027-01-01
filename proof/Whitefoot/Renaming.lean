module

public import Whitefoot.Execution

/-!
# Renaming strands and activations

The machine numbers a strand, an object and an activation by the strand that
made it and a count, so two executions that make different numbers of them
name the same things differently. A renaming is a permutation of the strands'
identities and one of the activations'; it acts on everything that holds an
identity: values, places, rows, inputs and events. `PureLicenceSound`
compares the executions of two codes up to a renaming.
-/

@[expose] public section


namespace Kernel

/-- A permutation, given with its inverse. -/
structure Permutation (α : Type) where
  to : α → α
  inv : α → α
  inv_to : ∀ a, inv (to a) = a
  to_inv : ∀ a, to (inv a) = a

namespace Permutation

/-- The permutation that moves nothing. -/
def refl (α : Type) : Permutation α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm {α : Type} (p : Permutation α) : Permutation α := ⟨p.inv, p.to, p.to_inv, p.inv_to⟩

/-- A permutation gives different names to different things. -/
theorem injective {α : Type} (p : Permutation α) {a b : α} (h : p.to a = p.to b) : a = b := by
  rw [← p.inv_to a, h, p.inv_to]

end Permutation

mutual
/-- A value with each strand `s` that a handle's object names replaced by
`f s`. -/
def Owned.renameStrands (f : StrandId → StrandId) : Owned → Owned
  | .int k s i => .int k s i
  | .float w b => .float w b
  | .unit => .unit
  | .handle o => .handle (f o.1, o.2)
  | .agg h t ps => .agg h t (Parts.renameStrands f ps)
  | .keyed s => .keyed (Sparse.renameStrands f s)

def Parts.renameStrands (f : StrandId → StrandId) : Parts → Parts
  | .nil => .nil
  | .vacant r => .vacant (Parts.renameStrands f r)
  | .full v r => .full (Owned.renameStrands f v) (Parts.renameStrands f r)

def Sparse.renameStrands (f : StrandId → StrandId) : Sparse → Sparse
  | .nil b => .nil b
  | .cell g ps r => .cell g (Parts.renameStrands f ps) (Sparse.renameStrands f r)
end

mutual
/-- Renaming by a function and then by one that undoes it gives the value
back. -/
theorem Owned.renameStrands_cancel {f g : StrandId → StrandId} (h : ∀ s, g (f s) = s) :
    ∀ v : Owned, Owned.renameStrands g (Owned.renameStrands f v) = v
  | .int _ _ _ => by simp only [Owned.renameStrands]
  | .float _ _ => by simp only [Owned.renameStrands]
  | .unit => by simp only [Owned.renameStrands]
  | .handle o => congrArg (fun s => Owned.handle (s, o.2)) (h o.1)
  | .agg _ _ ps => by simp only [Owned.renameStrands, Parts.renameStrands_cancel h ps]
  | .keyed s => by simp only [Owned.renameStrands, Sparse.renameStrands_cancel h s]

theorem Parts.renameStrands_cancel {f g : StrandId → StrandId} (h : ∀ s, g (f s) = s) :
    ∀ ps : Parts, Parts.renameStrands g (Parts.renameStrands f ps) = ps
  | .nil => by simp only [Parts.renameStrands]
  | .vacant r => by simp only [Parts.renameStrands, Parts.renameStrands_cancel h r]
  | .full v r => by
    simp only [Parts.renameStrands, Owned.renameStrands_cancel h v, Parts.renameStrands_cancel h r]

theorem Sparse.renameStrands_cancel {f g : StrandId → StrandId} (h : ∀ s, g (f s) = s) :
    ∀ s : Sparse, Sparse.renameStrands g (Sparse.renameStrands f s) = s
  | .nil _ => by simp only [Sparse.renameStrands]
  | .cell _ ps r => by
    simp only [Sparse.renameStrands, Parts.renameStrands_cancel h ps, Sparse.renameStrands_cancel h r]
end

/-- A renaming: of strands, and with them of the objects they create, and of
activations. -/
structure Renaming where
  strand : Permutation StrandId
  act : Permutation ActId

namespace Renaming

def refl : Renaming := ⟨Permutation.refl _, Permutation.refl _⟩

def symm (r : Renaming) : Renaming := ⟨r.strand.symm, r.act.symm⟩

/-- An object's new name: it keeps its number among the objects of the strand
that created it. -/
def obj (r : Renaming) (o : ObjId) : ObjId := (r.strand.to o.1, o.2)

end Renaming

variable {P : Type}

def Owned.rename (r : Renaming) (v : Owned) : Owned := v.renameStrands r.strand.to

def Root.rename (r : Renaming) : Root → Root
  | .binding a x => .binding (r.act.to a) x
  | .state o => .state (r.obj o)
  | .constant x => .constant x
  | .frozen o => .frozen (r.obj o)
  | .word o => .word (r.obj o)

def Place.rename (r : Renaming) (p : Place) : Place := ⟨p.root.rename r, p.path⟩

/-- A base keeps whether its elements are entries of a map. -/
def RunBase.rename (r : Renaming) (b : RunBase) : RunBase := ⟨b.toPlace.rename r, b.start⟩

def Held.rename (r : Renaming) : Held → Held
  | .owned v => .owned (v.rename r)
  | .ref p ks => .ref (p.rename r) (ks.map (Place.rename r))
  | .range b es ks => .range (b.rename r) (es.map (Place.rename r)) (ks.map (Place.rename r))

theorem Owned.rename_symm (r : Renaming) (v : Owned) : (v.rename r.symm).rename r = v :=
  Owned.renameStrands_cancel r.strand.to_inv v

theorem Root.rename_symm (r : Renaming) (x : Root) : (x.rename r.symm).rename r = x := by
  cases x with
  | binding a x => exact congrArg (fun a => Root.binding a x) (r.act.to_inv a)
  | state o => exact congrArg (fun s => Root.state (s, o.2)) (r.strand.to_inv o.1)
  | constant x => rfl
  | frozen o => exact congrArg (fun s => Root.frozen (s, o.2)) (r.strand.to_inv o.1)
  | word o => exact congrArg (fun s => Root.word (s, o.2)) (r.strand.to_inv o.1)

theorem Place.rename_symm (r : Renaming) (p : Place) : (p.rename r.symm).rename r = p := by
  cases p
  simp only [Place.rename, Root.rename_symm]

theorem Place.map_rename_symm (r : Renaming) (ps : List Place) :
    (ps.map (Place.rename r.symm)).map (Place.rename r) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.map_cons, Place.rename_symm, ih]

theorem RunBase.rename_symm (r : Renaming) (b : RunBase) : (b.rename r.symm).rename r = b := by
  cases b
  simp only [RunBase.rename, Place.rename_symm]

theorem Held.rename_symm (r : Renaming) (h : Held) : (h.rename r.symm).rename r = h := by
  cases h <;>
    simp only [Held.rename, Owned.rename_symm, Place.rename_symm, RunBase.rename_symm, Place.map_rename_symm]

/-- A release's walk, renamed: the walk of the value under its old names,
with the objects it gives renamed. -/
def renameWalk (r : Renaming) (w : Owned → List ObjId) : Owned → List ObjId :=
  fun v => (w (v.rename r.symm)).map r.obj

/-- A guard's test, renamed: it goes on from a read's value as the test does
from the value under its old names. -/
def Test.rename (r : Renaming) : Test → Test
  | .read p k => .read (p.rename r) fun h => (k (h.rename r.symm)).rename r
  | .result b => .result b
  | .outside why => .outside why

def Atomic.rename (r : Renaming) (a : Atomic) : Atomic :=
  { resultBinding := a.resultBinding, readOnly := a.readOnly, words := a.words.map (Place.rename r),
    test := fun seen => (a.test (seen.map (Held.rename r.symm))).rename r,
    beside := a.beside.map r.obj }

def Family.rename (r : Renaming) : Family → Family
  | .op identity combine =>
    .op (identity.rename r) fun a b => (combine (a.rename r.symm) (b.rename r.symm)).rename r
  | .mark constant => .mark (constant.rename r)

def Cell.rename (r : Renaming) (c : Cell) : Cell := { c with cell := c.cell.rename r, family := c.family.rename r }

/-- Arguments bound to parameters, renamed. -/
def renameArgs (r : Renaming) (args : List (String × Held)) : List (String × Held) :=
  args.map fun x => (x.1, x.2.rename r)

/-- Releases, renamed. -/
def renameReleases (r : Renaming) (rel : List (Place × (Owned → List ObjId))) :
    List (Place × (Owned → List ObjId)) :=
  rel.map fun x => (x.1.rename r, renameWalk r x.2)

/-- A control with its values, places, objects and walks renamed; its points,
names and kinds stay. -/
def Control.rename (r : Renaming) : Control P → Control P
  | .goto next => .goto next
  | .call entry args dests resume => .call entry (renameArgs r args) (dests.map (Place.rename r)) resume
  | .ret results => .ret (results.map (Owned.rename r))
  | .tail entry args rel => .tail entry (renameArgs r args) (renameReleases r rel)
  | .start entry args dest next walk =>
    .start entry (renameArgs r args) (dest.map (Place.rename r)) next (walk.map (renameWalk r))
  | .join next => .join next
  | .joinOne dest next => .joinOne (dest.rename r) next
  | .overlap members cells next =>
    .overlap (members.map fun m => (m.1, renameArgs r m.2)) (cells.map (Cell.rename r)) next
  | .create kind walk value dest next =>
    .create kind (renameWalk r walk) (value.rename r) (dest.rename r) next
  | .share o dest next => .share (r.obj o) (dest.rename r) next
  | .close handle dest next => .close (handle.rename r) (dest.rename r) next
  | .scopeExit ends rel next => .scopeExit ends (renameReleases r rel) next
  | .atomicBegin target header next => .atomicBegin (r.obj target) (header.rename r) next
  | .atomicEnd next => .atomicEnd next
  | .host fn args waits dest writes next =>
    .host fn (args.map (Owned.rename r)) waits (dest.rename r) (writes.map (Place.rename r)) next
  | .input dest next => .input (dest.rename r) next
  | .endExecution fn args status dest =>
    .endExecution fn (args.map (Owned.rename r)) (status.rename r) (dest.map (Place.rename r))

/-- A row, renamed: it makes the accesses the row makes, at the renamed
places, and goes on from each value as the row does from the value under its
old names. -/
def Row.rename (r : Renaming) : Row P → Row P
  | .read p k => .read (p.rename r) fun h => (k (h.rename r.symm)).rename r
  | .consume p k mark => .consume (p.rename r) (fun h => (k (h.rename r.symm)).rename r) mark
  | .write p v next => .write (p.rename r) (v.rename r) (next.rename r)
  | .claim p update k =>
    .claim (p.rename r) (fun h => (update (h.rename r.symm)).map (Held.rename r))
      fun h => (k (h.rename r.symm)).rename r
  | .outside why => .outside why
  | .finish c => .finish (c.rename r)

/-- Owed by the reading of a body into rows (#762) [EXEC-5]: a row uses the
identities of its activation and of the objects its values name only as
names. The row of a renamed activation is the row of the activation, renamed,
so no value a program computes depends on how many activations or strands the
machine began before. -/
def RowsFollowRenaming {C : Type} [Code C P] (c : C) : Prop :=
  ∀ (r : Renaming) (pt : P) (act : ActId), Code.rowAt c pt (r.act.to act) = (Code.rowAt c pt act).rename r

/-- The same inputs under new names [EXEC-7]: what the host produces and
writes for a strand, and each other input value of it, is given to the renamed
strand, and each order names the renamed strands. Every count, and the place
of the host's termination, stays. -/
def Inputs.rename (r : Renaming) (i : Inputs) : Inputs :=
  { hostOutcome := fun s k => (i.hostOutcome (r.strand.inv s) k).rename r,
    hostWrites := fun s k => (i.hostWrites (r.strand.inv s) k).map (Held.rename r),
    termination := i.termination.map fun x => (x.1, x.2.rename r),
    hostOrder := i.hostOrder.map r.strand.to,
    sharedOrder := i.sharedOrder.map r.strand.to,
    handleEndOrder := fun o => (i.handleEndOrder (r.symm.obj o)).map r.strand.to,
    firstEnd := i.firstEnd.map r.strand.to,
    inputValue := fun s k => (i.inputValue (r.strand.inv s) k).rename r,
    maps := i.maps }

/-- An event of an external history under new names. The accesses a host call
that does not wait carries (`EvKind.hostNow`) are left out: they say what the
step read, for [HOST-1]'s order, and are no part of what the host sees. The
kinds that are no host execution event (`Event.host`) stay as they are. -/
def Event.hostRename (r : Renaming) (e : Event) : Event :=
  { strand := r.strand.to e.strand, origin := r.strand.to e.origin, byHost := e.byHost,
    kind :=
      match e.kind with
      | .hostCall fn args k => .hostCall fn (args.map (Owned.rename r)) k
      | .hostProduce k v ws => .hostProduce k (v.rename r) (ws.map (Held.rename r))
      | .hostNow fn args k v ws _ =>
        .hostNow fn (args.map (Owned.rename r)) k (v.rename r) (ws.map (Held.rename r)) []
      | .hostTermination s => .hostTermination (s.rename r)
      | k => k }

/-- Whether an execution with trace `t'` and end `e'` is observed as the one
with trace `t` and end `e` is, up to one renaming: the same host execution
events in the same order, each of the renamed strand, and the same end. -/
def SameObserved (r : Renaming) (t t' : Array Event) (e e' : Option (List Held)) : Prop :=
  (history t').map (Event.hostRename Renaming.refl) = (history t).map (Event.hostRename r) ∧
    e' = e.map (List.map (Held.rename r))

instance (r : Renaming) (t t' : Array Event) (e e' : Option (List Held)) :
    Decidable (SameObserved r t t' e e') :=
  inferInstanceAs (Decidable
    ((history t').map (Event.hostRename Renaming.refl) = (history t).map (Event.hostRename r) ∧
      e' = e.map (List.map (Held.rename r))))

end Kernel
