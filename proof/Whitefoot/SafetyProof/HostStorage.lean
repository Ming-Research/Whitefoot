module

public import Whitefoot.SafetyProof.HostDestinations
public import Whitefoot.SafetyProof.LaunchCopies
public import Whitefoot.OwnProofs.RowEntriesTyped
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.OwnProofs.RowFormedStep

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

/-- A consume at the destination itself leaves a usable slot. The same
argument applies to a claim and to replacement of a sibling. -/
theorem Writable.throughPrefix {r : StrandReach} {row next : Row SourcePt}
    {s t : Store} {events : List RowEvent} {p : Place} {v : Owned}
    (ready : Writable s r.writeHolding p (.owned v))
    (path : RowPrefix r row s next t events)
    (safe : ∀ e ∈ RowEvent.accesses events, e.writes = true →
      e.place.covers p = true → p.path.length ≤ e.place.path.length) :
    Writable t r.writeHolding p (.owned v) := by
  induction path with
  | entry => exact ready
  | step prior move ih =>
    rw [RowEvent.accesses_append, move.one_access] at safe
    have before := ih fun e he => safe e (List.mem_append_left _ he)
    rcases move.storeEffect with ⟨rfl,_⟩ | ⟨_,put,write,_⟩
    · exact before
    exact before.afterPut put (safe _ (List.mem_append_right _ List.mem_cons_self)
      (by simp [Access.writes, write]))

/-- Storage selected at entry to the row. The type and occupancy
checks are independent of the permissions of the executing strand. -/
structure Occupied {T : Type} [DecidableEq T] (tc : TypeCells T) (s : Store)
    (roots : Root → Option T) (holes : List Place) (p : Place) (ty : T) : Prop where
  address : RowEdit.addressTy tc s roots p = some ty
  value : ∃ old, s.get? p = some (.owned old)
  clear : ∀ h ∈ holes, h.covers p = true → h = p

theorem Occupied.walk {T : Type} [DecidableEq T] {tc : TypeCells T} {s : Store}
    {roots : Root → Option T} {holes : List Place} {p : Place} {ty : T}
    (h : Occupied tc s roots holes p ty) :
    ∃ u, roots p.root = some u ∧ RowKept.walk tc s ⟨p.root,[]⟩ u p.path = some ty := by
  obtain ⟨u,root,route⟩ := Option.bind_eq_some_iff.mp h.address
  refine ⟨u,root,EntriesTyped.route_walk _ _ _ _ route ?_⟩
  have eq : (⟨p.root,[]⟩ : Place).below p.path = p := by cases p; simp [Place.below]
  rw [eq]
  exact h.value

/-- The starter may have inherited its current opening. The child
inherits that opening, while every hit on a redirect has a private root. -/
def InOpening (st : Strand SourcePt) (z : Place) : Prop :=
  (∃ a name, z.root = .binding a name) ∨
    ∃ o tail, z.root = .state o ∧ st.reach.holding = o :: tail ∧ st.reach.readOnly = false

def selectionBase : Sel → Place
  | .one z => z
  | .elems base _ => base

/-- One formation supplies the address type of every selected slot.
A selection entirely redirected to private copies needs no source opening. -/
theorem selectedStorage {T : Type} [DecidableEq T] {tc : TypeCells T} {s : Store}
    {roots : Root → Option T} {sel : Sel} {ty : T} {st : Strand SourcePt} {z : Place}
    (source : InOpening st (selectionBase sel) ∧ ∃ t,
      RowEdit.selectionTyped tc s roots t sel = true ∧ RowFormedStep.placeTy tc t sel = some ty)
    (mem : z ∈ sel.places) :
    InOpening st z ∧ RowEdit.addressTy tc s roots z = some ty := by
  obtain ⟨opening,t,formed,element⟩ := source
  obtain ⟨_,eq,each⟩ := RowFormedStep.typed_places formed
  cases Option.some.inj (eq.symm.trans element)
  refine ⟨?_,each z mem⟩
  cases sel with
  | one p =>
    cases List.mem_singleton.mp mem
    exact opening
  | elems base es =>
    obtain ⟨_,rfl⟩ := (ov_range_ok (Bool.and_eq_true_iff.mp formed).2).1 z mem
    exact opening

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
  {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q} {m : Machine SourcePt}

theorem Edge.hostAuthority
    (edge : Edge code env J views m (ms j) (ms (j+1)) st.id y k)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (lookup : (ms (j+1)).strand? y = some child) {z : Place} (opening : child.reached z = z → InOpening st z) :
    ({kind := .write, place := child.reached z} : Access).admitted child.writes = true := by
  have copies := copy_origins (edge.reached.tail (s := .strand st.id) edge.step) child
    (List.mem_of_find?_eq_some lookup)
  obtain ⟨other,found,_,_,writes,_⟩ := childAccess L
  cases Option.some.inj (found.symm.trans lookup)
  unfold Strand.reached Place.redirectBy
  rw [Strand.reach_redirect]
  split
  · rename_i cell dst hit
    obtain ⟨owner,i,_,eq,_⟩ := copies.owner _ (List.mem_of_find?_eq_some hit)
    change dst = copyPlace (owner.id,0) i at eq
    subst dst
    rfl
  · rw [writes]
    rename_i miss
    have eq : child.reached z = z := by
      unfold Strand.reached Place.redirectBy
      rw [Strand.reach_redirect,miss]
    rcases opening eq with ⟨a,n,root⟩ | ⟨o,tail,root,held,mutable⟩
    · simp [Access.admitted,root]
    · simp [Access.admitted,root,StrandReach.writeHolding,held,mutable]

theorem Edge.hostSurvives
    {sid : StrandId} (edge : Edge code env J views m (ms j) (ms (j+1)) sid y k)
    {child : Strand SourcePt}
    {row next : Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach row (ms (j+1)).store next t events)
    {T : Type} [DecidableEq T] {tc : TypeCells T} {roots : Root → Option T}
    {holes : List Place} {z : Place} {ty : T} {v : Owned}
    (fit : ∀ root u, roots root = some u →
      holdsFitExcept tc (ms (j+1)).store u ⟨root,[]⟩ holes = true)
    (allowed : ({kind := .write, place := child.reached z} : Access).admitted child.writes = true)
    (occupied : Occupied tc (ms (j+1)).store roots holes (child.reached z) ty)
    (safe : ∀ e ∈ RowEvent.accesses events, e.writes = true →
      e.place.covers (child.reached z) = true → (child.reached z).path.length ≤ e.place.path.length)
    (value : fitsTy tc ty v = true) :
    Writable t child.writes (child.reached z) (.owned v) := by
  obtain ⟨_,root,walk⟩ := occupied.walk
  obtain ⟨_,get⟩ := occupied.value
  have reach := edge.reached.tail (s := .strand sid) edge.step
  have bound := (FrameStep.inv_reaches reach (FrameStep.inv_start code)).bound
  exact Writable.throughPrefix
    ⟨StorePut.existsOfGet bound get, allowed,
      HostLands.takes_at walk (fit _ _ root) occupied.clear value⟩ path safe

#print axioms Edge.hostSurvives

end Kernel.MemberEntry
