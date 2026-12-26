import Whitefoot.RowsAlong
import Whitefoot.SourceSites
import Whitefoot.Objects

/-!
# A machine as the source's statements read it

A member of an overlap site that is not a call runs in an activation of its
own, though its statements are the reaching activation's [PAR-1, PAR-2].
`Machine.asSource` gives the machine as those statements name it, and both the
judgment of sites and the state at an arrival read a machine through the one
map of names it is made of (`MemberAt.home`).

The store is read with the names of the member that runs exchanged with those
of the activation that reached its site (`MemberAt.exchange`), so that each
binding a statement there names is found. The trace is read with the member's
events as that activation's (`MemberAt.asBase`). The launch puts the value of
each reference variable the member is given into a binding of the member; the
source has no such step, so the record of it stays under the member's name,
where nothing reads it, and what the variable refers to is valid exactly where
the variable the source declares is. Every event keeps its position.
-/

namespace Kernel

namespace MemberAt

variable (w : MemberAt) (own : ActId)

/-- A root an event names, as the activation that reached the site has it: a
binding of the member, and one the member names that a member around it holds,
is that activation's own. -/
def asBase : Root → Root
  | .binding a n => if a = own ∨ a = w.owner own n ∨ a = w.home own n then .binding w.base n else .binding a n
  | r => r

/-- An event, its places as the activation that reached the site has them. A
reference bound in the member's activation by a step of another is the
launch's, which the source does not make. -/
def asBaseEvent (e : Event) : Event :=
  let g := w.asBase own
  { e with
    kind := match e.kind with
      | .access a => .access (a.renamed g)
      | .refBind r ts b =>
        let copied := r.strand? == some own.1 && e.origin != own.1
        .refBind (if copied then r else g r) (ts.map (Place.renamed g))
          ⟨b.base.map fun x => ⟨x.toPlace.renamed g, x.keyed⟩, b.selectors.map (Place.renamed g)⟩
      | .scopeEnd rs => .scopeEnd (rs.map g)
      | .hostNow fn args call outcome writes accesses =>
        .hostNow fn args call (outcome.renamed g) (writes.map (Held.renamed g)) (accesses.map (Access.renamed g))
      | .hostProduce call outcome writes =>
        .hostProduce call (outcome.renamed g) (writes.map (Held.renamed g))
      | k => k }

end MemberAt

/-- The members among a strand's frames whose statements run now, each with
its activation: of those of one reaching activation the innermost, which the
stack has first. The others wait for it, before their own start or around it. -/
def runningMembers : List (Frame SourcePt) → List (ActId × MemberAt)
  | [] => []
  | f :: rest =>
    match f.point.inside with
    | some w => (f.act, w) :: (runningMembers rest).filter fun x => x.2.base != w.base
    | none => runningMembers rest

/-- The members of a machine whose statements run now. -/
def Machine.running (m : Machine SourcePt) : List (ActId × MemberAt) :=
  m.strands.flatMap fun st => runningMembers st.frames

/-- The names of a store where some members run: each one's exchange, those
of different reaching activations moving different bindings. -/
def viewNames : List (ActId × MemberAt) → Root → Root
  | [] => id
  | (own, w) :: rest => viewNames rest ∘ w.exchange own

def viewEvent (xs : List (ActId × MemberAt)) (e : Event) : Event :=
  xs.foldl (fun e x => x.2.asBaseEvent x.1 e) e

/-- A machine as the statements of its frames name it. -/
def Machine.asSource (m : Machine SourcePt) : Machine SourcePt :=
  { m with store := m.store.renamed (viewNames m.running), trace := m.trace.map (viewEvent m.running) }

/-- Where no member runs but calls, a machine is read as it is. -/
theorem Machine.asSource_plain {m : Machine SourcePt} (plain : ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.point.inside = none) :
    m.asSource = m := by
  have frames : ∀ fs : List (Frame SourcePt), (∀ f ∈ fs, f.point.inside = none) → runningMembers fs = [] := by
    intro fs
    induction fs with
    | nil => exact fun _ => rfl
    | cons f fs ih =>
      intro h
      simp only [runningMembers, h f List.mem_cons_self]
      exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)
  have none : m.running = [] :=
    List.flatMap_eq_nil_iff.mpr fun st hst => frames st.frames (plain st hst)
  have same : viewEvent [] = id := rfl
  simp only [Machine.asSource, none, viewNames, Store.renamed_id, same, Array.map_id]

theorem viewNames_rootMap (xs : List (ActId × MemberAt)) : RootMap (viewNames xs) := by
  induction xs with
  | nil => exact .id
  | cons x xs ih => exact ih.comp (swapOwner_rootMap _ _)

theorem viewNames_injective (xs : List (ActId × MemberAt)) (a b : Root) (h : viewNames xs a = viewNames xs b) :
    a = b := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact swapOwner_injective _ _ (ih _ _ h)

end Kernel
