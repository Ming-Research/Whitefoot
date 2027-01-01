module

public import Whitefoot.ReadBodies.Releases
public import Whitefoot.OwnProofs.ReleaseWalks

/-!
# The walks a scope exit carries (STOR-3)

Realization compares the walk of a release with the walk of its node's type at
the one value the row leaves. The rows carry the walk itself, so the two agree
as functions: a binding has one declaration in its body, and both the row and
the node take the type from there. A walk of a value that fits this type ends
exactly the handles the value holds.
-/

@[expose] public section


namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

/-- A release of a binding the body declares, by the walk of the type it
declares. -/
def DeclaredRelease (tc : TypeCells Ty) (b : Body Ty) (act : ActId) (e : Place × (Owned → List ObjId)) : Prop :=
  ∃ x t, b.decl? x = some (t, .own) ∧ e = (Place.binding act x, releaseWalk tc t)

omit [DecidableEq Ty] in
theorem edgeReleases_declared {b : Body Ty} {s : AState Ty} {scopes : List (List String)} {x : String} {t : Ty}
    (mem : (x, t) ∈ edgeReleases b s scopes) : b.decl? x = some (t, .own) := by
  obtain ⟨sc, _, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨y, _, got⟩ := List.mem_filterMap.1 mem
  split at got
  · rename_i u decl
    split at got
    · cases got
      exact decl
    · cases got
  · cases got

/-- Every release the bodies give an edge is of a binding of the body the edge
leaves. -/
theorem ReadBodies.release_declared {r : ReadBodies Ty} {tc : TypeCells Ty} {prm : RowParams} {pt : SourcePt}
    {act : ActId} {gone : List String} {e : Place × (Owned → List ObjId)}
    (mem : e ∈ (r.params tc prm).release pt act gone) :
    ∃ b js, r.askedNodes pt = some (b, js) ∧ DeclaredRelease tc b.body act e := by
  change e ∈ (edgeReleasesFor tc (r.edge pt gone).1 (r.edge pt gone).2.1 (r.edge pt gone).2.2 act).2 at mem
  obtain ⟨⟨x, t⟩, listed, rfl⟩ := List.mem_map.1 mem
  have decl := edgeReleases_declared listed
  unfold ReadBodies.edge at decl
  split at decl
  · cases decl
  · rename_i b js asked
    refine ⟨b, js, asked, x, t, ?_, rfl⟩
    split at decl <;> exact decl

omit [DecidableEq Ty] in
/-- The nodes asked at a point are of the one body its function has. -/
theorem ReadBodies.asked_body {r : ReadBodies Ty} {pt : SourcePt} {b : ReadBody Ty} {js : List Nat}
    (asked : r.askedNodes pt = some (b, js)) :
    ((r.parts.find? (·.1 == pt.fn)).bind (·.2)) = some b := by
  have one : ∀ {q : SourcePt} {js : List Nat}, r.nodesOf q = some (b, js) →
      ((r.parts.find? (·.1 == q.fn)).bind (·.2)) = some b := by
    intro q js got
    unfold ReadBodies.nodesOf at got
    obtain ⟨⟨name, part⟩, found, got⟩ := Option.bind_eq_some_iff.1 got
    obtain ⟨b', here, got⟩ := Option.bind_eq_some_iff.1 got
    obtain ⟨n, _, got⟩ := Option.bind_eq_some_iff.1 got
    cases got
    rw [found]
    exact here
  unfold ReadBodies.askedNodes at asked
  split at asked
  · rcases Option.or_eq_some_iff.1 asked with got | ⟨_, got⟩
    · exact one (q := { pt with phase := afterPartMove }) got
    · exact one got
  · exact one asked

/-- A node's release of a declared binding, with no step, is of the type of
the declaration. -/
def NodeReleasesDeclared (b : Body Ty) (ls : List (Loc Ty × Ty)) : Prop :=
  ∀ l t, (l, t) ∈ ls → ∃ x, l = bindingLoc x ∧ b.decl? x = some (t, .own)

/-- The releases of a node that only leaves scopes. -/
theorem exit_declared {c : Ctx Ty} {s : AState Ty} {scopes : List (List String)} :
    NodeReleasesDeclared c.body (nodeReleases c s [.scopeExit scopes]).1 := by
  intro l t mem
  obtain ⟨⟨x, u⟩, mem, eq⟩ := List.mem_map.1 mem
  cases eq
  exact ⟨x, rfl, edgeReleases_declared mem⟩

omit [DecidableEq Ty] in
/-- A binding's location selects its place only. -/
theorem binding_selects {tc : TypeCells Ty} {val : Valuation} {store : Store} {act : ActId} {x : String} {q : Place}
    (h : concretizesB tc val store act (bindingLoc x) q = true) : q = Place.binding act x :=
  List.mem_singleton.1 (List.contains_iff_mem.1 h)

omit [DecidableEq Ty] in
/-- The walks agree as functions where the releases of the row and those of
the node are of the same place only at the same walk. -/
theorem walks_agree {tc : TypeCells Ty} {val : Valuation} {store : Store} {act : ActId} {ls : List (Loc Ty × Ty)}
    {rel : List (Place × (Owned → List ObjId))} (agree : releasesMatch tc val store act ls rel = true)
    (same : ∀ l t q w, (l, t) ∈ ls → (q, w) ∈ rel → concretizesB tc val store act l q = true →
      w = releaseWalk tc t) {k : Nat} {q : Place} {w : Owned → List ObjId} (at_ : rel[k]? = some (q, w)) :
    ∃ l t, ls[k]? = some (l, t) ∧ w = releaseWalk tc t := by
  obtain ⟨l, t, here, selects, _⟩ := releasesMatch_at agree at_
  exact ⟨l, t, here, same l t q w (List.mem_of_getElem? here) (List.mem_of_getElem? at_) selects⟩

omit [DecidableEq Ty] in
/-- Where the releases are of declared bindings on both sides, the matching of
realization makes the walks equal. -/
theorem declared_walks {tc : TypeCells Ty} {val : Valuation} {store : Store} {act : ActId} {b : Body Ty}
    {ls : List (Loc Ty × Ty)} {rel : List (Place × (Owned → List ObjId))}
    (agree : releasesMatch tc val store act ls rel = true) (node : NodeReleasesDeclared b ls)
    (row : ∀ e ∈ rel, DeclaredRelease tc b act e) {k : Nat} {q : Place} {w : Owned → List ObjId}
    (at_ : rel[k]? = some (q, w)) : ∃ l t, ls[k]? = some (l, t) ∧ w = releaseWalk tc t := by
  refine walks_agree agree (fun l t q w here there selects => ?_) at_
  obtain ⟨x, rfl, decl⟩ := node l t here
  obtain ⟨y, u, decl', eq⟩ := row _ there
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have names := binding_selects selects
  have named : y = x := by
    simpa only [Place.binding, Place.mk.injEq, Root.binding.injEq, and_true, true_and] using names
  subst named
  rw [decl] at decl'
  cases decl'
  rfl

omit [DecidableEq Ty] in
/-- The walk of a release ends the handles of a value that fits the type of
the node's release. -/
theorem walk_ends {tc : TypeCells Ty} (law : LawfulCells tc) {t : Ty} {w : Owned → List ObjId} {v : Owned}
    (walk : w = releaseWalk tc t) (fits : fitsTy tc t v = true) : (w v).Perm v.handles := by
  rw [walk]
  exact ReleaseWalks.releaseWalk_perm law fits

#print axioms ReadBodies.release_declared
#print axioms declared_walks
#print axioms walk_ends

end Kernel.ReadBodies
