module

public import Whitefoot.ReadProgram.ReaderProof

@[expose] public section


namespace Kernel.ReadProgram

/-- First select an exit with its full list of bindings. The ownership
state used to walk each binding belongs to that exit. The activation
does not affect which bindings are released or their order. -/
def ReleasesAtExit (prm : RowParams) : Prop :=
  ∀ (pt : SourcePt) (gone : List String), ∃ walk : String → Option (Owned → List ObjId),
    ∀ act, prm.release pt act gone =
      gone.filterMap fun x => (walk x).map fun w => (Place.binding act x, w)

section
variable {T : Type} [DecidableEq T]

def walkAt (tc : TypeCells T) (b : Body T) (st : AState T) (x : String) :
    Option (Owned → List ObjId) :=
  match b.decl? x with
  | some (t, .own) => if st.live.contains x then some (releaseWalk tc t) else none
  | _ => none

omit [DecidableEq T] in
private theorem scopeWalk (tc : TypeCells T) (b : Body T) (st : AState T) (act : ActId)
    (gone : List String) :
    (edgeReleasesFor tc b st (gone.map ([·])) act).2 =
      gone.filterMap fun x => (walkAt tc b st x).map fun w => (Place.binding act x, w) := by
  unfold edgeReleasesFor edgeReleases
  induction gone with
  | nil => rfl
  | cons x xs ih =>
    cases decl : b.decl? x with
    | none => simpa [List.filterMap_cons, walkAt, decl] using ih
    | some d =>
      rcases d with ⟨t,mode⟩
      cases mode <;> by_cases h : x ∈ st.live <;>
        simpa [List.filterMap_cons, walkAt, decl, h] using ih

theorem exitWalk (tc : TypeCells T) (bs : ReadBodies.ReadBodies T) (pt : SourcePt) (gone : List String) :
    ∃ walk : String → Option (Owned → List ObjId), ∀ act,
      releaseParam tc bs.edge pt act gone =
        gone.filterMap fun x => (walk x).map fun w => (Place.binding act x, w) := by
  have casesAt : (bs.edge pt gone).2.2 = [] ∨ (bs.edge pt gone).2.2 = gone.map ([·]) := by
    unfold ReadBodies.ReadBodies.edge
    split
    · exact .inl rfl
    · split
      · exact .inr rfl
      · exact .inl rfl
  change ∃ walk : String → Option (Owned → List ObjId), ∀ act,
    (edgeReleasesFor tc (bs.edge pt gone).1 (bs.edge pt gone).2.1 (bs.edge pt gone).2.2 act).2 =
      gone.filterMap fun x => (walk x).map fun w => (Place.binding act x, w)
  rcases casesAt with empty | selected
  · rw [empty]
    exact ⟨fun _ => none, fun _ => by simp [edgeReleasesFor, edgeReleases]⟩
  · rw [selected]
    exact ⟨_, fun act => scopeWalk tc _ _ act gone⟩
end

theorem releasesAtExit {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p) : ReleasesAtExit ((reader g std).params p) := by
  unfold ReleasesAtExit
  rw [(release_remaining ok).1]
  exact exitWalk _ _

theorem ReleasesAtExit.places {prm : RowParams} (exit : ReleasesAtExit prm)
    (pt : SourcePt) (act : ActId) (gone : List String) :
    (prm.release pt act gone).map Prod.fst = (releasedRoots prm pt gone).map (Place.binding act) := by
  obtain ⟨walk, eq⟩ := exit pt gone
  let atExit := { prm with release := fun _ a xs => xs.filterMap fun x => (walk x).map fun w => (Place.binding a x, w) }
  have law : ReleasesEach atExit := fun _ => ⟨walk, fun _ _ => rfl⟩
  unfold releasedRoots
  rw [eq, eq]
  exact law.places pt act gone

theorem ReleasesAtExit.roots {prm : RowParams} (exit : ReleasesAtExit prm)
    (pt : SourcePt) (gone : List String) :
    ∃ walk : String → Option (Owned → List ObjId),
      (∀ act, prm.release pt act gone =
        gone.filterMap fun x => (walk x).map fun w => (Place.binding act x, w)) ∧
      releasedRoots prm pt gone = gone.filter fun x => (walk x).isSome := by
  obtain ⟨walk, eq⟩ := exit pt gone
  refine ⟨walk,eq,?_⟩
  let atExit := { prm with release := fun _ a xs => xs.filterMap fun x => (walk x).map fun w => (Place.binding a x, w) }
  unfold releasedRoots
  rw [eq]
  exact releasedRoots_filter (prm := atExit) (pt := pt) (walk := walk) (fun _ _ => rfl) gone

theorem ReleasesAtExit.leaving {prm : RowParams} (exit : ReleasesAtExit prm)
    (pt : SourcePt) (act : ActId) (gone : List String) {x : Place × (Owned → List ObjId)}
    (mem : x ∈ prm.release pt act gone) : ∃ r ∈ gone, x.1 = Place.binding act r := by
  obtain ⟨walk, eq⟩ := exit pt gone
  rw [eq] at mem
  obtain ⟨r, h, get⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp get
  exact ⟨r,h,rfl⟩

end Kernel.ReadProgram
