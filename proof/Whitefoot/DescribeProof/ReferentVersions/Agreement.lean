module

public import Whitefoot.DescribeProof.ReferentVersions.Cuts

/-!
# Agreement at the places a parameter may write (#2199)

Compare complete subvalues at the cut, including the contents of slots
not selected by a clause. A store update and a version update at the
same path preserve this comparison, whether the edit is above the cut,
below it or in a sibling. For a range the cut compares individual slots.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Writes

variable {x y a b a' b' : Option Owned} {q r : Path}

private theorem unique_put (left : Put q y a a') (right : Put q y a b') : a' = b' := by
  rcases left with ⟨rfl, rfl⟩ | ⟨u, v, rfl, rfl, ne, set⟩
  · rcases right with ⟨_, rfl⟩ | ⟨_, _, _, _, ne, _⟩
    · rfl
    · exact absurd rfl ne
  · rcases right with ⟨eq, _⟩ | ⟨w, z, eq, rfl, _, set'⟩
    · exact absurd eq ne
    cases eq
    exact set.symm.trans set'

private theorem put_under (update : Put (r ++ q) y a a') :
    Put q y (a.bind (·.at? r)) (a'.bind (·.at? r)) := by
  by_cases empty : r = []
  · subst r
    rw [bind_at_nil, bind_at_nil]
    exact update
  rcases update with ⟨eq, _⟩ | ⟨u, v, rfl, rfl, _, set⟩
  · exact absurd (List.append_eq_nil_iff.mp eq).1 empty
  exact put_child empty set

private theorem outside_put (update : Put q y a a') (off : ¬ q <+: r) (above : ¬ r <+: q) :
    a'.bind (·.at? r) = a.bind (·.at? r) := by
  rcases update with ⟨rfl, _⟩ | ⟨u, v, rfl, rfl, ne, set⟩
  · exact absurd List.nil_prefix off
  obtain ⟨i, tail, rfl⟩ := List.exists_cons_of_ne_nil ne
  exact (setAt_reads tail i u v y set).2 r off above

private theorem at_more (a : Option Owned) (q r : Path) :
    a.bind (·.at? (q ++ r)) = (a.bind (·.at? q)).bind (·.at? r) := by
  cases a with
  | none => rfl
  | some w => exact rel_at?_append w q r

theorem same_after_put (left : Put q y a a') (right : Put q y b b')
    (same : a.bind (·.at? r) = b.bind (·.at? r)) :
    a'.bind (·.at? r) = b'.bind (·.at? r) := by
  by_cases above : r <+: q
  · obtain ⟨tail, rfl⟩ := above
    have l := put_under (r := r) (q := tail) left
    rw [same] at l
    exact unique_put l (put_under (r := r) (q := tail) right)
  by_cases below : q <+: r
  · obtain ⟨tail, rfl⟩ := below
    rw [at_more, at_more b', (FollowsProof.put_at left).1, (FollowsProof.put_at right).1]
  rw [outside_put left below above, outside_put right below above, same]

/-- A path in the version paired with the physical location selected
by an entry of the ownership row. -/
def CutPath (e : RowEntry) (h : Held) (r : Path) (p : Place) : Prop :=
  match h with
  | .ref z _ => r = e.path.below ∧ p = z.below r
  | .range _ es _ => e.path.steps = [] ∧ ∃ i, r = [i] ∧ es[i]? = some p
  | .owned _ => False

variable {e : RowEntry} {h : Held} {p z : Place} {s t : Store} {c : Option Held}

theorem CutPath.under (path : CutPath e h r p) {saved : Store} {act : ActId}
    (entry : saved.root? (.binding act (entryName e.path.param)) = some h) : UnderEntry saved act e p := by
  refine ⟨p, ?_, ov_covers_refl p⟩
  rw [entry]
  cases h with
  | owned => exact False.elim path
  | ref =>
    obtain ⟨rfl, rfl⟩ := path
    rw [heldRowPlaces_ref]
    exact List.mem_cons_self
  | range =>
    obtain ⟨none, _, _, slot⟩ := path
    rw [heldRowPlaces_range, none]
    exact List.mem_of_getElem? slot

def AgreesAt (s : Store) (e : RowEntry) (h : Held) (x : Option Owned) : Prop :=
  ∀ r z, CutPath e h r z → x.bind (·.at? r) = ownedAt s z

theorem agrees_entry (s : Store) (e : RowEntry) (h : Held) :
    AgreesAt s e h (captureContents s h) := by
  intro r z path
  cases h with
  | owned => exact False.elim path
  | ref base =>
    obtain ⟨_, rfl⟩ := path
    exact (ownedAt_suffix s base r).symm
  | range base es ks =>
    obtain ⟨_, i, rfl, slot⟩ := path
    change (projectRange s es).at? [i] = _
    rw [projectRange_get, slot]
    rfl

theorem AgreesAt.beside (before : AgreesAt s e h x) (put : s.put p c = some t)
    (apart : ∀ r z, CutPath e h r z → p.overlaps z = false) : AgreesAt t e h x := by
  intro r z path
  rw [before r z path, ownedAt_eq, ownedAt_eq, get?_put_apart put (apart r z path)]

theorem AgreesAt.other (before : AgreesAt s e h x) (put : s.put p c = some t)
    {T : Type} {body : Body T} {saved : Store} {act : ActId} {f : RowEntry}
    (apart : ParameterWritesApart saved body act) (write : f ∈ body.row) (cat : f.cat = .writes)
    (under : UnderEntry saved act f p) (member : e ∈ body.row) (diff : e.path.param ≠ f.path.param)
    (entry : saved.root? (.binding act (entryName e.path.param)) = some h) : AgreesAt t e h x :=
  before.beside put fun _ _ path => apart f write cat e member diff _ _ under (path.under entry)

theorem AgreesAt.own (before : AgreesAt s e h a) (put : s.put p c = some t)
    (loc : h.placeBelow q = some p) (edit : Put q (ownedOf c) a a')
    (distinct : ∀ b es ks, h = .range b es ks → placesApart es = true) : AgreesAt t e h a' := by
  intro r z path
  have same := before r z path
  cases h with
  | owned => exact False.elim path
  | ref base ks =>
    obtain ⟨_, rfl⟩ := path
    have eq : base.below q = p := Option.some.inj loc
    subst p
    have store := written_put (store_written (r := base.root) (path := base.path) (q := q) put)
    rw [← ownedAt_eq, ← ownedAt_eq] at store
    change _ = ownedAt t ⟨base.root, base.path ++ r⟩
    rw [ownedAt_suffix]
    exact same_after_put edit store (r := r) (by rw [← ownedAt_suffix]; exact same)
  | range base es ks =>
    obtain ⟨_, i, rfl, slot⟩ := path
    cases q with
    | nil => cases loc
    | cons j tail =>
      obtain ⟨u, found, eq⟩ := Option.map_eq_some_iff.mp
        (show es[j]?.map (fun v => v.below tail) = some p from loc)
      subst p
      by_cases sameSlot : j = i
      · subst j
        rw [slot] at found
        have eq := Option.some.inj found
        subst u
        have store := written_put (store_written (r := z.root) (path := z.path) (q := tail) put)
        rw [← ownedAt_eq, ← ownedAt_eq] at store
        have part := put_under (r := [i]) (q := tail) edit
        rw [same] at part
        exact unique_put part store
      · have apart := placesApart_get (distinct base es ks rfl) found slot sameSlot
        have off := ov_apart_of_covers apart (covers_append u tail) (ov_covers_refl z)
        rw [outside_put edit (fun pre => sameSlot (List.cons_prefix_cons.mp pre).1)
          (fun pre => sameSlot (List.cons_prefix_cons.mp pre).1.symm), same,
          ownedAt_eq, ownedAt_eq, get?_put_apart put off]

end Kernel.ReferentVersions
