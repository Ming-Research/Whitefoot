module

public import Whitefoot.ReadBodies.FinishedBody

/-!
# The numbers of a body's nodes

`number` puts the drafts of a body's points one after another. A node has the
events of its draft, and a point's first node is the one after all the drafts
of the points before it.
-/

@[expose] public section

namespace Kernel.ReadBodies

open ReadProgram (success)

variable {Ty : Type}

/-- Every point with the number of its first node, the first point's being
`n`. -/
def startsFrom : Nat → Drafts Ty → List (BodyPt × Nat)
  | _, [] => []
  | n, (p, ds) :: rest => (p, n) :: startsFrom (n + ds.length) rest

/-- The drafts of a body's points in order. -/
def Drafts.nodes (pts : Drafts Ty) : List (Draft Ty) := pts.flatMap (·.2)

theorem starts_fold : ∀ (pts : Drafts Ty) (acc : List (BodyPt × Nat)) (n : Nat),
    (pts.foldl (init := (acc, n)) fun (acc, n) (p, ds) => (acc ++ [(p, n)], n + ds.length)).1 =
      acc ++ startsFrom n pts
  | [], acc, _ => (List.append_nil acc).symm
  | (p, ds) :: rest, acc, n => by
    rw [List.foldl_cons, starts_fold rest]
    simp only [startsFrom, List.append_assoc, List.singleton_append]

/-- A loop that appends one result a turn maps its list. -/
theorem forIn_maps {E α β γ : Type} {out : β → γ} {given : α → γ} {body : α → List β → Except E (ForInStep (List β))}
    (turn : ∀ a s r, body a s = .ok r → ∃ b, r = .yield (s ++ [b]) ∧ out b = given a) :
    ∀ (l : List α) (s s' : List β), (forIn l s body : Except E (List β)) = .ok s' →
      s'.map out = s.map out ++ l.map given
  | [], s, s', h => by
    rw [List.forIn_nil] at h
    cases h
    simp
  | a :: l, s, s', h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, one, two⟩ := success h
    obtain ⟨b, rfl, eq⟩ := turn a s r one
    rw [forIn_maps turn l _ s' two]
    simp [eq]

/-- **The nodes of a numbered body have the events of its drafts**, and its
points have the numbers of their first nodes. -/
theorem number_nodes [DecidableEq Ty] {applies : Ev Ty → Bool} {f : SourceFn} {sig : Body Ty} {pts : Drafts Ty}
    {m : Made Ty} {part : ReadBody Ty} (read : number applies f sig pts m = .ok part) :
    part.body.nodes.map (·.evs) = pts.nodes.map (·.evs) ∧ part.points = startsFrom 0 pts := by
  unfold number at read
  obtain ⟨_, _, read⟩ := success read
  obtain ⟨nodes, loop, read⟩ := success read
  cases read
  refine ⟨?_, (starts_fold pts [] 0).trans (List.nil_append _)⟩
  have all := forIn_maps (out := fun node : Node Ty => node.evs)
    (given := fun x : (BodyPt × Nat × Draft Ty) × Nat => x.1.2.2.evs) (fun a s r turn => by
      obtain ⟨⟨p, base, d⟩, j⟩ := a
      dsimp only at turn
      split at turn
      · cases turn
      split at turn
      · cases turn
      obtain ⟨_, _, turn⟩ := success turn
      obtain ⟨_, _, turn⟩ := success turn
      cases turn
      exact ⟨_, rfl, rfl⟩) _ _ _ loop
  refine all.trans ?_
  rw [List.map_nil, List.nil_append,
    show (fun x : (BodyPt × Nat × Draft Ty) × Nat => x.1.2.2.evs) = (fun y => y.2.2.evs) ∘ Prod.fst from rfl,
    ← List.map_map, List.zipIdx_map_fst]
  simp only [Drafts.nodes, List.map_flatMap, List.map_map]
  rfl

/-- The drafts of a point stand from its first node on. -/
theorem starts_draft {p : BodyPt} {k : Nat} : ∀ {pts : Drafts Ty} {n : Nat}, (startsFrom n pts).lookup p = some k →
    ∃ ds, (p, ds) ∈ pts ∧ n ≤ k ∧ ∀ i d, ds[i]? = some d → pts.nodes[k - n + i]? = some d
  | [], _, h => by cases h
  | (q, ds) :: rest, n, h => by
    rw [startsFrom, List.lookup_cons] at h
    split at h
    · rename_i same
      cases h
      refine ⟨ds, by rw [eq_of_beq same]; exact List.mem_cons_self, Nat.le_refl _, fun i d here => ?_⟩
      rw [Nat.sub_self, Nat.zero_add, Drafts.nodes, List.flatMap_cons,
        List.getElem?_append_left (List.getElem?_eq_some_iff.1 here).1]
      exact here
    · obtain ⟨es, mem, low, each⟩ := starts_draft h
      refine ⟨es, List.mem_cons_of_mem _ mem, by omega, fun i d here => ?_⟩
      have at_ := each i d here
      rw [Drafts.nodes, List.flatMap_cons, List.getElem?_append_right (by dsimp only; omega)]
      dsimp only
      rw [show k - n + i - ds.length = k - (n + ds.length) + i by omega]
      exact at_

/-- A node of a numbered body, from the point and the place of its draft. -/
theorem number_node [DecidableEq Ty] {applies : Ev Ty → Bool} {f : SourceFn} {sig : Body Ty} {pts : Drafts Ty}
    {m : Made Ty} {part : ReadBody Ty} (read : number applies f sig pts m = .ok part) {p : BodyPt} {n : Nat}
    (at_ : part.points.lookup p = some n) :
    ∃ ds, (p, ds) ∈ pts ∧ ∀ i d, ds[i]? = some d →
      ∃ node, part.body.nodes[n + i]? = some node ∧ node.evs = d.evs := by
  obtain ⟨nodes, points⟩ := number_nodes read
  rw [points] at at_
  obtain ⟨ds, mem, _, each⟩ := starts_draft at_
  refine ⟨ds, mem, fun i d here => ?_⟩
  have there := congrArg (·[n + i]?) nodes
  simp only [List.getElem?_map] at there
  have draft := each i d here
  rw [Nat.sub_zero] at draft
  rw [draft, Option.map_some] at there
  exact Option.map_eq_some_iff.1 there

end Kernel.ReadBodies
