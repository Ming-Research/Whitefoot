module

public import Whitefoot.ReadBodies.Launches

/-!
# The source of a numbered ownership node

The program and its point tables are two projections of the same signature
list. A signature alone supplies a body in the program but no source point.
-/

@[expose] public section


namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty] {inp : Inputs Ty} {place : Placing Ty}
  {r : ReadBodies Ty} {fn : String} {k j : Nat} {part : ReadBody Ty}

theorem part_source (read : readBodies inp place = .ok r)
    (atPart : r.parts[k]? = some (fn, some part)) :
    r.prog[k]? = some part.body ∧
      ∃ sig f, inp.sigs[k]? = some (fn, sig) ∧ inp.src.fn? fn = some f ∧
        readBody inp f place = .ok part := by
  unfold readBodies at read
  dsimp only at read
  split at read
  · injection read with eq
    subst r
    dsimp only at atPart ⊢
    simp only [List.getElem?_map] at atPart ⊢
    cases hs : inp.sigs[k]? with
    | none => rw [hs] at atPart; cases atPart
    | some pair =>
      obtain ⟨name, sig⟩ := pair
      rw [hs] at atPart
      change some (name, ((inp.src.fn? name).map (readBody inp · place)).bind (·.toOption)) =
        some (fn, some part) at atPart
      obtain ⟨sameName, body⟩ := Prod.mk.inj (Option.some.inj atPart)
      subst fn
      cases hf : inp.src.fn? name with
      | none => rw [hf] at body; cases body
      | some f =>
        rw [hf] at body
        change (readBody inp f place).toOption = some part at body
        cases hb : readBody inp f place with
        | error us => rw [hb] at body; cases body
        | ok b =>
          rw [hb] at body
          have same : b = part := Option.some.inj body
          subst b
          refine ⟨?_, sig, f, rfl, rfl, hb⟩
          simp [hf, hb]
  · cases read

omit [DecidableEq Ty] in
theorem ReadBodies.point_part {p : BodyPt} (node : r.nodeAt fn p = some (k, j)) :
    ∃ b, r.parts[k]? = some (fn, some b) ∧ b.points.lookup p = some j := by
  unfold ReadBodies.nodeAt at node
  obtain ⟨i, found, rest⟩ := Option.bind_eq_some_iff.mp node
  obtain ⟨b, got, mapped⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨n, pos, eq⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨ik, nj⟩ := Prod.mk.inj eq
  subst k j
  obtain ⟨lt, named, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  rw [List.getElem?_eq_getElem lt] at got
  change r.parts[i].2 = some b at got
  refine ⟨b, ?_, pos⟩
  rw [List.getElem?_eq_getElem lt]
  exact congrArg some (Prod.ext (beq_iff_eq.mp named) got)

theorem node_source {c : SiteCode} {pt : SourcePt} (read : readBodies inp place = .ok r)
    (node : c.nodeOf r pt = some (k, j)) :
    ∃ p, ∃ b : ReadBody Ty, ∃ sig f, c.bodyPoint pt = some p ∧ b.points.lookup p = some j ∧
      r.parts[k]? = some (pt.fn, some b) ∧ r.prog[k]? = some b.body ∧
      inp.sigs[k]? = some (pt.fn, sig) ∧ inp.src.fn? pt.fn = some f ∧
      readBody inp f place = .ok b := by
  unfold SiteCode.nodeOf at node
  obtain ⟨n, found, node⟩ := Option.bind_eq_some_iff.mp node
  obtain ⟨_, _, node⟩ := Option.bind_eq_some_iff.mp node
  obtain ⟨_, _, node⟩ := Option.bind_eq_some_iff.mp node
  cases node
  obtain ⟨p, point, atNode⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨b, partAt, loc⟩ := ReadBodies.point_part atNode
  obtain ⟨body, sig, f, source⟩ := part_source read partAt
  exact ⟨p, b, sig, f, point, loc, partAt, body, source⟩

end Kernel.ReadBodies
