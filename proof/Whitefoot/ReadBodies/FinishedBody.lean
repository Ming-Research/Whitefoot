module

public import Whitefoot.ReadBodies.PointGrowth
public import Whitefoot.ReadProgram.BodyProof

/-!
# The reading behind a point of a finished body

`readBody` reads the points of a body in order, each from what the ones before
it made, and then numbers the nodes. The offsets, symbols and captures of the
body are those of the last reading, so each point's reading still describes the
body (`readBody_final`).
-/

@[expose] public section

namespace Kernel.ReadBodies

open ReadProgram (success mapped_ok)

variable {Ty : Type}

/-- Numbering the nodes keeps what the readings recorded. -/
theorem number_records [DecidableEq Ty] {applies : Ev Ty → Bool} {f : SourceFn} {sig : Body Ty} {pts : Drafts Ty}
    {m : Made Ty} {part : ReadBody Ty} (read : number applies f sig pts m = .ok part) :
    part.body.offsets = m.offsets ∧ part.body.syms = m.syms ∧ part.captures = m.captures := by
  unfold number at read
  obtain ⟨_, _, read⟩ := success read
  obtain ⟨_, _, read⟩ := success read
  cases read
  exact ⟨rfl, rfl, rfl⟩

/-- The last reading describes the body made of it. -/
theorem final_last {b : Body Ty} {atoms : List (Sym × SPos × Nat × Tree)} {m : Made Ty}
    (offsets : b.offsets = m.offsets) (syms : b.syms = m.syms) (captures : atoms = m.captures) : Final b atoms m where
  offsets j _ := by
    unfold Body.offset?
    rw [offsets]
  syms j x _ := by rw [syms]
  captures e mem := by rw [captures]; exact mem

theorem fresh_empty : ({} : Made Ty).Fresh := fun _ mem => by cases mem

/-- The points a loop reads one after another. -/
theorem forIn_reads [DecidableEq Ty] {E S : Type} {inp : Inputs Ty} {f : SourceFn} {types : BodyTypes Ty} {made : S → Made Ty}
    {drafts : S → Drafts Ty} {body : BodyPt → S → Except E (ForInStep S)}
    (turn : ∀ p s r, body p s = .ok r → ∃ s', r = .yield s' ∧ readPoint inp f types p (made s) = .ok (made s') ∧
      drafts s' = drafts s ++ [(p, (made s').done)]) :
    ∀ (l : List BodyPt) (s s' : S), (forIn l s body : Except E S) = .ok s' →
      Grown (made s) (made s') ∧ (∀ d ∈ drafts s, d ∈ drafts s') ∧
      ∀ p ∈ l, ∃ m m', readPoint inp f types p m = .ok m' ∧ Grown (made s) m ∧ Grown m' (made s') ∧
        (p, m'.done) ∈ drafts s'
  | [], s, s', h => by
    rw [List.forIn_nil] at h
    cases h
    exact ⟨.refl _, fun _ mem => mem, fun _ mem => by cases mem⟩
  | p :: l, s, s', h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, one, two⟩ := success h
    obtain ⟨s₁, rfl, read, more⟩ := turn p s r one
    obtain ⟨later, kept, rest⟩ := forIn_reads turn l s₁ s' two
    have grown := readPoint_grown read
    refine ⟨grown.trans later, fun d mem => kept d (by rw [more]; exact List.mem_append_left _ mem), fun q mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨_, _, read, .refl _, later, kept _ (by rw [more]; exact List.mem_append_right _ (List.mem_singleton.2 rfl))⟩
    · obtain ⟨m, m', read', from_, to, there⟩ := rest q mem
      exact ⟨m, m', read', grown.trans from_, to, there⟩

/-- **Each point of a body that is read has a reading that describes the
body.** The reading starts from what earlier points recorded, and the body's
nodes are numbered from its drafts. -/
theorem readBody_final [DecidableEq Ty] {inp : Inputs Ty} {f : SourceFn} {place : Placing Ty} {part : ReadBody Ty}
    (read : readBody inp f place = .ok part) :
    ∃ types, inp.types f.name = some types ∧ ∃ (points : List BodyPt) (drafts placed : Drafts Ty)
      (sig : Body Ty) (kept : ReadBody Ty) (last : Made Ty), place f drafts = .ok placed ∧
      number inp.appliesRow f sig placed last = .ok kept ∧
      number inp.appliesRow f sig (kept.returnsAtOnce placed) last = .ok part ∧
      ∀ p ∈ points, ∃ m m', readPoint inp f types p m = .ok m' ∧ m.Fresh ∧ Final part.body part.captures m' ∧
        (p, m'.done) ∈ drafts := by
  unfold readBody at read
  dsimp only at read
  split at read
  · rename_i types found
    refine ⟨types, found, ?_⟩
    split at read
    · split at read
      · cases read
      split at read
      · cases read
      obtain ⟨last, loop, read⟩ := success read
      obtain ⟨placed, puts, read⟩ := success read
      obtain ⟨kept, first, read⟩ := success read
      obtain ⟨offsets, syms, captures⟩ := number_records (mapped_ok read)
      obtain ⟨_, _, each⟩ := forIn_reads (inp := inp) (f := f) (types := types) (made := (·.1)) (drafts := (·.2))
        (fun p s r turn => by
          obtain ⟨m', one, turn⟩ := success turn
          cases turn
          exact ⟨_, rfl, mapped_ok one, rfl⟩) _ _ _ loop
      refine ⟨_, last.2, placed, _, kept, last.1, mapped_ok puts, mapped_ok first, mapped_ok read, fun p mem => ?_⟩
      obtain ⟨m, m', here, from_, to, there⟩ := each p mem
      exact ⟨m, m', here, fresh_empty.grown from_, (final_last offsets syms captures).before to, there⟩
    · cases read
  · cases read

end Kernel.ReadBodies
