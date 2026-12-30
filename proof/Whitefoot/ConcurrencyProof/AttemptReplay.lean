import Whitefoot.ConcurrencyProof.MemberRowRun
import Whitefoot.OwnProofs.RowPart

/-! Replay up to a failed instruction under a fixed redirection.
The events belong to a row prefix, even when no step commits them. -/

namespace Kernel.AttemptReplay

-- An attempted row need not have a result or a committed event.
open MemberEdits (Edited)
open MemberRowRun (definedSame readSame)
open ReplayRows (defined_exists)

section
variable {P : Type} {r : StrandReach} {row next : Row P} {s t u : Store}
  {x : Access} {added : List RowEvent}

theorem advance (a : RowAdvance r row s x added next t)
    (agree : StorePut.Agrees u s x.place) :
    ∃ w, RowAdvance r row u x added next w ∧ Edited u s w t := by
  cases a with
  | read ha hd hg =>
    exact ⟨_, .read ha ((definedSame (x := x) (hs := r.holding) agree.1).trans hd) ((readSame agree.1).trans hg), .refl _ _⟩
  | consume ha hd hg hp =>
    have d := (definedSame (x := x) (hs := r.writeHolding) agree.1).trans hd
    obtain ⟨w, put⟩ := agree.putDefined (defined_exists hd) hp
    exact ⟨w, .consume ha d ((readSame agree.1).trans hg) put,
      .put put hp (defined_exists d) (defined_exists hd)⟩
  | write ha hd hp =>
    have d := (definedSame (x := x) (hs := r.writeHolding) agree.1).trans hd
    obtain ⟨w, put⟩ := agree.putDefined (defined_exists hd) hp
    exact ⟨w, .write ha d put, .put put hp (defined_exists d) (defined_exists hd)⟩
  | @claim p update k _ _ old value _ ha hd hg hu hp =>
    have d := (definedSame (x := x) (hs := r.writeHolding) agree.1).trans hd
    have g := (readSame agree.1).trans hg
    cases value with
    | none =>
      change some s = some t at hp
      cases hp
      exact ⟨u, .claim ha d g hu rfl, .refl _ _⟩
    | some v =>
      change s.put x.place (some v) = some t at hp
      obtain ⟨w, put⟩ := agree.putDefined (defined_exists hd) hp
      exact ⟨w, .claim ha d g hu put, .put put hp (defined_exists d) (defined_exists hd)⟩

theorem prefixMatch {first : Row P} {acc : List RowEvent}
    (matchAt : ∀ a b es z more n b', RowPrefix r first s a b es →
      RowAdvance r a b z more n b' → StorePut.Agrees u s z.place)
    (path : RowPrefix r first s row t acc) :
    ∃ w, RowPrefix r first u row w acc ∧ Edited u s w t := by
  induction path with
  | entry => exact ⟨u, .entry, .refl _ _⟩
  | step prev one ih =>
    obtain ⟨_, pre, edits⟩ := ih
    obtain ⟨w, moved, edit⟩ := advance one (edits.entry _ (matchAt _ _ _ _ _ _ _ prev one))
    exact ⟨w, .step pre moved, edits.trans edit⟩

theorem atCut {first : Row P} {acc : List RowEvent} (path : RowPrefix r first s row t acc) :
    execRow r first s [] = execRow r row t acc := by
  induction path with
  | entry => rfl
  | step _ one ih => exact ih.trans (one.runs _)

theorem transfer {first : Row P} {acc : List RowEvent} {why : String}
    (matchAt : ∀ a b es z more n b', RowPrefix r first s a b es →
      RowAdvance r a b z more n b' → StorePut.Agrees u s z.place)
    (path : RowPrefix r first s (.outside why) t acc) :
    execRow r first u [] = .stuck why := by
  obtain ⟨_, moved, _⟩ := prefixMatch matchAt path
  exact (atCut moved).trans rfl

end

/-- Guard reads up to an explicit failure. Keep occurrences, including
repeated reads of the same place, in evaluation order. -/
inductive Guard (hs : List ObjId) (s : Store) (why : String) :
    Test → List (Place × Held) → Prop where
  | stop : Guard hs s why (.outside why) []
  | read {p : Place} {k : Held → Test} {h : Held} {rest : List (Place × Held)}
      (plain : ∀ w, p.root ≠ .word w)
      (valid : ({ kind := .read, place := p } : Access).defined s hs = true)
      (value : s.get? p = some h)
      (tail : Guard hs s why (k h) rest) :
      Guard hs s why (.read p k) ((p, h) :: rest)

section
variable {hs : List ObjId} {s u : Store} {why : String} {test : Test} {reads : List (Place × Held)}

theorem guardCut (owner : stuckOwner why = some .operations) :
    ∀ (t : Test) (acc : List Access), evalTest hs t s acc = .error why →
      ∃ xs, Guard hs s why t xs := by
  intro t
  induction t with
  | read p k ih =>
    intro acc fail
    simp only [evalTest] at fail
    split at fail
    · cases fail
      exfalso
      revert owner
      decide +kernel
    · rename_i h valid value plain
      obtain ⟨xs, tail⟩ := ih h _ fail
      exact ⟨_, .read plain valid value tail⟩
    · cases fail
      exfalso
      revert owner
      decide +kernel
  | result => intro acc fail; simp [evalTest] at fail
  | outside =>
    intro acc fail
    simp only [evalTest, Except.error.injEq] at fail
    subst why
    exact ⟨[], .stop⟩

theorem Guard.replay (path : Guard hs s why test reads)
    (same : ∀ p h, (p, h) ∈ reads → PlaceAgrees u s p) :
    Guard hs u why test reads := by
  induction path with
  | stop => exact .stop
  | @read p k h rest plain valid value _ ih =>
    have here := same p h (List.mem_cons_self ..)
    exact .read plain ((definedSame (hs := hs) (x := { kind := .read, place := p }) here).trans valid)
      ((readSame here).trans value) (ih fun q v mem => same q v (List.mem_cons_of_mem _ mem))

theorem Guard.failure (path : Guard hs s why test reads) :
    ∀ acc, evalTest hs test s acc = .error why := by
  induction path with
  | stop => intro acc; rfl
  | @read p k h rest plain valid value _ ih =>
    intro acc
    cases root : p.root with
    | word w => exact absurd root (plain w)
    | _ => simp only [evalTest, root, valid, value]; exact ih _

end

#print axioms transfer
#print axioms guardCut
#print axioms Guard.replay
#print axioms Guard.failure

end Kernel.AttemptReplay
