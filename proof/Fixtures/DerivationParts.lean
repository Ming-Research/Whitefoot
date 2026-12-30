import Whitefoot.DerivationProof.Parts
import Fixtures.DerivationStatementChecks

/-! # Parts of a completed DER-1 problem whose open pairs change -/

namespace DerPartCheck

open Kernel.Der
open DerProbe (v k)

private def completed (reads : List Read) (ls : List Lit) (choices : List Choice := []) : Elab :=
  ⟨⟨reads, 8, ls, [], [], [], [], choices, [], [], []⟩, 8, 0⟩

-- Atoms 0 and 1 are i and j, 2 and 3 are a[i] and a[j].
private def readsA : List Read := [⟨2, 0, [.sub (v 0)]⟩, ⟨3, 0, [.sub (v 1)]⟩]

private def weak : Elab :=
  completed readsA [.le (v 2), .le (1 - v 3), .le (v 0 - v 1)]

private def part : Elab :=
  completed readsA (.le (v 1 - v 0) :: weak.st.lits)

private def whole : Elab :=
  completed readsA (.eq (v 0 - v 1) :: part.st.lits)

#guard DerStatementCheck.orders.all fun s =>
  !(weak.refuted s) && !(part.ctx s).pairs.isEmpty && (whole.ctx s).pairs.isEmpty &&
    part.refuted s && whole.refuted s

example : part.st.PartOf whole.st ∧ part.st.choices = [] := by
  refine ⟨⟨List.Sublist.refl _, fun _ h => List.mem_cons_of_mem _ h,
    fun _ h => h, fun _ h => h, fun _ h => h, ?_, fun _ h => h⟩, rfl⟩
  intro d hd
  exact ⟨d, hd, rfl⟩

-- Here i is b[k], atom 4 is b[m], and atoms 5 and 6 are k and m.
-- Only the open pair of reads of a makes the choice naming i near.
private def joined : Choice := ⟨0, 7, 0, [], [[.le 1]]⟩

private def withJoin (ls : List Lit) : Elab :=
  completed (⟨0, 1, [.sub (v 5)]⟩ :: ⟨4, 1, [.sub (v 6)]⟩ :: readsA) ls [joined]

private def small : Elab := withJoin []
private def large : Elab :=
  withJoin [.eq (v 5 - v 6), .eq (v 4 - k 3), .eq (v 1 - k 5)]

#guard DerStatementCheck.orders.all fun s =>
  (small.ctx s).near small.st.lits joined && !(large.ctx s).near large.st.lits joined &&
    small.refuted s

#guard DerStatementCheck.orders.all fun s => !(large.refuted s)

/-- Dropping the restriction on join choices loses agreement. -/
theorem joins_change_refutation :
    ¬ (∀ (s s' : Strategy) (q e : Elab), q.st.PartOf e.st →
      q.refuted s = true → e.refuted s' = true) := by
  intro h
  have hp : small.st.PartOf large.st := by
    refine ⟨List.Sublist.refl _, List.nil_subset _, fun _ m => m, fun _ m => m,
      fun _ m => m, ?_, fun _ m => m⟩
    intro d hd
    exact ⟨d, hd, rfl⟩
  have hs : small.refuted Strategy.canon = true := by decide +kernel
  have hl : large.refuted Strategy.canon = false := by decide +kernel
  have he := h Strategy.canon Strategy.canon small large hp hs
  rw [hl] at he
  cases he

/-- A concrete selector that omits every join and every instance. -/
private def selectPart (e : Elab) : Option Elab :=
  some { e with st := { e.st with choices := [], insts := [] } }

example : ShortcutSound (partShortcut selectPart Strategy.canon) := by
  apply Kernel.derPartShortcutSound
  intro e q he
  cases he
  refine ⟨⟨List.Sublist.refl _, fun _ h => h, fun _ h => h, fun _ h => h,
    List.nil_subset _, ?_, List.nil_subset _⟩, rfl⟩
  intro d hd
  exact ⟨d, hd, rfl⟩

-- Vary a nested read's index and the facts about the two outer reads.
-- Sample subsets of the literals, definitions, instances and reads with
-- fixed seeds. The extra equality closes the inner pair in the whole.
private def sample (seed : Nat) : Elab × Elab :=
  let bit := fun i => seed.testBit i
  let reads := (small.st.reads.filter fun r => r.ver == 1 || bit (r.atom + 2))
  -- With a zero lower bound both outer reads may be zero.
  let lower := if bit 9 then k 0 else k 1
  let facts : List Lit := [.le (v 2), .le (lower - v 3), .le (v 0 - v 1), .le (v 1 - v 0)]
  let defn : Def := ⟨1, [[.eq (v 1 - v 4)], [.eq (v 1 - v 4 - 1)]]⟩
  let rule : Impl := ⟨[.ne (v 0 - v 1)], .le (v 3), []⟩
  let eqn := Lit.eq (v 5 - v 6 - k (if bit 8 then 1 else 0))
  let base := completed small.st.reads (eqn :: facts)
  let full := { base with st := { base.st with defs := [defn], insts := [rule] } }
  let q := completed reads ((facts.zipIdx.filter fun p => bit p.2).map Prod.fst)
  let sub := { q with st := { q.st with
    defs := if bit 6 then [defn] else []
    insts := if bit 7 then [rule] else [] } }
  (sub, full)

private def samples :=
  [sample 63, sample (63 + 512)] ++
    (List.range 16).flatMap fun n =>
      let seed := (1664525 * n + 1013904223) % 512
      [sample seed, sample (seed + 512)]

#guard samples.any fun (q, e) =>
  (q.ctx Strategy.canon).pairs.any fun pr => !(e.ctx Strategy.canon).pairs.contains pr

#guard samples.any fun (q, _) => q.refuted Strategy.canon
#guard samples.any fun (_, e) => !(e.refuted Strategy.canon)
#guard samples.all fun (q, e) => DerStatementCheck.orders.all fun s =>
  !(q.refuted s) || e.refuted s

end DerPartCheck
