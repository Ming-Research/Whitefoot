import Whitefoot.ConcurrencyProof.SourceStarts
import Whitefoot.ConcurrencyProof.SourceTargets
import Whitefoot.ConcurrencyProof.SourceCopyWrites
import Whitefoot.ConcurrencyProof.CellReturnValues
import Whitefoot.ConcurrencyProof.CellWriteback

/-! # Copy contents from launch through a completed child's waiting interval [WAIT-2]

The actor and the equality of lookups after completion are supplied by
the interval proof. Neither says anything about the type of a write.
All type indices below are the parts of the original launch.
-/

namespace Kernel.SourceCopyValues

open Varied FrameStep CallProof

variable {c : Started SiteCode} {env : Env} {b : MemberSite SourcePt}
  {z : StrandId} {k : MemberKey} {x : CellPart} {m n last : Machine SourcePt}

def LegalAt (x : CellPart) (z : StrandId) (s : Store) : Prop :=
  Segments.Legal (sourceDomain x) x.family (s.get? (x.copy (z, 0)))

theorem initial (names : CopiesUnnamedIn c env last) (occ : b.Occurs c env last)
    (child : b.Starts z k) (part : x.In b.cells) :
    LegalAt x z b.start.store ∧ b.start.store.get? (x.copy (z, 0)) = x.family.initialCopy := by
  have started := (SourceDomains.starts names occ child).2 x part
  exact ⟨⟨started.1, started.2.1⟩, SourceDomains.initial names occ child x part⟩

/-- Transfer the value already established on the completion edge.
The same equality preserves absence and the identity at an untouched key. -/
theorem returned (lookup : ∀ p : CellPart,
    n.store.get? (p.copy (z, 0)) = m.store.get? (p.copy (z, 0)))
    (prior : LegalAt x z m.store) :
    LegalAt x z n.store ∧ (m.store.get? (x.copy (z, 0)) = x.family.initialCopy →
      n.store.get? (x.copy (z, 0)) = x.family.initialCopy) := by
  unfold LegalAt at prior ⊢
  rw [lookup x]
  exact ⟨prior, id⟩

/-- A single turn may contain many puts. Each has its own typed value.
No write at this key means that its previous lookup is preserved. -/
theorem advance (old : LegalAt x z m.store)
    (exactPart : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps (x.copy (z, 0)) = true →
        a.place = x.copy (z, 0) ∧ a.kind ≠ .consume)
    (ed : Edits (fun p w => WrittenAt (stepEvents m n) p w ∧
      (p = x.copy (z, 0) → ∃ v, w = some (.owned v) ∧ sourceDomain x v))
      (x.copy (z, 0)).root m.store n.store) :
    LegalAt x z n.store ∧ (¬ Written (stepEvents m n) (x.copy (z, 0)) →
      n.store.get? (x.copy (z, 0)) = m.store.get? (x.copy (z, 0))) := by
  constructor
  · have result := CellWriteValues.kept (q := x.copy (z, 0)) (T := sourceDomain x) ed (by
      rintro p w ⟨⟨e, mem, a, kind, write, rfl, _⟩, value⟩ hit
      have eq := (exactPart e mem a kind write hit).1
      exact ⟨eq, value eq⟩)
    unfold LegalAt at old ⊢
    rcases result with same | ⟨v, got, typed⟩
    · rwa [same]
    rw [got]
    refine ⟨?_, .inr ⟨v, rfl, typed⟩⟩
    cases x.family with
    | mark => exact True.intro
    | op => exact typed
  · intro quiet
    apply Classical.byContradiction
    intro changed
    obtain ⟨_, _, ⟨⟨e, mem, a, kind, write, rfl, _⟩, _⟩, hit⟩ :=
      ed.changes (q := x.copy (z, 0)) rfl changed
    exact quiet ⟨e, mem, a, kind, write, hit⟩

private theorem holds {F : Family} {T : Owned → Prop} {w : Option Held}
    (legal : Segments.Legal T F w) : F.Holds T w := by
  cases F with
  | mark => exact True.intro
  | op =>
    rcases w with _ | ⟨_ | _ | _⟩ <;> exact legal.1

/-- The interval proof only needs an owned value for each root edit.
Keep the stronger predicate until the consumer asks for this projection. -/
theorem ownedEdits {q : Place} {T : Owned → Prop}
    (ed : Edits (fun p w => WrittenAt (stepEvents m n) p w ∧
      (p = q → ∃ v, w = some (.owned v) ∧ T v)) q.root m.store n.store) :
    Edits (fun p w => WrittenAt (stepEvents m n) p w ∧
      (p = q → ∃ v, w = some (.owned v))) q.root m.store n.store := by
  apply ed.mono
  rintro p w ⟨seen, value⟩
  refine ⟨seen, fun eq => ?_⟩
  obtain ⟨v, hw, _⟩ := value eq
  exact ⟨v, hw⟩

/-- Use the launch row for the operation law and the store immediately
before this turn for the first operand. -/
theorem transfer {y : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fs : List (Frame SourcePt)} {final : Store} {events : List RowEvent}
    {ctl : Control SourcePt}
    (occ : b.Occurs c env last) (part : x.In b.cells)
    (path : Reaches c env b.start m) (old : LegalAt x z m.store)
    (mark : ∀ v, x.family = .mark v → ∃ ty, CellTy.Values ty v)
    (step : stepBy c env m y = some n) (look : m.strand? y = some st)
    (idle : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: fs)
    (run : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok final events ctl)
    (ctlStep : Transfers ctl)
    (source : CellWriteValues.Classifies st.reach (Code.rowAt c f.point f.act)
      m.store (x.copy (z, 0)) x.family (sourceDomain x)) :
    (∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps (x.copy (z, 0)) = true →
        a.place = x.copy (z, 0) ∧ a.kind ≠ .consume) ∧
    Edits (fun p w => WrittenAt (stepEvents m n) p w ∧
      (p = x.copy (z, 0) → ∃ v, w = some (.owned v) ∧ sourceDomain x v))
      (x.copy (z, 0)).root m.store n.store ∧
    LegalAt x z n.store ∧ (¬ Written (stepEvents m n) (x.copy (z, 0)) →
      n.store.get? (x.copy (z, 0)) = m.store.get? (x.copy (z, 0))) := by
  obtain ⟨_, row⟩ := occ.2.2.2.2.2.1
  have law := SourceDomains.lawful (c := c) row part
  have typed : ∀ v, x.family = .mark v → sourceDomain x v := by
    intro v fam
    obtain ⟨ty, hv⟩ := mark v fam
    rwa [sourceDomain_mark fam hv]
  have reach := (occ.1.tail (s := .strand b.starter.id) occ.2.2.2.2.2.2.2.1).trans path
  obtain ⟨access, edits⟩ := CellWriteValues.repeatedStep reach step look idle mode frames
    run ctlStep law typed (holds old) source
  exact ⟨access, edits, advance old access edits⟩

/-- Invert the first matching redirect. A direct read of a completed
copy cannot be a write. A whole original destination admits no suffix. -/
theorem original {y : StrandId} {a : Access} (origin : CopyOrigin m z y a)
    (write : a.writes = true) (cover : x.cell.covers (m.standsFor a.place) = true)
    (classify : ∀ actor, m.strand? y = some actor →
      ∀ p : Place, ∀ cl dest, p.outsideCopies = true → a.place = p.redirectBy actor.redirect →
      actor.redirect.find? (fun entry => entry.1.covers p) = some (cl, dest) →
      m.standsFor a.place = p → x.cell.covers p = true → p.path = [] ∧ a.kind = .write) :
    m.standsFor a.place = x.cell ∧ a.kind ≠ .consume := by
  obtain ⟨actor, found, redirected | direct⟩ := origin
  · obtain ⟨p, cl, dest, outside, place, first, _, eq⟩ := redirected
    rw [eq] at cover ⊢
    obtain ⟨whole, kind⟩ := classify actor found p cl dest outside place first eq cover
    refine ⟨covers_antisymm ?_ cover, by rw [kind]; nofun⟩
    exact ov_covers_iff.mpr ⟨(ov_covers_iff.mp cover).1.symm, by rw [whole]; simp⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩ := direct
    rw [eq] at write
    cases write

/-- Supply the reducer with actual inputs, even when a mark is absent.
No future reduction step is needed. -/
theorem inputs {s : Store} {r : StrandReach} {ids : List StrandId}
    (law : x.family.Lawful (sourceDomain x))
    (mark : ∀ v, x.family = .mark v → sourceDomain x v)
    (target : x.family.Holds (sourceDomain x) (s.get? (x.cell.redirectBy r.redirect)))
    (copies : ∀ y ∈ ids, LegalAt x y s) :
    CellWriteValues.Inputs sourceDomain r (ids.map fun y => (y, 0)) s x := by
  unfold CellWriteValues.Inputs
  cases fam : x.family with
  | mark v => exact mark v fam
  | op e op =>
    rw [fam] at law target
    refine ⟨law, ?_, ?_⟩
    · intro v get
      rw [get] at target
      exact target
    · intro act mem v get
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
      have start := (copies y hy).1
      rw [fam, get] at start
      exact start

/-- Each child can finish on a different edge. Transfer the type from
that edge to the waiting store before collecting the reducer's inputs. -/
theorem waitingInputs {r : StrandReach} {ids : List StrandId}
    (occ : b.Occurs c env last) (part : x.In b.cells)
    (mark : ∀ v, x.family = .mark v → sourceDomain x v)
    (target : x.family.Holds (sourceDomain x) (n.store.get? (x.cell.redirectBy r.redirect)))
    (done : ∀ y ∈ ids, ∃ finish : Machine SourcePt, LegalAt x y finish.store ∧
      ∀ p : CellPart, n.store.get? (p.copy (y, 0)) = finish.store.get? (p.copy (y, 0))) :
    CellWriteValues.Inputs sourceDomain r (ids.map fun y => (y, 0)) n.store x := by
  obtain ⟨_, row⟩ := occ.2.2.2.2.2.1
  apply inputs (ids := ids) (SourceDomains.lawful (c := c) row part) mark target
  intro y mem
  obtain ⟨finish, prior, lookup⟩ := done y mem
  exact (returned (m := finish) (n := n) (z := y) lookup prior).1

#print axioms initial
#print axioms ownedEdits
#print axioms waitingInputs
#print axioms returned
#print axioms advance
#print axioms transfer
#print axioms original
#print axioms inputs

end Kernel.SourceCopyValues
