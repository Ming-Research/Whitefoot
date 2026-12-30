import Fixtures.EntryStartTesting
import Whitefoot.CallProof.CopyDeclarations

namespace MemberProbe.CopyDeclarations
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- A first hit must identify the actual numbered cell, even after inheritance. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p t : Nat} {z : Strand SourcePt} {d dst : Place} {cell : CellPlaces}
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p))
    (le : t ≤ p) (look : (ms t).strand? z.id = some z)
    (hit : z.redirect.find? (fun e => e.1.covers d) = some (cell, dst))
    (names : CopiesUnnamedIn c env (ms p)) :
    ∃ i st g es cs q y k n cl, i < t ∧ MemberLaunch c env ms p i st g es cs q y k ∧
      cs[n]? = some cl ∧ cell = cl.places ∧ dst = copyPlace (y,0) n ∧
      (ms (i+1)).store.root? dst.root = cl.family.initialCopy := by
  exact numberedOrigin run steps le look hit names

open OwnFixture.EntryStartTesting
local instance : DecidableEq Ty := Ty.decEq

private def act : ActId := ([1], 0)
private def binding := Place.binding ([], 0) "total"
private def mark : Cell := { cell := binding, family := .mark (.int 64 false 1) }
private def first := (newCopies [mark, mark] act).find? (fun e => e.1.covers binding)

example : first.map Prod.snd = some (copyPlace act 0) := by decide +kernel
example : first.map Prod.snd ≠ some (copyPlace act 1) := by decide +kernel
example : first.map Prod.snd ≠ some (copyPlace ([2],0) 0) := by decide +kernel

private def slotTy := Ty.prelude "Slots" [.u64]
private def recordTy := Ty.prelude "Option" [.u64]
private def table : TypeCells Ty :=
  { actual with primitive := fun _ => false, handle := fun _ => false,
    elem := fun t => if t = slotTy then some Ty.u64 else none,
    variants := fun _ => [[slotTy], []] }
private def vacant : Owned := .agg false 0 (.vacant .nil)
private def storage : Owned :=
  .agg false 0 (.vacant (.vacant (.vacant (.full (.agg false 0 (.vacant .nil)) .nil))))
private def atCopy (v : Owned) : Store :=
  { acts := [act], roots := [((copyPlace act 0).root, .owned v)] }
private def part (path : Path) : Place := ⟨(copyPlace act 0).root, path⟩

example : DescriptorWordAt table recordTy vacant [0,0] :=
  ⟨[0], 0, slotTy, rfl, by decide, by decide +kernel, by decide +kernel, rfl⟩
example : typeAtPath table slotTy storage [Layout.slots,1] = some Ty.u64 := by decide +kernel

example : ¬ CopySelection table (atCopy vacant) (part [0,0]) (some recordTy) (some table.word) :=
  fun h => Bool.false_ne_true (by simpa only [show (atCopy vacant).placeExists (part [0,0]) = false
    from by decide +kernel] using h.1)
example : ¬ CopySelection table (atCopy storage) (part [Layout.slots,1]) (some slotTy) (some Ty.u64) :=
  fun h => Bool.false_ne_true (by simpa only [show (atCopy storage).placeExists (part [Layout.slots,1]) = false
    from by decide +kernel] using h.1)
example : CopySelection table (atCopy vacant) (part [0]) (some recordTy) (some slotTy) :=
  ⟨by decide +kernel, recordTy, slotTy, rfl, rfl, .inr ⟨vacant, by decide +kernel, .inl (by decide +kernel)⟩⟩
example : ¬ CopySelection table (atCopy vacant) (part []) none none := by
  rintro ⟨_, _, _, eq, _⟩
  cases eq

/-- Only the endpoints have to identify a live activation. There is no
requirement that the store still hold the identity element. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p i j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {pc : SourcePt} {y : StrandId} {k : MemberKey}
    {rootTy : Machine SourcePt → Root → Option Ty}
    {declared : Machine SourcePt → Root → Ty → Prop}
    (run : RunTo c env ms p) (live : LiveRootTypes c env rootTy declared)
    (L : MemberLaunch c env ms p i st g es cs pc y k)
    (ij : i < j) (jp : j ≤ p) (present : (y,0) ∈ (ms j).store.acts)
    (born : declared (ms (i+1)) (copyPlace (y,0) 0).root Ty.u64) :
    rootTy (ms j) (copyPlace (y,0) 0).root = some Ty.u64 :=
  L.keepBindingType run live ij jp present born

example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p t : Nat} {z : Strand SourcePt} {original physical : Place} {allow : Prop}
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p))
    (le : t ≤ p) (look : (ms t).strand? z.id = some z)
    (image : Physical.Image z.redirect allow original physical)
    (copy : CopyRoot physical.root) (path : physical.path = original.path)
    (names : CopiesUnnamedIn c env (ms p)) :
    ∃ i st g es cs q y k n cl, i < t ∧ MemberLaunch c env ms p i st g es cs q y k ∧
      cs[n]? = some cl ∧ original.root = cl.cell.root ∧
      physical.root = (copyPlace (y,0) n).root ∧
      z.redirect.find? (fun e => e.1.covers original) = some (cl.places, copyPlace (y,0) n) :=
  physicalCopyOrigin run steps le look image copy path names

example {Q : Type} {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (rows : RowsStayLocalIn c env m) (running : m.ended = none)
    (fit : LaunchesFitIn c J V den env m) (waits : WaitingRowsIn c V env m)
    (permission : PermittedChoice J V env) :
    Lineage.Preserves c env m :=
  copyLineage rows running fit waits permission

end MemberProbe.CopyDeclarations
