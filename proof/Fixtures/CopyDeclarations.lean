import Fixtures.MemberProbe.Programs
import Fixtures.EntryStartTesting
import Whitefoot.CallProof.CopyReadings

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
  { actual with
    primitive := fun _ => false
    handle := fun _ => false
    elem := fun t => if t = slotTy then some Ty.u64 else none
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
  fun h => (show (atCopy vacant).placeExists (part [0,0]) ≠ true by decide +kernel) h.1
example : ¬ CopySelection table (atCopy storage) (part [Layout.slots,1]) (some slotTy) (some Ty.u64) :=
  fun h => (show (atCopy storage).placeExists (part [Layout.slots,1]) ≠ true by decide +kernel) h.1
example : CopySelection table (atCopy vacant) (part [0]) (some recordTy) (some slotTy) :=
  ⟨by decide +kernel, recordTy, slotTy, rfl, rfl, .inr ⟨vacant, by decide +kernel, .inl (by decide +kernel)⟩⟩
example : ¬ CopySelection table (atCopy vacant) (part []) none none := by
  rintro ⟨_, _, _, eq, _⟩
  cases eq

-- A whole binding needs no path facts, and those facts do not say that its activation is live.
example : SelectionPath { acts := [], roots := [] } (part []) ∧
    Store.placeExists { acts := [], roots := [] } (part []) = false :=
  ⟨⟨fun i h => absurd h (Nat.not_lt_zero i), fun _ h => by simp [part] at h,
    fun h => (h rfl).elim⟩, by decide +kernel⟩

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


/-- Apply the copy branch at the inner launch before choosing any later write. -/
example {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {p j : Nat} {view : LaunchReading SourcePt Q T}
    {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {tc : TypeCells T} {typeOf : Q → Option T} {outside : T → Prop}
    {rootTy : Machine SourcePt → Root → Option T}
    {declared : Machine SourcePt → Root → T → Prop} {external : Machine SourcePt → Root → Prop}
    {listed : Machine SourcePt → Q → Place → Prop}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell}
    {pc : SourcePt} {y : StrandId} {k : MemberKey} {u : FootAccess Q} {key : Q}
    {original q : Place} {allow : Prop}
    (run : RunTo c env ms p) (rows : RowsStayLocalIn c env (ms p))
    (fit : LaunchesFitIn c J V den env (ms p)) (waits : WaitingRowsIn c V env (ms p))
    (permission : PermittedChoice J V env) (names : CopiesUnnamedIn c env (ms p))
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (inputs : CopyReadings c env ms p view rootTy declared typeOf listed)
    (L : MemberLaunch c env ms p j st g es cs pc y k) (free : ¬ Race (ms j).trace)
    (mem : u ∈ ((view.views g.point).member k.index).accesses)
    (own : u.own = false) (write : u.use.writes = true) (keyAt : u.place = some key)
    (selection : launchDenotes view (ms j) g k.index key original)
    (image : Physical.Image st.redirect allow original q)
    (copy : CopyRoot q.root) (path : q.path = original.path) :
    listed (ms j) key q ∧ ∃ ty, rootTy (ms j) q.root = some ty ∧ (∃ v, typeOf key = some v) ∧
      ((q.path = [] ∧ typeOf key = some ty) ∨ ∃ v, (ms j).store.root? q.root = some (.owned v)) := by
  obtain ⟨entry, _, ty, v, read, known, shape⟩ :=
    L.copyDeclaration run rows fit waits permission names live types inputs free mem own write keyAt
      selection image copy path
  refine ⟨entry, ty, read, ⟨v, known⟩, ?_⟩
  rcases shape with ⟨nil, rfl⟩ | ⟨value, held, _⟩
  · exact .inl ⟨nil, known⟩
  · exact .inr ⟨value, held⟩

end MemberProbe.CopyDeclarations

namespace MemberProbe.CopyDeclarations
open Kernel Kernel.CallProof
local instance : DecidableEq Ty := Ty.decEq

private theorem wrongSelection (value : Owned) (path : Path) (root expected : Ty)
    (ordinary : typeAtPath table root value path ≠ some expected)
    (word : expected ≠ table.word) :
    ¬ CopySelection table (atCopy value) (part path) (some root) (some expected) := by
  rintro ⟨_, ty, u, a, b, h⟩
  cases Option.some.inj a
  cases Option.some.inj b
  rcases h with ⟨nil, eq⟩ | ⟨v, held, typed⟩
  · change path = [] at nil
    subst path
    exact ordinary (congrArg some eq.symm)
  · have stored : (atCopy value).root? (part path).root = some (.owned value) := by
      simp [atCopy, part, Store.root?]
    rw [stored] at held
    cases held
    exact typed.elim ordinary (fun w => word w.1)

example : ¬ CopySelection table (atCopy vacant) (part []) (some slotTy) (some recordTy) :=
  wrongSelection vacant [] slotTy recordTy (by decide +kernel) (by decide +kernel)

-- The same physical field exists, but the selected variant has no declaration for it.
example : ¬ CopySelection table (atCopy (.agg false 1 (.vacant .nil))) (part [0])
    (some recordTy) (some slotTy) :=
  wrongSelection _ _ _ _ (by decide +kernel) (by decide +kernel)

-- The descriptor is present. Only its declared word type is wrong.
private def descriptor : Owned := .agg false 0 (.full (.int 64 false 0) .nil)
example : CopySelection table (atCopy descriptor) (part [0]) (some slotTy) (some table.word) :=
  ⟨by decide +kernel, slotTy, table.word, rfl, rfl, .inr ⟨descriptor, by decide +kernel,
    .inr ⟨rfl, [], 0, slotTy, rfl, by decide, rfl, by decide +kernel, rfl⟩⟩⟩
example : ¬ CopySelection table (atCopy descriptor) (part [0]) (some slotTy) (some recordTy) :=
  wrongSelection _ _ _ _ (by decide +kernel) (by decide +kernel)
example : ¬ CopySelection table (atCopy vacant) (part [0,0,0]) (some recordTy) (some slotTy) := by
  intro h
  exact (show (atCopy vacant).placeExists (part [0,0,0]) ≠ true by decide +kernel) h.1

end MemberProbe.CopyDeclarations

namespace MemberProbe.CopyDeclarations
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- Neither a missing type nor two identical declarations change the next index. -/
example {T : Type} (read : Root → Option T) (g : Frame SourcePt) (a b : SiteCell)
    (ty : T) (missing : read (cellHome g a) = none) (known : read (cellHome g b) = some ty) :
    cellLayout read g [a,b,b] = [none, some ty, some ty] := by
  simp [cellLayout, missing, known]

example {T : Type} {tc : TypeCells T} {root selected : Option T}
    {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {pc : SourcePt} {y : StrandId} {k : MemberKey} {d : Place}
    (L : MemberLaunch c env ms p j st g es cs pc y k)
    (miss : (newCopies cs (y,0)).find? (fun e => e.1.covers d) = none)
    (before : CopySelection tc (ms j).store (st.reached d) root selected)
    (updated : (ms j).store.get? (st.reached d) = some (u64V 3)) :
    ∃ child, (ms (j+1)).strand? y = some child ∧
      (ms (j+1)).store.get? (child.reached d) = some (u64V 3) ∧
      CopySelection tc (ms (j+1)).store (child.reached d) root selected := by
  obtain ⟨child, look, _, value, after⟩ := copyMissSelection L miss before
  exact ⟨child, look, value.trans updated, after⟩

end MemberProbe.CopyDeclarations
