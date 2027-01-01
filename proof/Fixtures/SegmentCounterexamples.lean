import Whitefoot.TypeProof.Segments

/-!
# Segment readback as part L3 first wrote it, and the construction now

`SegmentReadback` as part L3 first wrote it (`ReadsBackFirst`) asked one
constructed value to store the element total as its `len` word (part 0, as
`firstLen` reads it) and to show the segment count in that same word through
the store (`descriptor`, whose `len` is `wordAt` part 0). For the lengths `[0]`
the total is 0 and the count is 1, so no construction met both, whatever
reader it supplied (`segmentReadback_first_false`). The statement in
`Whitefoot/TypeProof/Storage.lean` reads the element total from the `cap`
word (`storedTotal`), and `Whitefoot/TypeProof/Segments.lean` proves it.

The guards run the construction of `Segments.lean` for the lengths
`[2, 0, 3]`: the run's `len` reads the segment count 3, `all` the element
total 5 and segment 1 its 0 elements, segment 3 none; the value fits its type,
and the derived release walks each of its 5 elements.
-/

namespace Kernel

/-- The `len` word, part 0, which the first form read as the element total. -/
private def firstLen : Owned → Option Nat
  | .agg _ _ (.full (.int _ _ n) _) => some n.toNat
  | _ => none

/-- `L3.ReadsBack` as part L3 first wrote it, the element total read by
`firstLen`. -/
private def ReadsBackFirst (op : L3.SegmentOps) : Prop :=
  ∀ (ns : List Nat) (fill : Owned), ns.sum ≤ u64Max → ns.length ≤ u64Max →
    let v := op.make ns fill
    op.lengths v = some ns ∧ op.lengths (L3.segmentMetadata v) = some ns ∧
    firstLen v = some ns.sum ∧
    L3.segmentRun.view v = some ⟨(segmentsOf ns fill).flatten, ns.sum, 0⟩ ∧
    (∀ i n, ns[i]? = some n →
      L3.checkedExtent op.lengths v i = some ((ns.take i).sum, (ns.take i).sum + n)) ∧
    (∀ i, ns.length ≤ i → L3.checkedExtent op.lengths v i = none) ∧
    ∀ inv elem,
      let tc := L3.actualCells inv op.lengths
      let t := Ty.prelude "Segments" [elem]
      tc.segmented t = true ∧ windowShaped tc t v = true ∧
      ∀ (st : Store) q, st.get? q = some (.owned v) →
        descriptor st q = some (ns.length, 0, ns.sum) ∧
        ∀ val : Valuation,
          selStep tc val st (.one q) (.segAll t) =
            some (.elems q.run (slotPlaces (tc.subscript t) q 0 ns.sum (offsets 0 ns.sum))) ∧
          (∀ i n, ns[val i]? = some n →
            let a := (ns.take (val i)).sum
            selStep tc val st (.one q) (.segment t i) =
              some (.elems (q.run.advance a) (slotPlaces (tc.subscript t) q 0 ns.sum (offsets a (a + n))))) ∧
          ∀ act b, concretize tc val st act b = some (.one q) →
            lenOf tc val st act b = some ns.length ∧
            lenOf tc val st act (b.extend [.segAll t]) = some ns.sum ∧
            ∀ i n, ns[val i]? = some n →
              lenOf tc val st act (b.extend [.segment t i]) = some n

/-- The `len` a descriptor gives is the word `wordAt` reads. -/
private theorem descriptor_len {st : Store} {q : Place} {n h c : Nat}
    (hd : descriptor st q = some (n, h, c)) : wordAt st q Layout.len = some n := by
  unfold descriptor at hd
  split at hd
  · simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, -, -⟩ := hd
    assumption
  · cases hd

/-- Through a store holding `v` at a root, the `len` word is `firstLen v`,
where the first form reads one. -/
private theorem wordAt_len_eq (r : Root) (v : Owned) (stored : (firstLen v).isSome = true) :
    wordAt { roots := [(r, .owned v)] } ⟨r, []⟩ Layout.len = firstLen v := by
  rcases v with _ | _ | _ | _ | ⟨_, _, _ | _ | ⟨w, _⟩⟩ | _
  all_goals try cases w
  all_goals first
    | (simp [firstLen] at stored; done)
    | simp [wordAt, firstLen, Store.get?, Store.root?, Place.below, Owned.at?, Parts.get?, Layout.len]

/-- No segment construction reads back as the first form stated. -/
theorem segmentReadback_first_false : ¬ ∃ op, ReadsBackFirst op := by
  rintro ⟨op, h⟩
  have h1 := h [0] .unit (by unfold u64Max; decide) (by unfold u64Max; decide)
  dsimp only at h1
  obtain ⟨-, -, hstored, -, -, -, hcells⟩ := h1
  obtain ⟨-, -, hst⟩ := hcells ⟨[]⟩ .unit
  have hd := (hst { roots := [(.constant "s", .owned (op.make [0] .unit))] } ⟨.constant "s", []⟩
    (by simp [Store.get?, Store.root?])).1
  have hlen := descriptor_len hd
  rw [wordAt_len_eq _ _ (by rw [hstored]; rfl), hstored] at hlen
  simp at hlen

/-! ## The construction for the lengths `[2, 0, 3]` -/

private def run203 : Owned := L3.segmentsMake [2, 0, 3] (.int 64 false 9)

private def store203 : Store := { roots := [(.constant "s", .owned run203)] }

private def base203 : RPlace Ty := ⟨.constant "s", []⟩

private def cells203 : TypeCells Ty := L3.actualCells ⟨[]⟩ L3.segmentsLengths

private def segs : Ty := Ty.prelude "Segments" [Ty.u64]

private def act0 : ActId := ([], 0)

-- The run's `len` is its segment count.
#guard lenOf cells203 (fun _ => 1) store203 act0 base203 == some 3
-- `all` selects the element total.
#guard lenOf cells203 (fun _ => 1) store203 act0 (base203.extend [.segAll segs]) == some 5
-- Segment 1 is empty, segment 0 holds 2 elements, and there is no segment 3.
#guard lenOf cells203 (fun _ => 1) store203 act0 (base203.extend [.segment segs 0]) == some 0
#guard lenOf cells203 (fun _ => 0) store203 act0 (base203.extend [.segment segs 0]) == some 2
#guard lenOf cells203 (fun _ => 3) store203 act0 (base203.extend [.segment segs 0]) == none
-- The run fits its type.
#guard fitsTy cells203 segs run203
-- The derived release walks each of the 5 handles a run of handles holds.
#guard (releaseWalk cells203 (Ty.prelude "Segments" [Ty.prelude "Shared" [Ty.u64]])
  (L3.segmentsMake [2, 0, 3] (.handle ([], 7)))).length == 5

end Kernel
