import Whitefoot.DescribeProof.Forms.ArgumentPrefix
import Whitefoot.DescribeProof.Expressions.ReadingRoots
import Whitefoot.OwnProofs.PlaceReads
import Whitefoot.RelProofs

/-!
# The target at the cut after a direct borrow (#2122)

Use the store of the cut, including the holes left by an update or
an earlier argument. The place reached by a reference need not hold
a complete value. The walk uses the same bounds for fields, slots and
map entries as a read, but has no final read.
-/

namespace Kernel.FormsProof

open PlaceReads DescribeProof

variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {act : ActId}
  {val : Valuation} {entry t : Store} {rt : Root → Option Ty}
  {refs : List (String × Option Sel)} {target : Place}

/-- The source side of one completed borrow. The fresh selection must
be the place the argument gave, at the parameter type. The starting
point of its path must be sound off the places taken so far. -/
structure BorrowRoute (c : Ctx Ty) (val : Valuation) (entry t : Store) (rt : Root → Option Ty)
    (act : ActId) (refs : List (String × Option Sel)) (target : Place)
    (p : RPlace Ty) (want : Ty) (gone : List Place) : Prop where
  fresh : RowEdit.fresh c val entry t rt act refs p = some (.one target)
  typed : sourcePlaced c.tc t rt c.body p want (.one target) = true
  root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x
  parts : namesPart p = false
  ground : Ground c t rt act refs gone target p
  beside : ∀ g ∈ gone, g.covers target = false

theorem BorrowRoute.exists_at {p : RPlace Ty} {want : Ty} {gone : List Place}
    (route : BorrowRoute c val entry t rt act refs target p want gone)
    (law : LawfulCells c.tc)
    (roots : ∀ r, (t.root? r).isSome = true → t.rootExists r = true) :
    t.placeExists target = true := by
  cases len : RowEdit.lengthPlace c.tc t rt target with
  | true =>
    obtain ⟨_, _, _, _, _, _, value⟩ := lengthPlace_iff.mp len
    exact (rel_placeExists_of_get roots value).1
  | false =>
    have placed : RowFormedStep.PlaceAt c.tc t rt want target :=
      selectionPlaced_one.mp (placed_of_source route.typed)
    have fresh := route.fresh
    have plain := RowOperands.fresh_noDeref fresh
    unfold RowEdit.fresh at fresh
    rw [RowOperands.resolve_split] at fresh
    cases first : RowOperands.startSel c (formationStore entry t act p.root) act refs p with
    | none =>
      rw [first, FormedFit.fold_none] at fresh
      cases fresh
    | some z =>
      rw [first] at fresh
      have goods := (start_good (entry := entry) route.ground (fun through => by
        rwa [written_none through] at plain) route.root first).2
      have no : ∀ u w, StepR.part u w ∉ (writtenSteps c p).2 := by
        intro u w bad
        have hit : namesPart p = true := List.any_eq_true.mpr ⟨_, written_sub bad, rfl⟩
        rw [route.parts] at hit
        cases hit
      have way := walk_way (val := val) law route.beside (writtenSteps c p).2 no (fun d hd above => goods d hd above len)
        fresh (RowFormedStep.PlaceAt.rooted placed) target (List.mem_singleton_self target)
      rcases way with way | impossible
      · rcases way (ov_covers_refl target) with good | ⟨_, _, _, _, over, ne, low⟩
        · exact (FormedFit.good_at good placed).1
        · exact (ne (covers_antisymm over low)).elim
      · rw [len] at impossible
        cases impossible

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {prm : RowParams} {source : Source} {names : List (String × String)} {fuel : Nat}
  {args : List (String × Tree)} {k : List (String × Held) → Row SourcePt}
  {u : Store} {acc : List RowEvent}

/-- The remaining ownership obligation is indexed by an argument cut
and the continuation, even when two cuts have identical records.
Use the argument list of the event and its parameter types (the tail
of the types for an update). The root evidence comes from the actual
row after this argument. -/
theorem prefix_borrows_of_routes
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withArgs prm source f.act names fuel args k) u acc)
    (law : LawfulCells c.tc)
    (rootTy : Store → Root → Option Ty) (operands : List (Arg Ty)) (types : List Ty)
    (routes : ∀ {a rest fin before evs},
      ArgumentCut strand.reach prm source f.act names fuel args k u acc (a :: rest) fin before evs →
      borrowedOutright (atomExpr a.2) ≠ none → ∀ {after more p keys},
      Walks (Q := SourcePt) strand.reach before (withAtom prm source f.act names fuel a.2)
        (.gives after more (.ref p keys)) →
      ∃ written want gone,
        operands[args.length - (a :: rest).length]? = some (.ref written) ∧
        types[args.length - (a :: rest).length]? = some want ∧
        BorrowRoute c val m.store after (rootTy after) f.act (boundSoFar f.act (evs ++ more))
          p written want gone) :
    PrefixBorrows strand.reach prm source f.act names fuel args k u acc := by
  intro a rest fin before evs cut direct after more p keys walk
  obtain ⟨written, want, gone, _, _, route⟩ := routes cut direct walk
  have actual := (ArgumentCut.next cut walk).prefix path
  exact route.exists_at law (prefix_roots_exist h free reach ready found actual)

end Kernel.FormsProof
