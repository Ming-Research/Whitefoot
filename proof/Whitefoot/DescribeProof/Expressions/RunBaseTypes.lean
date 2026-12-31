module

public import Whitefoot.DescribeProof.Expressions.Borrows
public import Whitefoot.DescribeProof.Expressions.PlaceOffsets
public import Whitefoot.DescribeProof.Expressions.RowReach
public import Whitefoot.DescribeProof.RootTypes.Typed

/-!
# The run an operand is formed of, in the source and in the row

The source types the run a place goes on from, and its elements are those of the run's base
(`run_base_element`). The row reads the reference such a place starts at and goes on from what it
holds, so the operand's place is below that by the steps of both paths
(`operand_reached`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

/-! ## The elements of a run are those of its base -/

section Source

open RootTypes

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty} {B : String → Option σ.Ty}

/-- The base of a run that a typed borrow forms has the type its steps reach from its binding,
and what the borrow refers to has the elements of that type. -/
theorem run_base_element (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (w : WalkTypes prm sp src f q m rd rootTy B) {x : Tok}
    {above : List Tree} {s : Tree}
    (mem : (q, m.written (borrowOf (.node "place" (.node "pbase" [.leaf x] :: (above ++ [s]))))) ∈ typedExprs f)
    {run : RunBorrow} (forms : runBorrow? (.node "place" (.node "pbase" [.leaf x] :: (above ++ [s]))) = some run)
    {ty : σ.Ty} (type : rd.exprTy (borrowOf (.node "place" (.node "pbase" [.leaf x] :: (above ++ [s])))) = some ty)
    {held : Bool} {path : SPath} (below : Below above held path) {t u : σ.Ty}
    (start : startTy (B x.text) held = some t) (last : pathTy σ t path = some u) :
    ∃ target el, σ.referent ty = some target ∧ σ.element target = some el ∧ σ.element u = some el := by
  have base : run.base = .node "place" (.node "pbase" [.leaf x] :: above) := by
    rw [run_base forms]
    show Tree.node "place" ((Tree.node "pbase" [.leaf x] :: above) ++ [s]).dropLast = _
    rw [List.dropLast_concat]
  obtain ⟨_, baseMem, isRun, _⟩ := run_seen reads hf w.atoms
    (e := borrowOf (.node "place" (.node "pbase" [.leaf x] :: (above ++ [s])))) rfl forms mem
  obtain ⟨run', forms', base', _, _⟩ := run_written w.atoms rfl forms isRun
  rw [w.exprs] at type
  rw [written_borrow] at mem type
  obtain ⟨target, baseTy, refers, baseType, some_, alike⟩ := reads.types.runs f hf _ mem run' ty forms' type
  obtain ⟨el, elem⟩ := Option.isSome_iff_exists.1 some_
  refine ⟨target, el, refers, elem, ?_⟩
  have whole : m.written (placeExpr run.base) = placeExpr (m.written run.base) :=
    (written_expr (.node "atom" [run.base])).trans (congrArg atomExpr (written_single _))
  have known : rd.exprTy (placeExpr run.base) = some baseTy := by
    rw [w.exprs, whole, ← base']
    exact baseType
  have atom : AtomTyped rd B (.node "atom" [run.base]) := atom_typed reads laws hf map w (by
    rw [← written_expr]
    exact baseMem)
  have same : baseTy = u := by
    cases measure : rd.measure run.base with
    | none =>
      have reached := (atom.place run.base rfl measure).below x above held path t u (by rw [base]; rfl) below start last
      exact Option.some.inj (known.symm.trans reached)
    | some m' =>
      have int := atom.measured run.base rfl (by rw [measure]; rfl)
      have int : baseTy = σ.int 64 false := Option.some.inj (known.symm.trans int)
      rw [alike, int, laws.int_no_element] at elem
      cases elem
  rw [← same, ← alike]
  exact elem

end Source

namespace RowReach

open FormsProof

variable {σ : StateSetting} {Q : Type} {r : StrandReach} {prm : RowParams} {source : Source} {act : ActId}
  {names : List (String × String)} {rd : ActReads σ}

/-! ## The first read of an operand below a run -/

theorem ends_range (fuel : Nat) (base : Held) (s : Tree) (rest : List Tree) :
    Ends (P := Q) r (withRangeStep prm source act names fuel base s rest) :=
  ends_of_upTo placeMark_names fun k => (UpTo.operands.operands prm source act names fuel).2.2.2.2.1 base s rest k
    (fun h => .finish (placeMark h)) fun h => UpTo.here h

/-- A walk from what a reference holds ends the same way whatever comes after it. -/
theorem ends_referent (fuel : Nat) (rest : List Tree) (h : Held) :
    Ends (P := Q) r (afterReferent prm source act names fuel rest h) := by
  cases h with
  | owned w => exact Ends.outside "a referent step of a value that is no reference"
  | ref p ks => exact ends_steps fuel { place := p, keys := ks } rest
  | range b ps ks =>
    cases rest with
    | nil => exact Ends.outside "a range reference's referent read whole"
    | cons s more =>
      by_cases ranged : hasNode s.kids "range_tail" = true
      · have form : (afterReferent prm source act names fuel (s :: more) (.range b ps ks) :
            (KeyedPlace → Row Q) → Row Q) = withRangeStep prm source act names fuel (.range b ps ks) s more :=
          funext fun k => ite_eq_left ranged
        rw [form]
        exact ends_range fuel _ s more
      · have form : (afterReferent prm source act names fuel (s :: more) (.range b ps ks) :
            (KeyedPlace → Row Q) → Row Q) = withElement prm source act names fuel (.range b ps ks) (s :: more) :=
          funext fun k => ite_eq_right ranged
        rw [form]
        exact ends_element fuel _ (s :: more)

/-- A read gives what the store holds at the place, where the reach leads no place elsewhere. -/
theorem read_gives {p : Place} (direct : r.redirect = []) {s s' : Store} {es : List RowEvent} {h : Held}
    (walk : Walks (Q := Q) r s (fun k => .read p k) (.gives s' es h)) : s.get? p = some h := by
  have here : p.redirectBy r.redirect = p := by
    rw [direct]
    rfl
  cases hd : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined s r.holding with
  | false =>
    have other : Walks (Q := Q) r s (fun k => .read p k)
        (.stops "a read of a place that does not exist, holds no value or does not admit it") := fun k acc => by
      simp [execRow, hd]
    cases Walks.unique walk other
  | true =>
    cases hg : s.get? (p.redirectBy r.redirect) with
    | none =>
      have other : Walks (Q := Q) r s (fun k => .read p k)
          (.stops "a read of a place that does not exist, holds no value or does not admit it") := fun k acc => by
        simp [execRow, hd, hg]
      cases Walks.unique walk other
    | some g =>
      have other : Walks (Q := Q) r s (fun k => .read p k)
          (.gives s [.access { kind := .read, place := p.redirectBy r.redirect } none] g) := fun k acc => by
        simp [execRow, hd, hg]
      obtain ⟨_, _, same⟩ := WalkEnd.gives.inj (Walks.unique walk other)
      rw [here] at hg
      rw [hg, same]

/-- An operand that goes on from a binding's referent reads the binding and walks the other steps
from what it holds. -/
theorem operand_follows {o p : Tree} (atom : o.prod = "atom") (refers : referredPlace? o = some p)
    (single : runBorrow? p = none) (key : entriesBorrow? (prm.key source) p = none)
    (plain : ∀ b, o = .node "atom" [.node "borrow_expr" [b, p]] →
      measured? prm source p = none ∧ descriptorBorrow? (prm.storage source) p = none)
    {x t : Tok} {first : Tree} {rest : List Tree} (kids : p.kids = .node "pbase" [.leaf x] :: first :: rest)
    (word : first.kids = [.leaf t]) (some_ : rest ≠ []) {b : String} (scope : List.lookup x.text names = some b)
    {fuel : Nat} {s s' : Store} {es : List RowEvent} {h : Held}
    (walk : Walks (Q := Q) r s (withAtom prm source act names fuel o) (.gives s' es h)) :
    ∃ left, (withAtom prm source act names fuel o : (Held → Row Q) → Row Q) = fun k =>
      .read (Place.binding act b) fun h => afterReferent prm source act names left rest h fun q => k q.borrowed := by
  obtain ⟨ks, rfl⟩ := RootTypes.node_of atom (by decide)
  cases fuel with
  | zero => exact (no_stop (why := "an atom nested deeper than its tokens") walk fun k => by rw [withAtom]).elim
  | succ fuel =>
  unfold referredPlace? at refers
  split at refers
  · next b' t' shape =>
    have shape : ks = [.node "borrow_expr" [b', t']] := shape
    subst ks
    cases refers
    obtain ⟨measure, descriptor⟩ := plain b' rfl
    have form := fun k : Held → Row Q =>
      withAtom_borrow (act := act) (names := names) (fuel := fuel) (n := .node "atom" [.node "borrow_expr" [b', p]])
        rfl single key descriptor (fun e is => by rw [measure] at is; cases is) k
    cases fuel with
    | zero => exact (no_stop walk fun k => (form k).trans (withPlace_zero _ _)).elim
    | succ fuel =>
      cases fuel with
      | zero =>
        exact (no_stop walk fun k => (form k).trans ((withPlace_steps kids scope 0 _).trans (withSteps_zero _ _ _))).elim
      | succ fuel =>
        exact ⟨fuel, funext fun k =>
          (form k).trans ((withPlace_steps kids scope (fuel + 1) _).trans (withSteps_referent word fuel _ _ _))⟩
  · next base shape =>
    have shape : ks = [.node "place" [base]] := shape
    subst ks
    cases refers
    exact absurd (List.cons.inj (List.cons.inj kids).2).2.symm some_
  · cases refers

/-- The place of an operand that forms a run below a binding's referent is below what the
store holds at the binding, by the steps before the run and then those after it. -/
theorem operand_reached (keys : ∀ s, rd.key s = prm.key source s) {o p : Tree} (atom : o.prod = "atom")
    (refers : referredPlace? o = some p) (single : runBorrow? p = none)
    (key : entriesBorrow? (prm.key source) p = none)
    (plain : ∀ b, o = .node "atom" [.node "borrow_expr" [b, p]] →
      measured? prm source p = none ∧ descriptorBorrow? (prm.storage source) p = none)
    {x t : Tok} {first s lo hi : Tree} {mid rest : List Tree}
    (kids : p.kids = .node "pbase" [.leaf x] :: first :: (mid ++ s :: rest)) (word : first.kids = [.leaf t])
    (range : RunStep s lo hi) {b : String} (scope : List.lookup x.text names = some b) (direct : r.redirect = [])
    {fuel : Nat} {u u' : Store} {es : List RowEvent} {pl : Place} {ks : List Place}
    (walk : Walks (Q := Q) r u (withAtom prm source act names fuel o) (.gives u' es (.ref pl ks)))
    {name name' : String} {fuel₁ fuel₂ j j' : Nat} {as bs : List (Act σ)} {front back : SPath}
    (above : stepsActs rd name fuel₁ j mid = some (as, front))
    (after : stepsActs rd name' fuel₂ j' rest = some (bs, back)) :
    ∃ h, u.get? (Place.binding act b) = some h ∧ Reached h (front ++ back) pl := by
  obtain ⟨left, form⟩ := operand_follows atom refers single key plain kids word (by simp) scope walk
  rw [form] at walk
  have ends : ∀ h, Ends (P := Q) r fun k : Held → Row Q =>
      afterReferent prm source act names left (mid ++ s :: rest) h fun q => k q.borrowed := fun h =>
    Ends.andThen (V := fun (q : KeyedPlace) (k : Held → Row Q) => k q.borrowed)
      (ends_referent left (mid ++ s :: rest) h) fun q => Ends.gives q.borrowed
  obtain ⟨u₁, _, h, es₁, one, two⟩ := walk_parts (W := fun k => .read (Place.binding act b) k)
    (V := fun h (k : Held → Row Q) =>
      afterReferent prm source act names left (mid ++ s :: rest) h fun q => k q.borrowed) (Ends.read _) ends walk
  refine ⟨h, read_gives direct one, ?_⟩
  obtain ⟨u₂, _, q, es₂, three, four⟩ := walk_parts
    (W := (afterReferent prm source act names left (mid ++ s :: rest) h : (KeyedPlace → Row Q) → Row Q))
    (V := fun (q : KeyedPlace) (k : Held → Row Q) => k q.borrowed)
    (ends_referent left (mid ++ s :: rest) h) (fun q => Ends.gives q.borrowed) two
  have last : Walks (Q := Q) r u₂ (fun k : Held → Row Q => k q.borrowed) (.gives u₂ [] q.borrowed) := fun k acc => by
    rw [List.append_nil]
  obtain ⟨_, _, same⟩ := WalkEnd.gives.inj (Walks.unique four last)
  have place : pl = q.place := (Held.ref.inj same).1
  rw [place]
  exact referent_reach keys range above after three

end RowReach
end DescribeProof
end Kernel
