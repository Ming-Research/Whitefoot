module

public import Whitefoot.RegionReads

/-!
# The regions a call compares of a function's parameters

A caller compares, at the entry of the function it calls, the places the
function's row and its contract select from the arguments (`comparedApart`).
They are read from the function's declaration (`entryRegions`), as the regions
are that a state inside the function reads (`RegionsListed`). Two of them differ:
the entry also compares what a clause reads at the function's entry version
alone, and EFF-5 compares two entries of one parameter, each by the path the row
declares. `EntryListed` says of the entry's regions what `ParameterListed` says of
a state's, with the entry of the row each region is. It speaks of the program
alone. `EntryPositionsRead` says of one activation that the two readings give each
position of them one value.
-/

@[expose] public section


namespace Kernel
namespace RegionReads

variable {σ : StateSetting} {T K : Type}

/-- What a function's clauses read of the parameter `d`, without its row. -/
def clausesOf (d : FormalReads) : FormalReads := { d with reads := [], writes := [] }

/-- The regions a caller compares of the parameter `d`: one of each entry of the row, and
those of the contract, whichever version of the store a clause reads. -/
def entryRegions (σ : StateSetting) (d : FormalReads) (eval : Term → Option Int) : List ObservationPath :=
  d.rows.map (RowRegion.region eval) ++ (clausesOf d).regions σ eval true

/-- The regions a caller compares of the parameter `d` are the compared paths of `own` at
it, where `ty` is the state's type for what it refers to and `t` chapter 7's type of the
parameter.

- `rows`: each entry of the state's row is one of chapter 9's by the same declared path, a
  write where it is one, and its region goes the way of that path. A write's is the
  whole of it, or a measure's (`CountedRow`), as `ParameterListed.counted` says.
- `contracts`: each region of a clause goes the way of a compared path (`ReadGoes`). The length of a
  range is in no place, and a contract's read of it is not compared [REF-4].
- `selects`: each entry selects by what its tokens write at the types it is taken from.
- `ranges`: of a range itself a region reads the length, and selects elements by their
  ends alone. -/
structure EntryListed [TypeSys T] [ContractReads K] (σ : StateSetting) (tc : TypeCells T) (own : Boundary T K)
    (o : OverlapAt T) (d : FormalReads) (ty : σ.Ty) (t : T) : Prop where
  rows : ∀ eval val, CoversRead own o (positionTerms σ d) eval val → ∀ row ∈ d.rows,
    ∃ e ∈ own.row, e.root = d.parameter ∧ (row ∈ d.writes → (e.cat == .writes) = true) ∧
      writtenAs row e.steps = true ∧
      ∃ ts, o.resolve ⟨.refParam d.parameter, e.steps⟩ = some (.path ⟨.refParam d.parameter, ts⟩) ∧
        Goes σ tc d (fun x => eval (.name x)) val ty t (row.region eval) ts ∧
        (row ∈ d.writes → CountedRow σ tc d eval val ty t row ts)
  contracts : ∀ eval val, CoversRead own o (positionTerms σ d) eval val →
    ∀ r ∈ (clausesOf d).regions σ eval true,
      (d.mode.isSome = true ∧ ∃ m rest, r = .measure m :: rest) ∨
        ∃ w c ts, (w, c) ∈ comparedCovers own ∧ o.resolve c = some (.path ⟨.refParam d.parameter, ts⟩) ∧
          ReadGoes σ tc d (fun x => eval (.name x)) val ty t r ts
  selects : ∀ row ∈ d.rows, row.Selects σ ty
  ranges : d.mode.isSome = true → ∀ eval, ∀ r ∈ entryRegions σ d eval,
    (∀ m rest, r = .measure m :: rest → (m == "len") = true) ∧
      ∀ g rest, r = .group g :: rest → ∃ lo hi, g = .interval lo hi

/-- `EntryListed` of each reference parameter of each function that has a body, at the
node the function begins in: `entries` gives the point and the signature of each. The
parameter's type is the one its body of chapter 7 gives it. A row that goes on after a
selection of many elements is left out, as `RegionsListed` leaves it out. Item #2170 owes
it, with `RegionsListed`. -/
def EntryRegionsListed [TypeSys T] [ContractReads K] (σ : StateSetting) (tc : TypeCells T)
    (entries : List (SourcePt × EntrySig σ)) (nodeOf : SourcePt → Option (Nat × Nat)) (bodies : OwnProgram T)
    (prog : Prog T K) (states : String → Nat → OverlapAt T) (vm : ViewMap) : Prop :=
  ∀ p sig, (p, sig) ∈ entries → ∀ fn j, nodeOf p = some (fn, j) → ∀ body f b n o, bodies[fn]? = some body →
    viewAt prog states vm fn j = some (f, b, n, o) →
      ∀ x ty rty, (x, ty, true) ∈ sig.params → σ.referent ty = some rty → SelectionsEnd (formalReads σ sig x) = true →
        ∃ t, (x, t, BindMode.ref) ∈ body.params ∧ EntryListed σ tc f.boundary o (formalReads σ sig x) rty t

/-- The value of each term a clause of the parameter `d` names a position by, as a caller
compares the arguments `params` in the store `s` the activation begins in
(`comparedApart`). -/
abbrev entryIndex (σ : StateSetting) (sig : EntrySig σ) (s : Store) (params : List (RootEntry σ.toRelSetting))
    (d : FormalReads) : Term → Option Int :=
  frozenIndex (entryRoots σ sig) s (params.map fun e => (entryVerName e.name, some e.held)) d

/-- The positions of the regions a caller compares, at an activation that was given
`params` and begins in the store `s`. The entry reads each parameter's argument itself,
where `ParametersReach.positions` speaks of what a run's states read of it later.

- `positions`: each has the value of the symbol chapter 9's path has there, where it has
  a value (`PositionsRead`). A requirement may name one by a term, as `i + 1`.
- `counted`: each position of a row is a natural number.
- `known`: no clause names a position by a name that has no value. -/
structure EntryPositionsRead [TypeSys T] [ContractReads K] (σ : StateSetting) (own : Boundary T K) (o : OverlapAt T)
    (val : Valuation) (sig : EntrySig σ) (params : List (RootEntry σ.toRelSetting)) (s : Store) : Prop where
  positions : ∀ r d, (r, d) ∈ (entryRoots σ sig).known →
    CoversRead own o (positionTerms σ d) (entryIndex σ sig s params d) val
  counted : ∀ r d, (r, d) ∈ (entryRoots σ sig).known → ∀ row ∈ d.rows, ∀ n ∈ row.positions,
    ∃ k : Nat, entryIndex σ sig s params d (.name n) = some (k : Int)
  known : ∀ r d, (r, d) ∈ (entryRoots σ sig).known →
    ∀ region ∈ (clausesOf d).regions σ (entryIndex σ sig s params d) true, ObservationStep.missing ∉ region

end RegionReads
end Kernel
