import Whitefoot.RowActsStatements.HostReferences
import Fixtures.MapMeasures
import Fixtures.OwnershipHostCornersTesting
import Whitefoot.DescribeProof.PassedHost
import Whitefoot.DescribeStatements.SuppliedOperands

/-!
# A host call that passes references and moves a binding (#2136)

Each shape passes a host function references and moves one binding, an owner of
its own: in the call, or as the target of an in-place update. `host_spares`
says that what the row leaves empty ends none of the references. Here the
shapes run, so the statement speaks of calls that are made. The same shape
that moves the binding a reference lies in is what the checks have to refuse:
a place selected, the base of a slice without elements, and the key set that
selected the entries [PRE-1, EFF-5]. The reference for the accepted shapes is
the program with the host function replaced by an ordinary one of the same
signature [HOST-3].
-/

namespace HostCallSpares

open Kernel OwnFixture OwnCounter OwnHost OwnHostCorners

/-! ## The shapes, by the binding they move -/

/-- `keep(&out, &a, move m)`, or with the moved argument first. The host
writes `out` and reads `a`. -/
def places (first waits : Bool) (m : String) : Lowered :=
  let refs : List (Arg T) := [.ref (B "out"), .ref (B "a")]
  let old : List (Arg T) := [.own (mv (B m))]
  let refParams : List (String × T × BindMode) := [("into", "u64", .ref), ("beside", "Box<u64>", .ref)]
  let oldParams : List (String × T × BindMode) := [("old", "Box<u64>", .own)]
  { prog := [
      { results := ["Status"],
        locals := [("out", "u64", .own), ("a", "Box<u64>", .own), ("b", "Box<u64>", .own), ("got", "u64", .own)],
        nodes := [
          nd [.init "out" (.leaf (lit (u 0))), .init "a" (.leaf (lit (boxed (u 1)))),
            .init "b" (.leaf (lit (boxed (u 2))))] [1],
          nd [.call 1 (if first then old ++ refs else refs ++ old) [B "out"] ["got"] false] [2],
          nd [.scopeExit [["out", "a", "b", "got"]]] [3],
          nd [retStatus 0] []] },
      { params := if first then oldParams ++ refParams else refParams ++ oldParams,
        row := [rowWrites "into", rowReads "beside"], results := ["u64"], host := some ⟨"keep", waits⟩ }] }

/-- `keep(&a[2..2], move m)`, whose slice has no element. -/
def slices (waits : Bool) (m : String) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("a", "Slots<Box<u64>>", .own), ("b", "Slots<Box<u64>>", .own), ("got", "u64", .own)],
        nodes := [
          nd [.init "a" (.leaf (lit (full [boxed (u 1), boxed (u 2)]))),
            .init "b" (.leaf (lit (full [boxed (u 3)])))] [1],
          nd [.call 1 [.ref (at_ "a" [.range "Slots<Box<u64>>" 2 2]), .own (mv (B m))] [] ["got"] false] [2],
          nd [.scopeExit [["a", "b", "got"]]] [3],
          nd [retStatus 0] []] },
      { params := [("part", "Range<Box<u64>>", .ref), ("old", "Slots<Box<u64>>", .own)], row := [rowReads "part"],
        results := ["u64"], host := some ⟨"keep", waits⟩ }],
    facts := [(0, .le 2 2), (0, .leLen 2 (B "a"))] }

/-- `picked = &table[keys]; n = keep(picked, move m)`. -/
def entries (waits : Bool) (m : String) : Lowered :=
  MapMeasures.mapMain MapMeasures.twoKeys
    [[MapMeasures.pick], [.call 1 [.ref (via "picked"), .own (mv (B m))] [] ["n"] false]]
    [{ params := [("es", "Entries<u8>", .ref), ("old", "KeySet", .own)], row := [rowReads "es"], results := ["u64"],
       host := some ⟨"keep", waits⟩ }]

/-- `set m = keep(move m, &a);` -/
def updated (waits : Bool) (m : String) : Lowered := { prog := [
  { results := ["Status"],
    locals := [("a", "Box<u64>", .own), ("b", "Box<u64>", .own)],
    nodes := [
      nd [.init "a" (.leaf (lit (boxed (u 1)))), .init "b" (.leaf (lit (boxed (u 2))))] [1],
      nd [.update (B m) 1 [.ref (B "a")] []] [2],
      nd [.scopeExit [["a", "b"]]] [3],
      nd [retStatus 0] []] },
  { params := [("old", "Box<u64>", .own), ("beside", "Box<u64>", .ref)], row := [rowReads "beside"],
    results := ["Box<u64>"], host := some ⟨"keep", waits⟩ }] }

/-- Each shape, the node of its call, the binding a reference lies in or
depends on, another of its type, and what the host gives. -/
def shapes : List (String × (String → Lowered) × Nat × String × String × Env) :=
  [true, false].flatMap fun w =>
    [(s!"places, waits {w}", places false w, 1, "a", "b", gives (u 3) [u 9]),
     (s!"places after the move, waits {w}", places true w, 1, "a", "b", gives (u 3) [u 9]),
     (s!"a slice without elements, waits {w}", slices w, 1, "a", "b", gives (u 3)),
     (s!"selected entries, waits {w}", entries w, 2, "keys", "other", gives (u 3)),
     (s!"an update, waits {w}", updated w, 1, "a", "b", gives (boxed (u 3)))]

/-! ## The calls are accepted and run, and those that move a reference's own binding are refused -/

#eval expectNone "host calls that move another binding" <| shapes.filterMap fun (n, L, _, _, other, env) =>
  match lacks (L other) env 0, lacks (asOrdinary (L other) (outcomeOf env)) env 0 with
  | [], [] => none
  | host, ordinary => some s!"{n}: {host}, as an ordinary call: {ordinary}"

-- The comparison of the arguments with each other (`programArgsApart`) refuses
-- a call that moves what a reference selects. The one of the key sets with what
-- the call consumes (`refArgsApart`) refuses a call that moves a key set.
#eval expectNone "host calls that move a reference's own binding" <| shapes.filterMap fun (n, L, _, own, _, _) =>
  let program := L own
  let found := (programArgsApart OwnFixture.cells program.pr program.prog,
    refArgsApart OwnFixture.cells program.pr program.prog)
  if found == (own == "keys", own != "keys") then none else some s!"{n}: {found}"

/-! ## What the row left empty ends no reference -/

/-- At the call at node `j`: whether the row left binding `x` empty, and
whether its consumption ends one of the references passed. -/
def ends (L : Lowered) (j : Nat) (x : String) : Option (Bool × Bool) := do
  let (_, f, .ok store _ ctl) ← stepAt L (0, j) | none
  let .host _ args _ _ _ _ := ctl | none
  let (c, _, node) ← nodeAt? cells L.prog L.pr 0 j
  let hs ← hostPassed c Sym.own store f.act (← node.evs.getLast?) args
  return ((store.root? (.binding f.act x)).isNone, hs.any (·.endedBy (.consume (Place.binding f.act x))))

-- The moved binding is empty and ends nothing. The binding a reference lies
-- in or depends on is filled, and its consumption would end the reference.
#eval expectNone "references at the host call" <| shapes.filterMap fun (n, L, j, own, other, _) =>
  let found := (ends (L other) j other, ends (L other) j own)
  if found == (some (true, false), some (false, true)) then none else some s!"{n}: {found}"

/-! ## Equal lists of written places need not identify the reference -/

-- Both empty slices contribute no places. An update adds its owned
-- first operand, which cannot supply the missing base.
example {σ : RelSetting} (ty : σ.Ty) (a b : Place) (old : Owned) (different : a ≠ b) :
    (Held.range a.run []).targets = (Held.range b.run []).targets ∧
    ¬ HostReferencesIn (σ := σ) [⟨"slice", a.root, .range a.run [], ty⟩]
      [.owned old, .range b.run []] := by
  refine ⟨rfl, fun h => ?_⟩
  have mem := h _ List.mem_cons_self rfl
  simp [Place.run, different] at mem

-- Even at the same place, empty ordinary and entry ranges have
-- different recorded kinds. Neither can stand in for the other.
open Kernel.DescribeProof in
example {σ : RelSetting} (ty : σ.Ty) (a : Place) :
    let ordinary := Held.range a.run []
    let entries := Held.range a.keyedBase []
    let ps : List (RootEntry σ) := [⟨"slice", a.root, ordinary, ty⟩, ⟨"entries", a.root, entries, ty⟩]
    ordinary.targets = entries.targets ∧ ordinary.base.map RunBase.keyed = some false ∧
      entries.base.map RunBase.keyed = some true ∧ HostReferencesAt ps [ordinary, entries] ∧
      ¬ HostReferencesAt ps [entries, ordinary] := by
  intro ordinary entries ps
  refine ⟨rfl, rfl, rfl, fun _ _ found _ => found, fun order => ?_⟩
  have same : entries = ordinary := Option.some.inj (order 0 ordinary rfl rfl)
  have bad : some true = some false := congrArg (fun v => v.base.map RunBase.keyed) same
  cases bad

-- Lookup must count the owned operand and keep the base even when
-- the two range operands have identical (empty) element lists.
open Kernel.DescribeProof.EntryArguments in
example {σ : StateSetting} (ty : σ.Ty) (a : Place) (old : Owned)
    {T K : Type} (b : Boundary T K) (t : T) (left right : CodePath) (different : left ≠ right) :
    let actual := { b with params := [⟨"old", .owned, t⟩, ⟨"slice", .rangeRef, t⟩, ⟨"entries", .rangeRef, t⟩] }
    let ps : List (RootEntry σ.toRelSetting) :=
      [⟨"old", a.root, .owned old, ty⟩, ⟨"slice", a.root, .range a.run [], ty⟩,
       ⟨"entries", a.root, .range a.keyedBase [], ty⟩]
    let args := [CallArg.byValue true none [] "old", .ref [left], .ref [right]]
    targetOf (σ := σ) ps "entries" = some (.elems a.keyedBase []) ∧
      actual.argument args "entries" = some (.ref [right]) ∧
      actual.argument args "entries" ≠ some (.ref [left]) := by
  intro actual ps args
  refine ⟨rfl, rfl, fun eq => ?_⟩
  change some (CallArg.ref [right]) = some (.ref [left]) at eq
  exact different (List.cons.inj (CallArg.ref.inj (Option.some.inj eq))).1.symm

-- The same entry selected using another key set gives the same write.
example {σ : RelSetting} (ty : σ.Ty) (table entry a b : Place) (different : a ≠ b) :
    (Held.range table.keyedBase [entry] [a]).targets = (Held.range table.keyedBase [entry] [b]).targets ∧
    ¬ HostReferencesIn (σ := σ) [⟨"entries", table.root, .range table.keyedBase [entry] [a], ty⟩]
      [.range table.keyedBase [entry] [b]] := by
  refine ⟨rfl, fun h => ?_⟩
  have mem := h _ List.mem_cons_self rfl
  simp [different] at mem

-- The two read-only parameters have the same type. Swapping them
-- preserves membership even with the owned update operand in front.
open Kernel.DescribeProof in
example {σ : RelSetting} (ty : σ.Ty) (a b : Place) (old : Owned) (different : a ≠ b) :
    let ps : List (RootEntry σ) :=
      [⟨"old", a.root, .owned old, ty⟩, ⟨"left", a.root, .ref a [], ty⟩, ⟨"right", b.root, .ref b [], ty⟩]
    let swapped := [Held.owned old, .ref b [], .ref a []]
    HostReferencesAt ps [.owned old, .ref a [], .ref b []] ∧
      HostReferencesIn ps swapped ∧ ¬ HostReferencesAt ps swapped := by
  intro ps swapped
  refine ⟨?_, ?_, fun order => ?_⟩
  · intro i u found _
    exact found
  · intro e he ref
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · cases ref
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · have bad := order 1 (.ref a []) rfl rfl
    have eq : Held.ref b [] = Held.ref a [] := Option.some.inj bad
    exact different (Held.ref.inj eq).1.symm

-- Two alternatives of one read-only argument agree on owned arguments
-- and contribute no writes. Membership still distinguishes the choice.
example {σ : StateSetting} (ty : σ.Ty) (sig : EntrySig σ)
    (params : sig.params = [("p", ty, true)]) (plain : sig.ranges = [])
    (reads : σ.rowWrites sig.fn = []) (a b : Place) (different : a ≠ b) :
    let ps := fun p : Place => ([⟨"p", p.root, .ref p [], ty⟩] : List (RootEntry σ.toRelSetting))
    HostPassed σ sig [] [] (ps a) [] ∧ HostPassed σ sig [] [] (ps b) [] ∧
      HostReferencesIn (ps a) [.ref a []] ∧ ¬ HostReferencesIn (ps a) [.ref b []] := by
  intro ps
  have passes (p : Place) : HostPassed σ sig [] [] (ps p) [] := by
    refine ⟨params.symm, ?_, rfl, ?_, rfl⟩
    · intro e mem
      obtain rfl := List.mem_singleton.mp mem
      rw [plain]
      rfl
    · rw [reads]
      rfl
  refine ⟨passes a, passes b, ?_, fun h => ?_⟩
  · exact (show DescribeProof.HostReferencesAt (ps a) [.ref a []] from fun _ _ found _ => found).mem
  · have mem := h _ List.mem_cons_self rfl
    simp [ps, different] at mem

end HostCallSpares
