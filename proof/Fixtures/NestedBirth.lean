import Fixtures.NestedBinding

namespace NestedSelection
open Kernel Kernel.ReferenceSelection

theorem prepared : PrefixAt 3 :=
  carry (i := 2) (act := parent) formedAt (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem birth {i : Nat} (previous : PrefixAt i)
    (ok : (stepAt subject env (machine i) (turn i)).isSome = true)
    (before : matchesAt i parent = true) (after : matchesAt (i+1) child = true)
    (fresh : child ∉ (machine i).store.acts)
    (born : firstAmong ((machine (i+1)).members.drop (machine i).members.length) child = true)
    (sourceFrame : (rowFrame? (machine i) (turn i)).any (fun f =>
      Root.binding parent r == .binding (owner f r) r) = true)
    (read : (machine (i+1)).store.root? (.binding child r) = (machine i).store.root? (.binding parent r))
    (same : owner (focus i) a = owner (focus (i+1)) a)
    (kept : descriptor (machine (i+1)).store base = descriptor (machine i).store base) :
    PrefixAt (i+1) :=
  advance previous ok after
    (.copied (req i parent) child r (owner (focus (i+1))) (prior before) fresh born sourceFrame read same)
    (.kept (word i) kept)

theorem launched : PrefixAt 4 :=
  birth (i := 3) prepared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem inMember : PrefixAt 5 :=
  carry (i := 4) (act := child) launched (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end NestedSelection
