import Fixtures.ComparedCalls

namespace Probe.HostComparison
open Kernel Probe.Calls StateProof.SuppliedComparison

private def actual := bnd [refP "p", refP "q"] [ent .writes "q" []]
private def formal := bnd [refP "first", refP "second"]
  [ent .writes "second" [], ent .writes "first" []]
private def deep := loc "w" [.field "x"]
private def paths : List CallArg := [.ref [loc "w"], .ref [loc "w", deep]]

#guard agrees actual formal paths
#guard !agrees actual { formal with row := [] } paths
#guard !agrees actual { formal with row := [ent .writes "first" []] } paths
#guard !agrees actual { formal with row := [ent .reads "second" []] } paths
#guard covers ⟨1, ⟨true, deep⟩, some []⟩ ⟨1, ⟨true, loc "w"⟩, some []⟩
#guard (actual.substRow paths).map (·.access.path) == [loc "w", deep]
#guard (formal.substRow paths).map (·.arg) == [1, 1, 0]

private def updateArgs : List CallArg :=
  [.byValue true (some (loc "result")) [] "result", .ref [deep]]
#guard byValueEffects updateArgs == [⟨0, ⟨true, loc "result"⟩, none⟩]
#guard (formal.substRow updateArgs).map (·.arg) == [1]
#guard (formal.substRow updateArgs.tail).map (·.arg) == [0]

private def changed := bnd [valP "old", refP "dst"] [ent .writes "dst" []]
private def updateSite : CallSite := { callee := "change", args := updateArgs }
#guard (eff5Check (overlapAt []) changed updateSite).isNone
#guard (eff5Check (overlapAt []) changed
  { updateSite with args := [.byValue true (some deep) [] "result", .ref [deep]] }).isSome
#guard (eff5Check (overlapAt []) formal { callee := "both", args := paths }).isSome
#guard (eff5Check (overlapAt []) formal
  { callee := "both", args := [.ref [loc "a"], .ref [loc "w", deep]] }).isNone

end Probe.HostComparison
