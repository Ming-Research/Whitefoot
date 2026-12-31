import Fixtures.SelectionTaken
import Whitefoot.DescribeProof.Expressions.ExchangeFormed

namespace Review2416Spare
open Kernel

private def at_ (x : String) := Place.binding ([],0) x
private def keys := (at_ "spare").below [0]
private def entry := (at_ "m").entry [0,255]
private def untouched := (at_ "m").entry []
private def saved := (Sel.entries (at_ "m") MapMeasures.twoKeys).capture [keys]
private def someKeys := Owned.agg false 1 (.full MapMeasures.twoKeys.owned .nil)
private def empty := Owned.agg false 0 .nil
private def s : Store := { acts := [([],0)], roots := [
  ((at_ "m").root,.owned (.emptyMap 0)), ((at_ "spare").root,.owned someKeys),
  ((at_ (entryName "m")).root,.owned (.emptyMap 0)), ((at_ (entryName "spare")).root,.owned someKeys),
  ((at_ "entries").root,saved)] }

-- The second offset selects a nonempty key. Writing a different
-- entry does not end this capture, but overwriting its selector does.
#guard derefStep saved (.index 1) == some (.inl entry)
#guard saved.selectors == [keys] && (at_ "spare").covers keys
#guard saved.endedBy (.write (at_ "spare")) && !saved.endedBy (.write untouched)

private def exchanged : Bool := Id.run do
  let row : Row Unit := .exchange (at_ "spare") entry (.finish (.goto ()))
  let .ok t evs _ := execRow {} row s [] | return false
  return t.get? (at_ "spare") == some (.owned empty) &&
    t.get? entry == some (.owned someKeys) && t.get? untouched == some (.owned empty) &&
    t.get? (at_ "entries") == some saved &&
    (RowEvent.accesses evs).map (fun a => (a.kind,a.place)) ==
      [(.read,at_ "spare"),(.read,entry),(.write,at_ "spare"),(.write,entry)]

#guard exchanged

-- This dependency arose locally. Neither owned argument carries
-- selectors. This concerns EntryKey alone, with no claim of a formed edge.
private def body : Body String := { params := [("m","map",.own), ("spare","option",.own)] }

example : ¬ EntryKey s body ([],0) keys := by
  rintro ⟨x, mem, e, get, sel⟩
  simp only [body,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · change some (Held.owned (.emptyMap 0)) = some e at get
    cases get
    cases sel
  · change some (Held.owned someKeys) = some e at get
    cases get
    cases sel

end Review2416Spare
