import Whitefoot.KeyTapes
import Whitefoot.OwnProofs.EntryOverlap
import Whitefoot.OwnProofs.KeyOrigins
import Whitefoot.OwnProofs.EventCut
import Fixtures.OwnershipCounterexamples

/-! # A direct operand's base is not a binding of the outer place -/

namespace KeyOriginChecks
open Kernel OwnFixture OwnCounter

private def target : RPlace T := at_ "table" [.key 5]
private def bytes : RPlace T := at_ "a" [.deref, .range "Array<u8>" 1 2]
private def context : Ctx T :=
  ctxAt cells (fun _ _ => false) {
    locals := [("a", "Array<u8>", .ref), ("table", "Map", .own)]
    syms := [(1, "lo"), (2, "hi")]
    directKeys := [(5, bytes)] } 0

private def base : SAccess T := ⟨.read, [bindingLoc "a"], false, none, none⟩

-- Even the empty key reads the binding and both endpoints.
example : resolveWithKeys (originAccesses ⟨fun _ => 0, false⟩ context {}) context {} target =
    [base, ⟨.read, [bindingLoc "lo"], false, none, none⟩,
     ⟨.read, [bindingLoc "hi"], false, none, none⟩] := rfl

-- The three alternatives of resolve_kinds do not account for this read
-- if its input is changed to the expanded resolution.
example : ¬ ((∃ x, base.locs = [bindingLoc x] ∧ base.place = none ∧
        (holderOf context target = some x ∨ EventCut.Captured context target x ∨ target.root = .state x)) ∨
      (∃ m w e, base = wordRead (resolve {} (target.take m)) (target.take m) w ∧
        target.steps[m]? = some e ∧ e.isSlot = true ∧
        holderOf context ((target.take m).extend [.measure w]) = holderOf context target) ∨
      PlaceReads.KeyByte base ∧ base.place = none) := by
  rintro (⟨x, _, _, h | cap | root⟩ | ⟨m, w, e, eq, _⟩ | ⟨⟨k, i, n, eq⟩, _⟩)
  · cases h
  · obtain ⟨s, mem, i, used, y, found, _⟩ := cap
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp used
    cases found
  · cases root
  · cases congrArg SAccess.place eq
  · cases eq

end KeyOriginChecks

namespace KeyOriginChecks
open Kernel OwnFixture OwnCounter

private def selected (formation index : Sym) : RPlace T :=
  at_ "table" [.keys formation, .index "Entries<u8>" index]

private def different : Query T → Bool
  | .lt 1 2 => true
  | _ => false

#guard
  [overlapsR cells different (selected 5 1) (selected 5 2),
   overlapsR cells different (selected 5 1) (selected 6 2),
   overlapsR cells different (selected 5 1) target,
   overlapsR cells different target (at_ "table" [.key 6]),
   overlapsR cells (fun _ => false) (selected 5 1) (selected 5 2)] ==
    [false, true, true, true, true]

private def table := Place.binding ([], 0) "table"
private def first : Prelude.KeySet := { keys := [[], [97]] }
private def second : Prelude.KeySet := { keys := [[97], []] }

#guard
  let a := first.keys.map table.entry
  let b := second.keys.map table.entry
  a[0]? == b[1]? && a[0]? != a[1]? && a[2]?.isNone &&
    !(table.entry []).overlaps (table.entry [97]) &&
    (table.entry [97]).overlaps (table.entry [97])

end KeyOriginChecks

namespace KeyOriginChecks
open Kernel OwnFixture

-- All three widths retain the base and endpoint kinds in order.
private def types : Ctx T :=
  { context with body := { context.body with
      locals := context.body.locals ++ [("lo", cells.word, .own), ("hi", cells.word, .own)] } }

private def tape (width : Nat) :=
  tapeOf types (fun _ => none) (originAccesses ⟨fun _ => width, false⟩ types {} 5)

private def prefixKinds : Tape T := [some .ref, some (.value cells.word), some (.value cells.word)]

#guard [tape 0, tape 1, tape 2] ==
  [prefixKinds, prefixKinds ++ [some .keyByte], prefixKinds ++ [some .keyByte, some .keyByte]]

example (width : Nat) :
    AccessBlocks (fun _ => width) (originAccesses ⟨sourceWidths, false⟩ types {} 5)
      (originAccesses ⟨fun _ => width, false⟩ types {} 5) :=
  AccessBlocks.origins types {} 5

example : ¬ AccessBlocks (fun _ => 0) (originAccesses ⟨sourceWidths, false⟩ types {} 5)
    (originAccesses ⟨fun _ => 1, false⟩ types {} 5) := by
  intro h
  have wrong : some prefixKinds = some (tape 1) := h.expands types (fun _ => none)
  cases wrong

end KeyOriginChecks

namespace KeyOriginChecks
open Kernel OwnFixture

-- Empty occurrences have a source ordinal even when the materialized
-- list contains only the bytes of the other occurrence.
private def zero : SAccess T := KeyFormation.byteAccess none 5 [] 0
private def one : SAccess T := KeyFormation.byteAccess (some "k") 6 [] 0
private def widths : KeyWidths := fun i => if i == 5 then 0 else 1

example : [zero,one].flatMap (AccessBlocks.materialize widths) = [one] := rfl
example : [one,zero].flatMap (AccessBlocks.materialize widths) = [one] := rfl
example : keySymbols [zero,one] ≠ keySymbols [one,zero] := by
  intro h
  have bad : (5 : Sym) = 6 := (List.cons.inj h).1
  cases bad

end KeyOriginChecks
