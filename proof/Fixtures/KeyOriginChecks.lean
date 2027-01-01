import Whitefoot.KeyTapes
import Whitefoot.OwnProofs.EntryOverlap
import Whitefoot.OwnProofs.FirstAccess
import Fixtures.KeyFixture

/-! # The reads of a range written as a map's key -/

namespace KeyOriginChecks
open Kernel OwnFixture OwnCounter KeyFixture

private def target : RPlace T := at_ "table" [.key 5]
private def bytes : RPlace T := at_ "a" [.deref, .range "Array<u8>" 1 2]
private def context : Ctx T :=
  ctxAt cells (fun _ _ => false) {
    locals := [("a", "Array<u8>", .ref), ("table", "Map", .own), ("lo", cells.word, .own), ("hi", cells.word, .own)]
    syms := [(1, "lo"), (2, "hi")]
    offsets := operands [(5, bytes)] } 0

#guard context.body.offsetsFormed

-- Even the empty key reads the binding and both endpoints.
#guard sameAccesses (resolveAccesses ⟨fun _ => 0, false⟩ context {} target) (["a", "lo", "hi"].map bindingRead)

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

-- All three widths retain the base and endpoint kinds in order.
private def tape (width : Nat) :=
  tapeOf context (fun _ => none) (nestedReads context {} 5 ⟨fun _ => width, false⟩)

private def prefixKinds : Tape T := [some .ref, some (.value cells.word), some (.value cells.word)]

#guard [tape 0, tape 1, tape 2] ==
  [prefixKinds, prefixKinds ++ [some .keyByte], prefixKinds ++ [some .keyByte, some .keyByte]]

example (width : Nat) :
    AccessBlocks (fun _ => width) (nestedReads context {} 5 ⟨sourceWidths, false⟩)
      (nestedReads context {} 5 ⟨fun _ => width, false⟩) :=
  AccessBlocks.nested context {} 5

-- A width other than the key's gives another list.
#guard (List.range 3).all fun n => (List.range 3).all fun w =>
  (expandBlocks (tape 1) [w] == some (tape n)) == (w == n)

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

private def segmentCtx : Ctx T :=
  ctxAt cells (fun _ _ => false) {
    locals := [("data", "Segments<u8>", .own), ("table", "Map", .own)]
    offsets := operands [(5, at_ "data" [.segAll "Segments<u8>"])] } 0

-- The descriptor read belongs to the operand and not to the map.
#guard sameAccesses (resolveAccesses ⟨fun _ => 0, false⟩ segmentCtx {} target)
  [wordRead (resolve {} (B "data")) (B "data") Layout.cap]

-- With two owned locals and literal endpoints, the first access of
-- table[&data[0_u64..1_u64]] reads a byte inside data. It is a first access
-- of the direct key's own symbol and of no other symbol.
private def literalSlice := at_ "data" [.range "Array<u8>" 1 2]
private def localCtx : Ctx T :=
  ctxAt cells (fun _ _ => false) {
    locals := [("data", "Array<u8>", .own), ("table", "Map", .own)]
    offsets := operands [(5, literalSlice)] } 0
private def live : AState T := { live := ["data", "table"] }
private def byteRead := KeyFormation.byteAccess none 5 (resolve live literalSlice) 0

#guard sameAccesses (resolveAccesses oneRead localCtx live target) [byteRead]

example :
    FirstAccess.First localCtx live byteRead ∧
    ¬ FirstAccess.First localCtx live (KeyFormation.byteAccess none 6 (resolve live literalSlice) 0) := by
  refine ⟨.byte (p := literalSlice) (sp := .bare) rfl rfl ⟨⟨?_, ?_⟩, rfl, ?_, .inl ⟨"data", rfl⟩, ?_⟩ rfl, ?_⟩
  · intro x h
    cases h
  · intro x h _
    have eq : some "data" = some x := h
    cases eq
    exact List.mem_cons_self
  · intro _ _ h
    cases List.mem_singleton.mp h
  · intro _ _ _ _ _ h
    cases h
  · intro first
    cases first with
    | byte slot =>
      have none_ : localCtx.body.offset? 6 = none := rfl
      exact nomatch none_.symm.trans slot

end KeyOriginChecks
