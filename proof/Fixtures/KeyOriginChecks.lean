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

namespace KeyOriginChecks
open Kernel OwnFixture OwnCounter

private def segmentCtx : Ctx T :=
  ctxAt cells (fun _ _ => false) {
    locals := [("data", "Segments<u8>", .own), ("table", "Map", .own)]
    directKeys := [(5, at_ "data" [.segAll "Segments<u8>"])] } 0

private def dataPlace : RPlace T := at_ "data" []
private def extentRead := wordRead (resolve {} dataPlace) dataPlace Layout.cap

-- The descriptor belongs to the operand. A theorem about positions
-- of the outer map alone cannot account for this read.
example :
    extentRead ∈ resolveWithKeys (originAccesses ⟨fun _ => 0, false⟩ segmentCtx {})
      segmentCtx {} target ∧
    extentRead.place = some (dataPlace.extend [.measure Layout.cap]) ∧
    Layout.cap ≠ Layout.len ∧
    ¬ (∀ l ∈ extentRead.locs, ∃ parent ∈ resolve {} target, l ∈ parent.positionReads cells) := by
  refine ⟨List.mem_cons_self, rfl, by decide, ?_⟩
  intro all
  obtain ⟨p, hp, wrong⟩ := all (.path (dataPlace.extend [.measure Layout.cap])) List.mem_cons_self
  have eq : p = .path target := List.mem_singleton.mp hp
  rw [eq] at wrong
  exact List.not_mem_nil wrong

end KeyOriginChecks

namespace KeyOriginChecks
open Kernel OwnFixture OwnCounter

-- With two owned locals and literal endpoints, the first access of
-- table[&data[0_u64..1_u64]] reads a byte inside data. It is a first access
-- of the direct key's own symbol and of no other symbol.
private def literalSlice := at_ "data" [.range "Array<u8>" 1 2]
private def localCtx : Ctx T :=
  ctxAt cells (fun _ _ => false) {
    locals := [("data", "Array<u8>", .own), ("table", "Map", .own)]
    directKeys := [(5, literalSlice)] } 0
private def live : AState T := { live := ["data", "table"] }
private def byteRead := KeyFormation.byteAccess none 5 (resolve live literalSlice) 0

example :
    FirstAccess.Fit localCtx live target ∧
    (resolveWithKeys (originAccesses oneRead localCtx live) localCtx live target).head? = some byteRead ∧
    FirstAccess.First localCtx live byteRead ∧
    ¬ FirstAccess.First localCtx live (KeyFormation.byteAccess none 6 (resolve live literalSlice) 0) := by
  refine ⟨⟨⟨?_, ?_⟩, rfl, ?_, .inl ⟨"table", rfl⟩, ?_⟩, rfl,
    .byte rfl List.mem_cons_self ⟨⟨?_, ?_⟩, rfl, ?_, .inl ⟨"data", rfl⟩, ?_⟩ rfl, ?_⟩
  · intro x h
    cases h
  · intro x h _
    have eq : some "table" = some x := h
    cases eq
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro _ _ h
    cases List.mem_singleton.mp h
  · intro _ _ _ _ _ h
    cases h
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
    | byte _ defn => cases List.mem_singleton.mp defn

end KeyOriginChecks
