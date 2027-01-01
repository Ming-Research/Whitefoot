import Whitefoot.OwnProofs.FirstAccess
import Fixtures.KeyFixture

/-! # The first access of a place whose key is written in its subscript

An endpoint of the key's range is read before the map. It has to be live at
the event, which neither the outer place nor a matching access says.
-/

namespace KeyFirstTesting
open Kernel OwnFixture OwnCounter KeyFixture FirstAccess

private def target := at_ "table" [.key 5]
private def slice := at_ "data" [.range "Array<u8>" 1 2]
private def ctx (p : RPlace T) (syms : List (Sym × String) := []) : Ctx T :=
  ctxAt cells (fun _ _ => false) {
    locals := [("other", "Array<u8>", .own), ("data", "Array<u8>", .own), ("table", "Map<u8>", .own), ("lo", "u64", .own)]
    offsets := operands [(5, p)], syms } 0
private def live : AState T := { live := ["data", "table"] }
private def ordinary := at_ "other" [.index "Array<u8>" 1]
private def endpoint : SAccess T := bindingRead "lo"
private def withLo : AState T := { live with live := "lo" :: "other" :: live.live }
private def named := ctx slice [(1, "lo")]

#guard [ordinary, target].all fun p =>
  sameAccesses ((resolveAccesses oneRead named withLo p).take 1) [endpoint]

example : First named withLo endpoint := .live List.mem_cons_self

example : ¬ First named live endpoint := by
  intro h
  cases h with
  | held h => obtain ⟨_, h, _⟩ := h; cases h
  | live h => simp [live] at h

private def event : Ev T := .read target

private def checked (init useKey : Bool) : OwnProgram T :=
  [{ named.body with
     nodes := [nd ([.init "table" (.leaf (lit (.emptyMap 0))),
       .init "data" (.leaf (lit (full [.int 8 false 97])))] ++
       (if init then [.init "lo" (.leaf (lit (u 0)))] else []) ++
       [if useKey then event else .read (B "data")]) []] }]

#eval expectEq "only a reached operand needs its endpoint at the event"
  ([(false, true), (true, true), (false, false)].map fun (init, useKey) =>
    programPlacesNamed cells (fun _ _ _ => false) (checked init useKey))
  [false, true, true]

private def act : ActId := ([], 0)
private def loc := Place.binding act "lo"
private def store : Store := { acts := [act], roots := [
    (.binding act "table", .owned (.emptyMap 0)),
    (.binding act "data", .owned (full [.int 8 false 97]))] }
private def row : Row Unit := .read loc (fun _ => .finish (.goto ()))

private theorem noAdvance : ¬ row.StartsDefined {} store := by
  change ¬ ∃ added next t, RowAdvance {} row store { kind := .read, place := loc } added next t
  rintro ⟨_, _, _, step⟩
  cases step with
  | read _ _ get => cases get

example : row.StartsDefined {} (store.setRoot loc.root (some (.owned (u 0)))) := by
  exact ⟨_, _, _, .read rfl rfl rfl⟩

private def acc : Access := { kind := .read, place := loc }

#eval expectEq "neither matching nor the live-store invariant supplies the missing endpoint"
  [accessMatches cells (fun _ => 0) store store act [] acc endpoint,
   accessHeld named (fun _ => 0) store store (fun _ => none) act [] acc endpoint,
   liveFit cells store named.body act [] live, operandsNamed named live event,
   acc.defined store [], (store.get? loc).isSome]
  [true, true, true, false, false, false]

end KeyFirstTesting
