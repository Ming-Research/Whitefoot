import Whitefoot.OwnProofs.KeyFirst
import Whitefoot.KeyTapes
import Whitefoot.OwnProofs.EventCut
import Fixtures.OwnershipCounterexamples
import Whitefoot.ViewsProof.Positions

namespace KeyFirstTesting
open Kernel OwnFixture OwnCounter FirstAccess

private def expanded (c : Ctx T) (st : AState T) (p : RPlace T) :=
  resolveWithKeys (originAccesses oneRead c st) c st p

private def target := at_ "table" [.key 5]
private def slice := at_ "data" [.range "Array<u8>" 1 2]
private def ctx (p : RPlace T) (syms : List (Sym × String) := []) : Ctx T :=
  ctxAt cells (fun _ _ => false) {
    locals := [("other", "Array<u8>", .own), ("data", "Array<u8>", .own), ("table", "Map<u8>", .own), ("lo", "u64", .own)]
    directKeys := [(5, p)], syms } 0
private def live : AState T := { live := ["data", "table"] }
private def ordinary := at_ "other" [.index "Array<u8>" 1]
private def endpoint : SAccess T := ⟨.read, [bindingLoc "lo"], false, none, none⟩
private def withLo : AState T := { live with live := "lo" :: "other" :: live.live }
private def named := ctx slice [(1, "lo")]

example : (expanded named withLo ordinary).head? = some endpoint ∧
    (expanded named withLo target).head? = some endpoint ∧ Grounded named withLo endpoint :=
  ⟨rfl, rfl, .inl (.live List.mem_cons_self)⟩

private def seg := at_ "data" [.segAll "Segments<u8>"]
private def segCtx : Ctx T :=
  ctxAt cells (fun _ _ => false) {
    locals := [("data", "Segments<u8>", .own), ("table", "Map<u8>", .own),
      ("other", "Array<u8>", .own), ("lo", "u64", .own)]
    directKeys := [(5, seg)], syms := [(1, "lo")] } 0
private def extent := wordRead (resolve live (B "data")) (B "data") Layout.cap

example : ([ordinary, target, target].flatMap (expanded segCtx withLo))[3]? =
    some extent ∧ Grounded segCtx live extent := by
  refine ⟨rfl, .inl (.at_ (by decide) rfl rfl ?_ (.inl ⟨"data", rfl⟩))⟩
  intro _ x h
  have eq : some "data" = some x := h
  cases eq
  exact List.mem_cons_self

private def byteRead := KeyFormation.byteAccess none 5 (resolve live slice) 0

private theorem sliceFit : Fit (ctx slice) live slice := by
  refine ⟨⟨?_, ?_⟩, rfl, ?_, .inl ⟨"data", rfl⟩, ?_⟩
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

private def event : Ev T := .read target
#eval expectEq "a direct endpoint is missing from the outer captures"
  [directKeysOrdered cells named.body [] named.body.directKeys,
   (evStep named live event).2.isEmpty, evTyped cells [] 0 named.body event,
   event.captures.all fun i => (named.body.syms.find? (·.1 == i)).all fun s => live.readable s.2,
   live.readable "lo", withLo.readable "lo"]
  [true, true, true, true, false, true]

private theorem deadHead : (expanded named live target).head? = some endpoint ∧ ¬ Grounded named live endpoint := by
  refine ⟨rfl, ?_⟩
  rintro (h | ⟨_, _, _, _, _, h⟩)
  · cases h with
    | held h => obtain ⟨_, h, _⟩ := h; cases h
    | live h => simp [live] at h
  · cases congrArg SAccess.subject h

private theorem outerNamed : (∀ p ∈ event.places, Named named live p) ∧
    (∀ i ∈ event.captures, ∀ x, named.body.syms.find? (·.1 == i) = some x →
      live.readable x.2 = true) := by
  constructor
  · intro p hp
    obtain rfl : p = target := List.mem_singleton.mp hp
    refine ⟨?_, .inl ⟨"table", rfl⟩, ?_, ?_⟩
    · intro _ _ h
      cases List.mem_singleton.mp h
    · intro s hs i hi _ h
      obtain rfl := List.mem_singleton.mp hs
      obtain rfl := List.mem_singleton.mp hi
      cases h
    · intro i hi _ h
      cases List.mem_singleton.mp hi
      cases h
  · intro i hi _ h
    have eq : i = 5 := List.mem_singleton.mp hi
    subst i
    cases h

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

end KeyFirstTesting

namespace KeyFirstTesting
open Kernel OwnFixture OwnCounter FirstAccess

example : (expanded (ctx slice) live target).head? = some byteRead ∧
    Grounded (ctx slice) live byteRead := by
  refine ⟨rfl, firstExpanded (kw := oneRead) (p := target) rfl
    (fun p => p = target ∨ p = slice) (.inl rfl) ?_ ?_ rfl⟩
  · rintro p (rfl | rfl)
    · refine ⟨⟨?_, ?_⟩, rfl, ?_, .inl ⟨"table", rfl⟩, ?_⟩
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
    · exact sliceFit
  · intro _ _ q _ _ mem
    exact .inr (congrArg Prod.snd (List.mem_singleton.mp mem))

private def checked (init useKey : Bool) : OwnProgram T :=
  [{ named.body with
     nodes := [nd ([.init "table" (.leaf (lit (.emptyMap 0))),
       .init "data" (.leaf (lit (full [.int 8 false 97])))] ++
       (if init then [.init "lo" (.leaf (lit (u 0)))] else []) ++
       [if useKey then event else .read (B "data")]) []] }]

private def namesReached (c : Ctx T) (a : AState T) (e : Ev T) : Bool :=
  let onSteps := fun (prior : Sym → List Sym) (p : RPlace T) =>
    (writtenSteps c p).2.flatMap fun s =>
      match s with
      | .key i => prior i
      | _ => s.syms
  let deps := foldKeyOrigins (fun prev _ q => onSteps prev q) c.body.directKeys (fun i => [i])
  ((e.places ++ e.guardPlaces).flatMap (onSteps deps)).all fun i =>
    (c.body.syms.find? (·.1 == i)).all fun s => a.readable s.2

private def results (init useKey : Bool) :=
  let prog := checked init useKey
  let pr := fun (_ _ : Nat) (_ : Query T) => false
  (programPlacesNamed cells pr prog, programEvsAll cells pr prog (fun _ _ => namesReached))

#eval expectEq "only a reached operand needs its endpoint at the event"
  [results false true, results true true, results false false]
  [(false, false), (true, true), (true, true)]

private def acc : Access := { kind := .read, place := loc }

#eval expectEq "neither matching nor the live-store invariant supplies the missing endpoint"
  [accessMatches cells (fun _ => 0) store store act [] acc endpoint,
   accessHeld named (fun _ => 0) store store (fun _ => none) act [] acc endpoint,
   liveFit cells store named.body act [] live,
   acc.defined store [], (store.get? loc).isSome]
  [true, true, true, false, false]

example : ¬ Fit named live slice := by
  intro h
  have missing : live.readable "lo" = true :=
    h.syms (.range "Array<u8>" 1 2) List.mem_cons_self 1 List.mem_cons_self (1, "lo") rfl
  cases missing

end KeyFirstTesting

namespace KeyFirstTesting
open Kernel OwnFixture OwnCounter FirstAccess

-- Specialize the proposed first_of_event to a single read with one
-- ordered definition. The target condition for updates is vacuous.
private theorem missingEndpoint :
    ¬ (∀ (c : Ctx T) (a : AState T) (p : RPlace T) (sa : SAccess T),
      directKeysOrdered c.tc c.body [] c.body.directKeys = true →
      (evStep c a (.read p)).2 = [] → evTyped c.tc [] 0 c.body (.read p) = true →
      (∀ q ∈ (Ev.read p).places, Named c a q) →
      (∀ i ∈ (Ev.read p).captures, ∀ x, c.body.syms.find? (·.1 == i) = some x →
        a.readable x.2 = true) →
      (expanded c a p ++ valueRead oneRead c a p).head? = some sa →
      Grounded c a sa) := by
  intro first
  exact deadHead.2 (first named live target endpoint rfl rfl rfl outerNamed.1 outerNamed.2 rfl)

-- The failure is independent of the classification used for bytes.
private theorem missingProgress :
    (expanded named live target ++ valueRead oneRead named live target).head? = some endpoint ∧
    row.attempt {} = .access acc none ∧ accessMatches cells (fun _ => 0) store store act [] acc endpoint = true ∧
    accessHeld named (fun _ => 0) store store (fun _ => none) act [] acc endpoint = true ∧
    liveFit cells store named.body act [] live = true ∧ ¬ row.StartsDefined {} store :=
  ⟨rfl, rfl, rfl, rfl, rfl, noAdvance⟩

end KeyFirstTesting
