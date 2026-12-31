import Whitefoot.KeyTapes
import Whitefoot.OwnProofs.EventCut
import Fixtures.OwnershipCounterexamples
import Whitefoot.ViewsProof.Positions

namespace KeyFirstTesting
open Kernel OwnFixture OwnCounter FirstAccess

private def expanded (c : Ctx T) (st : AState T) (p : RPlace T) :=
  resolveWithKeys (originAccesses oneRead c st) c st p

-- Count positions in the concatenated list, even if a preceding operand
-- contributes no accesses or the same descriptor is read twice.
private theorem position {T : Type} {kw : ReadWidths} {c : Ctx T} {st : AState T} {ps : List (RPlace T)}
    {a : SAccess T} {k w : Nat} {q : RPlace T}
    (atIndex : (ps.flatMap (resolveWithKeys (originAccesses kw c st) c st))[k]? = some a)
    (word : a.place = some (q.extend [.measure w])) (other : w ≠ Layout.len) :
    ∃ p ∈ ps, ∃ base, (base = p ∨ ∃ i, (i, base) ∈ c.body.directKeys) ∧
      ∀ l ∈ a.locs, ∃ parent ∈ resolve st base, l ∈ parent.positionReads c.tc := by
  obtain ⟨p, hp, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atIndex)
  exact ⟨p, hp, ViewsProof.origin_position mem word other⟩

-- A byte can precede all other reads only when the operand itself
-- resolves silently. Keep the operand for the proof of store presence.
private def Grounded {α : Type} [DecidableEq α] (c : Ctx α) (st : AState α) (a : SAccess α) : Prop :=
  First c st a ∨ ∃ i p, (i, p) ∈ c.body.directKeys ∧ Fit c st p ∧
    holderOf c p = none ∧
    a = KeyFormation.byteAccess none i (resolve st p) 0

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
open Kernel FirstAccess
variable {α : Type} [DecidableEq α] {c : Ctx α} {st : AState α}

-- If a block disappears in the actual list, its saved-only version
-- must be empty too. Otherwise compare just the first access.
private def Front (c : Ctx α) (st : AState α) (xs ys : List (SAccess α)) : Prop :=
  (xs = [] → ys = []) ∧ ∀ a, xs.head? = some a → ys.head? = some a ∨ Grounded c st a

private theorem same (xs : List (SAccess α)) : Front c st xs xs :=
  ⟨id, fun _ h => .inl h⟩

private theorem append {x y u v : List (SAccess α)}
    (left : Front c st x y) (right : Front c st u v) : Front c st (x ++ u) (y ++ v) := by
  constructor
  · intro h
    obtain ⟨hx, hu⟩ := List.append_eq_nil_iff.mp h
    rw [left.1 hx, right.1 hu, List.nil_append]
  intro a h
  rcases head_append h with first | ⟨empty, first⟩
  · rcases left.2 a first with old | good
    · left
      cases y with
      | nil => cases old
      | cons => exact old
    · exact .inr good
  · rw [left.1 empty, List.nil_append]
    exact right.2 a first

private theorem blocks {f g : Nat → List (SAccess α)} (xs : List Nat)
    (ok : ∀ n, Front c st (f n) (g n)) : Front c st (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact same []
  | cons n ns ih => exact append (ok n) ih

-- The predicate is propagated only along the operand edges used by
-- this resolution. It need not hold for any unrelated capture.
private theorem firstExpanded {p : RPlace α} {kw : ReadWidths} {a : SAccess α}
    (ordered : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    (P : RPlace α → Prop) (start : P p) (fit : ∀ q, P q → Fit c st q)
    (step : ∀ r i q, P r → .key i ∈ (writtenSteps c r).2 → (i, q) ∈ c.body.directKeys → P q)
    (head : (resolveWithKeys (originAccesses kw c st) c st p).head? = some a) :
    Grounded c st a := by
  let saved := keyAccesses kw c.body st
  let used := fun i => ∃ r, P r ∧ .key i ∈ (writtenSteps c r).2
  let ok := fun (env : Sym → List (SAccess α)) => ∀ i, used i → Front c st (env i) (saved i)
  have lift {env : Sym → List (SAccess α)} (good : ok env) (q : RPlace α) (valid : P q) :
      ∀ b, (resolveWithKeys env c st q).head? = some b → Grounded c st b := by
    have h : Front c st (resolveWithKeys env c st q) (resolveWithKeys saved c st q) := by
      unfold resolveWithKeys
      generalize ws : writtenSteps c q = w
      obtain ⟨d, ss⟩ := w
      dsimp only
      refine append (same _) (blocks _ ?_)
      intro n
      cases eq : ss[n]? with
      | none => exact same _
      | some s =>
        cases s with
        | key i => exact good i ⟨q, valid, by rw [ws]; exact List.mem_of_getElem? eq⟩
        | _ => exact same _
    intro b first
    exact (h.2 b first).elim (fun old => .inl (resolve_first (kw := kw) (fit q valid) old)) id
  apply lift _ p start a head
  suffices ∀ defs : List (Sym × RPlace α), defs ⊆ c.body.directKeys →
      ∀ env, ok env → ok (foldKeyOrigins (directAccesses kw c st) defs env) from
    this _ (fun _ h => h) saved (fun _ _ => same _)
  intro defs
  induction defs with
  | nil => exact fun _ _ h => h
  | cons pair rest ih =>
    obtain ⟨j, q⟩ := pair
    intro sub env h
    rw [foldKeyOrigins]
    apply ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    intro i has
    dsimp only
    split
    · rename_i eq
      subst i
      obtain ⟨r, pr, atKey⟩ := has
      have mem : (j, q) ∈ c.body.directKeys := sub List.mem_cons_self
      have valid := step r j q pr atKey mem
      have empty : saved j = [] := by
        simp [saved, keyAccesses, ((directKeysOrdered_lookup ordered).2 j q mem).2.1]
      refine ⟨fun _ => empty, fun b first => .inr ?_⟩
      rcases head_append first with pre | ⟨quiet, byte⟩
      · exact lift h q valid _ pre
      have through : holderOf c q = none := by
        cases he : holderOf c q with
        | none => rfl
        | some x => simp [resolveWithKeys, he] at quiet
      refine .inr ⟨j, q, mem, fit q valid, through, ?_⟩
      cases width : kw.key j with
      | zero => simp [width] at byte
      | succ n =>
        rw [width, List.range_succ_eq_map] at byte
        exact (Option.some.inj byte).symm
    · exact h i has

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
  [(true, false), (true, true), (true, true)]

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
