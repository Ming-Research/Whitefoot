module

public import Whitefoot.OwnProofs.KeyNames
public import Whitefoot.OwnProofs.FirstAccess
public import Whitefoot.TypingStatements

/-! # The first read, including a direct key's operands -/

@[expose] public section

namespace Kernel.FirstAccess

-- A byte can precede all other reads only when the operand itself
-- resolves silently. Keep the operand for the proof of store presence.
def Grounded {α : Type} [DecidableEq α] (c : Ctx α) (st : AState α) (a : SAccess α) : Prop :=
  First c st a ∨ ∃ i p, (i, p) ∈ c.body.directKeys ∧ Fit c st p ∧
    holderOf c p = none ∧
    a = KeyFormation.byteAccess none i (resolve st p) 0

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
theorem firstExpanded {p : RPlace α} {kw : ReadWidths} {a : SAccess α}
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

end Kernel.FirstAccess

namespace Kernel.FirstAccess

variable {T : Type} [DecidableEq T] {c : Ctx T} {st : AState T}

private theorem directSteps {tc : TypeCells T} {b : Body T} {prior : List Sym}
    {defs : List (Sym × RPlace T)} {i : Sym} {q : RPlace T}
    (order : directKeysOrdered tc b prior defs = true) (defn : (i, q) ∈ defs) :
    stepsTyped tc b q = true := by
  induction defs generalizing prior with
  | nil => cases defn
  | cons pair rest ih =>
    obtain ⟨j, r⟩ := pair
    simp only [directKeysOrdered, directByteRange, Bool.and_eq_true] at order
    rcases List.mem_cons.mp defn with eq | later
    · cases eq
      exact order.1.1.2.1.1.2
    · exact ih order.2 later

/-- The event supplies names for every reached direct input. The
ownership check for the outer place supplies readiness recursively. -/
theorem firstInput {p : RPlace T} {kw : ReadWidths} {a : SAccess T} {e : Ev T}
    (order : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    (outer : p ∈ e.places ++ e.guardPlaces)
    (ok : accessRejection c st p = none) (fit : Fit c st p)
    (roots : ∀ q ∈ e.keyInputs c.body, (∃ x, q.root = .binding x) ∨ ∃ x, q.root = .constant x)
    (named : ∀ i ∈ e.capturesIn c.body, ∀ x, c.body.syms.find? (·.1 == i) = some x → st.readable x.2 = true)
    (head : (resolveWithKeys (originAccesses kw c st) c st p).head? = some a) :
    Grounded c st a := by
  refine firstExpanded order
    (fun q => e.checksInputs c.body q ∧ accessRejection c st q = none ∧ Fit c st q)
    ⟨Ev.checksInputs_start outer, ok, fit⟩ (fun _ h => h.2.2) ?_ head
  rintro r i q ⟨inputs, clean, _⟩ key defn
  have inside : StepR.key i ∈ r.steps := by
    unfold writtenSteps at key
    split at key
    · rename_i _ _ _ _ eq
      rw [eq]
      exact List.mem_cons_of_mem _ key
    · exact key
  obtain ⟨mem, sub⟩ := Ev.checksInputs_step order inputs inside defn
  have valid := access_direct_operand order clean key defn
  exact ⟨sub, valid, (FirstEvent.access valid).place, no_part valid,
    PlaceReads.no_deref (directSteps order defn), roots q mem,
    fun _ hs j hj => named j (Ev.input_capture mem hs hj)⟩

end Kernel.FirstAccess

namespace Kernel.FirstAccess
open PlaceReads
variable {T : Type} [DecidableEq T] {c : Ctx T} {i j : Sym} {p : RPlace T} {x : String}

/-- The primitive element check follows the saved dependency even
when the current key is a direct range. -/
theorem input_key_typed {defs : List (Sym × RPlace T)} {prior : List Sym}
    (order : directKeysOrdered c.tc c.body prior defs = true)
    (mem : (i, p) ∈ defs) (step : .key j ∈ p.steps) (saved : c.body.keyVar? j = some x) :
    KeyTyped c x := by
  induction defs generalizing prior with
  | nil => cases mem
  | cons pair rest ih =>
    obtain ⟨k, q⟩ := pair
    simp only [directKeysOrdered, Bool.and_eq_true] at order
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      have available : keyAvailable c.tc c.body prior j = true :=
        List.all_eq_true.mp order.1.2 _ step
      unfold Body.keyVar? at saved
      rw [← List.head?_filter] at saved
      unfold keyAvailable at available
      split at available
      · rename_i empty
        rw [empty] at saved
        cases saved
      · rename_i _ y only
        rw [only] at saved
        obtain rfl : y = x := Option.some.inj saved
        split at available
        · rename_i t decl
          exact ⟨t, decl, (Bool.and_eq_true_iff.mp available).2⟩
        · cases available
      · cases available
    · exact ih order.2 later

/-- Resolve a place at the reached event cut. The naming judgment
provides readability for the outer steps and all earlier operands. -/
theorem firstAtEvent {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
    {prog : OwnProgram T} {fn j : Nat} {b : Body T} {node : Node T} {a : AState T}
    {pre post : List (Ev T)} {e : Ev T} {kw : ReadWidths} {sa : SAccess T}
    (calls : callsTyped tc prog = true) (named : programPlacesNamed tc pr prog = true)
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (ins : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a))
    (split : node.evs = pre ++ e :: post) (outer : p ∈ e.places) :
    let cx := ctxAt tc (pr fn) b j
    let st := pre.foldl (fun s ev => (evStep cx s ev).1) a
    accessRejection cx st p = none →
    (resolveWithKeys (originAccesses kw cx st) cx st p).head? = some sa →
    Grounded cx st sa := by
  intro cx st ok head
  have checked := RowOwners.evs_check _ named body atNode ins split
  simp only [Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨⟨roots, captured⟩, _⟩, _⟩ := checked
  have written := (RowPart.named_of named calls body atNode ins split).1 p outer
  refine firstInput (e := e) (kw := kw) (p := p) (st := st) (c := cx)
    (callsTyped_origins calls body) (List.mem_append_left _ outer) ok
    (written.fit (FirstEvent.access ok).place (no_part ok)) ?_ ?_ head
  · intro q hq
    have h := roots q (List.mem_append_right _ hq)
    split at h
    · exact .inl ⟨_, ‹_›⟩
    · exact .inr ⟨_, ‹_›⟩
    · cases h
  · intro i hi y found
    have h := captured i hi
    rw [show b.syms.find? (·.1 == i) = some y from found, Option.all_some] at h
    exact h

end Kernel.FirstAccess
