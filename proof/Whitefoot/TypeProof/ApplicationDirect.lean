import Whitefoot.TypeProof.ApplicationHeaders

/-! # Application diagnostics from the call in the body walk -/

namespace Kernel.L3.ApplicationReports

open Modules (CallW DeclView DeclRef ModId FileId Rejection)
open TypingState (Reports)

variable {sc : NameScope} {c : CallW} {i : Nat} {n : String} {r : Rejection}

private abbrev programInv (sc : NameScope) := Inventory.ofProgram sc.pr sc.l3 sc.p

private abbrev atCall (sc : NameScope) (i : Nat) (c : CallW) :=
  (Id.run ((resolveCallee (TCtx.of sc (programInv sc)) (some i) c).run {})).1

theorem reportsResolved {α : Type} {cx : TCtx} {pt : Point} {t : CalleeIs}
    {k : Option CalleeIs → TM α} {bad : Staged}
    (found : (Id.run ((resolveCallee (TCtx.of cx.sc cx.inv) pt c).run {})).1 = some t)
    (h : Reports (k (some t)) bad) : Reports (resolveCallee cx pt c >>= k) bad :=
  TypingState.reportsAfter (Scope.resolveAt (cx := cx) found) (fun _ eq => eq.symm ▸ h)

private theorem emitted (s : TState) :
    (Modules.Stage.semantic, r) ∈ ((emit .semantic r).run s).2.staged := by
  change (Modules.Stage.semantic, r) ∈ s.staged ++ [(.semantic, r)]
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem reportChecked {α : Type} {cx pt args} {x : α} :
    Reports (do emit .semantic r; checkOperands cx pt args; pure x) (.semantic, r) := by
  constructor
  intro s
  exact TypingState.operands_retain (cx := cx) (pt := pt) (args := args)
    (s := ((emit .semantic r).run s).2) (emitted s)

theorem reportOnly {α : Type} {x : α} :
    Reports (do emit .semantic r; pure x) (.semantic, r) :=
  ⟨fun s => emitted s⟩

theorem fromCall (written : (i, c) ∈ sc.d.writtenCalls)
    (report : ∀ b ls, Reports (callTy ⟨sc, programInv sc, b, ls⟩ (some i) c) (.semantic, r)) :
    (Modules.Stage.semantic, r) ∈ argumentFaults sc :=
  typed_semantic (TypingState.writtenCallReport written report)

private def exchangeFault (c : CallW) (n : String) : Rejection :=
  { rule := "OP-10", site := c.site,
    payload := n :: (c.targs.map argumentSpelling ++ ["no written arguments"]),
    repair := some "remove the written generic arguments" }

private theorem exchange_mem (written : (i, c) ∈ sc.d.writtenCalls)
    (found : atCall sc i c = some (.prelude n))
    (exchange : sc.l3.exchange n = true) (extra : c.targs ≠ []) :
    (Modules.Stage.semantic, exchangeFault c n) ∈ argumentFaults sc := by
  have more := Bool.eq_false_iff.mpr (fun h => extra (List.isEmpty_iff.mp h))
  apply fromCall written
  intro b ls
  unfold callTy
  refine reportsResolved (cx := ⟨sc, programInv sc, b, ls⟩) found ?_
  simp only [exchange, more, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact reportChecked

private def extraFault (sc : NameScope) (i : Nat) (c : CallW) :=
  condRej "FN-2" 4 (boundCalleeSite sc.d (some i) c)
    (c.callee.text :: c.targs.map argumentSpelling)

private theorem extra_mem (written : (i, c) ∈ sc.d.writtenCalls)
    (empty : (match atCall sc i c with
      | some (.source _ _ d) => some d.header.generics
      | some (.prelude n) => if sc.l3.exchange n then none else (sc.l3.prelSig n).map (·.generics)
      | _ => none) = some []) (extra : c.targs ≠ []) :
    (Modules.Stage.semantic, extraFault sc i c) ∈ argumentFaults sc := by
  have more := Bool.eq_false_iff.mpr (fun h => extra (List.isEmpty_iff.mp h))
  apply fromCall written
  intro b ls
  unfold callTy
  split at empty
  next m f d found =>
    have none := Option.some.inj empty
    refine reportsResolved (cx := ⟨sc, programInv sc, b, ls⟩) found ?_
    simp only [extraCallArgs, none, List.isEmpty_nil, more, Bool.not_false, Bool.and_self, ↓reduceIte]
    exact reportOnly
  next n found =>
    split at empty
    · contradiction
    next ordinary =>
      obtain ⟨sig, spec, none⟩ := Option.map_eq_some_iff.mp empty
      refine reportsResolved (cx := ⟨sc, programInv sc, b, ls⟩) found ?_
      simp only [Bool.eq_false_iff.mpr ordinary, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        spec, extraCallArgs, none, List.isEmpty_nil, more, Bool.not_false, Bool.and_self]
      exact reportOnly
  · contradiction

private theorem genericArgs {gs : List Modules.Generic} (openList : gs ≠ []) :
    extraCallArgs sc.d (some i) c gs = none := by
  have someArgs := Bool.eq_false_iff.mpr (fun h => openList (List.isEmpty_iff.mp h))
  simp only [extraCallArgs, someArgs, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private def mismatchPayload (name : String) (ps : List XParam) (ks : List Kind) :=
  [name, s!"{ps.map XParam.kind}", s!"{ks.map Kind.text}"]

private theorem source_mem {u : Modules.BoundUnit} {m : ModId} {f : FileId} {d : DeclView}
    {xs ks} (encoding : ArgumentEncoding) (unit : Selection.InUnit u sc)
    (written : (i, c) ∈ sc.d.writtenCalls) (found : atCall sc i c = some (.source m f d))
    (read : Expands sc (some i) c.site c.targs xs)
    (expected : directHeader sc (.decl m d.name) = some ks)
    (wrong : xs.map Argument.kind ≠ ks) (generic : d.header.generics ≠ []) :
    Cites (argumentFaults sc) c.site "FN-2" 1 := by
  have hdr := directSourceHeader (cx := TCtx.of sc (programInv sc)) unit
    (Selection.written_callee written) found
  let ps := expandParams (NameScope.of sc.pr sc.l3 sc.p m f d) d.header.generics
  obtain ⟨args, actual, bad⟩ := mismatch (ps := ps) encoding read
    ((header_eq _).symm.trans (Option.some.inj (hdr.symm.trans expected))) wrong
  refine ⟨mismatchPayload d.name ps args, fromCall written ?_⟩
  intro b ls
  unfold callTy
  refine reportsResolved (cx := ⟨sc, programInv sc, b, ls⟩) found ?_
  have noExtra := genericArgs (sc := sc) (c := c) (i := i) generic
  unfold ps at bad
  simp only [noExtra, kindMismatch, actual, bad, Bool.false_eq_true, ↓reduceIte]
  exact reportChecked

private theorem prelude_mem {xs ks} (encoding : ArgumentEncoding)
    (written : (i, c) ∈ sc.d.writtenCalls) (found : atCall sc i c = some (.prelude n))
    (read : Expands sc (some i) c.site c.targs xs)
    (expected : directHeader sc (.prel n) = some ks)
    (wrong : xs.map Argument.kind ≠ ks) (ordinary : sc.l3.exchange n = false)
    (generic : (sc.l3.prelSig n).map (·.generics) ≠ some []) :
    Cites (argumentFaults sc) c.site "FN-2" 1 := by
  simp only [directHeader, functionHeader, ordinary, Bool.false_eq_true, ↓reduceIte] at expected
  obtain ⟨sig, spec, hdr⟩ := Option.map_eq_some_iff.mp expected
  have nonempty : sig.generics ≠ [] := fun eq => generic (by rw [spec, Option.map_some, eq])
  let ps := expandParams (preludeScope sc.pr sc.l3 n sig) sig.generics
  obtain ⟨args, actual, bad⟩ := mismatch (ps := ps) encoding read hdr wrong
  refine ⟨mismatchPayload n ps args, fromCall written ?_⟩
  intro b ls
  unfold callTy
  refine reportsResolved (cx := ⟨sc, programInv sc, b, ls⟩) found ?_
  have noExtra := genericArgs (sc := sc) (c := c) (i := i) nonempty
  unfold ps at bad
  simp only [ordinary, Bool.false_and, Bool.false_eq_true, ↓reduceIte, spec, noExtra, kindMismatch,
    actual, bad]
  exact reportChecked

theorem direct_checks {u : Modules.BoundUnit} (encoding : ArgumentEncoding) (unit : Selection.InUnit u sc) :
    DirectChecks sc (argumentFaults sc) := by
  intro i c written
  refine ⟨fun _ => exchange_mem written, extra_mem written, ?_⟩
  intro ref xs ks target expected wrong generic
  simp only [TargetOf] at target
  split at target
  · obtain ⟨_, _, impossible⟩ := target
    cases impossible
  · obtain ⟨_, _, _, _, _, _, _, _, _, impossible⟩ := target
    cases impossible
  next m f d found =>
    obtain ⟨args, read, eq⟩ := target
    cases eq
    simp only [found, ne_eq, Option.some.injEq] at generic
    exact source_mem encoding unit written found read expected wrong generic
  next name found =>
    obtain ⟨_, args, read, eq⟩ := target
    cases eq
    cases exchange : sc.l3.exchange name with
    | true =>
      have empty : ks = [] := by
        simpa only [directHeader, exchange, ↓reduceIte, Option.some.injEq] using
          (show some ks = directHeader sc (.prel name) from expected.symm)
      have supplied : c.targs ≠ [] := by
        intro no
        rw [no] at read
        cases read
        exact wrong empty.symm
      simp only [exchange, ↓reduceIte]
      exact ⟨exchangeFault c name, exchange_mem written found exchange supplied, rfl, rfl⟩
    | false =>
      simp only [found, exchange, Bool.false_eq_true, ↓reduceIte] at generic ⊢
      exact prelude_mem encoding written found read expected wrong exchange generic
  · contradiction

end Kernel.L3.ApplicationReports
