import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block G (#820): the statements the frame invariant gives

The proofs of `ConsumedNotReused`, `ValidReferenceExists`,
`HeaderSummaryCovers`, `StaticValidityIsRefValid`,
`ResolveAgreesWithConcretize`, `NoHoleObserved`, `RangeLenIsDifference`,
`NoReferenceInValues`, `ReleaseFixedPerEdge` and `ReleaseWalkOrder`, each a
theorem of namespace `Kernel` whose type is the statement, or that statement
under `FramesAgree`, listed in `Whitefoot/theorems.txt` under this file. Each
may take `FramesAgree` as a premise, and block B's statements.
`research/investigations/spec-redesign/LEAN-L4.md` gives the blocks and what
each may take as a premise.
-/

namespace Kernel

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## The running frame agrees -/

/-- At a running frame of a realized run, the frame agrees with the analysis's
state on entry to its node, with no place exempt. -/
theorem frameAgrees_running (hF : FramesAgree) {R : Realized C P Ty} {m : Machine P} {st : Strand P}
    {f : Frame P} {fn j : Nat} (hr : R.runs m st f fn j) {b : Body Ty} {a : AState Ty}
    (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    frameAgrees R.tc (R.val m f) m.store m.trace b f.act [] a = true := by
  obtain ⟨hp, ⟨s, hrun⟩, hnode⟩ := hr
  obtain ⟨_, hstacks⟩ := hF C P Ty R m hp
  obtain ⟨_, hend, hs, _, _, rest, hfr⟩ := hrun
  have hstack := hstacks hend s st hs
  rw [hfr] at hstack
  simp only [Realized.StackAgrees] at hstack
  obtain ⟨⟨fn', j', b', a', hn', hb', ha', hag⟩, _⟩ := hstack
  rw [hnode] at hn'
  simp only [Option.some.injEq, Prod.mk.injEq] at hn'
  obtain ⟨rfl, rfl⟩ := hn'
  rw [hb] at hb'
  rw [ha] at ha'
  simp only [Option.some.injEq] at hb' ha'
  subst hb' ha'
  exact hag

/-- What the frame invariant says of a reference variable the state holds
valid: it holds a reference one of its locations selects, to places that
exist, valid by the trace, of its declared type's shape. -/
theorem holder_of_frameAgrees {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace : History}
    {b : Body Ty} {act : ActId} {holes : List Place} {a : AState Ty} {h : Holder Ty}
    (hag : frameAgrees tc val store trace b act holes a = true) (hm : h ∈ a.holders) (hv : h.invalid = none) :
    ∃ held ts, store.root? (.binding act h.name) = some held ∧ held.targets = some ts ∧
      h.targets.any (fun l => locHolds tc val store act l ts held.base) = true ∧
      ts.all store.placeExists = true ∧ refValid trace (.binding act h.name) = true ∧
      heldFits tc store holes b h.name held = true := by
  unfold frameAgrees at hag
  simp only [Bool.and_eq_true, List.all_eq_true] at hag
  have hx := hag.2 h hm
  rw [hv] at hx
  simp only [Option.isSome_none, Bool.false_or] at hx
  revert hx
  cases hr : store.root? (.binding act h.name) with
  | none => simp
  | some held =>
    cases ht : held.targets with
    | none => simp
    | some ts =>
      intro hx
      simp only [Bool.and_eq_true] at hx
      exact ⟨held, ts, rfl, ht, hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩

/-- A reference variable the static judgment holds valid on entry to a node
is a holder of the analysis's state there with no invalidating event. -/
theorem staticValid_holder {R : Realized C P Ty} {fn j : Nat} {an : Analysis Ty} {r : String}
    (han : R.analysis fn = some an) (hv : staticValid an j r = true) :
    ∃ b a h, R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧ h ∈ a.holders ∧ h.name = r ∧
      h.invalid = none := by
  unfold Realized.analysis at han
  cases hb : R.prog[fn]? with
  | none => rw [hb] at han; simp at han
  | some b =>
    rw [hb] at han
    simp only [Option.map_some, Option.some.injEq] at han
    subst han
    unfold staticValid at hv
    cases hs : (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? with
    | none => simp [hs] at hv
    | some o =>
      cases o with
      | none => simp [hs] at hv
      | some a =>
        simp only [hs, Option.bind_some, id] at hv
        cases hh : a.holders.find? (·.name == r) with
        | none => simp [hh] at hv
        | some h =>
          simp only [hh] at hv
          refine ⟨b, a, h, rfl, Realized.stateAt_of hb hs, List.mem_of_find?_eq_some hh, ?_, ?_⟩
          · have := List.find?_some hh
            simpa using this
          · simpa using hv

/-- A location that holds a reference selects each of its places. -/
theorem locHolds_concretizesB {tc : TypeCells Ty} {val : Valuation} {store : Store} {act : ActId}
    {l : Loc Ty} {ts : List Place} {base : Option Place} (h : locHolds tc val store act l ts base = true) :
    ∀ q ∈ ts, concretizesB tc val store act l q = true := by
  intro q hq
  cases l with
  | path p =>
    unfold locHolds at h
    unfold concretizesB
    cases hc : concretize tc val store act p with
    | none => rw [hc] at h; simp at h
    | some sel =>
      rw [hc] at h
      cases sel with
      | one q' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1] at hq
        simp only [List.mem_singleton] at hq
        subst hq
        simp [Sel.places]
      | elems b es =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1] at hq
        simp [Sel.places, hq]
  | cover a t s =>
    unfold locHolds at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.1 q hq

/-! ## The statements -/

/-- REF-2, line 3: every place a reference the judgment holds valid selects
exists, by the frame invariant's clause on valid references. -/
theorem validReferenceExists_of_framesAgree (hF : FramesAgree) : ValidReferenceExists := by
  intro C P Ty _ _ R m st f fn j hr an r han hv q hq
  obtain ⟨b, a, h, hb, ha, hm, hname, hinv⟩ := staticValid_holder han hv
  obtain ⟨held, ts, hroot, hts, _, hex, _, _⟩ := holder_of_frameAgrees (frameAgrees_running hF hr hb ha) hm hinv
  rw [hname] at hroot
  unfold heldTargets at hq
  rw [hroot] at hq
  simp only [Option.bind_some, hts, Option.getD_some] at hq
  simp only [List.all_eq_true] at hex
  exact hex q hq

/-- REF-2, line 1: a reference the static judgment holds valid is valid by
the trace, by the frame invariant's clause on valid references. -/
theorem staticValidityIsRefValid_of_framesAgree (hF : FramesAgree) : StaticValidityIsRefValid := by
  intro C P Ty _ _ R m st f fn j hr an r han hv
  obtain ⟨b, a, h, hb, ha, hm, hname, hinv⟩ := staticValid_holder han hv
  obtain ⟨_, _, _, _, _, _, hvalid, _⟩ := holder_of_frameAgrees (frameAgrees_running hF hr hb ha) hm hinv
  rw [hname] at hvalid
  exact hvalid

/-- REF-1, lines 11 to 15: at a loop header, each place a reference the
header's description holds valid selects lies under one of its locations, by
the frame invariant's clause on valid references. -/
theorem headerSummaryCovers_of_framesAgree (hF : FramesAgree) : HeaderSummaryCovers := by
  intro C P Ty _ _ R m st f fn h hr b a hb _ ha hd hdm hdv q hq
  obtain ⟨held, ts, hroot, hts, hany, _, _, _⟩ := holder_of_frameAgrees (frameAgrees_running hF hr hb ha) hdm hdv
  unfold heldTargets at hq
  rw [hroot] at hq
  simp only [Option.bind_some, hts, Option.getD_some] at hq
  obtain ⟨l, hl, hlh⟩ := List.any_eq_true.mp hany
  exact ⟨l, hl, locHolds_concretizesB hlh q hq⟩

/-- REF-3: every reference a realized step writes into a root is a binding of
the step's own activation (`refBindMatches`). -/
theorem noReferenceInValues : NoReferenceInValues := by
  intro C P Ty _ _ R m st f fn j hr store evs ctl hres r ts base hmem
  obtain ⟨hp, ⟨s, hrun⟩, _⟩ := hr
  unfold Realized.premises RunPremises at hp
  obtain ⟨hreal, _⟩ := hp
  obtain ⟨_, _, _, hrz⟩ := realizes_at hreal hrun
  unfold Realized.result at hres
  rw [hres] at hrz
  obtain ⟨c, st0, node, _, _, hleaves⟩ := stepRealizes_ok hrz
  unfold stepLeaves at hleaves
  simp only [Bool.and_eq_true] at hleaves
  have hrb := hleaves.1.1.1.1.1
  unfold refBindsMatch at hrb
  simp only [List.all_eq_true] at hrb
  have hx := hrb _ hmem
  simp only at hx
  cases r with
  | binding a x =>
    unfold refBindMatches at hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    exact ⟨x, by rw [hx.1]⟩
  | _ => simp [refBindMatches] at hx

end

end Kernel
