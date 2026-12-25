import Whitefoot.FirstCaseProof.DivisorRead
import Whitefoot.FactsStep
import Whitefoot.FirstCaseState
import Whitefoot.OpJudgments
import Whitefoot.WalkChoice

/-!
# The division as judged (part L14)

OP-17 judges the occurrence of `/` in the started context's block of the
division variants (`FirstCaseDivision.lean`) in the state before its step:
its obligation, the Domain relation of `u64`'s `/` over its operands
(`divRel`, `b != 0`), is derived or it is not [OP-17]. This file reads that
occurrence from the state the variant's symbolic code gives the division's
point (`divisionSiteAt`): the first application of `/` on an edge from the
point, in the point's state with the acts before it on that edge. Part L9's
one derivation is stood in for by `stateDerive`, which derives a comparison
of an operand with an integer where the state states it, under no
condition, of that operand's value, and nothing else.

`DeriveSoundAt` is one reading of the obligation on the machine, for both
variants: where it is derived, no strand of any execution, under any
environment with every order open, that executes the division's row next is
stopped because the row's Domain fails.

- `UnguardedDivisionRefused` (proved): on the unguarded variant a schedule
  reaches the started context ready at the division and stopped there by
  the Domain, so no derivation for which `DeriveSoundAt` holds derives the
  obligation, and OP-17 rejects the occurrence under every one.
- `GuardedDivisionDerived` (proved in `FirstCaseProof/DivisionClosure.lean`):
  OP-17 accepts the guarded variant's
  occurrence under the stand-in, and `DeriveSoundAt` holds of the stand-in
  there. `divisionSafe_of_covered`, for any code, gives that soundness from
  cover: the state at the division states that the value read of the
  divisor's version is not 0 and not negative (`divisorGuarded`), and that the
  binding the row reads the divisor through still refers to that version's
  root (`bindingRefers`). Cover makes both facts true of the store, which
  holds that version's content where the row reads the divisor, and #1257's
  `DivisionStuckOnlyAtZero` says the step is stopped by the Domain only where
  the divisor is 0 or, for a signed type, -1. It reads neither `GuardedDivisionSafe` nor any walk of the
  variant. The guarded variant's cover is the facts closure's (part L8), so
  the statement is proved with it.

Two things are not proved: that part L9's one derivation derives the
guarded variant's obligation, which `stateDerive` stands for, and that the
theory step finds no state of the variants contradictory.
-/

namespace Kernel

open ReadyArrivalsProof

/-! ## The occurrence, read from the state -/

/-- Part L8's symbolic code of a source of the first case's kind under its
rows' parameters: the first case's (`firstCaseSym`) and each division
variant's. -/
def codeSym (c : SourceCodeK) : SrcCode firstCaseStateSetting :=
  srcCode c.params (stateParamsOf c.params c.source) c.source

/-- The acts before the first application of the row spelled `row` in
`acts`, with that application's operands. -/
def actsBeforeRow {σ : StateSetting} (row : String) : List (Act σ) → Option (List (Act σ) × List String)
  | [] => none
  | a :: rest =>
    let later := (actsBeforeRow row rest).map fun (pre, xs) => (a :: pre, xs)
    match a with
    | .row _ r args _ => if (rowKeyParts r).1 == row then some ([], args) else later
    | _ => later

/-- The acts of each edge of a symbolic code from point `p`: a step's, a join
input's, a loop header's entering edge's, the acts before a call, and a
local invariant's. -/
def SrcCode.actsFrom {σ : StateSetting} (sym : SrcCode σ) (p : SPt) : List (List (Act σ)) :=
  sym.table.flatMap fun (_, into) =>
    match into with
    | .entry _ => []
    | .step q acts => if q == p then [acts] else []
    | .join _ _ inputs => inputs.filterMap fun (q, acts) => if q == p then some acts else none
    | .header q acts _ => if q == p then [acts] else []
    | .continuation q before _ _ => if q == p then [before] else []
    | .invariant q acts _ _ => if q == p then [acts] else []

/-- Whether two terms are one operand: one name, or integer literals of one
value. -/
def Term.sameOperand : Term → Term → Bool
  | .name x, .name y => x == y
  | .lit _ _ z, .lit _ _ z' => z == z'
  | _, _ => false

/-- Whether a fact of a state, under no condition, compares the value `x` by
`op` with the integer `k`. -/
def State.statesCmp {σ : StateSetting} (st : State σ) (op : Cmp) (x : String) (k : Int) : Bool :=
  st.facts.any fun f =>
    f.plain &&
      match f.stated with
      | .rel (.cmp op' (.name y) (.lit _ _ k')) => op' == op && y == x && k' == k
      | _ => false

/-- The position of the operand a row's relation names `x` (`opdName`). -/
def opdIndex? (x : String) : Option Nat := [0, 1, 2].find? (opdName · == x)

/-- A stand-in for part L9's one derivation at an occurrence whose operands
are the terms `opds` of state `st`: a comparison of an operand with an
integer is derived where the state states it, under no condition, of that
operand's value; nothing else is derived. -/
def stateDerive {σ : StateSetting} (st : State σ) (opds : List Term) : Rel → DerivedAs
  | .cmp op (.name a) (.lit _ _ k) =>
    match (opdIndex? a).bind fun i => opds[i]? with
    | some (.name x) => if st.statesCmp op x k then .derived else .unproved
    | _ => .unproved
  | _ => .unproved

/-- Whether state `st` holds, under no condition, the positive domain atom
of the row spelled `q` over the operands `opds` [REL-1]. -/
def stateHasFact {σ : StateSetting} (st : State σ) (q : String) (opds : List Term) : Bool :=
  st.facts.any fun f =>
    f.plain &&
      match f.stated, opds with
      | .rel (.defined q' a b), [x, y] => q' == q && a.sameOperand x && b.sameOperand y
      | _, _ => false

/-- What OP-17 reads at an occurrence of `/`: its operands' integer type,
each operand's value where the state before its step holds it as one value,
and the stand-in derivation and fact test in that state. -/
structure DivisionSite where
  ty : IntTy
  consts : List (Option Owned)
  derive : Rel → DerivedAs
  hasFact : Bool

/-- The occurrence of `/` at two operands of type `t`, with each operand's
value where the state holds it as one value. -/
def divOccurrence (t : IntTy) (consts : List (Option Owned)) : Occurrence :=
  { op := .div, tys := [t.ty, t.ty], ctx := { tys := [t.ty, t.ty] }, consts }

/-- The occurrence a site describes. -/
def DivisionSite.occ (d : DivisionSite) : Occurrence := divOccurrence d.ty d.consts

/-- The integer type state `st` gives the value `x`. -/
def intTyIn (st : State firstCaseStateSetting) (x : String) : Option IntTy :=
  match ((st.tyOf x).bind MT.ownedTy?).bind NumTy.ofTy? with
  | some (.int t) => some t
  | _ => none

/-- The site of `/` at point `pt` of a symbolic code: the first application
of `/` on an edge from the point, read in the point's state with the acts
before it on that edge, its operands' type the first operand's. -/
def divisionSiteAt (sym : SrcCode firstCaseStateSetting)
    (derives : State firstCaseStateSetting → Obligation → Bool) (pt : SourcePt) : Option DivisionSite :=
  match stateAt sym derives (SPt.of pt), (sym.actsFrom (SPt.of pt)).findSome? (actsBeforeRow "/") with
  | some st, some (pre, args) =>
    let st' := st.applyAll pre
    let names := args.map st'.canon
    match names.head?.bind (intTyIn st') with
    | some t =>
      let opds := names.map st'.termOf
      some { ty := t,
             consts := names.map fun x =>
               (constantOf st' (st'.termOf x)).map fun z => Owned.int t.bits t.signed z,
             derive := stateDerive st' opds,
             hasFact := stateHasFact st' Op.divDefined.spelling opds }
    | none => none
  | _, _ => none

/-! ## The obligation on the machine, and the statements -/

/-- The obligation of `/` at type `t`, derived by `derive` or held as a fact
(`hasFact`), is sound at point `pt` of code `c`: then no strand of any
execution, under any environment with every order open, that executes the
row at `pt` next is stopped because `/`'s Domain fails there. -/
def DeriveSoundAt (c : SourceCodeK) (pt : SourcePt) (t : IntTy) (derive : Rel → DerivedAs) (hasFact : Bool) :
    Prop :=
  derive (divRel t) = .derived ∨ hasFact = true →
    ∀ (env : Env) (ms : List (Machine SourcePt)), Execution c env.unordered ms →
      ∀ m ∈ ms, ∀ s f, Ready m s f → f.point = pt →
        stepStrand c env.unordered m s ≠ .stop (.stuck divisionDomainFails)

/-- The guarded variant's occurrence of `/`, read from its state at the
division, is accepted by OP-17 under the stand-in derivation of that state,
and that derivation is sound there. -/
def GuardedDivisionDerived : Prop :=
  ∃ d, divisionSiteAt (codeSym guardedDivisionCode) firstCaseDerives divisionPoint = some d ∧
    judgeOp17 (Inventory.of []) [] d.derive d.hasFact d.occ = .accept ∧
    DeriveSoundAt guardedDivisionCode divisionPoint .u64 d.derive d.hasFact

/-- The unguarded variant's occurrence of `/`, read from its state at the
division, is rejected by OP-17 under every derivation and fact test that is
sound there. -/
def UnguardedDivisionRefused : Prop :=
  ∃ d, divisionSiteAt (codeSym unguardedDivisionCode) firstCaseDerives divisionPoint = some d ∧
    ∀ derive hasFact, DeriveSoundAt unguardedDivisionCode divisionPoint .u64 derive hasFact →
      judgeOp17 (Inventory.of []) [] derive hasFact d.occ ≠ .accept

/-! ## OP-17 at the occurrence -/

/-- OP-17 accepts an occurrence of `u64`'s `/` whose operands are not all
constant only where the Domain relation is derived or held as a fact. -/
theorem accepts_divOccurrence {inv : Inventory} {derive : Rel → DerivedAs} {hasFact : Bool}
    {cs : List (Option Owned)} (hc : cs.all Option.isSome = false)
    (h : judgeOp17 inv [] derive hasFact (divOccurrence .u64 cs) = .accept) :
    derive (divRel .u64) = .derived ∨ hasFact = true := by
  have hsel : (divOccurrence .u64 cs).op.select? inv [] (divOccurrence .u64 cs).targs
      (divOccurrence .u64 cs).tys = some (rowDiv, IntTy.u64.ty) := rfl
  obtain ⟨ob, hob⟩ : ∃ ob, obligationOf rowDiv (divOccurrence .u64 cs) = some ob := ⟨_, rfl⟩
  have hcd : constDomain rowDiv (divOccurrence .u64 cs) = none := by
    simp only [constDomain, divOccurrence, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hos : occurrenceStands [] derive hasFact rowDiv (divOccurrence .u64 cs) =
      obligationStands derive hasFact (.rel (divRel .u64)) none := by
    rw [← hcd]
    rfl
  unfold judgeOp17 at h
  rw [hsel] at h
  simp only [hob, hos] at h
  cases hasFact with
  | true => exact Or.inr rfl
  | false =>
    left
    cases hd : derive (divRel .u64) <;> simp_all [obligationStands]

/-! ## The guard's facts give the divisor -/

section Guard

variable {σ : StateSetting}

/-- The version a node reads whole, where it is the read of a version along
no path. -/
def readWholeOf? : NodeKind → Option String
  | .val (.read u []) => some u
  | _ => none

/-- Whether the first node named `x` of `ns` reads the version `ver` whole,
and no node named `ver` comes before it. -/
def readsWhole : List (SNode σ) → String → String → Bool
  | [], _, _ => false
  | n :: ns, x, ver =>
    if x == n.name then readWholeOf? n.kind == some ver && !(ver == x)
    else !(ver == n.name) && readsWhole ns x ver

/-- The contents `evalAll` gives the nodes `ns`, each node's from the older
ones, its types read by `T`. -/
abbrev contentsOf (σ : StateSetting) (v : SValuation) (T : String → Option σ.Ty) (ns : List (SNode σ)) :
    List (String × Option Held) :=
  ns.foldr (fun n memo => (n.name, evalNode σ v memo T n) :: memo) []

theorem readWholeOf?_eq {k : NodeKind} {ver : String} (h : readWholeOf? k = some ver) :
    k = .val (.read ver []) := by
  unfold readWholeOf? at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · contradiction

theorem contentIn_cons (x : String) (h : Option Held) (memo : List (String × Option Held)) (y : String) :
    contentIn ((x, h) :: memo) y = if y == x then h else contentIn memo y := by
  unfold contentIn
  simp only [List.lookup]
  cases hyx : (y == x) <;> simp

/-- A node that reads a version whole holds that version's content. -/
theorem evalNode_readWhole {v : SValuation} {memo : List (String × Option Held)} {T : String → Option σ.Ty}
    {n : SNode σ} {ver : String} (hk : readWholeOf? n.kind = some ver) {w : Owned}
    (h : evalNode σ v memo T n = some (.owned w)) : contentIn memo ver = some (.owned w) := by
  obtain ⟨name, kind, ty⟩ := n
  have hk' := readWholeOf?_eq hk
  simp only at hk'
  subst hk'
  change (contentIn memo ver).filter (fun t => inTypeRange σ t ty) = some (.owned w) at h
  cases hc : contentIn memo ver with
  | none => simp [hc, Option.filter] at h
  | some hv =>
    cases ht : inTypeRange σ hv ty with
    | false => simp [hc, Option.filter, ht] at h
    | true => simpa [hc, Option.filter, ht] using h

/-- Where the first node named `x` reads the version `ver` whole, `x` holds
an owned value only where `ver` holds it. -/
theorem readsWhole_content {v : SValuation} {T : String → Option σ.Ty} :
    ∀ (ns : List (SNode σ)) {x ver : String} {w : Owned}, readsWhole ns x ver = true →
      contentIn (contentsOf σ v T ns) x = some (.owned w) →
        contentIn (contentsOf σ v T ns) ver = some (.owned w)
  | [], _, _, _, h, _ => by simp [readsWhole] at h
  | n :: ns, x, ver, w, h, hx => by
    have e : contentsOf σ v T (n :: ns) =
        (n.name, evalNode σ v (contentsOf σ v T ns) T n) :: contentsOf σ v T ns := rfl
    rw [e, contentIn_cons] at hx
    rw [e, contentIn_cons]
    simp only [readsWhole] at h
    cases hxn : (x == n.name) with
    | true =>
      simp only [hxn, ↓reduceIte, Bool.and_eq_true] at h hx
      obtain ⟨hk, hvx⟩ := h
      have hk' : readWholeOf? n.kind = some ver := by simpa using hk
      have hc := evalNode_readWhole hk' hx
      have hxeq : x = n.name := by simpa using hxn
      have hvx' : (ver == x) = false := by simpa using hvx
      have hvn : (ver == n.name) = false := by rw [← hxeq]; exact hvx'
      simp only [hvn, Bool.false_eq_true, ↓reduceIte]
      exact hc
    | false =>
      simp only [hxn, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h hx
      obtain ⟨hvn, hr⟩ := h
      have hvn' : (ver == n.name) = false := by simpa using hvn
      simp only [hvn', Bool.false_eq_true, ↓reduceIte]
      exact readsWhole_content ns hr hx

/-- A frame lookup gives the value's content when the value has one.
Without this premise the frame may supply the type's default. -/
theorem frameOf_lookup {st : State σ} {memo : List (String × Option Held)} {entry now : Store}
    {hist : σ.History} {x : String} {e : RootEntry σ.toRelSetting}
    (h : (frameOf σ st memo entry now hist).lookup x = some e)
    (existsContent : (contentIn memo x).isSome = true) : contentIn memo x = some e.held := by
  unfold RelFrame.lookup frameOf at h
  have hname := List.find?_some h
  obtain ⟨n, _, hn⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some h)
  cases hk : n.kind with
  | ver _ => simp [frameEntry, hk] at hn
  | val _ =>
    cases hc : frameHeld σ memo n with
    | none => simp [frameEntry, hk, hc] at hn
    | some held =>
      simp [frameEntry, hk, hc] at hn
      subst hn
      have hx : n.name = x := by simpa using hname
      rw [← hx] at existsContent ⊢
      cases hm : contentIn memo n.name with
      | none => simp [hm] at existsContent
      | some _ => simpa only [frameHeld, hm] using hc

/-- An unconditional type fact requires actual content at its read. -/
theorem FactsHold.readPlain_content {st : State σ} {v : SValuation} {entry now : Store}
    {hist : σ.History} {x : String} (h : FactsHold σ st v entry now hist)
    (hv : st.isVal x = true) (hr : st.readPlain x = true) :
    (contentIn (evalAll σ v st) x).isSome = true := by
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp hr
  simp only [Bool.and_eq_true, Fact.plain] at ok
  obtain ⟨⟨ht, hc, _⟩, hx⟩ := ok
  exact (h f hf (by rw [List.isEmpty_iff.mp hc]; rfl)).2 (by simpa using ht)
    x (List.contains_iff_mem.mp hx) hv

theorem FactsHold.plain {st : State σ} {v : SValuation} {entry now : Store}
    {hist : σ.History} (h : FactsHold σ st v entry now hist) {f : Fact} (hf : f ∈ st.facts)
    (hp : f.plain = true) :
    Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) f.stated := by
  simp only [Fact.plain, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hp
  exact (h f hf (by rw [hp.1]; rfl)).1 (by simp [Fact.Selected, hp.2])

end Guard

/-- A machine value that a relation reads as an integer is an integer. -/
theorem Val.ofOwned_eq_int {v : Owned} {z : Int} (h : Val.ofOwned v = .int z) : ∃ b s, v = .int b s z := by
  unfold Val.ofOwned at h
  split at h
  · simp only [Val.int.injEq] at h
    subst h
    exact ⟨_, _, rfl⟩
  · contradiction

/-- A comparison with an integer literal on its right that holds compares
an integer value. -/
theorem evalRel_cmp_lit_right {σ : RelSetting} {f : RelFrame σ} {op : Cmp} {a : Term} {bits : Nat}
    {sg : Bool} {k : Int} (h : evalRel σ f (.cmp op a (.lit bits sg k)) = some true) :
    ∃ x, evalVal σ f a = some (.int x) ∧ op.eval x k = true := by
  have hl : evalVal σ f (.lit bits sg k) = some (.int k) := by simp [evalVal]
  simp only [evalRel, hl] at h
  cases ha : evalVal σ f a with
  | none => simp [ha] at h
  | some va =>
    cases va with
    | int x =>
      simp only [ha, Option.some.injEq] at h
      exact ⟨x, rfl, h⟩
    | other v => simp [ha] at h

/-- A comparison with an integer literal on its left that holds compares an
integer value. -/
theorem evalRel_cmp_lit_left {σ : RelSetting} {f : RelFrame σ} {op : Cmp} {b : Term} {bits : Nat}
    {sg : Bool} {k : Int} (h : evalRel σ f (.cmp op (.lit bits sg k) b) = some true) :
    ∃ y, evalVal σ f b = some (.int y) ∧ op.eval k y = true := by
  have hl : evalVal σ f (.lit bits sg k) = some (.int k) := by simp [evalVal]
  simp only [evalRel, hl] at h
  cases hb : evalVal σ f b with
  | none => simp [hb] at h
  | some vb =>
    cases vb with
    | int y =>
      simp only [hb, Option.some.injEq] at h
      exact ⟨y, rfl, h⟩
    | other v => simp [hb] at h

/-- In the first case's setting, which names no constant, a name a relation
reads as an integer is a root of the frame holding an integer. -/
theorem evalVal_name_firstCase {f : RelFrame firstCaseStateSetting.toRelSetting} (hb : f.bound = []) {x : String}
    {z : Int} (h : evalVal firstCaseStateSetting.toRelSetting f (.name x) = some (.int z)) :
    ∃ e, f.lookup x = some e ∧ ∃ b s, e.held = .owned (.int b s z) := by
  simp only [evalVal, hb, List.lookup] at h
  cases hl : f.lookup x with
  | none =>
    simp only [hl] at h
    have hk : firstCaseStateSetting.toRelSetting.constant x = none := rfl
    simp [constRead, hk] at h
  | some e =>
    simp only [hl] at h
    refine ⟨e, rfl, ?_⟩
    cases hh : e.held with
    | owned v =>
      simp only [hh, Option.some.injEq] at h
      obtain ⟨b, s, hv⟩ := Val.ofOwned_eq_int h
      exact ⟨b, s, by rw [hv]⟩
    | ref _ => simp [hh] at h
    | range _ _ => simp [hh] at h

/-- The integer a fact compares a name with, where it is not equal to 0. -/
def neZeroOf? : Stated → Option String
  | .rel (.cmp .ne (.name y) (.lit _ _ k)) => if k = 0 then some y else none
  | _ => none

/-- The name a fact bounds below by a nonnegative integer. -/
def nonnegOf? : Stated → Option String
  | .rel (.cmp .le (.lit _ _ k) (.name y)) => if 0 ≤ k then some y else none
  | _ => none

theorem neZeroOf?_eq {s : Stated} {x : String} (h : neZeroOf? s = some x) :
    ∃ b sg, s = .rel (.cmp .ne (.name x) (.lit b sg 0)) := by
  unfold neZeroOf? at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      rename_i hk
      subst hk
      exact ⟨_, _, rfl⟩
    · contradiction
  · contradiction

theorem nonnegOf?_eq {s : Stated} {x : String} (h : nonnegOf? s = some x) :
    ∃ b sg k, 0 ≤ k ∧ s = .rel (.cmp .le (.lit b sg k) (.name x)) := by
  unfold nonnegOf? at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      rename_i hk
      exact ⟨_, _, _, hk, rfl⟩
    · contradiction
  · contradiction

/-- The divisor is a whole read of an ordinary root, with an unconditional
type fact and unconditional facts that it is nonzero and nonnegative.
For a formal referent, agreement could cover just part of its contents. -/
def divisorGuarded (st : State firstCaseStateSetting) (root : String) : Bool :=
  (st.formal? root).isNone &&
  match st.rootVer root with
  | some ver =>
    st.facts.any fun f =>
      f.plain &&
        match neZeroOf? f.stated with
        | some x =>
          st.isVal x && st.readPlain x && readsWhole st.nodes x ver &&
            st.facts.any fun g => g.plain && nonnegOf? g.stated == some x
        | none => false
  | none => false

theorem mem_of_rootLookup {β : Type} {a : String} {b : β} :
    ∀ {l : List (String × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (k, c) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      have : a = k := by simpa using hk
      subst this
      simp
    · exact List.mem_cons.mpr (Or.inr (mem_of_rootLookup h))

theorem divisorGuarded_spec {st : State firstCaseStateSetting} {root : String}
    (h : divisorGuarded st root = true) :
    st.formal? root = none ∧
    ∃ ver x, (root, ver) ∈ st.roots ∧ st.isVal x = true ∧ st.readPlain x = true ∧
      readsWhole st.nodes x ver = true ∧
      (∃ f ∈ st.facts, f.plain = true ∧ ∃ b sg, f.stated = .rel (.cmp .ne (.name x) (.lit b sg 0))) ∧
      (∃ g ∈ st.facts, g.plain = true ∧ ∃ b sg k, 0 ≤ k ∧ g.stated = .rel (.cmp .le (.lit b sg k) (.name x))) := by
  unfold divisorGuarded at h
  obtain ⟨ordinary, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Option.isNone_iff_eq_none.mp ordinary, ?_⟩
  split at h
  · rename_i ver hver
    obtain ⟨f, hf, hfb⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hfb
    obtain ⟨hc, hm⟩ := hfb
    split at hm
    · rename_i x hx
      simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨⟨hv, hread⟩, hr⟩, hg⟩ := hm
      obtain ⟨g, hg', hgb⟩ := List.any_eq_true.mp hg
      simp only [Bool.and_eq_true] at hgb
      obtain ⟨hgc, hgx⟩ := hgb
      have hgx' : nonnegOf? g.stated = some x := by simpa using hgx
      exact ⟨ver, x, mem_of_rootLookup hver, hv, hread, hr, ⟨f, hf, hc, neZeroOf?_eq hx⟩,
        ⟨g, hg', hgc, nonnegOf?_eq hgx'⟩⟩
    · contradiction
  · contradiction

section Refers

variable {σ : StateSetting}

/-- The root the first node named `x` of `ns` refers to, where that node is a
reference to a whole root that no capture maps. -/
def refersWhole? : List (SNode σ) → String → Option String
  | [], _ => none
  | n :: ns, x =>
    if x == n.name then
      match n.kind with
      | .val (.ref [t]) => if t.capture == .plain && t.projection.isNone && t.path.isEmpty then some t.root else none
      | _ => none
    else refersWhole? ns x

/-- The root the version `ver` refers to, where the first node of that name
holds a value that `refersWhole?` gives a root. -/
def versionRefers? : List (SNode σ) → String → Option String
  | [], _ => none
  | n :: ns, ver =>
    if ver == n.name then
      match n.kind with
      | .ver (.value x) => refersWhole? ns x
      | _ => none
    else versionRefers? ns ver

theorem filter_content {o : Option Held} {p : Held → Bool} {h : Held} (e : o.filter p = some h) : o = some h := by
  cases o with
  | none => simp [Option.filter] at e
  | some x =>
    cases hp : p x with
    | false => simp [Option.filter, hp] at e
    | true => simpa [Option.filter, hp] using e

theorem refersWhole?_content {v : SValuation} {T : String → Option σ.Ty} :
    ∀ (ns : List (SNode σ)) {x root : String} {h : Held}, refersWhole? ns x = some root →
      contentIn (contentsOf σ v T ns) x = some h → ∃ p ks, v.place root = some p ∧ h = .ref p ks
  | [], _, _, _, hr, _ => by simp [refersWhole?] at hr
  | n :: ns, x, root, h, hr, hx => by
    have e : contentsOf σ v T (n :: ns) =
        (n.name, evalNode σ v (contentsOf σ v T ns) T n) :: contentsOf σ v T ns := rfl
    rw [e, contentIn_cons] at hx
    simp only [refersWhole?] at hr
    cases hxn : (x == n.name) with
    | false =>
      simp only [hxn, Bool.false_eq_true, ↓reduceIte] at hr hx
      exact refersWhole?_content ns hr hx
    | true =>
      simp only [hxn, ↓reduceIte] at hr hx
      obtain ⟨name, kind, ty⟩ := n
      simp only at hr hx
      split at hr
      · rename_i t
        split at hr
        · rename_i plain
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at plain
          obtain ⟨⟨hc, hp⟩, hpath⟩ := plain
          simp only [Option.some.injEq] at hr
          subst hr
          have hx' : nodeContent σ v (contentsOf σ v T ns) T ⟨name, .val (.ref [t]), ty⟩ = some h :=
            filter_content hx
          dsimp only [nodeContent] at hx'
          split at hx'
          · rename_i t' found
            have ht : t' = t := by simpa using List.mem_of_find?_eq_some found
            subst ht
            simp only [hc, hp, hpath, Capture.isRun, Capture.mode?, Capture.isSaved, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte, bne_self_eq_false] at hx'
            split at hx'
            · rename_i p w ty' place _ _
              simp only [walkPath, Option.map_some, Option.some.injEq, List.append_nil] at hx'
              exact ⟨p, _, place, hx'.symm⟩
            · contradiction
          · contradiction
        · contradiction
      · contradiction

theorem versionRefers?_content {v : SValuation} {T : String → Option σ.Ty} :
    ∀ (ns : List (SNode σ)) {ver root : String} {h : Held}, versionRefers? ns ver = some root →
      contentIn (contentsOf σ v T ns) ver = some h → ∃ p ks, v.place root = some p ∧ h = .ref p ks
  | [], _, _, _, hr, _ => by simp [versionRefers?] at hr
  | n :: ns, ver, root, h, hr, hx => by
    have e : contentsOf σ v T (n :: ns) =
        (n.name, evalNode σ v (contentsOf σ v T ns) T n) :: contentsOf σ v T ns := rfl
    rw [e, contentIn_cons] at hx
    simp only [versionRefers?] at hr
    cases hxn : (ver == n.name) with
    | false =>
      simp only [hxn, Bool.false_eq_true, ↓reduceIte] at hr hx
      exact versionRefers?_content ns hr hx
    | true =>
      simp only [hxn, ↓reduceIte] at hr hx
      obtain ⟨name, kind, ty⟩ := n
      simp only at hr hx
      split at hr
      · exact refersWhole?_content ns hr hx
      · contradiction

end Refers

/-- Whether the state says that the binding `r` still refers to the root
`root`: an ordinary root whose version is a reference to it. -/
def bindingRefers (st : State firstCaseStateSetting) (r root : String) : Bool :=
  (st.formal? r).isNone && (st.rootVer r).any fun ver => versionRefers? st.nodes ver == some root

/-- Where a state says that a binding refers to a root (`bindingRefers`) and
covers an arrival, a reference the arrival's store holds at the binding's
place points to the root's place. -/
theorem bindingRefers_place {st : State firstCaseStateSetting} {r root : String} (hb : bindingRefers st r root = true)
    {a : ArrivalAt firstCaseStateSetting} (hc : Covers firstCaseStateSetting st a) {q p : Place} {ks : List Place}
    (hq : a.place r = some q) (hget : a.store.get? q = some (.ref p ks)) : a.place root = some p := by
  unfold bindingRefers at hb
  obtain ⟨ordinary, hb⟩ := Bool.and_eq_true_iff.mp hb
  rw [Option.isNone_iff_eq_none] at ordinary
  cases hver : st.rootVer r with
  | none => simp [hver] at hb
  | some ver =>
    simp only [hver, Option.any_some, beq_iff_eq] at hb
    obtain ⟨v, _, hplace, _, hroots, _⟩ := hc
    obtain ⟨q', hq', agree⟩ := hroots (r, ver) (mem_of_rootLookup hver)
    simp only at hq' agree
    rw [hq] at hq'
    cases hq'
    simp only [RootAgreement, ordinary] at agree
    have content : contentIn (contentsOf firstCaseStateSetting v st.tyOf st.nodes) ver = some (.ref p ks) :=
      agree.1.symm.trans hget
    obtain ⟨p', ks', hp', heq⟩ := versionRefers?_content st.nodes hb content
    cases heq
    rw [← hplace]
    exact hp'

/-- Where a state is `divisorGuarded` at root `root` and covers an arrival,
the arrival's store holds at the root's place an integer that is neither 0
nor negative. -/
theorem guarded_divisor {st : State firstCaseStateSetting} {root : String} (hg : divisorGuarded st root = true)
    {a : ArrivalAt firstCaseStateSetting} (hc : Covers firstCaseStateSetting st a) :
    ∃ p bits sg z, a.place root = some p ∧ a.store.get? p = some (.owned (.int bits sg z)) ∧ z ≠ 0 ∧ 0 ≤ z := by
  obtain ⟨ordinary, ver, x, hmem, hv, hread, hr,
      ⟨f, hf, hfc, b, sg, hfs⟩, ⟨g, hg', hgc, b', sg', k, hk, hgs⟩⟩ :=
    divisorGuarded_spec hg
  obtain ⟨v, _, _, _, hroots, hfacts⟩ := hc
  obtain ⟨p, hp, hpv⟩ := hroots (root, ver) hmem
  simp only [RootAgreement, ordinary] at hpv
  have h1 := FactsHold.plain hfacts hf hfc
  rw [hfs] at h1
  obtain ⟨z, hz, hne⟩ := evalRel_cmp_lit_right h1
  have h2 := FactsHold.plain hfacts hg' hgc
  rw [hgs] at h2
  obtain ⟨z', hz', hle⟩ := evalRel_cmp_lit_left h2
  rw [hz] at hz'
  simp only [Option.some.injEq, Val.int.injEq] at hz'
  subst hz'
  obtain ⟨e, he, bits, sg2, hh⟩ := evalVal_name_firstCase rfl hz
  have hcx := frameOf_lookup he (FactsHold.readPlain_content hfacts hv hread)
  rw [hh] at hcx
  have hcv := readsWhole_content (v := v) (T := st.tyOf) st.nodes hr hcx
  refine ⟨p, bits, sg2, z, hp, ?_, ?_, ?_⟩
  · rw [hpv.1]
    exact hcv
  · simpa [Cmp.eval] using hne
  · simp only [Cmp.eval, decide_eq_true_eq] at hle
    omega

/-! ## Cover gives the division's soundness -/

/-- In any code whose ready strands are covered by the states of a
symbolic code, where the state at point `pt` is `divisorGuarded` at the
referent root of the binding through which the row at `pt` reads its
divisor and says that the binding still refers to that root, the row being `/`'s of the operation table and the point no
overlap member's, no strand of a machine of an execution, with no copies, that executes that row next is
stopped by its Domain. -/
theorem divisionSafe_of_covered {sym : SrcCode firstCaseStateSetting} {c : SourceCodeK} {env : Env}
    {derives : State firstCaseStateSetting → Obligation → Bool}
    {hist : Array Event → firstCaseStateSetting.History}
    (cov : CoveredRuns firstCaseStateSetting sym c env derives hist sym.joinOf sym.preds sym.opens referentBinding SPt.of)
    {pt : SourcePt} {r : String}
    (hguard : (stateAt sym derives (SPt.of pt)).map (divisorGuarded · (referentName r)) = some true)
    (hsite : referentOperandSite? c.params c.source posInfo pt = some ("/", r))
    (hrefers : (stateAt sym derives (SPt.of pt)).map (bindingRefers · r (referentName r)) = some true)
    (hplain : referentBinding r = none)
    (hpoint : pt.caller = none)
    (hop : ∀ vs, c.params.operation "/" [] vs = tableOperation "/" [] vs)
    {ms : List (Machine SourcePt)} (ex : Execution c env ms) {m : Machine SourcePt} (hm : m ∈ ms)
    (hred : ∀ x ∈ m.strands, x.redirect = [])
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (hpt : f.point = pt) :
    stepStrand c env m s ≠ .stop (.stuck (domainFailureText "/")) := by
  intro stuck
  obtain ⟨w, st, hst, hcov⟩ := covered_of_execution cov ex hm ready
  rw [hpt] at hst
  have hg : divisorGuarded st (referentName r) = true := by
    rw [hst] at hguard
    simpa using hguard
  obtain ⟨p, bits, sg, z, hp, hget, hz0, hzn⟩ := guarded_divisor hg hcov
  obtain ⟨_, st', hs, _⟩ := id ready
  have hsite' : referentOperandSite? c.params c.source posInfo f.point = some ("/", r) := by
    rw [hpt]
    exact hsite
  obtain ⟨t, a, b, hb, hdom, _⟩ :=
    divisionStuckOnlyAtZero c r env m s f st' hop ready hs (hred st' (mem_of_strand? hs)) hsite' stuck
  have hr : bindingRefers st r (referentName r) = true := by
    rw [hst] at hrefers
    simpa using hrefers
  obtain ⟨p', ks, hbind, hheld⟩ := rootHeld_int (referentBinding_referentName r) hb
  have hsame := bindingRefers_place hr hcov (by
    simp [arrivalRead, placesAt, hplain, Frame.readAct, hpt, (SourcePt.reading_plain hpoint).1]) hbind
  rw [hp] at hsame
  cases hsame
  have hget' : m.store.get? p = some (.owned (.int bits sg z)) := hget
  rw [hget'] at hheld
  simp only [Option.some.injEq, Held.owned.injEq, Owned.int.injEq] at hheld
  obtain ⟨_, _, hzb⟩ := hheld
  subst hzb
  have hne1 : z ≠ -1 := by omega
  simp [divDomain, hz0, hne1] at hdom

/-- Where every environment's executions are covered by the states of a
code's own symbolic code, the state at the division is `divisorGuarded`,
and no strand of a machine of them that has not ended has copies, the
obligation at the division is sound whatever derives it. -/
theorem deriveSoundAt_of_covered {c : SourceCodeK} {pt : SourcePt} {r : String}
    {derives : State firstCaseStateSetting → Obligation → Bool}
    {hist : Array Event → firstCaseStateSetting.History}
    (cov : ∀ env : Env,
      CoveredRuns firstCaseStateSetting (codeSym c) c env.unordered derives hist (codeSym c).joinOf
        (codeSym c).preds (codeSym c).opens referentBinding SPt.of)
    (hguard : (stateAt (codeSym c) derives (SPt.of pt)).map (divisorGuarded · (referentName r)) = some true)
    (hsite : referentOperandSite? c.params c.source posInfo pt = some ("/", r))
    (hrefers : (stateAt (codeSym c) derives (SPt.of pt)).map (bindingRefers · r (referentName r)) = some true)
    (hplain : referentBinding r = none)
    (hpoint : pt.caller = none)
    (hop : ∀ vs, c.params.operation "/" [] vs = tableOperation "/" [] vs)
    (hred : ∀ (env : Env) ms, Execution c env.unordered ms → ∀ m ∈ ms, m.ended = none →
      ∀ x ∈ m.strands, x.redirect = [])
    (t : IntTy) (derive : Rel → DerivedAs) (hasFact : Bool) : DeriveSoundAt c pt t derive hasFact := by
  intro _ env ms ex m hm s f ready hpt
  rw [divisionDomainFails_eq]
  exact divisionSafe_of_covered (cov env) hguard hsite hrefers hplain hpoint hop ex hm (hred env ms ex m hm ready.1) ready hpt

/-! ## The unguarded variant -/

/-- Whether the steps of the strands `pre` from the start of `c`, with every
order open, reach a machine where strand `s` executes its row at `pt` next
and that step is stuck at the division's Domain. -/
def readyStuckAt (c : SourceCodeK) (pre : List StrandId) (s : StrandId) (pt : SourcePt) : Bool :=
  match divisionAfter c pre with
  | some m => (readyOf m).any (fun x => x.1 == s && x.2.point == pt) && stuckFor c m s divisionDomainFails
  | none => false

/-- The machine the steps of the strands `ss` reach from the newest machine
of an execution is the newest of another. -/
theorem execution_of_stepsAlong {C P : Type} [Code C P] {c : C} {env : Env} :
    ∀ (ss : List StrandId) (m₀ n : Machine P) (ms : List (Machine P)), Execution c env (m₀ :: ms) →
      stepsAlong c env ss m₀ = some n → ∃ ms', Execution c env (n :: ms')
  | [], m₀, n, ms, hms, h => by
    have e : m₀ = n := by simpa [stepsAlong] using h
    subst e
    exact ⟨ms, hms⟩
  | s :: ss, m₀, n, ms, hms, h => by
    cases hs : stepBy c env m₀ s with
    | none => simp [stepsAlong, hs] at h
    | some m₁ =>
      have h' : stepsAlong c env ss m₁ = some n := by simpa [stepsAlong, hs] using h
      exact execution_of_stepsAlong ss m₁ n (m₀ :: ms) (Execution.cons_strand hs hms) h'

theorem readyStuck_holds {c : SourceCodeK} {pre : List StrandId} {s : StrandId} {pt : SourcePt}
    (h : readyStuckAt c pre s pt = true) :
    ∃ m f ms, Execution c firstCaseEnv.unordered (m :: ms) ∧ Ready m s f ∧ f.point = pt ∧
      stepStrand c firstCaseEnv.unordered m s = .stop (.stuck divisionDomainFails) := by
  unfold readyStuckAt at h
  split at h
  · rename_i m hm
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, hst⟩ := h
    obtain ⟨x, hx, hxb⟩ := List.any_eq_true.mp hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hxb
    obtain ⟨h1, h2⟩ := hxb
    have reach := divisionAfter_reaches hm
    have hmem : (s, x.2) ∈ readyOf m := by
      rw [← h1]
      exact hx
    obtain ⟨ms, ex⟩ := execution_of_stepsAlong (env := firstCaseEnv.unordered) pre (Machine.start c) m [] rfl hm
    exact ⟨m, x.2, ms, ex, (readyOf_iff (strandIds_nodup reach)).mp hmem, h2, stuckFor_stop hst⟩
  · contradiction

/-- On the unguarded variant, the schedule to the stuck division leaves the
started context ready at the division, and its step there stuck. -/
theorem unguardedDivision_readyStuck :
    readyStuckAt unguardedDivisionCode divisionStuckSchedule [0] divisionPoint = true := by
  decide +kernel

/-- The unguarded variant's site of `/`: `u64` operands, the dividend the
constant 2 and the divisor no one value. -/
theorem unguardedDivision_site_shape :
    (divisionSiteAt (codeSym unguardedDivisionCode) firstCaseDerives divisionPoint).map (fun d => (d.ty, d.consts)) =
      some (.u64, [some (.int 64 false 2), none]) := by
  decide +kernel

theorem unguardedDivisionRefused : UnguardedDivisionRefused := by
  obtain ⟨d, hd, hshape⟩ : ∃ d, divisionSiteAt (codeSym unguardedDivisionCode) firstCaseDerives divisionPoint =
      some d ∧ (d.ty, d.consts) = (IntTy.u64, [some (Owned.int 64 false 2), none]) := by
    have h := unguardedDivision_site_shape
    cases hs : divisionSiteAt (codeSym unguardedDivisionCode) firstCaseDerives divisionPoint with
    | none =>
      rw [hs] at h
      cases h
    | some d =>
      rw [hs] at h
      exact ⟨d, rfl, Option.some.inj h⟩
  refine ⟨d, hd, fun derive hasFact sound hacc => ?_⟩
  simp only [Prod.mk.injEq] at hshape
  have hocc : d.occ = divOccurrence .u64 [some (.int 64 false 2), none] := by
    simp only [DivisionSite.occ, hshape.1, hshape.2]
  rw [hocc] at hacc
  have hder := accepts_divOccurrence (by decide) hacc
  obtain ⟨m, f, ms, ex, ready, hpt, stuck⟩ := readyStuck_holds unguardedDivision_readyStuck
  exact sound hder firstCaseEnv (m :: ms) ex m (by simp) [0] f ready hpt stuck

/-! ## The guarded variant's state and judgment

What `GuardedDivisionDerived` reads of the guarded variant's state, decided
by the kernel; the cover it needs is the facts closure's. -/

/-- The guarded variant's state at the division states that the value read
of the divisor's version is not 0 and not negative. -/
theorem guardedDivision_guardFacts :
    (stateAt (codeSym guardedDivisionCode) firstCaseDerives (SPt.of divisionPoint)).map
      (divisorGuarded · (referentName valueBinding)) = some true := by
  decide +kernel

/-- The guarded variant's state at the division says that the atomic
statement's binding still refers to the object's state. -/
theorem guardedDivision_bindingRefers :
    (stateAt (codeSym guardedDivisionCode) firstCaseDerives (SPt.of divisionPoint)).map
      (bindingRefers · valueBinding (referentName valueBinding)) = some true := by
  decide +kernel

/-- OP-17 accepts the guarded variant's occurrence of `/` under the stand-in
derivation of its state. -/
theorem guardedDivision_accepted :
    (divisionSiteAt (codeSym guardedDivisionCode) firstCaseDerives divisionPoint).map
      (fun d => (judgeOp17 (Inventory.of []) [] d.derive d.hasFact d.occ).accepts) = some true := by
  decide +kernel

theorem Verdict.eq_accept_of_accepts {v : Verdict} (h : v.accepts = true) : v = .accept := by
  cases v
  · rfl
  · simp [Verdict.accepts] at h

/-- Where every environment's executions of the guarded variant are covered
by the states of its symbolic code, and no strand of a machine of them that
has not ended has copies, OP-17 accepts its occurrence of `/` under the
stand-in derivation, which is sound there. -/
theorem guardedDivisionDerived_of_covered {hist : Array Event → firstCaseStateSetting.History}
    (cov : ∀ env : Env,
      CoveredRuns firstCaseStateSetting (codeSym guardedDivisionCode) guardedDivisionCode env.unordered
        firstCaseDerives hist (codeSym guardedDivisionCode).joinOf (codeSym guardedDivisionCode).preds (codeSym guardedDivisionCode).opens
        referentBinding SPt.of)
    (hred : ∀ (env : Env) ms, Execution guardedDivisionCode env.unordered ms → ∀ m ∈ ms, m.ended = none →
      ∀ x ∈ m.strands, x.redirect = []) :
    GuardedDivisionDerived := by
  have h := guardedDivision_accepted
  cases hs : divisionSiteAt (codeSym guardedDivisionCode) firstCaseDerives divisionPoint with
  | none =>
    rw [hs] at h
    cases h
  | some d =>
    rw [hs] at h
    have hacc : (judgeOp17 (Inventory.of []) [] d.derive d.hasFact d.occ).accepts = true :=
      Option.some.inj h
    exact ⟨d, hs, Verdict.eq_accept_of_accepts hacc,
      deriveSoundAt_of_covered cov guardedDivision_guardFacts guardedDivision_site guardedDivision_bindingRefers
        (by decide +kernel) (by decide)
        firstCaseParams_div hred .u64 d.derive d.hasFact⟩

/-- Control: the unguarded variant's state at the division states nothing
of the divisor, so it is not `divisorGuarded`. -/
theorem unguardedDivision_notGuarded :
    (stateAt (codeSym unguardedDivisionCode) firstCaseDerives (SPt.of divisionPoint)).map
      (divisorGuarded · (referentName valueBinding)) = some false := by
  decide +kernel

/-- Control: under the stand-in derivation of the unguarded variant's state,
OP-17 does not accept its occurrence of `/`. -/
theorem unguardedDivision_standInRejects :
    (divisionSiteAt (codeSym unguardedDivisionCode) firstCaseDerives divisionPoint).map
      (fun d => (judgeOp17 (Inventory.of []) [] d.derive d.hasFact d.occ).accepts) = some false := by
  decide +kernel

end Kernel
