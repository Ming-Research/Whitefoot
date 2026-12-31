module

import all Init.Data.Repr
public import Whitefoot.OpProof.JudgedDomain
public import Whitefoot.StateReading
public import Whitefoot.StateJudgments
public import Whitefoot.TypeProof.Storage

/-!
# A positive domain atom that holds means the operation is defined

`domainAtom` is the atom OP-17's judgment asks for an occurrence [REL-1]. Where
the setting's domain queries are the table's (`QueriesRead`) and the atom holds
in a frame whose terms read the operand values, the Domain of the occurrence's
row holds at those values.
-/

@[expose] public section


namespace Kernel

/-- A row's Domain predicate is a query, of the row's own family. -/
theorem pred_query : ∀ row ∈ scalarRows, ∀ o, row.ops.contains o = true → ∀ p, row.pred o = some p →
    p.isQuery = true ∧ p.exactOf = o ∧ o.isPartial = true := by
  have step : ∀ {row : ScalarRow} {rows : List ScalarRow},
      (∀ o, row.ops.contains o = true → ∀ p, row.pred o = some p →
        p.isQuery = true ∧ p.exactOf = o ∧ o.isPartial = true) →
      (∀ r ∈ rows, ∀ o, r.ops.contains o = true → ∀ p, r.pred o = some p →
        p.isQuery = true ∧ p.exactOf = o ∧ o.isPartial = true) →
      ∀ r ∈ row :: rows, ∀ o, r.ops.contains o = true → ∀ p, r.pred o = some p →
        p.isQuery = true ∧ p.exactOf = o ∧ o.isPartial = true := by
    intro row rows h1 h2 r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h1
    · exact h2 r hr
  have of_query : ∀ {row : ScalarRow} {o' p' : Op}, row.ops = [o'] → row.pred o' = some p' →
      (p'.isQuery = true ∧ p'.exactOf = o' ∧ o'.isPartial = true) → ∀ o, row.ops.contains o = true →
      ∀ p, row.pred o = some p → p.isQuery = true ∧ p.exactOf = o ∧ o.isPartial = true := by
    intro row o' p' ho hp hq o hc p h
    rw [ho] at hc
    have e : o = o' := by simpa using hc
    subst e
    rw [hp] at h
    cases h
    exact hq
  unfold scalarRows
  repeat' first
    | exact fun r h => absurd h List.not_mem_nil
    | refine step ?_ ?_
    | exact of_query rfl rfl ⟨rfl, rfl, rfl⟩
    | exact fun _ _ _ h => absurd (show (none : Option Op) = some _ from h) (by simp)

/-- The Domain of a partial row other than a conversion's reads no written
type argument. -/
theorem domainAt_targs {o : Op} (h : o.isPartial = true) (hc : o ≠ .cvt) (targs targs' : List Ty)
    (ws : List Owned) : o.domainAt targs ws = o.domainAt targs' ws := by
  cases o <;> first
    | exact absurd h (by decide)
    | exact absurd rfl hc
    | (rw [Op.domainAt_single rows_add, Op.domainAt_single rows_add]; rfl)
    | (rw [Op.domainAt_single rows_sub, Op.domainAt_single rows_sub]; rfl)
    | (rw [Op.domainAt_single rows_mul, Op.domainAt_single rows_mul]; rfl)
    | (rw [Op.domainAt_single rows_div, Op.domainAt_single rows_div]; rfl)
    | (rw [Op.domainAt_single rows_rem, Op.domainAt_single rows_rem]; rfl)
    | (rw [Op.domainAt_single rows_ineg, Op.domainAt_single rows_ineg]; rfl)
    | (rw [Op.domainAt_single rows_iabs, Op.domainAt_single rows_iabs]; rfl)
    | (rw [Op.domainAt_single rows_ishl, Op.domainAt_single rows_ishl]; rfl)
    | (rw [Op.domainAt_single rows_ishr, Op.domainAt_single rows_ishr]; rfl)

/-- A conversion's Domain is read only at two written types. -/
theorem cvt_two {targs : List Ty} {ws : List Owned} {b : Bool} (h : Op.cvt.domainAt targs ws = some b) :
    targs.length = 2 := by
  rw [Op.domainAt_cvt] at h
  obtain ⟨⟨s, d, a⟩, hd, _⟩ := Option.map_eq_some_iff.mp h
  rw [(decodeConv_operand hd).1]
  rfl

namespace DomainAtom

theorem mapM_cons_some {α β : Type} {g : α → Option β} {a : α} {l : List α} {r : List β}
    (h : (a :: l).mapM g = some r) : ∃ b r', r = b :: r' ∧ g a = some b ∧ l.mapM g = some r' := by
  rw [List.mapM_cons] at h
  cases ha : g a with
  | none => rw [ha] at h; exact absurd h (by simp)
  | some b =>
    cases hl : l.mapM g with
    | none => rw [ha, hl] at h; exact absurd h (by simp)
    | some r' =>
      rw [ha, hl] at h
      exact ⟨b, r', by simpa using h.symm, rfl, rfl⟩

theorem mapM_length {α β : Type} {g : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM g = some r →
    r.length = l.length
  | [], r, h => by
    have e : r = [] := by simpa using h.symm
    rw [e]
    rfl
  | a :: l, r, h => by
    obtain ⟨b, r', rfl, _, hl⟩ := mapM_cons_some h
    simp [mapM_length hl]

theorem ofOwned_other {w v : Owned} (h : Val.ofOwned w = .other v) : v = w := by
  cases w <;> cases h <;> rfl

/-- A value read at its own type is that value. -/
theorem valAt_back {t : Ty} {w o : Owned} (shape : ∀ b s, t = .int b s → ∃ z, w = .int b s z)
    (h : valAt t (Val.ofOwned w) = some o) : o = w := by
  unfold valAt at h
  split at h
  · rename_i b s z hz
    obtain ⟨z', rfl⟩ := shape b s rfl
    cases hz
    exact (Option.some.inj h).symm
  · rename_i v hv
    rw [← Option.some.inj h]
    exact ofOwned_other hv
  · exact absurd h (by simp)

section Frame

variable {σ : RelSetting} {f : RelFrame σ} {ownTy : σ.Ty → Option Ty}

theorem evalVals_foldr : ∀ {operands : List Term} {ws : List Owned},
    operands.map (evalVal σ f) = ws.map (fun w => some (Val.ofOwned w)) →
    evalVals σ f (operands.foldr Terms.cons .nil) = some (ws.map Val.ofOwned)
  | [], [], _ => by simp [evalVals]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | tm :: operands, w :: ws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.foldr_cons, evalVals, h.1, evalVals_foldr h.2, List.map_cons]

/-- The operand values a query's row is applied to are those the terms read. -/
theorem values_back : ∀ {operands : List Term} {ws : List Owned} {ats : List σ.Ty} {tys : List Ty} {os : List Owned},
    operands.length = ws.length →
    (∀ tm w, (tm, w) ∈ operands.zip ws → ∀ T, typeOf σ f.tyOf tm = some T → ∀ b s, ownTy T = some (.int b s) →
      ∃ z, w = .int b s z) →
    typesOf σ f.tyOf (operands.foldr Terms.cons .nil) = some ats → ats.mapM ownTy = some tys →
    ((tys.zip (ws.map Val.ofOwned)).mapM fun (t, v) => valAt t v) = some os → os = ws
  | [], [], ats, tys, os, _, _, ht, hm, h => by
    simp only [List.foldr_nil, typesOf, Option.some.injEq] at ht
    subst ht
    have e : tys = [] := by simpa using hm.symm
    subst e
    simpa using h.symm
  | [], _ :: _, _, _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | tm :: operands, w :: ws, ats, tys, os, hl, shape, ht, hm, h => by
    simp only [List.foldr_cons, typesOf] at ht
    split at ht
    · rename_i T Ts hT hTs
      cases ht
      obtain ⟨t, ts, rfl, h1, h2⟩ := mapM_cons_some hm
      obtain ⟨o, os', rfl, h3, h4⟩ := mapM_cons_some (l := ts.zip (ws.map Val.ofOwned)) h
      have e : o = w := valAt_back (fun b s hb => shape tm w (by simp) T hT b s (by rw [h1, hb])) h3
      have e' : os' = ws := values_back (by simpa using hl)
        (fun tm' w' hm' => shape tm' w' (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hm')) hTs h2 h4
      rw [e, e']
    · exact absurd ht (by simp)

/-- A domain query that holds of values says that the Domain it asks of holds
at them. -/
theorem query_holds (Q : QueriesRead σ ownTy) {p : Op} (hq : p.isQuery = true) {Ts : List σ.Ty}
    {operands : List Term} {ws : List Owned}
    (vals : operands.map (evalVal σ f) = ws.map fun w => some (Val.ofOwned w))
    (shape : ∀ tm w, (tm, w) ∈ operands.zip ws → ∀ T, typeOf σ f.tyOf tm = some T → ∀ b s,
      ownTy T = some (.int b s) → ∃ z, w = .int b s z)
    (h : evalQuery σ f p.spelling Ts (operands.foldr Terms.cons .nil) = some true) :
    ∃ ts, Ts.mapM ownTy = some ts ∧ p.exactOf.domainAt ts ws = some true := by
  have hl : operands.length = ws.length := by simpa using congrArg List.length vals
  unfold evalQuery at h
  rw [evalVals_foldr vals] at h
  split at h
  · rename_i ats vs hats hvs
    cases hvs
    split at h
    · rename_i w hw
      obtain ⟨ts, tys, h1, h2, h3⟩ := Q.value hw
      refine ⟨ts, h1, ?_⟩
      have ho : OpFamily.ofSpelling? p.spelling = some (.op p) := resolutionUnique (.op p)
      unfold opRowValue at h3
      rw [ho] at h3
      dsimp only at h3
      split at h3
      · split at h3
        · rename_i os hos
          have e := values_back hl shape hats h2 hos
          subst e
          obtain ⟨o, happ, hof⟩ := Option.map_eq_some_iff.mp h3
          rw [domainQueriesAgree p ts os hq] at happ
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp happ
          have ew := ofOwned_other hof
          rw [ew] at h
          cases d with
          | true => exact hd
          | false => exact absurd h (by decide)
        · exact absurd h3 (by simp)
      · exact absurd h3 (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

local instance numTyDecEq : DecidableEq Ty := Ty.decEq

theorem numTy_named : ∀ n ∈ NumTy.all, numTyNamed? (tyName n.ty) = some n.ty := by
  decide +kernel

/-- The numeric types a relation names by their names are those types. -/
theorem named_back (Q : QueriesRead σ ownTy) : ∀ {targs : List Ty} {Ts : List σ.Ty} {ts : List Ty},
    (∀ t ∈ targs, ∃ n ∈ NumTy.all, t = n.ty) → (targs.map tyName).mapM σ.named = some Ts →
    Ts.mapM ownTy = some ts → ts = targs
  | [], Ts, ts, _, h1, h2 => by
    have e : Ts = [] := by simpa using h1.symm
    subst e
    simpa using h2.symm
  | t :: targs, Ts, ts, hn, h1, h2 => by
    obtain ⟨T, Ts', rfl, e1, h1'⟩ := mapM_cons_some (l := targs.map tyName) h1
    obtain ⟨t', ts', rfl, e2, h2'⟩ := mapM_cons_some h2
    obtain ⟨n, hn', rfl⟩ := hn t (by simp)
    have e := Q.named e1 e2
    rw [numTy_named n hn'] at e
    rw [named_back Q (fun t ht => hn t (List.mem_cons_of_mem _ ht)) h1' h2', Option.some.inj e]

end Frame

end DomainAtom

open DomainAtom in
/-- A domain atom that holds says that the occurrence's Domain holds at the
values its operands have. -/
theorem domainAtom_holds {σ : RelSetting} {f : RelFrame σ} {ownTy : σ.Ty → Option Ty} (Q : QueriesRead σ ownTy)
    {occ : Occurrence} {operands : List Term} {ws : List Owned}
    {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws)
    (shape : ∀ tm w, (tm, w) ∈ operands.zip ws → ∀ T, typeOf σ f.tyOf tm = some T → ∀ b s,
      ownTy T = some (.int b s) → ∃ z, w = .int b s z)
    {row : ScalarRow} (hrow : row ∈ occ.op.rows) {r : Rel} (h : domainAtom row occ operands = some r)
    (holds : evalRel σ f r = some true) : occ.op.domainAt occ.targs ws = some true := by
  unfold domainAtom at h
  obtain ⟨p, hp, hr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hm, hc⟩ := Op.mem_rows hrow
  obtain ⟨hq, he, hpart⟩ := pred_query row hm _ hc p hp
  have finish : ∀ ts, p.exactOf.domainAt ts ws = some true → (occ.op = .cvt → ts = occ.targs) →
      occ.op.domainAt occ.targs ws = some true := by
    intro ts hd hts
    rw [he] at hd
    by_cases hcv : occ.op = .cvt
    · rw [← hts hcv]; exact hd
    · rw [domainAt_targs hpart hcv occ.targs ts]; exact hd
  split at hr
  · rename_i a b _
    subst hr
    simp only [evalRel] at holds
    split at holds
    · rename_i T _
      obtain ⟨ts, h1, h2⟩ := query_holds Q hq R.vals shape holds
      refine finish ts h2 fun hcv => ?_
      rw [he, hcv] at h2
      have l1 := cvt_two h2
      rw [mapM_length h1] at l1
      exact absurd l1 (by simp)
    · exact absurd holds (by simp)
  · subst hr
    simp only [evalRel] at holds
    split at holds
    · rename_i Ts hTs
      split at holds
      · obtain ⟨ts, h1, h2⟩ := query_holds Q hq R.vals shape holds
        refine finish ts h2 fun hcv => ?_
        rw [he, hcv] at h2
        have l1 := cvt_two h2
        cases ht : occ.targs with
        | nil =>
          rw [ht] at hTs
          have l2 := mapM_length hTs
          rw [mapM_length h1] at l1
          rw [l1] at l2
          simp only [List.isEmpty_nil, ite_true, List.length_map, List.length_take] at l2
          omega
        | cons t targs =>
          rw [ht] at hTs
          exact named_back Q (fun t' ht' => R.numeric t' (by rw [ht]; exact ht')) hTs h1
      · exact absurd holds (by simp)
    · exact absurd holds (by simp)

end Kernel
