module

public import Whitefoot.DescribeProof.ReferentVersions.Calls

/-!
# The stored window after the row writes (#2199)

At a target under a caller cut, the region writes have already made the
entire window agree with the returned store. When the table supplies
that window, putting it a second time keeps the version unchanged.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v u : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {row : List RowEntry} {d : FormalReads} {ty : σ.Ty} {h : Held}

/-- Both paths continue from the same cut by the same suffix. This
requires a cut at or above the window, even for an operation on length. -/
def BelowCut (row : List RowEntry) (d : FormalReads) (h : Held) (p : Place) (q : Path) : Prop :=
  ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧
    ∃ cut z tail, CutPath e h cut z ∧ q = cut ++ tail ∧ p = z.below tail

theorem BelowCut.window {s : Store} {w : Option Owned} {p : Place} {q : Path}
    (below : BelowCut row d h p q)
    (agrees : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → AgreesAt s e h w) :
    w.bind (·.at? q) = ownedAt s p := by
  obtain ⟨e, mem, cat, param, cut, z, tail, path, rfl, rfl⟩ := below
  rw [at_append, agrees e mem cat param cut z path]
  exact (ownedAt_suffix s z tail).symm

private theorem puts_same {c : TableCall} {k : Nat} {target : TableTarget} {x y : Owned}
    {p : Place} {q : Path}
    (put : c.puts σ v (evalAll σ v st) st.tyOf k target x = some y)
    (where_ : target.place v (evalAll σ v st) = some (p, q))
    (same : x.at? q = y.at? q) : y = x := by
  unfold TableCall.puts at put
  rw [where_] at put
  cases gives : c.gives σ v (evalAll σ v st) st.tyOf with
  | none => rw [gives] at put; cases put
  | some pair =>
    obtain ⟨ws, res⟩ := pair
    rw [gives] at put
    obtain ⟨w, _, wrote⟩ := Option.bind_eq_some_iff.1 put
    by_cases equal : x.at? q = some w
    · unfold Owned.putPart at wrote
      rw [ite_eq_left equal] at wrote
      exact (Option.some.inj wrote).symm
    · have got := (putPart_reads wrote equal).1 []
      rw [List.append_nil, Writes.at_nil] at got
      exact absurd (same.trans got) equal

/-- At the real supplied valuation a stored node keeps the entire
previous content. The table may also decline to give an operand. -/
theorem stored_same {op name before : String} {k : Nat} {target : TableTarget}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) (returned : CallReturned σ st info v a b params result)
    (table : σ.rowOp info.callee = some op)
    (windows : ∀ t ∈ (tableCall st info op).targets, ∀ p q,
      t.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) t.before).bind (·.at? q) = ownedAt a.store p)
    (member : (k, target) ∈ (tableCall st info op).windows)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (node : (callValued σ st info).node? name =
      some ⟨name, .ver (.stored before (tableCall st info op) k target), ty⟩)
    (prior : ∀ p q, target.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ u (callValued σ st info)) before).bind (·.at? q) = ownedAt b.store p) :
    contentIn (evalAll σ u (callValued σ st info)) name =
      contentIn (evalAll σ u (callValued σ st info)) before := by
  have read := stored_content_at laws wf formed returned table member supply node
  let memo := evalAll σ u (callValued σ st info)
  dsimp only at read
  cases old : contentValue (evalAll σ u (callValued σ st info)) before with
  | none => rw [old] at read; exact read
  | some x =>
    have held : contentIn memo before = some (.owned x) := by
      change ownedOf (contentIn memo before) = some x at old
      cases prev : contentIn memo before with
      | none => rw [prev] at old; cases old
      | some val =>
        rw [prev] at old
        cases val <;> cases old
        rfl
    rw [old, Option.bind_some] at read
    cases put : (tableCall st info op).puts σ v (evalAll σ v st) st.tyOf k target x with
    | none => rw [put] at read; exact read
    | some y =>
      obtain ⟨p, q, chosen, _, after, _⟩ := stored_window_at wf formed args returned table windows member put
      have prior := prior p q chosen
      rw [old, Option.bind_some] at prior
      have eq := puts_same put chosen (prior.trans after.symm)
      rw [put] at read
      subst y
      exact read.trans held.symm

end Kernel.ReferentVersions
