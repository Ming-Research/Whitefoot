module

public import Whitefoot.DescribeProof.ClauseReads.HeaderReads
public import Whitefoot.DescribeProof.RootTypes.Kept

/-!
# What a loop's header does to the types of a state's roots (#2031)

A header gives each root the loop writes or summarizes a version of its old
one's type (`ClauseReads.summary_root`), and its counted binder a version of the
type of the root its lower endpoint names (`ClauseReads.headerReads`).
`rootTyOf_header` states both of the types of the roots.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-- A type a root has after a loop's header is one it had, or, for the counted
binder, that of the root its lower endpoint names. -/
theorem rootTyOf_header (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ} (w : WF st)
    {h : HeaderInfo} {nexts : List (State σ)} (hf : h.formedIn st nexts = true) {r : String} {ty : σ.Ty}
    (hr : (header σ derives st h).rootTyOf r = some ty) :
    st.rootTyOf r = some ty ∨ ∃ b root, h.counted = some b ∧ r = b.root ∧ st.names.lookup b.lower = some root ∧
      st.rootTyOf root = some ty := by
  have ok := headerOk_of hf
  obtain ⟨A, wV⟩ := headerValues_wf hl derives w ok
  have R := ClauseReads.headerReads hl derives w.wellFormed hf
  rw [rootTyOf_quiet wV (header_wf hl derives wV).1] at hr
  have old : (headerValues σ derives st h).rootVer r = (headerSummaries st h).rootVer r → st.rootTyOf r = some ty := by
    intro same
    obtain ⟨sv, hv, ht⟩ := rootTyOf_ver hr
    obtain ⟨ev, ty', he, hty, hs⟩ := ClauseReads.summary_root hl w.wellFormed hf (same.symm.trans hv)
    rw [rootTyOf_some he hty, ← A.kept.tyOf ty' hs, ht]
  cases hc : h.counted with
  | none => exact Or.inl (old (R.roots r fun b hb => by cases hc.symm.trans hb))
  | some b =>
    by_cases he : r = b.root
    · obtain ⟨tl, C, rl, _, _, _, cok⟩ := R.counter b hc
      rw [he, rootTyOf_some C.root C.type] at hr
      exact Or.inr ⟨b, rl, rfl, he, cok.nameLower, (rootTyOf_some cok.verLower cok.tyLower).trans hr⟩
    · refine Or.inl (old (R.roots r fun c hb => ?_))
      obtain rfl := Option.some.inj (hc.symm.trans hb)
      exact he

end Kernel.DescribeProof.RootTypes
