module

public import Whitefoot.DescribeProof.Expressions.ExchangeHistory
public import Whitefoot.DescribeProof.WaysKept.Enters
public import Whitefoot.DescribeProof.HeldReferences.Written

/-!
# Holders required by the second write [OP-11]

A reference held at the first write cannot become a temporary.
A listed second write therefore needs a holder. A conditional version
made by the first indirect write cannot be that holder.
-/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S T : State σ} {ref : String}

private theorem listed_after {Ty : Type} {events : List (Ev Ty)} {paths : List CodePath}
    {before after : List (Act σ)} {op : Act σ}
    (listed : writesListed events paths S (before ++ op :: after) = true) :
    op.writeListed (S.applyAll before) events paths = true := by
  induction before generalizing S with
  | nil => exact (Bool.and_eq_true_iff.1 listed).1
  | cons first more ih => exact ih (Bool.and_eq_true_iff.1 listed).2

/-- Read the listing at this very cut of the symbolic transfer. -/
theorem exchange_listing {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    {path : SPath} {left last : String} {rest : List (Act (R.setting src))}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (ready : Ready m s f)
    (edge : OnEdge R src m prior s f (.through ref path (.value left) last :: rest) st a held) :
    st.temporaryReference (st.canon ref) = true ∨ st.holdersOf ref ≠ [] := by
  obtain ⟨k,n,_,_,point,_⟩ := WaysKept.ready_body h free (newest_reached so.execution) ready
  obtain ⟨initial,_,before,after,_,transfer,rfl,_⟩ := edge
  rw [List.append_assoc,List.cons_append] at transfer
  obtain ⟨_,_,_,_,listed⟩ := h.writes _ _ _ transfer _ rfl k n point
  have atWrite := listed_after listed
  obtain ⟨_,_,assigned⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 atWrite).1
  obtain ⟨_,_,through⟩ := List.any_eq_true.1 assigned
  unfold State.writesThrough at through
  split at through
  · exact .inl (by assumption)
  · right
    intro empty
    rw [empty] at through
    simp at through

theorem exchange_temporary_before (wf : S.WellFormed = true) (well : T.WellFormed = true)
    (rooted : Rooted S T) (has_ : S.has (S.canon ref) = true)
    (temp : T.temporaryReference (T.canon ref) = true) :
    S.temporaryReference (S.canon ref) = true := by
  rw [rooted.canon] at temp
  unfold State.temporaryReference at temp ⊢
  rw [Bool.and_eq_true] at temp ⊢
  exact ⟨by rw [← node?_cases wf well rooted.adds.nodes (.inl has_)]; exact temp.1,
    List.all_eq_true.2 fun n mem => List.all_eq_true.1 temp.2 n (rooted.adds.nodes _ mem)⟩

/-- Even a candidate that the valuation skipped would have received
a conditional version. The listing forces some old holder to escape
all the candidates, including the skipped ones. -/
theorem exchange_listed_holder (wf : S.WellFormed = true) {name ver : String}
    {path : SPath} {kind : WriteKind}
    (formed : (Act.through name path kind ver).formedIn S = true)
    (eq : T = S.perform (.through name path kind ver))
    (well : T.WellFormed = true) (rooted : Rooted S T)
    (has_ : S.has (S.canon ref) = true) (held : S.holdersOf ref ≠ [])
    (listed : T.temporaryReference (T.canon ref) = true ∨ T.holdersOf ref ≠ []) :
    ∃ rv ∈ S.holdersOf ref, rv ∈ T.holdersOf ref ∧
      ∀ t ∈ S.targetsOf S.nodes.length name, rv.1 ≠ t.root := by
  rcases listed with temp | some_
  · exact (held (holder_kept (exchange_temporary_before wf well rooted has_ temp))).elim
  obtain ⟨⟨r,k⟩,mem⟩ := List.exists_mem_of_ne_nil _ some_
  have before := wellFormed_iff.1 wf
  obtain ⟨all,each,past⟩ := past_through (place := path) (wk := kind) before (Writes.through_formed before formed)
  rw [← eq] at past
  have same := node?_cases wf well rooted.adds.nodes (.inl has_)
  obtain ⟨here,shape⟩ := holder_kind mem
  rcases past.mem (r,k) here with ⟨old,away⟩ | ⟨fresh,ty,c,ch,f,o,_,node,_⟩
  · refine ⟨(r,k),List.mem_filter.2 ⟨old,?_⟩,mem,fun t ht => away t (each t ht)⟩
    have test := (List.mem_filter.1 mem).2
    dsimp only at test
    rw [rooted.canon,same,node?_cases wf well rooted.adds.nodes (.inl (has_of_isVer (wf_rootVer wf _ old)))] at test
    exact test
  · rcases shape with ⟨n,at_,kind⟩ | ⟨n,at_,kind⟩
    · rw [rooted.canon,same] at at_
      obtain ⟨nm,form,ty⟩ := n
      dsimp only at kind
      subst form
      have ok : (S.isVer k && ((S.tyOf k).bind fun t => pathTy σ t []).any fun t => σ.sameTy t ty) = true :=
        before.kinds _ (node?_mem at_).1
      have present := has_of_isVer (Bool.and_eq_true_iff.1 ok).1
      exact absurd present (Bool.eq_false_iff.1 fresh)
    · cases Option.some.inj (at_.symm.trans node)
      rcases kind with kind | ⟨_,kind⟩ <;> cases kind

end Kernel.DescribeProof
