module

public import Whitefoot.StateProof.Follows
public import Whitefoot.DescribeProof.Expressions.DescriptorCases

/-! # Checking a concrete descriptor cut -/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {name root i : String}
  {path : SPath} {ty : σ.Ty} {prior : SValuation → Prop}

theorem extent_memo {v w : SValuation} {h : Held}
    (well : st.WellFormed = true) (fresh : st.fresh name = true)
    (next : (st.perform (.own name ty)).WellFormed = true)
    (typed : typedHeld σ h ty = true)
    (same : ∀ u, prior u → CoversUnder σ st a u → evalAll σ u st = evalAll σ v st)
    (made : FromKnown st (.own name ty) a a prior name h w) :
    evalAll σ w (st.perform (.own name ty)) =
      evalAll σ (v.supply [(name,some h)]) (st.perform (.own name ty)) := by
  obtain ⟨⟨u,batch,held,cov,apart,_,keep,_⟩,out⟩ := made
  have unmade := (fresh_parts fresh).1
  have nodes : (st.perform (.own name ty)).nodes = ⟨name,.val .own,ty⟩ :: st.nodes :=
    addValue_new_nodes st name .own ty unmade
  have sub : ∀ n ∈ st.nodes, n ∈ (st.perform (.own name ty)).nodes := by
    intro n mem
    rw [nodes]
    exact List.mem_cons_of_mem _ mem
  apply FollowsProof.evalAll_kept (wellFormed_iff.1 next)
  intro n mem
  rw [nodes] at mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact (own_content unmade v typed).trans out.symm
  · rw [content_cases _ well next sub (.inl (has_of_mem old)),
        content_cases w well next sub (.inl (has_of_mem old)),
        evalAll_supply _ _ _ (own_fresh fresh h), ← keep n old,
        evalAll_supply _ _ _ apart, same u held cov]

/-- A finite check for a storage owner with a fixed field path. It reads
the type of the actual version and the element type of the actual reference. -/
def replayReady [DecidableEq σ.Ty] (d : DescriptorBorrow) (q : KeyedPlace) (lo hi : Nat)
    (name root : String) (path : SPath) (ty : σ.Ty) (i : String)
    (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Bool :=
  let cut := st.perform (extentAct σ name)
  let count := Held.owned (.int 64 false (hi-lo : Nat))
  let es := slotPlaces d.sub q.place 0 0 (offsets lo hi)
  let h := Held.range (q.place.run.advance lo) es q.keys
  let w := (v.supply [(name ++ " extent",some count)]).supply [(name,some h)]
  !d.sub.reads && decide (lo ≤ hi) && typedHeld σ count (σ.int 64 false) &&
    (cut.formal? root).isNone && (path.canonical cut.canon).subscripts.isEmpty &&
    ((cut.versionType root path).any fun base =>
      (ownedAt a.store q.place).any fun value =>
        σ.typed value base && σ.slotsPath base == [Layout.slots] &&
        ((σ.element base).any fun el => (σ.referent ty).any fun target =>
          decide (σ.element target = some el))) &&
    DescriptorFormation.descriptorAt σ cut w a name root path ty d.selector i
      (cut.canonTerm (.name (name ++ " extent")))

theorem replay_checks [DecidableEq σ.Ty] {d : DescriptorBorrow} {q : KeyedPlace} {lo hi : Nat}
    {v : SValuation} (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : st.actsFormed (descriptorActs name root path ty d.selector i) = true)
    (same : ∀ u, prior u → CoversUnder σ st a u → evalAll σ u st = evalAll σ v st)
    (ok : replayReady d q lo hi name root path ty i st a v = true) :
    DescriptorChecks d (q,some (lo,hi)) name root path ty i st a prior := by
  let cut := st.perform (extentAct σ name)
  simp only [descriptorActs, State.actsFormed, Bool.and_eq_true] at formed
  have fresh : st.fresh (name ++ " extent") = true := formed.1
  have next : cut.WellFormed = true := (ValueActs.perform_wf transfersExtend laws well formed.1).2
  have new : cut.fresh name = true := by
    have f := formed.2.1
    simp only [Act.formedIn,Bool.and_eq_true] at f
    exact f.1.1.1.1.1.1
  simp only [replayReady,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    Option.isNone_iff_eq_none,List.isEmpty_iff,Option.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨skip,order⟩,typed⟩,ordinary⟩,fixed⟩,storage⟩,check⟩ := ok
  obtain ⟨base,bt,value,_,⟨inhab,slots⟩,el,element,target,ref,agree⟩ := storage
  refine ⟨order,typed,?_⟩
  intro h c _ zero w made _
  obtain ⟨rfl,rfl⟩ := zero skip
  have memo := extent_memo well fresh next typed same made
  refine ⟨?_,?_,descriptor_slots bt slots element ref agree _ _ _ _ _ _ _,?_,?_,?_⟩
  · have eq : ∀ h, evalAll σ (w.supply [(name,some h)]) (st.perform (extentAct σ name)) =
        evalAll σ ((v.supply [(name ++ " extent",some (.owned (.int 64 false (hi-lo : Nat))))]).supply
          [(name,some h)]) (st.perform (extentAct σ name)) := by
      intro h
      exact (evalAll_supply w cut _ (own_fresh new h)).trans
        (memo.trans (evalAll_supply _ cut _ (own_fresh new h)).symm)
    unfold DescriptorFormation.descriptorAt rangeAt runBase at check ⊢
    simp only [own_given,eq] at check ⊢
    exact check
  · intro t e
    cases bt.symm.trans e
    exact ⟨value,inhab⟩
  · simp [leadsAlike,ordinary]
  · simp [runInVersion,tagsAlike,ordinary]
  · simp [PathCounted,fixed]

end Kernel.DescribeProof
