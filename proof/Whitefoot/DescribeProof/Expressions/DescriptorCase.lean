module

public import Whitefoot.DescribeProof.Expressions.DescriptorReplay
public import Whitefoot.DescribeProof.Expressions.ActsRead

/-! # A descriptor cut at a field with a literal index or no index -/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {name root i : String}
  {path : SPath} {ty : σ.Ty} {prior : SValuation → Prop}

def literalPrefix : List (Act σ) → Bool
  | [] => true
  | [.lit _ u t] => typedHeld σ (.owned u) t
  | _ => false

theorem descriptor_literal_taken {as : List (Act σ)} (laws : StateLaws σ)
    (well : st.WellFormed = true) (formed : st.actsFormed as = true)
    (short : literalPrefix as = true) {v : SValuation}
    (same : ∀ u, prior u → CoversUnder σ st a u → evalAll σ u st = evalAll σ v st) :
    (st.applyAll as).roots = st.roots ∧ ∃ out, ActsTaken σ st as a a prior out ∧
      ∀ w, out w → CoversUnder σ (st.applyAll as) a w →
        evalAll σ w (st.applyAll as) = evalAll σ v (st.applyAll as) := by
  unfold literalPrefix at short
  split at short
  · exact ⟨rfl,_,.nil _ _ _,same⟩
  · rename_i x u t
    simp only [State.actsFormed,Bool.and_eq_true] at formed
    have fresh : st.fresh x = true := formed.1
    have wf := (perform_wf transfersExtend laws well formed.1).2
    obtain ⟨taken,holds⟩ := named_after (prior := prior) fun y _ _ => lit_named laws well formed.1 short a y
    refine ⟨addValue_roots _ _ _ _,_,taken,?_⟩
    intro w after _
    obtain ⟨z,h,cov,keeps⟩ := fromAct_keeps after
    have nodes : (st.perform (.lit x u t)).nodes = ⟨x,.val (.lit u),t⟩ :: st.nodes :=
      addValue_new_nodes st x _ t (fresh_parts fresh).1
    have sub : ∀ n ∈ st.nodes, n ∈ (st.perform (.lit x u t)).nodes := by
      intro n mem
      rw [nodes]
      exact List.mem_cons_of_mem _ mem
    apply FollowsProof.evalAll_kept (wellFormed_iff.1 wf)
    intro n mem
    rw [nodes] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · have alias_ := Option.isNone_iff_eq_none.mp (fresh_parts fresh).2.1
      have eq : (st.perform (.lit x u t)).canon x = x := addValue_canon_self alias_ _ _
      have content := (lit_named laws well formed.1 short a v).content.trans (holds w after).1.symm
      rw [eq] at content
      exact content
    · rw [content_cases _ well wf sub (.inl (has_of_mem old)),
          content_cases w well wf sub (.inl (has_of_mem old)),← keeps n old,same z h cov]
  · cases short

variable {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E} {d : DescriptorBorrow}
  {prm : RowParams} {src : Source} {names : List (String × String)} {fuel : Nat}

/-- Read a field of a binding, followed by a literal subscript if present. -/
def fieldInput (prm : RowParams) (src : Source) (act : ActId) (names : List (String × String))
    (fuel : Nat) (d : DescriptorBorrow) : Option (KeyedPlace × Nat) :=
  match fuel, d.base.kids with
  | _+3, [.node "pbase" [.leaf x], step] =>
    match step.kids, names.lookup x.text, prm.step src step, prm.throughFrozen src step with
    | [.leaf _,.leaf _], some r, some j, false =>
      let q : KeyedPlace := {place := Place.binding act r}
      match d.index with
      | none => some (q.below [j],0)
      | some atom =>
        match atom.kids with
        | [.leaf t] =>
          match literalValue t with
          | .ok v => (selectorWord (.owned v)).map fun n => (q.below [j],n)
          | _ => none
        | _ => none
    | _,_,_,_ => none
  | _,_ => none

theorem field_inputs {q : KeyedPlace} {idx : Nat}
    (field : fieldInput prm src act names fuel d = some (q,idx)) :
    (descriptorInputs prm src act names fuel d : (DescriptorInput → Row Q) → Row Q) =
      fun k => .read (q.place.below [d.selector.word]) fun h => k (q,d.selector.extent idx h) := by
  unfold fieldInput at field
  split at field <;> try contradiction
  rename_i n x s kids
  split at field <;> try contradiction
  rename_i a b r j step lookup resolved ordinary
  dsimp only at field
  split at field
  · rename_i absent
    cases field
    funext k
    simp only [descriptorInputs,withPlace,kids,lookup,withSteps,withField,step,resolved,ordinary,Bool.false_eq_true,↓reduceIte,absent]
    rfl
  · rename_i atom index
    split at field <;> try contradiction
    rename_i t token
    split at field <;> try contradiction
    rename_i v lit
    obtain ⟨z,word,eq⟩ := Option.map_eq_some_iff.mp field
    cases eq
    funext k
    simp only [descriptorInputs,withPlace,kids,lookup,withSteps,withField,step,resolved,ordinary,Bool.false_eq_true,↓reduceIte,index,withAtom,token,lit,word]

/-- Supply the entire descriptor obligation for this occurrence. The
walk may stop for a non-operation reason. When it continues, the
contents at every admitted output agree with those used in replay. -/
theorem replay_case [DecidableEq σ.Ty] {q : KeyedPlace} {idx lo hi : Nat} {word : Held}
    {as : List (Act σ)} {v : SValuation} {acc : List RowEvent} {k : Held → Row Q}
    (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : st.actsFormed (as ++ descriptorActs name root path ty d.selector i) = true)
    (admits : ∃ u, prior u ∧ CoversUnder σ st a u)
    (same : ∀ u, prior u → CoversUnder σ st a u → evalAll σ u st = evalAll σ v st)
    (field : fieldInput prm src act names fuel d = some (q,idx)) (short : literalPrefix as = true)
    (read : a.store.get? (q.place.below [d.selector.word]) = some word)
    (exactRead : E ∨ word.isLeaf = true)
    (extent : d.selector.extent idx word = some (lo,hi))
    (ok : replayReady d q lo hi name root path ty i (st.applyAll as) a v = true)
    (row : K.Stands (descriptorRow prm src act names fuel d k) acc st a) :
    DescriptorCase K prm src names fuel d name root path ty i as st a prior acc k := by
  rw [actsFormed_append,Bool.and_eq_true] at formed
  obtain ⟨roots,out,taken,memo⟩ := descriptor_literal_taken laws well formed.1 short same
  let says : Says σ DescriptorInput := fun s b w x =>
    b = a ∧ x = (q,some (lo,hi)) ∧ evalAll σ w s = evalAll σ v s
  refine ⟨says,?_,?_⟩
  · unfold descriptorRow at row
    rw [field_inputs field] at row ⊢
    rcases K.read row with ⟨why,owner,walk⟩ | ⟨evs,x,y,got,_,walk,alike,next,left,_⟩
    · exact .stops why (K.map (fun h => (q,d.selector.extent idx h)) walk)
        (fun operation => absurd operation owner)
    · rw [K.stays,read] at got
      cases got
      have eq : word = y := exactRead.elim alike.same alike.leaf
      subst y
      refine .gives evs _ _ a out (K.map (fun h => (q,d.selector.extent idx h)) walk) taken
        (left _ roots) ?_ rfl (K.stands_kept next roots)
      exact fun w h cov => ⟨rfl,by rw [extent],memo w h cov⟩
  · intro input b last events _ _ steps namesAt
    obtain ⟨wf,w,hw,cov⟩ := acts_covered laws steps well formed.1 admits
    obtain ⟨rfl,rfl,_⟩ := namesAt w hw cov
    exact replay_checks laws wf formed.2 (fun u h c => (namesAt u h c).2.2) ok

/-- A state for replay of a single occurrence at its live storage root. -/
def ownerState (σ : StateSetting) (root : String) (owner : σ.Ty) : State σ :=
  {roots := [(root,"v")], nodes := [⟨"v",.ver .base,owner⟩]}

def ownerValue (a : ArrivalAt σ) (u : Owned) : SValuation :=
  {base := fun _ => some u, place := a.place, took := a.took, own := fun _ => none}

theorem owner_covered {u : Owned} {owner : σ.Ty} {p : Place}
    (here : a.place root = some p) (found : a.store.get? p = some (.owned u))
    (typed : typedHeld σ (.owned u) owner = true)
    (absent : (ownerState σ root owner).has (entryVerName root) = false) :
    CoversUnder σ (ownerState σ root owner) a (ownerValue a u) ∧
    ∀ v, CoversUnder σ (ownerState σ root owner) a v →
      evalAll σ v (ownerState σ root owner) = evalAll σ (ownerValue a u) (ownerState σ root owner) := by
  constructor
  · refine ⟨rfl,rfl,(fun _ h => by cases h),?_,(fun _ h => by cases h)⟩
    intro r mem
    cases List.mem_singleton.mp mem
    refine ⟨p,here,found,?_,fun e => by rw [absent] at e; cases e⟩
    intro h t got ht
    have ht : some owner = some t := ht
    cases ht
    cases found.symm.trans got
    exact typed
  · intro v cov
    obtain ⟨q,h,ag⟩ := cov.2.2.2.1 (root,"v") List.mem_cons_self
    cases here.symm.trans h
    have eq : some (Held.owned u) = (v.base "v").map Held.owned := found.symm.trans ag.1
    change [("v",(v.base "v").map Held.owned)] = [("v",some (Held.owned u))]
    rw [eq]

/-- All the data here come from the ordinary reader and the live store.
No valuation or computed range is supplied by the caller. -/
def caseReady (σ : StateSetting) [DecidableEq σ.Ty] (prm : RowParams) (src : Source) (act : ActId)
    (names : List (String × String)) (fuel : Nat) (d : DescriptorBorrow) (name root : String)
    (path : SPath) (ty : σ.Ty) (i : String) (as : List (Act σ)) (owner : σ.Ty) (a : ArrivalAt σ) : Bool :=
  let st := ownerState σ root owner
  st.WellFormed && st.actsFormed (as ++ descriptorActs name root path ty d.selector i) &&
    !st.has (entryVerName root) && literalPrefix as &&
    ((a.place root).any fun p => (a.store.get? p).any fun
      | .owned u => typedHeld σ (.owned u) owner &&
        ((fieldInput prm src act names fuel d).any fun pair =>
          (a.store.get? (pair.1.place.below [d.selector.word])).any fun word =>
            (d.selector.extent pair.2 word).any fun r =>
              replayReady d pair.1 r.1 r.2 name root path ty i (st.applyAll as) a (ownerValue a u))
      | _ => false)

theorem case_ready [DecidableEq σ.Ty] {as : List (Act σ)} {owner : σ.Ty}
    {acc : List RowEvent} {k : Held → Row Q} (laws : StateLaws σ) (exactReads : E)
    (ok : caseReady σ prm src act names fuel d name root path ty i as owner a = true)
    (row : K.Stands (descriptorRow prm src act names fuel d k) acc (ownerState σ root owner) a) :
    DescriptorCase K prm src names fuel d name root path ty i as (ownerState σ root owner) a
      (fun _ => True) acc k := by
  simp only [caseReady,Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨well,formed⟩,absent⟩,short⟩,p,here,h,found,rest⟩ := ok
  cases h <;> try contradiction
  simp only [Bool.and_eq_true,Option.any_eq_true] at rest
  obtain ⟨typed,⟨q,idx⟩,field,word,read,⟨lo,hi⟩,extent,ready⟩ := rest
  obtain ⟨cov,same⟩ := owner_covered here found typed absent
  exact replay_case laws well formed ⟨_,trivial,cov⟩ (fun v _ => same v) field short read
    (.inl exactReads) extent ready row

end Kernel.DescribeProof
