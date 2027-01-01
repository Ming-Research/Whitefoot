module

public import Whitefoot.DescribeProof.CalleeEnds.Supplied
public import Whitefoot.DescribeProof.ClauseReads.Carried

/-!
# Reading the handed-back state with the caller's arguments (#2189)

A close's extra clauses come from the state's own type. Formation in
that scope restricts free names to the binder and constants. Substitution
turns the binder into the result's payload. No argument can hide a
constant, and the call's formation rules out dereferencing the result.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof FramesAlike RelSubst ClauseRoots ClauseReads

private theorem bound_names {x : String} {leaf : Prop} {P : String → Prop} :
    ∀ (bs : List Binder) (seen : List String), BoundsIn P NoEntry seen bs →
      x ∉ seen → (x ∉ bs.map (·.var) → leaf → P x) → BindersHold x leaf bs → P x
  | [], _, _, _, last, h => last (by simp) h
  | b :: bs, seen, bounds, fresh, last, h => by
    rcases h with (lo | hi) | ⟨ne, tail⟩
    · exact (bounds.1.1.2 x lo).resolve_left fresh
    · exact (bounds.1.2.2 x hi).resolve_left fresh
    · exact bound_names bs (b.var :: seen) bounds.2
        (fun mem => (List.mem_cons.1 mem).elim (fun eq => ne eq.symm) fresh)
        (fun free => last (fun mem => (List.mem_cons.1 mem).elim (fun eq => ne eq.symm) free)) tail

private theorem over_names {x : String} {P : String → Prop} :
    ∀ s : Stated, StatedOver P s → StatedHolds x s → P x
  | .rel _, over, h => over.2 x h
  | .range c, over, h => by
    refine bound_names c.binders [] over.1 (by simp) ?_ h
    rintro free ⟨g, mem, name⟩
    exact ((over.2 g mem).2 x name).resolve_left free

private theorem bound_through_name {x : String} {p q : Prop} (imp : p → q) :
    ∀ bs : List Binder, BindersThrough x p bs → BindersHold x q bs
  | [], h => imp h
  | b :: bs, h => by
    rcases h with (lo | hi) | ⟨ne, tail⟩
    · exact .inl (.inl (through_occ b.lo lo))
    · exact .inl (.inr (through_occ b.hi hi))
    · exact .inr ⟨ne, bound_through_name imp bs tail⟩

private theorem through_name {x : String} : ∀ s : Stated, StatedThrough x s → StatedHolds x s
  | .rel r, h => relThrough_occ r h
  | .range c, h => by
    refine bound_through_name ?_ c.binders h
    rintro ⟨g, mem, through⟩
    exact ⟨g, mem, relThrough_occ g through⟩

variable {σ : StateSetting}

def InScope (σ : StateSetting) (r x : String) : Prop :=
  x = r ∨ (σ.constant x).isSome = true

private theorem substitute_name {b r : String} {t : Term} (plain : NoEntry t) (occ : Frames.occ t = [r])
    {s : Stated} (over : StatedOver (InScope σ b) s) :
    StatedOver (InScope σ r) (s.substMany [(b, t)]) := by
  refine CarriedOwed.statedOver_subst ?_ s over
  intro y hy
  by_cases same : y = b
  · subst y
    rw [img_some lookup_cons_eq, occ]
    exact ⟨plain, fun _ hw => .inl (List.mem_singleton.1 hw)⟩
  · have eq : img [(b, t)] y = .name y := img_none (by rw [lookup_cons_ne same]; rfl)
    rw [eq]
    refine ⟨trivial, fun w hw => .inr ?_⟩
    rw [List.mem_singleton.1 hw]
    exact Or.resolve_left hy same

private theorem close_scope {ty : σ.Ty} (formed : ∀ i state, σ.payloadField ty "Some" "value" = some (i, state) →
    carriedUnformed σ state = []) (r : String) {e : Ensures} (mem : e ∈ Prelude.closedInvariants σ ty) :
    StatedOver (InScope σ r) (e.atResult r).1 := by
  unfold Prelude.closedInvariants at mem
  split at mem
  · cases mem
  next i state field =>
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 mem
    have checked := carried_formed (formed i state field) hc
    have over : StatedOver (InScope σ (σ.carriedClause c).1) (σ.carriedClause c).2 :=
      statedOver_of_formed inv_ne_post
        (fun _ _ h => rootTy_binder (q0 := ((σ.carriedClause c).1, state)) rfl h) _ checked
    exact substitute_name (t := .payload (.name r) "Some" "value") (b := "closed state") trivial rfl
      (substitute_name (t := .name "closed state") (r := "closed state") trivial rfl over)

private theorem close_like {r : String} {params : List (RootEntry σ.toRelSetting)}
    {a b : RootEntry σ.toRelSetting} {s t u v : Store} {h j : σ.History}
    (left : a.name = r) (right : b.name = r) (held : a.held = b.held) (ty : a.ty = b.ty)
    (free : ∀ e ∈ params, σ.constant e.name = none)
    (first : ConstantsKept σ.toRelSetting s u) (last : ConstantsKept σ.toRelSetting t v) :
    Like (returnFrame σ [] a s t h) (returnFrame σ params b u v j) (InScope σ r) (fun _ => False) := by
  refine ⟨rfl, fun x hx _ => ?_, fun _ bad => False.elim bad⟩
  by_cases eq : x = r
  · subst x
    exact .inl ⟨a, b, by simp [RelFrame.lookup, returnFrame, left],
      by simp [RelFrame.lookup, returnFrame, right], held, ty⟩
  have const := Or.resolve_left hx eq
  have ne : r ≠ x := Ne.symm eq
  refine .inr ⟨by simp [RelFrame.lookup, returnFrame, left, ne], ?_, fun _ => ?_⟩
  · apply List.find?_eq_none.2
    intro e he
    change e ∈ b :: params at he
    rcases List.mem_cons.1 he with rfl | mem
    · simpa [right] using ne
    · have different : e.name ≠ x := by
        intro same
        rw [← same, free e mem] at const
        cases const
      simpa using different
  · obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 const
    simp only [returnFrame, JoinFrozen.get_nil]
    exact ⟨first x ty k hk, last x ty k hk⟩

theorem close_transfer {R : Reader} {src : SourceProgram} (laws : StateLaws (R.setting src))
    (reads : R.Reads src) {t : CallTarget} {sig : EntrySig (R.setting src)} {ty written d}
    (decl : DeclarationAgrees R src t sig ty written d) {info : CallInfo (R.setting src)}
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (resultTy : info.resultTy = d.resultTy)
    (shape : ReturnShape info) (formed : sig.formed = true)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (named : result.name = info.contract.result ∧ result.ty = info.resultTy)
    {st : State (R.setting src)} {v : SValuation} (args : ReturnArgs (R.setting src) st info v params)
    {a1 a2 : ArrivalAt (R.setting src)} {before after : Store} {hist : (R.setting src).History}
    (first : ConstantsKept (R.setting src).toRelSetting before a1.store)
    (last : ConstantsKept (R.setting src).toRelSetting after a2.store)
    {root : Root} {w : Owned} (value : result.held = .owned w)
    (closed : ∀ e ∈ Prelude.closedInvariants (R.setting src) ty,
      ExitHolds (R.setting src).toRelSetting
        (returnFrame (R.setting src) [] ⟨sig.contract.result, root, .owned w, ty⟩ before after hist)
        sig.contract.result (e.atResult sig.contract.result))
    (closing : t.closes = true) (e : Ensures) (he : e ∈ Prelude.closedInvariants (R.setting src) ty) :
    ExitHolds (R.setting src).toRelSetting
      (returnFrame (R.setting src) params result a1.store a2.store a2.history)
      info.contract.result (returnClause (R.setting src) info.contract
        (returnFrame (R.setting src) params result a1.store a2.store a2.history)
        (e.atResult info.contract.result)) := by
  have promised := contract.trans decl.contract
  have name : info.contract.result = sig.contract.result := by
    have same := congrArg Contract.result promised
    exact same
  have constants : ∀ x u, (x, u) ∈ info.ctx.params → (R.setting src).constant x = none := by
    intro x u mem
    rw [ctx, decl.types] at mem
    obtain ⟨⟨y, z, flag⟩, hy, eq⟩ := List.mem_map.1 mem
    have same : y = x := (Prod.mk.inj eq).1
    rw [← same]
    exact Option.isNone_iff_eq_none.1 ((params_apart formed).2.2 _ hy).1
  have free : ∀ p ∈ params, (R.setting src).constant p.name = none := by
    intro p hp
    exact constants p.name p.ty (by rw [← args.1]; exact List.mem_map.2 ⟨_, hp, rfl⟩)
  have outside : info.contract.result ∉ info.ctx.params.map (·.1) := by
    rw [← args.1, List.map_map]
    exact (List.nodup_cons.1 args.2.1).1
  have listed : e ∈ info.contract.ensures := by
    rw [promised, Contract.promising, ite_eq_left closing]
    exact List.mem_append_right _ he
  have mem : e.atResult info.contract.result ∈ info.returnClauses :=
    List.mem_append_left _ (List.mem_map.2 ⟨e, listed, rfl⟩)
  have over := close_scope (decl.closeFormed closing) info.contract.result he
  let r : RootEntry (R.setting src).toRelSetting := ⟨sig.contract.result, root, .owned w, ty⟩
  let frame := returnFrame (R.setting src) params result a1.store a2.store a2.history
  obtain ⟨past, revalidated⟩ := countHistory_exists laws info.contract frame
  have like := close_like (a := r) (b := result) (h := hist) (j := past)
    name.symm named.1 value.symm (named.2.trans (resultTy.trans decl.result.1)).symm free first last
  have direct : ∀ x, ¬ StatedThrough x (e.atResult info.contract.result).1 := by
    intro x through
    obtain ⟨ne, ⟨u, hu, _⟩, _⟩ := read_parameter laws (fun y t k hk => (reads.constants y t k hk).1)
      shape outside mem x through
    have isConst := Or.resolve_left (over_names _ over (through_name _ through)) ne
    rw [constants x u hu] at isConst
    cases isConst
  have held := exitHolds_like like (.inl rfl) _ (fun _ => over_names _ over)
    (fun x through => absurd through (direct x)) (by rw [name]; exact closed e he)
  -- The clause reads through no argument, so it reads none of their lengths.
  have clauses := shape.clauses
  simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at clauses
  have rooted := return_rooted laws (fun y t k hk => (reads.constants y t k hk).1) shape mem
  have means := ReadMapProof.counted_holds laws
    (ReadMapProof.shaped_atResult laws info.contract.result (clauses.1 e listed))
    (ReadMapProof.countsRead_contract revalidated) (fun u hu => Or.inl (by
      cases sel : u.selection with
      | none => rfl
      | some _ => exact absurd (uses_through _ rooted u hu (by rw [sel]; rfl)) (direct _)))
  generalize e.atResult info.contract.result = clause at held means ⊢
  obtain ⟨s, tag⟩ := clause
  cases tag with
  | none => exact means.2 held
  | some v =>
    intro chosen
    exact means.2 (held ((ExitProof.isV_history (f := frame) past _ _).trans chosen))

end Kernel.DescribeProof.CalleeEnds
