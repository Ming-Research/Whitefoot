module

public import Whitefoot.DescribeProof.ClauseReads.Entry
public import Whitefoot.StateProof.CarriedOwed
public import Whitefoot.StateProof.Header.Invariants

/-!
# What a clause with no entry former reads (part L8)

A requirement and a type invariant carry no entry former
(`entryClause_over`). So each read of a root such a clause makes is of a name
or of what a name refers to at the point (`rootReads_plain`), and none is of
the store at the activation's entry (`uses_plain`). A caller's frame shows the
instance of a callee's clause by its own names, which this says of the
instance too.
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

open StateProof ClauseRoots RelSubst
open StateProof.HeaderInvariants (mem_rootReadsOf)

variable {A D : String → Prop}

/-- A read of the name `y`, one of `A`, or of what it refers to, where it is
one of `D`. -/
def PlainRead (A D : String → Prop) (y : String) (r : Term) : Prop :=
  (r = .name y ∧ A y) ∨ (r = .deref (.name y) ∧ A y ∧ D y)

/-- Each read of a root in the list is of a bound variable of `V` or plain. -/
def PlainReads (A D : String → Prop) (V : List String) (ts : List Term) : Prop :=
  ∀ r ∈ ts, ∀ y, r.rootName? = some y → y ∈ V ∨ PlainRead A D y r

private theorem plain_append {V : List String} {as bs : List Term} (ha : PlainReads A D V as)
    (hb : PlainReads A D V bs) : PlainReads A D V (as ++ bs) := fun r hr y hy =>
  (List.mem_append.1 hr).elim (fun h => ha r h y hy) (fun h => hb r h y hy)

private theorem plain_rootless {V : List String} {t : Term} (h : t.rootName? = none) : PlainReads A D V [t] := by
  intro r hr y hy
  rw [List.mem_singleton.1 hr, h] at hy
  cases hy

mutual
theorem term_plain {V : List String} :
    ∀ t : Term, NoEntry t → Rooted A D V t → PlainReads A D V t.formedReads
  | .lit .., _, _ => fun _ h => by cases h
  | .flt .., _, _ => fun _ h => by cases h
  | .name x, _, h => by
    intro r hr y hy
    rw [List.mem_singleton.1 hr] at hy ⊢
    cases Option.some.inj hy
    exact h.imp id fun a => .inl ⟨rfl, a⟩
  | .entry _, no, _ => False.elim no
  | .field t _, no, h => plain_append (term_plain t no h) (plain_rootless rfl)
  | .payload t _ _, no, h => plain_append (term_plain t no h) (plain_rootless rfl)
  | .measure t _, no, h => plain_append (term_plain t no h) (plain_rootless rfl)
  | .deref t, no, h => by
    refine plain_append (term_plain t no h.2) ?_
    cases t with
    | name x =>
      intro r hr y hy
      rw [List.mem_singleton.1 hr] at hy ⊢
      cases Option.some.inj hy
      obtain ⟨out, through⟩ := h.1 x rfl
      exact .inr (.inr ⟨rfl, h.2.resolve_left out, through⟩)
    | entry t => exact False.elim no
    | _ => exact plain_rootless rfl
  | .index t i, no, h =>
    plain_append (plain_append (term_plain t no.1 h.1) (term_plain i no.2 h.2)) (plain_rootless rfl)
  | .row _ _ args, no, h => terms_plain args no h
  | .add a b, no, h => plain_append (term_plain a no.1 h.1) (term_plain b no.2 h.2)
  | .sub a b, no, h => plain_append (term_plain a no.1 h.1) (term_plain b no.2 h.2)
  | .mul a b, no, h => plain_append (term_plain a no.1 h.1) (term_plain b no.2 h.2)

theorem terms_plain {V : List String} :
    ∀ ts : Terms, NoEntryTs ts → RootedTs A D V ts → PlainReads A D V ts.formedReads
  | .nil, _, _ => fun _ h => by cases h
  | .cons t r, no, h => plain_append (term_plain t no.1 h.1) (terms_plain r no.2 h.2)
end

private theorem reads_plain {V : List String} {t : Term} (no : NoEntry t) (h : Rooted A D V t) :
    PlainReads A D V t.reads := by
  unfold Term.reads Term.norm
  rw [normAt_noEntry t no]
  exact term_plain t no h

private theorem rel_plain {V : List String} :
    ∀ r : Rel, RelNoEntry r → RelRooted A D V r → PlainReads A D V r.reads
  | .truth1 _ a, no, h => rel_plain a no h
  | .truth2 _ a b, no, h => plain_append (rel_plain a no.1 h.1) (rel_plain b no.2 h.2)
  | .cmp _ _ _, no, h | .defined _ _ _, no, h | .paired _ _, no, h =>
    plain_append (reads_plain no.1 h.1) (reads_plain no.2 h.2)
  | .isV _ _ _, no, h | .bare _, no, h => reads_plain no h
  | .unchanged _, no, _ => False.elim no

private theorem scoped_plain {Ok : String → Prop} {leaf : List Term} :
    ∀ (bs : List Binder) (V : List String), BindersRooted A D V bs → BoundsIn Ok NoEntry V bs →
      (∀ r ∈ leaf, ∀ y, r.rootName? = some y → y ∈ V ∨ y ∈ bs.map (·.var) ∨ PlainRead A D y r) →
      ∀ r ∈ scopedRoots V leaf bs, ∃ y, PlainRead A D y r
  | [], V, _, _, hl, r, hr => by
    obtain ⟨hr, y, hy, out⟩ := mem_rootReadsOf.1 hr
    exact ⟨y, ((hl r hr y hy).resolve_left out).resolve_left List.not_mem_nil⟩
  | b :: bs, V, h, over, hl, r, hr => by
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨hr, y, hy, out⟩ := mem_rootReadsOf.1 hr
      exact ⟨y, (plain_append (reads_plain over.1.1.1 h.1.1) (reads_plain over.1.2.1 h.1.2) r hr y hy).resolve_left
        out⟩
    · refine scoped_plain bs (b.var :: V) h.2 over.2 (fun r hr y hy => ?_) r hr
      rcases hl r hr y hy with h | h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 h with h | h
        · exact .inl (List.mem_cons.2 (.inl h))
        · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- A clause with no entry former reads each root at a name or through one. -/
theorem rootReads_plain {Ok : String → Prop} {s : Stated} (h : StatedRooted A D s) (over : StatedOver Ok s) :
    ∀ r ∈ s.rootReads, ∃ y, PlainRead A D y r := by
  intro r hr
  cases s with
  | rel q =>
    obtain ⟨hr, y, hy, out⟩ := mem_rootReadsOf.1 hr
    exact ⟨y, (rel_plain q over.1 h r hr y hy).resolve_left out⟩
  | range c =>
    refine scoped_plain c.binders [] h.1 over.1 (fun r hr y hy => .inr ?_) r hr
    have leaf : ∃ g ∈ c.guards ++ c.concl, r ∈ g.reads := by
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨g, hg, hr⟩ := List.mem_flatMap.1 hr
        exact ⟨g, List.mem_append_left _ hg, hr⟩
      · obtain ⟨g, hg, hr⟩ := List.mem_flatMap.1 hr
        exact ⟨g, List.mem_append_right _ hg, hr⟩
    obtain ⟨g, hg, hr⟩ := leaf
    exact rel_plain g (over.2 g hg).1 (h.2 g hg) r hr y hy

/-! ## No use is of the entry store -/

def NowUses (us : List ReadUse) : Prop := ∀ u ∈ us, u.selection ≠ some true

private theorem now_append {as bs : List ReadUse} (ha : NowUses as) (hb : NowUses bs) : NowUses (as ++ bs) :=
  fun u hu => (List.mem_append.1 hu).elim (ha u) (hb u)

mutual
private theorem term_now {bs : List Binder} : ∀ t whole : Term, NoEntry t → NowUses (Term.usesIn bs whole t)
  | .lit .., _, _ => fun _ h => by simp [Term.usesIn] at h
  | .flt .., _, _ => fun _ h => by simp [Term.usesIn] at h
  | .name x, whole, _ => by
    intro u hu
    simp only [Term.usesIn] at hu
    split at hu
    · cases hu
    · rw [List.mem_singleton.1 hu]
      exact fun h => by cases h
  | .entry _, _, no => False.elim no
  | .field t _, whole, no => by
    simpa only [Term.usesIn] using term_now t whole no
  | .payload t _ _, whole, no => by
    simpa only [Term.usesIn] using term_now t whole no
  | .measure t _, whole, no => by
    simpa only [Term.usesIn] using term_now t whole no
  | .deref t, whole, no => by
    have ih := term_now (bs := bs) t whole no
    cases t with
    | name x =>
      intro u hu
      simp only [Term.usesIn, List.mem_singleton] at hu
      rw [hu]
      exact fun h => by cases h
    | entry t => exact False.elim no
    | _ => simpa only [Term.usesIn] using ih
  | .index t i, whole, no => by
    simpa only [Term.usesIn] using now_append (term_now t whole no.1) (term_now i i no.2)
  | .row _ _ args, _, no => by
    simpa only [Term.usesIn] using terms_now args no
  | .add a b, _, no => by
    simpa only [Term.usesIn] using now_append (term_now a a no.1) (term_now b b no.2)
  | .sub a b, _, no => by
    simpa only [Term.usesIn] using now_append (term_now a a no.1) (term_now b b no.2)
  | .mul a b, _, no => by
    simpa only [Term.usesIn] using now_append (term_now a a no.1) (term_now b b no.2)

private theorem terms_now {bs : List Binder} : ∀ ts : Terms, NoEntryTs ts → NowUses (Terms.usesIn bs ts)
  | .nil, _ => fun _ h => by simp [Terms.usesIn] at h
  | .cons t r, no => by
    simpa only [Terms.usesIn] using now_append (term_now t t no.1) (terms_now r no.2)
end

private theorem readUses_now {bs : List Binder} {t : Term} (no : NoEntry t) : NowUses (t.readUses bs) := by
  unfold Term.readUses Term.norm
  rw [normAt_noEntry t no]
  exact term_now t t no

private theorem rel_now {bs : List Binder} : ∀ r : Rel, RelNoEntry r → NowUses (r.readUses bs)
  | .truth1 _ a, no => rel_now a no
  | .truth2 _ a b, no => now_append (rel_now a no.1) (rel_now b no.2)
  | .cmp _ _ _, no | .defined _ _ _, no | .paired _ _, no => now_append (readUses_now no.1) (readUses_now no.2)
  | .isV t _ v, no => by
    show NowUses (Term.usesIn bs (.payload (t.normAt false) v "") (t.normAt false))
    rw [normAt_noEntry t no]
    exact term_now t _ no
  | .bare _, no => readUses_now no
  | .unchanged _, no => False.elim no

private theorem binders_now {Ok : String → Prop} : ∀ (bs : List Binder) (V : List String) (pre : List Binder),
    BoundsIn Ok NoEntry V bs → NowUses (binderUses pre bs)
  | [], _, _, _ => fun _ h => by cases h
  | b :: bs, V, pre, over =>
    now_append (now_append (readUses_now over.1.1.1) (readUses_now over.1.2.1))
      (binders_now bs (b.var :: V) (pre ++ [b]) over.2)

/-- A clause with no entry former reads nothing at the activation's entry. -/
theorem uses_plain {Ok : String → Prop} {s : Stated} (over : StatedOver Ok s) :
    ∀ u ∈ s.readUses, u.selection ≠ some true := by
  cases s with
  | rel r => exact rel_now r over.1
  | range c =>
    refine now_append (binders_now c.binders [] [] over.1) fun u hu => ?_
    obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hu
    exact rel_now g (over.2 g hg).1 u hu

/-! ## The clauses of an entry -/

variable {σ : StateSetting}

private theorem over_replaced {K Ok : String → Prop} {b : String} {u : Term} {s : Stated}
    (h : StatedOver (fun z => z = b ∨ K z) s) (hu : NoEntry u ∧ ∀ w ∈ Frames.occ u, Ok w) (hk : ∀ z, K z → Ok z) :
    StatedOver Ok (s.substMany [(b, u)]) := by
  refine CarriedOwed.statedOver_subst (fun z hz => ?_) s h
  by_cases hzb : z = b
  · rw [img_some (l := [(b, u)]) (u := u) (by rw [hzb]; exact lookup_cons_eq)]
    exact hu
  · rw [img_none (l := [(b, u)]) (by rw [lookup_cons_ne hzb]; rfl)]
    exact ⟨trivial, fun w hw => by rw [List.mem_singleton.1 hw]; exact hk z (hz.resolve_left hzb)⟩

/-- A clause an entry state adds carries no entry former, and names parameters
and named constants alone. -/
theorem entryClause_over {sig : EntrySig σ} (formed : sig.formed = true) :
    ∀ s ∈ entryClauses σ sig,
      StatedOver (fun y => y ∈ sig.contract.params ∨ (σ.toRelSetting.constant y).isSome = true) s := by
  have hf := formed
  unfold EntrySig.formed at hf
  simp only [Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hN⟩, hD⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hnames : sig.params.map (·.1) = sig.contract.params := beq_iff_eq.1 hN
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · refine statedOver_of_formed req_ne_post (fun B x h => (rootTy_cases h).imp id (Or.imp (fun h => ?_) id)) s
      (Option.isNone_iff_eq_none.1 (hA s hs))
    rw [← hnames]
    simpa using h
  · unfold entryInvariants at hs
    obtain ⟨⟨x, c, k⟩, hm, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hm, hk⟩ := List.mem_filter.1 hm
    have hk' : k = .requirement := beq_iff_eq.1 hk
    subst hk'
    have hc := hB (x, c, .requirement) hm
    simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true] at hc
    obtain ⟨⟨y, ty, r⟩, hy, hc⟩ := hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hyx, hform⟩ := hc
    have hyx : y = x := hyx
    subst hyx
    have hx : y ∈ sig.contract.params := by
      rw [← hnames]
      exact List.mem_map.2 ⟨(y, ty, r), hy, rfl⟩
    obtain ⟨bt, hform⟩ := any_some hform
    have hformed : statedFailure σ.toRelSetting
        { ({ sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) } : PlaceCtx σ.toRelSetting) with
          binder := some ((σ.carriedClause c).1, bt) } .typeInvariant (σ.carriedClause c).2 = none :=
      Option.isNone_iff_eq_none.1 hform
    dsimp only
    refine over_replaced (K := fun z => (σ.toRelSetting.constant z).isSome = true)
      (statedOver_of_formed inv_ne_post
        (fun B z h => rootTy_binder (q0 := ((σ.carriedClause c).1, bt)) rfl h) _ hformed) ?_ (fun _ => .inr)
    split
    · exact ⟨trivial, fun w hw => .inl (by rw [List.mem_singleton.1 hw]; exact hx)⟩
    · exact ⟨trivial, fun w hw => .inl (by rw [List.mem_singleton.1 hw]; exact hx)⟩

/-- Every clause of an entry is owed at a call, with the call's arguments for
the parameters. -/
theorem clause_owed {sig : EntrySig σ} {args : List Term} {s : Stated} (hs : s ∈ entryClauses σ sig) :
    ∃ k i, Obligation.holds k i (s.substMany (sig.contract.params.zip args)) none ∈
      owedAtCall sig.contract args ++ invariantsOwedAtCall σ sig args := by
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨i, hi⟩ := mem_zipIdx (sig.contract.requires.map (·.substMany (sig.contract.params.zip args))) 0 _
      (List.mem_map.2 ⟨s, hs, rfl⟩)
    exact ⟨_, i, List.mem_append_left _ (List.mem_map.2 ⟨_, hi, rfl⟩)⟩
  · obtain ⟨i, hi⟩ := mem_zipIdx _ 0 _ hs
    exact ⟨_, i, List.mem_append_right _ (List.mem_map.2 ⟨_, hi, rfl⟩)⟩

end ClauseReads
end Kernel
