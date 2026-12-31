module

public import Whitefoot.DescribeProof.Expressions.ExchangeProved
public import Whitefoot.DescribeProof.Expressions.ExchangeSecond
public import Whitefoot.DescribeProof.Expressions.ExchangeBorrow
public import Whitefoot.DescribeProof.Expressions.ExchangeReadAt

/-! # The first exchange operand across the walk of the second [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend RootTypes HeldReferences

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The second operand's own walk witnesses the value at each consumption. -/
theorem ExchangeSite.words (u : ExchangeSite R src m prior)
    (typing : ExchangeTyping (R.source src) (R.params src) (R.stateParams src))
    (h : DescribePremises w permits src env start received) :
    ExchangeWords u.f.readAct u.b.store u.endWalk.store u.bs := by
  have four : OnEdge R src m prior u.s u.f (u.as ++ u.bs ++ [u.i,u.j,u.c,u.d]) u.st u.a u.held :=
    OnEdge.next (later := [.lit u.name .unit u.ty]) (by simpa using u.row.1)
  have ordinary := (exchange_writes_on_edge h.accepts h.reads h.laws typing u.lookup four u.listed u.inside u.kids
    u.swap u.args u.arg₁ u.arg₂ u.firstActs u.secondActs u.ri u.rj u.wc u.wd).2.1
  obtain ⟨_,_,_,_,_,_,_,_,typed,_⟩ := exchange_source h.accepts h.reads h.laws typing u.lookup four u.listed
    u.inside u.kids u.swap u.args
  rw [u.args] at typed
  exact exchange_operand_words (R := R) (program := src) (reading_key u.listed) (reading_measure u.listed)
    u.plain (typed u.right (List.mem_cons_of_mem _ List.mem_cons_self)).1 u.arg₂ ordinary u.secondActs u.secondWalk

/-- The properties required here precede the second walk. A selector
inside this activation must be backed by a key set before consumption. -/
structure BeforeExchange (u : ExchangeSite R src m prior) (v : SValuation)
    (A : Place → (R.setting src).Ty → Prop) : Prop where
  alive : Alive (R.setting src) (u.st.applyAll u.as) v u.b A
  unbound : ∀ ref, u.l.through = some ref → (u.st.applyAll u.as).holdersOf ref = [] →
    ((u.b.place ref).bind u.b.store.get?).isNone = true
  selectors : ∀ r k pos g, (r,k) ∈ (u.st.applyAll u.as).roots → u.b.place r = some pos →
    (R.setting src).refValid u.b.history pos.root = true → u.b.store.get? pos = some g →
    ∀ key ∈ g.selectors, outsideAct u.f.readAct key = true ∨
      ∃ s, Emptied s u.b.store ∧ selectorBacked (s.get? key) = true

theorem ExchangeSite.cuts (u : ExchangeSite R src m prior)
    (typing : ExchangeTyping (R.source src) (R.params src) (R.stateParams src))
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (sources : ∀ v, u.mid v → CoversUnder (R.setting src) (u.st.applyAll u.as) u.b v →
      ∃ A, BeforeExchange u v A) :
    ExchangeCuts u.l (u.st.applyAll u.as) u.b u.mid ((u.st.applyAll u.as).applyAll u.bs) u.endWalk u.out := by
  let S := u.st.applyAll u.as
  have edge := u.located.edge.on
  have know := FormalsApart.runsKnown covered formed h.static
  have once := exchange_roots_once know h.accepts edge
  have placed : NamesPlaced u.rd.names u.f.readAct S u.b u.mid := by
    intro v hv cv x r scope
    exact OwnWriteApart.value_place (u.located.edge.placed v hv cv)
      (edge.named h.accepts h.reads h.laws u.lookup u.listed scope).2
  have words := u.words typing h
  obtain ⟨wf,acts⟩ := edge.formed h.accepts h.reads h.laws
  obtain ⟨bs,last⟩ := RootTypes.formed_append acts
  have empties := (operands_empty u.rd u.fuel).place _ _ _ u.secondActs
  have rootless := Formed.place_rootless u.secondActs
  have inputs : ∀ z, u.out z → CoversUnder (R.setting src) (S.applyAll u.bs) u.endWalk z →
      ∀ ref, u.l.through = some ref → referenceValid (S.applyAll u.bs) u.endWalk z ref = true ∧
        TemporaryResolves (R.setting src) (S.applyAll u.bs) z u.endWalk ref := by
    intro z hz cz ref via
    obtain ⟨v,hv,cv,after⟩ := after_taken h.laws u.located.second empties wf bs (fun pre post eq x r scope => by
      have front := bs
      rw [eq, FormsProof.actsFormed_append, Bool.and_eq_true] at front
      rw [BindingKeys.formal_after h.laws r wf front.1 fun act mem =>
        rootless act (by rw [eq]; exact List.mem_append_left _ mem)]
      exact (edge.named h.accepts h.reads h.laws u.lookup u.listed scope).1) placed z hz cz
    obtain ⟨A,facts⟩ := sources v hv cv
    have there := owned_root (owned_of_get u.px)
    have used := exchange_in_use (later := [u.j,u.c,u.d,.lit u.name .unit u.ty]) h.laws wf bs rootless u.ri
      (Bool.and_eq_true_iff.1 last).1 (u.located.refersFirst v hv cv u.p u.ks rfl).2
    have found := (u.located.refersFirst v hv cv u.p u.ks rfl).1 (after.store.exists_before there u.existsP) used
    have all : S.actsFormed ((u.bs ++ [u.i,u.j]) ++ [u.c,u.d,.lit u.name .unit u.ty]) = true := by
      rw [List.append_assoc]; exact acts
    obtain ⟨front,back⟩ := RootTypes.formed_append all
    have storage := exchange_storage h.laws wf found u.wc front (Bool.and_eq_true_iff.1 back).1
    obtain ⟨⟨t,one,place⟩,valid,resolves⟩ := storage.2 ref via
    obtain ⟨g,tr,ty,content,typed,refer,sel⟩ := HeldReferences.through_parts place
    have moves : ∀ r k pos g, (r,k) ∈ S.roots → u.b.place r = some pos →
        (R.setting src).refValid u.b.history pos.root = true → u.b.store.get? pos = some g →
        ∀ x j y, Act.write x [] .consumed j ∈ u.bs → u.b.place x = some y →
          u.p.root ≠ y.root ∧ (∃ z, u.b.store.root? y.root = some (.owned (.int 64 false z))) ∧
          ∀ key ∈ g.selectors, key.root ≠ y.root := by
      intro r k pos g mem loc live stored x j y move at_
      obtain ⟨binding,away⟩ := exchange_move_root u.secondActs placed hv cv bs u.located.second ⟨z,hz⟩ u.px move
      cases Option.some.inj (at_.symm.trans binding)
      obtain ⟨s,n,earlier,int⟩ := words.word x j move
      have old : u.b.store.root? (.binding u.f.readAct x) = some (.owned (.int 64 false n)) := by
        rcases earlier.roots (.binding u.f.readAct x) with same | gone
        · exact same.symm.trans int
        rw [gone] at int; cases int
      refine ⟨away,⟨n,old⟩,fun key hk => ?_⟩
      rcases facts.selectors r k pos g mem loc live stored key hk with out | ⟨a,lead,backed⟩
      · change key.root ≠ .binding u.f.readAct x
        intro same
        simp [outsideAct,same] at out
      rcases lead.roots (.binding u.f.readAct x) with same | gone
      · exact exchange_index_misses (same.symm.trans old) backed
      rw [gone] at old; cases old
    by_cases empty : S.holdersOf ref = []
    · have none_ := facts.unbound ref via empty
      have temp : S.temporaryReference (S.canon ref) = true := by
        rcases exchange_unheld_source empty valid content with ⟨p,loc,_,stored⟩ | now
        · rw [loc,Option.bind_some,stored] at none_; cases none_
        exact now.1
      refine ⟨(exchange_temporary_after h.laws u.secondActs bs after cv cz content typed temp none_).1,?_⟩
      intro _ g' tr' ty' value type refers
      have carry := after.carried
      have name := carry.names ref (known_of_content content)
      rw [name,carry.content (has_of_tyOf typed),content] at value
      rw [name,carry.type (has_of_tyOf typed),typed] at type
      cases Option.some.inj value
      cases Option.some.inj type
      cases Option.some.inj (refer.symm.trans refers)
      obtain ⟨_,only,at_,kept,_⟩ := resolves empty g tr ty content typed refer
      cases (List.cons.inj (one.symm.trans only)).1
      have picked := (filter_carried carry (known_of_content content) (has_of_tyOf typed)).trans one
      obtain ⟨e,shape,above⟩ := selected_below sel
      have mem : e ∈ heldPlaces g := by
        rcases shape with ⟨_,rfl⟩ | ⟨_,_,_,rfl,inside⟩
        · exact List.mem_singleton_self _
        exact inside
      obtain ⟨tg,chosen,now⟩ := after.source_after (known_of_content content) (has_of_tyOf typed)
        (held := g) (ty := ty) ⟨t,one,at_⟩
        (fun t one _ => by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.1 (exchange_writable h.laws wf u.wc front (Bool.and_eq_true_iff.1 back).1 via typed one)).1)
        mem (by rw [← (covers_iff.1 above).1]; exact there)
      cases (List.cons.inj (picked.symm.trans chosen)).1
      refine ⟨t,picked,now,?_,exchange_temporary_paths after cv cz resolves empty content typed refer picked sel there ?_⟩
      · unfold InputsKept at kept ⊢
        rw [carry.adds.joins]; exact kept
      intro r k pos mem loc live h' el val ty' known x hx root
      refine exchange_retain_spot h.laws wf once bs ((Formed.argument_walks u.rd u.fuel).place _ _ _ u.secondActs)
        u.located.second hz cv facts.alive r k pos mem loc live h' el val ty' known x hx root ?_
      have own : S.formal? r = none := by
        cases is_ : S.formal? r with
        | none => rfl
        | some d =>
          obtain ⟨tr,typed,refer⟩ := Option.bind_eq_some_iff.1 ty'
          rw [facts.alive.clean r k tr mem (.inl (by rw [is_]; rfl)) typed (by rw [refer]; rfl)] at known
          cases known
      exact moves r k pos h' mem loc live ((ordinary_held cv mem own loc).1.trans val)
    have held := referenceValid_held valid empty
    obtain ⟨⟨r,k⟩,mem,pos,loc,live,same⟩ := heldReferenceValid_source held empty
    have move := moves r k pos g (holder_kind mem).1 loc live ((sameHeld_eq same).trans content)
    obtain ⟨⟨tg,only,target⟩,_⟩ := exchange_first_source know h.accepts so.execution edge u.wc hv cv
      facts.alive via empty held content typed refer
    have spare : PassedLive.Spared g u.b u.bs := by
      intro x j y used at_
      obtain ⟨away,_,keys⟩ := move x j y used at_
      obtain ⟨e,shape,above⟩ := selected_below sel
      refine exchange_consume_protected (e := e) ?_ ?_ (fun eq => away ((covers_iff.1 above).1.trans eq)) keys
      · rcases shape with ⟨_,rfl⟩ | ⟨_,_,_,rfl,inside⟩
        · exact List.mem_singleton_self _
        exact inside
      rintro b es ks rfl z hz
      obtain ⟨_,_,_,_,run⟩ := targetAt_run target
      exact (covers_iff.1 (run.each z hz).1).1
    obtain ⟨live',still⟩ := exchange_spared_binding h.laws u.secondActs once bs u.located.second hz after empty held
      content typed sel spare move
    exact ⟨Bool.or_eq_true_iff.2 (.inl live'),fun absurd => (still absurd).elim⟩
  constructor
  · intro v hv cv ref via holders live g tr ty content typed refer
    obtain ⟨A,facts⟩ := sources v hv cv
    exact exchange_first_source know h.accepts so.execution edge u.wc hv cv facts.alive via holders live content typed refer
  · exact fun z hz cz ref via => (inputs z hz cz ref via).1
  · intro z hz cz ref via empty g tr ty content typed refer t one _
    obtain ⟨_,only,_,_,paths⟩ := (inputs z hz cz ref via).2 empty g tr ty content typed refer
    cases (List.cons.inj (one.symm.trans only)).1
    exact paths

end Kernel.DescribeProof
