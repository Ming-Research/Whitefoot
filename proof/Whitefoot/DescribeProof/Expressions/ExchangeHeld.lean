module

public import Whitefoot.DescribeProof.Expressions.ExchangeDestination
public import Whitefoot.DescribeProof.Expressions.ExchangeOther
public import Whitefoot.DescribeProof.Expressions.ExchangeKept
public import Whitefoot.DescribeProof.Expressions.ExchangeListing
public import Whitefoot.DescribeProof.Expressions.LaterUses
public import Whitefoot.DescribeProof.HeldReferences.Apart
public import Whitefoot.DescribeProof.HeldReferences.NumberThrough

/-! # A held second operand at the cut after the first write [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {p q base : Place} {x y : Owned} {g : Held} {ref root old : String}
  {bt : σ.Ty} {steps : Path} {l r : PlaceAt} {right ver : String} {op : Act σ}
  {prior out : SValuation → Prop} {A : Place → σ.Ty → Prop}

/-- The second act is formed only where the reference cannot be to
the number of selected entries. Its targets are those before the
first write. -/
theorem exchange_unmarked (laws : StateLaws σ) (wf : S.WellFormed = true)
    (form : op.formedIn S = true) (via : r.through = some ref) {last leftName : String}
    (formed : (Act.through ref r.path (.value leftName) last : Act σ).formedIn (S.perform op) = true)
    {tr : σ.Ty} (typed : S.tyOf (S.canon ref) = some tr) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t]) :
    t.entriesLength = false := by
  have made : r.writing leftName last = some (.through ref r.path (.value leftName) last : Act σ) := by
    simp only [PlaceAt.writing,via]
  exact writable_ordinary (exchange_writable laws wf made (before := [op]) (by simp [State.actsFormed,form])
    formed via typed one)

/-- The write path follows from the first act alone. Neither case uses
the second act's execution. -/
theorem exchange_first_reached (laws : StateLaws σ) (wf : S.WellFormed = true)
    (alive : AliveNumbers S v a A) (made : l.writing right ver = some op)
    (formed : op.formedIn S = true) (taken : ActsTaken σ S [op] a b prior out)
    (given : prior v) (cv : CoversUnder σ S a v) (dest : l.Is S a v p) :
    ∃ tp, HeldReferences.Reached σ a.store A p tp := by
  obtain ⟨batch,fresh,step⟩ := prepare_one taken v given cv
  unfold PlaceAt.writing at made
  split at made
  · rename_i name via
    cases made
    obtain ⟨t,z,_,_,_,one,_,found,_,_,_,attr,_⟩ := step
    obtain ⟨⟨target,only,place⟩,valid,resolves⟩ := dest.2 name via
    rw [evalAll_supply v S batch fresh] at one
    have eq : [target] = [t] := only.symm.trans one
    cases eq
    rw [throughPlace_supply fresh,place] at found
    cases found
    obtain ⟨_,_,_,_,typed,_⟩ := HeldReferences.through_parts place
    exact number_through_led laws wf cv alive (has_of_tyOf typed) valid resolves
      (placesKnown_act (path := l.path) rfl formed) only place (through_ordinary formed only) attr
  · obtain ⟨name,at_,rfl⟩ := Option.map_eq_some_iff.1 made
    obtain ⟨z,_,valid,found,_,_,_,attr,_,_,_,alike,_⟩ := step
    rw [placeUnder_supply fresh,(dest.1 name at_).1] at found
    cases found
    rw [leadsAlike_supply fresh] at alike
    exact write_led wf alive cv formed valid (dest.1 name at_).1 attr alike

/-- The candidate selected for the first write cannot be the binding
of the second reference. This also covers a temporary first operand. -/
theorem exchange_chosen_misses (laws : StateLaws σ) (wf : S.WellFormed = true)
    (alive : AliveNumbers S v a A) (cv : CoversUnder σ S a v)
    (dest : l.Is S a v p) (first : a.store.get? p = some (.owned x))
    (via : l.through = some ref) (known : S.placesKnown ref = true)
    {tg : RefTarget} (mem : tg ∈ S.targetsOf S.nodes.length ref)
    (chosen : tg.selected v (evalAll σ v S) = true)
    {h : Place} (loc : a.place tg.root = some h) (stored : a.store.get? h = some g)
    (refers : g.targets.isNone = false) : False := by
  obtain ⟨⟨t,only,place⟩,valid,resolves⟩ := dest.2 ref via
  have eq : tg ∈ [t] := only ▸ List.mem_filter.2 ⟨mem,chosen⟩
  obtain rfl := List.mem_singleton.1 eq
  obtain ⟨val,tr,ty,content,typed,refer,sel⟩ := HeldReferences.through_parts place
  have hit : targetAt σ S v a.store tg val ty = true := by
    by_cases empty : S.holdersOf ref = []
    · obtain ⟨_,one,at_,_⟩ := resolves empty val tr ty content typed refer
      cases (List.cons.inj (only.symm.trans one)).1
      exact at_
    · have tracked := numbers_ref laws wf cv alive (referenceValid_held valid empty) empty
      obtain ⟨_,one,at_⟩ := WithNumbers.selected_name laws (canon_of_has wf (has_of_tyOf typed)) tracked content typed refer known
      cases (List.cons.inj (only.symm.trans one)).1
      exact at_
  obtain ⟨_,_,there,_,roots⟩ := HeldReferences.target_root cv hit
  cases Option.some.inj (loc.symm.trans there)
  obtain ⟨e,shape,above⟩ := selected_below sel
  have atRoot := roots e (.inr (by
    rcases shape with ⟨_,rfl⟩ | ⟨_,_,_,rfl,inside⟩
    · exact List.mem_singleton_self _
    · exact inside))
  obtain ⟨u,owned,_⟩ := rel_get?_owned (r := p.root) (path := p.path) first
  rw [(covers_iff.1 above).1,atRoot,(OwnWriteHistory.holds_whole stored refers).2] at owned
  cases Option.some.inj owned
  cases refers

open EventCut PlaceReads FirstAccess

/-- Follow a held operand from this event's two reads through its
first write. The failure alternatives identify a local selector or
an unselected candidate that versions the binding. The physical and symbolic addresses agree at other roots, for
plain ordinary targets and for plain whole bindings. -/
theorem exchange_held_at {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty}
    {pre post : List (Ev Ty)} {left right_ : RPlace Ty}
    (I : Inside d pre post (.swap left right_))
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + (lead d pre left right_).length)
    (plain : d.st.reach.redirect = []) {next : Row P} (row : d.row = Row.exchange p q next)
    {u z : Held} (readP : d.store.get? p = some u) (readQ : d.store.get? q = some z)
    (kept : KeepsComplete d.store a.store)
    (laws : StateLaws σ) (wf : S.WellFormed = true) (once : RootsMade.OneEach S)
    (alive : AliveNumbers S v a A) (made : l.writing right ver = some op)
    {last leftName : String}
    (formed : S.actsFormed [op,.through ref r.path (.value leftName) last] = true)
    (taken : ActsTaken σ S [op] a b prior out) (given : prior v) (cv : CoversUnder σ S a v)
    (dest : l.Is S a v p) (other : r.Is S a v q) (via : r.through = some ref)
    (first : a.store.get? p = some (.owned x)) (second : a.store.get? q = some (.owned y))
    (saved : contentIn (evalAll σ v S) (S.canon right) = some (.owned y))
    (safe : p.covers q = true → p = q)
    (write : Writes.Wrote S (S.perform op) a w root old bt base p steps (some (.owned y)))
    (memo : evalAll σ w S = evalAll σ v S) (places : w.place = v.place) (took : w.took = v.took)
    (after : CoversUnder σ (S.perform op) b w) (holders : S.holdersOf ref ≠ []) :
    (∃ h key, contentIn (evalAll σ v S) (S.canon ref) = some h ∧ key ∈ h.selectors ∧
      p.covers key = true ∧ ¬ EntryKey d.m.store d.b d.f.act key) ∨
    (∃ name t k, l.through = some name ∧ t ∈ S.targetsOf S.nodes.length name ∧
      t.selected v (evalAll σ v S) = false ∧ (t.root,k) ∈ S.holdersOf ref ∧
      (let T := S.perform op
       T.temporaryReference (T.canon ref) = true ∨ T.holdersOf ref ≠ [] →
         ∃ rv ∈ S.holdersOf ref, rv ∈ T.holdersOf ref ∧ (∀ target ∈ S.targetsOf S.nodes.length name, rv.1 ≠ target.root) ∧
           ∀ u ∈ S.holdersOf ref, u ∈ T.holdersOf ref → ∀ h, a.place u.1 = some h →
             σ.refValid a.history h.root = true → a.store.get? h ≠ contentIn (evalAll σ v S) (S.canon ref))) ∨
    (let T := S.perform op
     ∃ tg h tr ty, (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [tg] ∧
       contentIn (evalAll σ w T) (T.canon ref) = some h ∧ T.tyOf (T.canon ref) = some tr ∧
       σ.referent tr = some ty ∧ targetAt σ T w b.store tg h ty = true ∧
       selectedPlace σ b.store (contentIndex (evalAll σ w T)) ty h (r.path.canonical T.canon) = some q ∧
       referenceValid T b w ref = true ∧ TemporaryResolves σ T w b ref ∧
       (tg.root ≠ root ∨ (tg.capture = .plain ∧ (T.formal? tg.root = none ∨ (tg.path = [] ∧ r.path = []))) →
          ({r with root := none} : PlaceAt).Is T b w q)) := by
  obtain ⟨⟨tg,one,place⟩,valid,_⟩ := other.2 ref via
  obtain ⟨g,tr,ty,content,typed,refer,sel⟩ := HeldReferences.through_parts place
  have live := referenceValid_held valid holders
  obtain ⟨⟨holder,k⟩,mem,h,loc,ok,same⟩ := heldReferenceValid_source live holders
  have stored := (sameHeld_eq same).trans content
  have slots : ∀ run es ks, g = .range run es ks → ExchangeSlots run.toPlace es := by
    rintro run es ks rfl
    exact (exchange_held_slots I count kept stored sel safe).1
  by_cases keys : ∀ key ∈ g.selectors, p.covers key = false
  · right
    obtain ⟨form,tail⟩ := RootTypes.formed_cons formed
    have known := placesKnown_before laws wf (acts := [op]) (by simp [State.actsFormed,form]) typed
      (placesKnown_act (path := r.path) (ref := ref) rfl (RootTypes.formed_cons tail).1)
    have canon := canon_of_has wf (has_of_tyOf typed)
    obtain ⟨listed,_,link,types⟩ := holder_link_of_plain laws wf alive.plain mem
    have own : S.formal? holder = none := by
      cases eq : S.formal? holder with
      | none => rfl
      | some d =>
        have no := alive.clean holder k tr listed (.inl (by rw [eq]; rfl))
          (types.symm.trans typed) (by rw [refer]; rfl)
        unfold State.placesKnown at link known
        rw [known_canon S _ canon,known] at link
        exact nomatch link.trans no
    have refers : g.targets.isNone = false := by
      obtain ⟨_,shape,_⟩ := selected_below sel
      rcases shape with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;> rfl
    by_cases survivor : ∃ rv ∈ S.holdersOf ref, rv ∈ (S.perform op).holdersOf ref ∧
        ∃ pos, a.place rv.1 = some pos ∧ σ.refValid a.history pos.root = true ∧ a.store.get? pos = some g
    · right
      obtain ⟨⟨r',k'⟩,oldMem,later,pos',placed,still,found⟩ := survivor
      have value : contentIn (evalAll σ w (S.perform op)) ((S.perform op).canon ref) = some g := by
        rw [write.rooted.canon,write.same.content _ (has_of_tyOf typed),memo,content]
      obtain ⟨pos,got,test⟩ := exchange_history_at made taken given cv dest saved first
        (holder_kind oldMem).1 placed still found (selected_below sel) slots safe
      have held := PassedLive.holder_valid later pos (test.2 keys) got value
      have unmarked := exchange_unmarked laws wf form via (RootTypes.formed_cons tail).1 typed one
      have tracked := (numbers_ref laws wf cv alive live holders).ordinary (fun t eq => by
        rw [targetsOf_canon _ canon,one] at eq
        cases eq
        exact unmarked)
      obtain ⟨_,only,settled⟩ := tracked_name canon tracked content typed refer known
      cases (List.cons.inj (one.symm.trans only)).1
      obtain ⟨tp,led⟩ := exchange_first_reached laws wf alive made form taken given cv dest
      have put := (exchange_first_history made taken given cv dest saved).1
      obtain ⟨chosen,now,type,source,selected⟩ := exchange_destination laws wf write memo places took
        alive.aligned led put safe one content typed settled sel slots keys
      have valid' : referenceValid (S.perform op) b w ref = true := Bool.or_eq_true_iff.2 (.inl held)
      have resolves : TemporaryResolves σ (S.perform op) w b ref := by
        intro empty
        rw [empty] at later
        cases later
      refine ⟨tg,g,tr,ty,chosen,now,type,refer,source.at_,selected,valid',resolves,?_⟩
      intro route
      refine ⟨fun _ eq => (nomatch eq), fun name eq => ?_⟩
      obtain rfl : ref = name := Option.some.inj (via.symm.trans eq)
      have chosen' := List.mem_filter.1 (show tg ∈ ((S.perform op).targetsOf (S.perform op).nodes.length ref).filter
        (RefTarget.selected w (evalAll σ w (S.perform op))) by rw [chosen]; simp)
      refine ⟨⟨tg,chosen,?_⟩,valid',resolves⟩
      rcases route with otherRoot | ⟨capture,ordinary⟩
      · have among : tg ∈ S.targetsOf S.nodes.length ref :=
          (List.mem_filter.1 (show tg ∈ (S.targetsOf S.nodes.length ref).filter
            (RefTarget.selected v (evalAll σ v S)) by rw [one]; simp)).1
        exact exchange_other_address (b := b) wf write memo places took otherRoot among place
          chosen'.2 now (by rw [type]; exact refer) selected
      rcases ordinary with ordinary | ⟨whole,empty⟩
      case inr =>
        have plain : (tg.capture == .plain) = true := by simp [capture]
        refine through_ways chosen'.2 now (by rw [type]; exact refer) selected ?_ (by simp [plain])
        rcases Writes.throughPlace_at place with ⟨_,found⟩ | ⟨other,_⟩
        · rw [plain,ite_eq_left rfl,whole,empty]
          rw [whole,empty] at found
          change placeAtPath σ S v tg.root [] = some q at found
          change placeAtPath σ (S.perform op) w tg.root [] = some q
          exact exchange_path_whole laws wf cv places write found
        · rw [plain] at other
          cases other
      have target := targetsOf_ok write.wf _ _ _ chosen'.1
      obtain ⟨_,there⟩ := exchange_occupied put second safe
      exact through_plain laws write.wf.wellFormed after target capture chosen'.2 now
        (by rw [type]; exact refer) source.at_ selected there (fun _ _ f => by rw [ordinary] at f; cases f)
    · left
      have indirect : ¬ ∀ name, l.through = some name →
          ∀ t ∈ S.targetsOf S.nodes.length name, holder ≠ t.root := by
        intro misses
        have stable := exchange_other_version (S := S) (r := holder) made (fun _ at_ =>
          exchange_direct_misses cv own (dest.1 holder at_).1 first loc stored refers) misses
        have later := (exchange_holder_version wf once write memo mem typed content stable).1
        exact survivor ⟨(holder,k),mem,later,h,loc,ok,stored⟩
      simp only [Classical.not_forall, ne_eq, Classical.not_not] at indirect
      obtain ⟨name,through,t,among,rfl⟩ := indirect
      refine ⟨name,t,k,through,among,Bool.eq_false_iff.2 fun hit => ?_,mem,?_⟩
      · have named : op.place? = some ⟨.through name,l.path⟩ := by
          simp only [PlaceAt.writing,through,Option.some.injEq] at made
          rw [← made]
          rfl
        exact exchange_chosen_misses laws wf alive cv dest first through (placesKnown_act named form)
          among hit loc stored refers
      intro T listing
      simp only [PlaceAt.writing,through,Option.some.injEq] at made
      subst op
      obtain ⟨rv,before,after_,away⟩ := exchange_listed_holder wf form rfl write.wf.wellFormed
        write.rooted (has_of_tyOf typed) holders listing
      refine ⟨rv,before,after_,away,?_⟩
      intro u hu later pos placed still eq
      exact survivor ⟨u,hu,later,pos,placed,still,eq.trans content⟩
  · left
    simp only [Classical.not_forall] at keys
    obtain ⟨key,inside,hit⟩ := keys
    have hit : p.covers key = true := by cases eq : p.covers key <;> first | rfl | exact (hit eq).elim
    exact ⟨g,key,content,inside,hit,fun entry =>
      Bool.eq_false_iff.1 (exchange_entry_at_reads I count plain row readP readQ key entry) hit⟩

/-- With one surviving holder, an ordinary through-write cannot be
justified by a saved address if the first write ended the selection.
The converse checks the same holder, value and history. -/
theorem exchange_single_holder (made : l.writing right ver = some op)
    (taken : ActsTaken σ S [op] a b prior out) (given : prior v) (cv : CoversUnder σ S a v)
    (dest : l.Is S a v p) (saved : contentIn (evalAll σ v S) (S.canon right) = some (.owned y))
    (first : a.store.get? p = some (.owned x))
    {holder k : String} {h : Place} (mem : (holder,k) ∈ S.holdersOf ref) (loc : a.place holder = some h)
    (live : σ.refValid a.history h.root = true) (held : a.store.get? h = some g)
    {idx : String → Option Int} {ty : σ.Ty} {path : SPath}
    (sel : selectedPlace σ a.store idx ty g path = some q)
    (slots : ∀ b es ks, g = .range b es ks → ExchangeSlots b.toPlace es)
    (safe : p.covers q = true → p = q)
    (only : (S.perform op).holdersOf ref = [(holder,k)])
    (content : contentIn (evalAll σ w (S.perform op)) ((S.perform op).canon ref) = some g) :
    referenceValid (S.perform op) b w ref = true ↔ ∀ key ∈ g.selectors, p.covers key = false := by
  obtain ⟨pos,stored,test⟩ := exchange_history_at made taken given cv dest saved first
    (holder_kind mem).1 loc live held (selected_below sel) slots safe
  have stays : (holder,k) ∈ (S.perform op).holdersOf ref := by rw [only]; simp
  constructor
  · intro valid
    have nonempty : (S.perform op).holdersOf ref ≠ [] := by rw [only]; simp
    obtain ⟨rv,at_,u,placed,ok,_⟩ := heldReferenceValid_source (referenceValid_held valid nonempty) nonempty
    rw [only,List.mem_singleton] at at_
    subst rv
    cases Option.some.inj (pos.symm.trans placed)
    exact test.1 ok
  · intro keys
    exact Bool.or_eq_true_iff.2 (.inl (PassedLive.holder_valid stays pos (test.2 keys) stored content))

end Kernel.DescribeProof
