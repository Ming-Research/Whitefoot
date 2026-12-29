import Whitefoot.DescribeProof.Headers.Bound
import Whitefoot.DescribeProof.Headers.Further
import Whitefoot.DescribeProof.ClauseReads.HeaderReads

/-!
# The counter at two visits (part L8, #2265)

The back edge has a value for the counter. Its checked sum therefore has
both operands, and the operand named at the header still holds the value
it had at the last visit.
-/

namespace Kernel.DescribeProof.Headers

open StateProof StateProof.Growing StateProof.HeaderBinder FormsProof

variable {σ : StateSetting} {E S : State σ} {h : HeaderInfo} {nexts : List (State σ)} {b : Counted}
  {derives : State σ → Obligation → Bool} {prev a : ArrivalAt σ} {u v : SValuation}

theorem counter_value (laws : StateLaws σ) (wfE : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    (counted : h.counted = some b) (covers : CoversUnder σ (header σ derives E h) prev u)
    {p : Place} (place : prev.place b.root = some p) :
    prev.store.get? p = contentIn (evalAll σ u (header σ derives E h)) b.value ∧
      (header σ derives E h).has b.value = true := by
  obtain ⟨_, _, _, _, _, ok⟩ := countedOk_of laws formed counted
  have shape := ClauseReads.counter_shape laws derives wfE formed counted ok
  have values := (Extend.headerValues_wf laws derives (Extend.wellFormed_iff.1 wfE) (Extend.headerOk_of formed)).2
  have quiet := FormsProof.header_quiet laws derives values
  have wf := (Extend.header_wf laws derives values).2.wellFormed
  have name : (header σ derives E h).names.lookup b.name = some b.root := by
    rw [quiet.names, shape.name]
  obtain ⟨q, at_, same, _⟩ := plain_agrees covers (formal?_of_name name) ((quiet.rootVer b.root).trans shape.root)
  obtain rfl := Option.some.inj (place.symm.trans at_)
  have node := quiet.adds.nodes _ shape.node
  obtain ⟨n, mem, named, _⟩ := wf_value wf node
  exact ⟨same.trans (node_content wf u node), named ▸ has_of_mem mem⟩

theorem CountStep.stores {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (step : CountStep E S h b) (reading : StateReading src prm sp bound)
    (laws : StateLaws σ) (wfE : E.WellFormed = true) (wfS : S.WellFormed = true)
    (formed : h.formedIn E nexts = true) (next : S ∈ nexts) (counted : h.counted = some b) (own : b.next = b.root)
    (before : CoversUnder σ (header σ derives E h) prev u) (now : CoversUnder σ S a v)
    (sub : ∀ n ∈ (header σ derives E h).readMeasures.nodes, n ∈ S.nodes)
    (keeps : KeepsInputs (header σ derives E h).readMeasures u v)
    (live : RootLive σ S a b.next false) {p : Place} (place : prev.place b.root = some p)
    (place' : a.place b.root = some p) :
    ∃ t : IntTy, ∃ z, prev.store.get? p = some (.owned (t.val z)) ∧
      a.store.get? p = some (.owned (t.val (z + 1))) ∧
      contentIn (evalAll σ v S) b.value = some (.owned (t.val z)) := by
  obtain ⟨_, _, _, _, _, ok⟩ := countedOk_of laws formed counted
  obtain ⟨plain, ver, root, _⟩ := ok.next _ next
  obtain ⟨q, result, there, has, _⟩ := live
  obtain ⟨q', there', same, _⟩ := plain_agrees now plain root
  rw [own] at there there' root
  have eq : q = p := Option.some.inj (there.symm.trans place')
  have eq' : q' = p := Option.some.inj (there'.symm.trans place')
  subst q q'
  obtain ⟨t, z, operand, sum⟩ := step.increment reading wfS v root (same.symm.trans has)
  obtain ⟨old, named⟩ := counter_value laws wfE formed counted before place
  have values := (Extend.headerValues_wf laws derives (Extend.wellFormed_iff.1 wfE) (Extend.headerOk_of formed)).2
  have wf := (Extend.header_wf laws derives values).2.wellFormed
  have more := StateProof.measuresCover laws wf
  have wfQ := (header_made laws derives wfE formed).wf
  have nodes := more.2.1.1.1
  refine ⟨t, z, ?_, has.trans (congrArg some sum), operand⟩
  rw [content_carried wf wfS (fun n mem => sub n (nodes n mem))
    (Identities.keeps_down wf wfQ nodes keeps) named] at operand
  exact old.trans operand

open StateProof.Iterations

/-- Both the visit and the next input read the endpoint fixed on entering
the loop. The input's agreement uses the checked list of writes. -/
theorem CountStep.upper (step : CountStep E S h b) (laws : StateLaws σ)
    (wfE : E.WellFormed = true) (wfS : S.WellFormed = true) (formed : h.formedIn E nexts = true)
    (kept : h.keptByNexts E nexts = true) (next : S ∈ nexts) (counted : h.counted = some b)
    (name : S.names.lookup b.upper = E.names.lookup b.upper)
    (before : CoversUnder σ (header σ derives E h) prev u) (now : CoversUnder σ S a v)
    {a0 : ArrivalAt σ} {v0 : SValuation} (first : FromFirst E h a0 v0 prev u)
    (summary : SummaryInputs σ E E h v0 a0) (ends : ReadsHeld σ E a0 (E.valueReads h.endpoints))
    (past : KeepsInputs E u v) (unwritten : UnwrittenKept σ E h prev a)
    {bits : Nat} {sg : Bool} {z : Int} (counter : contentIn (evalAll σ v S) b.value = some (.owned (.int bits sg z))) :
    ∃ ru q bu su zu, E.names.lookup b.upper = some ru ∧ prev.place ru = some q ∧
      prev.store.get? q = some (.owned (.int bu su zu)) ∧ z < zu := by
  obtain ⟨rl, ru, vl, vu, tl, ok⟩ := countedOk_of laws formed counted
  have plain := formal?_of_name ok.nameUpper
  obtain ⟨q, place, content, typed⟩ := plain_agrees first.covers plain ok.verUpper
  have reads := ends v0 first.covers
  have endpoints : h.endpoints = [b.lower, b.upper] := by rw [HeaderInfo.endpoints, counted]; rfl
  rw [endpoints] at reads
  have held := heldAt_of_readsHeld first.covers (constant_none_of_bindingsApart ok.apart) reads
  obtain ⟨x, present⟩ := heldAt_content held (List.mem_cons_of_mem _ List.mem_cons_self) ok.nameUpper ok.verUpper place
  obtain ⟨bu, su, zu, rfl⟩ := int_of_range ok.range (typed _ _ present ok.tyUpper)
  obtain ⟨_, agrees⟩ := summary
  have alone := not_summarized agrees place present
  have untouched : ∀ w ∈ h.writes, w.1 ≠ ru :=
    fun w mem eq => (step.endpoints w mem).2 (by rw [ok.nameUpper, eq])
  have other : ru ≠ b.root := by
    intro eq
    have listed := counted_listed kept next counted
    obtain ⟨_, mem, _⟩ := List.any_eq_true.1 listed
    obtain ⟨w, written, _⟩ := List.mem_map.1 mem
    exact untouched w (List.mem_filter.1 written).1 ((beq_iff_eq.1 (List.mem_filter.1 written).2).trans eq.symm)
  have parts := headerParts_of laws formed
  have shares : SharesRoots E S :=
    ⟨wfS, parts.known _ next, parts.roots _ next, fun e he y hy => (parts.params e he y hy).2.2 _ next⟩
  have listed : patterns h ru = [] := by
    unfold patterns
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    exact fun w mem is => untouched w mem (beq_iff_eq.1 is)
  have F := first.next (fun e he y hy => (parts.params e he y hy).1) past unwritten
  have mem := mem_of_lookup _ ok.verUpper
  have current := unwritten_held laws wfE formed kept (.inr next) shares now F alone listed plain mem place
  have there := (first.place ru ⟨vu, mem⟩).trans place
  refine ⟨ru, q, bu, su, zu, ok.nameUpper, there, ?_, step.less laws wfS now counter (name.trans ok.nameUpper)
    ((F.place ru ⟨vu, mem⟩).trans place) (current.trans present)⟩
  have shape := ClauseReads.counter_shape laws derives wfE formed counted ok
  have values := (Extend.headerValues_wf laws derives (Extend.wellFormed_iff.1 wfE) (Extend.headerOk_of formed)).2
  have quiet := FormsProof.header_quiet laws derives values
  have wf := (Extend.header_wf laws derives values).2.wellFormed
  have root := (quiet.rootVer ru).trans ((shape.roots ru other).trans
    ((headerSummaries_rootVer alone untouched).trans ok.verUpper))
  have ordinary : (header σ derives E h).formal? ru = none := by
    rw [formal?_known wf, quiet.known, shape.known, ← formal?_known wfE, plain]
  obtain ⟨p, at_, same, _⟩ := plain_agrees before ordinary root
  obtain rfl := Option.some.inj (at_.symm.trans there)
  have nodes := (Extend.headerValues_wf laws derives (Extend.wellFormed_iff.1 wfE)
    (Extend.headerOk_of formed)).1.nodes
  have sub := (Extend.headerSummaries_made laws (Extend.wellFormed_iff.1 wfE) (Extend.headerOk_of formed)).rooted.adds.nodes
  rw [same, content_carried wfE wf (fun n hn => quiet.adds.nodes n (nodes n (sub n hn))) first.inputs
    (has_of_tyOf ok.tyUpper)]
  exact content.symm.trans present

end Kernel.DescribeProof.Headers
