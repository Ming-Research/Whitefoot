module

public import Whitefoot.ObligationProblem.TheoryProof
public import Whitefoot.StateProof.PlainMeasures
public import Whitefoot.StateProof.JoinParts

/-! # Where a successful bound gets the measures it reads

The integer table is built from comparisons in the given relations.
A successful supremum consults that table for every nonliteral leaf.
Consequently it cannot give a measure of a new bare name a bound just
because the number happens to be defined. -/

@[expose] public section


namespace Kernel.StateProof.BoundReads

open Bounds Extend ObligationProblem

variable {τ : RelSetting} {t u : Term} {r : Rel}

theorem linear : ∀ (t : Term) (l : Lin), Term.lin τ t = some l →
    ∀ p ∈ l.terms, p.1.reads ⊆ t.reads := by
  intro t l h p hp
  cases t with
  | add a b =>
    simp only [Term.lin] at h
    obtain ⟨x,y,hx,hy,rfl⟩ := lin_two (g := fun x y => x.plus y) h
    rcases plus_atoms (lin_shape a x hx).1 hp with m | m
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp m
      rw [← e]
      exact fun _ read => List.mem_append_left _ (linear a x hx q hq read)
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp m
      rw [← e]
      exact fun _ read => List.mem_append_right _ (linear b y hy q hq read)
  | sub a b =>
    simp only [Term.lin] at h
    obtain ⟨x,y,hx,hy,rfl⟩ := lin_two (g := fun x y => x.plus (Lin.scale (-1) y)) h
    rcases plus_atoms (lin_shape a x hx).1 hp with m | m
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp m
      rw [← e]
      exact fun _ read => List.mem_append_left _ (linear a x hx q hq read)
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp m
      obtain ⟨s,hs,d⟩ := List.mem_map.mp (scale_atoms hq)
      rw [← e, ← d]
      exact fun _ read => List.mem_append_right _ (linear b y hy s hs read)
  | mul a b =>
    rcases lin_mul h with ⟨_,x,_,hx,rfl⟩ | ⟨_,x,_,hx,rfl⟩
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp (scale_atoms hp)
      rw [← e]
      exact fun _ read => List.mem_append_right _ (linear b x hx q hq read)
    · obtain ⟨q,hq,e⟩ := List.mem_map.mp (scale_atoms hp)
      rw [← e]
      exact fun _ read => List.mem_append_left _ (linear a x hx q hq read)
  | _ =>
    simp only [Term.lin, Option.some.injEq] at h
    subst l
    simp only [List.mem_singleton, List.not_mem_nil] at hp
    all_goals subst p; exact fun _ m => m
termination_by t => sizeOf t

private theorem memberReads (b : Bool) {p : Bool × Rel} (h : p ∈ r.parts b) :
    p.2.reads ⊆ r.reads := by
  induction r generalizing b with
  | truth1 op a ih =>
    cases op <;> cases b <;> simp only [Rel.parts, List.mem_singleton] at h
    all_goals first | (subst p; exact fun _ m => m) | exact ih _ h
  | truth2 op a c ha hc =>
    cases op <;> cases b <;> simp only [Rel.parts, List.mem_singleton, List.mem_append] at h
    all_goals first | (subst p; exact fun _ m => m) |
      (rcases h with h | h
       · exact fun _ m => List.mem_append_left _ (ha _ h m)
       · exact fun _ m => List.mem_append_right _ (hc _ h m))
  | _ =>
    cases b <;> simp only [Rel.parts, List.mem_singleton] at h <;> subst p <;> exact fun _ m => m

private theorem integerReads {p : Bool × Rel} {c : Cmp × Term × Term}
    (hc : comparison p = some c) (ht : t ∈ integerTerms τ c) : t.reads ⊆ p.2.reads := by
  have eq : p.2.reads = c.2.1.reads ++ c.2.2.reads := by
    obtain ⟨b,q⟩ := p
    cases q <;> cases b <;> simp only [comparison, Option.some.injEq, reduceCtorEq] at hc
    all_goals first | contradiction | (subst c; rfl)
  rw [eq]
  unfold integerTerms at ht
  split at ht
  · rename_i x y hx hy
    split at ht
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp hp with m | m
      · exact fun _ h => List.mem_append_left _ (linear _ x hx p m h)
      · exact fun _ h => List.mem_append_right _ (linear _ y hy p m h)
    · cases ht
  · cases ht

private theorem leafRead {t : Term} (h : u ∈ t.reads) : ∃ x ∈ leaves t, u ∈ x.reads := by
  cases t with
  | lit _ _ _ => cases h
  | add a b | sub a b | mul a b =>
    change u ∈ a.reads ++ b.reads at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x,hx,hu⟩ := leafRead h
      exact ⟨x,List.mem_append_left _ hx,hu⟩
    · obtain ⟨x,hx,hu⟩ := leafRead h
      exact ⟨x,List.mem_append_right _ hx,hu⟩
  | _ => exact ⟨_, List.mem_cons_self, h⟩
termination_by sizeOf t

theorem sup_read {fs : List Rel} {c : Int} (bound : sup τ fs t = some c) (read : u ∈ t.reads) :
    ∃ r ∈ fs, u ∈ r.reads := by
  obtain ⟨x,hx,hu⟩ := leafRead read
  obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp (sup_parts bound).1 x hx)
  obtain ⟨cmp,hm,hi⟩ := List.mem_flatMap.mp hy
  obtain ⟨p,hp,hc⟩ := List.mem_filterMap.mp hm
  obtain ⟨q,hq,part⟩ := List.mem_flatMap.mp hp
  rw [← term_beq_iff.mp eq] at hu
  exact ⟨q,hq,memberReads true part (integerReads hc hi hu)⟩

theorem measure_mem {x m : String} (h : Term.measure (.name x) m ∈ r.reads) :
    (x,m) ∈ r.valueMeasures := List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem not_range {σ : StateSetting} {st : State σ} {xs : List String} {p : String × String}
    (hr : r ∈ rangeRels σ st xs) (hp : p ∈ r.valueMeasures) : False := by
  obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hr
  split at h
  · obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp h
    cases s with
    | range _ => cases e
    | rel q =>
      cases e
      rw [type_no_measure hs] at hp
      cases hp
  · cases h

theorem term_reads {l : Lin} :
    u ∈ l.toTerm.reads ↔ ∃ p ∈ l.terms, u ∈ p.1.reads := by
  have go : ∀ (ps : List (Term × Int)) (acc : Term),
      u ∈ (ps.foldl termStep acc).reads ↔ u ∈ acc.reads ∨ ∃ p ∈ ps, u ∈ p.1.reads := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have step : (termStep acc p).reads = acc.reads ++ p.1.reads := by
        unfold termStep
        split <;> rfl
      rw [step, List.mem_append, or_assoc]
      simp
  rw [toTerm_eq, go]
  exact or_iff_right (by intro h; cases h)

variable {σ : StateSetting} {s : State σ} {x m : String}

theorem bound_atom {l : Lin} {z : Int}
    (h : (x,m) ∈ (Rel.cmp .le l.toTerm (.lit 128 true z)).valueMeasures) :
    ∃ p ∈ l.terms, Term.measure (.name x) m ∈ p.1.reads := by
  rcases List.mem_append.mp (valueMeasures_mem h) with h | h
  · exact term_reads.mp h
  · cases h

theorem reroot_measure {t : Term} {e uName : String} (root : t.partOf = some x)
    (h : Term.measure (.name uName) m ∈ t.reads) :
    uName = x ∧ Term.measure (.name e) m ∈ (t.reroot e).reads := by
  cases t with
  | name _ => simp [Term.reads, Term.norm, Term.normAt, Term.formedReads] at h
  | field a f =>
    change Term.measure (.name uName) m ∈ a.reads ++ [.field a.norm f] at h
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
    obtain ⟨eq, mem⟩ := reroot_measure (e := e) (t := a) root h
    exact ⟨eq, List.mem_append_left _ mem⟩
  | payload a v f =>
    change Term.measure (.name uName) m ∈ a.reads ++ [.payload a.norm v f] at h
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
    obtain ⟨eq, mem⟩ := reroot_measure (e := e) (t := a) root h
    exact ⟨eq, List.mem_append_left _ mem⟩
  | measure a n =>
    change Term.measure (.name uName) m ∈ a.reads ++ [.measure a.norm n] at h
    rcases List.mem_append.mp h with mem | mem
    · obtain ⟨eq, hm⟩ := reroot_measure (e := e) (t := a) root mem
      exact ⟨eq, List.mem_append_left _ hm⟩
    · obtain ⟨eq,rfl⟩ := Term.measure.inj (List.mem_singleton.mp mem)
      change a.partOf = some x at root
      cases a <;> simp_all [Term.partOf, Term.reroot, Term.reads, Term.norm, Term.normAt, Term.formedReads]
  | _ => cases root
termination_by sizeOf t

theorem passed_measure (s : State σ) (ends : List (String × String))
    (h : Term.measure (.name x) m ∈ t.reads) :
    ∃ e, Term.measure (.name e) m ∈ (partPassed s ends t).reads ∧ (e = x ∨ (e,x) ∈ ends) := by
  unfold partPassed
  split
  · rename_i e y found
    obtain ⟨z,root,look⟩ := Option.bind_eq_some_iff.mp found
    have hit := List.find?_some look
    have yz : y = z := beq_iff_eq.mp hit
    obtain ⟨eq,mem⟩ := reroot_measure (e := e) root h
    refine ⟨e, ?_, .inr (by rw [eq, ← yz]; exact List.mem_of_find?_eq_some look)⟩
    split
    · simp [Term.reads, Term.norm, Term.normAt, Term.formedReads] at h
    · exact mem
  · exact ⟨x,h,.inl rfl⟩

private theorem plainPart {keep : Fact → Bool} {q : Rel}
    (h : q ∈ (s.facts.filter fun g => g.cond.isEmpty && (g.route.isNone || g.route == none) &&
      keep g).filterMap fun g => match g.stated with | .rel r => some r | _ => none)
    (hm : Term.measure (.name x) m ∈ q.reads) : PlainlyRead s (x,m) := by
  obtain ⟨g,hg,e⟩ := List.mem_filterMap.mp h
  obtain ⟨mem,good⟩ := List.mem_filter.mp hg
  have plain : g.plain = true := by
    cases route : g.route <;> simp_all [Fact.plain]
  refine ⟨g,mem,plain,q,?_,measure_mem hm⟩
  cases eq : g.stated <;> rw [eq] at e
  · cases e
    rfl
  · cases e

/-- A plain part bound gets its measure from a plain comparison on the
selected input. Renaming a placed part changes only its base name. -/
theorem part_source (theory : σ.theorySup = sup σ.toRelSetting)
    {ends : List (String × String)} {f : PartForm} {d z : Int}
    (plain : f.route = none) (ok : partSup σ s ends f = some d)
    (read : (x,m) ∈ (Rel.cmp .le f.F.toTerm (.lit 128 true z)).valueMeasures) :
    ∃ e, PlainlyRead s (e,m) ∧ (e = x ∨ (e,x) ∈ ends) := by
  obtain ⟨p,hp,hm⟩ := bound_atom read
  obtain ⟨e,hm',same⟩ := passed_measure s ends hm
  have used : Term.measure (.name e) m ∈ (Lin.mapAtoms (partPassed s ends) f.F).toTerm.reads :=
    term_reads.mpr ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩,hm'⟩
  unfold partSup at ok
  split at ok
  · dsimp only at ok
    rw [theory, plain] at ok
    obtain ⟨r,hr,h⟩ := sup_read ok used
    refine ⟨e,?_,same⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases (connected_spec (P := fun _ => True) (fun _ _ => trivial)
        (fun _ _ _ _ => trivial)).2 r hr with hr | hr
      · exact plainPart hr h
      · exact plainPart hr h
    · exact False.elim (not_range hr (measure_mem h))
  · cases ok

theorem part_typed {T : State σ} {v : SValuation} {ends : List (String × String)}
    (wf : WF s) (next : WF T) (sub : ∀ n ∈ s.nodes, n ∈ T.nodes)
    (typed : MeasuresTyped σ s v) (same : ∀ p ∈ ends, Same v s T p.1 p.2)
    (source : ∃ e, PlainlyRead s (e,m) ∧ (e = x ∨ (e,x) ∈ ends)) : TypedName T v x := by
  obtain ⟨e,read,eq | mem⟩ := source
  · subst e
    exact typed.inherited wf next sub (fun _ _ => rfl) (p := (x,m)) read
  obtain ⟨n,hn,k,hk,en,ek,_,_,ty,value⟩ := same (e,x) mem
  change n.name = e at en
  change k.name = x at ek
  intro node hn' name c hc
  have eq := node?_of_mem next.nodup hn'
  rw [name, ← ek, node?_of_mem next.nodup hk] at eq
  cases eq
  rw [← ty]
  apply typed (e,m) read n hn en c
  rw [en, value, ← ek]
  exact hc

open Kernel.StateProof.Parts in
theorem parts_typed {v : SValuation} (laws : StateLaws σ) (theory : σ.theorySup = sup σ.toRelSetting)
    {j : String} {i : Nat} {rem : List (Nat × State σ)} {fork : State σ}
    (wf : WF s) (typed : MeasuresTyped σ s v) (took : v.took j = some i) (mem : (i,s) ∈ rem) :
    ∀ (vs : List (JoinedVer σ)) (T : State σ), WF T → (∀ n ∈ s.nodes, n ∈ T.nodes) →
      (∀ ver ∈ vs, (⟨ver.1, .ver (.joined j ver.2.1), ver.2.2⟩ : SNode σ) ∈ T.nodes) →
      MeasuresTyped σ T v → MeasuresTyped σ (vs.foldl (verParts σ fork rem) T) v
  | [], _, _, _, _, h => h
  | ver :: vs, T, w, sub, joined, old => by
    rw [List.foldl_cons]
    have q := verParts_wf laws w fork rem ver
    refine parts_typed laws theory wf typed took mem vs _ q.2 (fun n hn => q.1.adds.nodes n (sub n hn))
      (fun r hr => q.1.adds.nodes _ (joined r (List.mem_cons_of_mem _ hr))) ?_
    refine old.of_facts w q.2 q.1.adds.nodes (fun _ _ => rfl) ?_
    unfold verParts
    split
    · exact fun _ h no => False.elim (no h)
    intro f hf new plain r eq p hp
    let placed := verPlaced rem T ver
    have wp : QuietWF T placed.1 := foldl_placePart_wf laws ver.1 _ (T, []) w
    have node := wp.1.adds.nodes _ (joined ver List.mem_cons_self)
    have data : ∀ p ∈ placed.2, PartNode placed.1 ver.1 p.1 p.2 :=
      foldl_placed laws _ (T, []) w (joined ver List.mem_cons_self) fun p h => by cases h
    have inc : ∀ n ∈ s.nodes, n ∈ placed.1.nodes := fun n hn => wp.1.adds.nodes n (sub n hn)
    have same := partEnds_same laws wf.wellFormed wp.2.wellFormed inc node took data
    rcases foldl_addPart_facts ver.1 _ _ hf with prior | ⟨b,hb,_,_,route,body⟩
    · have eqFacts : (verPlaced rem T ver).1.facts = T.facts := (foldl_placed_facts ver.1 _ (T, [])).1
      rw [eqFacts] at prior
      exact False.elim (new prior)
    have none : b.1.1.route = none := by
      rw [← route]
      exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp plain).2
    have bound : b.1 ∈ verBounds σ fork rem ver placed := mem_of_mem_zipIdx (x := b.1) (k := b.2) hb
    obtain ⟨_,ok,_⟩ := selectedPartSup bound mem (by simp [partInput,none])
    rw [body] at eq
    cases eq
    have src := part_source theory none ok hp
    have out := factsWF_foldl (g := addPart ver.1) wp.2
      (verBounds σ fork rem ver placed).zipIdx fun _ _ w b _ => addPart_wf w ver.1 b
    have ht := part_typed wf wp.2 inc typed same src
    unfold TypedName
    rw [out.1.nodes]
    intro n hn name c hc
    rw [Growing.content_cases v wp.2.wellFormed out.2.wellFormed out.1.quiet.adds.nodes
      (.inl (has_of_mem hn))] at hc
    exact ht n hn name c hc

end Kernel.StateProof.BoundReads
