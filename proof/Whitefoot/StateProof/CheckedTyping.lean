module

public import Whitefoot.StateProof.CheckedSources
public import Whitefoot.StateProof.PlainMeasures

/-! # Typing the checked names measured by returned relations -/

@[expose] public section


namespace Kernel.ContractMeasures

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {bs : List Binding}

/-- A projected read can be absent. If its checked node has content, the
check supplies a number, so agreement gives the type of the actual part. -/
theorem Prepared.typed (laws : StateLaws σ) {st t : State σ} {v : SValuation}
    {m : ReadMap} {versions : String → Option String} {us : List ReadUse}
    {entry now : Store} {hist : σ.History}
    (prepared : Prepared st m versions us (t, bs)) (well : t.WellFormed = true)
    (ok : ∀ b ∈ bs, Realized t v (frameOf σ t (evalAll σ v t) entry now hist) b)
    (b : Binding) (member : b ∈ bs) : TypedName t v b.checked := by
  obtain ⟨_, _, _, _, _, made, more, _⟩ := prepared.2.2 b member
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked⟩ := prepareOne_spec made
  obtain ⟨_, _, _, ty, _, x, y, _, _, _, _, _, _, node⟩ := checkedBase_spec laws checked
  have present : (⟨b.checked, .val (.checkedMeasure x y b.label), ty⟩ : SNode σ) ∈ t.nodes :=
    more.mem _ node
  intro n hn name c content
  rw [name] at content
  obtain ⟨_, _, _, z, eq, _, _, _, got, _⟩ := checkedMeasure_agrees well present content
  have measured : σ.measure ty b.label c = some z := by cases eq; exact got
  have holds : Holds1 t v b.checked c ty := ⟨⟨_, present, rfl, rfl, _, rfl⟩, content⟩
  have defined : (evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now hist)
      (.measure b.base b.label)).isSome = true := by
    rw [← (ok b member).1.number, held_number well holds, measured]
    rfl
  obtain ⟨_, _, actual, typed⟩ := (ok b member).2 (.inr defined)
  have same := actual.content
  rw [content] at same
  cases same
  have declared := Holds1.tyOf well actual
  rw [← name, tyOf_of_mem (wf_parts well).1 hn] at declared
  cases declared
  exact typed

def Retained (bs : List Binding) (x label : String) (old new : List Term) : Prop :=
  Term.measure (.name x) label ∈ new →
    Term.measure (.name x) label ∈ old ∨ ∃ b ∈ bs, b.checked = x

theorem Retained.append {x label : String} {a b c d : List Term}
    (left : Retained bs x label a c) (right : Retained bs x label b d) :
    Retained bs x label (a ++ b) (c ++ d) := by
  intro member
  rcases List.mem_append.1 member with h | h
  · exact (left h).imp_left (List.mem_append_left _)
  · exact (right h).imp_left (List.mem_append_right _)

/-- A step other than a measure ends in no measure of a name. -/
theorem Retained.plain {x label : String} {old : List Term} {t : Term} (other : ∀ u m, t ≠ .measure u m) :
    Retained bs x label old [t] :=
  fun member => absurd (List.mem_singleton.1 member).symm (other _ _)

/-- The rewrite makes no term a name. -/
private theorem number_name (bs : List Binding) {x : String} :
    ∀ t : Term, (number bs t).normAt false = .name x → t.normAt false = .name x
  | .measure t m, h => by
    rw [number] at h
    split at h
    · exact nomatch (show Term.measure _ m = .name x from h)
    · exact nomatch (show Term.measure _ m = .name x from h)
  | .field _ f, h => nomatch (show Term.field _ f = .name x from h)
  | .payload _ v f, h => nomatch (show Term.payload _ v f = .name x from h)
  | .index _ _, h => nomatch (show Term.index _ _ = .name x from h)
  | .row q tys _, h => nomatch (show Term.row q tys _ = .name x from h)
  | .add _ _, h => nomatch (show Term.add _ _ = .name x from h)
  | .sub _ _, h => nomatch (show Term.sub _ _ = .name x from h)
  | .mul _ _, h => nomatch (show Term.mul _ _ = .name x from h)
  | .lit .., h | .flt .., h | .name _, h | .entry _, h | .deref _, h => h

mutual
private theorem number_retained (bs : List Binding) (x label : String) :
    ∀ a : Term, Retained bs x label (a.normAt false).formedReads ((number bs a).normAt false).formedReads
  | .measure base m => by
    cases found : lookup bs base m with
    | none =>
      have e : number bs (.measure base m) = .measure (number bs base) m := by simp only [number, found]
      rw [e]
      have last : Retained bs x label [.measure (base.normAt false) m]
          [.measure ((number bs base).normAt false) m] := by
        intro member
        have same := List.mem_singleton.1 member
        injection same with name measure
        rw [number_name bs base name.symm, measure]
        exact .inl (List.mem_singleton.2 rfl)
      exact (number_retained bs x label base).append last
    | some c =>
      have e : number bs (.measure base m) = .measure (.name c) m := by simp only [number, found]
      obtain ⟨b, hb, _, _, checked⟩ := lookup_spec found
      intro h
      rw [e] at h
      change Term.measure (.name x) label ∈ [Term.name c, .measure (.name c) m] at h
      rcases List.mem_cons.1 h with bad | rest
      · cases bad
      · have same := List.mem_singleton.1 rest
        cases same
        exact .inr ⟨b, hb, checked⟩
  | .field t _ => (number_retained bs x label t).append (.plain fun _ _ h => nomatch h)
  | .payload t _ _ => (number_retained bs x label t).append (.plain fun _ _ h => nomatch h)
  | .index t i => ((number_retained bs x label t).append (number_retained bs x label i)).append
      (.plain fun _ _ h => nomatch h)
  | .row _ _ args => numbers_retained bs x label args
  | .add a b => (number_retained bs x label a).append (number_retained bs x label b)
  | .sub a b => (number_retained bs x label a).append (number_retained bs x label b)
  | .mul a b => (number_retained bs x label a).append (number_retained bs x label b)
  | .lit .. | .flt .. | .name .. | .entry .. | .deref .. => fun h => .inl h

private theorem numbers_retained (bs : List Binding) (x label : String) :
    ∀ ts : Terms, Retained bs x label (Terms.normAt ts).formedReads (Terms.normAt (numbers bs ts)).formedReads
  | .nil => fun h => .inl h
  | .cons t r => (number_retained bs x label t).append (numbers_retained bs x label r)
end

private theorem relation_retained (bs : List Binding) (x label : String) :
    ∀ r : Rel, Retained bs x label r.reads (relation bs r).reads
  | .truth1 _ a => relation_retained bs x label a
  | .truth2 _ a b => (relation_retained bs x label a).append (relation_retained bs x label b)
  | .cmp _ a b | .paired a b | .defined _ a b =>
    (number_retained bs x label a).append (number_retained bs x label b)
  | .isV t _ _ | .bare t => number_retained bs x label t
  | .unchanged .. => fun h => .inl h

/-- An unchanged occurrence still relies on the original mapping proof. -/
theorem relation_names {P : String → Prop} {r : Rel}
    (old : ∀ p ∈ r.valueMeasures, P p.1) (checked : ∀ b ∈ bs, P b.checked) :
    ∀ p ∈ (relation bs r).valueMeasures, P p.1 := by
  rintro ⟨x, label⟩ member
  rcases relation_retained bs x label r (valueMeasures_mem member) with prior | ⟨b, hb, eq⟩
  · exact old (x, label) (List.mem_filterMap.2 ⟨_, prior, rfl⟩)
  · exact eq ▸ checked b hb

end Kernel.ContractMeasures
