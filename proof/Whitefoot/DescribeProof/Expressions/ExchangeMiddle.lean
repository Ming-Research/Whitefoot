module

public import Whitefoot.StateProof.Follows
public import Whitefoot.DescribeProof.Expressions.StaysFound
public import Whitefoot.DescribeProof.Forms.Writing

/-!
# The versions between the writes of an exchange [OP-11]
-/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Extend StateProof.Writes StateProof.FollowsProof

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {held out : SValuation → Prop}
  {i : Act σ} {l r : PlaceAt} {right fst : String} {p q : Place} {y : Held} {z : SValuation}

/-- The output valuation gives the original nodes the same contents.
Use it to compute the new versions, including the selected version of
a write through a reference. -/
theorem exchange_wrote (laws : StateLaws σ) (wf : st.WellFormed = true)
    (wi : l.writing right fst = some i) (formed : i.formedIn st = true)
    (taken : ActsTaken σ st [i] a b held out) (places : b.place = a.place)
    (put : a.store.put p (some y) = some b.store)
    (written : ∀ v, held v → CoversUnder σ st a v → WrittenAt st v a p (some y) i)
    (hz : out z) (after : CoversUnder σ (st.perform i) b z) :
    ∃ v, held v ∧ CoversUnder σ st a v ∧ evalAll σ z st = evalAll σ v st ∧
      z.place = v.place ∧ z.took = v.took ∧
      ∃ root, ((∃ steps, placeAtPath σ st z root steps = some p) ∨
        (∃ ref t, l.through = some ref ∧
          (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
          t.root = root ∧ throughPlace σ st v a.store ref t l.path = some p)) ∧
        ∃ old ty base path, Wrote st (st.perform i) a z root old ty base p path (some y) := by
  have from_ : FromAct st i a b held z := by
    cases taken with
    | cons _ _ _ _ _ _ _ _ _ rest => cases rest; exact hz
    | known _ _ _ _ _ _ _ _ _ _ _ _ rest => cases rest; exact hz.1
  obtain ⟨v, hv, before, keeps⟩ := FormsProof.fromAct_keeps from_
  have same := evalAll_kept (wellFormed_iff.1 wf) keeps
  have at_ := after.2.1.trans (places.trans before.2.1.symm)
  have took := after.1.trans ((FormsProof.acts_back taken ⟨z, hz, after⟩).2.2.1.trans before.1.symm)
  have covers := coversUnder_same same took at_ before
  have target := written v hv before
  refine ⟨v, hv, before, same, at_, took, ?_⟩
  cases through : l.through with
  | none =>
    cases root : l.root with
    | none => simp [PlaceAt.writing, through, root] at wi
    | some name =>
      simp only [PlaceAt.writing, through, root, Option.map_some, Option.some.injEq] at wi
      subst i
      obtain ⟨place, value⟩ := target
      refine ⟨name, .inl ⟨l.path.canonical st.canon, ?_⟩,
        write_wrote laws wf covers formed same at_ place value (by intro e; cases e) put⟩
      rw [placeAtPath_val at_ same]
      exact place
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at wi
    subst i
    obtain ⟨⟨t, one, place⟩, value⟩ := target
    have selected := (List.mem_filter.1 (show t ∈
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) by
        rw [one]; exact List.mem_singleton_self _)).2
    obtain ⟨pre, post, split_, others⟩ := selected_split one
    have holds : z.holds = v.holds := by
      funext c
      unfold SValuation.holds
      rw [took]
    refine ⟨t.root, ?_, through_wrote wf covers formed split_ selected others same at_ holds place value
      (by intro e; cases e) put⟩
    rcases throughPlace_at place with ⟨_, path⟩ | _
    · exact .inl ⟨_, (placeAtPath_val at_ same _ _).trans path⟩
    · exact .inr ⟨ref, t, rfl, one, rfl, place⟩

theorem exchange_path_whole (laws : StateLaws σ) (wf : st.WellFormed = true)
    {v : SValuation} (before : CoversUnder σ st a v) (places : z.place = v.place)
    {root old : String} {ty : σ.Ty} {base : Place} {path : Path}
    (change : Wrote st (st.perform i) a z root old ty base p path (some y))
    {name : String} (found : placeAtPath σ st v name [] = some q) :
    placeAtPath σ (st.perform i) z name [] = some q := by
  obtain ⟨ver, was⟩ := placeAtPath_root found
  have plain := placeAtPath_nil laws wf before was found
  obtain ⟨new, now⟩ := Option.isSome_iff_exists.1 (change.keeps name (by rw [was]; rfl))
  unfold placeAtPath at found ⊢
  rw [places, now, change.rooted.projectionOf, plain]
  rw [was, plain] at found
  cases loc : v.place name <;> rw [loc] at found <;> exact found
/-- Replacing the whole value may change its version and all its parts.
The address of the binding itself does not use those parts. -/
theorem exchange_whole (laws : StateLaws σ) (wf : st.WellFormed = true)
    {v : SValuation} (before : CoversUnder σ st a v) (places : z.place = v.place)
    {root old : String} {ty : σ.Ty} {base : Place} {path : Path}
    (change : Wrote st (st.perform i) a z root old ty base p path (some y))
    (direct : r.through = none) (whole : r.path = []) (is_ : r.Is st a v q) :
    r.Is (st.perform i) b z q := by
  refine ⟨fun name named => ?_, fun ref ref_ => by rw [direct] at ref_; cases ref_⟩
  obtain ⟨found, own⟩ := is_.1 name named
  refine ⟨?_, own⟩
  rw [whole] at found ⊢
  change placeAtPath σ st v name [] = some q at found
  exact exchange_path_whole laws wf before places change found

section Other

variable {T : State σ} {root old : String} {ty : σ.Ty} {base : Place} {path : Path}
  (wf : st.WellFormed = true) (change : Wrote st T a z root old ty base p path (some y))

include wf change

theorem exchange_version {name ver : String} (other : name ≠ root) (was : st.rootVer name = some ver) :
    ∃ new, T.rootVer name = some new ∧
      contentIn (evalAll σ z T) new = contentIn (evalAll σ z st) ver ∧ T.tyOf new = st.tyOf ver := by
  obtain ⟨new, now⟩ := Option.isSome_iff_exists.1 (change.keeps name (by rw [was]; rfl))
  obtain ⟨o, lookup, content, type⟩ := change.current name new other now
  cases was.symm.trans lookup
  have has_ := has_of_isVer (root_isVer (wellFormed_iff.1 wf) was)
  exact ⟨new, now, content.trans (change.same.content _ has_), type.trans (change.same.types _ has_)⟩

/-- A range at another root keeps its projection, captured reference,
subscripts and version content, even if its version name changed. -/
theorem exchange_range_other {src : RangeSource} {steps : SPath} {ver : String}
    (other : src.root ≠ root) (was : st.rootVer src.root = some ver)
    (projection : src.projection = st.projectionOf src.root) (ref : st.has src.ref = true)
    (indices : ∀ y ∈ steps.subscripts, st.has y = true) :
    rangeAddress σ T z src steps = rangeAddress σ st z src steps := by
  obtain ⟨new, now, content, _⟩ := exchange_version wf change other was
  have value : (T.rootVer src.root).bind (contentValue (evalAll σ z T)) =
      (st.rootVer src.root).bind (contentValue (evalAll σ z st)) := by
    rw [now, was, Option.bind_some, Option.bind_some, contentValue_eq, contentValue_eq, content]
  have parent : src.projection.bind (contentIn (evalAll σ z T)) =
      src.projection.bind (contentIn (evalAll σ z st)) := by
    rw [projection]
    cases here : st.projectionOf src.root with
    | none => rfl
    | some c => exact change.same.content c ((FormsProof.Later.refl wf z).capture here)
  unfold rangeAddress
  dsimp only
  rw [value, parent, change.same.content _ ref, change.same.types _ ref,
    address_congr src _ _ _ _ _ steps fun x mem => change.same.index (indices x mem)]

theorem exchange_path_other {name : String} {steps : SPath} (other : name ≠ root)
    (indices : ∀ y ∈ steps.subscripts, st.has y = true) (found : placeAtPath σ st z name steps = some q) :
    placeAtPath σ T z name steps = some q := by
  obtain ⟨ver, was⟩ := placeAtPath_root found
  obtain ⟨new, now, content, type⟩ := exchange_version wf change other was
  unfold placeAtPath at found ⊢
  rw [was] at found
  rw [now, change.rooted.projectionOf]
  cases loc : z.place name with
  | none => rw [loc] at found; cases found
  | some b =>
    rw [loc] at found
    cases projection : st.projectionOf name with
    | some ref =>
      rw [projection] at found
      have has_ : st.has (st.canon ref) = true := by
        have known := (FormsProof.Later.refl wf z).capture projection
        rw [Growing.canon_of_has wf known]
        exact known
      simp only [change.rooted.rangeSource,
        exchange_range_other wf change (src := st.rangeSource name ref) other was rfl has_ indices]
      exact found
    | none =>
      rw [projection] at found
      have walks : ∀ u t, walkPath σ (intIn (evalAll σ z T)) u t steps =
          walkPath σ (intIn (evalAll σ z st)) u t steps := fun u t =>
        walkPath_congr u t steps fun x mem => by
          rw [FormsProof.intIn_index, FormsProof.intIn_index]
          exact change.same.index (indices x mem)
      simp only [content, type, walks]
      exact found

theorem exchange_direct_other {v : SValuation} (same : evalAll σ z st = evalAll σ v st)
    (places : z.place = v.place) (direct : r.through = none) (other : r.root ≠ some root)
    (is_ : r.Is st a v q) : r.Is T b z q := by
  refine ⟨fun name named => ?_, fun ref ref_ => by rw [direct] at ref_; cases ref_⟩
  obtain ⟨found, own⟩ := is_.1 name named
  refine ⟨?_, own⟩
  unfold placeUnder at found ⊢
  rw [change.rooted.canon]
  rw [← placeAtPath_val places same] at found
  exact exchange_path_other wf change (fun eq => other (eq ▸ named))
    (FormsProof.known_subscripts (FormsProof.placeUnder_indexed (path := r.path) found)).2 found

end Other

end Kernel.DescribeProof
