module

public import Whitefoot.DescribeProof.HeldReferences.Replacement
public import Whitefoot.DescribeProof.ReferencesSelect.Leads
public import Whitefoot.StateProof.Follows
public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.Forms.Writing

/-!
# The first edit and its effect on versions [OP-11]
-/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Extend StateProof.Writes StateProof.FollowsProof

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {held out : SValuation → Prop}
  {i : Act σ} {l : PlaceAt} {right fst : String} {p : Place} {y : Held} {z : SValuation}

/-- A path that selects a place reaches a type. -/
theorem selected_path_type {σ : StateSetting} {s : Store} {idx : String → Option Int} {ty : σ.Ty} {h : Held}
    {path : SPath} {p : Place} (sel : selectedPlace σ s idx ty h path = some p) : ∃ u, pathTy σ ty path = some u := by
  have one : ∀ {ty : σ.Ty} {g : Place} {ks : List Place} {path : SPath},
      selectedPlace σ s idx ty (.ref g ks) path = some p → ∃ u, pathTy σ ty path = some u := by
    intro ty g ks path sel
    cases empty : path.isEmpty with
    | true =>
      obtain rfl := List.isEmpty_iff.1 empty
      exact ⟨ty, rfl⟩
    | false =>
      simp only [selectedPlace, empty, Bool.false_eq_true, ite_false] at sel
      obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
      obtain ⟨⟨_, u⟩, walk, _⟩ := Option.bind_eq_some_iff.1 sel
      exact ⟨u, StateProof.Writes.walk_type walk⟩
  cases h with
  | owned _ => simp [selectedPlace] at sel
  | ref g ks => exact one sel
  | range b es ks =>
    cases path with
    | nil => cases sel
    | cons step rest =>
      cases step with
      | field _ | payload _ _ => cases sel
      | index i =>
        obtain ⟨z, _, sel⟩ := Option.bind_eq_some_iff.1 (show (idx i).bind _ = some p from sel)
        obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
        obtain ⟨el, elem, sel⟩ := Option.bind_eq_some_iff.1 sel
        cases hd : es[z.toNat]? with
        | none =>
          simp only [derefStep, hd, Option.map_none] at sel
          cases sel
        | some e =>
          simp only [derefStep, hd, Option.map_some] at sel
          obtain ⟨u, last⟩ := one (ty := el) (g := e) (ks := []) (path := rest) sel
          exact ⟨u, by simpa only [pathTy, elem, Option.bind_some] using last⟩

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

end Kernel.DescribeProof

namespace Kernel.DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {acc : List RowEvent} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}

/-- The value named by an earlier read, with the type needed by a write. -/
def Saved {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (held : SValuation → Prop)
    (name : String) (value : Held) : Prop :=
  ∀ v, held v → CoversUnder σ st a v →
    contentIn (evalAll σ v st) (st.canon name) = some value ∧ ValueTyped st v name

/-- Consume one of the two records. Transport the placement of roots
through the write using its postcondition, without assuming equal stores. -/
theorem exchange_write {prior : List (Machine SourcePt)} (writes : WritesTake R src env start m prior)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    {act : Act (R.setting src)} {rest : List (Act (R.setting src))} {held : SValuation → Prop}
    (edge : InRow R src m prior s f acc (act :: rest) st a held) (typed : act.WritesTyped st)
    {p : Place} {x : Held} {t u : Store}
    (written : ∀ v, held v → CoversUnder (R.setting src) st a v →
      WrittenAt st v a p (some x) act ∧ WriteStands st v a act)
    (made : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p (some x) u)
    (kept : KeepsReferences (st.perform act) f.readAct u t) (put : a.store.put p (some x) = some t) :
    ∃ b out, ActsTaken (R.setting src) st [act] a b held out ∧ b.store = t ∧ b.place = a.place ∧
      ValidOn m s f.readAct acc (changeRecords p (some x)) st a (st.perform act) b ∧
      InRow R src m prior s f (acc ++ changeRecords p (some x)) rest (st.perform act) b out := by
  have on : OnEdge R src m prior s f ([act] ++ rest) st a held := edge.1
  obtain ⟨b, out, taken, store, places, valid⟩ := writes.takes s f strand ready found act st a held acc
    ⟨onEdge_first on, edge.2⟩ typed p (some x) t written (fun _ => ⟨u, made⟩) put
  have after := valid u made kept
  refine ⟨b, out, taken, store, places, after, onEdge_after on taken, after.1, ?_⟩
  intro v hv covers r
  obtain ⟨⟨w, hw, before⟩, _⟩ := FormsProof.acts_back taken ⟨v, hv, covers⟩
  rw [places]
  exact edge.2.2 w hw before r

end Kernel.DescribeProof

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {S T : State σ} {w : SValuation} {a b : ArrivalAt σ}
  {p base : Place} {y : Owned} {root old : String} {bt : σ.Ty} {steps : Path}

theorem exchange_version_type (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (r k : String) (t : σ.Ty) (was : S.rootVer r = some k) (typed : S.tyOf k = some t) :
    ∃ n, T.rootVer r = some n ∧ T.tyOf n = some t := by
  obtain ⟨n,now⟩ := Option.isSome_iff_exists.1 (write.keeps r (by rw [was]; rfl))
  refine ⟨n,now,?_⟩
  by_cases same : r = root
  · subst r
    cases Option.some.inj (was.symm.trans write.rootVer)
    exact (write.mine _ (mem_of_lookup _ now) rfl).1.trans (write.oldTy.symm.trans typed)
  · obtain ⟨_,before,_,eq⟩ := write.current r n same now
    cases Option.some.inj (was.symm.trans before)
    exact eq.trans ((tyOf_cases wf write.wf.wellFormed write.rooted.adds.nodes (.inl (has_of_tyOf typed))).trans typed)

/-- The root may have a new version. Transport its physical starting
places, including all the typed places of a captured parameter. -/
theorem exchange_root_places (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (same : a.sameBut b) {r : String} {x : Place × σ.Ty} (mem : x ∈ rootPlaces S a r) :
    x ∈ rootPlaces T b r := by
  unfold rootPlaces at mem ⊢
  cases was : (S.rootVer r).bind S.tyOf with
  | none => simp [was] at mem
  | some ty =>
    obtain ⟨k, ver, typed⟩ := Option.bind_eq_some_iff.1 was
    obtain ⟨n, now, type⟩ := exchange_version_type wf write r k ty ver typed
    rw [was] at mem
    rw [now, Option.bind_some, type, formal?_of_eq write.rooted.known write.rooted.names]
    simpa only [ArrivalAt.capture, same.1, same.2.1] using mem

/-- A first edit can change tags below a selected place. Only tags
strictly above it govern the steps leading to that place. -/
theorem exchange_storage_paths (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (same : a.sameBut b) (put : a.store.put p (some (.owned y)) = some b.store)
    {r : String} {g : Held} {ty : σ.Ty}
    (paths : ∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces S a r, ∃ q, x.1 = u.1.below q ∧
      TypeLeads σ (tagsAt a.store u.1) u.2 q x.2)
    (safe : ∀ x ∈ g.typedPlaces ty, p.covers x.1 = true → p = x.1) :
    ∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces T b r, ∃ q, x.1 = u.1.below q ∧
      TypeLeads σ (tagsAt b.store u.1) u.2 q x.2 := by
  intro x mem
  obtain ⟨u, atRoot, q, eq, leads⟩ := paths x mem
  refine ⟨u, exchange_root_places wf write same atRoot, q, eq, ReferencesSelect.leads_put put ?_ leads⟩
  rw [← eq]
  exact safe x mem

open HeldReferences

/-- Both the selected referent and any enclosing parameter capture
are checked against the same edit. A change to a selecting key can
end a holder without replacing the places selected by that holder. -/
theorem exchange_edit_storage (laws : StateLaws σ) (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (same : a.sameBut b) (put : a.store.put p (some (.owned y)) = some b.store)
    {A : Place → σ.Ty → Prop} {tp : σ.Ty} (aligned : Aligned σ a.store A)
    (led : HeldReferences.Reached σ a.store A p tp) (occupied : (ownedAt a.store p).isSome = true)
    (replacement : typedHeld σ (.owned y) tp = true)
    {ref r : String} {g : Held} {ty : σ.Ty}
    (value : contentIn (evalAll σ w T) (T.canon ref) = some g)
    (type : (T.tyOf (T.canon ref)).bind σ.referent = some ty)
    (was : ReferentThere σ a.store ty g)
    (placed : ∀ x ∈ g.typedPlaces ty, HeldReferences.Placed σ a.store A x)
    (spared : Spares p (some (.owned y)) (some g))
    (paths : ∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces S a r, ∃ q, x.1 = u.1.below q ∧
      TypeLeads σ (tagsAt a.store u.1) u.2 q x.2)
    (formal : ∀ d, S.formal? r = some d → ∃ c k t, a.capture d = some c ∧
      S.rootVer r = some k ∧ S.tyOf k = some t ∧ ReferentThere σ a.store t c ∧
      (∀ x ∈ c.typedPlaces t, HeldReferences.Placed σ a.store A x) ∧ Spares p (some (.owned y)) (some c)) :
    TargetStorage T b w ref r := by
  intro h t content typed
  obtain rfl := Option.some.inj (content.symm.trans value)
  obtain rfl := Option.some.inj (typed.symm.trans type)
  refine ⟨referent_put laws aligned placed was led put spared
    (fun _ _ _ => ⟨occupied, y, rfl, replacement⟩), exchange_storage_paths wf write same put paths
    (fun x mem => spared.held _ rfl x.1 (places_held mem)), ?_⟩
  intro d c u param capture current
  rw [formal?_of_eq write.rooted.known write.rooted.names] at param
  obtain ⟨original, k, prior, cap, ver, oldType, there, places, safe⟩ := formal d param
  have kept : b.capture d = a.capture d := by unfold ArrivalAt.capture; rw [same.1, same.2.1]
  rw [kept, cap] at capture
  cases capture
  obtain ⟨n, now, newType⟩ := exchange_version_type wf write r k prior ver oldType
  rw [now, Option.bind_some, newType] at current
  cases current
  exact referent_put laws aligned places there led put safe (fun _ _ _ => ⟨occupied, y, rfl, replacement⟩)

end Kernel.DescribeProof
