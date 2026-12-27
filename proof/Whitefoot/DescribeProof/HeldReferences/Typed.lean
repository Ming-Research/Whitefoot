import Whitefoot.DescribeProof.HeldReferences.Continuation
import Whitefoot.DescribeProof.OwnWriteTyped

/-!
# Values reached by a held reference

A write below a live reference changes the enclosing value. Alignment
identifies the type of the replaced part even when the write and the
reference use different parameters.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

/-- Change the store one selected place at a time. A run keeps its
original order and bounds, including when it is empty. -/
theorem referent_move {s t : Store} {ty : σ.Ty} {h : Held} (was : ReferentThere σ s ty h)
    (each : ∀ x ∈ h.typedPlaces ty, ∀ w, ownedAt s x.1 = some w → typedHeld σ (.owned w) x.2 = true →
      ∃ w', ownedAt t x.1 = some w' ∧ typedHeld σ (.owned w') x.2 = true) :
    ReferentThere σ t ty h := by
  obtain ⟨w, cap, typed⟩ := was
  cases h with
  | owned _ => exact nomatch (show (none : Option Owned) = some w from cap)
  | ref p ks => exact each (p, ty) (List.mem_singleton.2 rfl) w cap typed
  | range b es ks =>
    obtain ⟨distinct, below, el, elem, values⟩ := typed
    refine ⟨projectRange t es, rfl, distinct, below, el, elem, ?_⟩
    intro p mem
    obtain ⟨x, at_, ok⟩ := values p mem
    exact each (p, el) (List.mem_flatMap.2 ⟨el, by rw [elem]; exact List.mem_singleton.2 rfl,
      List.mem_map.2 ⟨p, mem, rfl⟩⟩) x at_ ok

/-- The replacement need only be an occupied, owned part when a
surviving referent actually contains the write. In particular, a write
to a reference binding beside it need not store an owned value. -/
theorem referent_put (laws : StateLaws σ) {s t : Store} {ty tp : σ.Ty} {h : Held} {p : Place}
    {A : Place → σ.Ty → Prop} {y : Option Held} (aligned : Aligned σ s A)
    (placed : ∀ x ∈ h.typedPlaces ty, Placed σ s A x) (was : ReferentThere σ s ty h)
    (led : Reached σ s A p tp) (put : s.put p y = some t) (spared : Spares p y (some h))
    (part : ∀ x ∈ h.typedPlaces ty, x.1.covers p = true →
      (ownedAt s p).isSome = true ∧ ∃ z, y = some (.owned z) ∧ typedHeld σ (.owned z) tp = true) :
    ReferentThere σ t ty h := by
  refine referent_move was ?_
  intro x mem w old typed
  by_cases over : x.1.covers p = true
  · obtain ⟨there, z, rfl, ok⟩ := part x mem over
    rcases placed x mem with at_ | word
    · obtain ⟨q, rfl, way⟩ := aligned_leads laws aligned at_ led over
      obtain ⟨w', get, holds⟩ := OwnWriteTyped.put_typed laws put old (typed_of_typedHeld typed) there way ok ⟨z, rfl⟩
      exact ⟨w', ownedAt_some get, typedHeld_of_typed laws holds⟩
    · rw [word p tp led] at over
      cases over
  · have off : p.covers x.1 = false := Bool.eq_false_iff.2 fun above => by
      have eq := spared.held h rfl x.1 (places_held mem) above
      exact over (by rw [eq, covers_self])
    have apart : p.overlaps x.1 = false := by simp [Place.overlaps, off, over]
    exact ⟨w, (ownedAt_put put apart).trans old, typed⟩

/-- A temporary can become a binding, or supply a parent for a slice,
before the next act that can end a reference. -/
def TypedName (S : State σ) (v : SValuation) (s : Store) (x : String) : Prop :=
  ∀ h t ty, contentIn (evalAll σ v S) x = some h → S.tyOf x = some t → σ.referent t = some ty →
    S.placesKnown x = true → ReferentThere σ s ty h

def TypedWith (S : State σ) (v : SValuation) (a : ArrivalAt σ) (made : List String) : Prop :=
  TypedAt S v a ∧ ∀ x ∈ made, TypedName S v a.store x

theorem typed_name_move {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {v w : SValuation} (keeps : KeepsInputs S v w)
    {x : String} (has : S.has x = true) {s : Store} (was : TypedName S v s x) :
    TypedName T w s x := by
  intro h t ty content typed ref known
  rw [content_kept wS wT sub keeps has] at content
  rw [tyOf_cases wS wT sub (.inl has)] at typed
  rw [known_in wS wT sub has] at known
  exact was h t ty content typed ref known

/-- A quiet act need only establish the type of the reference it makes.
The bindings and the earlier temporaries still read the same store. -/
theorem typed_quiet (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {act : Act σ} (formed : act.formedIn S = true) (quiet : act.quiet = true)
    {a b : ArrivalAt σ} {v w : SValuation} (lasts : Lasts σ S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    (new : ∀ name, act.makesReference? = some name →
      TypedName (S.perform act) w a.store ((S.perform act).canon name)) :
    TypedWith (S.perform act) w b (madeNext S made act) := by
  have same := quiet_same quiet taken
  subst b
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) act formed quiet
  have move := fun x (has : S.has x = true) =>
    typed_name_move wf well.wellFormed q.adds.nodes output.1 has (s := a.store)
  constructor
  · intro r ver p h t ty mem at_ valid
    rw [q.roots] at mem
    exact move ver (has_of_isVer (wf_rootVer wf (r, ver) mem))
      (fun g u el => was.1 r ver p g u el mem at_ valid) h t ty
  · intro x mem
    unfold madeNext at mem
    split at mem
    · cases mem
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨name, eq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 mem)
      exact new name eq
    obtain ⟨_, _, follows⟩ := lasts
    exact move x (follows x mem).1 (was.2 x mem)

theorem typed_read (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {name root : String} {path : SPath}
    (formed : (Act.read name root path : Act σ).formedIn S = true)
    {a b : ArrivalAt σ} {v w : SValuation} (cover : CoversUnder σ S a v)
    (lasts : Lasts σ S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.read name root path)) (output : ActOutput S (.read name root path) v w) :
    TypedWith (S.perform (.read name root path)) w b (madeNext S made (.read name root path)) := by
  refine typed_quiet laws wf formed rfl lasts was taken output ?_
  intro x hx
  obtain rfl : name = x := Option.some.inj hx
  obtain ⟨_, al, _⟩ := lasts
  intro h t ty content typed ref known
  obtain ⟨ver, p, hr, at_, valid, value, typeV, knownV, _⟩ :=
    (read_origin laws wf formed cover al taken output).2 h t ty content typed ref known
  exact was.1 root ver p h t ty (mem_of_lookup _ hr) at_ valid value typeV ref knownV

def TypesStep (σ : StateSetting) : Prop :=
  ∀ (S : State σ) made act, S.WellFormed = true → Act.formedIn S act = true → Coded S act → ActKept S made act →
    ∀ a b v w, CoversUnder σ S a v → Lasts σ S v a made → TypedWith S v a made →
      FromAct S act a b (fun u => u = v) w → CoversUnder σ (S.perform act) b w →
      TypedWith (S.perform act) w b (madeNext S made act)

theorem typed_prefixes {R : Reader} {src : SourceProgram} (know : FormalsApart.RunsKnown R src)
    (accepts : R.Accepts src) (step : TypesStep (R.setting src)) : TypedPrefixes R src := by
  intro p S pre post mem wf a b inputs out taken start w hw cov
  obtain ⟨made, kept, unknown, init⟩ := transfer_kept know accepts mem
  refine (acts_with know.laws TypedWith step taken wf (actsKept_append (xs := pre) kept).1
    ?_ w hw cov).2.1
  intro v hv cv
  obtain ⟨⟨A, al⟩, typed⟩ := start v hv cv
  refine ⟨init v a A al, typed, ?_⟩
  intro x hx _ _ _ _ _ _ known
  rw [unknown x hx] at known
  cases known

end Kernel.DescribeProof.HeldReferences
