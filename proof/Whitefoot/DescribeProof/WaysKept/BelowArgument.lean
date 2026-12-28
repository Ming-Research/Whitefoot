import Whitefoot.DescribeProof.HeldReferences.Returns
import Whitefoot.DescribeProof.WaysKept.Occupancy

/-!
# A surviving reference below a written argument [TYPE-12, REF-2]

What a typed value holds where steps of its type lead has their type (`path_typed`),
also after a call, since a reference that is still valid keeps the tags above what it
refers to (`below_argument`). Each place of an argument that the call writes below is
in the set the argument is followed in (`WritesPlace.member`).
-/

namespace Kernel.WaysKept

open DescribeProof.ReferencesSelect (leads_congr tagsIn_below tagsAt_owned)

variable {σ : StateSetting}

theorem step_typed (laws : StateLaws σ)
    {ty el : σ.Ty} {a c : Owned} {q : Path} (typed : σ.typed a ty = true)
    (step : TypeStep σ a.tag? ty q el) (found : a.at? q = some c) : σ.typed c el = true := by
  cases step with
  | field f i _ field =>
    exact laws.parts (fun _ => none) a ty [.field f] [i] el c typed
      (by simp [walkPath, field, found]) found
  | payload vn f vs i _ variants field tag index =>
    exact laws.parts (fun _ => none) a ty [.payload vn f] [i] el c typed
      (by simp [walkPath, variants, field, tag, index, found]) found
  | slot k _ element => exact laws.slots_typed ty el a c k typed element found
  | entry k _ entry => exact laws.entries_typed ty el a c k typed entry found

/-- A physical path may pass through an occupied slot for which there
is no successful walkPath at the end of the call. -/
theorem path_typed (laws : StateLaws σ)
    {tags : Path → Option Nat} {ty el : σ.Ty} {q : Path} (way : TypeLeads σ tags ty q el)
    {a c : Owned} (agree : tags = tagsIn a) (typed : σ.typed a ty = true)
    (found : a.at? q = some c) : σ.typed c el = true := by
  induction way generalizing a with
  | nil =>
    obtain rfl : a = c := Option.some.inj found
    exact typed
  | cons t q mid _ step _ ih =>
    rw [agree] at step
    rw [ov_at?_append] at found
    obtain ⟨b, here, there⟩ := Option.bind_eq_some_iff.mp found
    exact ih (a := b) (by rw [agree]; exact tagsIn_below here) (step_typed laws typed step here) there

/-- The caller's path needs only the tags above its target. The
argument itself can have changed throughout the call. -/
theorem below_argument (laws : StateLaws σ)
    {s last : Store} {held : Held} (heads : HeadsKept s last held)
    {p q z : Place} {ty el : σ.Ty} {a c : Owned} (mem : z ∈ heldPlaces held)
    (over : q.covers z = true)
    (led : LedFrom σ s p ty q el) (value : ownedAt last p = some a) (typed : σ.typed a ty = true)
    (found : ownedAt last q = some c) : σ.typed c el = true := by
  obtain ⟨path, rfl, way⟩ := led
  have same : TypeLeads σ (tagsAt last p) ty path el := by
    refine leads_congr way fun d pre ne => ?_
    have above : (p.below d).covers (p.below path) = true :=
      ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
    refine heads.tags _ mem (p.below d) (ov_covers_trans above over) fun same => ne ?_
    have eq := covers_antisymm above (by rw [same]; exact over)
    have paths : p.path ++ d = p.path ++ path := congrArg Place.path eq
    exact List.append_cancel_left paths
  unfold Place.below at found
  rw [StateProof.ownedAt_suffix, value, Option.bind_some] at found
  exact path_typed laws same (tagsAt_owned value) typed found

open DescribeProof DescribeProof.Formed StateProof.Extend

open DescribeProof.HeldReferences in
/-- A nonempty row supplies the original argument type, even if
the row writes only a part of the argument. -/
theorem WritesPlace.member {st : State σ} {info : CallInfo σ} {v : SValuation} {a b : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {A : Place → σ.Ty → Prop} {arg : Held} {t ty : σ.Ty} {d : Place}
    (actual : WritesPlace σ st info v a.store arg t d)
    (back : CallReturned σ st info v a b params result) (refers : σ.referent t = some ty)
    (track : ∀ w ∈ callWrites σ info st.canon, ∀ tg ∈ (st.targetsOf st.nodes.length w.1).filter
      (RefTarget.selected v (evalAll σ v st)), ∀ qs, rowPlaces σ st v a.store w.1 tg w.2 = some qs →
      d ∈ qs → Tracked σ st v a.store A w.1 ∧ st.placesKnown w.1 = true)
    (x : Place × σ.Ty) (hx : x ∈ arg.typedPlaces ty) : A x.1 x.2 := by
  obtain ⟨ref, row, mem, content, typed, tg, chosen, qs, places, hd⟩ := actual
  obtain ⟨tracked, known⟩ := track _ mem tg chosen qs places hd
  obtain ⟨other, ps, one, _, found, each⟩ :=
    DescribeProof.HeldReferences.written_argument back mem tracked content typed refers known
  rw [one] at chosen
  obtain rfl := List.mem_singleton.mp chosen
  obtain rfl := Option.some.inj (places.symm.trans found)
  exact each d hd x hx

end Kernel.WaysKept
