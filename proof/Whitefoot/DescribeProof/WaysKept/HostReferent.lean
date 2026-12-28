import Whitefoot.DescribeProof.WaysKept.BelowArgument
import Whitefoot.DescribeProof.WaysKept.HostLayout
import Whitefoot.DescribeProof.WaysKept.ReturnedParts

/-!
# Contents of a surviving reference after a host call [HOST-2, TYPE-12]

A host gives each place it writes a value of the type the declaration names
there. A write above a target of a surviving reference is at the target. Those
below it lie at the ends of steps of its type, so the value they leave there
has that type too.
-/

namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed DescribeProof.HeldReferences StateProof.Extend

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- **A host call keeps what a caller's surviving reference refers to typed.**
`written` and `named` say that steps of types lead to each place the call
writes, with the type the host's value has there, and `filled` that the place
held a value before the call. -/
theorem host_referent (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (host : HostReturn R src ms s act p q a a1 a2 args (st.applyAll before) info v)
    {tg : RefTarget} {ty : (R.setting src).Ty}
    {A : Place → (R.setting src).Ty → Prop} (aligned : Aligned (R.setting src) a1.store A)
    (settled : DescribeProof.HeldReferences.Settled (R.setting src) (st.applyAll before) v a1.store A tg held ty)
    (written : ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      ∃ td, Reached (R.setting src) a1.store A x.2 td)
    (named : ∀ sent targets, ReturnArgs (R.setting src) (st.applyAll before) info v sent →
      hostTargets? (R.setting src) sent (((R.setting src).rowWrites info.callee).map (·.1)) = some targets →
      ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store, ∀ td, (x.2, td) ∈ targets →
        Reached (R.setting src) a1.store A x.2 td)
    (filled : ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      (ownedAt a1.store x.2).isSome = true)
    (there : ReferentThere (R.setting src) a1.store ty held) :
    ReferentThere (R.setting src) a2.store ty held := by
  refine referent_moves ?_ there
  intro z el hz c left typed
  have held' := places_held hz
  obtain ⟨d, right⟩ := Option.isSome_iff_exists.mp
    (host_present h know free ex into state taken admits covers returned mem place holds valid1 valid2 host z held'
      (Option.isSome_iff_exists.mpr ⟨c, left⟩))
  refine ⟨d, right, ?_⟩
  have old : (R.setting src).typed c el = true := (Bool.and_eq_true_iff.mp typed).2
  suffices fits : (R.setting src).typed d el = true from
    Bool.and_eq_true_iff.mpr ⟨StateProof.inTypeRange_of_typed h.laws fits, fits⟩
  have along : LiesAlong held z := Or.inl ⟨z, held', ov_covers_refl z⟩
  have outcome := fun {x : Place} {label : String}
      (hx : (label, x) ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store) =>
    host_written_outcome h know free ex into state taken admits covers mem place holds valid1 valid2 host along hx
  -- Steps of the target's type lead to a place below it that steps lead to.
  have way : ∀ {x : Place} {td : (R.setting src).Ty}, Reached (R.setting src) a1.store A x td →
      z.covers x = true → LedFrom (R.setting src) a1.store z el x td := by
    intro x td reached over
    rcases settled.places (z, el) hz with member | word
    · exact aligned_leads h.laws aligned member reached over
    · exact absurd over (Bool.eq_false_iff.mp (word.beside x td reached))
  by_cases hit : ∃ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store, x.2.covers z = true
  · obtain ⟨⟨label, x⟩, hx, over⟩ := hit
    rcases outcome hx with same | ⟨only, sent, targets, b, td, given, groups, listed, got, good⟩
    · unfold ownedAt at right
      rw [get_below same over] at right
      obtain rfl := Option.some.inj (left.symm.trans right)
      exact old
    · have at' : x = z := only over
      subst x
      obtain rfl := ledFrom_type (way (named sent targets given groups _ hx td listed) over)
      have now : ownedAt a2.store z = some b := by
        unfold ownedAt
        rw [got]
      obtain rfl := Option.some.inj (right.symm.trans now)
      exact good
  have off : ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store, x.2.covers z = false :=
    fun x hx => Bool.eq_false_iff.mpr fun over => hit ⟨x, hx, over⟩
  refine returned_parts h.laws returned left right old
    (Y := fun y => ∃ label, (label, y) ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store)
    (fun x hx => ⟨x.2, ⟨x.1, hx⟩, ov_covers_refl _⟩) (fun y ⟨label, hy⟩ => off _ hy) ?_
  rintro r ⟨label, hx⟩
  have over := ov_covers_below z r
  have at1 : ownedAt a1.store (z.below r) = c.at? r := by
    unfold Place.below
    rw [StateProof.ownedAt_suffix, left, Option.bind_some]
  have at2 : ownedAt a2.store (z.below r) = d.at? r := by
    unfold Place.below
    rw [StateProof.ownedAt_suffix, right, Option.bind_some]
  have present : (ownedAt a1.store (z.below r)).isSome = true := filled _ hx
  rw [at1] at present
  refine ⟨present, ?_⟩
  have leads : ∀ {td : (R.setting src).Ty}, Reached (R.setting src) a1.store A (z.below r) td →
      TypeLeads (R.setting src) (tagsIn c) el r td := by
    intro td reached
    obtain ⟨r', eq, steps⟩ := way reached over
    obtain rfl : r = r' := List.append_cancel_left (congrArg Place.path eq)
    rwa [DescribeProof.ReferencesSelect.tagsAt_owned left] at steps
  rcases outcome hx with same | ⟨_, sent, targets, b, td, given, groups, listed, got, good⟩
  · obtain ⟨td, reached⟩ := written _ hx
    obtain ⟨u, found⟩ := Option.isSome_iff_exists.mp present
    refine ⟨td, u, leads reached, ?_, path_typed h.laws (leads reached) rfl old found⟩
    rw [← at2, ← found, ← at1]
    unfold ownedAt
    rw [same]
  · refine ⟨td, b, leads (named sent targets given groups _ hx td listed), ?_, good⟩
    rw [← at2]
    unfold ownedAt
    rw [got]

end Kernel.WaysKept
