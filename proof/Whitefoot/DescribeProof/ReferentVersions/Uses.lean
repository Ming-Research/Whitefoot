import Whitefoot.DescribeProof.ReferentVersions.Validity
import Whitefoot.DescribeProof.Forms.Simple

/-!
# A use below a fixed parameter on an edge (#2199)

Read the parameter binding from coverage at each cut. Its name still
has the entry version by the source reading of fixed references. The
event test uses that very reference, including the support of a range.
-/

namespace Kernel.ReferentVersions

open FormsProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
  {inputs out : SValuation → Prop} {pre : List (Act (R.setting src))} {r : String} {d : FormalReads}

/-- Recover the reference named by the source before every act of
the prefix. The final root need only be mentioned by a later act. -/
structure FixedUse (R : Reader) (src : SourceProgram) (f : Frame SourcePt)
    (st : State (R.setting src)) (pre : List (Act (R.setting src))) (r : String) (d : FormalReads) : Prop where
  source : ∃ fn ∈ (R.source src).fns, (SPt.of f.point).fn = fn.name ∧
    referentAt fn (SPt.of f.point).pos d.parameter = some r
  own : referentBinding d.parameter = none
  unplaced : ∀ act ∈ pre, placed act ≠ some d.parameter
  roots : ∀ before act after, pre = before ++ act :: after →
    (st.applyAll before).formal? r = some d ∧ (∃ ver, (st.applyAll before).rootVer r = some ver) ∧
    ParameterRoot (st.applyAll before) d

/-- The physical event at a prefix cannot destroy the entry capture.
The comparison concerns no other reference stored in the frame. -/
def EventsSpare (st : State (R.setting src)) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) (pre : List (Act (R.setting src))) (d : FormalReads) (q : Place) : Prop :=
  ∀ before act after, pre = before ++ act :: after →
  ∀ c e prior, ActsTaken (R.setting src) st before a c inputs prior →
  ∀ u, prior u → CoversUnder (R.setting src) (st.applyAll before) c u →
  ∀ batch, ActTaken (R.setting src) (st.applyAll before) (u.supply batch) c e act →
  ∀ h, a.capture d = some h → SparesBinding (st.applyAll before) c e (u.supply batch) d.parameter q h act

theorem FixedUse.valid (use : FixedUse R src f st pre r d)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {post : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st pre a b inputs out)
    (possible : ∃ w, out w ∧ CoversUnder (R.setting src) (st.applyAll pre) b w)
    (locations : RootsPlaced R src m prior s f b)
    (formal : (st.applyAll pre).formal? r = some d)
    (live : (R.setting src).refValid a.history (.binding f.readAct d.parameter) = true)
    (safe : EventsSpare (R := R) (src := src) st a inputs pre d (Place.binding f.readAct d.parameter)) :
    formalValid (st.applyAll pre) b r = true := by
  have here : b.place d.parameter = some (Place.binding f.readAct d.parameter) := by
    rcases locations d.parameter with same | ⟨ne, _⟩
    · exact same.trans (reading_place use.own)
    · exact absurd use.own ne
  have initial := ((acts_back taken possible).2.2.2 d.parameter use.unplaced).symm.trans here
  simp only [formalValid, formal, Option.all_some, here, Option.any_some]
  refine valid_prefix (q := Place.binding f.readAct d.parameter) taken possible live ?_
  intro before act after eq c e prior earlier u given cover batch one
  obtain ⟨fn, member, name, fixed⟩ := use.source
  have known := referentsKnown R src accepts reads laws fn member (SPt.of f.point) st (pre ++ post)
    before ((act :: after) ++ post) listed name (by rw [eq, List.append_assoc])
  obtain ⟨at_, ⟨ver, root⟩, param⟩ := use.roots before act after eq
  obtain ⟨q, h, binding, cap⟩ := binding_at laws cover known at_ root fixed param
  obtain ⟨_, entry, _, loc⟩ := acts_back earlier ⟨u, given, cover⟩
  have same := loc d.parameter fun x mem => use.unplaced x (by rw [eq]; exact List.mem_append_left _ mem)
  have whereAt := Option.some.inj (binding.place.symm.trans (same.trans initial))
  subst q
  unfold ArrivalAt.capture at cap
  rw [same, entry] at cap
  exact ⟨_, h, binding, safe before act after eq c e prior earlier u given cover batch one h cap⟩

end Kernel.ReferentVersions
