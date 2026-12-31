module

public import Whitefoot.DescribeProof.ReferentVersions.UseSources
public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.OwnProofs.RowEditClass

/-! # The fixed parameter at an independently taken prefix (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open FormsProof DescribeProof StateProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {st : State (R.setting src)} {a c : ArrivalAt (R.setting src)}
  {inputs out : SValuation → Prop} {pre post before after : List (Act (R.setting src))}
  {r : String} {d : FormalReads} {u : SValuation} {h : Held}

/-- At an in-place continuation the argument evaluation places no
bindings. Extract its covered valuation from the chosen prefix. -/
theorem edge_binding (reads : R.Reads src) (edge : EdgeFrom R src m prior s f st a inputs)
    (given : ∃ v, inputs v) {x : String} (own : referentBinding x = none) :
    a.place x = some (Place.binding f.readAct x) := by
  cases edge with
  | point => exact reading_place own
  | called q acts rest info initial prior_ args first targs events result into state standing taken =>
    obtain ⟨_, ⟨v, hv, cover, _⟩, _⟩ := given
    have argsOnly := (WaysKept.call_evaluated reads into).1
    have away : ∀ act ∈ acts, placed act ≠ some x := by
      intro act mem
      have ok := argsOnly act mem
      cases act with
      | declare | atomic => cases ok
      | _ => simp [placed]
    exact ((acts_back taken ⟨v, hv, cover⟩).2.2.2 x away).trans (reading_place own)

/-- The place, the actual reference held there and its typed entry
capture come from this prefix. No execution of the remaining acts is
required. -/
theorem FixedUse.prefix_binding (use : FixedUse (R := R) (src := src) st pre r d)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (edge : EdgeFrom R src m prior s f st a inputs)
    (listed : (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (split : pre = before ++ after)
    (taken : ActsTaken (R.setting src) st before a c inputs out)
    (given : out u) (cover : CoversUnder (R.setting src) (st.applyAll before) c u)
    (cap : a.capture d = some h) :
    BindingAt (st.applyAll before) c d.parameter (Place.binding f.readAct d.parameter) h ∧
    ∃ ver p ty, (r, ver) ∈ (st.applyAll before).roots ∧ c.place r = some p ∧
      captureTyped (R.setting src) ty d.mode c.entry p h = true := by
  have formed := transfers_formed R src accepts reads _ _ _ listed
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨formal, kept, plain⟩ := use.roots before after split
  obtain ⟨⟨v, hv, _⟩, entry, _, loc⟩ := acts_back taken ⟨u, given, cover⟩
  have same := loc d.parameter fun act mem =>
    use.unplaced formed.1 act (by rw [split]; exact List.mem_append_left _ mem)
  have here := same.trans (edge_binding reads edge ⟨v, hv⟩ use.own)
  have current : c.capture d = some h := (Iterations.capture_of_places same entry).trans cap
  rw [split, List.append_assoc] at listed
  obtain ⟨ver, root⟩ := Option.isSome_iff_exists.mp (transfer_versions accepts reads laws listed formal)
  obtain ⟨q, saved, binding, found⟩ := binding_at laws cover formal root kept plain
  have eq := Option.some.inj (binding.place.symm.trans here)
  subst q
  have heldEq := Option.some.inj (found.symm.trans current)
  subst saved
  have mem : (r, ver) ∈ (st.applyAll before).roots := mem_of_lookup _ root
  obtain ⟨p, atRoot, agree⟩ := cover.2.2.2.1 (r, ver) mem
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨value, ty, parts⟩ := Iterations.formalParts_of laws agree
  have savedCap := captured laws cover formal root ⟨⟨_, mem_of_lookup _ kept⟩, plain⟩ parts.capture
  have eq := Option.some.inj (savedCap.symm.trans current)
  subst value
  exact ⟨binding, ver, p, ty, mem, atRoot, parts.held⟩

private theorem outside {p z : Place} (off : z.overlaps p = false) : p.covers z = false := by
  unfold Place.overlaps at off
  exact (Bool.or_eq_false_iff.mp off).2

/-- A fresh declaration cannot cover a captured element or its range
base. The selectors of an entries reference may have other roots. -/
theorem fresh_capture {σ : StateSetting} {ty : σ.Ty} {mode : Option RangeMode}
    {entry : Store} {base p : Place} (held : captureTyped σ ty mode entry base h = true)
    (off : base.overlaps p = false) (keys : ∀ z ∈ h.selectors, p.covers z = false) :
    h.endedBy (.write p) = false := by
  unfold Held.endedBy
  apply Bool.or_eq_false_iff.mpr
  constructor
  · apply List.any_eq_false.mpr
    intro z mem
    apply Bool.eq_false_iff.mp
    apply RowEditClass.proper_of_covers
    apply outside
    refine ov_apart_of_covers off ?_ (ov_covers_refl _)
    cases h with
    | owned => cases held
    | ref q ks =>
      have eq : z = q := List.mem_singleton.mp mem
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at held
      rw [eq, held.1.2]
      exact ov_covers_refl _
    | range b es ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at held
      rw [held.1.1.1.2]
      obtain ⟨_, _, all⟩ := (Option.any_eq_true _ _).mp held.2
      exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all z mem)).1
  · change h.support.places.any (rangePathEnds (.write p)) = false
    apply List.any_eq_false.mpr
    intro z mem
    apply Bool.eq_false_iff.mp
    change p.covers z = false
    rcases List.mem_append.mp mem with parent | key
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp parent
      cases h with
      | owned => cases held
      | ref => simp [Held.support, Held.base] at hb
      | range run es ks =>
        have eq : b = run := List.mem_singleton.mp hb
        simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at held
        rw [eq, ← held.1.1.1.2]
        exact outside off
    exact keys z key

/-- The fresh placement check concerns all roots of the state before
the declaration, including both the binding and the formal root. -/
theorem FixedUse.spare_declaration (use : FixedUse (R := R) (src := src) st pre r d)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (edge : EdgeFrom R src m prior s f st a inputs)
    (listed : (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    {name root val ver : String} {b : ArrivalAt (R.setting src)} {batch : List (String × Option Held)}
    (split : pre = before ++ .declare name root val ver :: after)
    (taken : ActsTaken (R.setting src) st before a c inputs out)
    (given : out u) (cover : CoversUnder (R.setting src) (st.applyAll before) c u)
    (one : ActTaken (R.setting src) (st.applyAll before) (u.supply batch) c b (.declare name root val ver))
    (cap : a.capture d = some h)
    (keys : ∀ p, b.place root = some p → ∀ z ∈ h.selectors, p.covers z = false) :
    SparesBinding (st.applyAll before) c b (u.supply batch) d.parameter
      (Place.binding f.readAct d.parameter) h (.declare name root val ver) := by
  obtain ⟨binding, old, base, ty, mem, loc, held⟩ :=
    use.prefix_binding accepts reads laws edge listed split taken given cover cap
  obtain ⟨p, place, _, _, _, _, _, fresh, _⟩ := one
  intro dest here
  have eq := Option.some.inj (here.symm.trans place)
  subst dest
  refine ⟨?_, fresh_capture held (fresh (r, old) mem base loc) (keys p place)⟩
  obtain ⟨version, member⟩ := binding.root
  have off := outside (fresh (d.parameter, version) member _ binding.place)
  intro same
  rw [same, ov_covers_refl] at off
  cases off

end Kernel.ReferentVersions
