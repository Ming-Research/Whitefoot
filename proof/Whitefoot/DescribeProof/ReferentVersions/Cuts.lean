module

public import Whitefoot.RegionReads
public import Whitefoot.DescribeProof.ReferentVersions.Apart
public import Whitefoot.DescribeProof.ReferentVersions.Writes

/-!
# A write below an entry of the ownership row (#2199)

Follow the static steps kept by the row comparison. Only a terminal
observation can witness a write. In particular the tag inspected before
a payload is not a write to the enclosing enum. A projected element
comes from the captured list, independently of the base's layout.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Writes

variable {σ : StateSetting}

/-- Resolution of a static prefix of an observation. A measure has
its own storage word. Only a backed observation needs that word. -/
inductive CutAt (σ : StateSetting) : σ.Ty → ObservationPath → List RowStep → Prop
  | stop {ty o} : CutAt σ ty o []
  | field {ty f i el o steps} : σ.field ty f = some (i, el) → CutAt σ el o steps →
      CutAt σ ty (.field f :: o) (.field i :: steps)
  | payload {ty v f tag i el o steps} : σ.payloadField ty v f = some (i, el) → CutAt σ el o steps →
      CutAt σ ty (.payload v f :: o) (.payload tag i :: steps)
  | measure {ty m i o} : (∀ a path, σ.measurePath ty a m = some path → path = [i]) →
      RegionReads.WordsBesideSlots σ ty →
      CutAt σ ty (.measure m :: o) [.measure i]

theorem CutAt.under {ty : σ.Ty} {o : ObservationPath} {steps : List RowStep}
    (cut : CutAt σ ty o steps) {idx : String → Option Int} {base : Path} {w : Option Owned}
    {part : ObservedPart} (mem : part ∈ observePath σ idx o base ty w false)
    (terminal : part.support = false) : base ++ steps.map RowStep.part <+: part.path := by
  induction cut generalizing base w with
  | stop =>
    simpa using observe_prefix idx _ _ _ _ part mem
  | field atField _ ih =>
    rw [step_field idx _ _ _ _ _ _ _ _ atField] at mem
    split at mem
    · simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using ih mem
    · rw [List.mem_singleton] at mem
      subst part
      cases terminal
  | @payload t v _ _ _ _ _ _ atField _ ih =>
    rw [step_payload, List.mem_cons] at mem
    rcases mem with eq | mem
    · subst part
      cases terminal
    cases variants : σ.variants t with
    | none => simp [variants] at mem
    | some vs =>
      simp only [variants, atField] at mem
      split at mem
      · simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using ih mem
      · cases mem
  | @measure t m i tail word _ =>
    cases w with
    | none =>
      rw [step_measure] at mem
      simp only [layoutWords, List.nil_append, List.mem_singleton] at mem
      subst part
      cases terminal
    | some a =>
      rw [observe_measure, List.mem_append, List.mem_singleton] at mem
      rcases mem with dep | eq
      · exact absurd (layoutWords_marks _ _ _ _ part dep).2 (by simp [terminal])
      subst part
      cases found : σ.measurePath t a m with
      | none => simp [found] at terminal
      | some path =>
        have same := word a path found
        subst path
        simp [RowStep.part]

/-- The path comparison needed by an individual row selection. -/
def CutSelects (σ : StateSetting) (ty : σ.Ty) (h : Held) (o : ObservationPath) (path : RowPath) : Prop :=
  match h with
  | .ref .. => CutAt σ ty o path.steps
  | .range .. => path.steps = [] ∨ ∃ m rest, o = .measure m :: rest
  | .owned .. => False

theorem under_entry {s : Store} {act : ActId} {e : RowEntry} {ty : σ.Ty} {h : Held}
    {o : ObservationPath} {idx : String → Option Int} {w : Option Owned} {part : ObservedPart} {z p : Place}
    (saved : s.root? (.binding act (entryName e.path.param)) = some h)
    (cut : CutSelects σ ty h o e.path)
    (mem : part ∈ observePath σ idx o [] ty w (isRange h)) (terminal : part.support = false)
    (physical : physicalObservation h part = some z) (covers : z.covers p = true) :
    UnderEntry s act e p := by
  unfold UnderEntry
  rw [saved]
  cases h with
  | owned => exact False.elim cut
  | range b es ks =>
    change e.path.steps = [] ∨ ∃ m rest, o = .measure m :: rest at cut
    rcases cut with steps | ⟨m, rest, rfl⟩
    case inr =>
      change part ∈ observePath σ idx (.measure m :: rest) [] ty w true at mem
      rw [step_length, List.mem_singleton] at mem
      subst part
      cases terminal
    rw [heldRowPlaces_range, steps]
    obtain ⟨q, member, above⟩ := FollowsProof.physical_held physical
    exact ⟨q, member, ov_covers_trans above covers⟩
  | ref q ks =>
    rw [heldRowPlaces_ref]
    have prefixPath : e.path.below <+: part.path :=
      (show CutAt σ ty o e.path.steps from cut).under mem terminal
    have atPlace : q.below part.path = z := Option.some.inj physical
    subst z
    refine ⟨_, List.mem_cons_self, ov_covers_trans (q := q.below part.path) (ov_covers_iff.mpr ⟨rfl, ?_⟩) covers⟩
    obtain ⟨rest, path⟩ := prefixPath
    exact ⟨rest, by simp only [Place.below, ← path, List.append_assoc]⟩

/-- Keep the particular write row in the witness, since another
observation of the same parameter may lie outside its write entries. -/
theorem attributed_selection {step : Bool} {st : State σ} {a : ArrivalAt σ} {root old : String} {d : FormalReads}
    {ty : σ.Ty} {h : Held} {p : Place}
    (formal : st.formal? root = some d) (capture : a.capture d = some h)
    (version : st.rootVer root = some old) (type : st.tyOf old = some ty)
    (attr : attributedWrite st a root p step = true) :
    ∃ row ∈ d.writes, (!(step && row.measured)) = true ∧
      ∃ part ∈ (if step then row else row.reached).parts σ
        (fun x => frozenIndex st a.entry (a.inputs d) d (.name x)) ty (captureContents a.store h) (isRange h),
        part.support = false ∧ ∃ z, physicalObservation h part = some z ∧ z.covers p = true := by
  replace attr := attributed_row attr
  unfold attributedRow at attr
  simp only [formal, capture, version, Option.bind_some, type] at attr
  obtain ⟨row, listed, selected⟩ := List.any_eq_true.mp attr
  obtain ⟨ordinary, chose⟩ := Bool.and_eq_true_iff.mp selected
  let region := if step then row else row.reached
  let idx := fun x => frozenIndex st a.entry (a.inputs d) d (.name x)
  cases places : region.places σ idx ty h (captureContents a.store h) with
  | none =>
    change (region.places σ idx ty h (captureContents a.store h)).any (fun ps => ps.any (·.covers p)) = true at chose
    rw [places] at chose
    cases chose
  | some ps =>
    change (region.places σ idx ty h (captureContents a.store h)).any (fun qs => qs.any (·.covers p)) = true at chose
    rw [places] at chose
    obtain ⟨z, inList, above⟩ := List.any_eq_true.mp (show ps.any (·.covers p) = true from chose)
    let parts := region.parts σ idx ty (captureContents a.store h) (isRange h)
    have map : ((guard (parts.all (fun part => part.typed && part.backed) = true) : Option Unit).bind
        fun _ => (parts.filter fun part => !part.support).mapM (physicalObservation h)) = some ps := places
    obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp map
    obtain ⟨part, kept, physical⟩ := Extend.mapM_mem _ mapped z inList
    obtain ⟨mem, terminal⟩ := List.mem_filter.mp kept
    exact ⟨row, listed, ordinary, part, mem, by simpa using terminal, z, physical, above⟩

theorem attributed_region {step : Bool} {st : State σ} {a : ArrivalAt σ} {root old : String} {d : FormalReads}
    {ty : σ.Ty} {h : Held} {p : Place} {s : Store} {act : ActId} {entries : List RowEntry}
    (formal : st.formal? root = some d) (capture : a.capture d = some h)
    (version : st.rootVer root = some old) (type : st.tyOf old = some ty)
    (rows : ∀ row ∈ d.writes, (!(step && row.measured)) = true → ∃ e ∈ entries, e.cat = .writes ∧
      e.path.param = d.parameter ∧ s.root? (.binding act (entryName e.path.param)) = some h ∧
      CutSelects σ ty h ((if step then row else row.reached).region (frozenIndex st a.entry (a.inputs d) d)) e.path)
    (attr : attributedWrite st a root p step = true) :
    ∃ e ∈ entries, e.cat = .writes ∧ e.path.param = d.parameter ∧ UnderEntry s act e p := by
  obtain ⟨row, listed, ordinary, part, mem, terminal, z, physical, above⟩ :=
    attributed_selection formal capture version type attr
  obtain ⟨e, member, writes, param, saved, cut⟩ := rows row listed ordinary
  let idx := fun x => frozenIndex st a.entry (a.inputs d) d (.name x)
  exact ⟨e, member, writes, param, under_entry (idx := idx) (w := captureContents a.store h)
    saved cut mem terminal physical above⟩

theorem attributed_under {st : State σ} {a : ArrivalAt σ} {root old : String} {d : FormalReads}
    {ty : σ.Ty} {h : Held} {p : Place} {s : Store} {act : ActId} {entries : List RowEntry}
    (formal : st.formal? root = some d) (capture : a.capture d = some h)
    (version : st.rootVer root = some old) (type : st.tyOf old = some ty)
    (rows : ∀ row ∈ d.writes, row.measured = false → ∃ e ∈ entries, e.cat = .writes ∧
      e.path.param = d.parameter ∧ s.root? (.binding act (entryName e.path.param)) = some h ∧
      CutSelects σ ty h (row.region (frozenIndex st a.entry (a.inputs d) d)) e.path)
    (attr : attributedWrite st a root p true = true) :
    ∃ e ∈ entries, e.cat = .writes ∧ e.path.param = d.parameter ∧ UnderEntry s act e p := by
  refine attributed_region formal capture version type ?_ attr
  intro row listed ordinary
  exact rows row listed (by simpa using ordinary)

end Kernel.ReferentVersions
