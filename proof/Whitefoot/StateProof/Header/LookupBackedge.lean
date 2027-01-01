module

public import Whitefoot.StateProof.Header.LookupEntry
public import Whitefoot.DescribeProof.SavedPlaces.Further

/-! # Replaying a plain path on a further iteration [STATE-5]

Each demand needs room only along its own path. A descriptor's
width uses its last slot as a lower bound. The mix supplies the
upper bound. A word already listed by an ancestor comes from the
store. An unlisted scalar still has its entering value.
-/

@[expose] public section


namespace Kernel.StateProof.HeaderLookup

open HeaderPlaces NamedPlaces

def Need.path : Need → Path
  | .childAt i d => i :: d.path
  | .room i => [i]
  | .count (n + 1) => [n]
  | _ => []

/-- A demand beyond the entering width needs a store sequence with the
same tag and enough slots. The two sequences may be stored differently. -/
def GrowthFits (R : PlaceSet) (o x : Owned) (q : Path) : Prop :=
  ∀ p i s, q = p ++ i :: s → R (tagsTo (some o) p) → ∀ hp t ps, o.at? p = some (.agg hp t ps) → ps.length ≤ i →
    ∃ k xs, x.at? p = some (.agg k t xs) ∧ i < xs.length

theorem GrowthFits.child {R : PlaceSet} {q : Path} {hp k : Bool} {t u i : Nat} {os xs : Parts} {a b : Owned}
    (fits : GrowthFits R (.agg hp t os) (.agg k u xs) (i :: q))
    (ha : (os.get? i).join = some a) (hb : (xs.get? i).join = some b) :
    GrowthFits (placesBelow R [(some t, i)]) a b q := by
  intro p j s eq room h v ps found le
  have step := fits (i :: p) j s (by rw [eq]; rfl) (by rw [tagsTo_agg, ha]; exact room) h v ps
  rw [at_cons, at_part, ha, at_cons, at_part, hb] at step
  exact step found le

private theorem enough {R : PlaceSet} {hp t k u} {os ys zs xs : Parts} {i : Nat} {tail : Path}
    (ends : os.length = ys.length ∨ (R [] ∧ os.length ≤ ys.length))
    (laid : os.length = zs.length ∨ (R [] ∧ os.length ≤ zs.length))
    (roomy : AggregateRoomy R (.agg hp t zs) (.agg k u xs))
    (fits : GrowthFits R (.agg hp t os) (.agg k u xs) (i :: tail))
    (lt : i < ys.length) : i < zs.length := by
  by_cases old : i < os.length
  · rcases laid with eq | ⟨_, le⟩ <;> omega
  rcases ends with eq | ⟨room, _⟩
  · omega
  obtain ⟨h, ps, same, below⟩ := fits [] i tail rfl room hp t os rfl (Nat.le_of_not_gt old)
  have le := roomy [] hp h t zs ps room (.nil _) rfl same
  omega

private theorem inside {ps : Parts} {i : Nat} {w : Owned} (h : (ps.get? i).join = some w) :
    i < ps.length := by
  cases e : ps.get? i with
  | none => rw [e] at h; cases h
  | some v => exact rel_parts_get?_lt ps i v e

theorem Holds.overlay {N R : PlaceSet} {o y x z : Owned} {d : Need}
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : AggregateTakes N z x)
    (roomy : AggregateRoomy R z x) (mix : Mix o x z) (fits : GrowthFits R o x d.path)
    (hy : Holds d y) (hx : Holds d x) : Holds d z := by
  by_cases here : N []
  · have eq : z = x := by simpa [Owned.at?] using takes [] here (.nil _) (.nil _)
    exact eq.symm ▸ hx
  cases hy with
  | word =>
    cases ends with
    | named n => exact (here n).elim
    | same =>
      cases laid with
      | named n => exact (here n).elim
      | same => exact .word
  | admits lo hi =>
    cases ends with
    | named n => exact (here n).elim
    | same =>
      cases laid with
      | named n => exact (here n).elim
      | same => exact .admits lo hi
  | tag =>
    obtain ⟨_, rfl, _⟩ := ends.to_agg.resolve_left here
    obtain ⟨_, rfl, _⟩ := laid.from_agg.resolve_left here
    exact .tag
  | room lt =>
    cases hx with
    | room =>
      obtain ⟨_, rfl, len, _⟩ := ends.to_agg.resolve_left here
      obtain ⟨_, rfl, size, _⟩ := laid.from_agg.resolve_left here
      exact .room (enough len size roomy (tail := []) fits lt)
  | @count hp t ys n yn =>
    cases hx with
    | @count k u xs _ xn =>
      obtain ⟨os, rfl, len, _⟩ := ends.to_agg.resolve_left here
      obtain ⟨zs, rfl, size, _⟩ := laid.from_agg.resolve_left here
      have upper : zs.length ≤ n := by
        rcases mix.header with h | h <;> simp only [SameHeader, Owned.partCount] at h <;> omega
      apply Holds.count
      cases n with
      | zero => omega
      | succ m =>
        have lt := enough len size roomy (i := m) (tail := []) fits (by omega)
        omega
  | @childAt hp t ys i a rest ha ya =>
    cases hx with
    | @childAt k u xs _ b _ hb xb =>
      obtain ⟨os, rfl, len, one, kids⟩ := ends.to_agg.resolve_left here
      obtain ⟨zs, rfl, size, one', kids'⟩ := laid.from_agg.resolve_left here
      have lz := enough len size roomy (tail := rest.path) fits (inside ha)
      by_cases named : N [(some t, i)]
      · have eq := takes [i] (by rw [tagsTo_agg]; exact named) (.one lz) (.one _ _)
        rw [at_part, at_part] at eq
        exact .childAt (eq.trans hb) xb
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (show (os.get? i).join ≠ none from by
        intro e
        rw [(one i named).1 e] at ha
        cases ha)
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (show (zs.get? i).join ≠ none from by
        intro e
        rw [(one' i named).2 e] at hw
        cases hw)
      have sub : Mix w b c := by
        have step := mix.step i
        rw [at_part, at_part, at_part, hw, hb, hc] at step
        rcases step with eq | eq | ⟨_, _, _, ew, eb, ec, m⟩
        · cases eq; exact .left _ _
        · cases eq; exact .right _ _
        · cases ew; cases eb; cases ec; exact m
      have atB := (at_part k u xs i).trans hb
      exact .childAt hc (Holds.overlay (kids i w a hw ha) (kids' i w c hw hc)
        (takes.child hc atB) (roomy.child hc atB) sub (GrowthFits.child fits hw hb) ya xb)
termination_by structural d

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {v : SValuation} {a : ArrivalAt σ} {r old now : String} {ty : σ.Ty} {y x : Owned}

theorem further_lookup (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (finish : contentValue (evalAll σ v I) now = some y)
    {idx : String → Option Int} {path : SPath} {base : Place} {proj : Option (Projection σ)}
    {g : Held} {ds : List Need} (lk : Lookup σ idx path base ty proj g ds y x)
    (fits : ∀ o, contentValue (evalAll σ v E) old = some o → ∀ d ∈ ds,
      GrowthFits (roomsAt σ (h.placesOf r) (E.projectionOf r).isSome ty) o x d.path) :
    ∃ o, contentValue (evalAll σ v E) old = some o ∧
      Lookup σ idx path base ty proj g ds (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r)) x := by
  obtain ⟨o, start⟩ := backedge_present laws wf wi kept next part first last typed finish
  have ok := (backedge_listed kept next part first last).1
  have ends := backedge_differs laws wf wi formed kept next cover part first last typed start finish
  have laid := overlay_differs (σ := σ) (E.projectionOf r).isSome o x ty (h.placesOf r)
  obtain ⟨takes, roomy⟩ := overlay_aggregate laws ok (E.projectionOf r).isSome o x ty
  have mix := headerOverlay_mix (σ := σ) (E.projectionOf r).isSome o x ty (h.placesOf r)
  exact ⟨o, start, fun d hd => Holds.overlay ends laid takes roomy mix (fits o start d hd)
    (lk.version d hd) (lk.store d hd), lk.store, lk.resolve⟩

end Kernel.StateProof.HeaderLookup
