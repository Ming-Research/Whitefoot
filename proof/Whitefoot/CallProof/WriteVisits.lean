import Whitefoot.SoloOffsets

/-! # Read a writing member's offsets on its own solo prefix [PAR-1] -/

namespace Kernel.CallProof

/-- A positive observation needs no executable initial ledger. The proof
below advances any initial ledger over precisely the same steps. -/
def visitUntil (c : Started SiteCode) (env : Env) (y : StrandId) (q : SitePlace) :
    Nat → Machine SourcePt → List (Option Nat) → Option (Machine SourcePt × List (Option Nat))
  | 0, m, seen => if standsAt y q.fn q.here m then some (m, seen) else none
  | n + 1, m, seen =>
    if standsAt y q.fn q.here m then some (m, seen)
    else do
      let u ← stepBy c env.solo m y
      visitUntil c env y q n u (seenAt y q.fn q.offsets u seen)

variable {c : Started SiteCode} {env : Env} {y : StrandId} {q : SitePlace}
  {birth m last : Machine SourcePt} {n : Nat} {seen final : List (Option Nat)}

theorem visitUntil_sound {initial L : Ledger}
    (path : OffsetsSeen c env y q.fn q.offsets birth initial m seen L)
    (steps : visitUntil c env y q n m seen = some (last, final)) :
    standsAt y q.fn q.here last = true ∧
      ∃ result, OffsetsSeen c env y q.fn q.offsets birth initial last final result := by
  induction n generalizing m seen L with
  | zero =>
    rw [visitUntil] at steps
    split at steps
    · rename_i here
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj steps)
      exact ⟨here, L, path⟩
    · cases steps
  | succ n ih =>
    rw [visitUntil] at steps
    split at steps
    · rename_i here
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj steps)
      exact ⟨here, L, path⟩
    · cases edge : stepBy c env.solo m y with
      | none => simp [edge] at steps
      | some u =>
        rw [edge] at steps
        exact ih (.step path edge) steps

/-- A local statement offset is read from this prefix. An unrelated
child cannot supply the birth or a value missing from the prefix. -/
theorem visitUntil_value {f : Frame SourcePt} {i : Nat} {v : Valuation}
    (born : MemberStarts c env m f i y birth)
    (steps : visitUntil c env y q n birth (seenAt y q.fn q.offsets birth []) = some (last, final))
    (fixed : ∀ j o, q.offsets[j]? = some o → q.localOffset o = false →
      launchOffset (launchLedger c env m f) f.act o = some (v (.at j)))
    (reads : ∀ j o, q.offsets[j]? = some o → q.localOffset o = true →
      o.isRead = true ∧ final[j]?.join = some (v (.at j))) :
    SiteValue c env m f i q v := by
  let initial := (ledgerAt c env m).step c.code.base.params c.code.base.source m (.strand f.act.1) birth
  obtain ⟨here, result, path⟩ := visitUntil_sound (birth := birth) (initial := initial) .start steps
  refine ⟨fixed, y, birth, last, final, born, result, path, here, ?_⟩
  intro j o atIndex localRead
  obtain ⟨read, value⟩ := reads j o atIndex localRead
  simpa only [memberOffset, read, if_true] using value

/-- The value is witnessed on a solo history. The target, selection
and owner transformation are still those of the original launch. -/
theorem visit_selection {f : Frame SourcePt} {i h : Nat} {v : Valuation}
    {u : FootAccess SitePlace} {sel : Sel} {p : Place}
    (atIndex : ((c.code.launchView f.point).member i).accesses[h]? = some u)
    (key : u.place = some q) (value : SiteValue c env m f i q v)
    (held : q.loc.duringCall.heldAt siteCells v (launchStore m f) f.act
      ((siteReading c env).targets m f) = true)
    (target : q.loc.duringCall.targetHeld siteCells v (launchStore m f) f.act
      ((siteReading c env).targets m f) = true)
    (selected : q.loc.duringCall.select siteCells v (launchStore m f) f.act
      ((siteReading c env).targets m f) = some sel)
    (reach : p ∈ sel.reach) :
    launchDenotes (siteReading c env) m f i q
      (p.renamed (swapOwner f.act (homeIn f.point.inside f.act))) :=
  ⟨⟨u, List.mem_of_getElem? atIndex, key⟩, q.loc, v, rfl, value, ⟨held, target⟩,
    sel, selected, p, reach, rfl⟩

#print axioms visitUntil_value
#print axioms visit_selection

end Kernel.CallProof
