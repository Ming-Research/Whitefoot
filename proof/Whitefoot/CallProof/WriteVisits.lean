module

public import Whitefoot.SoloOffsets

/-! # Read a writing member's offsets on its own solo prefix [PAR-1] -/

@[expose] public section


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
  simpa only [memberOffset, read, ite_true] using value

/-- Recompute the birth from the parent edge, so a child with the
same member number on another edge cannot supply the initial state. -/
def checkedBirth (c : Started SiteCode) (env : Env) (m : Machine SourcePt)
    (s y : StrandId) (k : MemberKey) : Option (Frame SourcePt × Machine SourcePt) :=
  match m.strand? s, stepBy c env m s with
  | some st, some start =>
    if st.id = s ∧ (y, k) ∈ start.members ∧ (y, k) ∉ m.members ∧ k.taken = true then
      st.frames.head?.map fun f => (f, start)
    else none
  | _, _ => none

theorem checkedBirth_sound {s : StrandId} {k : MemberKey} {f : Frame SourcePt}
    (found : checkedBirth c env m s y k = some (f, birth)) :
    MemberStarts c env m f k.index y birth := by
  unfold checkedBirth at found
  split at found
  · rename_i st start lookup edge
    split at found
    · rename_i ok
      obtain ⟨idEq, mem, fresh, taken⟩ := ok
      obtain ⟨frame, head, eq⟩ := Option.map_eq_some_iff.mp found
      change (frame, start) = (f, birth) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨st, by rw [idEq]; exact lookup, head, by rw [idEq]; exact edge⟩,
        k, mem, fresh, taken, rfl⟩
    · cases found
  · cases found

/-- A single offset read at this statement. Even with the expected
number in the ledger the visit must actually reach the statement. -/
def readVisit (c : Started SiteCode) (env : Env) (y : StrandId) (q : SitePlace)
    (fuel : Nat) (birth : Machine SourcePt) (value : Nat) : Bool :=
  match q.offsets, visitUntil c env y q fuel birth (seenAt y q.fn q.offsets birth []) with
  | [o], some (_, values) => q.localOffset o && o.isRead && values == [some value]
  | _, _ => false

theorem readVisit_value {f : Frame SourcePt} {i value : Nat}
    (born : MemberStarts c env m f i y birth)
    (replay : readVisit c env y q n birth value = true) :
    SiteValue c env m f i q (fun _ => value) := by
  unfold readVisit at replay
  split at replay
  · rename_i o last values offsets steps
    simp only [Bool.and_eq_true, beq_iff_eq] at replay
    obtain ⟨⟨localAt, read⟩, valuesEq⟩ := replay
    apply visitUntil_value born steps
    · intro j x atIndex fixed
      rw [offsets] at atIndex
      have same := List.mem_singleton.mp (List.mem_of_getElem? atIndex)
      subst x
      rw [localAt] at fixed
      contradiction
    · intro j x atIndex _
      rw [offsets] at atIndex
      cases j with
      | zero =>
        have same : o = x := Option.some.inj atIndex
        subst x
        exact ⟨read, by rw [valuesEq]; rfl⟩
      | succ j => simp at atIndex
  · contradiction

#print axioms checkedBirth_sound
#print axioms readVisit_value

/-- The value is witnessed on a solo history. The target, selection
and owner transformation are still those of the original launch. -/
theorem visit_selection {f : Frame SourcePt} {i h : Nat} {v : Valuation}
    {u : FootAccess SitePlace} {sel : Sel} {p : Place}
    (atIndex : ((c.code.launchView f.point).member i).accesses[h]? = some u)
    (key : u.place = some q) (value : SiteValue c env m f i q v)
    (held : q.loc.duringCall.heldAt siteCells v (siteLaunchStore c env m f) f.act
      ((siteReading c env).targets m f) = true)
    (target : q.loc.duringCall.targetHeld siteCells v (siteLaunchStore c env m f) f.act
      ((siteReading c env).targets m f) = true)
    (selected : q.loc.duringCall.select siteCells v (siteLaunchStore c env m f) f.act
      ((siteReading c env).targets m f) = some sel)
    (reach : p ∈ sel.reach) :
    launchDenotes (siteReading c env) m f i q
      (p.renamed (swapOwner f.act (homeIn f.point.inside f.act))) :=
  ⟨⟨u, List.mem_of_getElem? atIndex, key⟩, q.loc, v, rfl, value, ⟨held, target⟩,
    sel, selected, p, reach, rfl⟩

/-- For an exact path the target ledger is not consulted. Outside an
atomic body the launch store has no added state references. Check
the selected slot after the enclosing activation's owner mapping. -/
def readPath (c : Started SiteCode) (m : Machine SourcePt) (f : Frame SourcePt) (q : SitePlace)
    (value : Nat) (dest : Place) : Bool :=
  match q.loc.duringCall with
  | .cover .. => false
  | .path p =>
    !inAtomicBody c.code.base.source f.point &&
    (p.heldAt siteCells (fun _ => value) (launchStore m f) f.act &&
      (concretize siteCells (fun _ => value) (launchStore m f) f.act p).any fun sel =>
        sel.reach.any fun base =>
          base.renamed (swapOwner f.act (homeIn f.point.inside f.act)) == dest)

theorem readPath_selection {f : Frame SourcePt} {i h value : Nat} {dest : Place}
    {u : FootAccess SitePlace}
    (atIndex : ((c.code.launchView f.point).member i).accesses[h]? = some u)
    (key : u.place = some q) (visit : SiteValue c env m f i q (fun _ => value))
    (selected : readPath c m f q value dest = true) :
    launchDenotes (siteReading c env) m f i q dest := by
  unfold readPath at selected
  cases loc : q.loc.duringCall with
  | cover => simp [loc] at selected
  | path p =>
    rw [loc] at selected
    obtain ⟨plain, chosen⟩ := Bool.and_eq_true_iff.mp selected
    have outsideBody : inAtomicBody c.code.base.source f.point = false := by simpa using plain
    have store : siteLaunchStore c env m f = launchStore m f := by
      change siteStore c.code.base.source _ m f = _
      simp [siteStore, outsideBody]
    obtain ⟨held, hit⟩ := Bool.and_eq_true_iff.mp chosen
    cases result : concretize siteCells (fun _ => value) (launchStore m f) f.act p with
    | none => simp [result] at hit
    | some sel =>
      rw [result] at hit
      obtain ⟨base, reach, eq⟩ := List.any_eq_true.mp hit
      rw [← eq_of_beq eq]
      exact visit_selection atIndex key visit (by rw [loc, store]; exact held)
        (by rw [loc]; rfl) (sel := sel) (by rw [loc, store]; exact result) reach

#print axioms readPath_selection
#print axioms visitUntil_value
#print axioms visit_selection

end Kernel.CallProof
