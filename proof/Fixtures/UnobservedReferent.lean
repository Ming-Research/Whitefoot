import Fixtures.StateCounterexamples

/-!
# A referent the state observes nothing of, taken away by the loop

`q` refers to an array of pairs, and `p` to the array's second pair. The function's row
writes `q` and names no part of `p`, and no clause reads `p`, so no call compares the
two arguments [EFF-5]. The loop vacates the second pair through `q`. The states before
and after cover their arrivals, and the header the later one, but the referent of `p`
has a value before and none after. `UnwrittenKept` asked that a referent keep its
presence unless the loop replaces its binding. It asks that now only where the state
observes something of the referent.

The two arrivals meet `UnwrittenKept` where the state observes nothing of `p`
(`unobservedKept`), though they do not meet what it asked before, and they do not where
the state observes the pair. No program is run here.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace UnobservedReferent

open VacatedSlot (arr ty)

def full : Owned := arr [some (pairV 1 2 3), some (pairV 4 5 6)]
def vacated : Owned := arr [some (pairV 1 2 3), none]

/-- The state at entry of a function that observes `q`, and `p` where `both`. -/
def entering (both : Bool) : Cx :=
  let st := stateAtEntry cx (sigOf [("q", T.ref ty, true), ("p", T.ref T.pair, true)])
  { st with known := st.known.map fun (r, d) =>
      (r, if r == "q^" || both then { d with reads := [{ path := [] }] } else d) }

def h : HeaderInfo := { name := "L", writes := [("q^", { path := [] })] }
def next (both : Bool) : Cx :=
  (entering both).applyAll [.lit "left" vacated ty, .write "q^" [] (.value "left") "q1"]

def element : Place := (pl "obj").below [3, 1]
def at_ (w : Owned) : ArrivalAt cx :=
  let refs := [("q", Held.ref (pl "obj")), ("p", .ref element)]
  { store := storeOf (("obj", .owned w) :: refs), entry := storeOf (("obj", .owned full) :: refs),
    history := ([] : List Root), took := fun _ => none
    place := fun r => some (if r == "q^" then pl "obj" else if r == "p^" then element else pl r) }
def v (w : Owned) : SValuation :=
  val (at_ w) [("entry q^", full), ("entry p^", pairV 4 5 6)]
    [("&q", .ref (pl "obj")), ("&p", .ref element), ("L q^", .owned w)]

#guard [false, true].all fun both =>
  (entering both).WellFormed && (next both).WellFormed && h.formedIn (entering both) [next both] &&
    h.keptByNexts (entering both) [next both] && !h.replacesBinding "p^"
#guard (captureContents (at_ full).store (.ref element)).isSome
#guard (captureContents (at_ vacated).store (.ref element)).isNone

-- Where the state observes nothing of `p`, each state covers its arrival.
#guard covers (entering false) (at_ full) (v full) && covers (next false) (at_ vacated) (v vacated)
#guard covers (header cx never (entering false) h) (at_ vacated) (v vacated)
-- Where it observes the pair, no state after the write covers the arrival without it.
#guard covers (entering true) (at_ full) (v full) && contentBad (next true) (at_ vacated) (v vacated)

/-! ## The definition on the two arrivals -/

def before : ArrivalAt cx := at_ full
def after : ArrivalAt cx := at_ vacated

/-- A type of the setting read as one of the probes' types. -/
theorem typed_of {o : Option cx.Ty} {t : T} (e : o.map asT = some t) : o = some t := by
  cases o with
  | none => cases e
  | some y => exact congrArg some (Option.some.inj e)

theorem names (both : Bool) : ∀ r ∈ (entering both).roots, r.1 = "q" ∨ r.1 = "p" ∨ r.1 = "q^" ∨ r.1 = "p^" := by
  cases both <;> decide +kernel
theorem versions (both : Bool) : ∀ r ∈ (entering both).roots, r.2 = entryVerName r.1 := by
  cases both <;> decide +kernel
theorem type_q (both : Bool) : (entering both).tyOf (entryVerName "q^") = some ty :=
  typed_of (by cases both <;> decide +kernel)
theorem type_p (both : Bool) : (entering both).tyOf (entryVerName "p^") = some T.pair :=
  typed_of (by cases both <;> decide +kernel)
theorem formal_q (both : Bool) : ∃ d, (entering both).formal? "q^" = some d :=
  Option.isSome_iff_exists.1 (by cases both <;> decide +kernel)
theorem formal_p (both : Bool) : ∃ d, (entering both).formal? "p^" = some d :=
  Option.isSome_iff_exists.1 (by cases both <;> decide +kernel)

theorem capture_q {both : Bool} {d : FormalReads} (known : (entering both).formal? "q^" = some d) :
    before.capture d = some (.ref (pl "obj")) := by
  have found : ((entering both).formal? "q^").all (fun d => decide (before.capture d = some (.ref (pl "obj")))) = true := by
    cases both <;> decide +kernel
  rw [known] at found
  exact of_decide_eq_true found
theorem capture_p {both : Bool} {d : FormalReads} (known : (entering both).formal? "p^" = some d) :
    before.capture d = some (.ref element) := by
  have found : ((entering both).formal? "p^").all (fun d => decide (before.capture d = some (.ref element))) = true := by
    cases both <;> decide +kernel
  rw [known] at found
  exact of_decide_eq_true found

/-- What a state observes of the content `w` of `p`'s referent. -/
def seen (both : Bool) (d : FormalReads) (w : Option Owned) : List (List ObservedPart) :=
  observedEach (entering both) d (before.inputs d) before.entry T.pair w

theorem unseen {d : FormalReads} (known : (entering false).formal? "p^" = some d) :
    seen false d (some (pairV 4 5 6)) = [] ∧ seen false d none = [] := by
  have found : ((entering false).formal? "p^").all (fun d =>
      decide (seen false d (some (pairV 4 5 6)) = [] ∧ seen false d none = [])) = true := by decide +kernel
  rw [known] at found
  exact of_decide_eq_true found
theorem absent_seen {d : FormalReads} (known : (entering true).formal? "p^" = some d) : seen true d none ≠ [] := by
  have found : ((entering true).formal? "p^").all (fun d => decide (seen true d none ≠ [])) = true := by decide +kernel
  rw [known] at found
  exact of_decide_eq_true found

theorem object_before : captureContents before.store (.ref (pl "obj")) = some full := by decide +kernel
theorem object_after : captureContents after.store (.ref (pl "obj")) = some vacated := by decide +kernel
theorem pair_before : captureContents before.store (.ref element) = some (pairV 4 5 6) := by decide +kernel
theorem pair_after : captureContents after.store (.ref element) = none := by decide +kernel
theorem not_replaced : h.replacesBinding "p^" = false := by decide +kernel

/-- What `UnwrittenKept` asked of the presence of `p`'s referent before is false here,
whatever the state observes. -/
example : ¬ ((captureContents before.store (.ref element)).isSome = (captureContents after.store (.ref element)).isSome ∨
    h.replacesBinding "p^" = true) := by decide +kernel

/-- Where the state observes nothing of `p`, the loop may take its referent away. -/
theorem unobservedKept : UnwrittenKept cx (entering false) h before after := by
  unfold UnwrittenKept
  refine ⟨fun _ _ => rfl, rfl, fun x _ _ _ => rfl, ?_⟩
  rintro ⟨name, ver⟩ mem p at_p
  have named : name = "q" ∨ name = "p" ∨ name = "q^" ∨ name = "p^" := names false _ mem
  have version : ver = entryVerName name := versions false _ mem
  subst version
  dsimp only at at_p ⊢
  rcases named with rfl | rfl | rfl | rfl
  · have none_ : (entering false).formal? "q" = none := Option.isNone_iff_eq_none.1 (by decide +kernel)
    obtain rfl : pl "q" = p :=
      Option.some.inj ((by decide +kernel : before.place "q" = some (pl "q")).symm.trans at_p)
    rw [none_, (by decide +kernel : before.store.get? (pl "q") = some (.ref (pl "obj"))),
      (by decide +kernel : after.store.get? (pl "q") = some (.ref (pl "obj")))]
    exact Or.inl rfl
  · have none_ : (entering false).formal? "p" = none := Option.isNone_iff_eq_none.1 (by decide +kernel)
    obtain rfl : pl "p" = p :=
      Option.some.inj ((by decide +kernel : before.place "p" = some (pl "p")).symm.trans at_p)
    rw [none_, (by decide +kernel : before.store.get? (pl "p") = some (.ref element)),
      (by decide +kernel : after.store.get? (pl "p") = some (.ref element))]
    exact Or.inl rfl
  · obtain ⟨d, known⟩ := formal_q false
    rw [known]
    refine ⟨_, _, capture_q known, type_q false, ?_⟩
    have whole : ({ path := [] } : ChangedPlace) ∈ (h.writes.filter (·.1 == "q^")).map (·.2) := by decide +kernel
    have over : ∀ o o', headerOverlay cx ((entering false).projectionOf "q^").isSome o o' ty
        ((h.writes.filter (·.1 == "q^")).map (·.2)) = o' := fun o o' =>
      StateProof.headerOverlay_of_nil_mem (σ := cx) ((entering false).projectionOf "q^").isSome o o' ty _ whole
    try dsimp only
    rw [object_before, object_after]
    try dsimp only
    refine ⟨.inl rfl, ?_, fun o o' o0 _ _ _ => ?_⟩
    · rw [over]
    · rw [over]
  · obtain ⟨d, known⟩ := formal_p false
    rw [known]
    refine ⟨_, _, capture_p known, type_p false, ?_⟩
    rw [pair_before, pair_after, not_replaced]
    exact ⟨.inr (.inr (unseen known).2), (unseen known).1.trans (unseen known).2.symm, fun _ _ _ _ gone => by cases gone⟩

/-- Where the state observes the pair, the loop may not. -/
theorem observedNotKept : ¬ UnwrittenKept cx (entering true) h before after := by
  intro kept
  unfold UnwrittenKept at kept
  have mem : ("p^", entryVerName "p^") ∈ (entering true).roots := by decide +kernel
  have clause := kept.2.2.2 _ mem element (by decide +kernel)
  obtain ⟨d, known⟩ := formal_p true
  dsimp only at clause
  rw [known] at clause
  obtain ⟨ref, rty, captured, typed, presence, _⟩ := clause
  obtain rfl := Option.some.inj ((capture_p known).symm.trans captured)
  obtain rfl := Option.some.inj ((type_p true).symm.trans typed)
  rw [pair_before, pair_after, not_replaced] at presence
  rcases presence with same | replaced | nothing
  · cases same
  · cases replaced
  · exact absent_seen known nothing

end UnobservedReferent

end StateCounter
