import Fixtures.StateCounterexamples
import Whitefoot.StateProof.CarriedOwed

/-!
# What a call and an exit derive for the type invariants

`callDerivedGivesInvariants` and `exitDerivedGivesInvariants` at one function
`f(p: Array<u64>) -> out: Array<u64>` that hands its parameter back, in a
setting whose array type carries `2 <= w.len`. The call theorem is applied to
a caller's frame with every premise proved. The exit theorem is applied at the
exit's state with the setting's laws and the derivation's soundness as
premises; the probes decide the rest there. The controls hold an array of one
element: both obligations are then false, so no sound derivation derives them,
while the frames and the coverage are as before.
-/

namespace CarriedOwedProbe

open Kernel RelProbe StateProbe StateCounter StateCounter.ReturnReads

def σ : StateSetting := RangeInvariantAtReturn.settingOf RangeInvariantAtReturn.extent

def arr : T := T.arr u64

def sig : EntrySig σ :=
  { fn := "f", params := [("p", arr, false)], ctx := { params := [("p", arr)] },
    contract := { params := ["p"], result := "out", requires := [], ensures := [] } }

def arrival (xs : List Int) : ArrivalAt σ :=
  { store := storeOf [("p", .owned (arrV xs))], entry := storeOf [("p", .owned (arrV xs))],
    history := ([] : List Root), place := fun r => some (pl r), took := fun _ => none }

/-! ## At a call -/

def caller (xs : List Int) : RelFrame σ.toRelSetting :=
  { entry := {}, now := (arrival xs).store, history := ([] : List Root),
    roots := [{ name := "x", root := rootOf "x", held := .owned (arrV xs), ty := arr }] }

/-- A derivation that knows one frame and decides a clause in it. -/
def decides : Derivation σ.toRelSetting :=
  { State := RelFrame σ.toRelSetting,
    derives := fun f o => match o with
      | .holds _ _ s _ => decideStated σ.toRelSetting f s
      | _ => false,
    models := fun f g => g = f }

theorem decides_sound : DerivationSound σ.toRelSetting decides := by
  intro st o f h hm
  have hm' : f = st := hm
  subst hm'
  cases o with
  | holds k i s c => exact decideStated_holds h
  | _ => exact absurd h (by simp [decides])

def owed : List Obligation := invariantsOwedAtCall σ sig [.name "x"]

#guard owed.length == 1 && sig.formed
#guard owed.all (decides.derives (caller [3, 7]))
#guard !owed.any (decides.derives (caller [3]))

theorem args_bind (xs : List Int) :
    ArgsBind σ.toRelSetting (caller xs) (entryFrame σ sig (arrival xs)) sig.contract.params [.name "x"] := by
  have hroots : (entryFrame σ sig (arrival xs)).roots =
      [{ name := "p", root := rootOf "p", held := .owned (arrV xs), ty := arr }] := rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x = "p"
    · subst h
      exact List.mem_singleton.2 rfl
    · have hne : ("p" == x) = false := beq_eq_false_iff_ne.2 (Ne.symm h)
      simp [RelFrame.lookup, hroots, hne] at hx
  · intro x hx
    have hp : x ≠ "p" := by
      rintro rfl
      exact absurd hx (by decide)
    have hq : x ≠ "x" := by
      rintro rfl
      exact absurd hx (by decide)
    have hne : ("p" == x) = false := beq_eq_false_iff_ne.2 (Ne.symm hp)
    have hne' : ("x" == x) = false := beq_eq_false_iff_ne.2 (Ne.symm hq)
    exact ⟨by simp [RelFrame.lookup, hroots, hne], by simp [RelFrame.lookup, caller, hne']⟩
  · intro x u hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hx)
    exact ⟨rfl, _, rfl, rfl, Or.inl ⟨arrV xs, rfl, rfl⟩⟩

theorem ints_have_no_measure : σ.toRelSetting.IntsHaveNoMeasure := by
  intro ty m b s z
  show tMeasure ty m (.int b s z) = none
  unfold tMeasure
  split <;> first | rfl | (rename_i h; cases h) | simp [Owned.at?]

/-- The invariant holds at the callee's entry: the caller derived it. -/
theorem entered : InvariantsAtEntry σ sig (arrival [3, 7]) :=
  callDerivedGivesInvariants σ decides (caller [3, 7]) sig [.name "x"] (caller [3, 7]) (arrival [3, 7])
    ints_have_no_measure rfl decides_sound (fun o ho => by
      have hall : owed.all (decides.derives (caller [3, 7])) = true := rfl
      exact List.all_eq_true.1 hall o ho) rfl (args_bind [3, 7])

/-! ## At an exit -/

def info : CallInfo σ :=
  { callee := "f", values := [("p", "x")],
    ctx := { params := [("p", arr)], results := [("out", arr)] },
    contract := sig.contract, result := "answer", resultTy := arr, site := "f" }

/-- The state at the exit, whose returned value `got` is the parameter's. -/
def st : State σ := (stateAtEntry σ sig).applyAll [.read "got" "p" []]

def r : String := "got"

def params (xs : List Int) : List (RootEntry σ.toRelSetting) :=
  [{ name := "p", root := rootOf "p", held := .owned (arrV xs), ty := arr }]

def result (xs : List Int) : RootEntry σ.toRelSetting :=
  { name := "out", root := rootOf "out", held := .owned (arrV xs), ty := arr }

def returned (xs : List Int) : RelFrame σ.toRelSetting :=
  let a := arrival xs
  returnFrame σ (params xs) (result xs) a.entry a.store a.history

def v (xs : List Int) : SValuation :=
  { base := fun x => if x == entryVerName "p" then some (arrV xs) else none, own := fun _ => none,
    took := (arrival xs).took, place := (arrival xs).place }

def owedOut : List Obligation := invariantsOwedAtExit info

def holdsIn (f : RelFrame σ.toRelSetting) : Obligation → Bool
  | .holds _ _ s _ => decideStated σ.toRelSetting f s
  | _ => false

#guard owedOut.length == 1 && st.WellFormed && st.readsVal r
#guard owedOut.all (exitReads σ sig.contract (returned [3, 7]))
#guard (checkCovers σ st (arrival [3, 7]) (v [3, 7]) (fun _ => "")).problems.isEmpty
#guard owedOut.all (holdsIn (returned [3, 7]))
-- With one element the returned array breaks the invariant.
#guard owedOut.all (exitReads σ sig.contract (returned [3])) && !owedOut.any (holdsIn (returned [3]))

example (derives : State σ → Obligation → Bool) (laws : StateLaws σ) (sound : DerivesSound σ derives)
    (formed : st.WellFormed = true) (reads : st.readsVal r = true)
    (derived : ∀ o ∈ owedOut, derives (exitState sig st r o) o = true)
    (frame : ∀ o ∈ owedOut, exitReads σ sig.contract (returned [3, 7]) o = true)
    (sources : ∀ o ∈ owedOut, ExitSources σ sig st r (v [3, 7]) (returned [3, 7]) o)
    (folds : StoresFold (arrival [3, 7]))
    (covered : CoversUnder σ st (arrival [3, 7]) (v [3, 7]))
    (kept : EntryKept σ sig st (arrival [3, 7]) (v [3, 7]))
    (exit : ExitReturnFrame σ sig st r (arrival [3, 7]) (v [3, 7]) (params [3, 7]) (result [3, 7])) :
    InvariantsAtReturn σ info (returned [3, 7]) :=
  exitDerivedGivesInvariants σ derives sig info st r (arrival [3, 7]) (v [3, 7]) (params [3, 7])
    (result [3, 7]) sound laws formed reads rfl (by decide) derived frame sources folds covered kept exit

end CarriedOwedProbe
