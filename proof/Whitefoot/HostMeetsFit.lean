module

public import Whitefoot.ChapterSetting
public import Whitefoot.Safety

/-!
# What the host gives fits its type

`HostMeets` says that each value the host writes through a call's arguments,
each outcome of a host call and each other input is of its declared type as the
chapters' setting judges it (`typedHeld`). That judgment of an owned type is
`fitsTy` over part L3's cells (`ChapterInput.typed`), so each is a value
chapter 7 admits at the type, its words, flags, tags and boundaries included.
Chapter 7's premise `HostValuesFit` reads the types from the called body; that
they are the declared ones is the construct table's (#1225).
-/

@[expose] public section


namespace Kernel

variable {I : ChapterInput}

theorem fits_of_typedHeld {w : Owned} {t : Ty} (h : typedHeld I.chapterSetting (.owned w) (.owned t) = true) :
    fitsTy I.cells t w = true :=
  (Bool.and_eq_true_iff.1 h).2

namespace HostMeets

variable {C P : Type} [Code C P] {permits : HostPermits} {hist : Array Event → I.chapterSetting.History}
  {declaration : String → Option (EntrySig I.chapterSetting × MT × List MT)}
  {arguments : P → ActId → Store → List (RootEntry I.chapterSetting.toRelSetting)} {inputTy : P → Option MT}
  {c : C} {env : Env} {start : Machine P}

/-- The outcome of a host call and the values it writes fit their types, each
written value that of the place it goes to. -/
theorem outcomes_fit (h : HostMeets permits I.chapterSetting hist declaration arguments inputTy c env start)
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {fn : HostFn}
    {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : P}
    {sig : EntrySig I.chapterSetting} {ty : MT} {written : List MT} (at_ : RunningFrom c env start m s st f)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store evs (.host fn args waits dest writes next))
    (declared : declaration fn = some (sig, ty, written)) :
    let call := (m.counts f.origin).hostCalls
    (∀ targets, hostTargets? I.chapterSetting (arguments f.point f.act store)
        ((I.chapterSetting.rowWrites sig.fn).map (·.1)) = some targets →
      ∀ x ∈ targets.zip (env.inputs.hostWrites f.origin call), ∀ t, x.1.2 = .owned t →
        ∃ w, x.2 = .owned w ∧ fitsTy I.cells t w = true) ∧
      ∀ t, ty = .owned t → ∃ w, env.inputs.hostOutcome f.origin call = .owned w ∧ fitsTy I.cells t w = true := by
  obtain ⟨given, ⟨w, eq⟩, typed, _⟩ :=
    h.outcomes m s st f store evs fn args waits dest writes next sig ty written at_ row declared
  refine ⟨fun targets selected x hx t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨⟨q, t'⟩, v⟩ := x
    obtain rfl : t' = .owned t := ht
    have typed := List.all_eq_true.1 (given targets selected) _ hx
    cases v with
    | owned w => exact ⟨w, rfl, fits_of_typedHeld typed⟩
    | ref | range => cases typed
  · rw [eq, ht] at typed
    exact ⟨w, eq, fits_of_typedHeld typed⟩

/-- Each other input fits the type the row that receives it declares. -/
theorem inputs_fit (h : HostMeets permits I.chapterSetting hist declaration arguments inputTy c env start)
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {dest : Place}
    {next : P} {t : Ty} (at_ : RunningFrom c env start m s st f)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.input dest next))
    (declared : inputTy f.point = some (.owned t)) :
    ∃ w, env.inputs.inputValue f.origin (m.counts f.origin).inputs = .owned w ∧ fitsTy I.cells t w = true := by
  obtain ⟨⟨w, eq⟩, typed⟩ := h.inputs m s st f store evs dest next (.owned t) at_ row declared
  rw [eq] at typed
  exact ⟨w, eq, fits_of_typedHeld typed⟩

end HostMeets
end Kernel
