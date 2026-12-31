module

public import Whitefoot.DescribeProof.Returns.Compared

/-! Transfer a call judgment to a freshly installed supplied frame. -/

@[expose] public section

namespace Kernel.SuppliedOrigin
open DescribeProof.EntryRows

/-- The caller's local judgment and observations at the issuing turn.
The state is the one used to judge the call, which need not be the
state recorded at the corresponding sequential program point. What the
machine binds is not listed: `Issue.bound` reads it off the row. The
comparison is the caller's, over the arguments where they were evaluated.
`meets` takes it to the installed frame. -/
structure EntryTransfer (σ : StateSetting) (hist : Array Event → σ.History)
    (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) (sig : EntrySig σ) where
  st : State σ
  caller : ArrivalAt σ
  v : SValuation
  info : CallInfo σ
  params : List (RootEntry σ.toRelSetting)
  args : List (String × Held)
  store : Store
  derives : State σ → Obligation → Bool
  laws : StateLaws σ
  read : EntryFrame.Read σ
  validity : ReadsTrace σ hist
  sound : DerivesSound σ derives
  wf : st.WellFormed = true
  covers : CoversUnder σ st caller v
  folds : StoresFold caller
  apart : st.bindingsApart (st.names.map (·.1)) = true
  formed : info.argumentsFormed st = true
  derived : rejectAt (stateDerivation σ derives) (callArgView st info).1 info.site
    (info.owed (callArgView st info).2) = none
  given : ReturnArgs σ st info v params
  own : f.readAct = f.act
  passed : ∀ e ∈ params, (e.name, e.held) ∈ args
  captures : ∀ e ∈ params, ∀ rty, σ.referent e.ty = some rty →
    ∃ q, captureTyped σ rty (sig.ranges.lookup e.name) store q e.held = true
  kept : ∀ e ∈ params, ∀ q ∈ heldPlaces e.held, caller.store.get? q = store.get? q
  constants : ∀ x ty k, σ.constant x = some (ty, k) → ∃ w,
    caller.store.get? ⟨.constant x, []⟩ = some (.owned w) ∧ m.store.get? ⟨.constant x, []⟩ = some (.owned w)
  source : ∀ e ∈ params, ∀ r rty, info.refs.lookup e.name = some r → σ.referent e.ty = some rty →
    st.readsTarget r = true → SelectedSource σ st v caller.store r e.held rty
  counted : ∀ e ∈ params, e.held.counted
  compared : comparedApart σ sig caller.store params = true

theorem EntryTransfer.meets {σ : StateSetting} {hist : Array Event → σ.History}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {sig : EntrySig σ}
    (t : EntryTransfer σ hist m s f sig) (bound : DescribeProof.EntryRows.Bound m t.store f.act t.args)
    (entered : EntryFrame.Entered sig t.info)
    (plain : ∀ p ∈ sig.params, referentBinding p.1 = none ∧ declaredInBody p.1 = false) :
    EntryMeets σ sig (arrivalRead σ hist referentBinding none s f m) := by
  let a := arrivalRead σ hist referentBinding none s f m
  have place : a.place = placesAt m.store [] f.act referentBinding := by
    change placesAt m.store [] f.readAct referentBinding = _
    rw [t.own]
  have held : ∀ e ∈ t.params, m.store.get? (Place.binding f.act e.name) = some e.held := by
    intro e he
    rw [bound.stored]
    exact bindArgs_lookup t.store f.act t.args bound.distinct (t.passed e he)
  have kept : ∀ e ∈ t.params, ∀ q ∈ heldPlaces e.held, t.store.get? q = m.store.get? q := by
    intro e he q hq
    obtain ⟨_, passes⟩ := EntryFrame.given t.formed t.given
    obtain ⟨_, one⟩ := passes e he
    rcases one.kind with ⟨_, _, eq⟩ | ⟨refers, _⟩
    · rw [eq] at hq
      cases hq
    · obtain ⟨rty, ref_⟩ := Option.isSome_iff_exists.1 refers
      obtain ⟨_, cap⟩ := t.captures e he rty ref_
      obtain ⟨_, there⟩ := EntryFrame.captured_present cap q hq
      exact bound.kept there
  have arrived : EntryFrame.Arrived t.params sig a := by
    refine ⟨rfl, ?_, ?_⟩
    · intro e he
      obtain ⟨_, listed⟩ := entered.listed t.given he
      refine ⟨Place.binding f.act e.name, ?_, held e he, ?_⟩
      · rw [place]
        exact parameter_place (plain _ listed).1
      · intro refers
        obtain ⟨rty, ref_⟩ := Option.isSome_iff_exists.1 refers
        obtain ⟨_, cap⟩ := t.captures e he rty ref_
        have targets : ∃ ts, e.held.targets = some ts := by
          cases eq : e.held with
          | owned => rw [eq] at cap; cases cap
          | ref p _ => exact ⟨[p], rfl⟩
          | range _ es _ => exact ⟨es, rfl⟩
        obtain ⟨ts, selected⟩ := targets
        exact (t.validity m.trace _).1.trans (bound.valid _ _ ts (t.passed e he) selected)
    · intro e he rty ref_
      obtain ⟨_, listed⟩ := entered.listed t.given he
      obtain ⟨q, cap⟩ := t.captures e he rty ref_
      have now := EntryFrame.captured_agree (kept e he) cap
      refine ⟨q, ?_, now⟩
      rw [place, referent_place (plain _ listed).2]
      exact captured_referred (held e he) now
  have constants : ∀ x ty k, σ.constant x = some (ty, k) →
      t.caller.store.get? ⟨.constant x, []⟩ = m.store.get? ⟨.constant x, []⟩ := by
    intro x ty k hk
    obtain ⟨_, before, after⟩ := t.constants x ty k hk
    exact before.trans after.symm
  have compared : comparedApart σ sig a.entry (entryFrame σ sig a).roots = true := by
    have here := t.compared
    unfold comparedApart at here ⊢
    rw [DescribeProof.Returns.comparison_same sig
      (fun e he q hq => (t.kept e he q hq).trans (kept e he q hq)) constants] at here
    rw [DescribeProof.Returns.entry_roots entered t.given arrived,
      DescribeProof.Returns.comparison_rebind]
    exact here
  refine ⟨EntryFrame.parameters_given t.formed t.given entered arrived, compared,
    EntryFrame.clauses_split entered.formed (EntryFrame.arrival_clauses t.laws t.read t.sound
      t.wf t.covers t.folds ?_ t.apart t.formed entered t.derived t.given arrived
      (fun e he q hq => (t.kept e he q hq).trans (kept e he q hq)) constants t.source t.counted)⟩
  · intro x hx
    obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨_, there, _⟩ := t.constants x ty k hk
    rw [there]
    rfl

end Kernel.SuppliedOrigin
