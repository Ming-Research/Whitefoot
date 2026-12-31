module

public import Whitefoot.DescribeProof.EntryFrame
public import Whitefoot.StateProof.StoresAlike

/-!
# A callee's first arrival has what its entry's clauses read (part L8, #1992)

A callee's first arrival reads each parameter in its own activation: the place
holds the argument, a reference there is valid, and the root of its referent
is the place it leads to (`Arrived`). So the arrival gives each parameter what
the entry's signature says of it (`parameters_given`).

The caller's judgment is of the store its arguments were evaluated in. The
arrival's store may differ from that one, since the caller's row ran and the
arguments were bound, but the two hold one content under each reference passed
and at each named constant. So a clause that holds in the frame read in the
caller's store holds in the entry frame (`arrival_clauses`).
-/

@[expose] public section


namespace Kernel

namespace EntryFrame

open StateProof ClauseReads

variable {σ : StateSetting}

/-! ## Contents under a reference -/

theorem ownedAt_same {s1 s2 : Store} {q : Place} (same : s1.get? q = s2.get? q) : ownedAt s1 q = ownedAt s2 q := by
  unfold ownedAt
  rw [same]

/-- A capture is typed alike in two stores that hold one content at each place
it refers to. -/
theorem captured_agree {s1 s2 : Store} {h : Held} (same : ∀ q ∈ heldPlaces h, s1.get? q = s2.get? q) {rty : σ.Ty}
    {mode : Option RangeMode} {q : Place} (captured : captureTyped σ rty mode s1 q h = true) :
    captureTyped σ rty mode s2 q h = true := by
  cases h with
  | owned => cases captured
  | ref p ks =>
    simp only [captureTyped, Bool.and_eq_true] at captured ⊢
    obtain ⟨⟨plain, at_⟩, held⟩ := captured
    refine ⟨⟨plain, at_⟩, ?_⟩
    rw [beq_iff_eq.1 at_] at held ⊢
    rw [← ownedAt_same (same p (List.mem_singleton.2 rfl))]
    exact held
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at captured ⊢
    obtain ⟨shape, el, element, each⟩ := captured
    refine ⟨shape, el, element, fun p hp => ⟨(each p hp).1, ?_⟩⟩
    rw [← ownedAt_same (same p hp)]
    exact (each p hp).2

/-- Each place a typed capture refers to holds a value. -/
theorem captured_present {s : Store} {h : Held} {rty : σ.Ty} {mode : Option RangeMode} {q : Place}
    (captured : captureTyped σ rty mode s q h = true) : ∀ p ∈ heldPlaces h, ∃ w, s.get? p = some (.owned w) := by
  intro p hp
  cases h with
  | owned => cases captured
  | ref p' ks =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at captured
    obtain ⟨⟨-, at_⟩, w, held, -⟩ := captured
    rw [beq_iff_eq.1 at_] at held
    cases List.mem_singleton.1 hp
    exact ⟨w, ownedAt_get held⟩
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at captured
    obtain ⟨-, el, -, each⟩ := captured
    obtain ⟨-, w, held, -⟩ := each p hp
    exact ⟨w, ownedAt_get held⟩

/-! ## The arrival -/

/-- The first arrival of an activation of the function `sig` signs, where
`params` is what its caller passed for each parameter: the parameter's place
holds it, and a reference is valid there and leads to the place of its
referent's root. -/
structure Arrived (params : List (RootEntry σ.toRelSetting)) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop where
  same : a.entry = a.store
  placed : ∀ e ∈ params, ∃ p, a.place e.name = some p ∧ a.store.get? p = some e.held ∧
    ((σ.referent e.ty).isSome = true → σ.refValid a.history p.root = true)
  referents : ∀ e ∈ params, ∀ rty, σ.referent e.ty = some rty → ∃ q, a.place (referentName e.name) = some q ∧
    captureTyped σ rty (sig.ranges.lookup e.name) a.store q e.held = true

section Arrival

variable {st : State σ} {info : CallInfo σ} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}
  {sig : EntrySig σ} {a : ArrivalAt σ}

/-- A parameter of the entry is passed one argument, of its type. -/
theorem Entered.passed (entered : Entered sig info) (args : ReturnArgs σ st info v params) {x : String} {ty : σ.Ty}
    {isRef : Bool} (mem : (x, ty, isRef) ∈ sig.params) : ∃ e ∈ params, e.name = x ∧ e.ty = ty := by
  have listed : (x, ty) ∈ params.map (fun e => (e.name, e.ty)) := by
    rw [args.1, ← entered.params]
    exact List.mem_map.2 ⟨_, mem, rfl⟩
  obtain ⟨e, he, same⟩ := List.mem_map.1 listed
  simp only [Prod.mk.injEq] at same
  exact ⟨e, he, same⟩

/-- An argument is passed for a parameter of the entry, of its type. -/
theorem Entered.listed (entered : Entered sig info) (args : ReturnArgs σ st info v params)
    {e : RootEntry σ.toRelSetting} (he : e ∈ params) : ∃ isRef, (e.name, e.ty, isRef) ∈ sig.params := by
  have listed : (e.name, e.ty) ∈ sig.params.map (fun p => (p.1, p.2.1)) := by
    rw [entered.params, ← args.1]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  obtain ⟨⟨x, ty, r⟩, mem, same⟩ := List.mem_map.1 listed
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨r, mem⟩

/-- The arrival gives each parameter what the signature says of it. -/
theorem parameters_given (formed : info.argumentsFormed st = true) (args : ReturnArgs σ st info v params)
    (entered : Entered sig info) (arrived : Arrived params sig a) : ParametersGiven σ sig a := by
  intro x ty isRef mem
  have refers : (σ.referent ty).isSome = isRef := ((params_apart entered.formed).2.2 _ mem).2
  obtain ⟨e, he, rfl, rfl⟩ := entered.passed args mem
  obtain ⟨p, at_, held, valid⟩ := arrived.placed e he
  obtain ⟨-, passes⟩ := given formed args
  obtain ⟨y, g⟩ := passes e he
  refine ⟨p, e.held, at_, held, g.typed, fun plain => ?_, fun ref => ?_⟩
  · rcases g.kind with ⟨-, owned⟩ | ⟨refers', -⟩
    · exact owned
    · rw [refers', plain] at refers
      cases refers
  · rw [ref] at refers
    obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.1 refers
    obtain ⟨q, at', captured⟩ := arrived.referents e he rty referent
    exact ⟨valid refers, q, rty, at', referent, by rw [arrived.same]; exact captured⟩

/-- Each clause of the entry holds in the arrival's frame, where the caller's
judgment derives what the call owes, and the arrival's store holds what the
caller's store does under each reference passed and at each named constant. -/
theorem arrival_clauses (laws : StateLaws σ) (read : Read σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) (hw : st.WellFormed = true) {a1 : ArrivalAt σ} (hc : CoversUnder σ st a1 v)
    (folds : StoresFold a1)
    (stand : ∀ x, (σ.constant x).isSome = true → (a1.store.get? ⟨.constant x, []⟩).isSome = true)
    (apart : st.bindingsApart (st.names.map (·.1)) = true) (formed : info.argumentsFormed st = true)
    (entered : Entered sig info)
    (derived : rejectAt (stateDerivation σ derives) (callArgView st info).1 info.site
      (info.owed (callArgView st info).2) = none)
    (args : ReturnArgs σ st info v params) (arrived : Arrived params sig a)
    (kept : ∀ e ∈ params, ∀ q ∈ heldPlaces e.held, a1.store.get? q = a.store.get? q)
    (constants : ∀ x ty k, σ.constant x = some (ty, k) →
      a1.store.get? ⟨.constant x, []⟩ = a.store.get? ⟨.constant x, []⟩)
    (source : ∀ e ∈ params, ∀ r rty, info.refs.lookup e.name = some r → σ.referent e.ty = some rty →
      st.readsTarget r = true → SelectedSource σ st v a1.store r e.held rty)
    (counted : ∀ e ∈ params, e.held.counted) :
    ∀ s ∈ entryClauses σ sig, Holds σ.toRelSetting (entryFrame σ sig a) s := by
  intro s hs
  have frame : StoresAlike.within (entryFrame σ sig a) a.store = entryFrame σ sig a := by
    unfold StoresAlike.within entryFrame
    rw [arrived.same]
  have looks : ∀ e ∈ params, ∃ root, (entryFrame σ sig a).lookup e.name = some { e with root } ∧
      ((σ.referent e.ty).isSome = true → σ.refValid a.history root = true) := by
    intro e he
    obtain ⟨p, at_, held, valid⟩ := arrived.placed e he
    obtain ⟨r, mem⟩ := entered.listed args he
    exact ⟨p.root, entryFrame_lookup entered.formed mem at_ held, valid⟩
  have handed : Handed st info v a1 params (StoresAlike.within (entryFrame σ sig a) a1.store) := {
    args
    bound := rfl
    now := rfl
    entry := rfl
    only := fun x hx => by
      obtain ⟨b, look⟩ := Option.isSome_iff_exists.1 hx
      have look : (entryFrame σ sig a).lookup x = some b := look
      obtain ⟨⟨y, ty, r⟩, hq, named, -⟩ := entryFrame_name (List.mem_of_find?_eq_some look)
      have own : (b.name == x) = true := by
        unfold RelFrame.lookup at look
        exact List.find?_some (p := fun r : RootEntry σ.toRelSetting => r.name == x) look
      obtain ⟨e, he, same, -⟩ := entered.passed args hq
      exact List.mem_map.2 ⟨e, he, same.trans (named.symm.trans (beq_iff_eq.1 own))⟩
    looks
    source
    captured := fun e he rty referent => by
      obtain ⟨q, -, captured⟩ := arrived.referents e he rty referent
      exact ⟨_, q, captured_agree (fun p hp => (kept e he p hp).symm) captured⟩
    counted }
  have agree : StoresAlike.Agree (entryFrame σ sig a) a1.store a.store := by
    refine ⟨fun b hb => ?_, constants⟩
    obtain ⟨⟨y, ty, r⟩, hq, -, p, at_, held, -⟩ := entryFrame_name hb
    obtain ⟨e, he, rfl, -⟩ := entered.passed args hq
    obtain ⟨p', at', held', -⟩ := arrived.placed e he
    cases at_.symm.trans at'
    have one : e.held = b.held := Option.some.inj (held'.symm.trans held)
    rw [← one]
    exact kept e he
  have holds := StoresAlike.holds_agree agree s
    (handed_holds laws read sound hw hc folds stand apart formed entered derived handed s hs)
  rwa [frame] at holds

/-- The clauses of an entry are its requirements and the type invariants its
parameters carry. -/
theorem clauses_split (formed : sig.formed = true)
    (holds : ∀ s ∈ entryClauses σ sig, Holds σ.toRelSetting (entryFrame σ sig a) s) :
    (∀ s ∈ sig.contract.requires, Holds σ.toRelSetting (entryFrame σ sig a) s) ∧ InvariantsAtEntry σ sig a := by
  refine ⟨fun s hs => holds s (List.mem_append_left _ hs), fun x c mem ty isRef param => ?_⟩
  have nodup : (sig.params.map (·.1)).Nodup := List.pairwise_map.2 (params_apart formed).1
  have one : Holds σ.toRelSetting (entryFrame σ sig a) ((σ.carriedClause c).2.substMany
      [((σ.carriedClause c).1,
        if sig.params.any fun (y, _, r) => y == x && r then Term.deref (.name x) else .name x)]) := by
    refine holds _ (List.mem_append_right _ ?_)
    unfold entryInvariants
    exact List.mem_map.2 ⟨(x, c, .requirement), List.mem_filter.2 ⟨mem, rfl⟩, rfl⟩
  rwa [any_ref_eq sig.params x ty isRef nodup param _ (fun _ _ _ => rfl)] at one

end Arrival

end EntryFrame

end Kernel
