module

public import Whitefoot.DescribeProof.HostPassed

/-! # Recovering typed host writes from a partial reading

A moved value may no longer be readable. Only the lookups of written
parameters matter for the types attached to the control's places. -/

@[expose] public section

namespace Kernel.MemberEntry

variable {σ : StateSetting} {sig : EntrySig σ}

/-- The first match for each written name agrees with the signature.
Existence is checked independently by target selection. -/
def WriteLookups (sig : EntrySig σ) (params : List (RootEntry σ.toRelSetting))
    (names : List String) : Prop :=
  ∀ x ∈ names, ∀ e, params.find? (·.name == x) = some e →
    sig.params.find? (·.1 == x) = some (e.name, e.ty, e.held.targets.isSome) ∧
    e.held.base.isSome = (sig.ranges.lookup x).isSome

theorem passedLookups {args writes params targets}
    (passed : HostPassed σ sig args writes params targets) (names : List String) :
    WriteLookups sig params names := by
  intro x _ e found
  constructor
  · rw [← passed.1, List.find?_map]
    exact congrArg (Option.map fun a : RootEntry σ.toRelSetting =>
      (a.name, a.ty, a.held.targets.isSome)) found
  · have name : e.name = x := by simpa using List.find?_some found
    exact (passed.2.1 e (List.mem_of_find?_eq_some found)).trans (by rw [name])

private def writeType (σ : StateSetting) (sig : EntrySig σ) (x : String) : Option σ.Ty := do
  let p ← sig.params.find? (·.1 == x)
  let rt ← σ.referent p.2.1
  if (sig.ranges.lookup x).isSome then σ.element rt else some rt

private theorem firstGroup {params x xs ts}
    (lookup : WriteLookups sig params (x :: xs))
    (made : hostTargets? σ params (x :: xs) = some ts) :
    ∃ (ty : σ.Ty) (ps : List Place) (rest : List (Place × σ.Ty)), writeType σ sig x = some ty ∧
      ts = ps.map (·, ty) ++ rest ∧ hostTargets? σ params xs = some rest ∧
      ((sig.ranges.lookup x).isSome = false → ∃ p, ps = [p]) := by
  unfold hostTargets? at made
  obtain ⟨gs, groups, eq⟩ := Option.bind_eq_some_iff.mp made
  cases eq
  rw [List.mapM_cons] at groups
  obtain ⟨front, first, tail⟩ := Option.bind_eq_some_iff.mp groups
  obtain ⟨rest, more, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  obtain ⟨e, found, next⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨rt, refer, held⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨pos, flag⟩ := lookup x List.mem_cons_self e found
  have back : hostTargets? σ params xs = some rest.flatten := by
    unfold hostTargets?
    rw [more]
    rfl
  cases h : e.held with
  | owned => rw [h] at held; cases held
  | ref p _ =>
    rw [h] at held flag
    cases held
    change false = _ at flag
    exact ⟨rt, [p], _, by simp [writeType, pos, refer, ← flag], rfl, back, fun _ => ⟨p,rfl⟩⟩
  | range _ ps _ =>
    rw [h] at held flag
    obtain ⟨ty, element, eq⟩ := Option.bind_eq_some_iff.mp held
    cases eq
    change true = _ at flag
    exact ⟨ty, ps, _, by simp [writeType, pos, refer, ← flag, element], rfl, back,
      fun no => by rw [no] at flag; cases flag⟩

/-- Before an optional final range each write accounts for one address.
The remaining addresses all have the last write's type. The owned values
may differ between the two readings. -/
theorem sameWriteTargets {params params' xs as bs}
    (left : WriteLookups sig params xs) (right : WriteLookups sig params' xs)
    (order : xs.Pairwise (fun x _ => (sig.ranges.lookup x).isSome = false))
    (ha : hostTargets? σ params xs = some as) (hb : hostTargets? σ params' xs = some bs)
    (same : as.map Prod.fst = bs.map Prod.fst) : as = bs := by
  induction xs generalizing as bs with
  | nil =>
    have ea : [] = as := Option.some.inj ha
    have eb : [] = bs := Option.some.inj hb
    exact ea.symm.trans eb
  | cons x xs ih =>
    obtain ⟨a, ps, us, ta, rfl, ua, one⟩ := firstGroup left ha
    obtain ⟨b, qs, vs, tb, rfl, vb, two⟩ := firstGroup right hb
    obtain rfl := Option.some.inj (ta.symm.trans tb)
    cases xs with
    | nil =>
      have eu : [] = us := Option.some.inj ua
      have ev : [] = vs := Option.some.inj vb
      subst us
      subst vs
      simp [List.map_map, Function.comp_def] at same
      rw [same]
    | cons y ys =>
      obtain ⟨first, later⟩ := List.pairwise_cons.mp order
      have plain := first y List.mem_cons_self
      obtain ⟨p,rfl⟩ := one plain
      obtain ⟨q,rfl⟩ := two plain
      change p :: us.map Prod.fst = q :: vs.map Prod.fst at same
      obtain ⟨rfl, rest⟩ := List.cons.inj same
      rw [ih (fun z hz => left z (List.mem_cons_of_mem _ hz))
        (fun z hz => right z (List.mem_cons_of_mem _ hz)) later ua vb rest]

/-- The write half of HostArgumentsAgree once the row's selected places
have been recovered. In particular the reading need not supply HostValuesAgree. -/
theorem recoveredTargets {args writes params targets read}
    (passed : HostPassed σ sig args writes params targets)
    (lookup : WriteLookups sig read ((σ.rowWrites sig.fn).map Prod.fst))
    (each : ∀ w ∈ σ.rowWrites sig.fn, DescribeProof.HostCalls.Writable (σ := σ) read w.1)
    (places : (σ.rowWrites sig.fn).flatMap (fun w => selectedBy read w.1) = writes)
    (shape : ((σ.rowWrites sig.fn).map Prod.fst).Pairwise fun x _ =>
      (sig.ranges.lookup x).isSome = false) :
    hostTargets? σ read ((σ.rowWrites sig.fn).map Prod.fst) = some targets := by
  obtain ⟨ts, found, eq⟩ := DescribeProof.HostCalls.targets_selected (σ := σ) (σ.rowWrites sig.fn) each
  have same := sameWriteTargets lookup (passedLookups passed _) shape found passed.2.2.2.1
    (eq.trans (places.trans passed.2.2.2.2.symm))
  exact found.trans (congrArg some same)

#print axioms recoveredTargets

end Kernel.MemberEntry
