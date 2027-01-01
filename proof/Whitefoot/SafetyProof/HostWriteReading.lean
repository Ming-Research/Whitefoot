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

private theorem writeTypeExists {params xs ts}
    (lookup : WriteLookups sig params xs)
    (made : hostTargets? σ params xs = some ts) :
    ∀ x ∈ xs, ∃ ty, writeType σ sig x = some ty := by
  induction xs generalizing ts with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ty, _, rest, ok, _, tail, _⟩ := firstGroup lookup made
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact ⟨ty, ok⟩
    · exact ih (fun z hz => lookup z (List.mem_cons_of_mem _ hz)) tail y mem

/-- A successful trusted selection supplies the referent and, for a
range, the element type even when no element was selected. -/
theorem readWritable {args writes params targets read}
    (passed : HostPassed σ sig args writes params targets)
    (lookup : WriteLookups sig read ((σ.rowWrites sig.fn).map Prod.fst))
    {x : String} (hx : x ∈ (σ.rowWrites sig.fn).map Prod.fst)
    {e : RootEntry σ.toRelSetting} (found : read.find? (·.name == x) = some e)
    (ref : e.held.targets.isSome = true) :
    DescribeProof.HostCalls.Writable (σ := σ) read x := by
  obtain ⟨ty, ok⟩ := writeTypeExists (passedLookups passed _) passed.2.2.2.1 x hx
  obtain ⟨pos, mode⟩ := lookup x hx e found
  unfold writeType at ok
  rw [pos] at ok
  obtain ⟨rt, he, rest⟩ := Option.bind_eq_some_iff.mp
    (show (σ.referent e.ty).bind (fun rt =>
      if (sig.ranges.lookup x).isSome then σ.element rt else some rt) = some ty from ok)
  refine ⟨e, rt, found, he, ?_⟩
  cases h : e.held with
  | owned => rw [h] at ref; contradiction
  | ref p ks => exact .inl ⟨p, ks, rfl⟩
  | range b es ks =>
    rw [h] at mode
    change true = _ at mode
    refine .inr ⟨⟨b, es, ks, rfl⟩, Option.isSome_iff_exists.mpr ⟨ty, ?_⟩⟩
    simpa only [← mode, if_true] using rest

/-- The only value comparison needed for each write is with the argument
actually selected by the control. An unrelated moved operand may be absent. -/
theorem targetsAtHost {Q : Type} {mk : SourcePt → List Passed → Q}
    {t : CallTarget} {hs : List Held} {dst : Place} {resume : Q}
    {reach : StrandReach} {store after : Store} {before events : List RowEvent}
    {fn args waits dest writes next params targets read}
    (kind : t.kind = .host fn ((σ.rowWrites sig.fn).map Prod.fst) false)
    (run : execRow reach (enterTarget mk t hs dst (some resume)) store before =
      .ok after events (.host fn args waits dest writes next))
    (passed : HostPassed σ sig args writes params targets)
    (lookup : WriteLookups sig read ((σ.rowWrites sig.fn).map Prod.fst))
    (recover : ∀ actual, passArgs t.params hs = .ok actual →
      ∀ x ∈ (σ.rowWrites sig.fn).map Prod.fst, ∃ e,
        read.find? (·.name == x) = some e ∧ e.held.targets.isSome = true ∧
        (boundArgs (referencesOf t.params) actual).lookup x = some e.held)
    (shape : ((σ.rowWrites sig.fn).map Prod.fst).Pairwise fun x _ =>
      (sig.ranges.lookup x).isSome = false) :
    hostTargets? σ read ((σ.rowWrites sig.fn).map Prod.fst) = some targets := by
  unfold enterTarget withPassed at run
  rw [kind] at run
  cases pass : passArgs t.params hs with
  | error => rw [pass] at run; cases run
  | ok actual =>
    rw [pass] at run
    specialize recover actual pass
    refine recoveredTargets passed lookup ?_ ?_ shape
    · intro w hw
      have hx := List.mem_map_of_mem (f := Prod.fst) hw
      obtain ⟨e, found, ref, _⟩ := recover w.1 hx
      exact readWritable passed lookup hx found ref
    · cases run
      rw [List.flatMap_map, List.flatMap_def, List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro w hw
      obtain ⟨e, found, _, same⟩ := recover w.1 (List.mem_map_of_mem hw)
      simp only [Function.comp_apply, selectedBy, found, same]

#print axioms recoveredTargets
#print axioms targetsAtHost

end Kernel.MemberEntry
