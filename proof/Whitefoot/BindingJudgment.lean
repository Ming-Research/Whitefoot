module

public import Whitefoot.StateJudgments

/-!
# The judgment of a binding (FN-4, REL-6)

A function formal's contract binds each actual bound to it. REL-6 judges the
binding as one call of the actual on the formal's parameters: the state before
the call is that of the formal's entry, what the call owes is derived there,
and the state after the call is the exit at which the formal owes its
postconditions. A formal is no function whose definition the build supplies,
so REL-3 gives it the type invariants of its results and of the referents it
writes as postconditions, and the binding owes these too.

The two states are those of any entry and any call (`stateAtEntry`,
`callContinuation`), so what the actual gives is what a call of it gives: its
own row and postconditions, its type invariants where the source has its body,
and the operation table's row for a record of the prelude. The call compares no
two of its effects [EFF-5, FN-4], and nothing here is a fact of another body.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-- A binding of an actual to a function formal, both read at the instance
that binds them: the formal's entry and what a call of it gives, the actual's
name and declaration, and the binding entry or the raw function argument that a
rejection names [REL-6]. -/
structure BoundActual (σ : StateSetting) where
  site : String
  formal : EntrySig σ
  given : DeclaredFn σ
  actual : String
  declared : DeclaredFn σ

namespace BoundActual

variable (b : BoundActual σ)

/-- The name of the value the parameter at the position `i` passes. No name of
the state may begin with the call's site, as those the continuation makes do. -/
def argument (i : Nat) : String := s!"argument {i} of {b.site}"

/-- The formal's parameters beside the actual's, by position [FN-4]. -/
def pairs : List (((String × σ.Ty × Bool) × String) × Nat) :=
  (b.formal.params.zip b.declared.params).zipIdx

/-- Each parameter of the formal is read once, in order. -/
def acts : List (Act σ) := b.pairs.map fun ((p, _), i) => .read (b.argument i) p.1 []

/-- The one call of the actual, each of its parameters taking the value of the
formal's parameter at the same position. -/
def call : CallInfo σ :=
  { callee := b.actual, contract := b.declared.contract
    values := b.pairs.filterMap fun ((p, y), i) => if p.2.2 then none else some (y, b.argument i)
    refs := b.pairs.filterMap fun ((p, y), i) => if p.2.2 then some (y, b.argument i) else none
    result := s!"result of {b.site}", resultTy := b.declared.resultTy, ctx := b.declared.ctx, site := b.site }

/-- What a call of the formal is given, whose postconditions the binding owes. -/
def returned : CallInfo σ :=
  { callee := b.formal.fn, contract := b.formal.contract, values := [], result := b.call.result
    resultTy := b.given.resultTy, ctx := b.given.ctx, site := "" }

/-- The state at the call: the formal's entry, with its parameters read. -/
def called : State σ := (stateAtEntry σ b.formal).applyAll b.acts

/-- The state after the call, which is the formal's exit. -/
def left : State σ := callContinuation σ b.called b.call

/-- The number of a route's variant in the formal's result. -/
def number (rt : Route) : Option Nat := (σ.variants b.given.resultTy).bind (indexIn rt.variant)

/-- What the exit owes: each written postcondition of the formal, whose result
may hold any variant, and then its type invariants. -/
def owedAfter : List Obligation :=
  owedAtExit b.formal.contract { mayHold := none } false b.number ++ invariantsOwedAtExit b.returned

/-- What keeps the binding from being read as a call: the two signatures have
other parameters, the entry or the call is not formed, or a route has no
number. FN-4 has judged the signatures before, so these are faults of the
reading and not of the binding. -/
def unread : Option String :=
  if b.formal.params.length != b.declared.params.length then some "the parameters of a bound function"
  else if !b.formal.formed then some "the entry of a function parameter"
  else if !(stateAtEntry σ b.formal).actsFormed b.acts || !b.call.formedIn b.called then
    some "the call of a bound function"
  else if b.formal.contract.ensures.any fun e => e.route.any fun rt => (b.number rt).isNone then
    some "the variant a postcondition is routed by"
  else none

/-- What a binding is refused for: the first of what the call owes that the
state before it does not derive, and otherwise the first postcondition or type
invariant of the formal that the state after it does not. -/
def faults (derives : State σ → Obligation → Bool) : List SiteFault :=
  match b.unread with
  | some what => [.unread what]
  | none =>
    match callRejection derives (some (stateAtEntry σ b.formal)) b.acts b.call with
    | some r => [.obligation r.obligation]
    | none => firstRefused derives (exitState b.formal b.left (b.left.canon b.call.result)) b.owedAfter

end BoundActual

-- spec REL-6 a66802e06f567aa7
/-- The rejections of a program's bindings, each at its binding entry or raw
function argument. One that does not read is refused, as an obligation of a
state that does not read is. -/
def bindingRejections (derives : State σ → Obligation → Bool) (bs : List (String × Option (BoundActual σ))) :
    List (String × SiteFault) :=
  bs.flatMap fun
    | (site, some b) => (b.faults derives).map (site, ·)
    | (site, none) => [(site, .unread "a bound function")]

/-- The bindings of a program and the setting they are judged in, which also
names the formals and the functions that are bound and never called. -/
structure BindingReading where
  setting : StateSetting
  derives : State setting → Obligation → Bool
  bound : List (String × Option (BoundActual setting))

def BindingReading.rejections (r : BindingReading) : List (String × SiteFault) := bindingRejections r.derives r.bound

private theorem refused_none {derives : State σ → Obligation → Bool} {asked : Obligation → State σ}
    {os : List Obligation} (ok : firstRefused derives asked os = []) :
    ∀ o ∈ os, derives (asked o) o = true := by
  unfold firstRefused at ok
  cases found : os.find? (fun o => !derives (asked o) o) with
  | some o => rw [found] at ok; cases ok
  | none =>
    intro o ho
    simpa using List.find?_eq_none.1 found o ho

/-- Each listed binding of an accepted program was read, and both its states
derive what they owe. -/
theorem bindingRejections_nil {derives : State σ → Obligation → Bool} {bs : List (String × Option (BoundActual σ))}
    (ok : bindingRejections derives bs = []) {site : String} {bound : Option (BoundActual σ)} (mem : (site, bound) ∈ bs) :
    ∃ b, bound = some b ∧ b.unread = none ∧
      callRejection derives (some (stateAtEntry σ b.formal)) b.acts b.call = none ∧
      ∀ o ∈ b.owedAfter, derives (exitState b.formal b.left (b.left.canon b.call.result) o) o = true := by
  have one := List.flatMap_eq_nil_iff.1 ok _ mem
  cases bound with
  | none => cases one
  | some b =>
    have none_ : b.faults derives = [] := List.map_eq_nil_iff.1 one
    refine ⟨b, rfl, ?_⟩
    unfold BoundActual.faults at none_
    cases read : b.unread with
    | some what => rw [read] at none_; cases none_
    | none =>
      rw [read] at none_
      dsimp only at none_
      cases before : callRejection derives (some (stateAtEntry σ b.formal)) b.acts b.call with
      | some r => rw [before] at none_; cases none_
      | none =>
        rw [before] at none_
        exact ⟨rfl, rfl, refused_none none_⟩

/-- What an accepted binding gives under a sound derivation: in every frame
the state before the call describes, the actual's requirements and its
parameters' type invariants hold, and in every frame the state at the exit
describes, each clause the formal owes there holds with its reads defined. -/
theorem BoundActual.refines {derives : State σ → Obligation → Bool}
    (sound : DerivationSound σ.toRelSetting (stateDerivation σ derives)) {b : BoundActual σ}
    (before : callRejection derives (some (stateAtEntry σ b.formal)) b.acts b.call = none)
    (after : ∀ o ∈ b.owedAfter, derives (exitState b.formal b.left (b.left.canon b.call.result) o) o = true) :
    (∀ f, Models σ (callArgView b.called b.call).1 f → ∀ o ∈ b.call.owed (callArgView b.called b.call).2,
      ObligationHolds σ.toRelSetting f o) ∧
    ∀ o ∈ b.owedAfter, ∀ f, Models σ (exitState b.formal b.left (b.left.canon b.call.result) o) f →
      ObligationHolds σ.toRelSetting f o := by
  refine ⟨fun f models o mem => ?_, fun o mem f models => sound _ o f (after o mem) models⟩
  have none_ : ((b.call.owed (callArgView b.called b.call).2).find? fun o =>
      !derives (callArgView b.called b.call).1 o) = none := Option.map_eq_none_iff.1 before
  have derived : derives (callArgView b.called b.call).1 o = true := by
    simpa using List.find?_eq_none.1 none_ o mem
  exact sound _ o f derived models

/-- The formation an accepted binding has. -/
theorem BoundActual.read_formed {b : BoundActual σ} (read : b.unread = none) :
    b.formal.params.length = b.declared.params.length ∧ b.formal.formed = true ∧
      (stateAtEntry σ b.formal).actsFormed b.acts = true ∧ b.call.formedIn b.called = true ∧
      ∀ e ∈ b.formal.contract.ensures, ∀ rt, e.route = some rt → (b.number rt).isSome = true := by
  unfold BoundActual.unread at read
  split at read
  · cases read
  rename_i len
  split at read
  · cases read
  rename_i formed
  split at read
  · cases read
  rename_i call
  split at read
  · cases read
  rename_i routes
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at call
  refine ⟨by simpa using len, by simpa using formed, call.1, call.2, fun e he rt route => ?_⟩
  cases found : b.number rt with
  | some n => rfl
  | none =>
    refine absurd (List.any_eq_true.2 ⟨e, he, ?_⟩) routes
    simp [route, found]

end Kernel
