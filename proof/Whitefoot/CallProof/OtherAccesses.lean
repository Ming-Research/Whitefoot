import Whitefoot.CallProof.RowSources
import Whitefoot.ConcurrencyProof.ReplayMatch
import Whitefoot.ConcurrencyProof.StepWalk

/-!
# Where the accesses at no passed place are [EXEC-2, CONST-2, SHARE-1]

`otherAccesses` goes through what makes an access of a step (`cause`). A place
of a binding or of an object's state that an activation was not passed is, by
the definition of `PassedTo`, a member's copy or of an activation, a statement or
a creation begun under it (`storage_other`). An access of a row, a result or an
outcome is one its root admits, so that one at a constant or a frozen value reads
it (`Allowed.reads`); a creation gives its object what it holds; and an owed
release is the object's own or of a place that an earlier control named, which
is a binding's or a state's (`ControlsNameOwnAt`).

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

namespace Kernel
namespace CallProof

section
variable {T C P : Type} [Code C P] {c : C} {env : Env} {r : Realization T P} {ms : Nat → Machine P} {p t : Nat}
  {A : ActId} {s : StrandId} {a : Access}

/-- A binding or an object's state that the activation was not passed. -/
theorem storage_other (no : ¬ PassedTo c env r ms p A t a.place)
    (root : (∃ d x, a.place.root = .binding d x) ∨ ∃ o, a.place.root = .state o) :
    OtherPlace c env r ms p A t s a := by
  by_cases copy : CopyRoot a.place.root
  · exact .copy copy
  rcases root with ⟨d, x, root⟩ | ⟨o, root⟩
  · by_cases mine : BegunFrom c env ms p A d
    · exact .own d x root mine
    · exact (no ⟨copy, .inl ⟨d, x, root, mine⟩⟩).elim
  · by_cases op : OpenedUnder c env r ms p A t o
    · exact .opened o root op
    by_cases new : CreatedUnder c env ms p A t o
    · exact .created .shared o root new
    · exact (no ⟨copy, .inr ⟨o, root, op, new⟩⟩).elim

/-- An access that its root admits. -/
theorem allowed_other (no : ¬ PassedTo c env r ms p A t a.place) (allowed : Allowed a) :
    OtherPlace c env r ms p A t s a := by
  cases root : a.place.root with
  | binding d x => exact storage_other no (.inl ⟨d, x, root⟩)
  | state o => exact storage_other no (.inr ⟨o, root⟩)
  | constant k => exact .constant k root (allowed.reads (.inl ⟨k, root⟩))
  | frozen o => exact .frozen o root (allowed.reads (.inr ⟨o, root⟩))
  | word o => exact .word o root

end

section
variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env} {ms : Nat → Machine P} {p : Nat}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Each access for an activation, or for one begun from it, at no place the
activation was passed is where `OtherPlace` says. -/
theorem otherAccesses (run : RunTo c env ms p) (controls : ∀ q, q < p → ControlsNameOwnAt c env prog r (ms q)) :
    OtherAccesses c env r ms p := by
  intro A t n s x a lt made from_ no
  have le := Nat.le_of_lt lt
  have reach := run.started le
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨con, live, y, look, why⟩ := cause reach step made.listed
  obtain ⟨y', look', act⟩ := made.actor
  obtain rfl : y = y' := Option.some.inj (look.symm.trans look')
  have hy : y ∈ (ms t).strands := List.mem_of_find?_eq_some look
  have K := kept run t le y hy
  have named : ∀ {b : ActId}, NamedAt Control.ownPlaces c env ms t b a.place → OtherPlace c env r ms p A t s a := by
    intro b h
    obtain ⟨q, s₁, st, fr, ctl, less, ⟨running, store, evs, ran⟩, _, z, mem, eq⟩ := h
    refine storage_other no ?_
    rw [eq]
    exact (controls q (Nat.lt_trans less lt) s₁ st fr store evs ctl running ran z mem).1
  cases why with
  | @row f fs store evs ctl ran here =>
    exact allowed_other no (.inr ⟨_, ReplayMatch.rowAdmittedFrom y.reach _ ran.row (by simp [RowEvent.accesses]) a
      (List.mem_of_getElem? here)⟩)
  | @control f fs store evs ctl ran made _ =>
    cases made with
    | named q mem adm => exact allowed_other no (.inr ⟨_, adm⟩)
    | closed q mem adm => exact allowed_other no (.inr ⟨_, adm⟩)
    | returned q mem vs ret adm => exact allowed_other no (.inr ⟨_, adm⟩)
    | discarded vs ret => exact storage_other no (.inl ⟨_, _, rfl⟩)
    | created kind walk v dest next is =>
      subst is
      have mine := by_strand step con live look (by rw [ran.mode]; exact fun h => h)
      exact .created kind _ rfl ⟨t, s, y, x, Nat.le_refl t, mine, create_event reach mine look ran, look, act, from_⟩
  | late made =>
    cases made with
    | release owes =>
      rcases K.owed _ (by rw [owes]; exact List.mem_cons_self) with whole | ⟨b, _, h | eq⟩
      · exact .released ⟨rfl, whole, y, look, by rw [owes]; exact List.cons_ne_nil _ _⟩
      · exact named h
      · exact storage_other no (.inl ⟨b, _, congrArg Place.root eq⟩)
    | emptied owes found => exact .released ⟨rfl, ⟨_, _, rfl, ended_soon reach hy owes⟩, y, look, by rw [owes]; exact List.cons_ne_nil _ _⟩
    | given owes =>
      obtain ⟨b, _, h⟩ := K.owed _ (by rw [owes]; exact List.mem_cons_self)
      exact named h
    | copied b i _ owes mode => exact .copy ⟨b, i, rfl⟩
    | reduced owes mode mem here allowed => exact allowed_other no allowed
    | joined owes mode mem there to allowed => exact allowed_other no allowed
    | word owes mode root => exact .word _ root
    | test owes mode all tested mem =>
      exact allowed_other no (.inl (StepWalk.evalTest_reads tested (fun _ h => by cases h) a mem))
    | resumed owes mode allowed => exact allowed_other no allowed
    | produced mode mem allowed => exact allowed_other no allowed

end
end CallProof
end Kernel
