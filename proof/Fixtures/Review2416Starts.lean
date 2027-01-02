import Whitefoot.DescribeProof.Expressions.ExchangeStarts
import Whitefoot.ExchangeOrigin

/-! # The second write of an exchange through a run nothing holds [OP-11, REF-2]

`&entries^[0]` is a run no binding holds. Where it goes below a parameter's
referent, `rootSpots` starts its path only at a valid binding of that referent.
The first write can end the only one: `entries` is selected by a key set the
first operand holds, and the map's parameter was given another reference
since. Then `TemporaryResolves` is false between the writes. Where the first write
saved nothing, `ActTaken` and `SecondWrite` refuse the write. [OP-11] admits the
exchange, and its run saves the version of `entries` (`exchange_start_saved`). -/

namespace Review2416Starts

open Kernel Kernel.ExchangeOrigin Kernel.DescribeProof

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {ref : String}

/-- No binding that is valid at the arrival refers into a root the reference may go below. -/
def NoStart (S : State σ) (a : ArrivalAt σ) (ref : String) : Prop :=
  ∀ t ∈ S.targetsOf S.nodes.length ref, S.formal? t.root ≠ none ∧
    ∀ r ver pos, (r, ver) ∈ S.roots → a.place r = some pos → σ.refValid a.history pos.root = true →
      ∀ u ∈ S.targetsOf S.nodes.length ver, u.root ≠ t.root

theorem no_spots (none_ : NoStart S a ref) {t : RefTarget} (mem : t ∈ S.targetsOf S.nodes.length ref) :
    rootSpots σ S v a t = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun x spot => ?_
  obtain ⟨r, h, ver, pos, el, u, root, loc, live, _, _, _, one, same, _⟩ := HeldStart.of_spot (none_ t mem).1 spot
  have chosen : u ∈ (S.targetsOf S.nodes.length ver).filter (RefTarget.selected v (evalAll σ v S)) := by
    rw [one]
    exact List.mem_singleton.2 rfl
  exact (none_ t mem).2 r ver pos root loc live u (List.mem_filter.1 chosen).1 same

/-- The rule for a reference nothing holds is false where no start is left. -/
theorem not_resolved (none_ : NoStart S a ref) (unheld : S.holdersOf ref = []) {h : Held} {ct ty : σ.Ty}
    (content : contentIn (evalAll σ v S) (S.canon ref) = some h) (typed : S.tyOf (S.canon ref) = some ct)
    (refers : σ.referent ct = some ty) {x : Place × σ.Ty} (place : x ∈ h.typedPlaces ty) :
    ¬ TemporaryResolves σ S v a ref := by
  intro resolves
  obtain ⟨t, one, _, _, places⟩ := resolves unheld h ct ty content typed refers
  have mem : t ∈ S.targetsOf S.nodes.length ref := by
    have chosen : t ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) := by
      rw [one]
      exact List.mem_singleton.2 rfl
    exact (List.mem_filter.1 chosen).1
  obtain ⟨_, u, spot, _⟩ := places x place
  rw [no_spots none_ mem] at spot
  cases spot

/-- Neither way a run can take the second write is open there, where the arrival saves nothing. -/
theorem not_taken (none_ : NoStart S a ref) (fresh : a.saved = none) (unheld : S.holdersOf ref = []) {h : Held} {ct ty : σ.Ty}
    (content : contentIn (evalAll σ v S) (S.canon ref) = some h) (typed : S.tyOf (S.canon ref) = some ct)
    (refers : σ.referent ct = some ty) {x : Place × σ.Ty} (place : x ∈ h.typedPlaces ty)
    {path : SPath} {w : WriteKind} {ver : String} : ¬ ActTaken σ S v a b (.through ref path w ver) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, resolves, _⟩
  exact not_resolved none_ unheld content typed refers place ((writeResolves_iff fresh).1 resolves)

theorem not_second {s : Site σ} (none_ : NoStart S a s.ref) (fresh : a.saved = none) (unheld : S.holdersOf s.ref = [])
    {h : Held} {ct ty : σ.Ty}
    (content : contentIn (evalAll σ v S) (S.canon s.ref) = some h) (typed : S.tyOf (S.canon s.ref) = some ct)
    (refers : σ.referent ct = some ty) {x : Place × σ.Ty} (place : x ∈ h.typedPlaces ty) :
    ¬ SecondWrite s S v a b := fun write =>
  not_resolved none_ unheld content typed refers place ((writeResolves_iff fresh).1 write.resolves)

#print axioms not_taken
#print axioms not_second

end Review2416Starts
