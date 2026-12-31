module

public import Whitefoot.DescribeProof.KnownReferents.SetTargets
public import Whitefoot.DescribeProof.KnownReferents.UpdateArgument

/-!
# Both ways to write a set target (part L8, #2193)

A direct assignment uses the target. An in-place update uses an operand
of the call. A moved operand already has the stronger condition. For a
read operand, the target's spelling excludes a bare fixed reference.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Back Own stmt_derived root_of written_prod)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {s s0 target e : Tree} {param : String} {place : Tree}

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
  (hs : stmtAt f.body q = some s0) (b : Back s0 m s) (names : RowNames prm src sp f q m rd)
  (same : SameTarget s0 s) (is : s.prod = "set_stmt")
include reads hf hs b names same is

theorem assignment_input (left : s.kids.find? (·.prod == "place") = some target) :
    PathInput (sourceFixes (prm.storage src) sp f) rd (Operand f q m) false target := by
  have original := b.prod.symm.trans is
  have found := b.find left
  have kind := eq_of_beq (List.find?_some (p := fun t : Tree => t.prod == "place") found)
  have R := root_of (stmt_derived reads hf hs)
  have own := (Own.self (t := s0.stmt) (by rw [original]; decide)).kid R
    (List.mem_of_find?_eq_some found) (by rw [kind]; decide)
  have seen := stmt_seen reads hf hs (by rw [original]; decide) (by rw [original]; decide) own
  exact set_path reads hf hs original ((same is).symm.trans left) names (read_input reads hf names seen kind) rfl

theorem update_input (left : s.kids.find? (·.prod == "place") = some target)
    (found : s.kids.find? (·.prod == "expr") = some e) (seen : Seen f q (m.written e))
    (got : updatedBy? prm src f.name s = some (param, place)) : PathInput (sourceFixes (prm.storage src) sp f) rd (Operand f q m) false place := by
  have expr := eq_of_beq (List.find?_some (p := fun t : Tree => t.prod == "expr") found)
  have args := seen_args b.atoms seen expr
  have I := source_inputs reads hf names
  have input : ∀ {a moves}, FirstArgument e a → isInPlaceUpdate s.kids = true →
      updatedPlace? a = some (place, moves) → PathInput (sourceFixes (prm.storage src) sp f) rd (Operand f q m) false place := by
    intro a moves first update picked
    obtain ⟨ck, n, tail, hk, head⟩ := first
    have operand : Operand f q m a := args_call args hk _ (by rw [head]; exact List.mem_cons_self)
    unfold updatedPlace? at picked
    split at picked
    · next w t shape =>
      cases picked
      exact I.move a w _ operand shape
    · next t shape =>
      cases picked
      have atom : a.prod = "atom" := by
        cases operand with
        | atom kind _ => exact kind
        | part _ _ => rfl
      exact set_path reads hf hs (b.prod.symm.trans is) ((same is).symm.trans left) names
        (I.read a _ operand shape) (update_tokens b.atoms expr seen.derived found left
          ⟨ck, n, tail, hk, head⟩ update atom shape)
    · cases picked
  unfold updatedBy? at got
  split at got
  · next u source =>
    cases got
    unfold updateOf at source
    rw [found, Option.bind_some] at source
    split at source
    · next called =>
      split at source
      · next update =>
        obtain ⟨⟨_, _⟩, picked, rfl⟩ := Option.map_eq_some_iff.1 source
        exact input (first_call called) update picked
      · cases source
    · cases source
  · obtain ⟨u, inst, mapped⟩ := Option.bind_eq_some_iff.1 got
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 mapped
    cases eq
    unfold targetUpdateOf? at inst
    rw [found, Option.bind_some] at inst
    split at inst
    · next called =>
      split at inst
      · next update =>
        obtain ⟨⟨_, _⟩, picked, rfl⟩ := Option.map_eq_some_iff.1 inst
        exact input (first_instance called) update picked
      · cases inst
    · cases inst

end Kernel.DescribeProof.KnownReferents
