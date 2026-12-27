import Whitefoot.DescribeProof.KnownReferents.SetTargets
import Whitefoot.DescribeProof.KnownReferents.UpdateArgument

/-!
# Both ways to write a set target (part L8, #2193)

A direct assignment uses the target. An in-place update uses an operand
of the call. A moved operand already has the stronger condition. For a
read operand, the target's spelling excludes a bare fixed reference.
-/

namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Back Own stmt_derived root_of written_prod)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {s s0 target e : Tree} {u : UpdateCall}

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
  (hs : stmtAt f.body q = some s0) (b : Back s0 m s) (names : RowNames sp f q m rd)
  (same : SameTarget s0 s) (is : s.prod = "set_stmt")
include reads hf hs b names same is

theorem assignment_input (left : s.kids.find? (·.prod == "place") = some target) :
    PathInput (sourceFixes sp f) rd (Operand f q m) false target := by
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
    (got : updateOf prm src s = some u) : PathInput (sourceFixes sp f) rd (Operand f q m) false u.place := by
  have expr := eq_of_beq (List.find?_some (p := fun t : Tree => t.prod == "expr") found)
  have args := seen_args b.atoms seen expr
  have I := source_inputs reads hf names
  unfold updateOf at got
  rw [found, Option.bind_some] at got
  split at got
  · next g x a rest called =>
    have operand : Operand f q m a := call_args args called (x, a) List.mem_cons_self
    split at got
    · next update =>
      obtain ⟨⟨p, move⟩, place, rfl⟩ := Option.map_eq_some_iff.1 got
      unfold updatedPlace? at place
      split at place
      · next w t hk =>
        cases place
        exact I.move a w t operand hk
      · next t hk =>
        cases place
        have atom : a.prod = "atom" := by
          cases operand with
          | atom kind _ => exact kind
          | part _ _ => rfl
        exact set_path reads hf hs (b.prod.symm.trans is) ((same is).symm.trans left) names
          (I.read a t operand hk) (update_tokens b.atoms expr seen.derived found left called update atom hk)
      · cases place
    · cases got
  · cases got

end Kernel.DescribeProof.KnownReferents
