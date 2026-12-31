module

public import Whitefoot.DescribeProof.Expressions.ExchangeBase
public import Whitefoot.DescribeProof.Expressions.RunParts

/-!
# Consumption records for an entire exchange place [OP-11, REF-4]

Use the actual fuel left at the end of the base. Both endpoints
precede the element walk. Forming the run adds no consumption.
-/

@[expose] public section


namespace Kernel.DescribeProof.ExchangeWords

open FormsProof

variable {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)}
  {Q : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
  {s t : Store} {acc evs : List RowEvent} {c : Control Q} {n : Nat}

theorem forming {name lo hi : String} {run : RunBorrow} {made : RunSource}
    {ty : (R.setting program).Ty} {form : List (Act (R.setting program))}
    (forms : RunForm rd name run made lo hi ty form) : ExchangeWords act s s form := by
  refine ⟨Emptied.refl _, ?_⟩
  intro x k used
  cases forms <;> simp at used

private theorem ranged {base : Held} {fuel : Nat} {step : Tree} {rest : List Tree} {k : KeyedPlace → Row Q}
    (ok : execRow r (withRanged prm src act rd.names step rest k (base, fuel)) s acc = .ok t evs c) :
    execRow r (withRangeStep prm src act rd.names fuel base step rest k) s acc = .ok t evs c := by
  cases base with
  | owned _ => cases ok
  | ref | range => exact ok

theorem place_ran (keys : rd.key = prm.key src) (atoms : ∀ m < n, AtomWords Q r prm src act rd m)
    {fuel : Nat} (le : fuel ≤ n) {depth : Nat} {name : String} {p : Tree} {at_ : PlaceAt}
    {acts : List (Act (R.setting program))} (found : placeActs rd name depth p = some (acts, at_))
    {k : KeyedPlace → Row Q}
    (ok : execRow r (withPlace prm src act rd.names (fuel + 1) p k) s acc = .ok t evs c) :
    ReachedAt act acts r s t evs c k := by
  cases depth with
  | zero => rw [placeActs] at found; cases found
  | succ depth =>
    obtain ⟨x, root, path, kids, scope, ways⟩ := place_cases found
    rw [withPlace_steps kids scope] at ok
    rcases ways with ⟨fl, gives, _⟩ | ⟨tok, step, rest, as, rfl, one, gives, rfl, _⟩ |
      ⟨above, step, rest, run, as, made, tail, rfl, plain, _, borrows, formed, gives, rfl, _⟩
    · exact steps keys atoms fuel le _ _ _ _ _ _ gives _ _ _ _ ok
    · exact referent keys atoms le gives one ok
    cases depth with
    | zero => rw [runActs] at formed; cases formed
    | succ depth =>
      obtain ⟨bs, q, ls, lo, us, hi, ty, form, parts, rfl⟩ := run_cases formed
      obtain ⟨lastIs, ends, base_, _⟩ := run_borrow_parts borrows
      have eq : step = run.step := by
        have last : (Tree.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step])).kids.getLast? = some step :=
          List.getLast?_concat
        exact Option.some.inj (last.symm.trans lastIs)
      subst step
      have baseKids : run.base.kids = .node "pbase" [.leaf x] :: above := by
        rw [base_]
        exact List.dropLast_concat
      have simple : BaseActs rd (name ++ " run") root above bs q := by
        have first := parts.base
        cases depth with
        | zero => rw [placeActs] at first; cases first
        | succ depth =>
          obtain ⟨_, _, _, shape, here, cases_⟩ := place_cases first
          rw [baseKids] at shape
          cases shape
          cases scope.symm.trans here
          rcases cases_ with ⟨fl, read, own, direct, _⟩ | ⟨a, b, mid, ys, is_, one, read, acts_, _, through, _⟩ |
            ⟨above', step', rest', _, _, _, _, is_, _, range', _⟩
          · exact .inl ⟨fl, read, own, direct⟩
          · exact .inr ⟨a, b, mid, ys, _, is_, one, read, acts_, through⟩
          · have no := plain step' (by rw [is_]; exact List.mem_append_right _ List.mem_cons_self)
            rw [range'] at no
            cases no
      rw [withSteps_ranged simple.steps ends] at ok
      obtain ⟨u, h, left, more, lt, initial, next⟩ := base keys atoms le simple ok
      have range := ranged (rd := rd) next
      cases left with
      | zero => rw [withRangeStep_zero, execRow] at range; cases range
      | succ left =>
        rw [withRangeStep_ends ends] at range
        unfold withEnds at range
        obtain ⟨v, selected, _, both, last⟩ := endpoints (atoms left (by omega)) parts.lower parts.upper range
        cases left with
        | zero => rw [withElement_zero, execRow] at last; cases last
        | succ left =>
          obtain ⟨w, result, events, final, done⟩ := element keys (fun m hm => atoms m (by omega)) gives last
          refine ⟨w, result, events, ?_, done⟩
          rw [List.append_assoc bs ls us]
          exact ((initial.append both).append (forming parts.forms)).append final

/-- Evaluate the walk with an immediate return so its end store is
exactly the store before the two exchange reads. -/
theorem place (keys : rd.key = prm.key src) {fuel : Nat}
    (atoms : ∀ m < fuel, AtomWords Q r prm src act rd m)
    {depth : Nat} {name : String} {p : Tree} {at_ : PlaceAt} {x : KeyedPlace}
    {acts : List (Act (R.setting program))} (found : placeActs rd name depth p = some (acts, at_))
    (walk : Walks (Q := Q) r s (withPlace prm src act rd.names fuel p) (.gives t evs x)) :
    ExchangeWords act s t acts := by
  have ok : execRow r (withPlace prm src act rd.names fuel p (fun _ => .finish (.ret []))) s [] =
      .ok t ([] ++ evs) (Control.ret (P := Q) []) := walk (fun _ => .finish (.ret [])) []
  cases fuel with
  | zero => rw [withPlace_zero, execRow] at ok; cases ok
  | succ fuel =>
    obtain ⟨_, _, _, words, done⟩ := place_ran keys atoms (Nat.le_succ fuel) found ok
    rw [execRow] at done
    cases done
    exact words

end Kernel.DescribeProof.ExchangeWords
