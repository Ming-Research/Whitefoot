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
  refine ⟨Emptied.refl _, ?_, fun _ _ at_ _ => at_⟩
  intro x k used
  cases forms <;> simp at used

private theorem ranged {base : Held} {fuel : Nat} {step : Tree} {rest : List Tree} {k : KeyedPlace → Row Q}
    (ok : execRow r (withRanged prm src act rd.names step rest k (base, fuel)) s acc = .ok t evs c) :
    execRow r (withRangeStep prm src act rd.names fuel base step rest k) s acc = .ok t evs c := by
  cases base with
  | owned _ => cases ok
  | ref | range => exact ok

private theorem split_steps {front back : List Tree} {depth j : Nat} {name : String}
    {acts : List (Act (R.setting program))} {path : SPath}
    (given : stepsActs rd name depth j (front ++ back) = some (acts, path)) :
    ∃ as bs p q f i, acts = as ++ bs ∧ stepsActs rd name depth j front = some (as, p) ∧
      stepsActs rd name f i back = some (bs, q) := by
  induction front generalizing depth j acts path with
  | nil =>
    cases depth with
    | zero => rw [stepsActs] at given; cases given
    | succ d => exact ⟨[], acts, [], path, _, _, rfl, by rw [stepsActs], given⟩
  | cons step front ih =>
    cases depth with
    | zero => rw [stepsActs] at given; cases given
    | succ d =>
      rw [List.cons_append, stepsActs] at given
      rw [stepsActs]
      split at given
      · rename_i o a more kids
        split at given
        · rename_i test
          split at given
          · cases given
          · rename_i key
            split at given
            · rename_i left x right tail one two
              cases given
              obtain ⟨as,bs,p,q,f,i,rfl,h,g⟩ := ih two
              exact ⟨left ++ as, bs, .index x :: p, q, f, i, (List.append_assoc ..).symm,
                by rw [ite_eq_left test,one,h], g⟩
            · cases given
        · rename_i test
          split at given
          · cases given
          · cases given
          · rename_i part other wild
            obtain ⟨⟨as,tail⟩,next,eq⟩ := Option.map_eq_some_iff.1 given
            cases eq
            obtain ⟨a,b,p,q,f,i,rfl,h,g⟩ := ih next
            refine ⟨a,b,part :: p,q,f,i,rfl,?_,g⟩
            rw [h]
            split <;> grind
      · cases given

private theorem keep_step {front rest xs suffix : List Tree} {step : Tree}
    (eq : front ++ step :: rest = xs ++ suffix) (outside : step ∉ suffix) :
    ∃ ys, xs = front ++ step :: ys ∧ rest = ys ++ suffix := by
  rcases List.append_eq_append_iff.mp eq with ⟨mid, left, right⟩ | ⟨mid, left, right⟩
  · cases mid with
    | nil => simp at right; exact (outside (by rw [← right]; simp)).elim
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at right
      exact ⟨ys, by rw [left, right.1], right.2⟩
  · exact (outside (by rw [right]; simp)).elim

/-- Both endpoints and the element walk that follow a run's base. -/
private theorem selected (keys : rd.key = prm.key src) (atoms : ∀ m < n, AtomWords Q r prm src act rd m)
    {left : Nat} (le : left ≤ n) {name : String} {depth : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form : List (Act (R.setting program))} {q : PlaceAt} {lo hi : String}
    {ty : (R.setting program).Ty} {made : RunSource}
    (parts : RunActsOf rd name depth run e bs q ls lo us hi ty made form)
    (ends : RunStep run.step run.lo run.hi) {below : String} {f i : Nat} {rest : List Tree}
    {as : List (Act (R.setting program))} {path : SPath}
    (gives : stepsActs rd below f i rest = some (as, path)) {h : Held} {k : KeyedPlace → Row Q}
    (ok : execRow r (withRangeStep prm src act rd.names left h run.step rest k) s acc = .ok t evs c) :
    ReachedAt act (((ls ++ us) ++ form) ++ as) r s t evs c k := by
  cases left with
  | zero => rw [withRangeStep_zero, execRow] at ok; cases ok
  | succ left =>
    rw [withRangeStep_ends ends] at ok
    unfold withEnds at ok
    obtain ⟨v, chosen, _, both, last⟩ := endpoints (atoms left (by omega)) parts.lower parts.upper ok
    cases left with
    | zero => rw [withElement_zero, execRow] at last; cases last
    | succ left =>
      obtain ⟨w, result, events, final, done⟩ := element keys (fun m hm => atoms m (by omega)) gives last
      exact ⟨w, result, events, (both.append (forming parts.forms)).append final, done⟩

/-- The step a borrowed run ends in and the steps of its base. -/
private theorem run_shape {pr : String} {x : Tok} {above : List Tree} {step : Tree} {run : RunBorrow}
    (borrows : runBorrow? (.node pr ((.node "pbase" [.leaf x] :: above) ++ [step])) = some run) :
    step = run.step ∧ RunStep run.step run.lo run.hi ∧ run.base.kids = .node "pbase" [.leaf x] :: above := by
  obtain ⟨lastIs, ends, base_, _⟩ := run_borrow_parts borrows
  refine ⟨?_, ends, ?_⟩
  · have last : (Tree.node pr ((.node "pbase" [.leaf x] :: above) ++ [step])).kids.getLast? = some step :=
      List.getLast?_concat
    exact Option.some.inj (last.symm.trans lastIs)
  · rw [base_]
    exact List.dropLast_concat

/-- The walk up to a range accounts for the acts of the place before
it. An earlier range in that place selects an element, whose walk ends
at the later one. -/
private theorem before_range (keys : rd.key = prm.key src) (atoms : ∀ m < n, AtomWords Q r prm src act rd m)
    {fuel : Nat} (le : fuel ≤ n) {depth : Nat} {name : String} {p : Tree} {at_ : PlaceAt}
    {acts : List (Act (R.setting program))} (found : placeActs rd name depth p = some (acts, at_))
    {x : Tok} {root : String} {above : List Tree} (kids : p.kids = .node "pbase" [.leaf x] :: above)
    (scope : List.lookup x.text rd.names = some root) {step lo hi : Tree} (ends : RunStep step lo hi)
    (range : hasNode step.kids "range_tail" = true) {pr : String} {tail : List Tree}
    (start : RootTypes.RunStart pr x above step tail) {rest : List Tree} {k : KeyedPlace → Row Q}
    {s t : Store} {acc evs : List RowEvent} {c : Control Q}
    (ok : execRow r (withSteps prm src act rd.names fuel { place := Place.binding act root }
      (above ++ step :: rest) k) s acc = .ok t evs c) :
    ∃ u h left more, left ≤ fuel ∧ ExchangeWords act s u acts ∧
      execRow r (withRangeStep prm src act rd.names left h step rest k) u more = .ok t evs c := by
  cases depth with
  | zero => rw [placeActs] at found; cases found
  | succ depth =>
  have plain : BaseActs rd name root above acts at_ → ∃ u h left more, left ≤ fuel ∧
      ExchangeWords act s u acts ∧
        execRow r (withRangeStep prm src act rd.names left h step rest k) u more = .ok t evs c := by
    intro simple
    rw [withSteps_ranged simple.steps ends] at ok
    obtain ⟨u, h, left, more, lt, initial, next⟩ := ExchangeWords.base keys atoms le simple ok
    exact ⟨u, h, left, more, Nat.le_of_lt lt, initial, ranged (rd := rd) next⟩
  obtain ⟨_, _, _, shape, here, ways⟩ := place_cases found
  rw [kids] at shape
  cases shape
  cases scope.symm.trans here
  rcases ways with ⟨fl, read, own, direct, _⟩ | ⟨a, b, mid, ys, is_, one, read, acts_, _, through, _⟩ |
    ⟨front, first, more, run, as, made, bs, whole, initial, earlier, borrows, formed, gives, acts_, _⟩
  · exact plain (.inl ⟨fl, read, own, direct⟩)
  · exact plain (.inr ⟨a, b, mid, ys, _, is_, one, read, acts_, through⟩)
  subst whole
  subst acts_
  have previous := RootTypes.RunStart.of_place found kids initial
  have sub := start.index earlier range
  cases depth with
  | zero => rw [runActs] at formed; cases formed
  | succ depth =>
  obtain ⟨cs, q, ls, lo', us, hi', ty, form, parts, rfl⟩ := run_cases formed
  obtain ⟨rfl, ends', baseKids⟩ := run_shape borrows
  cases more with
  | nil => cases sub
  | cons i mid =>
  rw [List.append_assoc, List.cons_append] at ok
  obtain ⟨u, h, left, events, small, words, next⟩ :=
    before_range keys atoms le parts.base baseKids scope ends' earlier previous ok
  rw [withRangeStep_next ends' ends i mid rest (steps_shapes gives)] at next
  obtain ⟨v, place, last, later, done⟩ := selected keys atoms (Nat.le_trans small le) parts ends' gives next
  refine ⟨v, place.borrowed, left - 1 - mid.length - 1 - 1, last, by omega, ?_, done⟩
  simpa only [List.append_assoc] using words.append later
termination_by depth
decreasing_by omega

theorem place_prefix (keys : rd.key = prm.key src) (atoms : ∀ m < n, AtomWords Q r prm src act rd m)
    {fuel : Nat} (le : fuel ≤ n) {depth : Nat} {name : String} {p : Tree} {at_ : PlaceAt}
    {acts : List (Act (R.setting program))} (found : placeActs rd name depth p = some (acts, at_))
    {base : Tree} {suffix : List Tree} (cut : p.kids = base.kids ++ suffix)
    (plainEnd : ∀ step ∈ suffix, hasNode step.kids "range_tail" = false ∧
      ∀ t, step.kids ≠ [.leaf t])
    {k : KeyedPlace → Row Q}
    (ok : execRow r (withPlace prm src act rd.names (fuel + 1) base k) s acc = .ok t evs c) :
    ∃ as bs path f i, acts = as ++ bs ∧ stepsActs rd name f i suffix = some (bs,path) ∧
      ReachedAt act as r s t evs c k := by
  cases depth with
  | zero => rw [placeActs] at found; cases found
  | succ depth =>
    obtain ⟨x, root, path, kids, scope, ways⟩ := place_cases found
    obtain ⟨ys,shape,eq⟩ := keep_step (front := []) (step := .node "pbase" [.leaf x])
      (rest := path) (kids.symm.trans cut) (fun mem => (plainEnd _ mem).2 x rfl)
    rw [withPlace_steps shape scope] at ok
    rcases ways with ⟨fl, gives, _⟩ | ⟨tok, step, rest, as, rfl, one, gives, rfl, _⟩ |
      ⟨above, step, rest, run, as, made, tail, rfl, initial, rangeStep, borrows, formed, gives, rfl, _⟩
    · rw [eq] at gives
      obtain ⟨a,b,_,q,f,i,rfl,g,h⟩ := split_steps gives
      exact ⟨a,b,q,f,i,rfl,h,steps keys atoms fuel le _ _ _ _ _ _ g _ _ _ _ ok⟩
    · obtain ⟨more,rfl,rfl⟩ := keep_step (front := []) (step := step) (rest := rest) eq
        (fun mem => (plainEnd _ mem).2 tok one)
      obtain ⟨a,b,_,q,f,i,rfl,g,h⟩ := split_steps gives
      exact ⟨_,b,q,f,i,rfl,h,referent keys atoms le g one ok⟩
    have start := RootTypes.RunStart.of_place found kids initial
    obtain ⟨more,rfl,rfl⟩ := keep_step eq (fun mem => by
      have no := (plainEnd _ mem).1
      rw [rangeStep] at no
      cases no)
    obtain ⟨a,b,_,q,f,i,rfl,g,h⟩ := split_steps gives
    refine ⟨as ++ a,b,q,f,i,(List.append_assoc ..).symm,h,?_⟩
    cases depth with
    | zero => rw [runActs] at formed; cases formed
    | succ depth =>
      obtain ⟨bs, q, ls, lo, us, hi, ty, form, parts, rfl⟩ := run_cases formed
      obtain ⟨rfl, ends, baseKids⟩ := run_shape borrows
      obtain ⟨u, h, left, events, small, words, next⟩ :=
        before_range keys atoms le parts.base baseKids scope ends rangeStep start ok
      obtain ⟨v, place, last, later, done⟩ := selected keys atoms (Nat.le_trans small le) parts ends g next
      refine ⟨v, place, last, ?_, done⟩
      simpa only [List.append_assoc] using words.append later

theorem place_ran (keys : rd.key = prm.key src) (atoms : ∀ m < n, AtomWords Q r prm src act rd m)
    {fuel : Nat} (le : fuel ≤ n) {depth : Nat} {name : String} {p : Tree} {at_ : PlaceAt}
    {acts : List (Act (R.setting program))} (found : placeActs rd name depth p = some (acts, at_))
    {k : KeyedPlace → Row Q}
    (ok : execRow r (withPlace prm src act rd.names (fuel + 1) p k) s acc = .ok t evs c) :
    ReachedAt act acts r s t evs c k := by
  obtain ⟨as,bs,path,f,i,rfl,tail,ran⟩ := place_prefix keys atoms le found
    (base := p) (suffix := []) (List.append_nil _).symm (by simp) ok
  cases f <;> rw [stepsActs] at tail <;> cases tail
  simpa using ran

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
