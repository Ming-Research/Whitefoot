module

public import Whitefoot.DescribeProof.Expressions.ExchangeNested

/-!
# Integer moves in a length used as an exchange index [REF-4, OP-15]

A reference binding supplies an existing count. A fresh range
evaluates its base and endpoints before the count is available.
-/

@[expose] public section


namespace Kernel.DescribeProof.ExchangeWords

open FormsProof

variable {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)}
  {Q : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
  {s t : Store} {evs : List RowEvent} {fuel depth : Nat} {name : String}
  {as : List (Act (R.setting program))} {ps : List Tree} {pr : String} {a : Tree} {h : Held} {b : Tree}

private theorem held_length {how : MeasureRead}
    (measure : measured? prm src (.node pr ps) = some (b, how))
    (length : how = .elements ∨ how = .entries) (borrow : runBorrow? b = none)
    (made : measureActs rd name depth (.node pr ps) b how = some as)
    (kidsA : a.kids = [.node pr ps]) (notBorrow : pr ≠ "borrow_expr")
    (walk : Walks (Q := Q) r s (withAtom prm src act rd.names (fuel + 1) a)
      (.gives t evs h)) : ExchangeWords act s t as := by
  obtain ⟨_, _, _, _, found, empty, through, rfl⟩ := measureActs_held length borrow made
  obtain ⟨y, root, _, e, kids, one, scope, rfl, rfl⟩ := held_base found empty through borrow
  have holder : referentHolder? b = some (.node b.prod [.node "pbase" [.leaf y]]) := by
    have ends : isReferentStep e = true := by unfold isReferentStep; rw [one]
    unfold referentHolder?
    rw [kids]
    exact ite_eq_left ends
  have bound := withPlace_bound (prm := prm) (source := src) (act := act) (pr := b.prod) (Q := Q) scope fuel
  have ok : execRow r (withAtom prm src act rd.names (fuel + 1) a
      (fun _ => .finish (.ret []))) s [] = .ok t evs (Control.ret (P := Q) []) :=
    walk (fun _ => .finish (.ret [])) []
  rw [withAtom, kidsA] at ok
  split at ok
  · grind
  · grind
  · grind
  case h_5 => grind
  rename_i same
  simp only [List.cons.injEq, and_true] at same
  subst same
  rw [measure] at ok
  have same : s = t := by
    rcases length with rfl | rfl
    · simp only [borrow, holder] at ok
      rcases bound with stop | go
      · rw [stop] at ok; cases ok
      · rw [go] at ok
        obtain ⟨_, _, count⟩ := read_ran ok
        unfold withCount at count
        split at count <;> cases count
        rfl
    · simp only [holder] at ok
      rcases bound with stop | go
      · rw [stop] at ok; cases ok
      · rw [go] at ok
        obtain ⟨_, _, first⟩ := read_ran ok
        unfold withEntriesLength at first
        split at first
        · obtain ⟨_, _, last⟩ := read_ran first
          cases last
          rfl
        · cases first
  subst t
  exact ⟨Emptied.refl _, fun x k mem => (by simp at mem), fun _ _ at_ _ => at_⟩

/-- If the base already selected a range, its last step cannot be
a bare dereference. Its own element path is evaluated recursively. -/
private theorem ranged_last {above rest : List Tree} {step : Tree} {path : SPath} {j : Nat}
    (range : hasNode step.kids "range_tail" = true)
    (gives : stepsActs rd name depth j rest = some (as, path)) :
    ¬ (above ++ step :: rest).getLast?.any isReferentStep = true := by
  intro hit
  obtain ⟨l, last, yes⟩ := (Option.any_eq_true _ _).1 hit
  rw [List.getLast?_append] at last
  cases rest with
  | nil =>
    have eq : some step = some l := last
    cases eq
    unfold isReferentStep at yes
    split at yes
    · next _ kids =>
      rw [kids] at range
      simp [hasNode, Tree.prod] at range
    · cases yes
  | cons y ys =>
    rw [List.getLast?_cons_cons] at last
    cases got : (y :: ys).getLast? with
    | none => simp at got
    | some z =>
      rw [got] at last
      have eq : some z = some l := last
      rw [← Option.some.inj eq] at yes
      rw [(steps_shapes gives z (List.mem_of_getLast? got)).not_referent] at yes
      cases yes

private theorem fresh_count (keys : rd.key = prm.key src)
    (atoms : ∀ m < fuel, AtomWords Q r prm src act rd m) {run : RunBorrow} {made : RunSource}
    (borrow : runBorrow? b = some run) (formed : runActs rd name depth run (borrowOf b) = some (as, made))
    (ok : execRow r (withRunOf prm src act rd.names fuel run (withCount fun _ => .finish (.ret []))) s [] =
      .ok t evs (Control.ret (P := Q) [])) : ExchangeWords act s t as := by
  match fuel, atoms, ok with
  | 0, _, ok => rw [withRunOf, execRow] at ok; cases ok
  | 1, _, ok => rw [withRunOf, withPlace_zero, execRow] at ok; cases ok
  | m + 2, atoms, ok =>
    cases depth with
    | zero => rw [runActs] at formed; cases formed
    | succ depth =>
      obtain ⟨bs, q, ls, lo, us, hi, ty, form, parts, rfl⟩ := run_cases formed
      have ending : ∀ u base more, ExchangeWords act s u bs →
          execRow r (withEnds prm src act rd.names (m + 1) run.step run.lo run.hi
            (withCount fun _ => .finish (.ret [])) base) u more = .ok t evs (Control.ret (P := Q) []) →
          ExchangeWords act s t (bs ++ ls ++ us ++ form) := by
        intro u base more front after
        unfold withEnds at after
        obtain ⟨v, selected, _, both, last⟩ :=
          endpoints (atoms (m + 1) (Nat.lt_succ_self _)) parts.lower parts.upper after
        have same : v = t := by
          unfold withCount at last
          split at last <;> cases last
          rfl
        subst v
        rw [List.append_assoc bs ls us]
        exact (front.append both).append (forming parts.forms)
      have first := parts.base
      cases depth with
      | zero => rw [placeActs] at first; cases first
      | succ depth =>
        obtain ⟨x, root, path, kids, scope, ways⟩ := place_cases first
        obtain ⟨last, _, isBase, holds⟩ := run_borrow_parts borrow
        have baseKids : b.kids.dropLast = .node "pbase" [.leaf x] :: path := by
          rw [isBase] at kids
          exact kids
        have simple : BaseActs rd name root path bs q → ExchangeWords act s t (bs ++ ls ++ us ++ form) := by
          intro shape
          have source : runBorrow? (.node b.prod ((.node "pbase" [.leaf x] :: path) ++ [run.step])) = some run := by
            rw [← baseKids]
            have tree : Tree.node b.prod (b.kids.dropLast ++ [run.step]) = b := by
              obtain ⟨ys, eq⟩ := List.getLast?_eq_some_iff.1 last
              rw [eq, List.dropLast_concat, ← eq]
              cases b with
              | node => rfl
              | leaf => simp [Tree.kids] at eq
            rw [tree]
            exact borrow
          rw [withRunOf_base source shape.steps scope] at ok
          obtain ⟨u, h, _, more, _, front, next⟩ := base keys atoms (by omega : m ≤ m + 2) shape ok
          exact ending u h more front next
        rcases ways with ⟨fl, gives, own, direct, _⟩ | ⟨tok, step, rest, ys, eq, one, gives, acts, _, through, _⟩ |
          ⟨above, step, rest, _, _, _, _, eq, _, range, _, _, gives, _⟩
        · exact simple (.inl ⟨fl, gives, own, direct⟩)
        · exact simple (.inr ⟨tok, step, rest, ys, _, eq, one, gives, acts, through⟩)
        · have none_ : run.holder = none := by
            rw [holds, baseKids]
            refine ite_eq_right ?_
            change ¬ path.getLast?.any isReferentStep = true
            rw [eq]
            exact ranged_last (above := above) range gives
          rw [withRunOf, none_] at ok
          obtain ⟨u, kp, more, front, next⟩ := place_ran keys atoms (by omega : m ≤ m + 2) first ok
          exact ending u kp.borrowed more front next

theorem offset_length (keys : rd.key = prm.key src)
    (atoms : ∀ m < fuel, AtomWords Q r prm src act rd m) {how : MeasureRead}
    (measure : measured? prm src (.node pr ps) = some (b, how))
    (length : how = .elements ∨ how = .entries)
    (made : measureActs rd name depth (.node pr ps) b how = some as)
    (kidsA : a.kids = [.node pr ps]) (notBorrow : pr ≠ "borrow_expr")
    (walk : Walks (Q := Q) r s (withAtom prm src act rd.names (fuel + 1) a)
      (.gives t evs h)) : ExchangeWords act s t as := by
  cases borrow : runBorrow? b with
  | none => exact held_length measure length borrow made kidsA notBorrow walk
  | some run =>
    obtain ⟨_, _, _, formed, rfl⟩ := measureActs_run length borrow made
    have ok : execRow r (withAtom prm src act rd.names (fuel + 1) a
        (fun _ => .finish (.ret []))) s [] = .ok t evs (Control.ret (P := Q) []) :=
      walk (fun _ => .finish (.ret [])) []
    rw [withAtom, kidsA] at ok
    split at ok
    · grind
    · grind
    · grind
    case h_5 => grind
    rename_i same
    simp only [List.cons.injEq, and_true] at same
    subst same
    rw [measure] at ok
    rcases length with rfl | rfl
    · simp only [borrow] at ok
      exact observed rfl (fresh_count (evs := evs) keys atoms borrow formed ok)
    · simp only [run_unheld borrow] at ok
      cases ok

end Kernel.DescribeProof.ExchangeWords
