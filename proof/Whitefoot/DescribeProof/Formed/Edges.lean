module

public import Whitefoot.DescribeProof.Formed.Entered
public import Whitefoot.SourceStarts

/-!
# The edges of a point

The edges a point has number themselves apart, no two of them go to one point
of the machine, and each that goes to a point arrives at it as `Good` says,
not at the function's first point, and past no statement without a block but
from the statement or from past it (`symEdges_fine`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt}

/-- An edge from the point: where the point's statement runs and the edge
goes to a point of the machine, it arrives there. -/
def Leaves (f : SourceFn) (pt : SourcePt) (e : SymEdge σ) : Prop :=
  e.src = pt ∧ (Runnable f.body pt.pos → e.exit = none →
    Good f.body ((e.dst.pos, e.dst.phase), e.passed) ∧ e.dst.fn = pt.fn ∧
      (pt.caller = none → e.dst.caller = none) ∧ Later f.body ((e.dst.pos, e.dst.phase), e.passed) ∧
      Enters f.body pt.pos pt.phase e.dst.pos e.dst.phase)

/-- At most one edge, numbered `k`. -/
def One (f : SourceFn) (pt : SourcePt) (k : Nat) (es : List (SymEdge σ)) : Prop :=
  es = [] ∨ ∃ e, es = [e] ∧ e.k = k ∧ Leaves f pt e

/-- Edges numbered apart, each from the point, no two of which go to one
point of the machine. -/
def Fine (f : SourceFn) (pt : SourcePt) (es : List (SymEdge σ)) : Prop :=
  (es.map (·.k)).Nodup ∧ (∀ e ∈ es, Leaves f pt e) ∧
    ∀ e ∈ es, ∀ e' ∈ es, e.exit = none → e'.exit = none → e.dst = e'.dst → e.k = e'.k

/-- Each edge that goes to a point of the machine goes to one `T` holds of. -/
def To (T : SPos → Nat → Prop) (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, e.exit = none → T e.dst.pos e.dst.phase

/-- No edge of the first list goes where one of the second goes. -/
def Apart (es es' : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, ∀ e' ∈ es', e.exit = none → e'.exit = none → e.dst ≠ e'.dst

theorem apart_of {T T' : SPos → Nat → Prop} {es es' : List (SymEdge σ)} (h : To T es) (h' : To T' es')
    (no : ∀ pos phase, T pos phase → T' pos phase → False) : Apart es es' :=
  fun e he e' he' none1 none2 same => no _ _ (h e he none1) (by rw [same]; exact h' e' he' none2)

theorem to_nil {T : SPos → Nat → Prop} : To (σ := σ) T [] := fun _ h => by cases h

theorem to_flat {α : Type} {T : SPos → Nat → Prop} {l : List α} {F : α → List (SymEdge σ)}
    (each : ∀ x ∈ l, To T (F x)) : To T (l.flatMap F) := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  exact each x hx e he

/-- Where an edge from the point goes, if the point's statement runs. -/
def Goes (f : SourceFn) (pt : SourcePt) (q : Option Arrival) : Prop :=
  ∀ a, q = some a → Runnable f.body pt.pos →
    Good f.body a ∧ Later f.body a ∧ Enters f.body pt.pos pt.phase a.1.1 a.1.2

theorem one_nil {k : Nat} : One (σ := σ) f pt k [] := .inl rfl

theorem fine_nil : Fine (σ := σ) f pt [] := ⟨by simp, by simp, by simp⟩

theorem fine_of_one {k : Nat} {es : List (SymEdge σ)} (h : One f pt k es) : Fine f pt es := by
  rcases h with rfl | ⟨e, rfl, _, leaves⟩
  · exact fine_nil
  · refine ⟨by simp, by simpa using leaves, fun x hx y hy _ _ _ => ?_⟩
    rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]

theorem fine_two {a b : Nat} {es es' : List (SymEdge σ)} (ne : a ≠ b) (h : One f pt a es)
    (h' : One f pt b es') (apart : Apart es es') : Fine f pt (es ++ es') := by
  rcases h with rfl | ⟨e, rfl, ka, leaves⟩
  · simpa using fine_of_one h'
  · rcases h' with rfl | ⟨e', rfl, kb, leaves'⟩
    · rw [List.append_nil]
      exact fine_of_one (.inr ⟨e, rfl, ka, leaves⟩)
    · have two : ∀ x ∈ [e] ++ [e'], x = e ∨ x = e' := by simp
      refine ⟨by simp [ka, kb, ne], fun x hx => ?_, fun x hx y hy none1 none2 same => ?_⟩
      · rcases two x hx with rfl | rfl
        · exact leaves
        · exact leaves'
      · have here := apart e List.mem_cons_self e' List.mem_cons_self
        rcases two x hx with rfl | rfl <;> rcases two y hy with rfl | rfl
        · rfl
        · exact absurd same (here none1 none2)
        · exact absurd same.symm (here none2 none1)
        · rfl

theorem fine_arms {α : Type} (n : Nat) (l : List α) (F : α × Nat → List (SymEdge σ))
    (one : ∀ x k, One f pt k (F (x, k))) (onto : ∀ x k, To (Onto pt.pos n k) (F (x, k))) :
    Fine f pt (l.zipIdx.flatMap F) := by
  have all : ∀ (l : List α) (n : Nat), ((((l.zipIdx n).flatMap F).map (·.k)).Nodup ∧
      ∀ e ∈ (l.zipIdx n).flatMap F, Leaves f pt e) ∧ ∀ e ∈ (l.zipIdx n).flatMap F, n ≤ e.k := by
    intro l
    induction l with
    | nil => intro n; exact ⟨⟨by simp, by simp⟩, by simp⟩
    | cons x rest ih =>
      intro n
      obtain ⟨⟨nodup, leaves⟩, above⟩ := ih (n + 1)
      simp only [List.zipIdx_cons, List.flatMap_cons]
      rcases one x n with h | ⟨e, h, k, le⟩
      · rw [h, List.nil_append]
        exact ⟨⟨nodup, leaves⟩, fun e he => by have := above e he; omega⟩
      · rw [h, List.singleton_append]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun mem => ?_, nodup⟩
          obtain ⟨e', mem', same⟩ := List.mem_map.1 mem
          have := above e' mem'
          omega
        · intro e' he
          rcases List.mem_cons.1 he with rfl | he
          · exact le
          · exact leaves e' he
        · intro e' he
          rcases List.mem_cons.1 he with rfl | he
          · omega
          · have := above e' he; omega
  have into : ∀ e ∈ l.zipIdx.flatMap F, e.exit = none → Onto pt.pos n e.k e.dst.pos e.dst.phase := by
    intro e he none1
    obtain ⟨⟨x, k⟩, _, he⟩ := List.mem_flatMap.1 he
    have here := onto x k e he none1
    rcases one x k with h | ⟨e0, h, ke, _⟩
    · rw [h] at he
      cases he
    · rw [h] at he
      cases List.mem_singleton.1 he
      rw [ke]
      exact here
  exact ⟨(all l 0).1.1, (all l 0).1.2, fun e he e' he' none1 none2 same =>
    onto_same (into e he none1) (by rw [same]; exact into e' he' none2)⟩

theorem one_flat {α : Type} {k : Nat} {l : List α} {F : α → List (SymEdge σ)} (short : l.length ≤ 1)
    (one : ∀ x ∈ l, One f pt k (F x)) : One f pt k (l.flatMap F) := by
  match l, short, one with
  | [], _, _ => exact one_nil
  | [x], _, one => simpa using one x List.mem_cons_self

theorem one_map {k : Nat} {es : List (SymEdge σ)} (g : SymEdge σ → SymEdge σ)
    (keeps : ∀ e, (g e).src = e.src ∧ (g e).k = e.k ∧ (g e).dst = e.dst ∧ (g e).passed = e.passed ∧
      (g e).exit = e.exit)
    (h : One f pt k es) : One f pt k (es.map g) := by
  rcases h with rfl | ⟨e, rfl, ke, src, leaves⟩
  · exact one_nil
  · obtain ⟨a, b, c, d, x⟩ := keeps e
    refine .inr ⟨g e, rfl, b ▸ ke, a ▸ src, fun run none' => ?_⟩
    rw [c, d]
    exact leaves run (x ▸ none')

theorem goes_lit {q : SPos} {phase : Nat}
    (run : Runnable f.body pt.pos → Runnable f.body q ∧ Enters f.body pt.pos pt.phase q phase)
    (zero : phase ≠ 0) (one : phase = emptyBodyPhase → prodAt f.body q ≠ some "loop_stmt")
    (two : phase = 2 → prodAt f.body q ≠ some "for_stmt") (five : phase ≠ 5) :
    Goes f pt (some ((q, phase), [])) := by
  intro a h here
  cases h
  exact ⟨⟨(entryLoop_none zero one two five).symm, (run here).1, fun _ h => by cases h⟩, later_phase zero, (run here).2⟩

/-- A phase of the point's own statement that no walk enters. -/
theorem goes_own {phase : Nat} (zero : phase ≠ 0) (one : phase ≠ 1) (two : phase ≠ 2)
    (five : phase ≠ 5) (six : phase ≠ 6) : Goes f pt (some ((pt.pos, phase), [])) :=
  goes_lit (fun run => ⟨run, enters_own five six⟩) zero (fun e => absurd e one) (fun e => absurd e two) five

/-- After a site's last join. -/
theorem goes_six (joins : pt.phase = 5) : Goes f pt (some ((pt.pos, 6), [])) :=
  goes_lit (fun run => ⟨run, by rw [joins]; exact enters_six⟩) (by decide)
    (fun e => by simp [emptyBodyPhase] at e) (fun e => by cases e) (by decide)

theorem one_mk {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} (goes : Goes f pt q) :
    One f pt k (mkEdge f pt established k q acts call owns) := by
  unfold mkEdge
  cases q with
  | none => exact one_nil
  | some a =>
    simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil]
    generalize h : throughCompletion f.body pt.pos pt.phase a = t
    obtain ⟨⟨pos, phase⟩, passed⟩ := t
    have good : Runnable f.body pt.pos → Good f.body ((pos, phase), passed) ∧
        Later f.body ((pos, phase), passed) ∧ Enters f.body pt.pos pt.phase pos phase := by
      intro run
      unfold throughCompletion at h
      split at h
      · cases h
        exact goes_own (f := f) (pt := pt) (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl run
      · subst h
        exact goes _ rfl run
    cases call with
    | none => exact .inr ⟨_, rfl, rfl, rfl, fun run _ => ⟨(good run).1, rfl, fun _ => rfl, (good run).2⟩⟩
    | some c => exact .inr ⟨_, rfl, rfl, rfl, fun run _ => ⟨(good run).1, rfl, fun _ => rfl, (good run).2⟩⟩

theorem to_mk {T : SPos → Nat → Prop} {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {call : Option (SymCall σ)} {owns : List (String × String)}
    (goes : ∀ a, q = some a → T (throughCompletion f.body pt.pos pt.phase a).1.1
      (throughCompletion f.body pt.pos pt.phase a).1.2) :
    To T (mkEdge f pt established k q acts call owns) := by
  intro e mem _
  unfold mkEdge at mem
  cases q with
  | none => simp at mem
  | some a =>
    have here := goes a rfl
    simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at mem
    generalize throughCompletion f.body pt.pos pt.phase a = t at mem here
    obtain ⟨⟨pos, phase⟩, passed⟩ := t
    cases call with
    | none =>
      dsimp only at mem
      rw [mem]
      exact here
    | some c =>
      dsimp only at mem
      rw [mem]
      exact here

theorem goes_none : Goes f pt none := fun _ h => by cases h

theorem runnable_odd {body : List Tree} {q : SPos} (runs : Runnable body q) : q.length % 2 = 1 := by
  obtain ⟨s, at', _⟩ := runs
  exact stmtAt_length _ _ _ at'

theorem goes_after {q : SPos} (runs : Runnable f.body q) (under : q <+: pt.pos) :
    Goes f pt (followingWith f.body q) :=
  fun _ h run => ⟨following_good runs h, following_later runs h,
    enters_following run under (runnable_odd runs) h⟩

theorem goes_into {q : SPos} {k : Nat} (runs : Runnable f.body q) (under : q <+: pt.pos) :
    Goes f pt (enterWith f.body q k) :=
  fun _ h run => ⟨enter_good (runnable_odd runs) h, enter_later runs h,
    enters_entering run under (runnable_odd runs) h⟩

theorem goes_next : Goes f pt (followingWith f.body pt.pos) :=
  fun a h run => goes_after run List.prefix_rfl a h run

theorem goes_enter {k : Nat} : Goes f pt (enterWith f.body pt.pos k) :=
  fun a h run => goes_into run List.prefix_rfl a h run

theorem goes_through {a : Arrival} (goes : Goes f pt (some a)) :
    Goes f pt (some (throughCompletion f.body pt.pos pt.phase a)) := by
  unfold throughCompletion
  split
  · exact goes_own (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact goes

/-- An edge of a test, to a block of its statement or past it. -/
theorem goes_test {s : Tree} {next : Option Arrival} {k : Nat} (goes : Goes f pt next) :
    Goes f pt (testEdge f.body pt.pos s next k) := by
  unfold testEdge
  split
  · exact goes_enter
  · exact goes

/-- Where the row that makes a test goes: on along the edge, or to the row
that takes the edge. -/
theorem goes_target {s : Tree} {established : List String} {k : Nat} {target : Option Arrival}
    (goes : Goes f pt target) :
    Goes f pt (testTarget posInfo f pt.pos pt.phase established s k target) := by
  unfold testTarget
  cases target with
  | none => exact goes_none
  | some t =>
    simp only [Option.map_some]
    split
    · exact goes_through goes
    · refine goes_own ?_ ?_ ?_ ?_ ?_ <;> unfold leavePhase <;> omega

theorem goes_mapped {q : Option Arrival} {phase : Nat} (zero : phase ≠ 0) (one : phase ≠ 1)
    (two : phase ≠ 2) (five : phase ≠ 5) (six : phase ≠ 6) :
    Goes f pt (q.map fun _ => ((pt.pos, phase), [])) := by
  cases q with
  | none => exact goes_none
  | some _ => exact goes_own zero one two five six

theorem goes_or {q : Option Arrival} {r : Unit → Option Arrival} (goes : Goes f pt q)
    (goes' : Goes f pt (r ())) : Goes f pt (q.orElse r) := by
  cases q with
  | none => exact goes'
  | some _ => exact goes

theorem goes_entered {k : Nat} {a : Arrival} (h : enterWith f.body pt.pos k = some a) :
    Goes f pt (some a) := h ▸ goes_enter

theorem goes_resume {q : Option Arrival} (notLoop : prodAt f.body pt.pos ≠ some "loop_stmt")
    (goes : Goes f pt q) : Goes f pt (q.map (stmtContinuation posInfo f pt.pos)) := by
  intro a h run
  cases q with
  | none => cases h
  | some b =>
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    unfold stmtContinuation
    split
    · exact goes b rfl run
    · exact goes_lit (f := f) (pt := pt) (phase := 1)
        (fun run => ⟨run, enters_own (by decide) (by decide)⟩) (by decide) (fun _ => notLoop)
        (fun e => by cases e) (by decide) _ rfl run

theorem goes_again (notLoop : prodAt f.body pt.pos ≠ some "loop_stmt") :
    Goes f pt (some ((pt.pos, 1), [])) :=
  goes_lit (fun run => ⟨run, enters_own (by decide) (by decide)⟩) (by decide) (fun _ => notLoop)
    (fun e => by cases e) (by decide)

theorem goes_header (counted : prodAt f.body pt.pos = some "for_stmt") :
    Goes f pt (some ((pt.pos, 2), [.header pt.pos])) := by
  intro a h run
  cases h
  refine ⟨⟨?_, run, fun _ _ => rfl⟩, later_phase (by decide), enters_own (p := 2) (by decide) (by decide)⟩
  simp [headerOf, entryLoop, counted]

/-- The loop a `break` or `continue` leaves or continues is a statement that
runs. -/
theorem enclosingLoop_runs {body : List Tree} {pos q : SPos} {label : Option String}
    (h : enclosingLoop body pos label = some q) : Runnable body q := by
  unfold enclosingLoop at h
  have := List.find?_some h
  revert this
  cases eq : stmtAt body q with
  | none => simp
  | some s =>
    intro this
    refine ⟨s, eq, fun inv => ?_⟩
    simp [inv] at this

theorem enclosingInit_runs {body : List Tree} {pos q : SPos} {x : String}
    (h : enclosingInit body pos = some (q, x)) : Runnable body q := by
  unfold enclosingInit at h
  obtain ⟨_, q', _, _, found, _⟩ := List.findSome?_eq_some_iff.1 h
  revert found
  cases eq : stmtAt body q' with
  | none => simp
  | some s =>
    intro found
    dsimp only at found
    split at found
    · rename_i v _ _ value _
      cases found
      refine ⟨s, eq, fun inv => ?_⟩
      simp [valueForm?, inv] at value
    · cases found

theorem enclosing_under {pos q : SPos} (h : q ∈ enclosing pos) : q <+: pos := by
  unfold enclosing at h
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 h
  exact List.take_prefix _ _

theorem enclosingLoop_under {body : List Tree} {pos q : SPos} {label : Option String}
    (h : enclosingLoop body pos label = some q) : q <+: pos := by
  unfold enclosingLoop at h
  exact enclosing_under (List.mem_of_find?_eq_some h)

theorem enclosingInit_under {body : List Tree} {pos q : SPos} {x : String}
    (h : enclosingInit body pos = some (q, x)) : q <+: pos := by
  unfold enclosingInit at h
  obtain ⟨before, q', after, split, found, _⟩ := List.findSome?_eq_some_iff.1 h
  have mem : q' ∈ enclosing pos := by rw [split]; simp
  revert found
  cases eq : stmtAt body q' with
  | none => simp
  | some s =>
    intro found
    dsimp only at found
    split at found
    · cases found
      exact enclosing_under mem
    · cases found

theorem goes_update {q : SPos} (runs : Runnable f.body q) (under : q <+: pt.pos) :
    Goes f pt (some ((q, 3), [])) :=
  goes_lit (fun run => ⟨runs, enters_phase run under (runnable_odd runs) (by decide) (by decide)⟩) (by decide)
    (fun e => by simp [emptyBodyPhase] at e)
    (fun e => by cases e) (by decide)

theorem goes_delivered :
    Goes f pt ((enclosingInit f.body pt.pos).bind fun (q, _) => followingWith f.body q) := by
  intro a h run
  cases init : enclosingInit f.body pt.pos with
  | none => simp [init] at h
  | some qx =>
    obtain ⟨q, x⟩ := qx
    simp only [init, Option.bind_some] at h
    exact goes_after (enclosingInit_runs init) (enclosingInit_under init) a h run

theorem goes_siteKey {ss : List Tree} {j : JoinSite} {n : Nat} (h : siteKey ss j = some n) :
    n ≤ ss.length := by
  cases j with
  | blockEnd => simp [siteKey] at h
  | before j =>
    obtain ⟨le, s, at', _⟩ := first_some _ _ _ h
    rw [List.getElem?_drop] at at'
    have := (List.getElem?_eq_some_iff.1 at').1
    omega

theorem goes_joined {ss : List Tree} {key : Option Nat} (joined : pt.phase = 6)
    (block : blockAt f.body pt.pos.dropLast = some ss) (valid : ∀ n, key = some n → n ≤ ss.length)
    (after : ∀ n, key = some n → pt.pos.getLast?.getD 0 < n)
    (only : ∀ n, JoinIndex f.body pt.pos.dropLast (pt.pos.getLast?.getD 0) n → n = key.getD ss.length) :
    Goes f pt (joinTarget f.body pt.pos.dropLast ss key) := by
  intro a h run
  have later := joinTarget_later run block valid after h
  have odd := runnable_odd run
  have even : pt.pos.dropLast.length % 2 = 0 := by
    simp only [List.length_dropLast]
    omega
  have enters := enters_joined even only h
  rw [← last_split (q := pt.pos) (by intro e; simp [e] at odd)] at enters
  exact ⟨joinTarget_good even block valid h, later, by rw [joined]; exact enters⟩

/-- The next join of a chain is not its first. -/
theorem goes_chain {ss : List Tree} {key : Option Nat} {i x j : Nat} {rest : List Nat} (joins : pt.phase = 5)
    (here : i = pt.pos.getLast?.getD 0)
    (block : blockAt f.body pt.pos.dropLast = some ss)
    (chain : (joinsAt f.body pt.pos.dropLast ss key).dropWhile (· != i) = x :: j :: rest) :
    Goes f pt (some ((pt.pos.dropLast ++ [j], 5), [])) := by
  intro a h run
  cases h
  obtain ⟨s, at', _⟩ := run
  have odd := stmtAt_length _ _ _ at'
  have even : pt.pos.dropLast.length % 2 = 0 := by
    simp only [List.length_dropLast]; omega
  have split := List.takeWhile_append_dropWhile (p := (· != i))
    (l := joinsAt f.body pt.pos.dropLast ss key)
  rw [chain] at split
  have mem : j ∈ joinsAt f.body pt.pos.dropLast ss key := by
    rw [← split]; simp
  have notHead : (joinsAt f.body pt.pos.dropLast ss key).head? ≠ some j := by
    have nodup := joinsAt_nodup f.body pt.pos.dropLast ss key
    rw [← split] at nodup ⊢
    obtain ⟨_, two, apart⟩ := List.nodup_append.1 nodup
    cases before : (joinsAt f.body pt.pos.dropLast ss key).takeWhile (· != i) with
    | nil =>
      simp only [List.nil_append, List.head?_cons, ne_eq, Option.some.injEq]
      intro same
      rw [List.nodup_cons] at two
      exact two.1 (by rw [same]; exact List.mem_cons_self)
    | cons y more =>
      simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
      intro same
      exact apart y (by rw [before]; exact List.mem_cons_self) j (by simp) same
  have first : i ∈ joinsAt f.body pt.pos.dropLast ss key := by
    have is := List.head?_dropWhile_not (· != i) (joinsAt f.body pt.pos.dropLast ss key)
    rw [chain] at is
    have is : x = i := by simpa using is
    rw [← split, ← is]
    simp
  have enters := enters_chain block first mem
  rw [here, ← last_split (q := pt.pos) (by intro e; simp [e] at odd)] at enters
  refine ⟨⟨?_, joinsAt_runnable even block mem, fun _ h => by cases h⟩, later_phase (by decide),
    by rw [joins]; exact enters⟩
  have five : (5 : Nat) ≠ emptyBodyPhase := by decide
  have other : ¬(joinsAt f.body pt.pos.dropLast ss (firstRunnable ss 0)).head? = some j := by
    intro head
    have := joinsAt_key mem (List.mem_of_head? head)
    exact notHead (this ▸ head)
  simp only [headerOf, List.findSome?_nil, entryLoop, show (5 : Nat) ≠ 2 by decide,
    show (5 : Nat) ≠ 0 by decide, five, false_and, ite_false, List.dropLast_concat, block,
    List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some, false_or,
    other, and_false]

theorem testKind_cases {s : Tree} {t : String} (h : testKind? s = some t) :
    t = "if_stmt" ∨ t = "match_stmt" := by
  unfold testKind? at h
  split at h <;> cases h <;> simp

theorem not_loop {s : Tree} {d : String} (prod : prodAt f.body pt.pos = some s.prod)
    (h : (testKind? s).getD s.prod = d) (ne : d ≠ "loop_stmt") :
    prodAt f.body pt.pos ≠ some "loop_stmt" := by
  rw [prod]
  intro e
  simp only [Option.some.injEq] at e
  have none' : testKind? s = none := by simp [testKind?, valueForm?, e]
  rw [none', Option.getD_none, e] at h
  exact ne h.symm

/-- The point the guard's call is made at: no walk of a counted loop is there. -/
theorem goes_guard {s : Tree} (prod : prodAt f.body pt.pos = some s.prod)
    (h : (testKind? s).getD s.prod = "atomic_stmt") : Goes f pt (some ((pt.pos, 2), [])) :=
  goes_lit (fun run => ⟨run, enters_own (by decide) (by decide)⟩) (by decide)
    (fun e => by simp [emptyBodyPhase] at e)
    (fun _ e => by
      rw [prod] at e
      simp only [Option.some.injEq] at e
      have none' : testKind? s = none := by simp [testKind?, valueForm?, e]
      rw [none', Option.getD_none, e] at h
      exact absurd h (by decide)) (by decide)

theorem is_for {s : Tree} (prod : prodAt f.body pt.pos = some s.prod)
    (h : (testKind? s).getD s.prod = "for_stmt") : prodAt f.body pt.pos = some "for_stmt" := by
  cases kind : testKind? s with
  | none => rw [kind, Option.getD_none] at h; rw [prod, h]
  | some t =>
    rw [kind, Option.getD_some] at h
    rcases testKind_cases kind with e | e <;> rw [e] at h <;> simp at h

theorem leavesVia_cases {prm : RowParams} {s : Tree} {taken : List String} {p : Nat}
    (h : leavesVia prm f s pt taken = some p) :
    p = 13 ∨ p = 14 ∨ p = 9 ∨ p = 4 ∨ p = 12 := by
  unfold leavesVia routeReturn at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; simp; done)
    | (simp at h; done)

/-- Where an edge to a later phase of the statement goes. -/
theorem later_own {body : List Tree} {pos : SPos} {phase p : Nat} (zero : p ≠ 0) (five : p ≠ 5) :
    LaterPhase pos (throughCompletion body pos phase ((pos, p), [])).1.1
      (throughCompletion body pos phase ((pos, p), [])).1.2 := by
  unfold throughCompletion
  split
  · exact ⟨rfl, by simp, by simp⟩
  · exact ⟨rfl, zero, five⟩

set_option maxHeartbeats 2000000 in
theorem stmtEdges_fine (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree)
    (rd : ActReads σ) (fuel : Nat) (prod : prodAt f.body pt.pos = some s.prod)
    (binds : ∀ t x ck, stmtAt f.body pt.pos = some t → spawnBinding? t = some (x, ck) →
      ∃ ck', spawnBinding? s = some (x, ck')) :
    Fine f pt (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNext : Goes f pt next := goes_next
  have hEdge : ∀ (k : Nat) q acts call owns, Goes f pt q → One f pt k (edge k q acts call owns) :=
    fun _ _ _ _ _ h => one_mk h
  have hWith : ∀ est (k : Nat) q dc after, Goes f pt q →
      One f pt k (callEdgeWith est k q dc after) := by
    intro est k q dc after h
    simp only [callEdgeWith]
    split
    · exact one_mk h
    · exact one_nil
  have hCall : ∀ (k : Nat) q dc after, Goes f pt q → One f pt k (callEdge k q dc after) :=
    fun k q dc after h => hWith [] k q dc after h
  -- Where the edges that go somewhere go.
  obtain ⟨s1, there⟩ : ∃ s1, stmtAt f.body pt.pos = some s1 := by
    unfold prodAt at prod
    cases eq : stmtAt f.body pt.pos with
    | none => simp [eq] at prod
    | some s1 => exact ⟨s1, rfl⟩
  have hWithTo : ∀ (T : SPos → Nat → Prop) est (k : Nat) q dc after,
      (∀ a, q = some a → T (throughCompletion f.body pt.pos pt.phase a).1.1
        (throughCompletion f.body pt.pos pt.phase a).1.2) → To T (callEdgeWith est k q dc after) := by
    intro T est k q dc after h
    simp only [callEdgeWith]
    split
    · exact to_mk h
    · exact to_nil
  have nextPast : ∀ a, next = some a →
      Past pt.pos (throughCompletion f.body pt.pos pt.phase a).1.1
        (throughCompletion f.body pt.pos pt.phase a).1.2 := by
    intro a h
    rw [stays there (.inl h)]
    exact next_past there h
  have hOnEdge : ∀ est (k : Nat), Goes f pt (onEdge est k) := by
    intro est k
    simp only [onEdge]
    exact goes_target (goes_test hNext)
  have hOnto : ∀ est (k : Nat) a, onEdge est k = some a →
      Onto pt.pos (blocksOf s).length k (throughCompletion f.body pt.pos pt.phase a).1.1
        (throughCompletion f.body pt.pos pt.phase a).1.2 := by
    intro est k a h
    simp only [onEdge] at h
    exact target_onto there h
  have twoWays : ∀ pos phase, Onto pt.pos (blocksOf s).length 0 pos phase →
      Onto pt.pos (blocksOf s).length 1 pos phase → False :=
    fun _ _ h h' => absurd (onto_same h h') (by decide)
  have hBranchCalls : ∀ dc after after', Apart (callEdge 0 (onEdge [] 0) dc after)
      (callEdge 1 (onEdge [] 1) dc after') :=
    fun dc after after' => apart_of (hWithTo _ [] 0 _ dc after (hOnto [] 0))
      (hWithTo _ [] 1 _ dc after' (hOnto [] 1)) twoWays
  have hCounted : ∀ acts acts', Apart (edge 0 (onEdge [] 0) acts none []) (edge 1 (onEdge [] 1) acts' none []) :=
    fun _ _ => apart_of (to_mk (hOnto [] 0)) (to_mk (hOnto [] 1)) twoWays
  have hBranches : ∀ acts c, Fine f pt (branches acts c) := by
    intro acts c
    exact fine_two (a := 0) (b := 1) (by decide) (hEdge _ _ _ _ _ (hOnEdge _ _))
      (hEdge _ _ _ _ _ (hOnEdge _ _)) (hCounted _ _)
  have hArmsTo : ∀ est (k : Nat) dc after,
      To (Onto pt.pos (blocksOf s).length k) (callEdgeWith est k (onEdge est k) dc after) :=
    fun est k dc after => hWithTo _ est k _ dc after (hOnto est k)
  have hArms : ∀ acts after v m, Fine f pt (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    exact fine_arms (blocksOf s).length _ _ (fun _ _ => one_mk (hOnEdge _ _)) (fun _ k => to_mk (hOnto _ k))
  have short : returned.length ≤ 1 := by
    simp only [returned, List.length_map]
    cases leavesVia prm f s pt (takenAt prm src f.name f.body s pt.pos pt.phase) <;> simp
  have hReturned : ∀ x ∈ returned, Goes f pt (some x.1) := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    rcases leavesVia_cases via with h | h | h | h | h <;> subst h <;>
      exact goes_own (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEnding : ∀ (k : Nat) acts call, One f pt k (ending k acts call) := by
    intro k acts call
    simp only [ending]
    cases exitValue with
    | none => exact one_nil
    | some x =>
      exact .inr ⟨_, rfl, rfl, rfl, fun _ h => by cases h⟩
  have hReturning : ∀ (k : Nat) acts, One f pt k (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact one_flat short fun x hx => hEdge _ _ _ _ _ (hReturned x hx)
  have hReturningCall : ∀ (k : Nat) dc after, One f pt k (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact one_nil
    · exact one_flat short fun x hx => hCall _ _ _ _ (hReturned x hx)
  have returnedLater : ∀ x ∈ returned, ∀ a, some x.1 = some a →
      LaterPhase pt.pos (throughCompletion f.body pt.pos pt.phase a).1.1
        (throughCompletion f.body pt.pos pt.phase a).1.2 := by
    intro x hx a h
    cases h
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    rcases leavesVia_cases via with h | h | h | h | h <;> subst h <;>
      exact later_own (by decide) (by decide)
  have endingLater : ∀ (k : Nat) acts call, To (LaterPhase pt.pos) (ending k acts call) := by
    intro k acts call e he none1
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    cases none1
  have hNextReturn : ∀ acts acts', Apart (edge 0 next acts none []) (returning 1 acts') := by
    intro acts acts'
    refine apart_of (T' := LaterPhase pt.pos) (to_mk nextPast) ?_ fun _ _ => past_later
    simp only [returning]
    split
    · exact endingLater _ _ _
    · exact to_flat fun x hx => to_mk (returnedLater x hx)
  have hNextReturnCall : ∀ dc after after',
      Apart (callEdge 0 next dc after) (returningCall 1 dc after') := by
    intro dc after after'
    refine apart_of (T' := LaterPhase pt.pos) (hWithTo _ [] 0 _ dc after nextPast) ?_ fun _ _ => past_later
    simp only [returningCall]
    split
    · split
      · exact endingLater _ _ _
      · exact to_nil
    · exact to_flat fun x hx => hWithTo _ [] 1 _ dc _ (returnedLater x hx)
  have hObject : ∀ q e name holder after, Goes f pt q → One f pt 0 (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · exact one_map _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (hEdge _ _ _ _ _ h)
      · exact one_nil
    · exact one_nil
  have hStart : ∀ q e, Goes f pt q → One f pt 0 (startEdge q e) := by
    intro q e h
    simp only [startEdge]
    split
    · exact one_map _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (hEdge _ _ _ _ _ h)
    · exact one_nil
  have hSite : ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) →
      blockAt f.body pt.pos.dropLast = some ss ∧ chain = joinsAt f.body pt.pos.dropLast ss key ∧
        (∀ n, key = some n → n ≤ ss.length) ∧ (∀ n, key = some n → pt.pos.getLast?.getD 0 < n) ∧
        ∀ n, JoinIndex f.body pt.pos.dropLast (pt.pos.getLast?.getD 0) n → n = key.getD ss.length := by
    intro x ck chain key ss h
    simp only [site] at h
    split at h
    · rename_i x' ck' ss' bound block
      cases h
      refine ⟨block, rfl, fun n hn => goes_siteKey hn, fun n hn => siteKey_after hn, ?_⟩
      rintro n ⟨ss1, key1, block1, mem, rfl⟩
      rw [block] at block1
      cases block1
      obtain ⟨t, x1, ck1, at1, bound1, keyed⟩ := mem_joinsAt mem
      have odd := stmtAt_length _ _ _ there
      have even : pt.pos.dropLast.length % 2 = 0 := by
        rw [List.length_dropLast]
        omega
      have at2 : stmtAt f.body pt.pos = some t := by
        rw [last_split (q := pt.pos) (by intro e; simp [e] at odd), stmtAt_snoc _ _ _ even, block]
        exact at1
      obtain ⟨ck2, bound2⟩ := binds t x1 ck1 at2 bound1
      rw [bound] at bound2
      cases bound2
      rw [keyed]
    · cases h
  have hApart : ∀ es, apart = some es → One f pt 0 es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact one_nil
        | exact hEdge _ _ _ _ _ hNext
        | split
        | (dsimp only)
    · cases h
  have hDiscarding : ∀ c, Goes f pt (discarding c) := by
    intro c
    simp only [discarding]
    cases callOf prm src (.node "expr" [c]) with
    | none => exact goes_none
    | some called =>
      obtain ⟨g, args⟩ := called
      show Goes f pt ((prm.discarded pt g).bind fun _ => next.map fun _ => ((pt.pos, discardPhase), []))
      cases prm.discarded pt g with
      | none => exact goes_none
      | some _ => exact goes_mapped (by decide) (by decide) (by decide) (by decide) (by decide)
  have hJoined : pt.phase = 6 → ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) →
      Goes f pt (joinTarget f.body pt.pos.dropLast ss key) := by
    intro joined x ck chain key ss h
    obtain ⟨block, _, valid, after, only⟩ := hSite x ck chain key ss h
    exact goes_joined joined block valid after only
  have hChain : pt.phase = 5 → ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) → ∀ y j rest,
      chain.dropWhile (· != pt.pos.getLast?.getD 0) = y :: j :: rest →
        Goes f pt (some ((pt.pos.dropLast ++ [j], 5), [])) := by
    intro joins x ck chain key ss h y j rest dropped
    obtain ⟨block, same, _⟩ := hSite x ck chain key ss h
    subst same
    exact goes_chain joins rfl block dropped
  have resumeGoes : prodAt f.body pt.pos ≠ some "loop_stmt" → Goes f pt resume :=
    fun h => goes_resume h hNext
  have againGoes : prodAt f.body pt.pos ≠ some "loop_stmt" → Goes f pt again := fun h => goes_again h
  have hAlone : prodAt f.body pt.pos ≠ some "loop_stmt" → ∀ dc c, Goes f pt (alone dc c) := by
    intro h dc c
    simp only [alone]
    split
    · exact goes_or (hDiscarding c) (resumeGoes h)
    · exact goes_own (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hNext
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact fine_of_one (hEdge _ _ _ _ _ (goes_test hNext))
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  -- Each branch is a few matches around edges of the shapes above.
  all_goals
    with_reducible repeat' first
      | exact fine_nil
      | exact one_nil
      | exact hBranches _ _
      | exact hArms _ _ _ _
      | (refine fine_arms (blocksOf s).length _ _ (fun _ _ => hWith _ _ _ _ _ (hOnEdge _ _))
          (fun _ _ => hArmsTo _ _ _ _))
      | (refine fine_two (a := 0) (b := 1) (by decide) ?_ ?_ ?_)
      | exact hBranchCalls _ _ _
      | exact hCounted _ _
      | exact hNextReturn _ _
      | exact hNextReturnCall _ _ _
      | exact hEnding _ _ _
      | exact hReturning _ _
      | exact hReturningCall _ _ _
      | (refine hEdge _ _ _ _ _ ?_)
      | (refine hCall _ _ _ _ ?_)
      | (refine hObject _ _ _ _ _ ?_)
      | (refine hStart _ _ ?_)
      | exact hNext
      | exact hOnEdge _ _
      | exact hAlone (not_loop prod (by first | assumption | (subst_vars; assumption)) (by decide)) _ _
      | exact goes_enter
      | exact goes_none
      | exact resumeGoes (not_loop prod (by first | assumption | (subst_vars; assumption)) (by decide))
      | exact againGoes (not_loop prod (by first | assumption | (subst_vars; assumption)) (by decide))
      | exact goes_own (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact goes_guard prod (by first | assumption | (subst_vars; assumption))
      | exact goes_six (by first | assumption | (subst_vars; assumption))
      | exact goes_header (is_for prod (by first | assumption | (subst_vars; assumption)))
      | exact goes_entered (by assumption)
      | exact goes_after (enclosingLoop_runs (by assumption)) (enclosingLoop_under (by assumption))
      | exact goes_into (enclosingLoop_runs (by assumption)) (enclosingLoop_under (by assumption))
      | exact goes_update (enclosingLoop_runs (by assumption)) (enclosingLoop_under (by assumption))
      | exact goes_after (enclosingInit_runs (by assumption)) (enclosingInit_under (by assumption))
      | exact goes_resume (not_loop prod (by first | assumption | (subst_vars; assumption)) (by decide))
          (goes_after (enclosingInit_runs (by assumption)) (enclosingInit_under (by assumption)))
      | exact goes_delivered
      | exact hApart _ rfl
      | exact fine_of_one (hApart _ rfl)
      | exact hJoined (by first | assumption | (subst_vars; assumption)) _ _ _ _ _ rfl
      | exact hChain (by first | assumption | (subst_vars; assumption)) _ _ _ _ _ rfl _ _ _ (by assumption)
      | split
      | (dsimp only)
      | apply fine_of_one

theorem listEdges_fine (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    Fine f pt (listEdges prm sp src f pt rd fuel es i second) := by
  refine fine_of_one (k := 0) ?_
  unfold listEdges
  extract_lets nm value
  have after : Goes f pt (some ((pt.pos, afterListed es.length i), [])) := by
    refine goes_own ?_ ?_ ?_ ?_ ?_ <;> unfold afterListed <;> split <;> omega
  have hValue : ∀ rd e leaves, One f pt 0 (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · exact one_mk after
      · exact one_nil
    · split
      · exact one_map _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (one_mk after)
      · exact one_nil
    · exact one_nil
    · split
      · exact one_mk after
      · exact one_nil
  split
  · exact one_nil
  · split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact one_mk (goes_own (by omega) (by omega) (by omega) (by omega) (by omega))
        · exact one_nil

theorem partMove_prod {scope : List (String × String)} {s : Tree} {m : PartMove}
    (h : partMove? scope s = some m) : m.stmt.prod = s.prod := by
  unfold partMove? at h
  split at h
  · cases h
  · dsimp only at h
    cases h
    rfl

/-- A statement that moves a part binds what it bound before the move. -/
theorem partMove_binds {scope : List (String × String)} {s0 : Tree} {m : PartMove} {pos : SPos}
    (at' : stmtAt f.body pos = some s0) (moved : partMove? scope s0.stmt = some m) :
    ∀ t x ck, stmtAt f.body pos = some t → spawnBinding? t = some (x, ck) →
      ∃ ck', spawnBinding? m.stmt = some (x, ck') := by
  intro t x ck at1 bound
  rw [at'] at at1
  cases at1
  obtain ⟨a, y, b, c, ck', eq, rfl, form, _, marked⟩ := SourceStarts.moved_binding bound moved
  rw [eq] at form ⊢
  exact ⟨ck', SourceStarts.letCall_binding form marked⟩

/-- The edges of a point are numbered apart, no two go to one point, and each
arrives where it goes. -/
theorem symEdges_fine (prm : RowParams) (sp : SourceStateParams σ) (src : Source) :
    Fine f pt (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact fine_nil
  · rename_i s0 at'
    dsimp only
    have prod : prodAt f.body pt.pos = some s0.stmt.prod := by simp [prodAt, at']
    split
    · exact listEdges_fine _ _ _ _ _ _ _ _
    · split
      · refine stmtEdges_fine _ _ _ _ _ _ prod fun t x ck at1 bound => ⟨ck, ?_⟩
        rw [at'] at at1
        cases at1
        obtain ⟨a, y, b, c, shape, rfl, form, marked⟩ := SourceStarts.binding_shape bound
        rw [shape] at form ⊢
        exact SourceStarts.letCall_binding form marked
      · rename_i m moved
        have same : m.stmt.prod = s0.stmt.prod := partMove_prod moved
        have binds := partMove_binds (f := f) at' moved
        split
        · split
          · refine fine_of_one (k := 0) (.inr ⟨_, rfl, rfl, rfl, fun run _ => ⟨?_, rfl, fun h => h,
              later_phase (phase := afterPartMove) (by decide), enters_own (p := afterPartMove) (by decide) (by decide)⟩⟩)
            exact (goes_own (f := f) (pt := pt) (phase := afterPartMove) (by decide) (by decide)
              (by decide) (by decide) (by decide) _ rfl run).1
          · exact fine_nil
        · split
          · have inner := stmtEdges_fine (f := f) (pt := { pt with phase := 0 }) prm sp src m.stmt
              { names := m.names pt.pos ++ scopeAt f pt.pos, referent := referentAt f pt.pos,
                place := selectedReferent (prm.storage src) f pt.pos, litTy := sp.litTy,
                exprTy := fun e => sp.exprTy f pt.pos (m.written e),
                measure := measured? prm src, key := prm.key src, storage := prm.storage src,
                fixed := knownReference f }
              (s0.stmt.tokens.length * 4 + 8) (same ▸ prod) binds
            refine ⟨?_, ?_, ?_⟩
            · rw [List.map_map]
              refine (List.map_congr_left fun e _ => ?_) ▸ inner.1
              simp only [Function.comp_apply]
              split <;> rfl
            · intro e he
              obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
              have leaves : Runnable f.body pt.pos → e0.exit = none →
                  Good f.body ((e0.dst.pos, e0.dst.phase), e0.passed) ∧ e0.dst.fn = pt.fn ∧
                    (pt.caller = none → e0.dst.caller = none) ∧
                    Later f.body ((e0.dst.pos, e0.dst.phase), e0.passed) ∧
                    Enters f.body pt.pos pt.phase e0.dst.pos e0.dst.phase := by
                intro run none'
                obtain ⟨good, fn, caller, later, enters⟩ := (inner.2.1 e0 mem).2 run none'
                exact ⟨good, fn, caller, later, enters.moved⟩
              split
              · exact ⟨rfl, fun run none' => leaves run none'⟩
              · exact ⟨rfl, fun run none' => leaves run none'⟩
            · intro e he e' he' none1 none2 same
              obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
              obtain ⟨e1, mem', rfl⟩ := List.mem_map.1 he'
              have one := inner.2.2 e0 mem e1 mem'
              revert none1 none2 same
              try dsimp only
              cases e0.call <;> cases e1.call <;> exact one
          · exact stmtEdges_fine _ _ _ _ _ _ (same ▸ prod) binds

end Kernel.DescribeProof.Formed
