import Fixtures.CallStops
import Whitefoot.ConcurrencyProof.StepQueue

/-!
# `CompletesByReturn` and `CallStepsProgress` refuted under the present premises

Two codes that meet every premise of the statements. In the first an
overlapped member starts at its body's normal exit, which no premise forbids:
`ControlCellsStructural` asks of a member's entry only that it is at some node
of the function. In the second the guard of an atomic statement is not defined
for `whyNoArm`.
-/

namespace Probe.CallStops

open Kernel Probe Probe.Calls Probe.Dedup

/-- A type every value is of, about which nothing else is said. -/
inductive One where
  | one
  deriving DecidableEq

instance : TypeSys One where
  values _ _ := True
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step _ _ := none

def oneCells : TypeCells One where
  copy _ := true
  dropStatus _ := callCells.dropStatus .u8
  fields _ := []
  variants _ := []
  elem _ := none
  window _ := false
  subscript _ := callCells.subscript .u8
  rangeKind _ := none
  pageSize _ := 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive _ := true
  releaseAction _ := false
  word := .one

/-- A body of `n` ordinary nodes and a return of one value. -/
def plainBody (n : Nat) : BodyView One :=
  { nodes := List.replicate n .other ++ [.ret [(.owned, .one)]], statements := List.range (n + 1), entry := 0,
    normalExit := n + 2, returnSink := n + 1, vertices := n + 3,
    succ := fun k => if k < n + 1 then [k + 1] else [], contributes := fun _ => [] }

def plainMain (n : Nat) : Fn One Clause :=
  { name := "main", boundary := ⟨[], [.one], [], false, [], [], false⟩, body := some (plainBody n) }

def plainProg (n : Nat) : Prog One Clause := [plainMain n]

/-- A layout of `main`'s points, with the points `inside` where members execute. -/
def plainReal (l : List (Pt × String × Nat)) (inside : List Pt) : Realization One Pt :=
  { site := siteIn l, entry := fun n => if n = "main" then some (0, 0) else none,
    inMember := MemberEnds.classIn "main" inside,
    states := fun _ _ => { tc := oneCells, pr := fun _ => false, resolve := fun _ => none, opened := [] },
    val := fun _ _ _ => 0, variantOf := fun _ _ => none, okTag := 0, errTag := 1 }

theorem plain_fn {n : Nat} {fn : String} {f : Fn One Clause} (h : (plainProg n).fn? fn = some f) :
    f = plainMain n ∧ fn = "main" := by
  have mem : f ∈ plainProg n := List.mem_of_find?_eq_some h
  have name : (f.name == fn) = true := List.find?_some (p := fun g : Fn One Clause => g.name == fn) h
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨rfl, (beq_iff_eq.mp name).symm⟩

theorem plain_exact (l : List (Pt × String × Nat)) (inside : List Pt) : TypeValuesExact (plainReal l inside) :=
  fun _ _ _ => ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem plain_supplied (c : Rows) (n : Nat) (l : List (Pt × String × Nat)) (inside : List Pt) :
    SuppliedCodeConfined c (plainProg n) (plainReal l inside) := by
  refine ⟨fun _ h => (h rfl).elim, ?_⟩
  intro fn f hf hb _
  obtain ⟨rfl, _⟩ := plain_fn hf
  cases hb

/-- A site of a placed point is one the layout lists. -/
theorem plain_site {l : List (Pt × String × Nat)} {inside : List Pt} {pt : Pt} {fn : String} {i : Nat}
    (h : (plainReal l inside).site pt = some (fn, i)) : (pt, fn, i) ∈ l := siteIn_mem l pt (fn, i) h

/-! ## A member that starts at the normal exit -/

/-- `main` runs one member, which starts at the body's normal exit. -/
def exitMember : Rows := Rows.ofFns [[
  fun _ => .finish (.overlap [((0, 1), [])] [] (0, 2)),
  fun _ => .outside whyNormalExit,
  fun _ => .finish (.ret [statusOwned 0]) ]]

def exitLayout : List (Pt × String × Nat) := [((0, 0), "main", 0), ((0, 2), "main", 1), ((0, 1), "main", 3)]
def exitReal : Realization One Pt := plainReal exitLayout [(0, 1)]

/-- Whether some strand of a stopped run is stuck for `why`. -/
def someStopsFor (why : String) (o : Outcome Pt) : Bool :=
  match o with
  | .stopped stops _ => stops.any fun x => match x.2 with
    | .stuck w => w == why
    | _ => false
  | _ => false

#guard someStopsFor whyNormalExit (run exitMember)
#guard someStopsFor whyNormalExit (run exitMember MemberEnds.taken)

theorem exit_accepted (n : Nat) (hn : n = 1 ∨ n = 3) (states : String → Nat → OverlapAt One) :
    Accepted (plainProg n) states := by
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  rcases hn with rfl | rfl <;> rfl

theorem exit_realizes (env : Env) : RealizesCalls exitMember env (plainProg 1) exitReal := by
  refine ⟨?_, destinationsRealized_of ?_⟩
  · intro pt act fn i f b hs hf hb
    obtain ⟨rfl, _⟩ := plain_fn hf
    obtain rfl : plainBody 1 = b := Option.some.inj hb
    have mem := plain_site hs
    simp only [exitLayout, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact node_other (by decide) (by decide) rfl (RowEnds.finish _ trivial)
    · refine node_ret (by decide) (by decide) rfl (fun k => k [.owned (statusOwned 0)])
        (fun rs => match rs with
          | [.owned x] => .finish (.ret [x])
          | _ => retAll rs) rfl
        (fun _ => ReachesWith.here [.owned (statusOwned 0)] rfl) ?_
      intro rs _
      refine .inl ?_
      split
      · exact returnsHeld_one (.owned _)
      · exact returnsHeld_retAll rs
    · show NodeRealized _ _ _ _ _ _ _ 3
      unfold NodeRealized
      rfl
  · intro pt act fn i f b hs hf hb places
    obtain ⟨rfl, _⟩ := plain_fn hf
    obtain rfl : plainBody 1 = b := Option.some.inj hb
    have mem := plain_site hs
    simp only [exitLayout, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact RowEnds.finish _ trivial
    · exact RowEnds.finish _ trivial
    · exact RowEnds.outside _ trivial

theorem plain_numbered {n : Nat} (hn : n = 1 ∨ n = 3) (fn : String) (f : Fn One Clause) (b : BodyView One)
    (hf : (plainProg n).fn? fn = some f) (hb : f.body = some b) : b.numbered = true := by
  obtain ⟨rfl, _⟩ := plain_fn hf
  obtain rfl : plainBody n = b := Option.some.inj hb
  rcases hn with rfl | rfl <;> decide

theorem exit_structural : ControlCellsStructural exitMember (plainProg 1) exitReal := by
  refine ⟨⟨"main", plainMain 1, _, rfl, rfl, rfl, rfl⟩, ?_, ?_, plain_numbered (.inl rfl)⟩
  · intro fn f b e hf hb he
    obtain ⟨rfl, rfl⟩ := plain_fn hf
    obtain rfl : plainBody 1 = b := Option.some.inj hb
    obtain rfl : (0, 0) = e := Option.some.inj he
    rfl
  · intro pt act fn i f b hs hf hb
    obtain ⟨rfl, rfl⟩ := plain_fn hf
    obtain rfl : plainBody 1 = b := Option.some.inj hb
    have mem := plain_site hs
    simp only [exitLayout, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · refine RowEnds.finish _ ⟨fun n hn => ?_, fun n hn => ?_⟩
      · obtain rfl := List.mem_singleton.mp hn
        exact .inl ⟨1, rfl, by decide⟩
      · obtain rfl := List.mem_singleton.mp hn
        exact .inl ⟨3, rfl⟩
    · exact RowEnds.finish _ (structural_end rfl rfl)
    · exact RowEnds.outside _ trivial

theorem exit_members : MembersRealized exitMember (plainProg 1) exitReal := by
  refine ⟨fun _ _ h => (by cases h), ?_, ?_, ?_⟩
  · intro pt fn h
    obtain ⟨mem, rfl⟩ := MemberEnds.classIn_mem h
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨3, rfl⟩
  · intro fn e he
    have he : (if fn = "main" then some ((0, 0) : Pt) else none) = some e := he
    split at he
    · obtain rfl := Option.some.inj he
      exact ⟨rfl, rfl⟩
    · cases he
  · intro pt act fn i f b hs hf hb
    obtain ⟨rfl, rfl⟩ := plain_fn hf
    have mem := plain_site hs
    simp only [exitLayout, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · refine RowEnds.finish _ ⟨fun n hn => ?_, fun h => ?_, fun _ n hn => ?_⟩
      · obtain rfl := List.mem_singleton.mp hn
        exact .inl rfl
      · have h : (none : Option String) = some "main" := h
        cases h
      · obtain rfl := List.mem_singleton.mp hn
        exact ⟨rfl, rfl⟩
    · refine RowEnds.finish _ ⟨fun n hn => (by cases hn), fun h => ?_, fun _ n hn => (by cases hn)⟩
      have h : (none : Option String) = some "main" := h
      cases h
    · exact RowEnds.outside _ trivial

/-- No operand is judged at a node of `plainBody`. -/
theorem plain_values (c : Rows) (env : Env) (n : Nat) (l : List (Pt × String × Nat)) (inside : List Pt)
    (plain : ∀ x ∈ l, operandType ((plainBody n).node x.2.2) = none) :
    ValuesWellTyped c (plainProg n) (plainReal l inside) env := by
  intro m st fr fn i f b t ev k s evs h _ _ _ hs hf hb ht
  obtain ⟨rfl, _⟩ := plain_fn hf
  obtain rfl : plainBody n = b := Option.some.inj hb
  rw [plain _ (plain_site hs)] at ht
  cases ht

/-! ### The machines of the run -/

/-- The machine after the root's next step, itself where it takes none. -/
def after (c : Rows) (m : Machine Pt) : Machine Pt := (stepAt c {} m (.strand [])).getD m

def exit0 : Machine Pt := Machine.start exitMember
def exit1 : Machine Pt := after exitMember exit0

/-- Only the root steps where it is the one strand and waits on no host. -/
theorem only_root {c : Rows} {m n : Machine Pt} {src : StepSource} {st : Strand Pt} (one : m.strands = [st])
    (id : st.id = []) (calm : ∀ k d w x v, st.mode ≠ .host k d w x v)
    (step : stepAt c {} m src = some n) : src = .strand [] := by
  have other : ∀ s : StrandId, s ≠ [] → m.strand? s = none := by
    intro s ne
    show m.strands.find? (·.id == s) = none
    rw [one]
    simp only [List.find?_cons, id, List.find?_nil]
    have : (([] : StrandId) == s) = false := by simpa using fun h => ne h.symm
    rw [this]
  cases src with
  | strand s =>
    by_cases e : s = []
    · rw [e]
    · obtain ⟨n', e', h⟩ := stepBy_next step
      obtain ⟨_, ⟨x, hx, _⟩, _⟩ := stepStrand_next_shape h
      rw [other s e] at hx
      cases hx
  | host s =>
    obtain ⟨x, _, _, _, _, _, _, _, here, _, _, _, k, d, w, y, v, mode⟩ := StepQueue.host_shape step
    have mem : x ∈ m.strands := List.mem_of_find?_eq_some here
    rw [one] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact (calm k d w y v mode).elim
  | terminate =>
    simp only [stepAt] at step
    split at step
    · cases step
    · cases step

theorem exit_reached {m : Machine Pt} (h : Reaches exitMember {} (Machine.start exitMember) m) :
    m = exit0 ∨ m = exit1 := by
  refine reaches_invariant (fun m => m = exit0 ∨ m = exit1) (.inl rfl) ?_ h
  rintro m n src _ (rfl | rfl) step
  · obtain rfl := only_root (st := { id := [], frames := [{ point := (0, 0), act := ([], 0), origin := [] }] })
      rfl rfl (fun _ _ _ _ _ h => by cases h) step
    exact .inr (by show n = after exitMember exit0; unfold after; rw [step]; rfl)
  · obtain rfl := only_root (m := exit1) (st := _) rfl rfl (fun _ _ _ _ _ h => by cases h) step
    have none_ : stepAt exitMember {} exit1 (.strand []) = none := rfl
    rw [none_] at step
    cases step

theorem exit1_stuck : stepStrand exitMember {} exit1 [] = .stop (.stuck whyNormalExit) := rfl

theorem exit1_reached : Reaches exitMember {} (Machine.start exitMember) exit1 :=
  .step _ _ _ (.strand []) rfl (.refl _)

/-- At a machine whose one strand is the root, another strand is at no stop. -/
theorem lone_stop {c : Rows} {m : Machine Pt} {s : StrandId} {why : String} {st : Strand Pt}
    (one : m.strands = [st]) (id : st.id = []) (ended : m.ended = none)
    (h : stepStrand c {} m s = .stop (.stuck why)) : s = [] := by
  by_cases e : s = []
  · exact e
  · have none_ : m.strand? s = none := by
      show m.strands.find? (·.id == s) = none
      rw [one]
      simp only [List.find?_cons, id, List.find?_nil]
      have : (([] : StrandId) == s) = false := by simpa using fun h => e h.symm
      rw [this]
    simp [stepStrand, ended, none_] at h

/-- The one reason a strand of the run is stuck for. -/
theorem exit_stops {m : Machine Pt} {s : StrandId} {why : String}
    (reach : Reaches exitMember {} (Machine.start exitMember) m)
    (h : stepStrand exitMember {} m s = .stop (.stuck why)) : why = whyNormalExit := by
  rcases exit_reached reach with rfl | rfl
  · obtain rfl := lone_stop (m := exit0) rfl rfl rfl h
    have next : ∃ n e, stepStrand exitMember {} exit0 [] = .next n e := ⟨_, _, rfl⟩
    obtain ⟨_, _, next⟩ := next
    rw [next] at h
    cases h
  · obtain rfl := lone_stop (m := exit1) rfl rfl rfl h
    rw [exit1_stuck] at h
    cases h
    rfl

/-- `CompletesByReturn` is false under the present premises. -/
theorem completes_refuted : ¬ CompletesByReturn := by
  intro h
  refine h One Clause Rows Pt (plainProg 1) exitMember exitReal {} exit1 _ _ "main" (plainMain 1) (plainBody 1)
    (exit_accepted 1 (.inl rfl) _) (exit_realizes _) exit_structural exit_members (plain_supplied _ _ _ _)
    exit1_reached (List.mem_singleton.mpr rfl) List.mem_cons_self rfl rfl ?_
  rfl

/-- `CallStepsProgress` is false under the present premises. -/
theorem progress_refuted : ¬ CallStepsProgress := by
  intro h
  refine h One Clause Rows Pt (plainProg 1) exitMember exitReal {} exit1 [] whyNormalExit
    (exit_accepted 1 (.inl rfl) _) (exit_realizes _) exit_structural exit_members (plain_supplied _ _ _ _)
    (plain_values _ _ _ _ _ (by decide)) (plain_exact _ _) ?_ ?_ ?_ exit1_reached exit1_stuck
    (by unfold L6Stuck; decide)
  · intro m s reach
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
      exact absurd (exit_stops reach e) (by decide)
  · intro m s why reach e
    rw [exit_stops reach e]
    decide
  · intro m s reach
    refine ⟨fun e => ?_, fun e => ?_⟩ <;>
      exact absurd (exit_stops reach e) (by decide)

/-! ## A guard not defined for `whyNoArm` -/

def guardLayout : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((0, 3), "main", 3)]
def guardReal : Realization One Pt := plainReal guardLayout []
def badGuard : Rows := guarded (.outside whyNoArm)

def guard0 : Machine Pt := Machine.start badGuard
def guard1 : Machine Pt := after badGuard guard0
def guard2 : Machine Pt := after badGuard guard1

theorem guard2_stuck : stepStrand badGuard {} guard2 [] = .stop (.stuck whyNoArm) := rfl

theorem guard_reached {m : Machine Pt} (h : Reaches badGuard {} (Machine.start badGuard) m) :
    m = guard0 ∨ m = guard1 ∨ m = guard2 := by
  refine reaches_invariant (fun m => m = guard0 ∨ m = guard1 ∨ m = guard2) (.inl rfl) ?_ h
  rintro m n src _ (rfl | rfl | rfl) step
  · obtain rfl := only_root (m := guard0) (st := _) rfl rfl (fun _ _ _ _ _ h => by cases h) step
    exact .inr (.inl (by show n = after badGuard guard0; unfold after; rw [step]; rfl))
  · obtain rfl := only_root (m := guard1) (st := _) rfl rfl (fun _ _ _ _ _ h => by cases h) step
    exact .inr (.inr (by show n = after badGuard guard1; unfold after; rw [step]; rfl))
  · obtain rfl := only_root (m := guard2) (st := _) rfl rfl (fun _ _ _ _ _ h => by cases h) step
    have none_ : stepAt badGuard {} guard2 (.strand []) = none := rfl
    rw [none_] at step
    cases step

theorem guard_stops {m : Machine Pt} {s : StrandId} {why : String}
    (reach : Reaches badGuard {} (Machine.start badGuard) m)
    (h : stepStrand badGuard {} m s = .stop (.stuck why)) : why = whyNoArm := by
  rcases guard_reached reach with rfl | rfl | rfl
  · obtain rfl := lone_stop (m := guard0) rfl rfl rfl h
    obtain ⟨_, _, next⟩ : ∃ n e, stepStrand badGuard {} guard0 [] = .next n e := ⟨_, _, rfl⟩
    rw [next] at h
    cases h
  · obtain rfl := lone_stop (m := guard1) rfl rfl rfl h
    obtain ⟨_, _, next⟩ : ∃ n e, stepStrand badGuard {} guard1 [] = .next n e := ⟨_, _, rfl⟩
    rw [next] at h
    cases h
  · obtain rfl := lone_stop (m := guard2) rfl rfl rfl h
    rw [guard2_stuck] at h
    cases h
    rfl

theorem handle_ends {ctl : Control Pt → Prop} {out : String → Prop} {k : ObjId → Row Pt}
    (hk : ∀ o, RowEnds ctl out (k o)) (ho : out "not a handle") (h : Held) :
    RowEnds ctl out (handleOf k h) := by
  unfold handleOf
  split
  · exact hk _
  · exact RowEnds.outside _ ho

theorem notL6_handle : ¬ L6Stuck "not a handle" := by unfold L6Stuck; decide

theorem guard_rows {ctl : Nat → Control Pt → Prop} {out : String → Prop} (ho : out "not a handle") (act : ActId)
    (create : ctl 0 (.create .shared Owned.handles (u8 0) (v act "s") (0, 1)))
    (begin_ : ∀ o, ctl 1 (.atomicBegin o { test := fun _ => .outside whyNoArm } (0, 2)))
    (end_ : ctl 2 (.atomicEnd (0, 3))) (ret : ctl 3 (.ret [statusOwned 0])) {pt : Pt} {fn : String} {i : Nat}
    (mem : (pt, fn, i) ∈ guardLayout) : RowEnds (ctl i) out (Code.rowAt badGuard pt act) := by
  simp only [guardLayout, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
  · exact RowEnds.finish _ create
  · exact RowEnds.read _ _ fun h => handle_ends (fun o => RowEnds.finish _ (begin_ o)) ho h
  · exact RowEnds.finish _ end_
  · exact RowEnds.finish _ ret

theorem guard_realizes (env : Env) : RealizesCalls badGuard env (plainProg 3) guardReal := by
  refine ⟨?_, destinationsRealized_of ?_⟩
  · intro pt act fn i f b hs hf hb
    obtain ⟨rfl, _⟩ := plain_fn hf
    obtain rfl : plainBody 3 = b := Option.some.inj hb
    have mem := plain_site hs
    simp only [guardLayout, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact node_other (by decide) (by decide) rfl (RowEnds.finish _ trivial)
    · exact node_other (by decide) (by decide) rfl
        (RowEnds.read _ _ fun h => handle_ends (fun _ => RowEnds.finish _ trivial) notL6_handle h)
    · exact node_other (by decide) (by decide) rfl (RowEnds.finish _ trivial)
    · refine node_ret (by decide) (by decide) rfl (fun k => k [.owned (statusOwned 0)])
        (fun rs => match rs with
          | [.owned x] => .finish (.ret [x])
          | _ => retAll rs) rfl
        (fun _ => ReachesWith.here [.owned (statusOwned 0)] rfl) ?_
      intro rs _
      refine .inl ?_
      split
      · exact returnsHeld_one (.owned _)
      · exact returnsHeld_retAll rs
  · intro pt act fn i f b hs hf hb places
    obtain ⟨rfl, _⟩ := plain_fn hf
    obtain rfl : plainBody 3 = b := Option.some.inj hb
    have mem := plain_site hs
    simp only [guardLayout, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact RowEnds.finish _ trivial
    · exact RowEnds.read _ _ fun h => handle_ends (fun _ => RowEnds.finish _ trivial) trivial h
    · exact RowEnds.finish _ trivial
    · exact RowEnds.finish _ trivial

theorem guard_structural : ControlCellsStructural badGuard (plainProg 3) guardReal := by
  refine ⟨⟨"main", plainMain 3, _, rfl, rfl, rfl, rfl⟩, ?_, ?_, plain_numbered (.inr rfl)⟩
  · intro fn f b e hf hb he
    obtain ⟨rfl, rfl⟩ := plain_fn hf
    obtain rfl : plainBody 3 = b := Option.some.inj hb
    obtain rfl : (0, 0) = e := Option.some.inj he
    rfl
  · intro pt act fn i f b hs hf hb
    obtain ⟨rfl, rfl⟩ := plain_fn hf
    obtain rfl : plainBody 3 = b := Option.some.inj hb
    exact guard_rows (ctl := fun i => StructuralCtl guardReal "main" (plainBody 3) i) trivial act
      (structural_next (0, 1) 1 rfl rfl rfl (by decide)) (fun _ => structural_next (0, 2) 2 rfl rfl rfl (by decide))
      (structural_next (0, 3) 3 rfl rfl rfl (by decide)) (structural_end rfl rfl) (plain_site hs)

/-- What `MembersRealized` asks of a control at point `pt` of `fn`. -/
abbrev GuardCtl (fn : String) (pt : Pt) (ctl : Control Pt) : Prop :=
  (∀ n ∈ ctl.memberEntries, guardReal.memberPoint fn n) ∧
    (guardReal.inMember pt = some fn → ctl.leaves = false ∧ ∀ n ∈ ctl.continuations, guardReal.memberPoint fn n) ∧
    (guardReal.inMember pt = none → ∀ n ∈ ctl.continuations,
      guardReal.inMember n = none ∧ guardReal.memberEnd n = none)

theorem guard_members : MembersRealized badGuard (plainProg 3) guardReal := by
  refine ⟨fun _ _ h => (by cases h), ?_, ?_, ?_⟩
  · intro pt fn h
    obtain ⟨mem, _⟩ := MemberEnds.classIn_mem h
    cases mem
  · intro fn e _
    refine ⟨?_, rfl⟩
    show MemberEnds.classIn "main" [] e = none
    unfold MemberEnds.classIn
    simp
  · intro pt act fn i f b hs hf hb
    have out : ∀ p : Pt, guardReal.inMember p = none := by
      intro p
      show MemberEnds.classIn "main" [] p = none
      unfold MemberEnds.classIn
      simp
    refine guard_rows (ctl := fun _ => GuardCtl fn pt) trivial act ?_ ?_ ?_ ?_ (plain_site hs)
    all_goals
      first
        | exact ⟨fun _ h => (by cases h), fun h => (by rw [out] at h; cases h), fun _ n _ => ⟨out n, rfl⟩⟩
        | exact fun _ =>
            ⟨fun _ h => (by cases h), fun h => (by rw [out] at h; cases h), fun _ n _ => ⟨out n, rfl⟩⟩

/-- `CallStepsProgress` is false under the present premises for a guard too. -/
theorem guard_refuted : ¬ CallStepsProgress := by
  intro h
  refine h One Clause Rows Pt (plainProg 3) badGuard guardReal {} guard2 [] whyNoArm
    (exit_accepted 3 (.inr rfl) _) (guard_realizes _) guard_structural guard_members (plain_supplied _ _ _ _)
    (plain_values _ _ _ _ _ (by decide)) (plain_exact _ _) ?_ ?_ ?_
    (.step _ guard1 _ (.strand []) rfl (.step _ guard2 _ (.strand []) rfl (.refl _))) guard2_stuck
    (by unfold L6Stuck; decide)
  · intro m s reach
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
      exact absurd (guard_stops reach e) (by decide)
  · intro m s why reach e
    rw [guard_stops reach e]
    decide
  · intro m s reach
    refine ⟨fun e => ?_, fun e => ?_⟩ <;>
      exact absurd (guard_stops reach e) (by decide)

end Probe.CallStops
