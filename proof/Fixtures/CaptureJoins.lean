import Fixtures.ArrivalValues
import Whitefoot.OwnProofs.CaptureInduction

/-! # The endpoints a loop head keeps, read from the returned history

Two inputs of one program form an empty range at offset 0 or at offset 1 and
meet at a join, an alias and a loop head. The held values and the lengths are
the same on both. The choices and histories are those `Supply.covered` returns;
nothing here builds a choice, a header equation or a path record. -/

namespace CaptureJoins

open Kernel CaptureArrival
open Kernel.ArrivalValues Kernel.ArrivalValues.EmptyRangePrefix
open Kernel.ArrivalValues.Combining (incoming)
open OwnFixture (Lowered Pt via bool)

attribute [local instance] PointReading.own

def top : ActId := ([], 0)

def machine (right : Bool) (i : Nat) : Machine Pt := (runSteps right i).getD (Machine.start code)

def program (right : Bool) : Realized Lowered Pt String :=
  { code, env := { inputs := { inputValue := fun _ _ => .owned (bool right) } }, tc := OwnFixture.cells,
    pr := code.pr, prog := code.prog, nodeOf := { node := some }, val := fun _ _ _ => 0 }

/-- The occurrence of the lower endpoint on this input, and both endpoints. -/
def first (right : Bool) : Nat := if right then 2 else 0
def bound (right : Bool) : Nat := if right then 1 else 0

/-- Only the row that forms the range reads captured integers. -/
def operands (right : Bool) (i : Nat) (act : ActId) : List (Nat × Nat) :=
  if i = 2 ∧ act = top then [(first right, bound right), (first right + 1, bound right)] else []

/-- Those are the integers the row reads when it executes. -/
example (right : Bool) :
    (formation (machine right 2) == some (first right, bound right, bound right)) = true := by
  cases right <;> decide +kernel

def forms (right : Bool) : Nat := if right then 3 else 2

def standsAt (m : Machine Pt) (j : Nat) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, [f] => f.act == top && f.point == (0, j)
    | _, _, _ => false

/-- The root strand runs the row of node `j` with one frame. -/
structure Stands (m : Machine Pt) (j : Nat) (st : Strand Pt) (f : Frame Pt) : Prop where
  found : m.strand? [] = some st
  pending : st.pending = []
  mode : st.mode = .run
  frames : st.frames = [f]
  act : f.act = top
  point : f.point = (0, j)

theorem stands {m : Machine Pt} {j : Nat} (h : standsAt m j = true) : ∃ st f, Stands m j st f := by
  unfold standsAt at h
  split at h
  · cases h
  · rename_i st found
    split at h
    · rename_i f pending mode frames
      obtain ⟨act, point⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨st, f, found, pending, mode, frames, by simpa using act, by simpa using point⟩
    · cases h

theorem forming (right : Bool) : standsAt (machine right 2) (forms right) = true := by
  cases right <;> decide +kernel

theorem joined (right : Bool) : standsAt (machine right 3) 4 = true := by
  cases right <;> decide +kernel

theorem atHead (right : Bool) : standsAt (machine right 4) 5 = true := by
  cases right <;> decide +kernel

theorem Stands.run {m : Machine Pt} {j : Nat} {st : Strand Pt} {f : Frame Pt} (h : Stands m j st f) : ¬ Halted st := by
  intro halted
  cases halted with
  | join mode => rw [h.mode] at mode; cases mode
  | guard mode => rw [h.mode] at mode; cases mode

theorem Stands.speaks {m : Machine Pt} {j : Nat} {st : Strand Pt} {f : Frame Pt} (h : Stands m j st f) :
    f ∈ speakers st.frames := by
  rw [h.frames]
  exact List.mem_singleton.2 rfl

/-- The completed row of the turn at node `j`, by its place in the program. -/
theorem row_at {right : Bool} {i j : Nat} {st : Strand Pt} {f : Frame Pt} (here : Stands (machine right i) j st f)
    (d : RowDone Lowered Pt String) (reading : d.R.toRealized = { program right with val := d.R.val })
    (source_ : d.m = machine right i) (turn : StepSource.strand [] = .strand d.strand) :
    d.b = source ∧ source.nodes[j]? = some d.node ∧ d.fn = 0 ∧ d.j = j := by
  have strand : d.strand = [] := (StepSource.strand.inj turn).symm
  have found := d.running.2.2.1
  rw [source_, strand, here.found] at found
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  rw [← Option.some.inj found, here.frames] at frames
  have same : f = d.f := (List.cons.inj frames).1
  have point := d.point
  have nodes : d.R.nodeOf = { node := some } := congrArg Realized.nodeOf reading
  rw [nodes, ← same, here.point] at point
  change some (0, j) = some (d.fn, d.j) at point
  obtain ⟨fn, node⟩ := Prod.mk.inj (Option.some.inj point)
  have body := d.body
  have prog : d.R.prog = [source] := congrArg Realized.prog reading
  rw [prog, ← fn] at body
  have b : d.b = source := (Option.some.inj body).symm
  have at_ := d.atWhole
  rw [b, d.full, ← node] at at_
  exact ⟨b, at_, fn.symm, node.symm⟩

/-- A turn between two running rows of the root is the edge of its own row. -/
theorem edge_at {right : Bool} {i j k : Nat} {st st' : Strand Pt} {f f' : Frame Pt} {old next : Valuation}
    {prior origin : Holder String → Loc String → Prop}
    (here : Stands (machine right i) j st f) (there : Stands (machine right (i+1)) k st' f')
    (turn : TurnOrigin (program right) (machine right) (fun _ => .strand []) i top old next prior origin) :
    ∃ (d : RowDone Lowered Pt String) (l : Nat) (G : TargetMap),
      d.R.toRealized = { program right with val := d.R.val } ∧ d.b = source ∧ source.nodes[j]? = some d.node ∧
      d.j = j ∧ d.fn = 0 ∧ d.R.val d.m d.f = old ∧ (l ∈ d.node.succ ∨ d.node.back = some l) ∧
      origin = Arrived d l G prior next := by
  cases turn with
  | ordinary step =>
    cases step with
    | kept _ idle =>
      exact (there.run (idle [] st f [] rfl here.found here.frames here.act (.inl here.mode) here.pending
        st' there.found ⟨f', there.speaks, there.act⟩)).elim
    | entry fresh _ _ _ _ _ =>
      have mem : st ∈ (machine right i).strands := List.mem_of_find?_eq_some here.found
      exact (fresh st mem f (by rw [here.frames]; exact List.mem_singleton.2 rfl) here.act).elim
    | edge d l G reading source_ turn _ _ read goes _ _ _ =>
      obtain ⟨b, node, fn, at_⟩ := row_at here d reading source_ turn
      exact ⟨d, l, G, reading, b, node, at_, fn, read, goes, rfl⟩
  | delayed _ _ _ wait turn _ _ _ _ _ =>
    obtain ⟨_, _, _, look, paused⟩ := wait.current
    rw [← StepSource.strand.inj turn, here.found] at look
    cases look
    exact (here.run paused.halted).elim

/-- The formation wrote the path that names its own two occurrences. -/
theorem formed_path {d : RowDone Lowered Pt String} {n : Nat} {prior : Holder String → Loc String → Prop}
    {h : Holder String} {l : Loc String} (name : h.name = "r") (origin : EventOrigin d [] (bindRange n) prior h l) :
    l = incoming n := by
  cases origin with
  | kept _ free _ _ => exact (free (by rw [name]; exact List.mem_singleton.2 rfl)).elim
  | atomic begun => exact (List.not_mem_nil (show h.name ∈ [] from begun)).elim
  | formed _ _ _ written origin =>
    have place : (bindRange n).formedPlace d.context "r" =
        some ⟨.binding "xs", [.range "Array<u64>" (.at n) (.at (n + 1))]⟩ := by
      simp [bindRange, Ev.formedPlace, OwnFixture.at_]
    rw [name, place] at written
    cases written
    cases origin
    rfl

/-- Forming the alias leaves the path of `r` as it was. -/
theorem alias_keeps {d : RowDone Lowered Pt String} {prior : Holder String → Loc String → Prop}
    {h : Holder String} {l : Loc String} (name : h.name = "r")
    (origin : EventOrigin d [] (.formRef "alias" (via "r")) prior h l) :
    h ∈ d.input.holders ∧ prior h l := by
  cases origin with
  | kept mem _ _ before =>
    rw [(d.toRowRun.capturePositions []).2.2.1] at mem
    exact ⟨mem, before⟩
  | atomic begun => exact (List.not_mem_nil (show h.name ∈ [] from begun)).elim
  | formed _ slot _ _ _ =>
    have mem := List.mem_of_getElem? slot
    rw [name] at mem
    simp [Ev.boundRefs] at mem

def entering (j : Nat) : Option (AState String) :=
  ((analyzeBody OwnFixture.cells (code.pr 0) source).pass.ins[j]?).bind id

/-- After the join `r` names one of the two ranges. -/
theorem alternatives : ((entering 4).any fun q => q.holders.all fun x =>
    x.name != "r" || x.targets.all fun l => l == incoming 0 || l == incoming 2) = true := by
  decide +kernel

/-- At the loop head `r` is valid and may be rebound. -/
theorem rebinds : ((entering 5).any fun q => q.holders.any fun x => x.name == "r" && x.invalid.isNone) = true := by
  decide +kernel

theorem at_join {q : AState String} (state : entering 4 = some q) {x : Holder String} (mem : x ∈ q.holders)
    (name : x.name = "r") {l : Loc String} (target : l ∈ x.targets) : l = incoming 0 ∨ l = incoming 2 := by
  have all := alternatives
  rw [state] at all
  have each := List.all_eq_true.1 all x mem
  simp only [name, bne_self_eq_false, Bool.false_or] at each
  simpa using List.all_eq_true.1 each l target

/-- An occurrence of the range names one alternative of the join. -/
theorem same_alternative {right : Bool} {l : Loc String} (one : l = incoming 0 ∨ l = incoming 2)
    (steps : l.known.steps <+: (incoming (first right)).known.steps) : l = incoming (first right) := by
  rcases one with rfl | rfl <;> cases right
  · rfl
  · exact absurd steps (by decide +kernel)
  · exact absurd steps (by decide +kernel)
  · rfl

/-- The identity of an endpoint of `r` at the loop head. -/
def kept (e : Nat) : Sym := .header 5 "r" (.binding "xs") [.range] e

/-- The one path of `r` after the turn that forms the range is a prefix of the
formed path, with the integers read there. -/
theorem formed_turn {right : Bool} {old next : Valuation} {prior origin : Holder String → Loc String → Prop}
    (turn : TurnOrigin (program right) (machine right) (fun _ => .strand []) 2 top old next prior origin)
    {x : Holder String} (name : x.name = "r") {u : Loc String} (track : origin x u) :
    u.known.steps <+: (incoming (first right)).known.steps ∧ ∀ i ∈ u.syms, next i = old i := by
  obtain ⟨st2, f2, s2⟩ := stands (forming right)
  obtain ⟨st3, f3, s3⟩ := stands (joined right)
  obtain ⟨d, l, G, _, body, node, _, _, read, goes, rfl⟩ := edge_at s2 s3 turn
  have succ : d.node.evs = [bindRange (first right)] ∧ l = 4 := by
    cases right
    all_goals
      have eq := Option.some.inj node
      rw [← eq] at goes ⊢
      exact ⟨rfl, by simpa [OwnFixture.nd] using goes⟩
  obtain ⟨evs, rfl⟩ := succ
  obtain ⟨h, _, same, w, tracked, _, _, fixed⟩ := track
  obtain ⟨steps, kept⟩ := fixed (by rw [body, name]; decide +kernel)
  have hist := tracked.2.1
  rw [evs] at hist
  have path : w.loc = incoming (first right) := formed_path (same.trans name) hist
  rw [path] at steps
  rw [read] at kept
  exact ⟨steps, kept⟩

/-- The edge into the loop head converts the path `r` had at the join. -/
theorem head_turn {right : Bool} {old next : Valuation} {prior origin : Holder String → Loc String → Prop}
    (turn : TurnOrigin (program right) (machine right) (fun _ => .strand []) 3 top old next prior origin)
    {x : Holder String} (name : x.name = "r") {u : Loc String} (track : origin x u) :
    ∃ h l, h.name = "r" ∧ prior h l ∧ (l = incoming 0 ∨ l = incoming 2) ∧
      Joins.HeaderAgree next old 5 "r" l.known.root [] l.known.steps := by
  obtain ⟨st3, f3, s3⟩ := stands (joined right)
  obtain ⟨st4, f4, s4⟩ := stands (atHead right)
  obtain ⟨d, l, G, reading, body, node, at_, fn, read, goes, rfl⟩ := edge_at s3 s4 turn
  have succ : d.node.evs = [.formRef "alias" (via "r")] ∧ l = 5 := by
    have eq := Option.some.inj node
    rw [← eq] at goes ⊢
    exact ⟨rfl, by simpa [OwnFixture.nd] using goes⟩
  obtain ⟨evs, rfl⟩ := succ
  obtain ⟨h, _, same, w, tracked, _, outer, _⟩ := track
  have agree := (outer (by rw [body, name]; decide +kernel)).1
  rw [name, read] at agree
  have hist := tracked.2.1
  rw [evs] at hist
  obtain ⟨inside, before⟩ := alias_keeps (same.trans name) hist
  have state : entering 4 = some d.input := by
    have state := d.state
    have tc : d.R.tc = OwnFixture.cells := congrArg Realized.tc reading
    have pr : d.R.pr = code.pr := congrArg Realized.pr reading
    have prog : d.R.prog = [source] := congrArg Realized.prog reading
    rw [fn, at_] at state
    unfold Realized.stateAt Realized.analysis at state
    rw [tc, pr, prog] at state
    exact state
  exact ⟨h, w.loc, same.trans name, before, at_join state inside (same.trans name) tracked.1.member, agree⟩

/-- The state at the loop head has `r`, in the program's own reading. -/
theorem head_state (right : Bool) : ∃ q x, x ∈ q.holders ∧ x.name = "r" ∧ x.invalid = none ∧
    (analyzeBody (program right).tc ((program right).pr 0) source).pass.ins[5]? = some (some q) := by
  obtain ⟨q, state, some_⟩ := (Option.any_eq_true _ _).1 rebinds
  obtain ⟨x, mem, good⟩ := List.any_eq_true.1 some_
  obtain ⟨name, valid⟩ := Bool.and_eq_true_iff.1 good
  refine ⟨q, x, mem, by simpa using name, by simpa using valid, ?_⟩
  have tc : (program right).tc = OwnFixture.cells := rfl
  have pr : (program right).pr = code.pr := rfl
  rw [tc, pr]
  unfold entering at state
  obtain ⟨o, look, same⟩ := Option.bind_eq_some_iff.1 state
  rw [look]
  exact congrArg some same

theorem operand_read (right : Bool) {e : Nat} (he : e < 2) :
    (first right + e, bound right) ∈ operands right 2 top := by
  have each : e = 0 ∨ e = 1 := by omega
  rcases each with rfl | rfl <;> cases right <;> decide +kernel

theorem endpoint_sym (right : Bool) {e : Nat} (he : e < 2) :
    Sym.at (first right + e) ∈ (incoming (first right)).syms := by
  have each : e = 0 ∨ e = 1 := by omega
  rcases each with rfl | rfl <;> cases right <;> decide +kernel

/-- The header's equation for the formed path, one endpoint at a time. -/
theorem renewed {right : Bool} {old next : Valuation} (agree : Joins.HeaderAgree next old 5 "r"
      (incoming (first right)).known.root [] (incoming (first right)).known.steps) {e : Nat} (he : e < 2) :
    next (kept e) = old (.at (first right + e)) := by
  change Joins.HeaderAgree _ _ _ _ _ [] [.range "Array<u64>" (.at (first right)) (.at (first right + 1))] at agree
  rw [Joins.HeaderAgree] at agree
  have each : e = 0 ∨ e = 1 := by omega
  rcases each with rfl | rfl
  · exact agree.1 0 _ rfl
  · exact agree.1 1 _ rfl

/-- The final assignment gives each endpoint identity of the loop head the
integer read when this execution formed its range. The rows' own evidence is
the supply's; the edges and the choices are derived. -/
theorem endpoints (right : Bool)
    (s : Supply (program right) (machine right) (fun _ => .strand []) 4 source (operands right)) :
    ∃ val tracks vs k,
      Covered (program right) (machine right) (fun _ => .strand []) 4 source (operands right) val tracks vs k ∧
      ∀ st f, Stands (machine right 4) 5 st f → ∀ e < 2, val (machine right 4) f (kept e) = bound right := by
  obtain ⟨val, tracks, vs, k, h⟩ := s.covered
  refine ⟨val, tracks, vs, k, h, ?_⟩
  have live : (machine right 4).ended = none := by
    have open_ : (machine right 4).ended.isNone = true := by cases right <;> decide +kernel
    simpa using open_
  obtain rfl := h.whole live
  intro st f here e he
  obtain ⟨q, x, mem, name, valid, ins⟩ := head_state right
  have readAct : f.readAct = top := here.act
  obtain ⟨G, paths, _⟩ := h.cut.path (Nat.le_refl 4) here.found here.speaks
    (fn := 0) (j := 5) (c := source) (by rw [here.point]; rfl) rfl ins
  rw [readAct] at paths
  obtain ⟨w, _, track⟩ := paths.selected x mem valid
  obtain ⟨r, l, named, before, one, agree⟩ := head_turn (h.cut.history 3 (by decide) top).origin name track
  obtain ⟨steps, fixed⟩ := formed_turn (h.cut.history 2 (by decide) top).origin named before
  -- The join's alternatives leave the formed path only.
  obtain rfl := same_alternative one steps
  have operand := (h.cut.chosen.accounts 2 (by decide) top).operands _ _ (operand_read right he)
  rw [h.held 4 (Nat.le_refl 4)]
  change vs 4 f.readAct (kept e) = _
  rw [readAct]
  exact (renewed agree he).trans ((fixed _ (endpoint_sym right he)).trans operand)

/-- The other arm's endpoints select the same empty range and have the same
difference, and no assignment the prefix returns has them. -/
theorem exchanged (right : Bool)
    (s : Supply (program right) (machine right) (fun _ => .strand []) 4 source (operands right)) :
    ∃ val tracks vs k,
      Covered (program right) (machine right) (fun _ => .strand []) 4 source (operands right) val tracks vs k ∧
      ∀ st f, Stands (machine right 4) 5 st f →
        val (machine right 4) f (kept 1) - val (machine right 4) f (kept 0) = bound (!right) - bound (!right) ∧
        ∀ e < 2, val (machine right 4) f (kept e) ≠ bound (!right) := by
  obtain ⟨val, tracks, vs, k, h, ends⟩ := endpoints right s
  refine ⟨val, tracks, vs, k, h, fun st f here => ⟨?_, fun e he => ?_⟩⟩
  · rw [ends st f here 0 (by decide), ends st f here 1 (by decide), Nat.sub_self, Nat.sub_self]
  · rw [ends st f here e he]
    cases right <;> decide

#print axioms endpoints
#print axioms exchanged

end CaptureJoins
