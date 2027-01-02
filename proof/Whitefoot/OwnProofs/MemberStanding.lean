module

public import Whitefoot.CallProof.StrandTurns
public import Whitefoot.OwnProofs.MemberOrigins
public import Whitefoot.OwnProofs.MemberUnheld

/-!
# What waits on a stack that members run on

A frame reads its own activation, or it is a member, which carries neither
destinations nor children and reads the activation the frame under it reads
(`Standing`). Each step keeps this while no site has been taken: the row at the
head says what it leaves, by the check of its control, and a launch leaves the
queue its chain describes. A mode that waits is one of a frame that reads its
own activation, and a join of started contexts has no reduction cells. The
simulation of a row, of a wait and of a member's return reads these facts.
-/

@[expose] public section


namespace Kernel.InOrder

open Lineage

variable {C P Ty : Type} [PointReading P]

/-- The point is at a node of the program. -/
def Known (n : NodeMap P Ty) (prog : OwnProgram Ty) (pt : P) : Prop :=
  ((n pt).any fun (fn, j) => prog[fn]?.any fun b => decide (j < b.nodes.length)) = true

/-- The frames of strand `s`, from the top down. Only the first activation of a
strand of its own or of a member has the number zero. -/
inductive Standing (n : NodeMap P Ty) (prog : OwnProgram Ty) (s : StrandId) : List (Frame P) → Prop
  | nil : Standing n prog s []
  | own {f : Frame P} {rest : List (Frame P)} (here : f.readAct = f.act)
      (first : f.act.2 = 0 → f.act.1 = s) (below : Standing n prog s rest) : Standing n prog s (f :: rest)
  | member {f below : Frame P} {tail : List (Frame P)} (diff : f.act ≠ f.readAct)
      (same : f.readAct = below.readAct) (ds : f.dests = []) (cs : f.children = [])
      (zero : f.act.2 = 0) (other : f.act.1 ≠ s) (goes : n.memberEnd below.point = none)
      (known : Known n prog below.point)
      (here : n.memberEnd f.point = none ∨ MemberControl.resumes n f below = true)
      (rest : Standing n prog s (below :: tail))
      (body : (n.stateNode f.point).map (·.1) = (n.stateNode below.point).map (·.1)) :
      Standing n prog s (f :: below :: tail)

variable {n : NodeMap P Ty} {prog : OwnProgram Ty} {s : StrandId}

theorem Standing.tail {f : Frame P} {rest : List (Frame P)} (h : Standing n prog s (f :: rest)) :
    Standing n prog s rest := by
  cases h with
  | own _ _ below => exact below
  | member _ _ _ _ _ _ _ _ _ rest _ => exact rest

/-- A frame that reads its own activation goes on in it. -/
theorem Standing.goes_on {f f' : Frame P} {rest : List (Frame P)} (h : Standing n prog s (f :: rest))
    (here : f.readAct = f.act) (act : f'.act = f.act) (there : f'.readAct = f'.act) :
    Standing n prog s (f' :: rest) := by
  cases h with
  | own _ first below => exact .own there (by rw [act]; exact first) below
  | member diff => exact absurd here.symm diff

theorem Standing.first {fs : List (Frame P)} (h : Standing n prog s fs) :
    ∀ f ∈ fs, f.readAct = f.act → f.act.2 = 0 → f.act.1 = s := by
  induction h with
  | nil => exact fun _ mem => by cases mem
  | own _ first _ ih =>
    intro g mem here
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first
    · exact ih g mem here
  | member diff _ _ _ _ _ _ _ _ _ _ ih =>
    intro g mem here
    rcases List.mem_cons.mp mem with rfl | mem
    · exact absurd here.symm diff
    · exact ih g mem here

section
variable [Code C P] (code : C)

include code in
/-- A frame that is not at a member's end speaks for its activation. -/
theorem Standing.speaks {f : Frame P} {rest : List (Frame P)} (h : Standing n prog s (f :: rest))
    (at_ : n.memberEnd f.point = none) : speaks n f rest := by
  generalize eq : f :: rest = fs at h
  induction h generalizing f rest with
  | nil => cases eq
  | own here =>
    cases eq
    exact .inl here
  | member diff same ds cs _ _ goes _ _ _ _ ih =>
    cases eq
    obtain ⟨g, gs, shape, _, act, _⟩ := speaking_head code (ih goes rfl)
    exact .inr ⟨diff, ds, cs, at_, g, gs, shape, same.trans act.symm⟩

include code in
/-- Every activation the induction's stack shows is one a frame of the strand
reads its own names in. -/
theorem Standing.owners {fs : List (Frame P)} (h : Standing n prog s fs) :
    ∀ g ∈ stack n fs, ∃ f ∈ fs, f.readAct = f.act ∧ g.act = f.act := by
  induction h with
  | nil => exact fun _ mem => by cases mem
  | @own f rest here _ _ ih =>
    intro g mem
    change g ∈ push n f (stack n rest) at mem
    rw [own_push n f _ here] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨f, List.mem_cons_self, here, rfl⟩
    · obtain ⟨k, there, facts⟩ := ih g mem
      exact ⟨k, List.mem_cons_of_mem _ there, facts⟩
  | @member f below tail diff same ds cs _ _ goes _ _ rest _ ih =>
    obtain ⟨k, ks, shape, _, act, _⟩ := speaking_head code (rest.speaks code goes)
    have reads := same.trans act.symm
    intro g mem
    change g ∈ push n f (stack n (below :: tail)) at mem
    rw [shape, member_push n f k ks diff reads ds cs] at mem
    have found : ∃ k' ∈ stack n (below :: tail), k'.act = g.act := by
      rw [shape]
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨k, List.mem_cons_self, reads.symm⟩
      · exact ⟨g, List.mem_cons_of_mem _ mem, rfl⟩
    obtain ⟨k', there, eq⟩ := found
    obtain ⟨o, hmem, own_, act'⟩ := ih k' there
    exact ⟨o, List.mem_cons_of_mem _ hmem, own_, eq.symm.trans act'⟩

end

omit [PointReading P] in
/-- A point an edge of the program leads to is no member's end. -/
theorem follows_ready {b : Body Ty} {fn : Nat} {prev : Node Ty} {pt : P}
    (ok : MemberControl.follows b fn n prev pt = true) : n.memberEnd pt = none := by
  simp only [MemberControl.follows, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  exact ok.1

omit [PointReading P] in
/-- Such a point is in the body the edge is of. -/
theorem follows_body {b : Body Ty} {fn : Nat} {prev : Node Ty} {pt : P}
    (ok : MemberControl.follows b fn n prev pt = true) : (n.stateNode pt).map (·.1) = some fn := by
  obtain ⟨⟨g, j⟩, at_, edge⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp ok).2
  simp only [Bool.and_eq_true, beq_iff_eq] at edge
  simp [NodeMap.stateNode, at_, edge.1.1]

omit [PointReading P] in
/-- Such a point is at a node of the program. -/
theorem follows_known {b : Body Ty} {fn : Nat} {prev : Node Ty} {pt : P}
    (body : prog[fn]? = some b) (ok : MemberControl.follows b fn n prev pt = true) : Known n prog pt := by
  obtain ⟨⟨g, j⟩, at_, edge⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp ok).2
  simp only [Bool.and_eq_true, beq_iff_eq] at edge
  exact (Option.any_eq_true _ _).mpr ⟨(g, j), at_,
    (Option.any_eq_true _ _).mpr ⟨b, by rw [edge.1.1]; exact body, edge.1.2⟩⟩

/-- The checked queue a launch leaves stands, over what stood below the
starter. -/
theorem standing_queue {b : Body Ty} {fn : Nat} {starter : Frame P} {next : P} {prev : Node Ty}
    {fs rest : List (Frame P)} (queue : MemberControl.Queued b fn n starter next prev fs) (body : prog[fn]? = some b)
    (firsts : ∀ f ∈ fs, f.act = starter.act ∨ (f.act.2 = 0 ∧ f.act.1 ≠ s))
    (distinct : (fs.map Frame.act).Nodup) (first : starter.act.2 = 0 → starter.act.1 = s)
    (below : Standing n prog s rest) : Standing n prog s (fs ++ rest) := by
  induction queue with
  | done edge same => exact .own same first below
  | @member prev node f fs edge same ds cs atNode call tail ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    have later := ih (fun g mem => firsts g (List.mem_cons_of_mem _ mem)) distinct.2
    have ne : f.act ≠ starter.act := fun eq =>
      distinct.1 (List.mem_map.mpr ⟨_, starter_mem tail, eq.symm⟩)
    obtain ⟨zero, other⟩ := (firsts f List.mem_cons_self).resolve_left ne
    have diff : f.act ≠ f.readAct := fun eq => ne (eq.trans same)
    cases tail with
    | done edge' same' =>
      exact .member diff (same.trans same'.symm) ds cs zero other (follows_ready edge')
        (follows_known body edge') (.inl (follows_ready edge)) later
        ((follows_body edge).trans (follows_body edge').symm)
    | member edge' same' _ _ _ _ _ =>
      exact .member diff (same.trans same'.symm) ds cs zero other (follows_ready edge')
        (follows_known body edge') (.inl (follows_ready edge)) later
        ((follows_body edge).trans (follows_body edge').symm)

/-- What a row makes of the frames of its strand, where its control is neither a
call nor a launch. -/
private theorem row_stands {new : ActId → Prop} {ctl : Control P} {f : Frame P} {fs gs : List (Frame P)}
    {md : Mode P} (stand : Standing n prog s (f :: fs)) (here : f.readAct = f.act)
    (noCall : ∀ entry args dests resume, ctl ≠ .call entry args dests resume)
    (noGroup : ∀ ms cells next, ctl ≠ .overlap ms cells next)
    (later : ∀ a, new a → a.2 ≠ 0) (entry : EntryReadsOwn ctl)
    (continues : ∀ p ∈ ctl.continuations, ({ f with point := p } : Frame P).readAct = f.act)
    (move : CallProof.RowMove new ctl f fs gs md) :
    Standing n prog s gs ∧ ∀ next, CallProof.next? md = some next → ∀ g rest, gs = g :: rest →
      g.readAct = g.act ∧ ({ g with point := next } : Frame P).readAct = g.act := by
  have runs : ∀ {X : Prop} (next : P), CallProof.next? (Mode.run : Mode P) = some next → X :=
    fun _ e => by cases e
  cases move with
  | @next p kids mem => exact ⟨stand.goes_on here rfl (continues p mem), fun next e => runs next e⟩
  | @enter _ p q kids mem goes _ _ place =>
    have there : ({ f with point := q, children := kids } : Frame P).readAct = f.act := by
      rcases place with eq | eq
      · rw [eq]
        exact here
      · rw [eq]
        exact continues p mem
    refine ⟨stand.goes_on here rfl there, fun next e g rest shape => ?_⟩
    obtain ⟨rfl, _⟩ := List.cons.inj shape
    rw [← Option.some.inj (goes.symm.trans e)]
    exact ⟨there, continues p mem⟩
  | call eq => exact absurd eq (noCall _ _ _ _)
  | inOrder eq => exact absurd eq (noGroup _ _ _)
  | ret => exact ⟨stand.tail, fun next e => runs next e⟩
  | tail eq opened =>
    subst eq
    exact ⟨.own (entry _) (fun zero => absurd zero (later _ opened)) stand.tail, fun next e => runs next e⟩

omit [PointReading P] in
/-- A new activation of a row that launches no group is of its frame's origin. -/
private theorem tighten {new : ActId → Prop} {ctl : Control P} {f : Frame P} {fs gs : List (Frame P)}
    {md : Mode P} (noGroup : ∀ ms cells next, ctl ≠ .overlap ms cells next)
    (homes : ∀ g ∈ gs, g.act.1 = g.origin) (move : CallProof.RowMove new ctl f fs gs md) :
    CallProof.RowMove (fun a => new a ∧ a.1 = f.origin) ctl f fs gs md := by
  cases move with
  | next mem kids => exact .next mem kids
  | enter mem goes a b place kids => exact .enter mem goes a b place kids
  | call eq opened => exact .call eq ⟨opened, homes _ List.mem_cons_self⟩
  | inOrder eq => exact absurd eq (noGroup _ _ _)
  | ret eq => exact .ret eq
  | tail eq opened => exact .tail eq ⟨opened, homes _ List.mem_cons_self⟩

omit [PointReading P] in
private theorem returned {new : ActId → Prop} {rs : List Owned} {f : Frame P} {fs gs : List (Frame P)}
    {md : Mode P} (move : CallProof.RowMove new (.ret rs) f fs gs md) : gs = fs ∧ md = .run := by
  cases move with
  | next mem => cases mem
  | enter mem => cases mem
  | call eq => cases eq
  | inOrder eq => cases eq
  | ret => exact ⟨rfl, rfl⟩
  | tail eq => cases eq

omit [PointReading P] in
private theorem late_move [Code C P] {c : C} {fs gs : List (Frame P)} {md md' : Mode P} (waits : md ≠ .run)
    (move : CallProof.Move c (fun _ => False) fs md gs md') :
    (gs = fs ∧ CallProof.next? md' = CallProof.next? md) ∨
      (∃ f rest p, fs = f :: rest ∧ CallProof.next? md = some p ∧ gs = { f with point := p } :: rest ∧ md' = .run) ∨
      (gs = [] ∧ md' = .run) := by
  cases move with
  | still next _ _ => exact .inl ⟨rfl, next⟩
  | leave next => exact .inr (.inl ⟨_, _, _, rfl, next, rfl, rfl⟩)
  | leaveNone => exact .inr (.inr ⟨rfl, rfl⟩)
  | _ => exact absurd rfl waits

omit [PointReading P] in
/-- The host's production changes only the outcome its strand waits for. -/
theorem host_waits [Code C P] {c : C} {env : Env} {a m : Machine P} {s : StrandId}
    (step : stepAt c env a (.host s) = some m) :
    ∀ t ∈ m.strands, t ∈ a.strands ∨ ∃ x ∈ a.strands, ∃ k d ws next v v',
      x.mode = .host k d ws next v ∧ t = { x with mode := .host k d ws next v' } := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold produceStep at step
  split at step <;> try contradiction
  rename_i x here
  split at step <;> try contradiction
  rename_i k dest targets next mode
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  rename_i u made
  cases step
  have same : u.strands = a.strands := by
    simp only [produce] at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => cases made
    | ok u' =>
      cases made
      show u'.strands = a.strands
      rw [writePairs_strands hpairs, Machine.emit_strands]
  intro t ht
  rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
  · exact .inr ⟨x, List.mem_of_find?_eq_some here, _, _, _, _, _, _, mode, rfl⟩
  · rw [same] at old
    exact .inl old

variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

/-- Where the rows of a machine's running frames go on, the points read the
activation the frame read, and a function's entry reads its own. -/
def PointsRead (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ s st f rest, RunningFrame R.code R.env m s st f → st.frames = f :: rest →
    ∀ store events ctl, R.result m st f = .ok store events ctl →
      EntryReadsOwn ctl ∧ (f.readAct = f.act → ∀ p ∈ ctl.continuations,
        ({ f with point := p } : Frame P).readAct = f.act)

/-- Every strand's frames stand, and one that waits goes on in the activation it
reads. -/
def Stood (n : NodeMap P Ty) (prog : OwnProgram Ty) (m : Machine P) : Prop :=
  ∀ x ∈ m.strands, Standing n prog x.id x.frames ∧ ∀ next, CallProof.next? x.mode = some next → Continues x next

omit [DecidableEq Ty] in
/-- A member's call goes on at its end, which the frame under it takes over
from. -/
private theorem member_calls {b : Body Ty} {fn k : Nat} {node : Node Ty} {f : Frame P} {fs : List (Frame P)}
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {seen : Control P}
    (stand : Standing n prog s (f :: fs)) (diff : f.readAct ≠ f.act)
    {checkedStore : Store} (read : MemberControl.read checkedStore b fn n f fs k node (.call entry args dests resume) = some seen) :
    Standing n prog s ({ f with point := resume } :: fs) := by
  have different : (f.readAct == f.act) = false := beq_eq_false_iff_ne.mpr diff
  cases dests with
  | cons => simp [MemberControl.read, different] at read
  | nil =>
    cases stand with
    | own here => exact absurd here diff
    | @member _ below tail diff' same ds cs zero other goes known _ rest _ =>
      simp only [MemberControl.read, different, Bool.false_eq_true, ↓reduceIte] at read
      split at read
      · rename_i valid
        obtain ⟨reads, ends⟩ := Bool.and_eq_true_iff.mp valid
        have reads := beq_iff_eq.mp reads
        refine .member (fun eq => diff' (Eq.trans eq reads)) (reads.trans same) ds cs zero other goes known
          (.inr ends) rest ?_
        show (n.stateNode resume).map (·.1) = _
        obtain ⟨after, none_, _⟩ := resume_node ends
        have after : n.memberEnd resume = n below.point := after
        have none_ : n resume = none := none_
        unfold Known at known
        obtain ⟨p, at_, _⟩ := (Option.any_eq_true _ _).mp known
        simp [NodeMap.stateNode, none_, after, at_]
      · cases read

omit [DecidableEq Ty] in
theorem Stood.initial (entry : ∀ a, PointReading.act (Code.entry (P := P) R.code) a = a) :
    Stood R.nodeOf R.prog (Machine.start R.code) := by
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨.own (entry _) (fun _ => ?_) .nil, fun _ e => by cases e⟩
  exact EntryStart.act_fst _

/-- A single transition only uses the row and continuation checks
at its source. The destination need not have been checked yet. -/
theorem Stood.step {u v : Machine P} {src : StepSource}
    (old : Stood R.nodeOf R.prog u)
    (path : Reaches R.code R.env (Machine.start R.code) u)
    (step : stepAt R.code R.env u src = some v) (limit : NoneTaken v)
    (rows : RowsAt R u) (points : PointsRead R u) : Stood R.nodeOf R.prog v := by
    have after := path.tail step
    cases src with
    | terminate =>
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold terminateStep at step
      split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      exact fun t ht => old t ht
    | host s =>
      intro y mem
      rcases host_waits step y mem with there | ⟨x, hx, k, d, ws, nx, v0, v1, md, rfl⟩
      · exact old y there
      · obtain ⟨stand, go⟩ := old x hx
        refine ⟨stand, fun next e => ?_⟩
        obtain rfl := Option.some.inj e
        exact go _ (by rw [md]; rfl)
    | strand s =>
      obtain ⟨n', es, raw⟩ := stepBy_next step
      obtain rfl := ReplaySteps.commitOf step raw
      obtain ⟨going, ⟨x, here, live⟩, room⟩ := stepStrand_next_shape raw
      have idx : x.id = s := by simpa using List.find?_some here
      subst idx
      have hx := List.mem_of_find?_eq_some here
      obtain ⟨stand, go⟩ := old x hx
      have inv := FrameStep.inv_reaches path (FrameStep.inv_start R.code)
      intro y mem
      have apart : (y.frames.map Frame.act).Nodup := (List.nodup_append.mp
        (StrandOrigins.everyone after _ _ (strand?_of_nodup (distinct_of_reaches after).strands mem)).nodup).1
      have run_ : ∀ {X : Strand P}, X.mode = .run → Standing R.nodeOf R.prog X.id X.frames →
          Standing R.nodeOf R.prog X.id X.frames ∧ ∀ next, CallProof.next? X.mode = some next → Continues X next := by
        intro X md stands
        refine ⟨stands, fun next e => ?_⟩
        rw [md] at e
        cases e
      cases owes : x.pending with
      | cons p rest =>
        have mem : y ∈ n'.strands := mem
        rw [stepStrand_pending going here live room owes] at raw
        rcases ReplaySteps.pending_strands raw with ⟨_, _, _, e⟩ | ⟨_, _, e⟩
        all_goals
          rw [e] at mem
          rcases CallProof.out_set mem with rfl | there
          · exact ⟨stand, go⟩
          · exact old y there
      | nil =>
        by_cases run : x.mode = .run
        · cases frames : x.frames with
          | nil =>
            rw [stepStrand_row going here live room owes run] at raw
            simp [rowStep, frames] at raw
          | cons f fs =>
            obtain ⟨store, evs, ctl, m2, e, row, control, eq⟩ := ReplaySteps.rowNext step here owes run frames
            generalize rowStamp R.code u store x f fs ctl = stamp at control
            generalize windowBoundary R.code u.store store x f fs ctl = boundary at control
            have there : y ∈ m2.strands := by
              rw [eq] at mem
              exact mem
            have runs : RunningFrame R.code R.env u x.id x f := ⟨path, going, here, owes, run, fs, frames⟩
            obtain ⟨entryOwn, conts⟩ := points _ _ _ _ runs frames store evs ctl row
            have same := ReplaySteps.stamped_counts u x.id store evs stamp
            have same_ := ReplaySteps.stamped_strands u x.id store evs stamp
            have fMem : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
            have owner := StrandOrigins.frameOwner path here fMem
            rw [frames] at stand
            have ran := CallProof.control_ran (c := R.code) (new := fun a => ¬ FrameStep.Allocated u a)
              (st := windowStrand { x with steps := x.steps + 1 } fs ctl boundary) frames run ⟨_, _, _, _, row⟩ (fun a no al => no
                ⟨by rw [same]; exact al.1, FrameStep.reservedGrow al.2 fun y => Nat.le_of_eq (by rw [same])⟩)
              control y there
            have ordinary (own_ : f.readAct = f.act)
                (group : ¬ ∃ ms cells next, ctl = .overlap ms cells next)
                (calls : ¬ ∃ entry args dests resume, ctl = .call entry args dests resume) :
                Standing R.nodeOf R.prog y.id y.frames ∧
                  ∀ next, CallProof.next? y.mode = some next → Continues y next := by
              rcases ran with there | ⟨move, _, idEq⟩ | ⟨born, began⟩
              · rw [same_] at there
                exact old y there
              · have later : ∀ a : ActId, ¬ FrameStep.Allocated u a → a.1 = f.origin → a.2 ≠ 0 := by
                  intro a no org zero
                  refine no ⟨?_, ?_⟩
                  · rw [zero]
                    exact inv.first _
                  · rw [org]
                    exact owner.used
                have homes := StrandOrigins.homes after _ _
                  (strand?_of_nodup (distinct_of_reaches after).strands mem)
                have opened : ∀ a, (¬ FrameStep.Allocated u a ∧ a.1 = f.origin) → a.2 ≠ 0 :=
                  fun a h => later a h.1 h.2
                have noGroup : ∀ ms cells next, ctl ≠ .overlap ms cells next :=
                  fun a b c eq => group ⟨a, b, c, eq⟩
                obtain ⟨stands, waits⟩ := row_stands stand own_ (fun a b c d eq => calls ⟨a, b, c, d, eq⟩)
                  noGroup opened entryOwn (conts own_) (tighten noGroup homes move)
                have idEq : y.id = x.id := idEq
                rw [idEq]
                exact ⟨stands, waits⟩
              · rcases began with ⟨_, group'⟩ | ⟨p, args, dest, next, walk, eq, one⟩
                · exact absurd group' group
                · subst eq
                  refine run_ ?_ ?_
                  · exact born.1
                  rw [one]
                  exact .own (entryOwn _) (fun _ => rfl) .nil
            rcases (rows _ _ _ _ runs frames).2 with ⟨fn, j, c, a, node, _, inBody, ok⟩ | ⟨below, tail, rfl, ends⟩ | lib
            · rw [show R.result u x f = .ok store evs ctl from row] at ok
              obtain ⟨seen, read, _⟩ := checked_control ok
              by_cases group : ∃ ms cells next, ctl = .overlap ms cells next
              · obtain ⟨ms, cells, next, rfl⟩ := group
                have accepted : ms.isEmpty = false ∧ MemberControl.launch store c.body fn R.nodeOf f
                    (u.counts f.origin).started node ms next = true := by
                  cases ms with
                  | nil => simp [MemberControl.read] at read
                  | cons pair ms =>
                    obtain ⟨p, args⟩ := pair
                    simp only [MemberControl.read] at read
                    split at read
                    · rename_i ok
                      exact ⟨rfl, ok⟩
                    · cases read
                have running : Launch.Running R.code R.env u x f fs store evs (.overlap ms cells next) :=
                  ⟨going, here, live, room, owes, run, frames, row⟩
                have choice := ((launch_choice running step accepted.1).mp limit).2
                have e := ReplaySteps.inOrder_strands (by rw [same]; exact choice) control
                rw [e] at there
                rcases CallProof.out_set there with rfl | there
                · refine run_ ?_ ?_
                  · exact run
                  have check := accepted.2
                  simp only [MemberControl.launch, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at check
                  have first : f.act.2 = 0 → f.act.1 = x.id := stand.first f List.mem_cons_self check.1.1.1
                  have queue := MemberControl.queued (store := store)
                    (site := ((u.afterStampedRow x.id store evs stamp).counts f.origin).sites) ms
                    ((u.afterStampedRow x.id store evs stamp).setCounts f.origin
                      { (u.afterStampedRow x.id store evs stamp).counts f.origin with
                        sites := ((u.afterStampedRow x.id store evs stamp).counts f.origin).sites + 1 }) 0 node
                    (by rw [StepWalk.counts_setCounts, same]; exact check.2)
                  have split : ∀ (A : List (Frame P)) (g : Frame P), A ++ g :: fs = (A ++ [g]) ++ fs := by simp
                  have apart : (((inOrderMembers _ _ _ _ _).2 ++ ({ f with point := next } :: fs)).map
                    Frame.act).Nodup := apart
                  rw [split, List.map_append] at apart
                  show Standing R.nodeOf R.prog x.id ((inOrderMembers _ _ _ _ _).2 ++ ({ f with point := next } :: fs))
                  rw [split]
                  obtain ⟨_, inProg, _, _, rfl⟩ := nodeAt?_some inBody
                  refine standing_queue queue inProg (fun g hg => ?_) (List.nodup_append.mp apart).1 first stand.tail
                  rcases List.mem_append.mp hg with hg | hg
                  · obtain ⟨_, _, _, _, j, act⟩ := CallProof.inOrder_points _ _ _ _ _ g hg
                    refine .inr ?_
                    rw [act]
                    refine ⟨rfl, fun eq => ?_⟩
                    have le := lengthLe owner.under
                    have len := congrArg List.length (show f.origin ++ [j] = x.id from eq)
                    rw [List.length_append, List.length_singleton] at len
                    omega
                  · rw [List.mem_singleton.mp hg]
                    exact .inl rfl
                · rw [same_] at there
                  exact old y there
              · by_cases calls : ∃ entry args dests resume, ctl = .call entry args dests resume
                · obtain ⟨p, args, dests, resume, rfl⟩ := calls
                  have e := Strands.call_strands control
                  rw [e] at there
                  rcases CallProof.out_set there with rfl | there
                  · refine run_ ?_ (.own (entryOwn _) (fun zero => ?_) ?_)
                    · exact run
                    · have some_ := inv.first f.origin
                      rw [← same] at some_
                      exact absurd (show ((u.afterStampedRow x.id store evs stamp).counts f.origin).acts = 0 from zero)
                        (by omega)
                    · by_cases own_ : f.readAct = f.act
                      · exact stand.goes_on own_ rfl (conts own_ resume List.mem_cons_self)
                      · exact member_calls stand own_ read
                  · rw [same_] at there
                    exact old y there
                · have own_ : f.readAct = f.act := by
                    apply Classical.byContradiction
                    intro diff
                    have different := beq_eq_false_iff_ne.mpr diff
                    cases ctl <;> first
                      | exact group ⟨_, _, _, rfl⟩
                      | exact calls ⟨_, _, _, _, rfl⟩
                      | simp [MemberControl.read, different] at read
                  exact ordinary own_ group calls
            · have fin := (MemberControl.handover ends).1
              rw [fin] at row
              cases row
              rcases ran with there | ⟨move, _, idEq⟩ | ⟨_, began⟩
              · rw [same_] at there
                exact old y there
              · have shape := returned move
                have idEq : y.id = x.id := idEq
                refine run_ ?_ ?_
                · exact shape.2
                rw [shape.1, idEq]
                exact stand.tail
              · rcases began with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, _, eq, _⟩ <;> cases eq
            · obtain ⟨kind, single⟩ := lib.ends (store := store) (events := evs) (ctl := ctl) row
              apply ordinary lib.own
              · rintro ⟨ms, cells, next, eq⟩
                exact single ms cells next eq
              · rintro ⟨entry, args, dests, resume, rfl⟩
                rcases kind with bad | ⟨_, bad⟩
                · exact bad
                · cases bad
        · rcases CallProof.strand_moves (new := fun _ => False) here
              (fun _ _ _ _ md => run md) raw y mem with there | ⟨move, _, idEq⟩ | ⟨_, _, _, _, _, _, _, no, _⟩
          · exact old y there
          · rw [idEq]
            rcases late_move run move with ⟨fr, nx⟩ | ⟨f, rest, p, fr, nx, gs, md⟩ | ⟨gs, md⟩
            · refine ⟨by rw [fr]; exact stand, fun next e f rest shape => ?_⟩
              exact go next (by rw [← nx]; exact e) f rest (by rw [← fr]; exact shape)
            · obtain ⟨own_, there⟩ := go p nx f rest fr
              rw [fr] at stand
              refine ⟨?_, fun next e => ?_⟩
              · rw [gs]
                exact stand.goes_on own_ rfl there
              · rw [md] at e
                cases e
            · refine ⟨?_, fun next e => ?_⟩
              · rw [gs]
                exact .nil
              · rw [md] at e
                cases e
          · exact no.elim

/-- Before `last`, while no site has been taken, every strand's frames stand, where the check of
a machine's rows may take that the frames there do. Nothing is asked of a machine
after `last`. -/
theorem stood_of {last : Machine P} (entry : ∀ a, PointReading.act (Code.entry (P := P) R.code) a = a)
    (rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → Stood R.nodeOf R.prog u →
      RowsAt R u)
    (points : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → PointsRead R u)
    (reach : Reaches R.code R.env (Machine.start R.code) m) (finish : Reaches R.code R.env m last)
    (limit : NoneTaken m) : Stood R.nodeOf R.prog m := by
  refine reaches_invariant (c := R.code) (env := R.env)
    (fun m : Machine P => Reaches R.code R.env m last → NoneTaken m → Stood R.nodeOf R.prog m) ?_ ?_ reach finish limit
  · exact fun _ _ => Stood.initial (R := R) entry
  · intro u v src path ih step finish limit
    have more : Reaches R.code R.env u last := .step _ _ _ _ step finish
    have before : NoneTaken u := limit.before path (.step _ _ _ _ step (.refl _))
    have old := ih more before
    exact Stood.step old path step limit (rows u path more before old) (points u path more before)

/-- While no site has been taken every strand's frames stand. -/
theorem stood {last : Machine P} (entry : ∀ a, PointReading.act (Code.entry (P := P) R.code) a = a)
    (rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → RowsAt R u)
    (points : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → PointsRead R u)
    (reach : Reaches R.code R.env (Machine.start R.code) m) (finish : Reaches R.code R.env m last)
    (limit : NoneTaken m) : Stood R.nodeOf R.prog m :=
  stood_of entry (fun u path more none_ _ => rows u path more none_) points reach finish limit

/-- A waiting join has no reduction cells. -/
def PlainJoins (u : Machine P) : Prop :=
  ∀ x ∈ u.strands, ∀ ids cells next, x.mode = .joining ids cells next → cells = []

omit [PointReading P] [DecidableEq Ty] in
theorem PlainJoins.initial (c : C) : PlainJoins (P := P) (Machine.start c) := by
  intro x mem _ _ _ e
  obtain rfl := List.mem_singleton.mp mem
  cases e

theorem PlainJoins.step {u v : Machine P} {src : StepSource}
    (old : PlainJoins u) (path : Reaches R.code R.env (Machine.start R.code) u)
    (step : stepAt R.code R.env u src = some v) (limit : NoneTaken v)
    (rows : RowsAt R u) : PlainJoins v := by
    cases src with
    | terminate =>
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold terminateStep at step
      split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      exact fun t ht => old t ht
    | host s =>
      intro y mem ids cells next e
      rcases host_waits step y mem with there | ⟨x, hx, k, d, ws, nx, v0, v1, md, rfl⟩
      · exact old y there _ _ _ e
      · cases e
    | strand s =>
      obtain ⟨n', es, raw⟩ := stepBy_next step
      obtain rfl := ReplaySteps.commitOf step raw
      obtain ⟨going, ⟨x, here, live⟩, room⟩ := stepStrand_next_shape raw
      have idx : x.id = s := by simpa using List.find?_some here
      subst idx
      have hx := List.mem_of_find?_eq_some here
      have inv := FrameStep.inv_reaches path (FrameStep.inv_start R.code)
      intro y mem ids cells next e
      have mem : y ∈ n'.strands := mem
      rcases CallProof.strand_turn inv here raw with same | ⟨X, _, _, _, turn, all⟩
      · exact old y (same y mem) _ _ _ e
      · rcases all y mem with rfl | ⟨there, _⟩ | ⟨_, md, _⟩
        · rcases turn with ⟨f, fs, store, evs, ctl, ran, turn⟩ | late
          · rcases turn.cells ids cells next e with none_ | ⟨took, ms, nx, rfl⟩
            · exact none_
            · have took : R.env.overlap f.origin (u.counts f.origin).sites = true := took
              have running : Launch.Running R.code R.env u x f fs store evs (.overlap ms cells nx) :=
                ⟨going, here, live, room, ran.owes, ran.mode, ran.frames, ran.row⟩
              have some_ : ms.isEmpty = false := by
                have runs : RunningFrame R.code R.env u x.id x f :=
                  ⟨path, going, here, ran.owes, ran.mode, fs, ran.frames⟩
                rcases (rows _ _ _ _ runs ran.frames).2 with
                  ⟨fn, j, c, a, node, _, _, ok⟩ | ⟨below, tail, rfl, ends⟩ | lib
                · rw [show R.result u x f = .ok store evs (.overlap ms cells nx) from ran.row] at ok
                  obtain ⟨seen, read, _⟩ := checked_control ok
                  cases ms with
                  | nil => simp [MemberControl.read] at read
                  | cons => rfl
                · have row := ran.row
                  rw [(MemberControl.handover ends).1] at row
                  cases row
                · exact ((lib.ends (store := store) (events := evs) (ctl := .overlap ms cells nx)
                    ran.row).2 ms cells nx rfl).elim
              have choice := ((launch_choice running step some_).mp limit).2
              exact absurd (took.symm.trans choice) (by decide)
          · exact old x hx _ _ _ (late.joins ids cells next e).1
        · exact old y there _ _ _ e
        · rw [md] at e
          cases e

/-- A join that waits while no site has been taken has no reduction cells. -/
theorem joins_plain {last : Machine P} (rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → RowsAt R u)
    (reach : Reaches R.code R.env (Machine.start R.code) m) (finish : Reaches R.code R.env m last)
    (limit : NoneTaken m) :
    ∀ x ∈ m.strands, ∀ ids cells next, x.mode = .joining ids cells next → cells = [] := by
  refine reaches_invariant (c := R.code) (env := R.env) (fun m : Machine P => Reaches R.code R.env m last →
    NoneTaken m → ∀ x ∈ m.strands, ∀ ids cells next, x.mode = .joining ids cells next → cells = []) ?_ ?_ reach finish limit
  · exact fun _ _ => PlainJoins.initial R.code
  · intro u v src path ih step finish limit
    have more : Reaches R.code R.env u last := .step _ _ _ _ step finish
    have before : NoneTaken u := limit.before path (.step _ _ _ _ step (.refl _))
    have old := ih more before
    exact PlainJoins.step (R := R) old path step limit (rows u path more before)

omit [Code C P] [DecidableEq Ty] in
/-- What the simulation asks of a strand that waits. -/
theorem Stood.waits {n : NodeMap P Ty} {prog : OwnProgram Ty} (h : Stood n prog m) {t : Strand P} (mem : t ∈ m.strands)
    (plain : ∀ ids cells next, t.mode = .joining ids cells next → cells = []) : WaitsInFrame t := by
  have go := (h t mem).2
  unfold WaitsInFrame
  cases md : t.mode with
  | run => trivial
  | joining ids cells next => exact ⟨plain _ _ _ md, go next (by rw [md]; rfl)⟩
  | host _ _ _ next _ => exact go next (by rw [md]; rfl)
  | atomic _ _ _ next => exact go next (by rw [md]; rfl)

omit [DecidableEq Ty] in
/-- What the simulation asks of a frame that runs a row. -/
theorem Stood.readings (h : Stood R.nodeOf R.prog m) (points : PointsRead R m) : FrameReadings R m := by
  intro s t f rest runs frames
  have mem := List.mem_of_find?_eq_some runs.2.2.1
  have stand := (h t mem).1
  rw [frames] at stand
  refine ⟨fun atNode => ?_, ?_, points s t f rest runs frames⟩
  · have stands := stand
    cases stands with
    | own here => exact .inl here
    | member _ _ _ _ _ _ _ _ here _ =>
      rcases here with none_ | ends
      · exact stand.speaks R.code none_
      · exact absurd (resume_node ends).2.1 atNode
  · intro below tail eq ends
    subst eq
    cases stand with
    | own here => exact absurd here.symm (MemberControl.handover ends).2.2.1
    | member _ _ ds cs _ _ goes _ _ rest _ => exact ⟨ds, cs, rest.speaks R.code goes⟩

/-! ## The order of the activations a shift passes over -/

section
variable {c : C} {env : Env} {last : Machine P} {t : Strand P}

omit [PointReading P] in
/-- The next activation of the origin a frame runs in is above that frame's and
all under it that are no member's first. -/
theorem next_above (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m last)
    (found : m.strand? t.id = some t) {hidden : List (Frame P)} {f : Frame P} {rest : List (Frame P)}
    (frames : t.frames = hidden ++ f :: rest) :
    ∀ g ∈ f :: rest, (g.act.2 = 0 → g.act.1 = t.id) →
      (order last).rank g.act < (order last).rank (f.origin, (m.counts f.origin).acts) := by
  have growth := StrandTrace.growth reach path
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have there : ∀ g ∈ f :: rest, g ∈ t.frames := fun g mem => by
    rw [frames]
    exact List.mem_append_right _ mem
  have used : ∀ g ∈ f :: rest, g.act.2 < (m.counts g.act.1).acts := fun g mem =>
    (inv.acts _ (StrandOrigins.frameLive reach found (there g mem))).1
  have home := StrandOrigins.homes reach _ _ found f (there f List.mem_cons_self)
  have falls := descends reach t (List.mem_of_find?_eq_some found)
  rw [frames, List.map_append] at falls
  have falls : (f.act :: rest.map Frame.act).Pairwise Falls := (List.pairwise_append.mp falls).2.1
  intro g mem first
  have plain : g.act.2 = 0 → (order last).home g.act.1 = g.act.1 := fun zero => by
    rw [first zero]
    exact home_present growth ⟨t, found⟩
  rcases List.mem_cons.mp mem with eq | under
  · subst eq
    refine rank_level plain (by rw [home]) (.inl ⟨home, ?_⟩) (inv.first _)
    rw [← home]
    exact used g List.mem_cons_self
  · obtain ⟨le, level⟩ := (List.pairwise_cons.mp falls).1 g.act (List.mem_map_of_mem under)
    rw [home] at le level
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact rank_under growth plain lt (used g mem) _
    · refine rank_level plain eq ((level eq).imp (fun h => ⟨h.1, ?_⟩) (·.1)) (inv.first _)
      rw [← h.1]
      exact used g mem

omit [DecidableEq Ty] in
/-- The activation of a member that ends is above every activation the induction
shows on its strand. -/
theorem member_above {n : NodeMap P Ty} {prog : OwnProgram Ty} (reach : Reaches c env (Machine.start c) m)
    (path : Reaches c env m last) (found : m.strand? t.id = some t) {f below : Frame P} {tail : List (Frame P)}
    (frames : t.frames = f :: below :: tail) (diff : f.act ≠ f.readAct) (stand : Standing n prog t.id t.frames) :
    f.act = (f.origin, 0) ∧ f.origin ≠ t.id ∧
      ∀ g ∈ stack n t.frames, (order last).rank g.act < (order last).rank (f.origin, 0) := by
  have growth := StrandTrace.growth reach path
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have fMem : f ∈ t.frames := by rw [frames]; exact List.mem_cons_self
  have home := StrandOrigins.homes reach _ _ found f fMem
  have falls := descends reach t (List.mem_of_find?_eq_some found)
  rw [frames] at falls
  have falls : (f.act :: (below :: tail).map Frame.act).Pairwise Falls := falls
  have zero : f.act.2 = 0 ∧ f.act.1 ≠ t.id := by
    rw [frames] at stand
    cases stand with
    | own here => exact absurd here.symm diff
    | member _ _ _ _ zero other => exact ⟨zero, other⟩
  refine ⟨Prod.ext home zero.1, by rw [← home]; exact zero.2, fun g mem => ?_⟩
  obtain ⟨h, there, own_, act⟩ := stand.owners c g mem
  rw [act]
  have used := (inv.acts _ (StrandOrigins.frameLive reach found there)).1
  have under : h ∈ below :: tail := by
    rw [frames] at there
    rcases List.mem_cons.mp there with rfl | later
    · exact absurd own_.symm diff
    · exact later
  have plain : h.act.2 = 0 → (order last).home h.act.1 = h.act.1 := fun zero => by
    rw [stand.first h there own_ zero]
    exact home_present growth ⟨t, found⟩
  obtain ⟨le, level⟩ := (List.pairwise_cons.mp falls).1 h.act (List.mem_map_of_mem under)
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact rank_under growth plain (by rw [← home]; exact lt) used 0
  · rcases level eq with ⟨_, lt⟩ | ⟨first, ne⟩
    · rw [zero.1] at lt
      exact absurd lt (Nat.not_lt_zero _)
    · have root := stand.first h there own_ first
      have owner := StrandOrigins.frameOwner reach found fMem
      rw [root] at eq ne
      rw [home] at eq ne
      exact absurd (Lineage.equal owner.under (Nat.le_of_eq eq.symm)) ne

end

end Kernel.InOrder
