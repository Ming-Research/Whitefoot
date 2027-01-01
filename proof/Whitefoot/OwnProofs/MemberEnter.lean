module

public import Whitefoot.OwnProofs.MemberPieces
public import Whitefoot.ConcurrencyProof.FrameStep

/-!
# A launch in turns

The machine launches a group in one step. The induction goes to the first
member's node, records the launch, begins one member a turn and goes on in the
first member's origin. The last machine is that of the boundary after the
launch, with the first member speaking for the starter.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [PointReading P]

/-! ## What the turns do, at a boundary -/

section
variable (clock : Numbering) (n : NodeMap P Ty) {s o : StrandId} {site : Nat}

theorem project_next (m : Machine P) (i : Nat) (args : List (String × Held)) :
    project clock n (beginNext s o site m i args) = beginNext s o site (project clock n m) i args :=
  (project_emit clock n (inOrderNext m o site i args) s _).symm

theorem project_each (as : List (List (String × Held))) (m : Machine P) (i : Nat) :
    project clock n (beginEach s o site m i as) = beginEach s o site (project clock n m) i as := by
  induction as generalizing m i with
  | nil => rfl
  | cons args rest ih =>
    change project clock n (beginEach s o site (beginNext s o site m i args) (i + 1) rest) =
      beginEach s o site (beginNext s o site (project clock n m) i args) (i + 1) rest
    rw [ih, project_next]

theorem view_ids (m : Machine P) :
    (project clock n m).strands.map (·.id) = m.strands.map (·.id) := by
  change (m.strands.map (strand Point.own (stack n) clock.number)).map (·.id) = _
  rw [List.map_map]
  rfl

theorem each_strands {Q : Type} (as : List (List (String × Held))) (m : Machine Q) (i : Nat) :
    (beginEach s o site m i as).strands = m.strands := by
  induction as generalizing m i with
  | nil => rfl
  | cons args rest ih => exact (ih (beginNext s o site m i args) (i + 1)).trans (begin_strands m i args)

theorem each_ended {Q : Type} (as : List (List (String × Held))) (m : Machine Q) (i : Nat) :
    (beginEach s o site m i as).ended = m.ended := by
  induction as generalizing m i with
  | nil => rfl
  | cons args rest ih => exact (ih (beginNext s o site m i args) (i + 1)).trans (begin_ended m i args)

theorem each_objects {Q : Type} (as : List (List (String × Held))) (m : Machine Q) (i : Nat) :
    (beginEach s o site m i as).objects = m.objects := by
  induction as generalizing m i with
  | nil => rfl
  | cons args rest ih => exact (ih (beginNext s o site m i args) (i + 1)).trans (begin_objects m i args)

/-- Member arguments are references. Installing them cannot introduce
an owned handle, even between successive installations. -/
private theorem next_handles {Q : Type} (m : Machine Q) (i : Nat)
    {args : List (String × Held)} (refs : ∀ z ∈ args, z.2.targets.isSome = true) :
    ∀ z ∈ (beginNext s o site m i args).store.roots, ∀ x ∈ z.2.handleList, z ∈ m.store.roots := by
  unfold beginNext
  rw [FrameStep.emit_store]
  let id : ActId := (o ++ [(m.counts o).started], 0)
  suffices ∀ b : Store, ∀ z ∈ (bindArgs b id args).roots, ∀ x ∈ z.2.handleList, z ∈ b.roots from
    this m.store
  unfold bindArgs
  induction args with
  | nil => exact fun _ _ h _ _ => h
  | cons first rest ih =>
    obtain ⟨n, v⟩ := first
    have reference : v.targets.isSome = true := refs (n, v) List.mem_cons_self
    have empty : v.handleList = [] := by
      cases v with
      | owned => cases reference
      | ref => rfl
      | range => rfl
    intro b z mem x has
    have inStep := ih (fun e he => refs e (List.mem_cons_of_mem _ he))
      (b.setRoot (.binding id n) (some v)) z mem x has
    rcases List.mem_cons.mp inStep with rfl | old
    · change x ∈ v.handleList at has
      rw [empty] at has
      cases has
    · exact (List.mem_filter.mp old).1

omit [PointReading P] in
private theorem each_handles {Q : Type} (m : Machine Q) (i : Nat)
    (es : Launch.Entries P) (refs : ∀ e ∈ es, ∀ z ∈ e.2, z.2.targets.isSome = true) :
    ∀ z ∈ (beginEach s o site m i (es.map Prod.snd)).store.roots, ∀ x ∈ z.2.handleList, z ∈ m.store.roots := by
  induction es generalizing m i with
  | nil => exact fun _ h _ _ => h
  | cons e es ih =>
    intro z mem x has
    exact next_handles (s := s) (o := o) (site := site) m i (refs e List.mem_cons_self) z
      (ih (beginNext s o site m i e.2) (i + 1) (fun j hj => refs j (List.mem_cons_of_mem _ hj)) z mem x has) x has

/-- A checked chain passes each member references to the starter's bindings. -/
theorem chain_arguments {store : Store} {b : Body Ty} {fn : Nat} {starter : Frame P} {next : P} {ms : Launch.Entries P}
    {prev : Node Ty} {k : Nat} (check : MemberControl.chain store b fn n starter next prev k ms = true) :
    ∀ e ∈ ms, MemberControl.arguments store b starter.act e.2 = true := by
  induction ms generalizing prev k with
  | nil => exact fun _ mem => by cases mem
  | cons first ms ih =>
    obtain ⟨pt, args⟩ := first
    simp only [MemberControl.chain, Bool.and_eq_true] at check
    obtain ⟨⟨_, passed⟩, rest⟩ := check
    split at rest
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact passed
      · exact ih (Bool.and_eq_true_iff.mp rest).2 e later
    · cases rest

end

theorem append_path {Q : Type} {goes : Machine Q → StepSource → Machine Q → Prop} {a b d : Machine Q}
    (first : StepPath goes a b) : StepPath goes b d → StepPath goes a d := by
  induction first with
  | refl => exact id
  | step _ _ _ _ head _ ih => exact fun rest => .step _ _ _ _ head (ih rest)

variable [Code C P] (R : Realized C P Ty) (sizes : Extra) (last : Machine P)

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "startTo" => StepPath (Timed R.code R.env sizes) (Machine.start R.code)
local notation "S₀" => run R (ofExtra sizes) (order last) (free (P := P))

/-- The strand that launches while its group is begun. -/
def entering (t : Strand P) (f : Frame P) (fs : List (Frame P)) (q : Point P) (k : Nat) : Strand (Point P) :=
  { mapped t with frames := { own f with point := q } :: stack R.nodeOf fs, pending := [], steps := k }

/-- The first member's node, with the machine and the values of the launch. -/
def installing (u : Machine P) (f : Frame P) (entry : P) : Point P :=
  .moving entry u (R.val u (original (own f)))

variable {R sizes last} {u v : Machine P} {t : Strand P} {f : Frame P} {fs : List (Frame P)} {next entry : P}
  {cells : List Cell} {ms : Launch.Entries P}

/-- The first turn goes to the first member's node. It is the machine's step of
the row the induction reads there. -/
theorem enter_first {args : List (String × Held)}
    (running : Launch.Running R.code R.env u t f fs u.store [] (.overlap ((entry, args) :: ms) cells next))
    (here : f.readAct = f.act) :
    stepAt (Program.mk R.code) (environment (ofExtra sizes) R.env) (view u) (.strand t.id) =
      some ((view u).setStrand
        (entering R sizes t f fs (.launching f.point entry) (boundary sizes t.id t.steps + 1))) := by
  have look : (view u).strand? t.id = some (mapped t) := by
    unfold project
    rw [lookup, running.lookup]
    rfl
  have md : (mapped t).mode = .run := by
    change mode Point.own t.mode = _
    rw [running.mode]
    rfl
  let tick : Strand (Point P) := { mapped t with steps := (mapped t).steps + 1 }
  have frames : tick.frames = own f :: stack R.nodeOf fs :=
    (congrArg (stack R.nodeOf) running.frames).trans (own_push R.nodeOf f _ here)
  have ran : execRow tick.reach (Code.rowAt (Program.mk R.code) (own f).point (own f).act) (view u).store [] =
      .ok (view u).store [] (.goto (.launching f.point entry)) := by
    change execRow t.reach (row (control f.point none) (Code.rowAt R.code f.point f.act)) u.store [] = _
    rw [exec, running.row]
    rfl
  have unchanged : (view u).afterRow tick.id (view u).store [] = view u := by
    unfold Machine.afterRow
    rw [List.map_nil, Machine.emit_nil]
    rfl
  have pending : (mapped t).pending = [] := running.empty
  have shape : entering R sizes t f fs (.launching f.point entry) (boundary sizes t.id t.steps + 1) =
      { tick with frames := { own f with point := .launching f.point entry } :: stack R.nodeOf fs } := by
    have whole : ∀ (F : List (Frame (Point P))) (E : List Pending) (K : Nat), (mapped t).pending = E →
        ({ mapped t with frames := F, pending := E, steps := K } : Strand (Point P)) =
          { mapped t with frames := F, steps := K } := by
      rintro _ _ _ rfl
      rfl
    exact whole _ _ _ pending
  rw [stepAt, stepBy, running_at (show (view u).ended = none from running.live) look
    (show (mapped t).completed = false from running.active) ((exhausted_project _ _ _ _).trans running.room)
    pending md, row_control frames (.inl rfl) ran, unchanged, shape]
  rfl

omit [Code C P] in
private theorem entering_origin {B : Machine (Point P)} (kept : B.strands = (view u).strands)
    (found : u.strand? t.id = some t) (frames : t.frames = f :: fs) (q : Point P) (k : Nat) :
    (B.setStrand (entering R sizes t f fs q k)).originOf t.id = B.originOf t.id := by
  have look : B.strand? t.id = some (mapped t) := by
    unfold Machine.strand?
    rw [kept]
    change (view u).strand? t.id = _
    unfold project
    rw [lookup, found]
    rfl
  have org : (mapped t).origin = f.origin := by
    refine (strand_origin (ofExtra sizes) R.nodeOf t).trans ?_
    simp only [Strand.origin, frames]
  unfold Machine.originOf
  have own_ : (if t.id = (entering R sizes t f fs q k).id then entering R sizes t f fs q k else mapped t) =
      entering R sizes t f fs q k := ite_eq_left rfl
  rw [look_setStrand, look, Option.map_some, own_]
  exact (show (entering R sizes t f fs q k).origin = f.origin from rfl).trans org.symm

/-- A turn at the first member's node. -/
theorem enter_shift {B B' : Machine (Point P)} {q : Point P} {k : Nat} (live : B.ended = none)
    (kept : B.strands = (view u).strands)
    (found : u.strand? t.id = some t) (active : t.completed = false) (md : t.mode = .run)
    (waits : idle R q = true) (node : nodes R.nodeOf q = R.nodeOf entry)
    (shifts : (S₀).Shifts (B.setStrand (entering R sizes t f fs q k)) t.id { own f with point := q }
      (stack R.nodeOf fs) f.origin (B'.setStrand (entering R sizes t f fs q k))) :
    (S₀).Steps (B.setStrand (entering R sizes t f fs q k)) (.strand t.id)
      (B'.setStrand (entering R sizes t f fs (installing R u f entry) (k + 1))) := by
  have look : (B.setStrand (entering R sizes t f fs q k)).strand? t.id = some (entering R sizes t f fs q k) := by
    have there : B.strand? t.id = some (mapped t) := by
      unfold Machine.strand?
      rw [kept]
      change (view u).strand? t.id = _
      unfold project
      rw [lookup, found]
      rfl
    rw [look_setStrand, there]
    exact congrArg some (ite_eq_left rfl)
  have mode_ : (entering R sizes t f fs q k).mode = .run := by
    change mode Point.own t.mode = _
    rw [md]
    rfl
  exact .shift ⟨entering R sizes t f fs q k, { own f with point := q }, stack R.nodeOf fs, installing R u f entry,
    f.origin, _, live, look, active, rfl, mode_, rfl, waits, node.symm, shifts,
    (setStrand_twice B' (v := entering R sizes t f fs q k)
      (w := entering R sizes t f fs (installing R u f entry) (k + 1)) rfl).symm⟩

omit [Code C P] in
/-- The machines at which members begin are between the two boundaries. -/
theorem enter_mid {B : Machine (Point P)} {k : Nat} (live : u.ended = none) (found : u.strand? t.id = some t)
    (active : t.completed = false) (frames : t.frames = f :: fs) (here : f.readAct = f.act)
    (kept : B.strands = (view u).strands) (node : hasNode R (.own entry) = true)
    (lo : boundary sizes t.id t.steps < k) (hi : k < boundary sizes t.id (t.steps + 1))
    (objects : B.objects = u.objects)
    (handles : ∀ z ∈ B.store.roots, ∀ o ∈ z.2.handleList, z ∈ u.store.roots) :
    Mid R sizes u t (B.setStrand (entering R sizes t f fs (installing R u f entry) k)) :=
  mid_moving R sizes (h := own f) (p := entry) live found active
    ((congrArg (stack R.nodeOf) frames).trans (own_push R.nodeOf f _ here)) kept node lo hi objects handles

/-- Installing a sibling leaves every pending input at the original
activation, even when its target is in an earlier frame. -/
theorem input_after_begin {Q : Type} {B : Machine Q} {a : ActId} {z : String × Held}
    (s o : StrandId) (site i : Nat) (args : List (String × Held))
    (fresh : a ≠ (o ++ [(B.counts o).started], 0)) (input : SeqRun.MemberInput B.store a z) :
    SeqRun.MemberInput (beginNext s o site B i args).store a z := by
  rcases input with direct | ⟨lookup, ref, shape⟩
  · exact .inl direct
  refine .inr ⟨?_, ref, shape⟩
  rw [beginNext, FrameStep.emit_store]
  change (bindArgs B.store (o ++ [(B.counts o).started], 0) args).root? (.binding a z.1) = _
  rwa [(FrameStep.bindArgs_roots _ _ _).2 _ (fun _ eq => fresh (Root.binding.inj eq).1)]

/-- One turn begins each member, and records its bindings. -/
theorem begins_path {pieces : Machine (Point P) → StepSource → Machine (Point P) → Prop}
    (start : startTo u) (timed : Timed R.code R.env sizes u (.strand t.id) v) (finish : Reaches R.code R.env v last)
    (given : ∀ a src b, PieceOf R sizes last u t v a src b → pieces a src b)
    (live : u.ended = none) (found : u.strand? t.id = some t) (active : t.completed = false) (md : t.mode = .run)
    (frames : t.frames = f :: fs) (here : f.readAct = f.act) (node : hasNode R (.own entry) = true)
    (above : ∀ g ∈ { own f with point := installing R u f entry } :: stack R.nodeOf fs, ∀ j : Nat,
      (order last).rank g.act < (order last).rank (f.origin ++ [j], 0)) (site : Nat)
    (es : Launch.Entries P) (m : Machine P) (B : Machine (Point P)) (i k : Nat)
    (kept : B.strands = (view u).strands) (alive : B.ended = none) (objects : B.objects = u.objects)
    (handles : ∀ z ∈ B.store.roots, ∀ o ∈ z.2.handleList, z ∈ u.store.roots)
    (same : (B.counts f.origin).started = (m.counts f.origin).started)
    (homes : ∀ g ∈ (inOrderMembers m f.origin site i es).2, (order last).home g.origin = t.id)
    (passed : ∀ e ∈ es, (e.2.map Prod.fst).Nodup ∧ ∀ z ∈ e.2, SeqRun.MemberInput B.store f.act z)
    (lo : boundary sizes t.id t.steps < k) (hi : k + es.length < boundary sizes t.id (t.steps + 1)) :
    StepPath pieces
      (B.setStrand (entering R sizes t f fs (installing R u f entry) k))
      ((beginEach t.id f.origin site B i (es.map Prod.snd)).setStrand
        (entering R sizes t f fs (installing R u f entry) (k + es.length))) := by
  induction es generalizing m B i k with
  | nil => exact .refl _
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [List.length_cons] at hi
    have org := entering_origin (R := R) (sizes := sizes) (fs := fs) kept found frames (installing R u f entry) k
    have begun := begin_set (s := t.id) (o := f.origin) (site := site) B
      (entering R sizes t f fs (installing R u f entry) k) i args org
    have turn : (S₀).Steps (B.setStrand (entering R sizes t f fs (installing R u f entry) k)) (.strand t.id)
        ((beginNext t.id f.origin site B i args).setStrand
          (entering R sizes t f fs (installing R u f entry) (k + 1))) := by
      refine enter_shift alive kept found active md node rfl ?_
      rw [← begun]
      obtain ⟨names, refs⟩ := passed (pt, args) List.mem_cons_self
      refine .begins (.own pt) site i args names refs ?_ fun g mem => above g mem _
      change (order last).home (f.origin ++ [(B.counts f.origin).started]) = t.id
      rw [same]
      exact homes { point := pt, act := (f.origin ++ [(m.counts f.origin).started], 0),
                    origin := f.origin ++ [(m.counts f.origin).started] } (by rw [inOrderMembers_cons]; exact List.mem_cons_self)
    have after : (beginNext t.id f.origin site B i args).strands = (view u).strands :=
      (begin_strands B i args).trans kept
    have saved : ∀ z ∈ (beginNext t.id f.origin site B i args).store.roots,
        ∀ o ∈ z.2.handleList, z ∈ u.store.roots := by
      intro z mem x has
      exact handles z (next_handles (s := t.id) (o := f.origin) (site := site) B i
        (fun z hz => ((passed (pt, args) List.mem_cons_self).2 z hz).reference) z mem x has) x has
    refine .step _ ((beginNext t.id f.origin site B i args).setStrand
      (entering R sizes t f fs (installing R u f entry) (k + 1))) _ (.strand t.id) (given _ _ _ ⟨start, timed, finish, rfl,
      .inr (enter_mid live found active frames here kept node lo (by omega) objects handles),
      .inr (enter_mid live found active frames here after node (by omega) (by omega)
        ((begin_objects B i args).trans objects) saved),
      .inl (enter_mid live found active frames here kept node lo (by omega) objects handles), turn, md,
      .inl (enter_mid live found active frames here kept node lo (by omega) objects handles)⟩) ?_
    have started : ((inOrderNext m f.origin site i args).counts f.origin).started =
        (m.counts f.origin).started + 1 := by
      unfold inOrderNext
      rw [StepWalk.counts_setCounts]
    have fresh : f.act ≠ (f.origin ++ [(B.counts f.origin).started], 0) := by
      have lt : (order last).rank f.act < (order last).rank (f.origin ++ [(B.counts f.origin).started], 0) :=
        above _ List.mem_cons_self _
      exact fun eq => (Nat.ne_of_lt lt) (congrArg (order last).rank eq)
    have rest := ih (inOrderNext m f.origin site i args) (beginNext t.id f.origin site B i args) (i + 1) (k + 1)
      after ((begin_ended B i args).trans alive) ((begin_objects B i args).trans objects) saved
      ((begin_started B i args).trans ((congrArg (· + 1) same).trans
        started.symm))
      (fun g mem => homes g (by rw [inOrderMembers_cons]; exact List.mem_cons_of_mem _ mem))
      (fun e mem =>
        let old := passed e (List.mem_cons_of_mem _ mem)
        ⟨old.1, fun z hz => input_after_begin _ _ _ _ _ fresh (old.2 z hz)⟩) (by omega) (by omega)
    rw [show k + 1 + es.length = k + (es.length + 1) by omega] at rest
    exact rest

/-- The launch of a group is one turn for each member and three more. -/
theorem launch_passes {pieces : Machine (Point P) → StepSource → Machine (Point P) → Prop}
    (given : ∀ a src b, PieceOf R sizes last u t v a src b → pieces a src b)
    (start : startTo u) (timed : Timed R.code R.env sizes u (.strand t.id) v) (finish : Reaches R.code R.env v last)
    (running : Launch.Running R.code R.env u t f fs u.store [] (.overlap ms cells next))
    {b : Body Ty} {fn : Nat} {node : Node Ty} (body : R.prog[fn]? = some b)
    (check : MemberControl.launch u.store b fn R.nodeOf f (u.counts f.origin).started node ms next = true)
    (ordered : NoneTaken v) (stood : Stood R.nodeOf R.prog u)
    (stands : Stood R.nodeOf R.prog v) :
    StepPath pieces (view u) (view v) := by
  obtain _ | ⟨⟨entry, args⟩, ms⟩ := ms
  · simp [MemberControl.launch] at check
  have reach := originalPath R sizes start
  have reachV := reach.tail (s := .strand t.id) timed.1
  have path : Reaches R.code R.env u last := .step _ _ _ _ timed.1 finish
  have growth := StrandTrace.growth reach path
  have live := running.live
  have found := running.lookup
  have frames := running.frames
  have choice := ((launch_choice running timed.1 rfl).mp ordered).2
  have after := launch_after running choice timed.1
  obtain ⟨_, queue, chained, foundV, distinct⟩ := installed reach running check timed.1 ordered
  have parts := check
  simp only [MemberControl.launch, Bool.and_eq_true] at parts
  have here : f.readAct = f.act := beq_iff_eq.mp parts.1.1.1
  have chain := parts.2
  have edge : MemberControl.follows b fn R.nodeOf node entry = true := by
    have c := chain
    simp only [MemberControl.chain, Bool.and_eq_true] at c
    exact c.1.1.1
  have known : hasNode R (.own entry) = true := by
    have there : Known R.nodeOf R.prog entry := follows_known body edge
    exact there
  have passed : ∀ e ∈ (entry, args) :: ms,
      (e.2.map Prod.fst).Nodup ∧ ∀ z ∈ e.2, SeqRun.MemberInput u.store f.act z :=
    fun e mem => MemberControl.bindings (chain_arguments R.nodeOf chain e mem)
  -- the strand at the next boundary
  let counted := u.setCounts f.origin { u.counts f.origin with sites := (u.counts f.origin).sites + 1 }
  let made := inOrderMembers counted f.origin (u.counts f.origin).sites 0 ((entry, args) :: ms)
  let stV : Strand P := { t with frames := made.2 ++ { f with point := next } :: fs, steps := t.steps + 1 }
  let M := beginEach t.id f.origin (u.counts f.origin).sites (noted u f.origin f.point) 0
    (((entry, args) :: ms).map Prod.snd)
  have after : v = M.setStrand stV := after
  have lookV : v.strand? t.id = some stV := by
    have there : M.strand? t.id = some t := by
      unfold Machine.strand?
      rw [show M.strands = u.strands from each_strands _ _ _]
      exact found
    rw [after, look_setStrand, there]
    exact congrArg some (ite_eq_left rfl)
  have memV := List.mem_of_find?_eq_some lookV
  have queueEq : queue ++ fs = stV.frames :=
    congrArg Strand.frames (Option.some.inj (foundV.symm.trans lookV))
  let first : Frame P := { point := entry, act := (f.origin ++ [(counted.counts f.origin).started], 0),
                           origin := f.origin ++ [(counted.counts f.origin).started] }
  let others := (inOrderMembers (inOrderNext counted f.origin (u.counts f.origin).sites 0 args) f.origin
    (u.counts f.origin).sites 1 ms).2 ++ { f with point := next } :: fs
  have firstOf : stV.frames = first :: others := rfl
  have starterMem : { f with point := next } ∈ stV.frames :=
    List.mem_append_right _ List.mem_cons_self
  have belowMem : ∀ g ∈ fs, g ∈ stV.frames := fun g mem =>
    List.mem_append_right _ (List.mem_cons_of_mem _ mem)
  -- the frame that speaks for the starter there
  have stand : Standing R.nodeOf R.prog t.id (first :: others) := (stands stV memV).1
  obtain ⟨g, gs, shape, orig, _, pointEq, _⟩ := speaking_head R.code (stand.speaks R.code (follows_ready edge))
  obtain ⟨g', shape', act, dests, children, _⟩ := queued_stack chained distinct fs
  rw [queueEq, firstOf, shape] at shape'
  obtain ⟨sameHead, sameTail⟩ := List.cons.inj shape'
  rw [← sameHead] at act dests children
  rw [sameTail] at shape
  have originEq : g.origin = first.origin := (original_origin g).symm.trans (congrArg Frame.origin orig)
  have speaks_ : ({ own f with point := g.point, origin := g.origin } : Frame (Point P)) = g := by
    obtain ⟨p, a, ds, cs, o⟩ := g
    have act' : a = f.act := act
    have dests' : ds = f.dests := dests
    have children' : cs = f.children := children
    subst act' dests' children'
    rfl
  -- the numbers of the turns
  have extra := timed.2 t.id rfl t found
  simp only [extraSteps, running.empty, running.mode, frames, running.row] at extra
  have count : boundary sizes t.id (t.steps + 1) =
      boundary sizes t.id t.steps + 1 + 1 + ((entry, args) :: ms).length + 1 := by
    rw [boundary, extra]
    omega
  -- the activations under the group
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start R.code)
  have fMem : f ∈ t.frames := by rw [frames]; exact List.mem_cons_self
  have home := StrandOrigins.homes reach _ _ found f fMem
  have falls := descends reach t (List.mem_of_find?_eq_some found)
  rw [frames, List.map_cons] at falls
  have shorter : ∀ a ∈ (f :: fs).map Frame.act, a.1.length ≤ f.origin.length := by
    intro a mem
    rcases List.mem_cons.mp mem with rfl | later
    · rw [home]
      exact Nat.le_refl _
    · have le := ((List.pairwise_cons.mp falls).1 a later).1
      rw [home] at le
      exact le
  have under : ∀ (q : Point P), ∀ k ∈ { own f with point := q } :: stack R.nodeOf fs,
      k.act ∈ (f :: fs).map Frame.act := by
    intro q k mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (stack_acts later)
  -- none is a member's first
  have standU : Standing R.nodeOf R.prog t.id (f :: fs) := by
    rw [← frames]
    exact (stood t (List.mem_of_find?_eq_some found)).1
  have firsts : ∀ (q : Point P), ∀ k ∈ { own f with point := q } :: stack R.nodeOf fs,
      k.act.2 = 0 → k.act.1 = t.id := by
    intro q k mem zero
    rcases List.mem_cons.mp mem with rfl | later
    · exact standU.first f List.mem_cons_self here zero
    · obtain ⟨h, there, own_, act⟩ := standU.tail.owners R.code k later
      rw [act] at zero ⊢
      exact standU.first h (List.mem_cons_of_mem _ there) own_ zero
  have above : ∀ k ∈ { own f with point := installing R u f entry } :: stack R.nodeOf fs, ∀ j : Nat,
      (order last).rank k.act < (order last).rank (f.origin ++ [j], 0) := by
    intro k mem j
    have there := under _ k mem
    obtain ⟨h, hmem, same⟩ := List.mem_map.mp there
    have used : k.act.2 < (u.counts k.act.1).acts := by
      rw [← same]
      exact (inv.acts _ (StrandOrigins.frameLive reach found (by rw [frames]; exact hmem))).1
    have plain : k.act.2 = 0 → (order last).home k.act.1 = k.act.1 := fun zero => by
      rw [firsts _ k mem zero]
      exact home_present growth ⟨t, found⟩
    refine rank_under growth plain ?_ used 0
    have le := shorter _ there
    rw [List.length_append, List.length_singleton]
    omega
  -- the first turn
  let q₁ : Point P := .launching f.point entry
  let k₁ := boundary sizes t.id t.steps + 1
  have first₁ : k₁ = boundary sizes t.id t.steps + 1 := rfl
  have back : strand point restore (ofExtra sizes).recover (entering R sizes t f fs q₁ k₁) = t := by
    have fr : restore ({ own f with point := q₁ } :: stack R.nodeOf fs) = t.frames := by
      rw [frames]
      unfold restore
      rw [List.flatMap_cons]
      exact congrArg (f :: ·) (restore_stack R.nodeOf fs)
    have md : mode point (mode Point.own t.mode) = t.mode := by cases t.mode <;> rfl
    have idx : indexAt sizes t.id k₁ = t.steps :=
      index_of_between sizes t.id (Nat.le_succ _) (by rw [count]; omega)
    have whole : ∀ (F : List (Frame P)) (D : Mode P) (E : List Pending) (K : Nat), F = t.frames → D = t.mode →
        E = t.pending → K = t.steps →
        ({ t with frames := F, mode := D, pending := E, steps := K } : Strand P) = t := by
      rintro _ _ _ _ rfl rfl rfl rfl
      rfl
    exact whole _ _ _ _ fr md running.empty.symm idx
  have base₁ : base (ofExtra sizes) ((view u).setStrand (entering R sizes t f fs q₁ k₁)) = u :=
    base_launching (ofExtra sizes) R.nodeOf (distinct_of_reaches reach).strands found back rfl rfl
  have mid₁ : Mid R sizes u t ((view u).setStrand (entering R sizes t f fs q₁ k₁)) := by
    refine mid_of R sizes (B := view u) (h := own f) (q := q₁) (k := k₁) live found running.active
      ((congrArg (stack R.nodeOf) frames).trans (own_push R.nodeOf f _ here)) rfl known (Nat.lt_succ_self _)
      (by rw [count]; omega) ?_ base₁ rfl (fun _ h _ _ => h)
    refine (valuation_still (ofExtra sizes) R.val _ (fun p w x e => by
      have e : Point.launching f.point entry = .moving p w x := e
      cases e)).trans ?_
    exact congrArg (fun m => R.val m (original (own f))) base₁
  have one : (S₀).Steps (view u) (.strand t.id) ((view u).setStrand (entering R sizes t f fs q₁ k₁)) :=
    .honest (enter_first running here)
  -- the second turn
  let B₁ := noted (view u) f.origin (.own f.point)
  have mid₂ : Mid R sizes u t (B₁.setStrand (entering R sizes t f fs (installing R u f entry) (k₁ + 1))) :=
    enter_mid live found running.active frames here rfl known (by omega) (by rw [count]; omega) rfl (fun _ h _ _ => h)
  have note : (S₀).Shifts ((view u).setStrand (entering R sizes t f fs q₁ k₁)) t.id { own f with point := q₁ }
      (stack R.nodeOf fs) f.origin (B₁.setStrand (entering R sizes t f fs q₁ k₁)) := .note (Point.own f.point)
  have two : (S₀).Steps ((view u).setStrand (entering R sizes t f fs q₁ k₁)) (.strand t.id)
      (B₁.setStrand (entering R sizes t f fs (installing R u f entry) (k₁ + 1))) :=
    enter_shift live rfl found running.active running.mode known rfl note
  -- the members begin
  have homes : ∀ g ∈ made.2, (order last).home g.origin = t.id := fun g mem =>
    home_frame reachV finish lookV (List.mem_append_left _ mem)
  have begun := begins_path start timed finish given live found running.active running.mode frames here known above
    (u.counts f.origin).sites ((entry, args) :: ms) counted B₁ 0 (k₁ + 1) rfl live rfl (fun _ h _ _ => h) rfl homes passed
    (by omega) (by rw [count]; omega)
  -- the last turn
  let B₂ := beginEach t.id f.origin (u.counts f.origin).sites B₁ 0 (((entry, args) :: ms).map Prod.snd)
  let k₂ := k₁ + 1 + ((entry, args) :: ms).length
  have viewM : view M = B₂ := project_each (ofExtra sizes) R.nodeOf _ _ _
  have kept₂ : B₂.strands = (view u).strands := each_strands _ _ _
  have alive₂ : B₂.ended = none := (each_ended _ _ _).trans live
  have counts (o : StrandId) : B₂.counts o = v.counts o := by
    have left : (view M).counts o = B₂.counts o := by rw [viewM]
    have right : v.counts o = (M.setStrand stV).counts o := by rw [← after]
    exact left.symm.trans right.symm
  have ids : v.strands.map (·.id) = B₂.strands.map (·.id) := by
    rw [← viewM, view_ids, after, OwnStep.setStrand_ids]
  have owner := StrandOrigins.frameOwner reachV lookV (f := first) (by rw [firstOf]; exact List.mem_cons_self)
  have shift : (S₀).Shifts (B₂.setStrand (entering R sizes t f fs (installing R u f entry) k₂)) t.id
      { own f with point := installing R u f entry } (stack R.nodeOf fs) g.origin
      (B₂.setStrand (entering R sizes t f fs (installing R u f entry) k₂)) := by
    refine .turn g.origin ?_ ?_ ?_ ?_ ?_
    · rw [originEq]
      exact home_frame reachV finish lookV (f := first) (by rw [firstOf]; exact List.mem_cons_self)
    · intro o i pre
      change i < (B₂.counts o).started
      rw [counts]
      rw [originEq] at pre
      exact owner.used o i pre
    · rw [originEq]
      exact owner.under
    · intro y mem pre
      have there : y.id ∈ v.strands.map (·.id) := by
        rw [ids, ← OwnStep.setStrand_ids B₂ (entering R sizes t f fs (installing R u f entry) k₂)]
        exact List.mem_map_of_mem mem
      obtain ⟨x, hx, same⟩ := List.mem_map.mp there
      rw [originEq] at pre
      exact owner.longest _
        ⟨x, by rw [← same]; exact strand?_of_nodup (distinct_of_reaches reachV).strands hx⟩ pre
    · intro k mem
      change (order last).rank k.act < (order last).rank (g.origin, (B₂.counts g.origin).acts)
      rw [counts, originEq]
      have top := next_above (t := stV) reachV finish lookV (hidden := []) (f := first) (rest := others) firstOf
      have first_ := firsts _ k mem
      obtain ⟨h, hmem, same⟩ := List.mem_map.mp (under _ k mem)
      rw [← same] at first_ ⊢
      rcases List.mem_cons.mp hmem with eq | later
      · rw [eq] at first_ ⊢
        exact top { f with point := next } starterMem first_
      · exact top h (belowMem h later) first_
  have three : (S₀).Steps (B₂.setStrand (entering R sizes t f fs (installing R u f entry) k₂)) (.strand t.id)
      (view v) := by
    have look : (B₂.setStrand (entering R sizes t f fs (installing R u f entry) k₂)).strand? t.id =
        some (entering R sizes t f fs (installing R u f entry) k₂) := by
      have there : B₂.strand? t.id = some (mapped t) := by
        unfold Machine.strand?
        rw [kept₂]
        change (view u).strand? t.id = _
        unfold project
        rw [lookup, found]
        rfl
      rw [look_setStrand, there]
      exact congrArg some (ite_eq_left rfl)
    have md : (entering R sizes t f fs (installing R u f entry) k₂).mode = .run := by
      change mode Point.own t.mode = _
      rw [running.mode]
      rfl
    refine .shift ⟨entering R sizes t f fs (installing R u f entry) k₂,
      { own f with point := installing R u f entry }, stack R.nodeOf fs, g.point, g.origin, _,
      alive₂, look, running.active, rfl, md, rfl, known, pointEq, shift, ?_⟩
    have final : view v = B₂.setStrand (mapped stV) :=
      (congrArg (project (ofExtra sizes) R.nodeOf) after).trans
        ((project_set (ofExtra sizes) R.nodeOf M stV).trans
          (congrArg (fun m : Machine (Point P) => m.setStrand (mapped stV)) viewM))
    have same : mapped stV = { entering R sizes t f fs (installing R u f entry) k₂ with
        frames := { own f with point := g.point, origin := g.origin } :: stack R.nodeOf fs, pending := [],
        steps := (entering R sizes t f fs (installing R u f entry) k₂).steps + 1 } := by
      rw [speaks_]
      have whole : ∀ (F : List (Frame (Point P))) (E : List Pending) (K : Nat), stack R.nodeOf stV.frames = F →
          t.pending = E → boundary sizes t.id (t.steps + 1) = K →
          mapped stV = { mapped t with frames := F, pending := E, steps := K } := by
        rintro _ _ _ rfl rfl rfl
        rfl
      exact whole _ _ _ ((congrArg (stack R.nodeOf) firstOf).trans shape) running.empty count
    rw [final, same]
    refine Eq.symm (setStrand_twice B₂ (v := entering R sizes t f fs (installing R u f entry) k₂) ?_)
    rfl
  have mid₃ : Mid R sizes u t (B₂.setStrand (entering R sizes t f fs (installing R u f entry) k₂)) :=
    enter_mid live found running.active frames here kept₂ known (by omega) (by rw [count]; omega)
      (each_objects _ _ _) (each_handles (s := t.id) (o := f.origin) (site := (u.counts f.origin).sites)
        B₁ 0 ((entry, args) :: ms) fun e he z hz => ((passed e he).2 z hz).reference)
  -- the first member's node is no loop head
  have quiet : ∀ st g gs fn' j bd, ((view u).setStrand (entering R sizes t f fs q₁ k₁)).strand? t.id = some st →
      st.frames = g :: gs → nodes R.nodeOf g.point = some (fn', j) → R.prog[fn']? = some bd →
      reboundAt bd j = [] := by
    intro st g gs fn' j bd look shape at_ prog
    have there : ((view u).setStrand (entering R sizes t f fs q₁ k₁)).strand? t.id =
        some (entering R sizes t f fs q₁ k₁) := by
      have old : (view u).strand? t.id = some (mapped t) := by
        unfold project
        rw [lookup, found]
        rfl
      rw [look_setStrand, old]
      exact congrArg some (ite_eq_left rfl)
    obtain rfl := Option.some.inj (there.symm.trans look)
    have first : { own f with point := q₁ } :: stack R.nodeOf fs = g :: gs := shape
    obtain ⟨rfl, _⟩ := List.cons.inj first
    have at_ : R.nodeOf entry = some (fn', j) := at_
    obtain ⟨⟨fn₀, j₀⟩, at₀, ok⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp edge).2
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at₀.symm.trans at_))
    rw [ok.1.1, body] at prog
    obtain rfl := Option.some.inj prog
    have all := List.all_eq_true.mp parts.1.1.2.2 (entry, args) List.mem_cons_self
    dsimp only at all
    rw [at_] at all
    have none_ : (heads b).contains j₀ = false := by simpa using all
    unfold reboundAt
    rw [none_]
    rfl
  refine .step _ ((view u).setStrand (entering R sizes t f fs q₁ k₁)) _ (.strand t.id) (given _ _ _
    ⟨start, timed, finish, rfl, .inl rfl, .inr mid₁, .inr mid₁, one, running.mode,
      .inr ⟨running.empty, .inl quiet⟩⟩)
    (.step _ (B₁.setStrand (entering R sizes t f fs (installing R u f entry) (k₁ + 1))) _ (.strand t.id)
      (given _ _ _ ⟨start, timed, finish, rfl, .inr mid₁, .inr mid₂, .inl mid₁, two, running.mode,
        .inl mid₁⟩) ?_)
  exact append_path begun (.step _ _ _ (.strand t.id) (given _ _ _
    ⟨start, timed, finish, rfl, .inr mid₃, .inl rfl, .inl mid₃, three, running.mode, .inl mid₃⟩) (.refl _))

end Kernel.InOrder
