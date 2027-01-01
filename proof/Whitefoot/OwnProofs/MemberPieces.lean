module

public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.OpProof.WindowFacts
public import Whitefoot.OwnProofs.MemberStanding

/-!
# The machines between two boundaries

A launch or a member's return leaves its boundary with one turn of a strand
and comes to the next with another. Between them every other strand has the
record of the boundary left, and so have the values its captured symbols take
(`Mid`). A step beside such a machine is a `Piece`. A member's return is two.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [PointReading P]

/-! ## The machine a strand between two boundaries started from -/

private theorem findSome_of {α β : Type} (f : α → Option β) {b : β} :
    ∀ {l : List α} {a : α}, a ∈ l → f a = some b → (∀ x ∈ l, f x = none ∨ f x = some b) →
      l.findSome? f = some b
  | y :: ys, a, mem, here, all => by
    rw [List.findSome?_cons]
    rcases all y List.mem_cons_self with none_ | some_
    · rw [none_]
      rcases List.mem_cons.mp mem with rfl | later
      · rw [here] at none_
        cases none_
      · exact findSome_of f later here fun x hx => all x (List.mem_cons_of_mem _ hx)
    · rw [some_]

theorem base_moving (clock : Numbering) (n : NodeMap P Ty) {u : Machine P} {B : Machine (Point P)}
    {st : Strand (Point P)} {g : Frame (Point P)} {gs : List (Frame (Point P))} {p : P} {w : Valuation}
    (kept : B.strands = (project clock n u).strands) (there : ∃ x ∈ u.strands, x.id = st.id)
    (frames : st.frames = g :: gs) (pt : g.point = .moving p u w) : base clock (B.setStrand st) = u := by
  have here : startOf st = some u := by
    unfold startOf
    rw [frames]
    dsimp only
    rw [pt]
  have found : (B.setStrand st).strands.findSome? startOf = some u := by
    change (B.strands.map fun x => if x.id == st.id then st else x).findSome? startOf = some u
    rw [kept]
    refine findSome_of startOf (a := st) ?_ here ?_
    · obtain ⟨x, mem, same⟩ := there
      refine List.mem_map.mpr ⟨strand Point.own (stack n) clock.number x, List.mem_map_of_mem mem, ?_⟩
      exact ite_eq_left (beq_iff_eq.mpr same)
    · intro y mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      split
      · exact .inr here
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
        exact .inl (start_stack n z)
  unfold base
  rw [found]
  rfl

omit [PointReading P] in
private theorem machine_set {A Q : Type} (p : A → Q) (fr : List (Frame A) → List (Frame Q))
    (k : StrandId → Nat → Nat) (m : Machine A) (st : Strand A) :
    machine p fr k (m.setStrand st) = (machine p fr k m).setStrand (strand p fr k st) := by
  have eq : (strand p fr k) ∘ (fun x : Strand A => if x.id == st.id then st else x) =
      (fun x : Strand Q => if x.id == (strand p fr k st).id then strand p fr k st else x) ∘ (strand p fr k) := by
    funext x
    change strand p fr k (if x.id == st.id then st else x) =
      if x.id == st.id then strand p fr k st else strand p fr k x
    split <;> rfl
  simp only [Machine.setStrand, machine, List.map_map, eq]

omit [PointReading P] in
theorem set_same {u : Machine P} {t : Strand P} (nd : (u.strands.map (·.id)).Nodup)
    (found : u.strand? t.id = some t) : u.setStrand t = u := by
  have strands : (u.strands.map fun x => if x.id == t.id then t else x) = u.strands := by
    refine (List.map_congr_left fun x mem => ?_).trans (List.map_id _)
    split
    · rename_i same
      have look := strand?_of_nodup nd mem
      rw [beq_iff_eq.mp same, found] at look
      exact Option.some.inj look
    · rfl
  unfold Machine.setStrand
  rw [strands]

/-- Before the launch is recorded, the machine gives back the one it started
from. -/
theorem base_launching (clock : Numbering) (n : NodeMap P Ty) {u : Machine P} {st : Strand (Point P)}
    {t : Strand P} {g : Frame (Point P)} {gs : List (Frame (Point P))} {p q : P}
    (nd : (u.strands.map (·.id)).Nodup) (found : u.strand? t.id = some t)
    (back : strand point restore clock.recover st = t)
    (frames : st.frames = g :: gs) (pt : g.point = .launching p q) :
    base clock ((project clock n u).setStrand st) = u := by
  have here : startOf st = none := by
    unfold startOf
    rw [frames]
    dsimp only
    rw [pt]
  have none_ : ((project clock n u).setStrand st).strands.findSome? startOf = none := by
    rw [List.findSome?_eq_none_iff]
    intro y mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    split
    · exact here
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
      exact start_stack n z
  unfold base
  rw [none_]
  change recover clock ((project clock n u).setStrand st) = u
  unfold recover
  rw [machine_set, back]
  exact (congrArg (fun m : Machine P => m.setStrand t) (recover_project clock n u)).trans (set_same nd found)

/-! ## The steps beside such a machine -/

variable [Code C P] (R : Realized C P Ty) (sizes : Extra) (last : Machine P)

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "startTo" => StepPath (Timed R.code R.env sizes) (Machine.start R.code)

/-- No step of a run says which steps the run takes. -/
def free : Machine (Point P) → StepSource → Machine (Point P) → Prop := fun _ _ _ => False

/-- Machine `b` is between the boundary `u` and the next one of strand `t`. -/
structure Mid (u : Machine P) (t : Strand P) (b : Machine (Point P)) : Prop where
  live : u.ended = none
  found : u.strand? t.id = some t
  active : t.completed = false
  turn : ∃ h gs q k, stack R.nodeOf t.frames = h :: gs ∧
    b.strand? t.id = some { mapped t with frames := { h with point := q } :: gs, pending := [], steps := k } ∧
    moving R q = true ∧ boundary sizes t.id t.steps < k ∧ k < boundary sizes t.id (t.steps + 1) ∧
    valuation (ofExtra sizes) R.val b { h with point := q } = R.val u (original h)
  others : ∀ s, s ≠ t.id → b.strand? s = (view u).strand? s
  from_ : base (ofExtra sizes) b = u
  objects : b.objects = u.objects
  handles : ∀ z ∈ b.store.roots, ∀ o ∈ z.2.handleList, z ∈ u.store.roots

omit [Code C P] in
theorem Mid.inside {u : Machine P} {t : Strand P} {b : Machine (Point P)}
    (mid : Mid R sizes u t b) : Inside R sizes u b := by
  obtain ⟨h, gs, q, k, _, look, moves, lo, hi, _⟩ := mid.turn
  refine ⟨mid.live, t.id, _, _, gs, t.steps, ⟨mapped t, ?_, rfl⟩, look, mid.active, rfl, moves, lo, hi, mid.others⟩
  unfold project
  rw [lookup, mid.found]
  rfl

/-- What a step beside such a machine keeps of the values the captured symbols
take: it leaves a machine between the boundaries, or a frame that only waits
to be moved on, or it comes to a node that is the head of no loop. -/
def Keeping (u : Machine P) (t : Strand P) (a b : Machine (Point P)) : Prop :=
  t.mode = .run ∧ (Mid R sizes u t a ∨ (t.pending = [] ∧
    ((∀ st g gs fn j bd, b.strand? t.id = some st → st.frames = g :: gs → nodes R.nodeOf g.point = some (fn, j) →
      R.prog[fn]? = some bd → reboundAt bd j = []) ∨
    ∃ h gs, stack R.nodeOf t.frames = h :: gs ∧ idle R h.point = true)))

/-- A step of strand `t` that leaves or reaches a machine between the boundaries
`u` and `w`, of the step of the execution from `u` to `w`. -/
def PieceOf (u : Machine P) (t : Strand P) (w : Machine P) (a : Machine (Point P)) (src : StepSource)
    (b : Machine (Point P)) : Prop :=
  startTo u ∧ Timed R.code R.env sizes u (.strand t.id) w ∧ Reaches R.code R.env w last ∧
    src = .strand t.id ∧ (a = view u ∨ Mid R sizes u t a) ∧ (b = view w ∨ Mid R sizes u t b) ∧
    (Mid R sizes u t a ∨ Mid R sizes u t b) ∧
    (run R (ofExtra sizes) (order last) free).Steps a src b ∧ Keeping R sizes u t a b

/-- Such a step, of any step of the execution. -/
def Piece (a : Machine (Point P)) (src : StepSource) (b : Machine (Point P)) : Prop :=
  ∃ u t w, PieceOf R sizes last u t w a src b

omit [Code C P] in
/-- Between two boundaries each strand has the frames of the first. -/
theorem Mid.level {u : Machine P} {t : Strand P} {b : Machine (Point P)} (mid : Mid R sizes u t b) :
    Level R sizes u b := by
  intro s
  by_cases eq : s = t.id
  · subst eq
    obtain ⟨h, gs, q, k, shape, look, _⟩ := mid.turn
    have there : (view u).strand? t.id = some (mapped t) := by
      unfold project
      rw [lookup, mid.found]
      rfl
    rw [look, there]
    change some (gs.length + 1) = some (stack R.nodeOf t.frames).length
    rw [shape, List.length_cons]
  · rw [mid.others s eq]

omit [Code C P] [PointReading P] in
private theorem shifts_free {clock : Numbering} {ord : ActOrder}
    {g₁ g₂ : Machine (Point P) → StepSource → Machine (Point P) → Prop} {m b : Machine (Point P)} {s o : StrandId}
    {f : Frame (Point P)} {rest : List (Frame (Point P))} (h : (run R clock ord g₁).Shifts m s f rest o b) :
    (run R clock ord g₂).Shifts m s f rest o b := by
  cases h with
  | turn _ home used under longest above => exact .turn _ home used under longest above
  | note pt => exact .note pt
  | begins entry site i args names refs home above => exact .begins entry site i args names refs home above
  | retires member home there unheld clean above => exact .retires member home there unheld clean above

omit [PointReading P] in
theorem steps_free {clock : Numbering} {ord : ActOrder}
    {g₁ g₂ : Machine (Point P) → StepSource → Machine (Point P) → Prop} {a b : Machine (Point P)} {src : StepSource}
    (h : (run R clock ord g₁).Steps a src b) : (run R clock ord g₂).Steps a src b := by
  cases h with
  | honest step => exact .honest step
  | shift sh =>
    exact .shift ⟨sh.st, sh.f, sh.rest, sh.pt, sh.origin, sh.base, sh.live, sh.found, sh.going, sh.pending, sh.mode,
      sh.frames, sh.waits, sh.node, shifts_free R sh.shifts, sh.after⟩

/-- The pieces of a step are steps of the run, between which each strand is as
deep as before them. -/
theorem pieces_turns {u w : Machine P} {t : Strand P}
    (path : StepPath (PieceOf R sizes last u t w) (view u) (view w)) :
    Turns R sizes (schedule R sizes last (Piece R sizes last)) u (.strand t.id) w :=
  path_mono path fun _ _ _ piece => ⟨piece.2.2.2.1, .inr ⟨u, t, w, piece⟩, piece.2.2.2.2.2.1.imp_right (Mid.level R sizes)⟩

/-- What the simulation asks of each piece. -/
theorem piece_part {goes : Machine (Point P) → StepSource → Machine (Point P) → Prop} (a : Machine (Point P))
    (src : StepSource) (b : Machine (Point P)) (piece : Piece R sizes last a src b) :
    (run R (ofExtra sizes) (order last) goes).Steps a src b ∧ Position R sizes last b ∧
      Follows R sizes a b := by
  obtain ⟨u, t, w, start, timed, finish, rfl, before, after, _, step, _⟩ := piece
  refine ⟨steps_free R step, ?_⟩
  rcases after with rfl | mid
  · exact ⟨⟨w, start.tail timed, finish, .inl rfl⟩, .inl ⟨w, rfl⟩⟩
  · refine ⟨⟨u, start, .step _ _ _ _ timed.1 finish, .inr ⟨mid.inside R sizes, mid.from_⟩⟩, .inr (mid.from_.trans ?_)⟩
    rcases before with rfl | old
    · exact (base_project _ _ _).symm
    · exact old.from_.symm

omit [Code C P] in
/-- A machine that differs from the boundary in its record and in its store,
where the strand is at a point that keeps the boundary. -/
theorem mid_of {u : Machine P} {t : Strand P} {B : Machine (Point P)} {h : Frame (Point P)}
    {gs : List (Frame (Point P))} {q : Point P} {k : Nat} (live : u.ended = none)
    (found : u.strand? t.id = some t) (active : t.completed = false) (shape : stack R.nodeOf t.frames = h :: gs)
    (kept : B.strands = (view u).strands) (moves : moving R q = true) (lo : boundary sizes t.id t.steps < k)
    (hi : k < boundary sizes t.id (t.steps + 1))
    (value : valuation (ofExtra sizes) R.val (B.setStrand
      { mapped t with frames := { h with point := q } :: gs, pending := [], steps := k }) { h with point := q } =
        R.val u (original h))
    (from_ : base (ofExtra sizes) (B.setStrand
      { mapped t with frames := { h with point := q } :: gs, pending := [], steps := k }) = u)
    (objects : B.objects = u.objects)
    (handles : ∀ z ∈ B.store.roots, ∀ o ∈ z.2.handleList, z ∈ u.store.roots) :
    Mid R sizes u t (B.setStrand { mapped t with frames := { h with point := q } :: gs, pending := [], steps := k }) := by
  have same (s : StrandId) : B.strand? s = (view u).strand? s := by
    unfold Machine.strand?
    rw [kept]
  have initial : (view u).strand? t.id = some (mapped t) := by
    unfold project
    rw [lookup, found]
    rfl
  refine ⟨live, found, active, ⟨h, gs, q, k, shape, ?_, moves, lo, hi, value⟩, ?_, from_, objects, handles⟩
  · rw [look_setStrand, same, initial]
    exact congrArg some (ite_eq_left (show t.id = t.id from rfl))
  · intro s ne
    rw [look_setStrand, same]
    cases (view u).strand? s with
    | none => rfl
    | some x => exact congrArg some (ite_eq_right (show ¬ s = t.id from ne))

omit [Code C P] in
theorem mid_moving {u : Machine P} {t : Strand P} {B : Machine (Point P)} {h : Frame (Point P)}
    {gs : List (Frame (Point P))} {p : P} {k : Nat} (live : u.ended = none)
    (found : u.strand? t.id = some t) (active : t.completed = false) (shape : stack R.nodeOf t.frames = h :: gs)
    (kept : B.strands = (view u).strands) (node : hasNode R (.own p) = true)
    (lo : boundary sizes t.id t.steps < k) (hi : k < boundary sizes t.id (t.steps + 1))
    (objects : B.objects = u.objects)
    (handles : ∀ z ∈ B.store.roots, ∀ o ∈ z.2.handleList, z ∈ u.store.roots) :
    Mid R sizes u t (B.setStrand { mapped t with
      frames := { h with point := .moving p u (R.val u (original h)) } :: gs, pending := [], steps := k }) :=
  mid_of R sizes live found active shape kept node lo hi rfl
    (base_moving (ofExtra sizes) R.nodeOf kept ⟨t, List.mem_of_find?_eq_some found, rfl⟩ rfl rfl) objects handles

/-! ## A member's return -/

section
omit [PointReading P]
variable {c : C} {env : Env} {m : Machine P} {t : Strand P} {f : Frame P}

/-- The copies a strand's accesses are led to are bindings of the first
activations of strands. -/
theorem redirect_home (reach : Reaches c env (Machine.start c) m) :
    ∀ y ∈ m.strands, ∀ d ∈ y.redirect, ∃ i n, d.2.root = .binding (i, 0) n ∧ ∃ z ∈ m.strands, z.id = i := by
  refine reaches_invariant (c := c) (env := env) (fun m : Machine P =>
    ∀ y ∈ m.strands, ∀ d ∈ y.redirect, ∃ i n, d.2.root = .binding (i, 0) n ∧ ∃ z ∈ m.strands, z.id = i) ?_ ?_ reach
  · intro y mem d hd
    obtain rfl := List.mem_singleton.mp mem
    cases hd
  · intro u v src path old step
    have s := FrameReach.struct_reaches path
    rcases FrameReach.taken s.inv s.nd s.org step with ⟨same, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
    · rw [same]
      exact old
    · have there : ∀ z ∈ u.strands, ∃ z' ∈ v.strands, z'.id = z.id := by
        intro z hz
        by_cases eq : z.id = x.id
        · exact ⟨X, moved.has, moved.id.trans eq.symm⟩
        · exact ⟨z, moved.rest z hz eq, rfl⟩
      have before : ∀ y ∈ u.strands, ∀ d ∈ y.redirect,
          ∃ i n, d.2.root = .binding (i, 0) n ∧ ∃ z ∈ v.strands, z.id = i := by
        intro y hy d hd
        obtain ⟨i, n, root, z, hz, id⟩ := old y hy d hd
        obtain ⟨z', hz', id'⟩ := there z hz
        exact ⟨i, n, root, z', hz', id'.trans id⟩
      have hx := List.mem_of_find?_eq_some look
      intro y mem d hd
      rcases moved.strands y mem with rfl | ⟨hy, _⟩ | hy
      · rw [moved.redirect] at hd
        exact before x hx d hd
      · exact before y hy d hd
      · rcases (FrameReach.Struct.moved_born moved y hy).redirect d hd with hd | ⟨n, root⟩
        · exact before x hx d hd
        · exact ⟨y.id, n, root, y, mem, rfl⟩

/-- No copy is of a member run in order, so its end looks at all of its
bindings. -/
theorem held_member (reach : Reaches c env (Machine.start c) m) (found : m.strand? t.id = some t)
    (mem : f ∈ t.frames) (first : f.act = (f.origin, 0)) (other : f.origin ≠ t.id) :
    m.store.held f.act (t.redirect.map (·.2)) = m.store.activation f.act := by
  unfold Store.held Store.activation
  refine WinFacts.filterMap_congr_mem _ ?_
  rintro ⟨r, h⟩ _
  cases r with
  | binding a n =>
    by_cases eq : a = f.act
    · subst eq
      have none_ : (t.redirect.map (·.2)).any (·.root == .binding f.act n) = false := by
        rw [List.any_eq_false]
        intro p hp same
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
        obtain ⟨i, k, root, z, hz, id⟩ := redirect_home reach t (List.mem_of_find?_eq_some found) d hd
        have eq := (root.symm.trans (beq_iff_eq.mp same))
        rw [first] at eq
        have here : z.id = f.origin := by
          injection eq with pair _
          exact id.trans (congrArg Prod.fst pair)
        have owner := StrandOrigins.frameOwner reach found mem
        have present : Lineage.Present m f.origin :=
          ⟨z, by rw [← here]; exact strand?_of_nodup (distinct_of_reaches reach).strands hz⟩
        exact other (Lineage.equal (owner.longest _ present (Lineage.self _)) (Lineage.lengthLe owner.under))
      simp only [none_, Bool.not_false, Bool.and_true]
    · simp only [beq_eq_false_iff_ne.mpr eq, Bool.false_and]
  | _ => rfl

end

omit [PointReading P] in
theorem original_origin (g : Frame (Point P)) : (original g).origin = g.origin := by
  unfold original
  split <;> rfl

/-- The end of a member is two pieces. -/
theorem retire_passes {pieces : Machine (Point P) → StepSource → Machine (Point P) → Prop}
    {u v : Machine P} {t : Strand P} {f below : Frame P} {tail : List (Frame P)}
    (given : ∀ a src b, PieceOf R sizes last u t v a src b → pieces a src b)
    (start : startTo u) (timed : Timed R.code R.env sizes u (.strand t.id) v) (finish : Reaches R.code R.env v last)
    (running : Launch.Running R.code R.env u t f (below :: tail) u.store [] (.ret []))
    (plain : RowUnapplied R.code u t f (below :: tail)) (exposed : Exposes R.nodeOf f below tail)
    (ends : MemberControl.ends R.nodeOf f below (Code.rowAt R.code f.point f.act) = true)
    (stand : Standing R.nodeOf R.prog t.id t.frames) :
    StepPath pieces (view u) (view v) := by
  have reach := originalPath R sizes start
  have path : Reaches R.code R.env u last := .step _ _ _ _ timed.1 finish
  have diff := (MemberControl.handover ends).2.2.1
  obtain ⟨g, gs, frames, orig, act, pointEq, _⟩ := speaking_head R.code exposed.2.2
  obtain ⟨old, nodeEq⟩ := returning_stack ends exposed.1 exposed.2.1 frames act pointEq
  have shape : stack R.nodeOf t.frames = returningFrame f g :: gs :=
    (congrArg (stack R.nodeOf) running.frames).trans old
  have fMem : f ∈ t.frames := by rw [running.frames]; exact List.mem_cons_self
  have belowMem : below ∈ t.frames := by
    rw [running.frames]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨first, other, above⟩ := member_above reach path running.lookup running.frames diff stand
  rw [shape] at above
  have originEq : g.origin = below.origin := (original_origin g).symm.trans (congrArg Frame.origin orig)
  have known : hasNode R (.own below.point) = true := by
    have stands := stand
    rw [running.frames] at stands
    cases stands with
    | own here => exact absurd here.symm diff
    | member _ _ _ _ _ _ _ known => exact known
  have clean := (empty_return running plain exposed.1 exposed.2.1 timed.1).1
  rw [held_member reach running.lookup fMem first other] at clean
  have unheld := member_unheld (n := R.nodeOf) (ofExtra sizes) reach running.lookup running.frames exposed ends
  have there := StrandOrigins.frameLive reach running.lookup fMem
  have drop : (run R (ofExtra sizes) (order last) (free (P := P))).Shifts (view u) t.id (returningFrame f g) gs
      f.origin (retireBase (view u) t.id f.act) := by
    rw [first] at clean unheld there ⊢
    exact .retires other (home_frame reach path running.lookup fMem) there unheld clean above
  have owner := StrandOrigins.frameOwner reach running.lookup belowMem
  have kept : (betweenReturn R sizes u t f g gs below.point).strands.map (·.id) = u.strands.map (·.id) := by
    unfold betweenReturn retireBase
    rw [OwnStep.setStrand_ids, Machine.dropActivation_strands, Machine.emit_strands]
    change (u.strands.map (strand Point.own (stack R.nodeOf) (ofExtra sizes).number)).map (·.id) = _
    rw [List.map_map]
    rfl
  have counts (o : StrandId) : (betweenReturn R sizes u t f g gs below.point).counts o = u.counts o :=
    StepWalk.counts_emit (view u) t.id (activationEnd (view u) f.act) o
  have turn : (run R (ofExtra sizes) (order last) (free (P := P))).Shifts
      (betweenReturn R sizes u t f g gs below.point) t.id (movingFrame R u f g below.point) gs g.origin
      (betweenReturn R sizes u t f g gs below.point) := by
    refine .turn g.origin ?_ ?_ ?_ ?_ ?_
    · rw [originEq]
      exact home_frame reach path running.lookup belowMem
    · intro o i pre
      rw [counts]
      rw [originEq] at pre
      exact owner.used o i pre
    · rw [originEq]
      exact owner.under
    · intro y mem pre
      have ids : y.id ∈ u.strands.map (·.id) := by
        rw [← kept]
        exact List.mem_map_of_mem mem
      obtain ⟨x, hx, same⟩ := List.mem_map.mp ids
      rw [originEq] at pre
      exact owner.longest _ ⟨x, by rw [← same]; exact strand?_of_nodup (distinct_of_reaches reach).strands hx⟩ pre
    · intro k mem
      rw [counts, originEq]
      have next := next_above reach path running.lookup (hidden := [f]) (f := below) (rest := tail) running.frames
      have under_ : Standing R.nodeOf R.prog t.id (below :: tail) := by
        have stands := stand
        rw [running.frames] at stands
        exact stands.tail
      have shown : ∃ k' ∈ stack R.nodeOf (below :: tail), k'.act = k.act := by
        rw [frames]
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨g, List.mem_cons_self, rfl⟩
        · exact ⟨k, List.mem_cons_of_mem _ later, rfl⟩
      have first_ : k.act.2 = 0 → k.act.1 = t.id := by
        obtain ⟨k', there, same⟩ := shown
        obtain ⟨h, hmem, own_, act⟩ := under_.owners R.code k' there
        rw [← same, act]
        exact under_.first h hmem own_
      have acts : k.act ∈ (below :: tail).map Frame.act := by
        rcases List.mem_cons.mp mem with rfl | later
        · exact stack_acts (n := R.nodeOf) (g := g) (by rw [frames]; exact List.mem_cons_self)
        · exact stack_acts (n := R.nodeOf) (by rw [frames]; exact List.mem_cons_of_mem _ later)
      obtain ⟨h, hmem, same⟩ := List.mem_map.mp acts
      rw [← same] at first_ ⊢
      exact next h hmem first_
  obtain ⟨one, _, two⟩ := handover_steps R sizes last (free (P := P)) running plain exposed ends timed known g gs frames
    act pointEq drop turn
  have count := return_count running diff timed
  have value : original (returningFrame f g) = f := by
    obtain ⟨p, a, ds, cs, o⟩ := f
    have none_ : ds = [] := exposed.1
    have alone : cs = [] := exposed.2.1
    subst none_ alone
    rfl
  have mid : Mid R sizes u t (betweenReturn R sizes u t f g gs below.point) := by
    have made := mid_moving R sizes (B := retireBase (view u) t.id f.act) (p := below.point)
      (k := boundary sizes t.id t.steps + 1) running.live running.lookup running.active shape
      (by unfold retireBase; rw [Machine.dropActivation_strands, Machine.emit_strands]) known
      (Nat.lt_succ_self _) (by rw [count]; exact Nat.lt_succ_self _)
      ((retire_objects _ _ _).trans rfl) (by
        intro z mem _ _
        unfold retireBase at mem
        rw [Machine.dropActivation_store, FrameStep.emit_store] at mem
        exact (List.mem_filter.mp mem).1)
    rw [value] at made
    exact made
  have idleAt : idle R (returningFrame f g).point = true := by
    change hasNode R (.returning f.point f.act (expand g)) = true
    unfold hasNode at known ⊢
    rw [nodeEq, pointEq]
    exact known
  refine .step _ (betweenReturn R sizes u t f g gs below.point) _ (.strand t.id) (given _ _ _ ?_)
    (.step _ _ _ (.strand t.id) (given _ _ _ ?_) (.refl _))
  · exact ⟨start, timed, finish, rfl, .inl rfl, .inr mid, .inr mid, one,
      running.mode, .inr ⟨running.empty, .inr ⟨_, _, shape, idleAt⟩⟩⟩
  · exact ⟨start, timed, finish, rfl, .inr mid, .inl rfl, .inl mid, two, running.mode, .inl mid⟩

end Kernel.InOrder
