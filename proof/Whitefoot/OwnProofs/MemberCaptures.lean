module

public import Whitefoot.OwnProofs.MemberSource

/-!
# The captured symbols of an execution read in order

The relation keeps the values of captured symbols between the frames that speak
for one activation before and after a step (`CapturesKeptOn`). A step of
the run that reads one step of the execution keeps them by that. The steps
beside a machine between two boundaries (`Mid`) read one machine of the
execution, and the last of them carries what its whole step does.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

section
variable {A B K V : Type} {xs : List A} {ys : List B} {k : A → K} {v : A → V} {k' : B → K} {v' : B → V}

private theorem pick (same : xs.map (fun a => (k a, v a)) = ys.map fun b => (k' b, v' b)) {a : A} (mem : a ∈ xs) :
    ∃ b ∈ ys, k' b = k a ∧ v' b = v a := by
  have there : (k a, v a) ∈ ys.map fun b => (k' b, v' b) := by
    rw [← same]
    exact List.mem_map.mpr ⟨a, mem, rfl⟩
  obtain ⟨b, hb, eq⟩ := List.mem_map.mp there
  exact ⟨b, hb, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

private theorem split_ {a : A} {as : List A} (same : (a :: as).map (fun a => (k a, v a)) = ys.map fun b => (k' b, v' b)) :
    ∃ b bs, ys = b :: bs ∧ k' b = k a ∧ v' b = v a ∧
      as.map (fun a => (k a, v a)) = bs.map fun b => (k' b, v' b) := by
  cases ys with
  | nil => cases same
  | cons b bs =>
    rw [List.map_cons, List.map_cons] at same
    obtain ⟨first, later⟩ := List.cons.inj same
    exact ⟨b, bs, rfl, (congrArg Prod.fst first).symm, (congrArg Prod.snd first).symm, later⟩

private theorem unique {f : A → K} {l : List A} (nd : (l.map f).Nodup) {a b : A} (ha : a ∈ l) (hb : b ∈ l)
    (eq : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with first | inA <;> rcases List.mem_cons.mp hb with second | inB
    · exact first.trans second.symm
    · exact absurd (List.mem_map.mpr ⟨b, inB, by rw [← eq, first]⟩) nd.1
    · exact absurd (List.mem_map.mpr ⟨a, inA, by rw [eq, second]⟩) nd.1
    · exact ih nd.2 inA inB

end

section
variable {P Ty : Type} [PointReading P]

/-- The frames the induction shows are of activations of the stack, in its
order. -/
theorem stack_sublist (n : NodeMap P Ty) (fs : List (Frame P)) :
    ((stack n fs).map Frame.act).Sublist (fs.map Frame.act) := by
  induction fs with
  | nil => exact .slnil
  | cons f fs ih =>
    change ((push n f (stack n fs)).map Frame.act).Sublist _
    cases eq : stack n fs with
    | nil => exact List.cons_sublist_cons.mpr (List.nil_sublist _)
    | cons h hs =>
      rw [eq] at ih
      rw [push]
      split
      · rename_i test
        have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1).2
        rw [show (represent n f h :: hs).map Frame.act = (h :: hs).map Frame.act from
          congrArg (· :: hs.map Frame.act) same]
        exact .cons _ ih
      · exact List.cons_sublist_cons.mpr ih

end

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra}
  {last : Machine P}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "S" => inOrder R sizes last

omit [DecidableEq Ty] in
/-- The activations of the frames shown of one strand differ. -/
theorem stack_nodup {u : Machine P} (reach : Reaches R.code R.env (Machine.start R.code) u) {x : Strand P}
    (mem : x ∈ u.strands) : ((stack R.nodeOf x.frames).map Frame.act).Nodup := by
  refine List.Pairwise.sublist (stack_sublist R.nodeOf x.frames) (List.Pairwise.imp ?_ (descends reach x mem))
  rintro a b ⟨_, falls⟩ rfl
  rcases falls rfl with ⟨_, lt⟩ | ⟨_, ne⟩
  · exact Nat.lt_irrefl _ lt
  · exact ne rfl

omit [Code C P] [DecidableEq Ty] in
theorem view_strand {u : Machine P} {t : StrandId} {st : Strand (Point P)} (found : (view u).strand? t = some st) :
    ∃ x, u.strand? t = some x ∧ st = mapped x := by
  unfold project at found
  rw [lookup] at found
  cases here : u.strand? t with
  | none =>
    rw [here] at found
    cases found
  | some x =>
    rw [here] at found
    exact ⟨x, rfl, (Option.some.inj found).symm⟩

/-- Machine `a` shows machine `u` of the execution. -/
def Shows (R : Realized C P Ty) (sizes : Extra) (u : Machine P) (a : Machine (Point P)) : Prop :=
  a = project (ofExtra sizes) R.nodeOf u ∨ ∃ t, Mid R sizes u t a

omit [DecidableEq Ty] in
/-- The frames of such a machine have the activations and the values of the
frames shown of `u`. -/
theorem Shows.reads {u : Machine P} {a : Machine (Point P)} (shows_ : Shows R sizes u a) {t : StrandId}
    {st : Strand (Point P)} (found : a.strand? t = some st) :
    ∃ x, u.strand? t = some x ∧ st.frames.map (fun k => (k.act, (S).val a k)) =
      (stack R.nodeOf x.frames).map fun k => (k.act, R.val u (original k)) := by
  have from_ : base (ofExtra sizes) a = u := by
    rcases shows_ with rfl | ⟨_, mid⟩
    · exact base_project _ _ _
    · exact mid.from_
  have value : ∀ {fs : List (Frame P)} {k : Frame (Point P)}, k ∈ stack R.nodeOf fs →
      (S).val a k = R.val u (original k) := by
    intro fs k mem
    have eq := valuation_still (ofExtra sizes) R.val a (stack_still R.nodeOf fs k mem)
    rw [from_] at eq
    exact eq
  have whole : (view u).strand? t = some st →
      ∃ x, u.strand? t = some x ∧ st.frames.map (fun k => (k.act, (S).val a k)) =
        (stack R.nodeOf x.frames).map fun k => (k.act, R.val u (original k)) := fun found => by
    obtain ⟨x, look, rfl⟩ := view_strand found
    refine ⟨x, look, ?_⟩
    change (stack R.nodeOf x.frames).map _ = _
    exact List.map_congr_left fun k mem => Prod.ext rfl (value mem)
  rcases shows_ with rfl | ⟨t₀, mid⟩
  · exact whole found
  · by_cases eq : t = t₀.id
    · subst eq
      obtain ⟨h, gs, q, k, shape, look, _, _, _, val⟩ := mid.turn
      obtain rfl := Option.some.inj (look.symm.trans found)
      refine ⟨t₀, mid.found, ?_⟩
      rw [shape]
      change ({ h with point := q } :: gs).map _ = _
      rw [List.map_cons, List.map_cons]
      refine congr (congrArg List.cons (Prod.ext rfl val)) (List.map_congr_left fun y mem => Prod.ext rfl ?_)
      exact value (fs := t₀.frames) (by rw [shape]; exact List.mem_cons_of_mem _ mem)
    · exact whole ((mid.others t eq).symm.trans found)

/-- What a step of the execution carries, for the run's reading of the machine
it leaves and of the one it comes to. -/
theorem carried_view {u w : Machine P} {src : StepSource}
    (kept : CapturesKeptOn R.code R.env R.tc R.pr R.prog R.nodeOf R.val u w src)
    (stoodU : Stood R.nodeOf R.prog u) (stoodW : Stood R.nodeOf R.prog w)
    (reach : Reaches R.code R.env (Machine.start R.code) u) (limit : NoneTaken w) (ne : src ≠ .terminate)
    (step : stepAt R.code R.env u src = some w) {a : Machine (Point P)} {t t' : StrandId} {st : Strand (Point P)}
    {x y : Strand P} {g g' : Frame (Point P)} (found : u.strand? t = some x)
    (reads : st.frames.map (fun k => (k.act, (S).val a k)) =
      (stack R.nodeOf x.frames).map fun k => (k.act, R.val u (original k)))
    (mem : g ∈ st.frames) (found' : w.strand? t' = some y) (act : g'.act = g.act) :
    (∀ rest, (mapped y).frames = g' :: rest →
      ∀ fn j b s, (S).nodeOf g'.point = some (fn, j) → (S).prog[fn]? = some b →
      (analyzeBody (S).tc ((S).pr fn) b).pass.ins[j]? = some (some s) →
      CapturesCarried (S).tc (reboundAt b j) s ((S).val a g) ((S).val (view w) g') (view w).store g'.act ∧
      HeaderLayouts (S).tc (reboundAt b j) s ((S).val (view w) g') (view w).store
        (stackRootTy (S).prog (S).nodeOf (mapped y).frames (view w).store) g'.act) ∧
    (∀ rest g0 rest', st.frames = g :: rest → (mapped y).frames = g0 :: rest' → g' ∈ rest' →
      ∀ fn j b s, (S).nodeOf g'.point = some (fn, j) → (S).prog[fn]? = some b →
      (analyzeBody (S).tc ((S).pr fn) b).pass.ins[j]? = some (some s) →
      CapturesCarried (S).tc (reboundAt b j) s ((S).val a g) ((S).val (view w) g') (view w).store g'.act ∧
      HeaderLayouts (S).tc (reboundAt b j) s ((S).val (view w) g') (view w).store
        (stackRootTy (S).prog (S).nodeOf (mapped y).frames (view w).store) g'.act) ∧
    (∀ g0 rest g1 rest', st.frames = g0 :: rest → g ∈ rest → (mapped y).frames = g1 :: rest' → g' ∈ rest' →
      (S).val (view w) g' = (S).val a g) := by
  have standX := (stoodU x (List.mem_of_find?_eq_some found)).1
  have standY := (stoodW y (List.mem_of_find?_eq_some found')).1
  have speakX := standing_speakers R.code standX
  have speakY := standing_speakers R.code standY
  have value : ∀ k ∈ stack R.nodeOf y.frames, (S).val (view w) k = R.val w (original k) := fun k mem =>
    valuation_project (ofExtra sizes) R.nodeOf R.val w (stack_still R.nodeOf y.frames k mem)
  have types : stackRootTy R.prog R.nodeOf (readFrames R.nodeOf y.frames) w.store =
      stackRootTy R.prog (nodes R.nodeOf) (stack R.nodeOf y.frames) w.store :=
    stackRootTy_keys (n := R.nodeOf) (n' := nodes R.nodeOf) R.prog w.store rfl (standing_keys R.code standY)
  -- the clause of the relation for a frame shown of `u` and one shown of `w`
  have real : ∀ k ∈ stack R.nodeOf x.frames, k.act = g.act → g' ∈ stack R.nodeOf y.frames → _ :=
    fun k mem same mem' => kept t t' x y (original k) (original g') reach limit ne step found
      (by rw [speakX]; exact List.mem_map_of_mem mem) found'
      ((standing_original R.code standY g' mem').1.symm.trans
        ((act.trans same.symm).trans (standing_original R.code standX k mem).1))
  refine ⟨fun rest shape fn j b s at_ body state => ?_, fun rest g0 rest' top shape mem' fn j b s at_ body state => ?_,
    fun g0 rest g1 rest' top mem shape mem' => ?_⟩
  · have shape : stack R.nodeOf y.frames = g' :: rest := shape
    have mem' : g' ∈ stack R.nodeOf y.frames := by rw [shape]; exact List.mem_cons_self
    obtain ⟨k, hk, same, val⟩ := pick reads mem
    have ok := (real k hk same mem').1 (rest.map original) (by rw [speakY, shape]; rfl) fn j b s
      ((standing_original R.code standY g' mem').2 _ at_) body state
    rw [types, val, ← value g' mem', ← (standing_original R.code standY g' mem').1] at ok
    exact ok
  · have shape : stack R.nodeOf y.frames = g0 :: rest' := shape
    have mem' : g' ∈ stack R.nodeOf y.frames := by rw [shape]; exact List.mem_cons_of_mem _ mem'
    rw [top] at reads
    obtain ⟨k, ks, shown, same, val, _⟩ := split_ reads
    have ok := (real k (by rw [shown]; exact List.mem_cons_self) same mem').2.1 (ks.map original) (original g0)
      (rest'.map original) (by rw [speakX, shown]; rfl) (by rw [speakY, shape]; rfl)
      (List.mem_map_of_mem ‹g' ∈ rest'›) fn j b s
      ((standing_original R.code standY g' mem').2 _ at_) body state
    rw [types, val, ← value g' mem', ← (standing_original R.code standY g' mem').1] at ok
    exact ok
  · have shape : stack R.nodeOf y.frames = g1 :: rest' := shape
    have mem' : g' ∈ stack R.nodeOf y.frames := by rw [shape]; exact List.mem_cons_of_mem _ mem'
    rw [top] at reads
    obtain ⟨k0, ks, shown, _, _, later⟩ := split_ reads
    obtain ⟨k, hk, same, val⟩ := pick later mem
    have ok := (real k (by rw [shown]; exact List.mem_cons_of_mem _ hk) same mem').2.2 (original k0) (ks.map original)
      (original g1) (rest'.map original) (by rw [speakX, shown]; rfl) (List.mem_map_of_mem hk)
      (by rw [speakY, shape]; rfl) (List.mem_map_of_mem ‹g' ∈ rest'›)
    rw [val, ← value g' mem'] at ok
    exact ok

omit [Code C P] [PointReading P] [DecidableEq Ty] in
theorem moving_idle {q : Point P} (moves : moving R q = true) : idle R q = true := by
  cases q <;> first | exact moves | cases moves

/-- The original step behind a projected transition, with the frame
and capture evidence at its two boundaries. -/
def CaptureTurn (R : Realized C P Ty) (sizes : Extra) (last : Machine P)
    (a : Machine (Point P)) (src : StepSource) (b : Machine (Point P)) : Prop :=
  ∃ u w, Reaches R.code R.env (Machine.start R.code) u ∧ stepAt R.code R.env u src = some w ∧
    Stood R.nodeOf R.prog u ∧ Stood R.nodeOf R.prog w ∧ NoneTaken w ∧
    CapturesKeptOn R.code R.env R.tc R.pr R.prog R.nodeOf R.val u w src ∧
    ((a = project (ofExtra sizes) R.nodeOf u ∧ b = project (ofExtra sizes) R.nodeOf w) ∨
      ∃ t, PieceOf R sizes last u t w a src b)

theorem captures_of_turn {goes : Machine (Point P) → StepSource → Machine (Point P) → Prop}
    {a b : Machine (Point P)} {src : StepSource}
    (turn : goes a src b → CaptureTurn R sizes last a src b) :
    (run R (ofExtra sizes) (order last) goes).capturesKeptOn a b src := by
  intro t t' st st' g g' _ ne goesAt found mem found' act
  obtain ⟨u, w, reach, step, stoodU, stoodW, limit, kept, shape⟩ := turn goesAt
  rcases shape with ⟨rfl, rfl⟩ | ⟨t₀, _, _, _, rfl, before, after, _, _, keeping⟩
  · obtain ⟨x, fx, rx⟩ := Shows.reads (R := R) (sizes := sizes) (last := last) (u := u) (.inl rfl) found
    obtain ⟨y, fy, rfl⟩ := view_strand found'
    have all := carried_view (R := R) (sizes := sizes) (last := last) kept stoodU stoodW reach limit ne step fx rx mem fy act
    exact ⟨fun rest shape => .inr (all.1 rest shape), all.2⟩
  obtain ⟨x, fx, rx⟩ := Shows.reads (last := last) (before.imp id fun mid => ⟨t₀, mid⟩) found
  rcases after with rfl | mid
  · obtain ⟨y, fy, rfl⟩ := view_strand found'
    have all := carried_view (R := R) (sizes := sizes) (last := last) kept stoodU stoodW reach limit ne step fx rx mem fy act
    exact ⟨fun rest shape => .inr (all.1 rest shape), all.2⟩
  obtain ⟨y, fy, ry⟩ := Shows.reads (last := last) (.inr ⟨t₀, mid⟩) found'
  have memX := List.mem_of_find?_eq_some fx
  -- both frames show the one frame of their activation
  have one : g' ∈ st'.frames → t = t' ∧
      (run R (ofExtra sizes) (order last) goes).val b g' = (run R (ofExtra sizes) (order last) goes).val a g := by
    intro mem'
    obtain ⟨k, hk, same, val⟩ := pick rx mem
    obtain ⟨k', hk', same', val'⟩ := pick ry mem'
    obtain ⟨f, hf, actF⟩ := List.mem_map.mp (stack_acts hk)
    obtain ⟨f', hf', actF'⟩ := List.mem_map.mp (stack_acts hk')
    have acts : f.act = f'.act := (actF.trans same).trans (act.symm.trans (actF'.trans same').symm)
    have origins : f.origin = f'.origin :=
      (StrandOrigins.homes reach _ _ fx f hf).symm.trans
        ((congrArg Prod.fst acts).trans (StrandOrigins.homes reach _ _ fy f' hf'))
    obtain rfl := StrandOrigins.originsApart reach fx fy hf hf' origins
    obtain rfl := Option.some.inj (fx.symm.trans fy)
    obtain rfl := unique (stack_nodup reach memX) hk hk' (same.trans (act.symm.trans same'.symm))
    exact ⟨rfl, val'.symm.trans val⟩
  have stirs : ¬ ((S).Calm a ∧ (S).Calm b) := by
    rintro ⟨_, calm⟩
    obtain ⟨_, _, _, _, _, look, moves, _⟩ := mid.turn
    exact absurd (moves.symm.trans (calm _ (List.mem_of_find?_eq_some look) _ _ rfl)) (by decide)
  refine ⟨fun rest shape => ?_, fun rest g0 rest' top shape mem' => ?_, fun _ _ _ _ _ _ shape mem' =>
    (one (by rw [shape]; exact List.mem_cons_of_mem _ mem')).2⟩
  · obtain ⟨same, val⟩ := one (by rw [shape]; exact List.mem_cons_self)
    by_cases here : t = t₀.id
    · subst here
      subst same
      obtain ⟨md, midA | ⟨pending, quiet | ⟨k, ks, shown, waits⟩⟩⟩ := keeping
      · obtain ⟨k, ks, q, _, _, look, moves, _⟩ := midA.turn
        obtain rfl := Option.some.inj (look.symm.trans found)
        refine .inl ⟨⟨stirs, .inr ⟨rfl, ?_, _, _, rfl, moving_idle moves⟩⟩, val⟩
        change mode Point.own t₀.mode = .run
        rw [md]
        rfl
      · refine .inr fun fn j bd s at_ body state => ?_
        have none_ : reboundAt bd j = [] := quiet st' g' rest fn j bd found' shape at_ body
        rw [none_, val]
        constructor
        · intro _ _ _
          refine ⟨fun m _ => absurd m List.not_mem_nil, fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
        · exact fun _ _ _ m _ => absurd m List.not_mem_nil
      · rcases before with rfl | midA
        · obtain ⟨z, fz, rfl⟩ := view_strand found
          obtain rfl := Option.some.inj (fz.symm.trans mid.found)
          refine .inl ⟨⟨stirs, .inr ⟨pending, ?_, k, ks, shown, waits⟩⟩, val⟩
          change mode Point.own z.mode = .run
          rw [md]
          rfl
        · obtain ⟨k, ks, q, _, _, look, moves, _⟩ := midA.turn
          obtain rfl := Option.some.inj (look.symm.trans found)
          refine .inl ⟨⟨stirs, .inr ⟨rfl, ?_, _, _, rfl, moving_idle moves⟩⟩, val⟩
          change mode Point.own t₀.mode = .run
          rw [md]
          rfl
    · exact .inl ⟨⟨stirs, .inl fun eq => here (StepSource.strand.inj eq).symm⟩, val⟩
  · obtain ⟨rfl, _⟩ := one (by rw [shape]; exact List.mem_cons_of_mem _ mem')
    obtain rfl := Option.some.inj (fx.symm.trans fy)
    rw [top] at rx
    rw [shape] at ry
    obtain ⟨k, ks, shown, same, _, _⟩ := split_ rx
    obtain ⟨k0, ks', shown', _, _, later⟩ := split_ ry
    obtain ⟨rfl, rfl⟩ := List.cons.inj (shown.symm.trans shown')
    obtain ⟨k', hk', same', _⟩ := pick later mem'
    have nd := stack_nodup reach memX
    rw [shown, List.map_cons, List.nodup_cons] at nd
    exact absurd (List.mem_map.mpr ⟨k', hk', same'.trans (act.trans same.symm)⟩) nd.1

/-- The steps of the run keep the values of the captured symbols, as those of
the execution do. -/
theorem Ordered.captures (h : Ordered R sizes last)
    (kept : ∀ u w src, Crossed R.code R.env last u src w →
      CapturesKeptOn R.code R.env R.tc R.pr R.prog R.nodeOf R.val u w src)
    (a b : Machine (Point P)) (src : StepSource) : (S).capturesKeptOn a b src := by
  apply captures_of_turn (R := R) (sizes := sizes) (last := last)
    (goes := schedule R sizes last (Piece R sizes last))
  intro edge
  have atStep : ∀ u w, StepPath (Timed R.code R.env sizes) (Machine.start R.code) u →
      Timed R.code R.env sizes u src w → Reaches R.code R.env w last →
      ((a = view u ∧ b = view w) ∨ ∃ t, PieceOf R sizes last u t w a src b) →
      CaptureTurn R sizes last a src b := by
    intro u w start timed finish shape
    have p : Passed R sizes last u := ⟨start, .step _ _ _ _ timed.1 finish⟩
    have pw : Passed R sizes last w := ⟨start.tail timed, finish⟩
    exact ⟨u, w, p.reach, timed.1, h.stood p, h.stood pw, h.untaken pw,
      kept u w src ⟨p.reach, timed.1, finish⟩, shape⟩
  rcases edge with ⟨u, w, start, timed, finish, from_, to_, _⟩ | ⟨u, t, w, piece⟩
  · exact atStep u w start timed finish (.inl ⟨from_, to_⟩)
  · have timed : Timed R.code R.env sizes u src w := by
      rw [piece.2.2.2.1]
      exact piece.2.1
    exact atStep u w piece.1 timed piece.2.2.1 (.inr ⟨t, piece⟩)

end Kernel.InOrder
