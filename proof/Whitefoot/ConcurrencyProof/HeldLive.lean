module

public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.OwnProofs.Strands

/-! # What a step does to strand records, and objects that statements hold

A step sets the record of the strand it concerns, may add strands that strand
starts, and may retire private members on retry (`Records`). The new record keeps what
its strand was started with and reaches through its starter (`Same`), and it
holds or begins on an object only if the old record did, or the strand's row
began a statement on it and the object had a handle (`Follows`). A strand the
step adds holds nothing; if it is a member, the strand that steps is its
starter, joins it, and gives it its own reach (`Born`). The step records its
start (`Starts`).

It follows that every object a strand's atomic statement holds or has begun on
is live, wherever the machines passed count their handles (`All`): the
statement counts as one of the object's handles, and an object with a handle
does not end its life in one step (`OtherStep.Life`). The step is over any
environment, so the fact holds along an execution (`All.along`) and along a
strand's run alone (`All.alone`).
-/

@[expose] public section


namespace Kernel
namespace HeldLive

open Strands (setL strandAt)

variable {C P : Type}

/-- Strand `t` holds `o` through its own atomic statement, or has begun one
on it. -/
abbrev Holds (t : Strand P) (o : ObjId) : Prop := o ∈ t.holding ∨ t.mode.begun o = true

/-- Object `o` exists at `u` and has a handle. -/
abbrev Counted (u : Machine P) (o : ObjId) : Prop := ∃ ob, u.obj? o = some ob ∧ ob.handles ≠ 0

/-- Object `o` exists at `u` and its life has not ended. -/
abbrev Alive (u : Machine P) (o : ObjId) : Prop := ∃ ob, u.obj? o = some ob ∧ ob.live = true

/-- Record `X` keeps what `x` was started with: its id, whether it is a member
and of which starter, and what it reaches through that starter. -/
structure Same (x X : Strand P) : Prop where
  id : X.id = x.id
  member : X.member = x.member
  starter : X.starter = x.starter
  within : X.within = x.within
  readOnly : X.withinReadOnly = x.withinReadOnly
  redirect : X.redirect = x.redirect

theorem Same.refl (x : Strand P) : Same x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The next row of the strand `x` at `u` begins an atomic statement that names
`o`. -/
def Begins [Code C P] (c : C) (u : Machine P) (x : Strand P) (o : ObjId) : Prop :=
  ∃ (f : Frame P) (fs : List (Frame P)) (s : Store) (evs : List RowEvent) (t : ObjId) (hd : Atomic) (next : P),
    x.mode = .run ∧ x.pending = [] ∧ x.frames = f :: fs ∧
      execRow x.reach (Code.rowAt c f.point f.act) u.store [] = .ok s evs (.atomicBegin t hd next) ∧
      o ∈ hd.held t

/-- What the record `X` that a strand's step sets keeps of its record `x` at
the machine `u` the step is taken from: what it was started with, and an
object it holds or has begun on is one the old record held or had begun on,
or one that had a handle at `u` and on which the strand's row begins; one it
holds is one of the first two. -/
structure Follows [Code C P] (c : C) (u : Machine P) (x X : Strand P) : Prop where
  same : Same x X
  holds : ∀ o, Holds X o → Holds x o ∨ Counted u o ∧ Begins c u x o
  held : ∀ o ∈ X.holding, Holds x o

section
variable [Code C P] {c : C}

theorem Follows.refl (u : Machine P) (x : Strand P) : Follows c u x x :=
  ⟨.refl x, fun _ h => Or.inl h, fun _ h => Or.inl h⟩

theorem Follows.of {u : Machine P} {x X : Strand P} (w : Same x X)
    (held : ∀ o ∈ X.holding, Holds x o) (begun : ∀ o, X.mode.begun o = true →
      Holds x o ∨ Counted u o ∧ Begins c u x o) :
    Follows c u x X :=
  ⟨w, fun o h => Or.elim h (fun m => Or.inl (held o m)) (begun o), held⟩

/-- A record that holds the same objects and begins on none the old one had
not begun on. -/
theorem Follows.keep {u : Machine P} {x X : Strand P} (w : Same x X)
    (h : X.holding = x.holding) (b : ∀ o, X.mode.begun o = true → x.mode.begun o = true) :
    Follows c u x X :=
  Follows.of w (fun o m => Or.inl (by rw [← h]; exact m)) (fun o hb => Or.inl (Or.inr (b o hb)))

/-- A record that holds the same objects and has begun on none. -/
theorem Follows.idle {u : Machine P} {x X : Strand P} (w : Same x X)
    (h : X.holding = x.holding) (b : ∀ o, X.mode.begun o = false) : Follows c u x X :=
  Follows.of w (fun o m => Or.inl (by rw [← h]; exact m)) (fun o hb => by rw [b o] at hb; cases hb)

end

/-- What a strand `y` begins with that a step adds, where the step's strand
had the record `x` and has `X` after it. -/
structure Born (x X y : Strand P) : Prop where
  holding : y.holding = []
  mode : y.mode = .run
  pending : y.pending = []
  child : ∃ n, y.id = x.origin ++ [n]
  outer : y.member = false → y.within = []
  starter : y.member = true → y.starter = X.id ∧ X.completed = false ∧ X.pending = [] ∧
    X.mode.joins y.id = true ∧ y.within = X.reach.holding ∧ y.withinReadOnly = X.reach.readOnly ∧
    X.reach.redirect <:+ y.redirect
  layer : y.redirect = [] ∨ ∃ ids cells next, X.mode = .joining ids cells next ∧
    y.redirect = (((List.range cells.length).zip cells).map fun (i, cl) =>
      (cl.places, copyPlace (y.id, 0) i)) ++ X.reach.redirect
  copies : ∀ e ∈ y.redirect, e ∈ X.reach.redirect ∨ ∃ i, e.2 = copyPlace (y.id, 0) i

/-- Strands `v` and `w` are different members of one site of `n` whose
permission was taken. -/
def Siblings (n : Machine P) (v w : StrandId) : Prop :=
  ∃ k k' : MemberKey, (v, k) ∈ n.members ∧ (w, k') ∈ n.members ∧ k.taken = true ∧ k'.taken = true ∧
    k.origin = k'.origin ∧ k.site = k'.site ∧ k.index ≠ k'.index

/-- What a starter's events are while its member `w` is not joined: no use,
and the start of no strand but `w` and its siblings. -/
def Beside (n : Machine P) (w : StrandId) (k : EvKind) : Prop :=
  k.isUse = false ∧ ∀ v, k = .start v → v = w ∨ Siblings n v w

/-- The step from `u` to `n` records the start of the strand `y` it adds, after
it no use, and after the start of a member only what is `Beside` it. -/
def Starts (u n : Machine P) (y : Strand P) : Prop :=
  u.record = true → ∃ (before after : List Event) (e : Event),
    n.trace.toList = u.trace.toList ++ (before ++ e :: after) ∧ e.kind = .start y.id ∧
      ∀ d ∈ after, d.kind.isUse = false ∧ (y.member = true → Beside n y.id d.kind)

/-- A strand `y` that the step from `u` to `n` adds. -/
structure Arrived (u n : Machine P) (x X y : Strand P) : Prop extends Born x X y where
  starts : Starts u n y

/-- The records at `u'`, a machine a step concerning strand `s` leads to from
`u`: strand `s` had not completed and has a record that follows its old one,
and every other record is one `u` has or that of a strand the step added. -/
def Records [Code C P] (c : C) (u u' : Machine P) (s : StrandId) : Prop :=
  ∃ x X : Strand P, u.strand? s = some x ∧ x.completed = false ∧ u'.strand? s = some X ∧
    Follows c u x X ∧ ∀ y ∈ u'.strands, y ∈ u.strands ∨ y = X ∨ Arrived u u' x X y

/-- Counting a step's effects changes no record, member or event. -/
theorem Records.commits [Code C P] {c : C} {u n : Machine P} {s : StrandId} (h : Records c u n s)
    (es : List Effect) : Records c u (commit n es) s := by
  obtain ⟨x, X, look, active, here, follows, all⟩ := h
  exact ⟨x, X, look, active, here, follows, fun y hy =>
    (all y hy).imp_right (Or.imp_right fun ar => ⟨ar.toBorn, ar.starts⟩)⟩

/-! ## Records by identity -/

section
variable [Code C P] {c : C} {u n : Machine P} {L : List (Strand P)} {x X : Strand P} {s : StrandId}

/-- The records where a step sets one over a strand list that may have new
strands. -/
theorem Records.grown (look : u.strand? s = some x) (active : x.completed = false)
    (hs : n.strands = setL L X) (hL : strandAt L s = some x) (fol : Follows c u x X)
    (born : ∀ y ∈ L, y ∈ u.strands ∨ Arrived u n x X y) : Records c u n s := by
  refine ⟨x, X, look, active, ?_, fol, ?_⟩
  · show strandAt n.strands s = some X
    rw [hs]
    exact Strands.strandAt_setL_self hL fol.same.id.symm
  · intro y hy
    rw [hs] at hy
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp hy
    split at eq
    · exact .inr (.inl eq.symm)
    · subst eq
      exact (born z hz).imp_right .inr

/-- The records where a step sets one and adds none. -/
theorem Records.set (look : u.strand? s = some x) (active : x.completed = false)
    (hL : L = u.strands) (hs : n.strands = setL L X) (fol : Follows c u x X) : Records c u n s := by
  subst hL
  exact Records.grown look active hs look fol (fun _ h => .inl h)

/-- The records where a step sets none. -/
theorem Records.stay (look : u.strand? s = some x) (active : x.completed = false)
    (hs : n.strands = u.strands) : Records c u n s := by
  refine ⟨x, x, look, active, ?_, .refl u x, fun y hy => .inl (hs ▸ hy)⟩
  show strandAt n.strands s = some x
  rw [hs]
  exact look

end

/-- The members of a taken site are new strands after the old ones. -/
theorem launch_keeps {s : StrandId} {y : Strand P} (z o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), m.strand? s = some y →
      (startMembers m z o site cells r i entries).1.strand? s = some y
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [startMembers_cons]
    refine launch_keeps z o site cells r rest _ (i + 1) ?_
    obtain ⟨w, e, _⟩ := OwnStep.startNext_strands m z o site cells r i entry args
    show (startNext m z o site cells r i entry args).strands.find? (·.id == s) = some y
    rw [e]
    exact FrameStep.find?_append_some h

theorem Same.goto {x t : Strand P} (h : Same x t) (n : P) : Same x (t.goto n) := by
  unfold Strand.goto; split
  · exact ⟨h.id, h.member, h.starter, h.within, h.readOnly, h.redirect⟩
  · exact h

theorem goto_holding (t : Strand P) (n : P) : (t.goto n).holding = t.holding := by
  unfold Strand.goto; split <;> rfl

theorem goto_mode (t : Strand P) (n : P) : (t.goto n).mode = t.mode := by
  unfold Strand.goto; split <;> rfl

/-- Each strand a taken site adds is a member that begins with the starter's
reach and holds nothing. -/
theorem launch_born (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∀ y ∈ (startMembers m s o site cells r i entries).1.strands, y ∈ m.strands ∨
        (y.id ∈ (startMembers m s o site cells r i entries).2 ∧ y.holding = [] ∧ y.mode = .run ∧
          y.pending = [] ∧ (∃ n, y.id = o ++ [n]) ∧ y.member = true ∧ y.starter = s ∧ y.within = r.holding ∧
          y.withinReadOnly = r.readOnly ∧ r.redirect <:+ y.redirect ∧
          y.redirect = (((List.range cells.length).zip cells).map fun (i, cl) =>
            (cl.places, copyPlace (y.id, 0) i)) ++ r.redirect ∧
          ∀ e ∈ y.redirect, e ∈ r.redirect ∨ ∃ i, e.2 = copyPlace (y.id, 0) i)
  | [], _, _, _, h => .inl h
  | (entry, args) :: rest, m, i, y, h => by
    rw [startMembers_cons] at h
    have ids : (startMembers m s o site cells r i ((entry, args) :: rest)).2 =
        (o ++ [(m.counts o).started]) ::
          (startMembers (startNext m s o site cells r i entry args) s o site cells r (i + 1) rest).2 := rfl
    have next : ∃ z : Strand P, (startNext m s o site cells r i entry args).strands = m.strands ++ [z] ∧
        z.id = o ++ [(m.counts o).started] ∧ z.holding = [] ∧ z.mode = .run ∧ z.pending = [] ∧
        z.member = true ∧ z.starter = s ∧ z.within = r.holding ∧ z.withinReadOnly = r.readOnly ∧
        r.redirect <:+ z.redirect ∧
          z.redirect = (((List.range cells.length).zip cells).map fun (i, cl) =>
            (cl.places, copyPlace (z.id, 0) i)) ++ r.redirect ∧
        ∀ e ∈ z.redirect, e ∈ r.redirect ∨ ∃ i, e.2 = copyPlace (z.id, 0) i := by
      unfold startNext
      rw [Machine.emit_strands]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, rfl, fun e he => ?_⟩
      rcases List.mem_append.mp he with new | old
      · obtain ⟨⟨i, cl⟩, _, rfl⟩ := List.mem_map.mp new
        exact .inr ⟨i, rfl⟩
      · exact .inl old
    rcases launch_born s o site cells r rest _ (i + 1) y h with old | ⟨mem, more⟩
    · obtain ⟨z, eq, id, more⟩ := next
      rw [eq] at old
      rcases List.mem_append.mp old with was | new
      · exact .inl was
      · cases List.mem_singleton.mp new
        obtain ⟨h1, h2, h3, h4⟩ := more
        exact .inr ⟨by rw [ids, id]; exact List.mem_cons_self, h1, h2, h3, ⟨_, id⟩, h4⟩
    · exact .inr ⟨by rw [ids]; exact List.mem_cons_of_mem _ mem, more⟩

/-! ## The events of a launch -/

theorem emit_log {m : Machine P} (rec : m.record = true) (y : StrandId) (ks : List EvKind) :
    (m.emit y ks).record = true ∧
      (m.emit y ks).trace.toList = m.trace.toList ++ FrameStep.emitted m y ks := by
  rw [FrameStep.emit_eq m y ks rec]
  exact ⟨rec, FrameStep.trace_toList_append _ _⟩

theorem claims_log (accs : List Access) (m : Machine P) :
    (m.noteClaims accs).record = m.record ∧ (m.noteClaims accs).trace = m.trace := by
  induction accs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    split <;> (try split) <;> exact ⟨rfl, rfl⟩

/-- The events of binding parameters are no uses and start nothing. -/
theorem bind_quiet {act : ActId} {args : List (String × Held)} {k : EvKind} (h : k ∈ bindEvents act args) :
    k.isUse = false ∧ ∀ v, k ≠ .start v := by
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp h
  cases v <;> simp [Held.targets] at he <;> subst k <;> exact ⟨rfl, fun _ e => by cases e⟩

/-- The start of a context is recorded. -/
theorem start_log {u b n : Machine P} {s : StrandId} {y : Strand P} {ks : List EvKind} {before : List Event}
    (trace : n.trace = (b.emit s (.start y.id :: ks)).trace) (rec : b.record = true)
    (prior : b.trace.toList = u.trace.toList ++ before) (quiet : ∀ k ∈ ks, k.isUse = false)
    (outer : y.member = false) : Starts u n y := by
  intro _
  refine ⟨before, FrameStep.emitted b s ks, { strand := s, kind := .start y.id, origin := b.originOf s },
    ?_, rfl, fun d hd => ⟨?_, fun h => by rw [outer] at h; cases h⟩⟩
  · rw [trace, (emit_log rec _ _).2, prior, List.append_assoc]
    rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    exact quiet k hk

/-- What starting the members `ids` of site `site` of origin `o`, numbered from
`i`, leaves of `m`: a key for each, two of which are siblings, and the start of
each among events that are no uses and start no other strand. -/
structure Launched (o : StrandId) (site i : Nat) (m n : Machine P) (ids : List StrandId) : Prop where
  keep : ∀ p ∈ m.members, p ∈ n.members
  keys : ∀ w ∈ ids, ∃ j, i ≤ j ∧ (w, ({ origin := o, site, index := j, taken := true } : MemberKey)) ∈ n.members
  apart : ∀ v ∈ ids, ∀ w ∈ ids, v = w ∨ Siblings n v w
  log : ∃ es : List Event, n.trace.toList = m.trace.toList ++ es ∧
    (∀ d ∈ es, d.kind.isUse = false ∧ ∀ v, d.kind = .start v → v ∈ ids) ∧
    ∀ w ∈ ids, ∃ d ∈ es, d.kind = .start w

theorem launch_log (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), m.record = true →
      Launched o site i m (startMembers m s o site cells r i entries).1
        (startMembers m s o site cells r i entries).2
  | [], m, i, _ =>
    ⟨fun _ h => h, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      [], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  | (entry, args) :: rest, m, i, rec => by
    let child := o ++ [(m.counts o).started]
    let next := startNext m s o site cells r i entry args
    let base := startBase m s o site cells r i entry args
    let key : MemberKey := { origin := o, site, index := i, taken := true }
    have logs := emit_log (m := base) rec s (.start child :: bindEvents (child, 0) args)
    have members : next.members = m.members ++ [(child, key)] := by
      show (base.emit s (.start child :: bindEvents (child, 0) args)).members = _
      rw [FrameStep.emit_eq base s _ rec]
      rfl
    have more := launch_log s o site cells r rest next (i + 1) logs.1
    show Launched o site i m (startMembers next s o site cells r (i + 1) rest).1
      (child :: (startMembers next s o site cells r (i + 1) rest).2)
    generalize startMembers next s o site cells r (i + 1) rest = last at more ⊢
    have own : (child, key) ∈ last.1.members :=
      more.keep _ (by rw [members]; exact List.mem_append_right _ List.mem_cons_self)
    refine ⟨fun p hp => more.keep p (by rw [members]; exact List.mem_append_left _ hp), ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | tail
      · exact ⟨i, Nat.le_refl _, own⟩
      · obtain ⟨j, le, mem⟩ := more.keys w tail
        exact ⟨j, by omega, mem⟩
    · intro v hv w hw
      rcases List.mem_cons.mp hv with rfl | hv <;> rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl rfl
      · obtain ⟨j, le, mem⟩ := more.keys w hw
        exact .inr ⟨_, _, own, mem, rfl, rfl, rfl, rfl, by show i ≠ j; omega⟩
      · obtain ⟨j, le, mem⟩ := more.keys v hv
        exact .inr ⟨_, _, mem, own, rfl, rfl, rfl, rfl, by show j ≠ i; omega⟩
      · exact more.apart v hv w hw
    · obtain ⟨es, trace, quiet, starts⟩ := more.log
      have first : next.trace.toList =
          m.trace.toList ++ FrameStep.emitted base s (.start child :: bindEvents (child, 0) args) := logs.2
      refine ⟨FrameStep.emitted base s (.start child :: bindEvents (child, 0) args) ++ es,
        by rw [trace, first, List.append_assoc], ?_, ?_⟩
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
          rcases List.mem_cons.mp hk with rfl | hk
          · exact ⟨rfl, fun v e => by cases e; exact List.mem_cons_self⟩
          · exact ⟨(bind_quiet hk).1, fun v e => absurd e ((bind_quiet hk).2 v)⟩
        · exact ⟨(quiet d hd).1, fun v e => List.mem_cons_of_mem _ ((quiet d hd).2 v e)⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · obtain ⟨e, he, kind⟩ := FrameStep.emitted_kind (m := base) (y := s)
            (ks := .start child :: bindEvents (child, 0) args) (k := .start child) List.mem_cons_self
          exact ⟨e, List.mem_append_left _ he, kind⟩
        · obtain ⟨d, hd, kind⟩ := starts w hw
          exact ⟨d, List.mem_append_right _ hd, kind⟩

/-- Each member a launch adds has its start recorded. -/
theorem Launched.starts {o : StrandId} {site i : Nat} {u m n n' : Machine P} {ids : List StrandId}
    {y : Strand P} {before : List Event} (h : Launched o site i m n ids) (mem : y.id ∈ ids)
    (prior : m.trace.toList = u.trace.toList ++ before) (trace : n'.trace = n.trace)
    (members : n'.members = n.members) : Starts u n' y := by
  intro _
  obtain ⟨es, log, quiet, starts⟩ := h.log
  obtain ⟨e, he, kind⟩ := starts _ mem
  obtain ⟨xs, ys, split⟩ := List.append_of_mem he
  refine ⟨before ++ xs, ys, e, ?_, kind, fun d hd => ?_⟩
  · rw [trace, log, prior, split]
    simp only [List.append_assoc]
  · have q := quiet d (by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd))
    refine ⟨q.1, fun _ => ⟨q.1, fun v e => (h.apart v (q.2 v e) _ mem).imp_right ?_⟩⟩
    rintro ⟨k, k', hk, hk', rest⟩
    exact ⟨k, k', by rw [members]; exact hk, by rw [members]; exact hk', rest⟩

theorem begun_atomic {o o' : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (hb : (Mode.atomic o h seen next : Mode P).begun o' = true) : o' ∈ h.held o :=
  List.contains_iff_mem.mp hb

/-! ## Handles before a row's control -/

private theorem lookupSet {m : Machine P} {o q : ObjId} {ob : Obj} (ho : m.obj? o = some ob) (v : Obj) :
    (m.setObj q v).obj? o = some (if o = q then v else ob) := by
  let update := fun (p : ObjId × Obj) => if p.1 == q then (p.1, v) else p
  have key : ((fun p : ObjId × Obj => p.1 == o) ∘ update) = (fun p => p.1 == o) := by
    funext p
    simp only [Function.comp_apply, update]
    split <;> rfl
  change ((m.objects.map update).find? (·.1 == o)).map (·.2) = _
  rw [List.find?_map, key]
  unfold Machine.obj? at ho
  cases hf : m.objects.find? (·.1 == o) with
  | none => simp [hf] at ho
  | some p =>
    obtain ⟨i, x⟩ := p
    have hi : i = o := by simpa using List.find?_some hf
    subst i
    simp [hf] at ho
    subst x
    by_cases h : o = q <;> simp [update, h]

theorem handles_setObj {m : Machine P} {w : ObjId} {ob : Obj} (found : m.obj? w = some ob) (v : Obj)
    (same : v.handles = ob.handles) (o : ObjId) :
    ((m.setObj w v).obj? o).map Obj.handles = (m.obj? o).map Obj.handles := by
  by_cases e : o = w
  · subst e
    rw [lookupSet found v, found]
    simp [same]
  · rw [FrameStep.obj?_setObj_other m v e]

/-- Counting a cell's claims changes no object's handles. -/
theorem handles_noteClaims : ∀ (accs : List Access) (m : Machine P) (o : ObjId),
    ((m.noteClaims accs).obj? o).map Obj.handles = (m.obj? o).map Obj.handles
  | [], _, _ => rfl
  | a :: as, m, o => by
    have ih := handles_noteClaims as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> first | rfl | (rename_i found; exact handles_setObj found _ (by rfl) o)

theorem obj?_emit (m : Machine P) (s : StrandId) (ks : List EvKind) (o : ObjId) :
    (m.emit s ks).obj? o = m.obj? o := by
  unfold Machine.emit; split <;> rfl

theorem obj?_setObj_self (m : Machine P) (o : ObjId) (v : Obj) :
    (m.setObj o v).obj? o = (m.obj? o).map fun _ => v := by
  let update := fun (p : ObjId × Obj) => if p.1 == o then (p.1, v) else p
  have key : ((fun p : ObjId × Obj => p.1 == o) ∘ update) = (fun p => p.1 == o) := by
    funext p
    simp only [Function.comp_apply, update]
    split <;> rfl
  change ((m.objects.map update).find? (·.1 == o)).map (·.2) = _
  rw [List.find?_map, key]
  unfold Machine.obj?
  cases hf : m.objects.find? (·.1 == o) with
  | none => rfl
  | some p =>
    have hp : p.1 = o := by simpa using List.find?_some hf
    show some (update p).2 = some v
    simp [update, hp]

theorem counted_of_handles {A B : Machine P} {o : ObjId}
    (h : (A.obj? o).map Obj.handles = (B.obj? o).map Obj.handles) (c : Counted A o) : Counted B o := by
  obtain ⟨ob, found, nz⟩ := c
  rw [found] at h
  cases hb : B.obj? o with
  | none => rw [hb] at h; simp at h
  | some ob' =>
    rw [hb] at h
    refine ⟨ob', hb, fun z => nz ?_⟩
    simp at h
    omega

/-- A statement begins only on objects each of which has a handle. -/
theorem begins_counted {s : StrandId} : ∀ {os : List ObjId} {m n : Machine P}, beginStatements m s os = .ok n →
    ∀ o ∈ os, Counted m o
  | [], _, _, _, _, mem => by cases mem
  | a :: os, m, n, ok, o, mem => by
    simp only [beginStatements] at ok
    split at ok
    · cases ok
    rename_i m' first
    simp only [beginStatement] at first
    split at first
    · rename_i ob found
      split at first
      · rename_i positive
        cases first
        by_cases same : o = a
        · subst same
          exact ⟨ob, found, by simpa using positive⟩
        · rcases List.mem_cons.mp mem with eq | mem
          · exact absurd eq same
          · obtain ⟨ob', found', nz⟩ := begins_counted ok o mem
            rw [obj?_emit, FrameStep.obj?_setObj_other m _ same] at found'
            exact ⟨ob', found', nz⟩
      · cases first
    · cases first

/-- An atomic statement begins only on objects that have a handle. -/
theorem begin_counted {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {accs : List Access} {eff e : List Effect} {o : ObjId} {hd : Atomic}
    {n : P} (h : applyControl env m1 st f callers (.atomicBegin o hd n) accs eff = .next m₂ e) :
    ∀ i ∈ hd.held o, Counted m1 i := by
  simp only [applyControl] at h
  split at h
  · cases h
  · split at h
    · rename_i _ hb
      exact begins_counted hb
    · cases h

/-- A step of a strand waiting at an atomic statement on `o` reads a word of
its guard, tries it again, starts a guard call or takes effect,
holding what the statement names and running. -/
theorem atomic_record [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ X : Strand P, m₂.strands = setL m.strands X ∧ (Same st X ∧
      (∀ o', o' ∈ X.holding → o' ∈ st.holding ∨ o' ∈ hd.held o) ∧
        ∀ o', X.mode.begun o' = true → o' ∈ hd.held o) := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  simp only [atomicStep] at h
  split at h
  · split at h
    · cases h
      exact Strands.pick (Machine.emit_strands _ _ _)
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ m => Or.inl m, fun _ hb => begun_atomic hb⟩
    · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            refine Strands.pick rfl ⟨Same.goto (by constructor <;> rfl) _, ?_, ?_⟩
            · intro i mem
              rw [goto_holding] at mem
              exact .inr mem
            · intro i begun
              rw [goto_mode] at begun
              cases begun
      · split at h
        · cases h
        · cases h
          refine Strands.pick (Machine.emit_strands _ _ _)
            ⟨Same.goto (by constructor <;> rfl) _, ?_, ?_⟩
          · intro o' m
            rw [goto_holding] at m
            exact Or.inr m
          · intro o' hb
            rw [goto_mode] at hb
            simp [Mode.begun] at hb
        · split at h
          · cases h
            exact Strands.pick rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ m => Or.inl m, fun _ hb => begun_atomic hb⟩
          · cases h

/-! ## The records after a step -/

/-- A retry returns to waiting on exactly the objects that the guard
held. The caller survives the filter even if other strands retire. -/
private theorem returned [Code C P] {c : C} {u : Machine P} {s : StrandId}
    {x : Strand P} {ys : List (Strand P)} {fs : List (Frame P)} {steps : Nat}
    {ws : List (ActId × List WindowExtent)} (look : u.strand? s = some x)
    (resume : Strands.Resumes u.strands { x with frames := fs, steps, windows := ws } ys) :
    ∃ L X, ys = setL L X ∧ strandAt L s = some x ∧ Follows c u x X ∧
      ∀ t ∈ L, t ∈ u.strands := by
  cases resume with
  | ordinary | success =>
    exact ⟨_, _, rfl, look, Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (fun _ hb => hb), fun _ h => h⟩
  | retry a _ _ _ _ _ _ held outside =>
    refine ⟨_, _, rfl, ?_, Follows.of ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_,
      fun _ ht => (List.mem_filter.mp ht).1⟩
    · change a.child x.id = false at outside
      rw [StepWalk.found_id look] at outside
      change (a.retire u).strand? s = some x
      rw [StepWalk.strand_retire, outside, ite_eq_right (by decide : ¬ false = true), look]
    · intro _ mem
      cases mem
    · intro i begun
      change x.holding = a.header.held a.target at held
      exact .inl (.inl (by rw [held]; exact begun_atomic begun))

/-- A strand's own step: one case split over every kind of step. -/
theorem ownStep [Code C P] {c : C} {env : Env} {u u' : Machine P} {s : StrandId}
    (step : stepBy c env u s = some u') : Records c u u' s := by
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw]
  suffices records : Records c u m₂ s from records.commits e
  obtain ⟨hend, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨pend, _, _, hs⟩ | ⟨act, _, hs⟩
    · exact Records.set look active rfl hs (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
    · exact Records.set look active rfl hs (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
  | nil =>
    cases hm : x.mode with
    | joining ids cells next =>
      have hs := ReplaySteps.joining_strands hend look active room hp hm raw
      exact Records.set look active rfl hs
        (Follows.idle (Same.goto (by constructor <;> rfl) _) (by rw [goto_holding])
          (fun _ => by rw [goto_mode]; rfl))
    | host k dest writes next produced =>
      have hs := ReplaySteps.resume_strands hend look active room hp hm raw
      exact Records.set look active rfl hs
        (Follows.idle (Same.goto (by constructor <;> rfl) _) (by rw [goto_holding])
          (fun _ => by rw [goto_mode]; rfl))
    | atomic o hd seen next =>
      obtain ⟨X, hs, same, hh, hb⟩ := atomic_record hend look active room hp hm raw
      have hx : ∀ i ∈ hd.held o, Holds x i := fun i named =>
        Or.inr (by rw [hm]; exact List.contains_iff_mem.mpr named)
      exact Records.set look active rfl hs
        (Follows.of same (fun o' m => Or.elim (hh o' m) Or.inl (hx o'))
          (fun o' b => Or.inl (hx o' (hb o' b))))
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f' fs' frames
        split at raw
        · cases raw
        · rename_i store evs ctl ran
          have origin : x.origin = f'.origin := by
            have here : x.frames = f' :: fs' := frames
            simp only [Strand.origin, here]
          obtain ⟨M1, accs, eff, pendingWindows, hM1s, hM1t, hM1o, raw⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)), M1.strands = u.strands ∧
              (u.record = true → M1.record = true ∧
                ∃ before, M1.trace.toList = u.trace.toList ++ before) ∧
              (∀ o, (M1.obj? o).map Obj.handles = (u.obj? o).map Obj.handles) ∧
              applyControl env M1 { x with steps := x.steps + 1, windows := pendingWindows } f' fs' ctl accs eff = .next m₂ e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun rec => by
                rw [(claims_log _ _).1, (claims_log _ _).2]
                have log := emit_log (m := { u with store := store }) rec x.id ((rowStamp c u store x f' fs' ctl).kinds evs)
                exact ⟨log.1, _, log.2⟩,
              fun o => by simp only [handles_noteClaims, obj?_emit] <;> rfl, raw⟩
          cases ctl with
          | goto n =>
            exact Records.set look active hM1s (Strands.goto_strands raw)
              (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
          | call entry args dests resume =>
            exact Records.set look active hM1s (Strands.call_strands raw)
              (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
          | ret results =>
            rcases Strands.ret_strands raw with same | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩
            · exact Records.stay look active (same.trans hM1s)
            · exact Records.set look active hM1s hs
                (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
            · exact Records.set look active hM1s hs
                (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
            · rw [hM1s] at hs
              obtain ⟨L, X, eq, kept, fol, old⟩ := returned (c := c) look hs
              exact Records.grown look active eq kept fol (fun _ mem => .inl (old _ mem))
          | tail entry args rel =>
            exact Records.set look active hM1s (Strands.tail_strands raw)
              (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
          | start entry args dest next walk =>
            simp only [applyControl] at raw
            cases raw
            let S : Strand P :=
              { id := f'.origin ++ [(M1.counts f'.origin).started]
                frames := [{ point := entry
                             act := (f'.origin ++ [(M1.counts f'.origin).started], 0)
                             origin := f'.origin ++ [(M1.counts f'.origin).started] }]
                resultTo := dest
                resultRelease := walk }
            refine Records.grown look active (L := M1.strands ++ [S])
              (X := { x with
                steps := x.steps + 1, windows := pendingWindows
                frames := { f' with point := next, children := f'.children ++ [S.id] } :: fs' })
              (by (rw [Strands.setStrand_strands, Machine.emit_strands,
                    Strands.setCounts_strands]) <;> rfl)
              (Strands.strandAt_append_some (by rw [hM1s]; exact look))
              (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb)) ?_
            intro y hy
            rcases List.mem_append.mp hy with old | new
            · exact .inl (by rw [← hM1s]; exact old)
            · cases List.mem_singleton.mp new
              refine .inr ⟨⟨rfl, rfl, rfl, ⟨_, by rw [origin]⟩, fun _ => rfl, fun h => (by cases h), .inl rfl,
                fun _ h => absurd h List.not_mem_nil⟩, fun rec => ?_⟩
              obtain ⟨here, before, prior⟩ := hM1t rec
              exact start_log rfl (by exact here) (by exact prior) (fun _ hk => (bind_quiet hk).1) rfl rec
          | join next =>
            exact Records.set look active hM1s (Strands.join_strands raw)
              (Follows.idle ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ => rfl))
          | joinOne dest next =>
            obtain ⟨_, _, _, _, _, hs⟩ := Strands.joinOne_strands raw
            exact Records.set look active hM1s hs
              (Follows.idle ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ => rfl))
          | overlap members cells next =>
            by_cases ord : env.overlap f'.origin (M1.counts f'.origin).sites = true
            · simp only [applyControl] at raw
              split at raw
              · cases raw
                refine Records.grown look active (Strands.setStrand_strands _ _) (launch_keeps _ _ _ _ _ _ _ _ (by
                    unfold Machine.strand?
                    rw [Strands.setCounts_strands, hM1s]
                    exact look)) (Follows.idle ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ => rfl)) ?_
                intro y hy
                rcases launch_born _ _ _ _ _ _ _ _ y hy with old | ⟨mem, h1, h2, h0, h3, h4, h5, h6, h7, h8, layer, h9⟩
                · exact .inl (by rw [← hM1s]; exact old)
                · refine .inr ⟨⟨h1, h2, h0, by rw [origin]; exact h3, fun h => ?_, fun _ =>
                    ⟨h5, active, hp, ?_, h6, h7, h8⟩, .inr ⟨_, _, _, rfl, layer⟩, h9⟩, fun rec => ?_⟩
                  · rw [h4] at h
                    cases h
                  · show List.contains _ y.id = true
                    exact List.contains_iff_mem.mpr mem
                  · obtain ⟨here, before, prior⟩ := hM1t rec
                    exact (launch_log _ _ _ _ _ _ _ _ (by exact here)).starts mem prior rfl rfl rec
              · contradiction
            · exact Records.set look active hM1s (ReplaySteps.inOrder_strands (Bool.eq_false_iff.mpr ord) raw)
                (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
          | create kind walk value dest next =>
            exact Records.set look active hM1s (Strands.ctlCreate_strands raw)
              (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
          | share o dest next =>
            exact Records.set look active hM1s (Strands.ctlShare_strands raw)
              (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
          | close handle dest next =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.close_strands raw
            exact Records.set look active hM1s hs
              (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
          | scopeExit ends rel next =>
            exact Records.set look active hM1s (ReplaySteps.scopeExit_exact raw)
              (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
          | atomicBegin o hd next =>
            have counted := begin_counted raw
            obtain ⟨_, hs⟩ := Strands.ctlAtomicBegin_strands raw
            refine Records.set look active hM1s hs (Follows.of ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun o' m => Or.inl m) (fun o' hb => ?_))
            have named := begun_atomic hb
            exact Or.inr ⟨counted_of_handles (hM1o o') (counted o' named),
              _, _, _, _, _, _, _, hm, hp, frames, ran, named⟩
          | atomicEnd next =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.atomicEnd_pend raw
            exact Records.set look active hM1s hs (Follows.of ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun o' m => by simp at m) (fun o' hb => Or.inl (Or.inr hb)))
          | host fn args waits dest writes next =>
            cases hw : waits
            · exact Records.set look active hM1s (ReplaySteps.hostNow_strands hw raw)
                (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
            · obtain ⟨X, hs, same, hh, hb⟩ : ∃ X : Strand P, m₂.strands = setL M1.strands X ∧
                  (Same x X ∧ X.holding = x.holding ∧
                    ∀ o, X.mode.begun o = false) := by
                subst hw
                simp only [applyControl] at raw
                repeat' split at raw
                all_goals first
                  | (cases raw; done)
                  | contradiction
                  | (cases raw
                     exact Strands.pick (by rw [Machine.emit_strands, Strands.setCounts_strands])
                       ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩)
              exact Records.set look active hM1s hs (Follows.idle same hh hb)
          | input dest next =>
            exact Records.set look active hM1s (ReplaySteps.input_strands raw)
              (Follows.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ hb => hb))
          | endExecution fn args status dest =>
            have hs : m₂.strands = M1.strands := by
              simp only [applyControl] at raw
              split at raw
              · cases raw
              · cases raw
                simp only [Strands.setCounts_strands, Machine.emit_strands]
            exact Records.stay look active (hs.trans hM1s)

/-- A step of the host that concerns strand `s` produces the outcome of the
call it waits for, and changes no other record. -/
theorem hostStep [Code C P] {c : C} {env : Env} {u u' : Machine P} {s : StrandId}
    (step : stepAt c env u (.host s) = some u') : Records c u u' s := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold produceStep at step
  split at step <;> try contradiction
  rename_i a found
  split at step <;> try contradiction
  rename_i k dest writes pt mode
  split at step <;> try contradiction
  rename_i allowed
  have active : a.completed = false := by
    simp only [Bool.and_eq_true] at allowed
    simpa using allowed.1
  dsimp only at step
  split at step <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok w =>
    change (Except.ok (w.markHost u.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases step
    have same : (w.markHost u.trace.size).strands = u.strands := by
      show w.strands = u.strands
      rw [writePairs_strands hpairs, Machine.emit_strands]
    suffices records : Records c u ((w.markHost u.trace.size).setStrand
        { a with mode := .host k dest writes pt (some (env.inputs.hostOutcome a.origin k)) }) s
      from records.commits [.host]
    exact Records.set found active same (Strands.setStrand_strands _ _)
      (Follows.idle ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ => rfl))

/-- The host's termination changes no record. -/
theorem terminateStrands [Code C P] {c : C} {env : Env} {u u' : Machine P}
    (step : stepAt c env u .terminate = some u') : u'.strands = u.strands := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold terminateStep at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  cases step
  rfl

/-- A step sets the record of the strand it concerns, or, as the host's
termination, none. -/
theorem stepRecords [Code C P] {c : C} {env : Env} {src : StepSource} {u u' : Machine P}
    (step : stepAt c env u src = some u') : Records c u u' src.concerns ∨ u'.strands = u.strands := by
  cases src with
  | strand s => exact .inl (ownStep step)
  | host s => exact .inl (hostStep step)
  | terminate => exact .inr (terminateStrands step)

/-! ## Lifetimes across a step -/

/-- An object with a handle is live, and stays live across a step. -/
theorem keepCounted [Code C P] {c : C} {env : Env} {src : StepSource} {u u' : Machine P} {o : ObjId}
    (inv : OtherStep.Inv u) (step : stepAt c env u src = some u') (pos : Counted u o) : Alive u' o := by
  obtain ⟨ob, found, nz⟩ := pos
  have alive : ob.live = true := by
    cases h : ob.live
    · exact absurd (inv.dead o ob found h) nz
    · rfl
  have g := (OtherStep.Inv.step inv step).life o
  rw [found] at g
  cases h' : u'.obj? o with
  | none =>
    rw [h'] at g
    simp only [OtherStep.Progress] at g
  | some ob' =>
    rw [h'] at g
    simp only [OtherStep.Progress] at g
    refine ⟨ob', h', ?_⟩
    cases hl : ob'.live
    · rcases g.2.2.2 hl with d | z
      · rw [alive] at d
        cases d
      · exact absurd z nz
    · rfl

/-- A live object a strand holds or has begun on has a handle, the one that
strand's statement counts as (`handlesHeld`). -/
theorem heldCounted {u : Machine P} {o : ObjId} {t : Strand P} (counted : HandlesCountedIn u)
    (alive : Alive u o) (mem : t ∈ u.strands) (held : Holds t o) : Counted u o := by
  obtain ⟨ob, found, live⟩ := alive
  refine ⟨ob, found, ?_⟩
  have n := counted o ob found live
  have present : t ∈ u.strands.filter (fun a => a.holding.contains o || a.mode.begun o) :=
    List.mem_filter.mpr ⟨mem, by simpa using (show o ∈ t.holding ∨ t.mode.begun o = true from held)⟩
  have positive := List.length_pos_of_mem present
  unfold handlesHeld at n
  omega

/-- Every object a strand of `u` holds or has begun on is live. -/
def All (u : Machine P) : Prop := ∀ t ∈ u.strands, ∀ o, Holds t o → Alive u o

theorem All.initial [Code C P] (c : C) : All (Machine.start c : Machine P) := by
  intro t ht o held
  cases List.mem_singleton.mp ht
  rcases held with h | h
  · exact absurd (show o ∈ ([] : List ObjId) from h) List.not_mem_nil
  · exact Bool.noConfusion (show false = true from h)

theorem All.step [Code C P] {c : C} {env : Env} {src : StepSource} {u u' : Machine P} (h : All u)
    (inv : OtherStep.Inv u) (counted : HandlesCountedIn u) (step : stepAt c env u src = some u') :
    All u' := by
  have old : ∀ t ∈ u.strands, ∀ o, Holds t o → Alive u' o := fun t mem o held =>
    keepCounted inv step (heldCounted counted (h t mem o held) mem held)
  intro t ht o held
  rcases stepRecords step with ⟨x, X, look, _, _, fol, all⟩ | same
  · rcases all t ht with was | rfl | born
    · exact old t was o held
    · rcases fol.holds o held with was | handle
      · exact old x (List.mem_of_find?_eq_some look) o was
      · exact keepCounted inv step handle.1
    · simp [Holds, born.holding, born.mode, Mode.begun] at held
  · exact old t (same ▸ ht) o held

/-- A step that changes no object and leaves a strand holding only what one
held before keeps it. -/
theorem All.unmoved {u u' : Machine P} (h : All u) (objects : u'.objects = u.objects)
    (back : ∀ t ∈ u'.strands, ∃ x ∈ u.strands, ∀ o, Holds t o → Holds x o) : All u' := by
  intro t ht o held
  obtain ⟨x, hx, holds⟩ := back t ht
  obtain ⟨b, found, alive⟩ := h x hx o (holds o held)
  refine ⟨b, ?_, alive⟩
  unfold Machine.obj? at found ⊢
  rw [objects]
  exact found

/-- Along an execution whose machines count their handles. -/
theorem All.along [Code C P] {c : C} {env : Env} {u v : Machine P} (path : Reaches c env u v)
    (inv : OtherStep.Inv u)
    (counted : ∀ w, Reaches c env u w → Reaches c env w v → HandlesCountedIn w) (h : All u) : All v := by
  induction path with
  | refl => exact h
  | step a b d src first rest ih =>
    exact ih (OtherStep.Inv.step inv first).next
      (fun w p q => counted w (.step _ _ _ _ first p) q)
      (h.step inv (counted a (.refl _) (.step _ _ _ _ first rest)) first)

/-- At every machine an execution passes that counted the handles at each. -/
theorem All.passed [Code C P] {c : C} {env : Env} {m u : Machine P}
    (counted : ∀ w, PassesThrough c env m w → HandlesCountedIn w) (path : PassesThrough c env m u) :
    All u :=
  All.along path.1 (OtherStep.Inv.start c)
    (fun w p q => counted w ⟨p, Lineage.append q path.2⟩) (.initial c)

/-- Along a strand's run alone whose machines count their handles. -/
theorem All.alone [Code C P] {c : C} {env : Env} {y : StrandId} {inside : Machine P → Prop}
    {u v : Machine P} (path : StepsAlone c env y inside u v) (inv : OtherStep.Inv u)
    (counted : ∀ w, StepsAlone c env y inside u w → HandlesCountedIn w) (h : All u) : All v := by
  induction path with
  | refl => exact h
  | step a b d here first _ ih =>
    have first' : stepAt c env a (.strand y) = some b := first
    exact ih (OtherStep.Inv.step inv first').next
      (fun w p => counted w (.step _ _ _ here first p)) (h.step inv (counted a (.refl _)) first')

end HeldLive

/-! ## The strands that exist along an execution -/

namespace HandleOrder

/-- A step keeps each strand a member or a context. -/
theorem member_step {C P : Type} [Code C P] {c : C} {env : Env} {u n : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n) :
    ∀ t y, u.strand? t = some y → ∃ z, n.strand? t = some z ∧ z.member = y.member := by
  have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step
  intro t y look
  rcases HeldLive.stepRecords step with ⟨x, X, here, _, next, follows, _⟩ | same
  · by_cases eq : t = src.concerns
    · subst eq
      cases Option.some.inj (look.symm.trans here)
      exact ⟨X, next, follows.same.member⟩
    · refine ⟨y, Classical.byContradiction fun changed => ?_, rfl⟩
      have none := (rel.strands t eq fun same => changed (same.trans look)).1
      rw [look] at none
      cases none
  · refine ⟨y, ?_, rfl⟩
    unfold Machine.strand? at look ⊢
    rw [same]
    exact look

/-- Each strand stays a member or a context along an execution. -/
theorem member_kept {C P : Type} [Code C P] {c : C} {env : Env} {u n : Machine P}
    (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u n) :
    ∀ t y, u.strand? t = some y → ∃ z, n.strand? t = some z ∧ z.member = y.member := by
  induction path with
  | refl => exact fun _ y look => ⟨y, look, rfl⟩
  | step a b d src first _ ih =>
    intro t y look
    obtain ⟨z, hz, one⟩ := member_step reach first t y look
    obtain ⟨w, hw, two⟩ := ih (reach.tail first) t z hz
    exact ⟨w, hw, two.trans one⟩

/-- A context stays one. -/
theorem context_kept {C P : Type} [Code C P] {c : C} {env : Env} {u n : Machine P}
    (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u n) {x : StrandId}
    (h : IsContext u x) : IsContext n x := by
  obtain ⟨y, look, plain⟩ := h
  obtain ⟨z, there, same⟩ := member_kept reach path x y look
  exact ⟨z, there, same.trans plain⟩

end HandleOrder
end Kernel
