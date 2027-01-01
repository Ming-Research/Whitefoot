module

public import Whitefoot.OwnProofs.Common
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep

/-!
# The strands of a realized run (#1221, #1223)

The shape of every machine a realized run reaches, whatever strands it
starts and joins and whatever atomic statements it runs (`StrandsShape`,
`reached_strands`): every strand redirects nothing, reaches through no other
strand's atomic statement and holds at most one object; each frame of a
strand belongs to a function, and a completed strand has none; a strand runs
rows, waits at a join node for the strands its join names, waits, holding no
object, at an atomic statement's begin node until the statement takes effect
(`AtomicWait`), or waits on the host at the point its call goes on at
(`HostWaits`); and every strand a frame started and has not joined, and
every strand a waiting strand joins, is a strand of the machine, whose result,
where it goes to a binding of the frame's activation, fits that binding's
declared type.

The proof is by `reaches_invariant`. A step a strand owes changes no part of
the shape. A realized row step ends with a control `controlMatches` admits
(`stepRealizes_controls`), which goes on at a node of the frame's own function
(`ControlStays`), so the activation a started strand began with runs the
started function until its last return, where `retFits` gives that the
returned value fits the function's result type. A start appends a strand
whose identity no strand has (`FrameStep.Inv`), typed as the start's event
(`evTyped`); a join records the frame's children for the joining step, and
`joinsTakeUnboundStarts` gives that a join of every child joins none whose
result goes to a binding. A joining step goes on at the join's successor. An
atomic statement begins only where its strand holds no object, and leaves the
frame at its node; the step that takes effect holds the statement's objects,
each once, and goes on at the begin's successor, and the end holds none.

`reached_shape`, the one strand of a run of a program that starts and joins
no strand (`OwnProgram.sequential`), is a corollary.
-/

@[expose] public section


namespace Kernel
namespace Strands

variable {Ty : Type} [DecidableEq Ty] {P : Type}

/-! ## Strands by identity -/

/-- The strand of identity `i` among `xs`, as `Machine.strand?` finds it. -/
def strandAt (xs : List (Strand P)) (i : StrandId) : Option (Strand P) :=
  xs.find? (·.id == i)

/-- The strands with the one of `st`'s identity replaced by `st`, as
`Machine.setStrand` replaces it. -/
def setL (xs : List (Strand P)) (st : Strand P) : List (Strand P) :=
  xs.map fun x => if x.id == st.id then st else x

theorem setStrand_strands (m : Machine P) (st : Strand P) :
    (m.setStrand st).strands = setL m.strands st := rfl

theorem setCounts_strands (m : Machine P) (o : StrandId) (k : Counts) :
    (m.setCounts o k).strands = m.strands := rfl

theorem strandAt_some {xs : List (Strand P)} {i : StrandId} {y : Strand P}
    (h : strandAt xs i = some y) : y ∈ xs ∧ y.id = i := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have h₁ := List.find?_some h
  simpa using h₁

theorem strandAt_setL (xs : List (Strand P)) (st : Strand P) (i : StrandId) :
    strandAt (setL xs st) i = (strandAt xs i).map fun x => if x.id == st.id then st else x := by
  have hp : ((fun x : Strand P => x.id == i) ∘ fun x => if x.id == st.id then st else x) =
      fun x => x.id == i := by
    funext x
    simp only [Function.comp_apply]
    split
    · rename_i h
      simp only [beq_iff_eq] at h
      rw [h]
    · rfl
  unfold strandAt setL
  rw [List.find?_map, hp]

theorem strandAt_setL_self {xs : List (Strand P)} {st : Strand P} {i : StrandId} {y : Strand P}
    (h : strandAt xs i = some y) (he : y.id = st.id) : strandAt (setL xs st) i = some st := by
  rw [strandAt_setL, h]
  simp [he]

theorem strandAt_setL_other {xs : List (Strand P)} {st : Strand P} {i : StrandId} {y : Strand P}
    (h : strandAt xs i = some y) (he : y.id ≠ st.id) : strandAt (setL xs st) i = some y := by
  rw [strandAt_setL, h]
  simp [he]

theorem strandAt_eq {xs : List (Strand P)} {st z : Strand P} {i : StrandId}
    (hst : strandAt xs st.id = some st) (hz : strandAt xs i = some z) (he : z.id = st.id) : z = st := by
  have hi : i = st.id := by rw [← (strandAt_some hz).2, he]
  subst hi
  exact Option.some.inj (hz.symm.trans hst)

theorem setL_ids (xs : List (Strand P)) (st : Strand P) :
    (setL xs st).map Strand.id = xs.map Strand.id := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [setL, List.map_cons] at ih ⊢
    rw [ih]
    congr 1
    split
    · rename_i h
      exact (beq_iff_eq.mp h).symm
    · rfl

theorem setL_length (xs : List (Strand P)) (st : Strand P) : (setL xs st).length = xs.length := by
  simp [setL]

theorem strandAt_append_some {xs : List (Strand P)} {c : Strand P} {i : StrandId} {y : Strand P}
    (h : strandAt xs i = some y) : strandAt (xs ++ [c]) i = some y :=
  FrameStep.find?_append_some h

theorem strandAt_append_new {xs : List (Strand P)} {c : Strand P} (h : ∀ y ∈ xs, y.id ≠ c.id) :
    strandAt (xs ++ [c]) c.id = some c := by
  unfold strandAt
  have hn : xs.find? (·.id == c.id) = none := List.find?_eq_none.mpr fun y hy => by simpa using h y hy
  rw [FrameStep.find?_append_none hn]
  simp

/-! ## The shape -/

/-- The function of the last frame, including a supplied definition:
for a strand, the activation it began with. -/
def lastFn (nodeOf : NodeMap P Ty) (fs : List (Frame P)) : Option Nat :=
  fs.getLast?.bind fun g => nodeOf.functionAt g.point

/-- A strand's result fits type `t`: while the strand has not completed, the
activation it began with runs a function whose result type is `t`, and once
it has, a result it holds is an owned value of `t`'s shape [WAIT-3]. -/
def ResultFits (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (y : Strand P) (t : Ty) : Prop :=
  (y.completed = false → ∃ fn b, lastFn nodeOf y.frames = some fn ∧ prog[fn]? = some b ∧ b.results = [t]) ∧
  ∀ h, y.result = some h → ∃ v, h = .owned v ∧ fitsTy tc t v = true

/-- Strand `i`, which frame `g` started, is a strand of the machine, and where
its result goes to a binding of the frame's activation, the function the
frame runs declares that binding own-mode with a type the strand's result
fits [WAIT-3]. -/
def ChildOf (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (xs : List (Strand P)) (g : Frame P) (i : StrandId) : Prop :=
  ∃ y, strandAt xs i = some y ∧ ∀ name, y.resultTo = some (Place.binding g.act name) →
    ∃ fn k b t, nodeOf g.point = some (fn, k) ∧ prog[fn]? = some b ∧ b.decl? name = some (t, .own) ∧
      ResultFits tc prog nodeOf y t

/-- Frame `g` waits at a join node for the strands `ids`, then goes on at
`next`, a successor of the node in the same function: after a join of every
strand the activation started, none of `ids` has its result go to a binding;
after the join of one binding, `ids` is the one strand whose result goes to
that binding of the frame's activation. Each is a strand the frame started
(`ChildOf`). -/
def Joining (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (xs : List (Strand P)) (g : Frame P) (ids : List StrandId) (next : P) : Prop :=
  ∃ fn j b node, nodeOf g.point = some (fn, j) ∧ prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
    (∃ k, nodeOf next = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true) ∧
    ((node.evs.getLast? = some Ev.join ∧ ∀ i ∈ ids, ((strandAt xs i).bind (·.resultTo)).isNone = true) ∨
      ∃ name i y, node.evs.getLast? = some (Ev.joinOne name) ∧ ids = [i] ∧ strandAt xs i = some y ∧
        y.resultTo = some (Place.binding g.act name)) ∧
    ∀ i ∈ ids, ChildOf tc prog nodeOf xs g i

/-- Frame `g` waits at an atomic statement's begin, at a node whose last
event begins the statement, until the statement takes effect, when its strand
goes on at `next`, a successor of the node in the same function [SHARE-3]. -/
def AtomicWait (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (g : Frame P) (next : P) : Prop :=
  ∃ fn j b node, nodeOf g.point = some (fn, j) ∧ prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
    (∃ k, nodeOf next = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true) ∧
    ∃ x h gd, node.evs.getLast? = some (Ev.atomicBegin x h gd)

/-- Strand `x` waits on the host at the point its running frame goes on at,
where the outcome of its call goes to its destination [WAIT-2, HOST-2]. -/
def HostWaits (x : Strand P) : Prop :=
  ∃ g rest k dest writes produced, x.frames = g :: rest ∧ x.mode = .host k dest writes g.point produced

/-- A saved wait still names the same outer function. Its children
remain typed even when another strand has delivered a result since. -/
structure Saved (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (xs : List (Strand P)) (fs : List (Frame P)) (a : GuardAttempt P) : Prop where
  wait : ∃ g rest, a.frames = g :: rest ∧ AtomicWait prog nodeOf g a.entry
  last : lastFn nodeOf a.frames = lastFn nodeOf fs
  frames : AtFunctions nodeOf a.frames
  children : ∀ g ∈ a.frames, ∀ i ∈ g.children, ChildOf tc prog nodeOf xs g i

/-- The shape of one strand `x` among the strands `xs`. -/
structure StrandShape (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (xs : List (Strand P)) (x : Strand P) : Prop where
  context : x.member = false
  saved : ∀ a, x.attempt = some a → (lastFn nodeOf x.frames).isSome = true → Saved tc prog nodeOf xs x.frames a
  redirect : x.redirect = []
  within : x.within = []
  holding : x.holding.Nodup
  frames : AtFunctions nodeOf x.frames
  done : x.completed = true → x.frames = []
  mode : x.mode = .run ∨ (∃ g rest ids next, x.frames = g :: rest ∧ x.mode = .joining ids [] next ∧
    Joining tc prog nodeOf xs g ids next) ∨
    (∃ g rest o h seen next, x.frames = g :: rest ∧ x.mode = .atomic o h seen next ∧ x.holding = [] ∧
      AtomicWait prog nodeOf g next) ∨ HostWaits x
  children : ∀ g ∈ x.frames, ∀ i ∈ g.children, ChildOf tc prog nodeOf xs g i

/-- The shape of a list of strands: distinct identities, one strand in a run
of a sequential program, and each strand's shape. -/
def ShapeL (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (xs : List (Strand P)) : Prop :=
  (xs.map Strand.id).Nodup ∧ (prog.sequential = true → xs.length = 1) ∧
    ∀ x ∈ xs, StrandShape tc prog nodeOf xs x

/-- The shape of the strands of a machine a realized run reaches. -/
def StrandsShape (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) : Prop :=
  ShapeL tc prog nodeOf m.strands

variable {tc : TypeCells Ty} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}

/-! ## Replacing a strand -/

/-- `st'` replaces `st`, the strand of its identity among `xs`, keeping where
its result goes and what its result fits. -/
structure Replaces (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (xs : List (Strand P)) (st st' : Strand P) : Prop where
  found : strandAt xs st.id = some st
  id : st'.id = st.id
  res : st'.resultTo = st.resultTo
  fit : ∀ d t, st.resultTo = some d → ResultFits tc prog nodeOf st t → ResultFits tc prog nodeOf st' t

omit [DecidableEq Ty] in
theorem ChildOf.set {xs : List (Strand P)} {st st' : Strand P} {g : Frame P} {i : StrandId}
    (r : Replaces tc prog nodeOf xs st st') (h : ChildOf tc prog nodeOf xs g i) :
    ChildOf tc prog nodeOf (setL xs st') g i := by
  obtain ⟨y, hy, hk⟩ := h
  by_cases he : y.id = st'.id
  · obtain rfl := strandAt_eq r.found hy (he.trans r.id)
    refine ⟨st', strandAt_setL_self hy he, fun name hn => ?_⟩
    obtain ⟨fn, k, b, t, h1, h2, h3, h4⟩ := hk name (by rw [← r.res]; exact hn)
    exact ⟨fn, k, b, t, h1, h2, h3, r.fit _ t (r.res.symm.trans hn) h4⟩
  · exact ⟨y, strandAt_setL_other hy he, hk⟩

omit [DecidableEq Ty] in
theorem Joining.set {xs : List (Strand P)} {st st' : Strand P} {g : Frame P} {ids : List StrandId}
    {next : P} (r : Replaces tc prog nodeOf xs st st') (h : Joining tc prog nodeOf xs g ids next) :
    Joining tc prog nodeOf (setL xs st') g ids next := by
  obtain ⟨fn, j, b, node, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fn, j, b, node, h1, h2, h3, h4, ?_, fun i hi => (h6 i hi).set r⟩
  rcases h5 with ⟨hl, hn⟩ | ⟨name, i, y, hl, rfl, hy, hr⟩
  · refine .inl ⟨hl, fun i hi => ?_⟩
    have hi' := hn i hi
    cases hs : strandAt xs i with
    | none => simp [strandAt_setL, hs]
    | some z =>
      rw [hs] at hi'
      by_cases he : z.id = st'.id
      · rw [strandAt_setL_self hs he]
        obtain rfl := strandAt_eq r.found hs (he.trans r.id)
        simpa [r.res] using hi'
      · rw [strandAt_setL_other hs he]
        exact hi'
  · by_cases he : y.id = st'.id
    · obtain rfl := strandAt_eq r.found hy (he.trans r.id)
      exact .inr ⟨name, i, st', hl, rfl, strandAt_setL_self hy he, by rw [r.res]; exact hr⟩
    · exact .inr ⟨name, i, y, hl, rfl, strandAt_setL_other hy he, hr⟩

omit [DecidableEq Ty] in
theorem StrandShape.set {xs : List (Strand P)} {st st' x : Strand P}
    (r : Replaces tc prog nodeOf xs st st') (h : StrandShape tc prog nodeOf xs x) :
    StrandShape tc prog nodeOf (setL xs st') x where
  context := h.context
  saved := fun a ha live => by
    have old := h.saved a ha live
    exact ⟨old.wait, old.last, old.frames, fun g hg i hi => (old.children g hg i hi).set r⟩
  redirect := h.redirect
  within := h.within
  holding := h.holding
  frames := h.frames
  done := h.done
  mode := h.mode.imp id (Or.imp (fun ⟨g, rest, ids, next, h1, h2, h3⟩ => ⟨g, rest, ids, next, h1, h2, h3.set r⟩) id)
  children := fun g hg i hi => (h.children g hg i hi).set r

omit [DecidableEq Ty] in
theorem ShapeL.set {xs : List (Strand P)} {st st' : Strand P} (hsh : ShapeL tc prog nodeOf xs)
    (r : Replaces tc prog nodeOf xs st st') (hnew : StrandShape tc prog nodeOf (setL xs st') st') :
    ShapeL tc prog nodeOf (setL xs st') := by
  obtain ⟨hnd, hseq, hall⟩ := hsh
  refine ⟨by rw [setL_ids]; exact hnd, fun h => by rw [setL_length]; exact hseq h, ?_⟩
  intro x hx
  unfold setL at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  by_cases he : y.id = st'.id
  · show StrandShape tc prog nodeOf (setL xs st') (if y.id == st'.id then st' else y)
    have hb : (y.id == st'.id) = true := by simp [he]
    rw [ite_eq_left hb]
    exact hnew
  · show StrandShape tc prog nodeOf (setL xs st') (if y.id == st'.id then st' else y)
    have hb : ¬ (y.id == st'.id) = true := by simp [he]
    rw [ite_eq_right hb]
    exact (hall y hy).set r

/-! ## Appending a strand -/

omit [DecidableEq Ty] in
theorem ChildOf.append {xs : List (Strand P)} {c : Strand P} {g : Frame P} {i : StrandId}
    (h : ChildOf tc prog nodeOf xs g i) : ChildOf tc prog nodeOf (xs ++ [c]) g i := by
  obtain ⟨y, hy, hk⟩ := h
  exact ⟨y, strandAt_append_some hy, hk⟩

omit [DecidableEq Ty] in
theorem Joining.append {xs : List (Strand P)} {c : Strand P} {g : Frame P} {ids : List StrandId}
    {next : P} (h : Joining tc prog nodeOf xs g ids next) : Joining tc prog nodeOf (xs ++ [c]) g ids next := by
  obtain ⟨fn, j, b, node, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fn, j, b, node, h1, h2, h3, h4, ?_, fun i hi => (h6 i hi).append⟩
  rcases h5 with ⟨hl, hn⟩ | ⟨name, i, y, hl, rfl, hy, hr⟩
  · refine .inl ⟨hl, fun i hi => ?_⟩
    obtain ⟨y, hy, _⟩ := h6 i hi
    have hi' := hn i hi
    rw [hy] at hi'
    rw [strandAt_append_some hy]
    exact hi'
  · exact .inr ⟨name, i, y, hl, rfl, strandAt_append_some hy, hr⟩

omit [DecidableEq Ty] in
theorem StrandShape.append {xs : List (Strand P)} {c x : Strand P}
    (h : StrandShape tc prog nodeOf xs x) : StrandShape tc prog nodeOf (xs ++ [c]) x where
  context := h.context
  saved := fun a ha live => by
    have old := h.saved a ha live
    exact ⟨old.wait, old.last, old.frames, fun g hg i hi => (old.children g hg i hi).append⟩
  redirect := h.redirect
  within := h.within
  holding := h.holding
  frames := h.frames
  done := h.done
  mode := h.mode.imp id (Or.imp (fun ⟨g, rest, ids, next, h1, h2, h3⟩ => ⟨g, rest, ids, next, h1, h2, h3.append⟩) id)
  children := fun g hg i hi => (h.children g hg i hi).append

omit [DecidableEq Ty] in
theorem ShapeL.append {xs : List (Strand P)} {c : Strand P} (hsh : ShapeL tc prog nodeOf xs)
    (fresh : ∀ y ∈ xs, y.id ≠ c.id) (hseq : prog.sequential = false)
    (hc : StrandShape tc prog nodeOf (xs ++ [c]) c) : ShapeL tc prog nodeOf (xs ++ [c]) := by
  obtain ⟨hnd, _, hall⟩ := hsh
  refine ⟨?_, fun h => Bool.noConfusion (hseq.symm.trans h), ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
    intro a ha b hb heq
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact fresh y hy (heq.trans hb)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hall x hx).append
    · rw [List.mem_singleton.mp hx]
      exact hc

/-! ## Frames that go on in their function -/

omit [DecidableEq Ty] in
theorem ChildOf.repoint {xs : List (Strand P)} {g : Frame P} {i : StrandId}
    (h : ChildOf tc prog nodeOf xs g i) (g' : Frame P) (hact : g'.act = g.act)
    (hpt : ∀ fn k, nodeOf g.point = some (fn, k) → ∃ k', nodeOf g'.point = some (fn, k')) :
    ChildOf tc prog nodeOf xs g' i := by
  obtain ⟨y, hy, hk⟩ := h
  refine ⟨y, hy, fun name hn => ?_⟩
  obtain ⟨fn, k, b, t, h1, h2, h3, h4⟩ := hk name (by rw [← hact]; exact hn)
  obtain ⟨k', h1'⟩ := hpt fn k h1
  exact ⟨fn, k', b, t, h1', h2, h3, h4⟩

omit [DecidableEq Ty] in
theorem same_fn {p n : P} {fn j k : Nat} (hp : nodeOf p = some (fn, j)) (hn : nodeOf n = some (fn, k)) :
    ∀ fn' k', nodeOf p = some (fn', k') → ∃ k'', nodeOf n = some (fn', k'') := by
  intro fn' k' h
  rw [hp] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨k, hn⟩

omit [DecidableEq Ty] in
theorem fst_eq {n p : P} {fn j k : Nat} (hn : nodeOf n = some (fn, k)) (hp : nodeOf p = some (fn, j)) :
    nodeOf.functionAt n = nodeOf.functionAt p := by
  unfold NodeMap.functionAt
  rw [hn, hp]

omit [DecidableEq Ty] in
theorem lastFn_cons_cons (nodeOf : NodeMap P Ty) (a b : Frame P) (rest : List (Frame P)) :
    lastFn nodeOf (a :: b :: rest) = lastFn nodeOf (b :: rest) := by
  first | rfl | simp [lastFn]

omit [DecidableEq Ty] in
theorem lastFn_head {g g' : Frame P} {rest : List (Frame P)}
    (h : nodeOf.functionAt g'.point = nodeOf.functionAt g.point) :
    lastFn nodeOf (g' :: rest) = lastFn nodeOf (g :: rest) := by
  cases rest with
  | nil => exact h
  | cons b rest => rw [lastFn_cons_cons, lastFn_cons_cons]

omit [DecidableEq Ty] in
/-- A strand replaced by one of its identity, with the same result, that has
not completed and whose last frame runs the same function, keeps the shape,
holding each object once; its own mode and frames are judged among the strands
before the step. -/
theorem ShapeL.stepHold {xs : List (Strand P)} {st st' : Strand P}
    (hsh : ShapeL tc prog nodeOf xs) (hst : strandAt xs st.id = some st) (hmem : st ∈ xs)
    (hid : st'.id = st.id) (hres : st'.resultTo = st.resultTo) (hred : st'.redirect = st.redirect)
    (hwit : st'.within = st.within) (hhold : st'.holding.Nodup)
    (hcomp' : st'.completed = false) (hcomp : st.completed = false) (hr' : st'.result = st.result)
    (hlast : lastFn nodeOf st'.frames = lastFn nodeOf st.frames)
    (frames : AtFunctions nodeOf st'.frames)
    (mode : st'.mode = .run ∨ (∃ g rest ids next, st'.frames = g :: rest ∧ st'.mode = .joining ids [] next ∧
      Joining tc prog nodeOf xs g ids next) ∨
      (∃ g rest o h seen next, st'.frames = g :: rest ∧ st'.mode = .atomic o h seen next ∧ st'.holding = [] ∧
        AtomicWait prog nodeOf g next) ∨ HostWaits st')
    (children : ∀ g ∈ st'.frames, ∀ i ∈ g.children, ChildOf tc prog nodeOf xs g i)
    (memberEq : st'.member = st.member := by rfl)
    (carry : ∀ a, st'.attempt = some a → st.attempt = some a ∨
      Saved tc prog nodeOf xs st.frames a := by exact fun _ h => .inl h) :
    ShapeL tc prog nodeOf (setL xs st') := by
  have r : Replaces tc prog nodeOf xs st st' := ⟨hst, hid, hres, fun _ _ _ h =>
    ⟨fun _ => by rw [hlast]; exact h.1 hcomp, fun v hv => h.2 v (by rw [← hr']; exact hv)⟩⟩
  have old := hsh.2.2 st hmem
  refine hsh.set r ⟨memberEq.trans old.context, ?_, ?_, ?_, hhold, frames, fun hc => ?_, ?_, ?_⟩
  · intro a ha live
    have saved := (carry a ha).elim (fun prior => old.saved a prior (hlast ▸ live)) id
    exact ⟨saved.wait, saved.last.trans hlast.symm, saved.frames, fun g hg i hi => (saved.children g hg i hi).set r⟩
  · rw [hred]; exact old.redirect
  · rw [hwit]; exact old.within
  · rw [hcomp'] at hc; cases hc
  · rcases mode with hm | ⟨g, rest, ids, next, h1, h2, h3⟩ | ha | host
    · exact .inl hm
    · exact .inr (.inl ⟨g, rest, ids, next, h1, h2, h3.set r⟩)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr host))
  · intro g hg i hi
    exact (children g hg i hi).set r

omit [DecidableEq Ty] in
/-- A strand replaced by one of its identity, with the same result and the
same objects held, that has not completed and whose last frame runs the same
function, keeps the shape (`ShapeL.stepHold`). -/
theorem ShapeL.step {xs : List (Strand P)} {st st' : Strand P}
    (hsh : ShapeL tc prog nodeOf xs) (hst : strandAt xs st.id = some st) (hmem : st ∈ xs)
    (hid : st'.id = st.id) (hres : st'.resultTo = st.resultTo) (hred : st'.redirect = st.redirect)
    (hwit : st'.within = st.within) (hhold : st'.holding = st.holding)
    (hcomp' : st'.completed = false) (hcomp : st.completed = false) (hr' : st'.result = st.result)
    (hlast : lastFn nodeOf st'.frames = lastFn nodeOf st.frames)
    (frames : AtFunctions nodeOf st'.frames)
    (mode : st'.mode = .run ∨ (∃ g rest ids next, st'.frames = g :: rest ∧ st'.mode = .joining ids [] next ∧
      Joining tc prog nodeOf xs g ids next) ∨
      (∃ g rest o h seen next, st'.frames = g :: rest ∧ st'.mode = .atomic o h seen next ∧ st'.holding = [] ∧
        AtomicWait prog nodeOf g next) ∨ HostWaits st')
    (children : ∀ g ∈ st'.frames, ∀ i ∈ g.children, ChildOf tc prog nodeOf xs g i)
    (memberEq : st'.member = st.member := by rfl)
    (carry : ∀ a, st'.attempt = some a → st.attempt = some a ∨
      Saved tc prog nodeOf xs st.frames a := by exact fun _ h => .inl h) :
    ShapeL tc prog nodeOf (setL xs st') :=
  hsh.stepHold hst hmem hid hres hred hwit (by rw [hhold]; exact (hsh.2.2 st hmem).holding) hcomp' hcomp hr'
    hlast frames mode children memberEq carry

omit [DecidableEq Ty] in
/-- A strand replaced by its last return or the last step of its cleanup. -/
theorem ShapeL.finish {xs : List (Strand P)} {st st' : Strand P}
    (hsh : ShapeL tc prog nodeOf xs) (hst : strandAt xs st.id = some st) (hmem : st ∈ xs)
    (hid : st'.id = st.id) (hres : st'.resultTo = st.resultTo) (hred : st'.redirect = st.redirect)
    (hwit : st'.within = st.within) (hhold : st'.holding = st.holding)
    (hframes : st'.frames = []) (hmode : st'.mode = .run)
    (hfit : ∀ d t, st.resultTo = some d → ResultFits tc prog nodeOf st t → ResultFits tc prog nodeOf st' t)
    (memberEq : st'.member = st.member := by rfl) :
    ShapeL tc prog nodeOf (setL xs st') := by
  have old := hsh.2.2 st hmem
  refine hsh.set ⟨hst, hid, hres, hfit⟩
    ⟨memberEq.trans old.context, ?_, ?_, ?_, ?_, ?_, fun _ => hframes, .inl hmode, ?_⟩
  · intro _ _ live
    rw [hframes] at live
    cases live
  · rw [hred]; exact old.redirect
  · rw [hwit]; exact old.within
  · rw [hhold]; exact old.holding
  · intro g hg
    rw [hframes] at hg
    cases hg
  · intro g hg
    rw [hframes] at hg
    cases hg

/-! ## What a realized control says of where its frame goes on -/

/-- Where a control a realized step ends with goes on: at a node of the
frame's own function `fn`, a join's at a successor of its node `node`; a
call's callee entry at a node. -/
def ControlStays (nodeOf : NodeMap P Ty) (fn : Nat) (node : Node Ty) : Control P → Prop
  | .goto n => ∃ k, nodeOf n = some (fn, k)
  | .scopeExit _ _ n => ∃ k, nodeOf n = some (fn, k)
  | .call entry _ _ resume => (nodeOf entry).isSome = true ∧ ∃ k, nodeOf resume = some (fn, k)
  | .ret _ => True
  | .create _ _ _ _ n => ∃ k, nodeOf n = some (fn, k)
  | .start _ _ _ n _ => ∃ k, nodeOf n = some (fn, k)
  | .join n => ∃ k, nodeOf n = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true
  | .joinOne _ n => ∃ k, nodeOf n = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true
  | .share _ _ n => ∃ k, nodeOf n = some (fn, k)
  | .close _ _ n => ∃ k, nodeOf n = some (fn, k)
  | .atomicBegin _ _ n =>
    (∃ k, nodeOf n = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true) ∧
      ∃ x h gd, node.evs.getLast? = some (Ev.atomicBegin x h gd)
  | .atomicEnd n => ∃ k, nodeOf n = some (fn, k)
  | .input _ n => ∃ k, nodeOf n = some (fn, k)
  | .host _ _ _ _ _ n => ∃ k, nodeOf n = some (fn, k)
  | .endExecution .. => True
  | .tail entry _ _ => nodeOf entry = some (fn, 0)
  | _ => False

theorem controlMatches_stays {cx : Ctx Ty} {fn : Nat} {val : Valuation} {st0 : AState Ty} {node : Node Ty}
    {store : Store} {act : ActId} {ctl : Control P}
    (hnd : cx.body.nodes[cx.node]? = some node)
    (h : controlMatches cx fn prog nodeOf val st0 node.evs store act ctl = true) :
    ControlStays nodeOf fn node ctl := by
  have h0 := h
  unfold controlMatches at h
  generalize nodeReleases cx st0 node.evs = r at h
  obtain ⟨rels, ends⟩ := r
  simp only [hnd, Option.map_some, Option.getD_some] at h
  cases ctl
  case input dest n =>
    obtain ⟨_, _, _, _, k, at_, _⟩ := controlMatches_input h0
    exact ⟨k, at_⟩
  case close handle dest n =>
    obtain ⟨_, _, _, _, _, k, at_, _⟩ := controlMatches_close h0
    exact ⟨k, at_⟩
  case host name args waits dest writes n =>
    obtain ⟨⟨k, at_, _⟩, _⟩ := controlMatches_host h0
    exact ⟨k, at_⟩
  case endExecution => trivial
  case tail entry args rel => exact (controlMatches_tail h0).2.1
  case goto n =>
    show ∃ k, nodeOf n = some (fn, k)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, _, h2⟩ := h
    rcases hn : nodeOf n with _ | ⟨f', k⟩
    · simp [hn] at h2
    · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨k, by simp [h2.1]⟩
  case scopeExit es rs n =>
    show ∃ k, nodeOf n = some (fn, k)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h3⟩ := h
    rcases hn : nodeOf n with _ | ⟨f', k⟩
    · simp [hn] at h3
    · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨k, by simp [h3.1]⟩
  case call entry args dest resume =>
    show (nodeOf entry).isSome = true ∧ ∃ k, nodeOf resume = some (fn, k)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case call f a w d tail =>
        cases tail
        · simp only [hl, Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨⟨⟨he, _⟩, _⟩, h3⟩ := h2
          refine ⟨by simp [he], ?_⟩
          rcases hn : nodeOf resume with _ | ⟨f', k⟩
          · simp [hn] at h3
          · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
            exact ⟨k, by simp [h3.1]⟩
        · simp [hl] at h2
      case update p f a w =>
        simp only [hl, Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨⟨⟨he, _⟩, h3⟩, _⟩ := h2
        refine ⟨by simp [he], ?_⟩
        rcases hn : nodeOf resume with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact ⟨k, by simp [h3.1]⟩
      all_goals simp [hl] at h2
  case ret r => trivial
  case create kind w v dest n =>
    show ∃ k, nodeOf n = some (fn, k)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case share x src t =>
        simp only [hl, Bool.and_eq_true] at h2
        obtain ⟨_, h3⟩ := h2
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact ⟨k, by simp [h3.1]⟩
      all_goals simp [hl] at h2
  case start entry args dest n _ =>
    show ∃ k, nodeOf n = some (fn, k)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case start f a d =>
        simp only [hl, Bool.and_eq_true] at h2
        obtain ⟨_, h3⟩ := h2
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact ⟨k, by simp [h3.1]⟩
      all_goals simp [hl] at h2
  case join n =>
    show ∃ k, nodeOf n = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case join =>
        simp only [hl] at h2
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h2
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h2
          exact ⟨k, by simp [h2.1], h2.2⟩
      all_goals simp [hl] at h2
  case joinOne dest n =>
    show ∃ k, nodeOf n = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case joinOne x =>
        simp only [hl, Bool.and_eq_true] at h2
        obtain ⟨_, h3⟩ := h2
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact ⟨k, by simp [h3.1], h3.2⟩
      all_goals simp [hl] at h2
  case share o dest n =>
    show ∃ k, nodeOf n = some (fn, k)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case handle x hp =>
        simp only [hl, Bool.and_eq_true] at h2
        obtain ⟨_, h3⟩ := h2
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact ⟨k, by simp [h3.1]⟩
      all_goals simp [hl] at h2
  case atomicBegin o hd n =>
    show (∃ k, nodeOf n = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true) ∧
      ∃ x h gd, node.evs.getLast? = some (Ev.atomicBegin x h gd)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case atomicBegin x hp gd =>
        simp only [hl, Bool.and_eq_true] at h2
        obtain ⟨_, h3⟩ := h2
        refine ⟨?_, x, hp, gd, rfl⟩
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h3
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h3
          exact ⟨k, by simp [h3.1], h3.2⟩
      all_goals simp [hl] at h2
  case atomicEnd n =>
    show ∃ k, nodeOf n = some (fn, k)
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    cases hl : node.evs.getLast? with
    | none => simp [hl] at h2
    | some e =>
      cases e
      case atomicEnd x =>
        simp only [hl] at h2
        rcases hn : nodeOf n with _ | ⟨f', k⟩
        · simp [hn] at h2
        · simp only [hn, Bool.and_eq_true, beq_iff_eq] at h2
          exact ⟨k, by simp [h2.1]⟩
      all_goals simp [hl] at h2
  all_goals simp at h

/-- A start `controlMatches` admits ends a node whose last event starts the
function whose entry it goes to, with the destination the event's binding of
the frame's activation. -/
theorem controlMatches_start {cx : Ctx Ty} {fn : Nat} {val : Valuation} {st0 : AState Ty}
    {evs : List (Ev Ty)} {store : Store} {act : ActId} {entry n : P} {args : List (String × Held)}
    {dest : Option Place} {walk : Option (Owned → List ObjId)}
    (h : controlMatches cx fn prog nodeOf val st0 evs store act (.start entry args dest n walk) = true) :
    ∃ f eargs d, evs.getLast? = some (.start f eargs d) ∧ nodeOf entry = some (f, 0) ∧
      dest = d.map (Place.binding act) := by
  unfold controlMatches at h
  generalize nodeReleases cx st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h2⟩ := h
  cases hl : evs.getLast? with
  | none => simp [hl] at h2
  | some e =>
    cases e
    case start f eargs d =>
      simp only [hl, Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨⟨he, _⟩, hd⟩, _⟩ := h2
      exact ⟨f, eargs, d, rfl, he, hd⟩
    all_goals simp [hl] at h2

theorem controlMatches_join {cx : Ctx Ty} {fn : Nat} {val : Valuation} {st0 : AState Ty}
    {evs : List (Ev Ty)} {store : Store} {act : ActId} {n : P}
    (h : controlMatches cx fn prog nodeOf val st0 evs store act (.join n) = true) :
    evs.getLast? = some .join := by
  unfold controlMatches at h
  generalize nodeReleases cx st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h2⟩ := h
  cases hl : evs.getLast? with
  | none => simp [hl] at h2
  | some e =>
    cases e
    case join => rfl
    all_goals simp [hl] at h2

theorem controlMatches_joinOne {cx : Ctx Ty} {fn : Nat} {val : Valuation} {st0 : AState Ty}
    {evs : List (Ev Ty)} {store : Store} {act : ActId} {dest : Place} {n : P}
    (h : controlMatches cx fn prog nodeOf val st0 evs store act (.joinOne dest n) = true) :
    ∃ x, evs.getLast? = some (.joinOne x) ∧ dest = Place.binding act x := by
  unfold controlMatches at h
  generalize nodeReleases cx st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h2⟩ := h
  cases hl : evs.getLast? with
  | none => simp [hl] at h2
  | some e =>
    cases e
    case joinOne x =>
      simp only [hl, Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨x, rfl, h2.1⟩
    all_goals simp [hl] at h2

/-- A start's event that binds `name` starts a function whose result type is
the type `name` is declared with, own-mode [WAIT-3]. -/
theorem start_typed {fn f : Nat} {b : Body Ty} {eargs : List (Leaf Ty)} {name : String}
    (hty : evTyped tc prog fn b (.start f eargs (some name)) = true) :
    ∃ cb t, prog[f]? = some cb ∧ cb.results = [t] ∧ b.decl? name = some (t, .own) := by
  simp only [evTyped] at hty
  cases hcb : prog[f]? with
  | none => simp [hcb] at hty
  | some cb =>
    simp only [hcb, Bool.and_eq_true] at hty
    obtain ⟨_, h3⟩ := hty
    match hr : cb.results with
    | [] => simp [hr] at h3
    | _ :: _ :: _ => simp [hr] at h3
    | [r] =>
      simp only [hr] at h3
      cases hd : b.decl? name with
      | none => simp [hd] at h3
      | some p =>
        obtain ⟨t, mode⟩ := p
        cases mode
        · simp only [hd, beq_iff_eq] at h3
          exact ⟨cb, r, rfl, hr, by rw [h3]⟩
        · simp [hd] at h3

omit [DecidableEq Ty] in
theorem lastFn_single {f : Frame P} {fn j : Nat} (h : nodeOf f.point = some (fn, j)) :
    lastFn nodeOf [f] = some fn := by
  simp [lastFn, NodeMap.functionAt, h]

/-- What a step leaves gives that a returned value fits the function's
result type (`retFits`). -/
theorem retFits_of_leaves {cx : Ctx Ty} {val : Valuation} {st : Store} {act : ActId}
    {before : Nat → Option Store} {st0 : AState Ty} {node : Node Ty} {store : Store}
    {evs : List RowEvent} {ctl : Control P}
    (h : stepLeaves cx prog val st act before st0 node store evs ctl = true) : retFits cx ctl = true := by
  exact (stepLeaves_parts h).retFits

/-! ## The strands each step leaves -/

section
variable {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {accs : List Access} {eff e : List Effect}

/-- A strand replaced by one that a property holds of. -/
theorem pick {M : Machine P} {X : Strand P} {xs : List (Strand P)} {Q : Strand P → Prop}
    (hM : M.strands = xs) (hX : Q X) : ∃ st', (M.setStrand X).strands = setL xs st' ∧ Q st' :=
  ⟨X, by rw [setStrand_strands, hM], hX⟩

theorem goto_strands {n : P} (h : applyControl env m1 st f callers (.goto n) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with frames := { f with point := n } :: callers } := by
  simp only [applyControl] at h
  cases h
  rfl

theorem scopeExit_strands {es : List String} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (h : applyControl env m1 st f callers (.scopeExit es rs n) accs eff = .next m₂ e) :
    ∃ ps, m₂.strands = setL m1.strands { st with frames := { f with point := n } :: callers, pending := ps } := by
  simp only [applyControl] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, by first | rfl | (simp only [setStrand_strands, Machine.emit_strands] <;> rfl)⟩)

theorem call_strands {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (h : applyControl env m1 st f callers (.call entry args dests resume) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with frames :=
      { point := entry, act := (f.origin, (m1.counts f.origin).acts), dests := dests, origin := f.origin } ::
        { f with point := resume } :: callers } := by
  simp only [applyControl] at h
  cases h
  (rw [setStrand_strands, setCounts_strands, Machine.emit_strands]) <;> rfl

/-- A self-tail transfer puts a frame at the function's entry in place of the
running one, with its saved destinations, and owes the releases it carries
and then the end of the activation it replaces [FN-10]. -/
theorem tail_strands {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (h : applyControl env m1 st f callers (.tail entry args rel) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with
      frames :=
        { point := entry, act := (f.origin, (m1.counts f.origin).acts), dests := f.dests,
          origin := f.origin } :: callers,
      pending := st.pending ++ (rel.map fun x => (st.reached x.1, x.2)).map
        (fun x => Pending.release x.1 x.2) ++ [Pending.drop f.act] } := by
  simp only [applyControl] at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  (rw [setStrand_strands, setCounts_strands, Machine.emit_strands]) <;> rfl

/-- Its store is the row's, with the function's parameters bound in the new
activation. -/
theorem tail_store {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (h : applyControl env m1 st f callers (.tail entry args rel) accs eff = .next m₂ e) :
    m₂.store = bindArgs m1.store (f.origin, (m1.counts f.origin).acts) args := by
  simp only [applyControl] at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  show (Machine.emit _ _ _).store = _
  rw [Machine.emit_store]

/-- The transfer runs only where the activation it replaces has joined the
contexts it started [WAIT-3]. -/
theorem tail_joined {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (h : applyControl env m1 st f callers (.tail entry args rel) accs eff = .next m₂ e) :
    f.children = [] := by
  simp only [applyControl] at h
  split at h
  · cases h
  · rename_i none
    simpa using none

/-- Return after writing the caller's destinations. A retry filters
only completed private members, never a context. -/
inductive Resumes (xs : List (Strand P)) (st : Strand P) : List (Strand P) → Prop where
  | ordinary : Resumes xs st (setL xs st)
  | success (a : GuardAttempt P) (active : st.attempt = some a) :
      Resumes xs st (setL xs { st with attempt := none, readOnly := a.header.readOnly })
  | retry (a : GuardAttempt P) (active : st.attempt = some a)
      (acts : st.frames.map Frame.act = a.frames.map Frame.act)
      (origins : st.frames.map Frame.origin = a.frames.map Frame.origin)
      (privateOnly : ∀ t ∈ xs, a.child t.id = true → t.member = true)
      (states : Option (List (Option Held))) (turn : Option Nat)
      (held : st.holding = a.header.held a.target) (outside : a.child st.id = false) :
      Resumes xs st (setL (xs.filter fun t => !a.child t.id) { st with
        attempt := none
        frames := a.frames
        mode := .atomic a.target a.header [] a.entry
        holding := []
        readOnly := false
        waitStates := states
        waitTurn := turn
        windows := a.survivingWindows st.windows })

/-- Resuming cannot add another strand, issue a pending delivery or
enter a host call. Only retry changes the mode. -/
theorem Resumes.update {xs ys : List (Strand P)} {st : Strand P} (h : Resumes xs st ys) :
    ∃ (zs : List (Strand P)) (t : Strand P), ys = setL zs t ∧ (∀ z ∈ zs, z ∈ xs) ∧
      t.id = st.id ∧ t.pending = st.pending ∧
      (t.mode = st.mode ∨ ∃ a : GuardAttempt P, st.attempt = some a ∧
        t.mode = .atomic a.target a.header [] a.entry) := by
  cases h with
  | ordinary => exact ⟨xs, _, rfl, fun _ hz => hz, rfl, rfl, .inl rfl⟩
  | success a active => exact ⟨xs, _, rfl, fun _ hz => hz, rfl, rfl, .inl rfl⟩
  | retry a active _ _ _ _ _ _ _ =>
    exact ⟨_, _, rfl, fun _ hz => (List.mem_filter.mp hz).1, rfl, rfl, .inr ⟨a, active, rfl⟩⟩

theorem resume_strandList {order : List StrandId} {ds : List Place}
    (h : resumeCaller order eff m1 st ds = .next m₂ e) :
    Resumes m1.strands st m₂.strands := by
  unfold resumeCaller at h
  split at h
  · rename_i a active
    split at h
    · rename_i test
      have pair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).2
      obtain ⟨acts, origins⟩ := Bool.and_eq_true_iff.mp pair
      split at h <;> try contradiction
      rename_i held
      unfold finishGuard at h
      split at h
      · cases h
      · rename_i answer reads evaluated
        let u := ({ m1 with store := m1.store.setRoot a.result none } : Machine P).emit st.id
          (a.resultEvents reads)
        have same : u.strands = m1.strands := Machine.emit_strands _ _ _
        simp only [settleGuard] at h
        split at h
        · cases h
          rw [setStrand_strands, Machine.emit_strands, Machine.emit_strands]
          exact .success a active
        · by_cases ready : a.canRetire u st.id = true
          · rw [ite_eq_left ready] at h
            cases h
            rw [setStrand_strands]
            have filtered : (a.retire u).strands = m1.strands.filter (fun t => !a.child t.id) :=
              congrArg (List.filter (fun t : Strand P => !a.child t.id)) same
            rw [filtered]
            have outside : a.child st.id = false := by
              cases hit : a.child st.id with
              | false => rfl
              | true => simp [GuardAttempt.canRetire, hit] at ready
            refine .retry a active (beq_iff_eq.mp acts) (beq_iff_eq.mp origins) ?_ _ _
              (beq_iff_eq.mp held) outside
            intro t ht child
            cases mem : t.member with
            | true => rfl
            | false =>
              have bad : u.strands.any a.usesPrivate = true :=
                List.any_eq_true.mpr ⟨t, same.symm ▸ ht, by simp [GuardAttempt.usesPrivate, child, mem]⟩
              simp [GuardAttempt.canRetire, bad] at ready
          · rw [ite_eq_right ready] at h
            cases h
    · cases h
      exact .ordinary
  · cases h
    exact .ordinary

/-- A return keeps the strands, finishes the strand, queues the release of
its unreceived result, or resumes the caller below. A result the finished
strand holds is the first value returned. -/
theorem ret_strands {r : List Owned}
    (h : applyControl env m1 st f callers (.ret r) accs eff = .next m₂ e) :
    m₂.strands = m1.strands ∨
      (callers = [] ∧ ∃ res : Option Held, (∀ hv, res = some hv → ∃ v, hv = .owned v ∧ r.head? = some v) ∧
        m₂.strands = setL m1.strands { st with completed := true, frames := [], result := res }) ∨
      (callers = [] ∧ st.resultTo = none ∧ ∃ walk, m₂.strands = setL m1.strands { st with
        frames := []
        resultRelease := none
        pending := [.release (discardedResultPlace f.act) walk, .drop f.act] }) ∨
      ∃ g rest, callers = g :: rest ∧ Resumes m1.strands { st with frames := g :: rest } m₂.strands := by
  cases callers with
  | nil =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; left; simp only [Machine.emit_strands]; done)
      | (rename_i hw; have same := lifecycleWrite_strands hw; cases h
         exact .inr (.inr (.inl ⟨rfl, by assumption, _, by rw [setStrand_strands, same]⟩)))
      | (cases h
         rw [setStrand_strands, Machine.lastReturn_strands]
         refine .inr (.inl ⟨rfl, _, ?_, rfl⟩)
         intro hv hx
         first
           | (cases hx; done)
           | (cases hh : r.head? with
               | none => rw [hh] at hx; cases hx
               | some v => rw [hh] at hx; cases hx; exact ⟨v, rfl, rfl⟩))
  | cons g rest =>
    obtain ⟨y, wrote, resume, _⟩ := applyControl_ret_cons h
    have ret := resume_strandList resume
    rw [writePairs_strands wrote] at ret
    simp only [Machine.dropActivation, Machine.dropActivations, Machine.emit_strands] at ret
    exact .inr (.inr (.inr ⟨g, rest, rfl, ret⟩))

theorem ctlCreate_strands {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place} {n : P}
    (h : applyControl env m1 st f callers (.create kind walk value dest n) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with frames := { f with point := n } :: callers } := by
  simp only [applyControl] at h
  split at h
  · cases h
    (rw [setStrand_strands, setCounts_strands, create_strands (by assumption)]) <;> rfl
  · cases h

theorem start_strands_saved {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)}
    (h : applyControl env m1 st f callers (.start entry args dest n walk) accs eff = .next m₂ e) :
    ∃ S : Strand P, S.member = false ∧ S.attempt = none ∧
      m₂.strands = setL (m1.strands ++ [S])
        { st with frames := { f with point := n, children := f.children ++ [S.id] } :: callers } ∧
      S.id = f.origin ++ [(m1.counts f.origin).started] ∧
      S.frames = [{ point := entry, act := (S.id, 0), origin := S.id }] ∧ S.resultTo = dest ∧
      S.mode = .run ∧ S.completed = false ∧ S.result = none ∧ S.redirect = [] ∧ S.within = [] ∧
      S.holding = [] := by
  simp only [applyControl] at h
  cases h
  refine ⟨{ id := f.origin ++ [(m1.counts f.origin).started],
            frames := [{ point := entry, act := (f.origin ++ [(m1.counts f.origin).started], 0),
                         origin := f.origin ++ [(m1.counts f.origin).started] }],
            resultTo := dest, resultRelease := walk }, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  (rw [setStrand_strands, Machine.emit_strands, setCounts_strands]) <;> rfl

theorem start_strands {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)}
    (h : applyControl env m1 st f callers (.start entry args dest n walk) accs eff = .next m₂ e) :
    ∃ S : Strand P, m₂.strands = setL (m1.strands ++ [S])
        { st with frames := { f with point := n, children := f.children ++ [S.id] } :: callers } ∧
      S.id = f.origin ++ [(m1.counts f.origin).started] ∧
      S.frames = [{ point := entry, act := (S.id, 0), origin := S.id }] ∧ S.resultTo = dest ∧
      S.mode = .run ∧ S.completed = false ∧ S.result = none ∧ S.redirect = [] ∧ S.within = [] ∧
      S.holding = [] := by
  obtain ⟨z, _, _, restEq⟩ := start_strands_saved h
  exact ⟨z, restEq⟩

theorem ctlShare_strands {o : ObjId} {dest : Place} {n : P}
    (h : applyControl env m1 st f callers (.share o dest n) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with frames := { f with point := n } :: callers } := by
  simp only [applyControl] at h
  split at h
  · cases h
    (rw [setStrand_strands, OwnStep.share_strands (by assumption)]) <;> rfl
  · cases h

/-- A close goes on at its successor, owing what the end of the handle
owes [EXEC-2]. -/
theorem ctlClose_strands {handle dest : Place} {n : P}
    (h : applyControl env m1 st f callers (.close handle dest n) accs eff = .next m₂ e) :
    ∃ m' pend, Kernel.close m1 st.id st.writes (st.reached handle) (st.reached dest) = .ok (m', pend) ∧
      m₂.store = m'.store ∧
      m₂.strands = setL m1.strands
        { st with frames := { f with point := n } :: callers, pending := pend ++ st.pending } := by
  simp only [applyControl] at h
  split at h
  · rename_i m' pend closed
    cases h
    refine ⟨m', pend, closed, rfl, ?_⟩
    (rw [setStrand_strands, OwnStep.close_strands closed]) <;> rfl
  · cases h

/-- An atomic statement's begin leaves its strand waiting at the begin's node
in mode `atomic`; it begins only where the strand holds no object. -/
theorem ctlAtomicBegin_strands {o : ObjId} {hd : Atomic} {n : P}
    (h : applyControl env m1 st f callers (.atomicBegin o hd n) accs eff = .next m₂ e) :
    st.holding = [] ∧ m₂.strands = setL m1.strands { st with mode := .atomic o hd [] n } := by
  simp only [applyControl] at h
  have hh : st.holding = [] := by
    cases hh : st.holding with
    | nil => rfl
    | cons y ys => simp [Strand.reach, hh] at h
  refine ⟨hh, ?_⟩
  split at h
  · cases h
  · split at h
    · cases h
      rw [setStrand_strands, OwnStep.begins_strands (by assumption)]
    · cases h

/-- An atomic statement's end leaves its strand holding no object, at the
end's successor. -/
theorem ctlAtomicEnd_strands {n : P}
    (h : applyControl env m1 st f callers (.atomicEnd n) accs eff = .next m₂ e) :
    ∃ ps, m₂.strands = setL m1.strands
      { st with holding := [], readOnly := false, frames := { f with point := n } :: callers, pending := ps } := by
  simp only [applyControl] at h
  split at h
  · cases h
    exact ⟨_, by rw [setStrand_strands, OwnStep.complete_strands _ (by assumption)]⟩
  · cases h

theorem ctlInput_strands {dest : Place} {n : P}
    (h : applyControl env m1 st f callers (.input dest n) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with frames := { f with point := n } :: callers } := by
  simp only [applyControl] at h
  split at h
  · rename_i hw
    cases h
    (rw [setStrand_strands, setCounts_strands, lifecycleWrite_strands hw]) <;> rfl
  · cases h

/-- A host call goes on at its next point: in the mode it was in where the
call completes in its own step, and waiting for the host's outcome where it
waits [WAIT-2, HOST-2]. -/
theorem ctlHost_strands {name : String} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {n : P}
    (h : applyControl env m1 st f callers (.host name args waits dest writes n) accs eff = .next m₂ e) :
    ∃ mode, m₂.strands = setL m1.strands { st with frames := { f with point := n } :: callers, mode } ∧
      ((waits = false ∧ mode = st.mode) ∨ (waits = true ∧ mode = .host (m1.counts f.origin).hostCalls dest writes n none)) := by
  simp only [applyControl] at h
  cases waits with
  | true =>
    simp only [↓reduceIte] at h
    split at h
    · cases h
    · cases h
      exact ⟨_, by (rw [setStrand_strands, Machine.emit_strands, setCounts_strands]) <;> rfl, .inr ⟨rfl, rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hw
      split at h
      · rename_i hw'
        cases h
        refine ⟨st.mode, ?_, .inl ⟨rfl, rfl⟩⟩
        (rw [setStrand_strands, lifecycleWrite_strands hw', writePairs_strands hw, Machine.emit_strands,
          setCounts_strands]) <;> rfl
      · cases h

theorem ctlEnd_strands {name : String} {args : List Owned} {status : Held} {dest : Option Place}
    (h : applyControl env m1 st f callers (.endExecution name args status dest) accs eff = .next m₂ e) :
    m₂.strands = m1.strands := by
  simp only [applyControl] at h
  split at h
  · cases h
  · cases h
    simp only [Machine.emit_strands, setCounts_strands]

theorem join_strands {n : P} (h : applyControl env m1 st f callers (.join n) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands
      { st with mode := .joining f.children [] n, frames := { f with children := [] } :: callers } := by
  simp only [applyControl] at h
  cases h
  rfl

theorem joinOne_strands {dest : Place} {n : P}
    (h : applyControl env m1 st f callers (.joinOne dest n) accs eff = .next m₂ e) :
    ∃ i y, i ∈ f.children ∧ strandAt m1.strands i = some y ∧ y.resultTo = some dest ∧
      m₂.strands = setL m1.strands
        { st with mode := .joining [i] [] n, frames := { f with children := f.children.filter (· != i) } :: callers } := by
  simp only [applyControl] at h
  split at h
  · rename_i i hi
    cases h
    have hm := List.mem_of_find?_eq_some hi
    have hp := List.find?_some hi
    cases hy : strandAt m1.strands i with
    | none =>
      have hy' : m1.strand? i = none := hy
      simp [hy'] at hp
    | some y =>
      have hy' : m1.strand? i = some y := hy
      simp only [hy', beq_iff_eq] at hp
      exact ⟨i, y, hm, hy, hp, rfl⟩
  · cases h

end

theorem reduceCell_strands {m m' : Machine P} {s : StrandId} {r : StrandReach} {acts : List ActId}
    {c : CellPart} (h : reduceCell m s r acts c = .ok m') : m'.strands = m.strands := by
  simp only [reduceCell] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact (lifecycleWrite_strands h).trans (Machine.emit_strands _ _ _)
    | (cases h; exact Machine.emit_strands _ _ _)

theorem reduceCells_strands {s : StrandId} {r : StrandReach} {acts : List ActId} (cs : List Cell) (i : Nat)
    (m₁ m₂ : Machine P) (h : reduceCells m₁ s r acts i cs = .ok m₂) : m₂.strands = m₁.strands :=
  reduceCells_keeps (R := fun n => n.strands = m₁.strands) h (fun _ _ => Machine.emit_strands _ _ _)
    (fun _ _ _ _ g first => (reduceCell_strands first).trans g)

theorem joinResults_strands {s : StrandId} {r : StrandReach} :
    ∀ (ids : List StrandId) (m₁ m₂ : Machine P), joinResults m₁ s r ids = .ok m₂ → m₂.strands = m₁.strands
  | [], _, _, h => by simp only [joinResults] at h; cases h; rfl
  | i :: ids, m₁, m₂, h => by
    simp only [joinResults] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact joinResults_strands ids _ _ h
      | (rename_i m₃ h₃; exact (joinResults_strands ids _ _ h).trans (lifecycleWrite_strands h₃))

/-- The joining step of a strand waiting at a join replaces it by one that
runs rows at the join's next point. -/
theorem joining_strands_saved {C : Type} [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {ids : List StrandId} {next : P} {g : Frame P}
    {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ st'.member = st.member ∧ st'.attempt = st.attempt ∧
      (st'.id = st.id ∧ st'.resultTo = st.resultTo ∧
      st'.redirect = st.redirect ∧ st'.within = st.within ∧ st'.holding = st.holding ∧
      st'.completed = false ∧ st'.result = st.result ∧ st'.mode = .run ∧
      st'.frames = { g with point := next } :: rest) := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    split at h
    · rename_i m₄ h₄
      cases h
      exact pick (by simp only [Machine.dropActivations, Machine.emit_strands, joinResults_strands _ _ _ h₄,
        reduceCells_strands _ _ _ _ h₃]) (by unfold Strand.goto; simp [hfr])
    · cases h
  · cases h

theorem joining_strands {C : Type} [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {ids : List StrandId} {next : P} {g : Frame P}
    {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ (st'.id = st.id ∧ st'.resultTo = st.resultTo ∧
      st'.redirect = st.redirect ∧ st'.within = st.within ∧ st'.holding = st.holding ∧
      st'.completed = false ∧ st'.result = st.result ∧ st'.mode = .run ∧
      st'.frames = { g with point := next } :: rest) := by
  obtain ⟨z, set, _, _, restEq⟩ := joining_strands_saved hend hs hc hx hp hm hfr h
  exact ⟨z, set, restEq⟩

/-- A step of a strand waiting at an atomic statement reads a word of its
guard, waits to try again, reserves the states for a guard call or takes
effect. In both running cases it holds the states at the next point. -/
theorem atomic_record_saved {C : Type} [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ st'.member = st.member ∧
      (st'.attempt = st.attempt ∨ ∀ a, st'.attempt = some a → a.frames = st.frames ∧ a.entry = next) ∧
      (st'.id = st.id ∧ st'.resultTo = st.resultTo ∧
      st'.redirect = st.redirect ∧ st'.within = st.within ∧ st'.completed = false ∧
      st'.result = st.result ∧ st'.pending = [] ∧
      ((st'.holding = st.holding ∧ st'.frames = st.frames ∧ ∃ seen', st'.mode = .atomic o hd seen' next) ∨
        (st'.holding = hd.held o ∧ st'.mode = .run ∧ st'.frames = { g with point := next } :: rest))) := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  simp only [atomicStep] at h
  split at h
  · split at h
    · cases h
      exact pick (Machine.emit_strands _ _ _) ⟨rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, _, rfl⟩⟩
    · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · simp only [hfr] at h
          cases h
          refine pick rfl ⟨rfl, .inr ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
          intro a eq
          obtain rfl := Option.some.inj eq
          exact ⟨hfr.symm, rfl⟩
      · split at h
        · cases h
        · cases h
          refine pick (Machine.emit_strands _ _ _) ⟨?_, .inl ?_, ?_⟩
          all_goals simp [Strand.goto, hfr]
        · split at h
          · cases h
            exact pick rfl ⟨rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, _, rfl⟩⟩
          · cases h

theorem atomic_record {C : Type} [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ (st'.id = st.id ∧ st'.resultTo = st.resultTo ∧
      st'.redirect = st.redirect ∧ st'.within = st.within ∧ st'.completed = false ∧
      st'.result = st.result ∧ st'.pending = [] ∧
      ((st'.holding = st.holding ∧ st'.frames = st.frames ∧ ∃ seen', st'.mode = .atomic o hd seen' next) ∨
        (st'.holding = hd.held o ∧ st'.mode = .run ∧ st'.frames = { g with point := next } :: rest))) := by
  obtain ⟨z, set, _, _, restEq⟩ := atomic_record_saved hend hs hc hx hp hm hfr h
  exact ⟨z, set, restEq⟩

theorem atomic_strands {C : Type} [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ (st'.id = st.id ∧ st'.resultTo = st.resultTo ∧
      st'.redirect = st.redirect ∧ st'.within = st.within ∧ st'.completed = false ∧
      st'.result = st.result ∧
      ((st'.holding = st.holding ∧ st'.frames = st.frames ∧ ∃ seen', st'.mode = .atomic o hd seen' next) ∨
        (st'.holding = hd.held o ∧ st'.mode = .run ∧ st'.frames = { g with point := next } :: rest))) :=
  let ⟨st', set, id, to, red, within, going, result, _, kind⟩ :=
    atomic_record hend hs hc hx hp hm hfr h
  ⟨st', set, id, to, red, within, going, result, kind⟩

/-- The resume of a strand whose host call has its outcome: it runs rows at
the point the call goes on at. -/
theorem resume_strands {C : Type} [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {k : Nat} {dest : Place} {writes : List Place} {next : P}
    {produced : Option Held} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .host k dest writes next produced)
    (h : stepStrand c env m s = .next m₂ e) :
    m₂.strands = setL m.strands
      (Strand.goto { { st with steps := st.steps + 1 } with mode := .run } next) := by
  cases st
  dsimp only at hc hp hm
  subst hc hp hm
  simp only [stepStrand, hend, hs, hx, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · rename_i hw
      cases h
      (rw [setStrand_strands, lifecycleWrite_strands hw, Machine.emit_strands]) <;> rfl
    · cases h

/-- The same step where the waiting strand's running frame stands at the point
the call goes on at, as it does in every machine a realized run reaches. -/
theorem resumed_strands {C : Type} [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {k : Nat} {dest : Place} {writes : List Place} {g : Frame P}
    {rest : List (Frame P)} {produced : Option Held} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hfr : st.frames = g :: rest) (hm : st.mode = .host k dest writes g.point produced)
    (h : stepStrand c env m s = .next m₂ e) :
    m₂.strands = setL m.strands { st with steps := st.steps + 1, mode := .run } := by
  rw [resume_strands hend hs hc hx hp hm h]
  cases st
  dsimp only at hfr
  subst hfr
  rfl

/-- What the host's production of an outcome does: the strand waits for one,
and the machine after it is `produce`'s with the outcome recorded at the
strand [HOST-2]. -/
theorem stepAt_host {C : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    (h : stepAt c env m (.host s) = some m') :
    ∃ st k dest writes next n, m.ended = none ∧ m.strand? s = some st ∧ st.completed = false ∧
      st.mode = .host k dest writes next none ∧
      produce m s st.writes k (env.inputs.hostOutcome st.origin k)
        ((writes.map st.reached).zip (env.inputs.hostWrites st.origin k)) = .ok n ∧
      m' = commit (n.setStrand
        { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) }) [.host] := by
  simp only [stepAt] at h
  split at h
  · rename_i may
    have live : m.ended = none := by
      cases he : m.ended with
      | none => rfl
      | some v => simp [Machine.hostMay, he] at may
    unfold produceStep at h
    cases hs : m.strand? s with
    | none => simp [hs] at h
    | some st =>
      simp only [hs] at h
      split at h
      · rename_i k dest writes next hm
        split at h
        · rename_i turn
          have hc : st.completed = false := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at turn
            exact turn.1
          split at h
          · rename_i n hn
            exact ⟨st, k, dest, writes, next, n, live, rfl, hc, hm, hn, (Option.some.inj h).symm⟩
          · cases h
        · cases h
      · cases h
  · cases h

theorem produce_strands {m n : Machine P} {s : StrandId} {holding : List ObjId} {k : Nat} {v : Held}
    {ws : List (Place × Held)} (h : produce m s holding k v ws = .ok n) : n.strands = m.strands := by
  unfold produce at h
  cases hw : writePairs (m.emit s [.hostProduce k v (ws.map Prod.snd)]) s holding ws with
  | error _ => simp [hw, Except.map] at h
  | ok n' =>
    simp only [hw, Except.map, Except.ok.injEq] at h
    subst h
    exact (writePairs_strands hw).trans (Machine.emit_strands _ _ _)

/-! ## Every step keeps the shape -/

omit [DecidableEq Ty] in
theorem StrandsShape.of_strands {m m' : Machine P} (h : m'.strands = m.strands)
    (hs : StrandsShape tc prog nodeOf m) : StrandsShape tc prog nodeOf m' := by
  unfold StrandsShape at *
  rw [h]
  exact hs

omit [DecidableEq Ty] in
/-- The host's production of an outcome keeps the shape: the strand that
waits still waits where it stood, with the outcome [HOST-2]. -/
theorem StrandsShape.produce {C : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P}
    {s : StrandId} (hsh : StrandsShape tc prog nodeOf m)
    (hstep : stepAt c env m (.host s) = some m') : StrandsShape tc prog nodeOf m' := by
  obtain ⟨st, k, dest, writes, next, n, _, hs, hc, hm, hn, rfl⟩ := stepAt_host hstep
  apply StrandsShape.of_strands (m := n.setStrand { st with
    mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) }) rfl
  have hst : strandAt m.strands st.id = some st := by
    rw [(strandAt_some (xs := m.strands) hs).2]
    exact hs
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have old := hsh.2.2 st hmem
  have hsh' : ShapeL tc prog nodeOf m.strands := hsh
  unfold StrandsShape
  rw [setStrand_strands, produce_strands hn]
  refine hsh'.step hst hmem rfl rfl rfl rfl rfl hc hc rfl rfl old.frames ?_ old.children
  rcases old.mode with mode | ⟨_, _, _, _, _, mode, _⟩ | ⟨_, _, _, _, _, _, _, mode, _⟩ |
    ⟨g, rest, _, _, _, _, hfr, mode⟩
  all_goals rw [hm] at mode
  · cases mode
  · cases mode
  · cases mode
  · cases mode
    exact .inr (.inr (.inr ⟨g, rest, _, _, _, _, hfr, rfl⟩))

theorem start_shape {Ty : Type} [DecidableEq Ty] {C : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over) :
    StrandsShape R.tc R.prog R.nodeOf (Machine.start R.code : Machine P) := by
  have hentry : R.nodeOf (Code.entry R.code) = some (0, 0) := hreal.2.2.2.2.2.2.2.2.2.1
  refine ⟨by simp [Machine.start, Machine.startAt], fun _ => rfl, ?_⟩
  intro x hx
  simp only [Machine.start, Machine.startAt, List.mem_singleton] at hx
  subst hx
  refine ⟨rfl, (fun _ h => by cases h), rfl, rfl, List.nodup_nil, ?_, (fun h => by cases h), .inl rfl, ?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    show (R.nodeOf.functionAt (Code.entry R.code)).isSome = true
    simp [NodeMap.functionAt, hentry]
  · intro g hg i hi
    simp only [List.mem_singleton] at hg
    subst hg
    simp at hi

omit [DecidableEq Ty] in
/-- Each point a matched control goes on at is a node of the same function. -/
theorem ControlStays.onward {fn : Nat} {node : Node Ty} {ctl : Control P} (h : ControlStays nodeOf fn node ctl) :
    ∀ n ∈ ctl.continuations, ∃ k, nodeOf n = some (fn, k) := by
  intro n mem
  cases ctl <;> simp only [Control.continuations, List.mem_singleton, List.not_mem_nil] at mem
  all_goals
    subst mem
    first
      | exact h
      | exact h.2
      | (obtain ⟨k, at_, _⟩ := h; exact ⟨k, at_⟩)
      | (obtain ⟨⟨k, at_, _⟩, _⟩ := h; exact ⟨k, at_⟩)
      | exact h.elim

/-- A row of a source node goes on at nodes of its function. A library row
has no node to go on from. -/
theorem row_onward {Ty : Type} [DecidableEq Ty] {C : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {evs : List RowEvent} {ctl : Control P} (hrun : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) (here : R.At m → on m := by realized_here) :
    ∀ n ∈ ctl.continuations, ∀ fn j, R.nodeOf f.point = some (fn, j) → ∃ k, R.nodeOf n = some (fn, k) := by
  intro n mem fn j point
  have hz := realizes_at_node hreal hrun point here
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨cx, st0, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, _, _, hnd, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  exact (controlMatches_stays (cx := ctxAt R.tc (R.pr fn) b j) hnd acts.2).onward n mem

/-- A row goes on in the function it is of, in a source body and in a library
body. -/
theorem row_stays {Ty : Type} [DecidableEq Ty] {C : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {evs : List RowEvent} {ctl : Control P} (hrun : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) (here : R.At m → on m := by realized_here) :
    ∀ n ∈ ctl.continuations, R.nodeOf.functionAt n = R.nodeOf.functionAt f.point := by
  intro n mem
  rcases running_cases hreal hrun here with ⟨fn, j, point, _⟩ | library
  · obtain ⟨k, next⟩ := row_onward hreal hrun res here n mem fn j point
    exact fst_eq next point
  · exact (library.stays _ _ _ res n mem).2

omit [DecidableEq Ty] in
theorem lastFn_present {f : Frame P} {fs : List (Frame P)} (atf : AtFunctions nodeOf (f :: fs)) :
    (lastFn nodeOf (f :: fs)).isSome = true := by
  induction fs generalizing f with
  | nil => exact atf f List.mem_cons_self
  | cons g gs ih =>
    rw [lastFn_cons_cons]
    exact ih fun x hx => atf x (List.mem_cons_of_mem _ hx)

omit [DecidableEq Ty] in
theorem ShapeL.keepContexts {xs : List (Strand P)} (shape : ShapeL tc prog nodeOf xs)
    (a : GuardAttempt P) (privateOnly : ∀ t ∈ xs, a.child t.id = true → t.member = true) :
    xs.filter (fun t => !a.child t.id) = xs := by
  apply List.filter_eq_self.mpr
  intro t ht
  cases hit : a.child t.id with
  | false => rfl
  | true => exact False.elim (Bool.false_ne_true ((shape.2.2 t ht).context.symm.trans (privateOnly t ht hit)))

omit [DecidableEq Ty] in
theorem ShapeL.returned {xs ys : List (Strand P)} {st : Strand P} {f g : Frame P}
    {rest : List (Frame P)} {steps : Nat} {ws : List (ActId × List WindowExtent)}
    (shape : ShapeL tc prog nodeOf xs) (found : strandAt xs st.id = some st) (mem : st ∈ xs)
    (running : st.mode = .run) (live : st.completed = false) (frames : st.frames = f :: g :: rest)
    (resume : Resumes xs { st with frames := g :: rest, steps, windows := ws } ys) :
    ShapeL tc prog nodeOf ys := by
  have old := shape.2.2 st mem
  have tail : AtFunctions nodeOf (g :: rest) :=
    fun p hp => old.frames p (by rw [frames]; exact List.mem_cons_of_mem _ hp)
  have kids : ∀ p ∈ g :: rest, ∀ i ∈ p.children, ChildOf tc prog nodeOf xs p i :=
    fun p hp => old.children p (by rw [frames]; exact List.mem_cons_of_mem _ hp)
  have last : lastFn nodeOf (g :: rest) = lastFn nodeOf st.frames := by rw [frames, lastFn_cons_cons]
  cases resume with
  | ordinary => exact shape.step found mem rfl rfl rfl rfl rfl live live rfl last tail (.inl running) kids
  | success a active =>
    exact shape.step found mem rfl rfl rfl rfl rfl live live rfl last tail (.inl running) kids
      rfl (fun _ eq => by cases eq)
  | retry a active _ _ privateOnly states turn _ _ =>
    rw [shape.keepContexts a privateOnly]
    have saved := old.saved a active (by rw [← last]; exact lastFn_present tail)
    obtain ⟨p, ps, stack, wait⟩ := saved.wait
    exact shape.stepHold found mem rfl rfl rfl rfl List.nodup_nil live live rfl saved.last saved.frames
      (.inr (.inr (.inl ⟨p, ps, a.target, a.header, [], a.entry, stack, rfl, rfl, wait⟩)))
      saved.children rfl (fun _ eq => by cases eq)

/-- A step of any strand from a machine a realized run reaches keeps the
shape. -/
theorem step_shape {Ty : Type} [DecidableEq Ty] {C : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    {m m' : Machine P} {s : StrandId} (hrm : R.At m)
    (hsh : StrandsShape R.tc R.prog R.nodeOf m) (hstep : stepBy R.code R.env m s = some m')
    (here : R.At m → on m := by realized_here) :
    StrandsShape R.tc R.prog R.nodeOf m' := by
  obtain ⟨m₂, e, hss⟩ := stepBy_next hstep
  have hm' : m' = commit m₂ e := by
    unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep
  subst hm'
  apply StrandsShape.of_strands (m := m₂) rfl
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hst : strandAt m.strands st.id = some st := by
    rw [(strandAt_some (xs := m.strands) hs).2]
    exact hs
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hshape := hsh.2.2 st hmem
  have hsh' : ShapeL R.tc R.prog R.nodeOf m.strands := hsh
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    have kids : ∀ g ∈ st.frames, ∀ i ∈ g.children, ChildOf R.tc R.prog R.nodeOf m.strands g i :=
      hshape.children
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        unfold StrandsShape
        rw [setStrand_strands, release_strands hr]
        exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl rfl hshape.frames hshape.mode kids
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        unfold StrandsShape
        rw [setStrand_strands, endOfLife_strands hr]
        exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl rfl hshape.frames hshape.mode kids
    | drop act =>
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        unfold StrandsShape
        simp only [setStrand_strands, Machine.dropActivation, Machine.dropActivations,
          Machine.emit_strands]
        by_cases done : (st.frames.isEmpty && rest.isEmpty) = true
        · have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp done).1
          have mode : st.mode = .run := by
            rcases hshape.mode with h | ⟨_, _, _, _, hf, _⟩ | ⟨_, _, _, _, _, _, hf, _⟩ | ⟨_, _, _, _, _, _, hf, _⟩
            · exact h
            all_goals
              rw [empty] at hf
              cases hf
          refine hsh'.finish hst hmem rfl rfl rfl rfl rfl empty mode ?_
          intro _ _ _ fit
          refine ⟨?_, fit.2⟩
          change (st.completed || (st.frames.isEmpty && rest.isEmpty)) = false → _
          rw [done, Bool.or_true]
          simp
        · have incomplete : (st.completed || (st.frames.isEmpty && rest.isEmpty)) = false := by
            rw [hcomp, Bool.false_or]
            exact Bool.eq_false_iff.mpr done
          exact hsh'.step hst hmem rfl rfl rfl rfl rfl incomplete hcomp rfl rfl
            hshape.frames hshape.mode kids
  | nil =>
    rcases hshape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ |
        ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have hrun : R.Running m s st f := ⟨⟨hrm, hrm.busy_row hex, hrm.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have hjn := joins_at hreal hrun
          have atf : AtFunctions R.nodeOf (f :: callers) := by rw [← hfr]; exact hshape.frames
          have kf : ∀ i ∈ f.children, ChildOf R.tc R.prog R.nodeOf m.strands f i :=
            hshape.children f (by rw [hfr]; exact List.mem_cons_self)
          have kc : ∀ g ∈ callers, ∀ i ∈ g.children, ChildOf R.tc R.prog R.nodeOf m.strands g i :=
            fun g hg => hshape.children g (by rw [hfr]; exact List.mem_cons_of_mem _ hg)
          rw [hex] at hjn
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, pendingWindows, hM1s, hM1c, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
                ctl accs eff = .next m₂ e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl, hss⟩
          rcases running_cases hreal hrun with ⟨fn, j, hfn, hrz⟩ | library
          rotate_left
          · -- A library row goes on among the points of its own definition.
            have res : R.result m st f = .ok store evs ctl := hex
            have onward : ∀ n ∈ ctl.continuations,
                AtFunctions R.nodeOf ({ f with point := n } :: callers) ∧
                lastFn R.nodeOf ({ f with point := n } :: callers) = lastFn R.nodeOf st.frames ∧
                ∀ g ∈ { f with point := n } :: callers, ∀ i ∈ g.children,
                  ChildOf R.tc R.prog R.nodeOf m.strands g i := by
              intro n mem
              have same := (library.stays _ _ _ res n mem).2
              refine ⟨?_, ?_, ?_⟩
              · intro g hg
                rcases List.mem_cons.mp hg with rfl | hg
                · show (R.nodeOf.functionAt n).isSome = true
                  rw [same]
                  exact atf f List.mem_cons_self
                · exact atf g (List.mem_cons_of_mem _ hg)
              · rw [hfr]
                exact lastFn_head same
              · intro g hg i hi
                rcases List.mem_cons.mp hg with rfl | hg
                · exact (kf i hi).repoint { f with point := n } rfl fun _ _ at_ =>
                    nomatch library.absent.symm.trans at_
                · exact kc g hg i hi
            cases ctl with
            | goto n =>
              obtain ⟨a1, a2, a3⟩ := onward n (by simp [Control.continuations])
              have h2 := goto_strands hss
              unfold StrandsShape; rw [h2, hM1s]
              exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
            | scopeExit es rs n =>
              obtain ⟨a1, a2, a3⟩ := onward n (by simp [Control.continuations])
              obtain ⟨ps, h2⟩ := scopeExit_strands hss
              unfold StrandsShape; rw [h2, hM1s]
              exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
            | create kind w v dest n =>
              obtain ⟨a1, a2, a3⟩ := onward n (by simp [Control.continuations])
              have h2 := ctlCreate_strands hss
              unfold StrandsShape; rw [h2, hM1s]
              exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
            | close handle dest n =>
              obtain ⟨a1, a2, a3⟩ := onward n (by simp [Control.continuations])
              obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
              unfold StrandsShape; rw [h2, hM1s]
              exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
            | input dest n =>
              obtain ⟨a1, a2, a3⟩ := onward n (by simp [Control.continuations])
              have h2 := ctlInput_strands hss
              unfold StrandsShape; rw [h2, hM1s]
              exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
            | ret r =>
              rcases ret_strands hss with h2 | ⟨hcn, last, hres, h2⟩ | ⟨_, unbound, _, h2⟩ | ⟨g, rest, hcn, h2⟩
              · unfold StrandsShape; rw [h2, hM1s]; exact hsh'
              · subst hcn
                unfold StrandsShape; rw [h2, hM1s]
                refine hsh'.finish hst hmem rfl rfl rfl rfl rfl rfl hmode ?_
                intro _ t _ ht
                refine ⟨(fun h => by simp at h), ?_⟩
                intro hv hhv
                obtain ⟨fn', b', hl, hb', hbr⟩ := ht.1 hcomp
                rw [hfr] at hl
                have fits := (library.returns _ _ _ res fn' b' hl hb').2
                rw [hbr] at fits
                obtain ⟨v, rfl, hhd⟩ := hres hv hhv
                refine ⟨v, rfl, ?_⟩
                cases r with
                | nil => cases hhd
                | cons a as =>
                  have same : a = v := Option.some.inj hhd
                  rw [← same]
                  exact fits (a, t) (by simp)
              · unfold StrandsShape; rw [h2, hM1s]
                refine hsh'.finish hst hmem rfl rfl rfl rfl rfl rfl hmode ?_
                intro d _ bound _
                change st.resultTo = none at unbound
                rw [unbound] at bound
                cases bound
              · subst hcn
                rw [hM1s] at h2
                exact hsh'.returned hst hmem hmode hcomp hfr h2
            | _ => exact (Bool.false_ne_true (library.control res)).elim
          rw [hex] at hrz
          obtain ⟨cx, st0, node, hat, hacts, hleaves⟩ := stepRealizes_ok hrz
          obtain ⟨b, hb, _, hnd, rfl⟩ := nodeAt?_some hat
          unfold stepActs at hacts
          simp only [Bool.and_eq_true] at hacts
          have hcm := hacts.2
          have hct : callsTyped R.tc R.prog = true := hreal.2.2.2.1
          have stays := controlMatches_stays hnd hcm
          -- the running frame re-pointed at `n`, in its own function
          have here : ∀ (n : P) (k : Nat), R.nodeOf n = some (fn, k) →
              AtFunctions R.nodeOf ({ f with point := n } :: callers) ∧
              lastFn R.nodeOf ({ f with point := n } :: callers) = lastFn R.nodeOf st.frames ∧
              ∀ g ∈ { f with point := n } :: callers, ∀ i ∈ g.children,
                ChildOf R.tc R.prog R.nodeOf m.strands g i := by
            intro n k hn
            refine ⟨?_, ?_, ?_⟩
            · intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · show (R.nodeOf.functionAt n).isSome = true
                simp [NodeMap.functionAt, hn]
              · exact atf g (List.mem_cons_of_mem _ hg)
            · rw [hfr]
              exact lastFn_head (fst_eq hn hfn)
            · intro g hg i hi
              rcases List.mem_cons.mp hg with rfl | hg
              · exact (kf i hi).repoint { f with point := n } rfl (same_fn hfn hn)
              · exact kc g hg i hi
          cases ctl with
          | goto n =>
            obtain ⟨k, hn⟩ := stays
            obtain ⟨a1, a2, a3⟩ := here n k hn
            have h2 := goto_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
          | scopeExit es rs n =>
            obtain ⟨k, hn⟩ := stays
            obtain ⟨a1, a2, a3⟩ := here n k hn
            obtain ⟨ps, h2⟩ := scopeExit_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
          | call entry args dests resume =>
            obtain ⟨hen, k, hres⟩ := stays
            obtain ⟨a1, a2, a3⟩ := here resume k hres
            have h2 := call_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            refine hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl ?_ ?_ (.inl hmode) ?_
            · exact (lastFn_cons_cons R.nodeOf _ _ _).trans a2
            · intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · obtain ⟨pair, point⟩ := Option.isSome_iff_exists.mp hen
                show (R.nodeOf.functionAt entry).isSome = true
                simp [NodeMap.functionAt, point]
              · exact a1 g hg
            · intro g hg i hi
              rcases List.mem_cons.mp hg with rfl | hg
              · simp at hi
              · exact a3 g hg i hi
          | ret r =>
            have hrf := retFits_of_leaves hleaves
            rcases ret_strands hss with h2 | ⟨hcn, res, hres, h2⟩ | ⟨_, unbound, _, h2⟩ | ⟨g, rest, hcn, h2⟩
            · unfold StrandsShape; rw [h2, hM1s]; exact hsh'
            · subst hcn
              unfold StrandsShape; rw [h2, hM1s]
              refine hsh'.finish hst hmem rfl rfl rfl rfl rfl rfl hmode ?_
              intro _ t _ ht
              refine ⟨(fun h => by simp at h), ?_⟩
              intro hv hhv
              obtain ⟨fn', b', hl, hb', hbr⟩ := ht.1 hcomp
              rw [hfr, lastFn_single hfn] at hl
              cases hl
              rw [hb] at hb'
              cases hb'
              obtain ⟨v, rfl, hhd⟩ := hres hv hhv
              refine ⟨v, rfl, ?_⟩
              cases r with
              | nil => cases hhd
              | cons a as =>
                cases hhd
                unfold retFits at hrf
                simp only [hbr, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hrf
                exact hrf.1
            · unfold StrandsShape; rw [h2, hM1s]
              refine hsh'.finish hst hmem rfl rfl rfl rfl rfl rfl hmode ?_
              intro d _ bound _
              change st.resultTo = none at unbound
              rw [unbound] at bound
              cases bound
            · subst hcn
              rw [hM1s] at h2
              exact hsh'.returned hst hmem hmode hcomp hfr h2
          | create kind w v dest n =>
            obtain ⟨k, hn⟩ := stays
            obtain ⟨a1, a2, a3⟩ := here n k hn
            have h2 := ctlCreate_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
          | start entry args dest n walk =>
            obtain ⟨k, hn⟩ := stays
            obtain ⟨f', eargs, d, hl, hentry, hdest⟩ := controlMatches_start hcm
            obtain ⟨S, ctx, noAttempt, h2, hSid, hSfr, hSres, hSmode, hScomp, hSresult, hSred, hSwit, hShold⟩ :=
              start_strands_saved hss
            rw [hM1s] at h2
            rw [hM1c] at hSid
            unfold StrandsShape; rw [h2]
            have inv := hrm.inv
            have fresh : ∀ y ∈ m.strands, y.id ≠ S.id := by
              intro y hy he
              have r := inv.ids y hy
              rw [he, hSid] at r
              exact Nat.lt_irrefl _ (r f.origin (m.counts f.origin).started (List.prefix_refl _))
            have hnseq : R.prog.sequential = false := by
              cases hq : R.prog.sequential with
              | false => rfl
              | true =>
                have := OwnProgram.sequential_node hq hb hnd _ (Ev.mem_of_getLast? hl)
                simp [Ev.concurrent] at this
            have hSshape : StrandShape R.tc R.prog R.nodeOf (m.strands ++ [S]) S := by
              refine ⟨ctx, (fun _ h => by rw [noAttempt] at h; cases h), hSred, hSwit, by rw [hShold]; exact List.nodup_nil, ?_,
                fun h => Bool.noConfusion (hScomp.symm.trans h), .inl hSmode, ?_⟩
              · rw [hSfr]
                intro g hg
                simp only [List.mem_singleton] at hg
                subst hg
                show (R.nodeOf.functionAt entry).isSome = true
                simp [NodeMap.functionAt, hentry]
              · rw [hSfr]
                intro g hg i hi
                simp only [List.mem_singleton] at hg
                subst hg
                simp at hi
            have hS := hsh'.append fresh hnseq hSshape
            refine hS.step (strandAt_append_some hst) (List.mem_append_left _ hmem) rfl rfl rfl rfl rfl
              hcomp hcomp rfl ?_ ?_ (.inl hmode) ?_
            · rw [hfr]
              exact lastFn_head (fst_eq hn hfn)
            · intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · show (R.nodeOf.functionAt n).isSome = true
                simp [NodeMap.functionAt, hn]
              · exact atf g (List.mem_cons_of_mem _ hg)
            · intro g hg i hi
              rcases List.mem_cons.mp hg with rfl | hg
              · rcases List.mem_append.mp hi with hi | hi
                · exact (ChildOf.append (c := S) (kf i hi)).repoint
                    { f with point := n, children := f.children ++ [S.id] } rfl (same_fn hfn hn)
                · simp only [List.mem_singleton] at hi
                  subst hi
                  refine ⟨S, strandAt_append_new fresh, fun name hname => ?_⟩
                  rw [hSres, hdest] at hname
                  cases d with
                  | none => simp at hname
                  | some d' =>
                    simp [Place.binding] at hname
                    subst hname
                    have hty := (callsTyped_at hct hb (List.mem_of_getElem? hnd) (Ev.mem_of_getLast? hl)).1
                    obtain ⟨cb, t, hcb, hcr, hdecl⟩ := start_typed hty
                    refine ⟨fn, k, b, t, hn, hb, hdecl, fun _ => ⟨f', cb, ?_, hcb, hcr⟩, ?_⟩
                    · rw [hSfr]
                      simp [lastFn, NodeMap.functionAt, hentry]
                    · intro hv hv'
                      rw [hSresult] at hv'
                      cases hv'
              · exact (kc g hg i hi).append
          | join n =>
            obtain ⟨k, hn, hsucc⟩ := stays
            have hl := controlMatches_join hcm
            have h2 := join_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            refine hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl ?_ ?_ ?_ ?_
            · rw [hfr]
              exact lastFn_head rfl
            · intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · exact atf f List.mem_cons_self
              · exact atf g (List.mem_cons_of_mem _ hg)
            · refine .inr (.inl ⟨{ f with children := [] }, callers, f.children, n, rfl, rfl, ?_⟩)
              refine ⟨fn, j, b, node, hfn, hb, hnd, ⟨k, hn, hsucc⟩, .inl ⟨hl, ?_⟩,
                fun i hi => (kf i hi).repoint { f with children := [] } rfl fun _ k' h => ⟨k', h⟩⟩
              simp only [joinsTakeUnboundStarts, List.all_eq_true] at hjn
              exact hjn
            · intro g hg i hi
              rcases List.mem_cons.mp hg with rfl | hg
              · simp at hi
              · exact kc g hg i hi
          | joinOne dest n =>
            obtain ⟨k, hn, hsucc⟩ := stays
            obtain ⟨x, hl, hdx⟩ := controlMatches_joinOne hcm
            obtain ⟨i, y, hi, hy, hyr, h2⟩ := joinOne_strands hss
            rw [hM1s] at hy h2
            unfold StrandsShape; rw [h2]
            refine hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl ?_ ?_ ?_ ?_
            · rw [hfr]
              exact lastFn_head rfl
            · intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · exact atf f List.mem_cons_self
              · exact atf g (List.mem_cons_of_mem _ hg)
            · refine .inr (.inl ⟨{ f with children := f.children.filter (· != i) }, callers, [i], n, rfl, rfl, ?_⟩)
              refine ⟨fn, j, b, node, hfn, hb, hnd, ⟨k, hn, hsucc⟩,
                .inr ⟨x, i, y, hl, rfl, hy, by simp [hyr, hdx]⟩, ?_⟩
              intro i' hi'
              rw [List.mem_singleton.mp hi']
              exact (kf i hi).repoint { f with children := f.children.filter (· != i) } rfl fun _ k' h => ⟨k', h⟩
            · intro g hg i' hi'
              rcases List.mem_cons.mp hg with rfl | hg
              · exact (kf i' (List.mem_filter.mp hi').1).repoint { f with children := f.children.filter (· != i) }
                  rfl fun _ k' h => ⟨k', h⟩
              · exact kc g hg i' hi'
          | share o dest n =>
            obtain ⟨k, hn⟩ := stays
            obtain ⟨a1, a2, a3⟩ := here n k hn
            have h2 := ctlShare_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
          | close handle dest n =>
            obtain ⟨k, hn⟩ := stays
            obtain ⟨a1, a2, a3⟩ := here n k hn
            obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
          | atomicBegin o hd n =>
            obtain ⟨⟨k, hn, hsucc⟩, x, hp0, gd, hl⟩ := stays
            obtain ⟨hh0, h2⟩ := ctlAtomicBegin_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            refine hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl ?_ atf ?_ ?_
            · show lastFn R.nodeOf (f :: callers) = lastFn R.nodeOf st.frames
              rw [hfr]
            · exact .inr (.inr (.inl ⟨f, callers, o, hd, [], n, rfl, rfl, hh0,
                ⟨fn, j, b, node, hfn, hb, hnd, ⟨k, hn, hsucc⟩, x, hp0, gd, hl⟩⟩))
            · intro g hg i hi
              rcases List.mem_cons.mp hg with rfl | hg
              · exact kf i hi
              · exact kc g hg i hi
          | atomicEnd n =>
            obtain ⟨k, hn⟩ := stays
            obtain ⟨a1, a2, a3⟩ := here n k hn
            obtain ⟨ps, h2⟩ := ctlAtomicEnd_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            exact hsh'.stepHold hst hmem rfl rfl rfl rfl List.nodup_nil hcomp hcomp rfl a2 a1 (.inl hmode) a3
          | input dest n =>
            obtain ⟨k, hn⟩ := stays
            obtain ⟨a1, a2, a3⟩ := here n k hn
            have h2 := ctlInput_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 (.inl hmode) a3
          | host name args waits dest writes n =>
            obtain ⟨k, hn⟩ := stays
            obtain ⟨a1, a2, a3⟩ := here n k hn
            obtain ⟨mode, h2, hm⟩ := ctlHost_strands hss
            unfold StrandsShape; rw [h2, hM1s]
            refine hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl a2 a1 ?_ a3
            rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact .inl hmode
            · exact .inr (.inr (.inr ⟨_, _, _, _, _, _, rfl, rfl⟩))
          | endExecution name args status dest =>
            unfold StrandsShape; rw [ctlEnd_strands hss, hM1s]
            exact hsh'
          | tail entry args rel =>
            unfold StrandsShape; rw [tail_strands hss, hM1s]
            refine hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl ?_ ?_ (.inl hmode) ?_
            · rw [hfr]
              exact lastFn_head (fst_eq stays hfn)
            · intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · show (R.nodeOf.functionAt entry).isSome = true
                simp [NodeMap.functionAt, show R.nodeOf entry = some (fn, 0) from stays]
              · exact atf g (List.mem_cons_of_mem _ hg)
            · intro g hg i hi
              rcases List.mem_cons.mp hg with rfl | hg
              · simp at hi
              · exact kc g hg i hi
          | overlap => exact False.elim stays
    · obtain ⟨st', h2, memberEq, sameAttempt, hid, hres, hred, hwit, hhold, hcp, hrs, hmd, hfr'⟩ :=
        joining_strands_saved hend hs hcomp hexh hp hmode hfr hss
      obtain ⟨fn, j, b, node, hg, hb, hnd, ⟨k, hn, _⟩, _, _⟩ := hjoin
      unfold StrandsShape; rw [h2]
      have atg : AtFunctions R.nodeOf (g :: rest) := by rw [← hfr]; exact hshape.frames
      refine hsh'.step hst hmem hid hres hred hwit hhold hcp hcomp hrs ?_ ?_ (.inl hmd) ?_
        memberEq (fun _ eq => .inl (sameAttempt.symm.trans eq))
      · rw [hfr', hfr]
        exact lastFn_head (fst_eq hn hg)
      · rw [hfr']
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · show (R.nodeOf.functionAt next).isSome = true
          simp [NodeMap.functionAt, hn]
        · exact atg g' (List.mem_cons_of_mem _ hg')
      · rw [hfr']
        intro g' hg' i hi
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact (hshape.children g (by rw [hfr]; exact List.mem_cons_self) i hi).repoint
            { g with point := next } rfl (same_fn hg hn)
        · exact hshape.children g' (by rw [hfr]; exact List.mem_cons_of_mem _ hg') i hi
    · obtain ⟨st', h2, memberEq, saved, hid, hres, hred, hwit, hcp, hrs, _, hcase⟩ :=
        atomic_record_saved hend hs hcomp hexh hp hmode hfr hss
      have carry : ∀ a, st'.attempt = some a → st.attempt = some a ∨
          Saved R.tc R.prog R.nodeOf m.strands st.frames a := by
        intro a active
        rcases saved with same | new
        · exact .inl (same.symm.trans active)
        obtain ⟨stack, point⟩ := new a active
        right
        rw [← stack] at hfr
        refine ⟨⟨g, rest, hfr, point.symm ▸ hwait⟩, by rw [stack], ?_, ?_⟩
        · rw [stack]; exact hshape.frames
        · rw [stack]; exact hshape.children
      unfold StrandsShape; rw [h2]
      have atg : AtFunctions R.nodeOf (g :: rest) := by rw [← hfr]; exact hshape.frames
      rcases hcase with ⟨hh, hf', seen', hmd⟩ | ⟨hh, hmd, hf'⟩
      · refine hsh'.step hst hmem hid hres hred hwit hh hcp hcomp hrs (by rw [hf']) (by rw [hf']; exact hshape.frames)
          (.inr (.inr (.inl ⟨g, rest, o, hd, seen', next, by rw [hf', hfr], hmd, hh.trans hh0, hwait⟩))) ?_ memberEq carry
        rw [hf']
        exact hshape.children
      · obtain ⟨fn, j, b, node, hg, hb, hnd, ⟨k, hn, _⟩, _⟩ := hwait
        refine hsh'.stepHold hst hmem hid hres hred hwit (by rw [hh]; exact hd.held_nodup o) hcp hcomp hrs ?_ ?_ (.inl hmd) ?_ memberEq carry
        · rw [hf', hfr]
          exact lastFn_head (fst_eq hn hg)
        · rw [hf']
          intro g' hg'
          rcases List.mem_cons.mp hg' with rfl | hg'
          · show (R.nodeOf.functionAt next).isSome = true
            simp [NodeMap.functionAt, hn]
          · exact atg g' (List.mem_cons_of_mem _ hg')
        · rw [hf']
          intro g' hg' i hi
          rcases List.mem_cons.mp hg' with rfl | hg'
          · exact (hshape.children g (by rw [hfr]; exact List.mem_cons_self) i hi).repoint
              { g with point := next } rfl (same_fn hg hn)
          · exact hshape.children g' (by rw [hfr]; exact List.mem_cons_of_mem _ hg') i hi
    · -- A strand the host has produced an outcome for resumes where it stands.
      have h2 := resume_strands hend hs hcomp hexh hp hmode hss
      have h3 : m₂.strands = setL m.strands { st with steps := st.steps + 1, mode := .run } := by
        rw [h2]
        simp only [Strand.goto, hfr] <;> rfl
      unfold StrandsShape; rw [h3]
      exact hsh'.step hst hmem rfl rfl rfl rfl rfl hcomp hcomp rfl rfl hshape.frames (.inl rfl) hshape.children

/-- A shift keeps the shape of the strands: its frame stays at its node. -/
theorem shift_shape {Ty : Type} [DecidableEq Ty] {C P : Type} [Code C P] {R : SeqRun C P Ty} {m m' : Machine P}
    {s : StrandId} (idle : R.Idles) (hsh : StrandsShape R.tc R.prog R.nodeOf m) (sh : R.Shift m s m') :
    StrandsShape R.tc R.prog R.nodeOf m' := by
  obtain ⟨_, _, _, point, _⟩ := idle.node _ sh.waits
  have same := fst_eq (sh.node.trans point) point
  have mem : sh.st ∈ m.strands := List.mem_of_find?_eq_some sh.found
  have id : sh.st.id = s := StepWalk.found_id sh.found
  have shape := hsh.2.2 _ mem
  have top : sh.f ∈ sh.st.frames := by rw [sh.frames]; exact List.mem_cons_self
  have low : ∀ g ∈ sh.rest, g ∈ sh.st.frames := fun g hg => by rw [sh.frames]; exact List.mem_cons_of_mem _ hg
  unfold StrandsShape
  rw [sh.strands, setStrand_strands]
  refine ShapeL.step hsh (by rw [id]; exact sh.found) mem rfl rfl rfl rfl rfl sh.going sh.going rfl ?_ ?_
    (.inl sh.mode) ?_
  · rw [sh.frames]
    exact lastFn_head same
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · show (R.nodeOf.functionAt sh.pt).isSome = true
      rw [same]
      exact shape.frames _ top
    · exact shape.frames g (low g hg)
  · intro g hg i hi
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (shape.children sh.f top i hi).repoint _ rfl fun fn k at_ => ⟨k, sh.node.trans at_⟩
    · exact shape.children g (low g hg) i hi

end Strands

open Strands in
/-- Every machine a realized run reaches has the shape of its strands
(`StrandsShape`): the start has it, a step of any strand keeps it, the host's
production of an outcome only records it at the strand that waits
(`StrandsShape.produce`), and the host's termination keeps the strands. -/
theorem reached_strands {Ty : Type} [DecidableEq Ty] {C P : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over) {m : Machine P}
    (hr : R.At m)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) :
    StrandsShape R.tc R.prog R.nodeOf m := by
  refine hr.invariant_past (on := on) _ (start_shape hreal) ?_ past
  intro m₁ m₂ src hrm here _ hsh hstep
  cases hrm.steps hstep with
  | shift sh => exact shift_shape hrm.idles hsh sh
  | honest hstep => ?_
  cases src with
  | strand s =>
    have hs : stepBy R.code R.env m₁ s = some m₂ := hstep
    exact step_shape hreal hrm hsh hs
  | host s => exact hsh.produce hstep
  | terminate =>
    obtain ⟨_, _, _, hs, _⟩ := stepAt_terminate hstep
    exact StrandsShape.of_strands hs hsh

open Strands in
/-- Every machine a realized run of a sequential program
(`OwnProgram.sequential`) reaches has one strand, in the mode that runs rows
or at a host call, each of whose frames has a function (`RunShape`):
the shape of its strands (`reached_strands`) gives one strand, and a strand
waits otherwise only at a node whose last event joins or begins an atomic
statement. -/
theorem reached_shape {Ty : Type} [DecidableEq Ty] {C P : Type} [Code C P] {R : SeqRun C P Ty}
    (hseq : R.prog.sequential = true) {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    {m : Machine P} (hr : R.At m)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) :
    RunShape R.nodeOf m := by
  obtain ⟨_, hlen, hall⟩ := reached_strands hreal hr
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hlen hseq)
  have sx := hall x (by rw [hx]; exact List.mem_singleton_self x)
  refine ⟨x, hx, ?_, sx.frames⟩
  rcases sx.mode with hm | ⟨_, _, _, _, _, _, _, _, b, node, _, hb, hnd, _, hl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, b, node, _, hb, hnd, _, _, _, _, hl⟩ |
      ⟨_, _, _, _, _, _, _, hm⟩
  · exact .inl hm
  · exfalso
    rcases hl with ⟨hl, _⟩ | ⟨_, _, _, hl, _⟩
    · have := OwnProgram.sequential_node hseq hb hnd _ (Ev.mem_of_getLast? hl)
      simp [Ev.concurrent] at this
    · have := OwnProgram.sequential_node hseq hb hnd _ (Ev.mem_of_getLast? hl)
      simp [Ev.concurrent] at this
  · exfalso
    have := OwnProgram.sequential_node hseq hb hnd _ (Ev.mem_of_getLast? hl)
    simp [Ev.concurrent] at this
  · exact .inr ⟨_, _, _, _, _, hm⟩

end Kernel
