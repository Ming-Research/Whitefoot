module

public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.ConcurrencyProof.SerialOutsideRow
public import Whitefoot.ConcurrencyProof.SerialStep
public import Whitefoot.ConcurrencyProof.SerialChildren

/-!
# A step outside every open site, below

A strand that takes a serial step outside every open site is told apart from
each open site's starter by a context (`Mover.apart`). So whatever the step
uses is outside the sites' regions: the places it may write (`Mover.issued`),
its own bindings (`Mover.binding`), the state of an object no other strand
holds (`Mover.state`), and the strands it joins (`Mover.joins`). The parts of
`SerialStep.lean` then give the same step below (`strandStep`, `hostStep`), and
`outsideStepLowers` reads the relation off what the two machines share.
-/

@[expose] public section


namespace Kernel.SerialLower

open SerialSites SerialLike SerialStep
open FrameSample (afterRow)

/-! ## Steps from their parts -/

section shapes
variable {C P : Type} [Code C P] {c : C} {env : Env} {m m₁ m₂ : Machine P} {s : StrandId} {st : Strand P}

/-- Launching members leaves the pending windows on the starter unchanged. -/
theorem rowStep_launch {f : Frame P} {fs : List (Frame P)} {t : Store} {evs : List RowEvent}
    {es : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs (.overlap es cells next)) :
    rowStep c env m st = applyControl env (afterRow m st.id t evs) st f fs (.overlap es cells next)
      (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  simp only [rowStep, frames, row, rowStamp_overlap, windowBoundary, WindowStamp.kinds_none]
  rfl

theorem rowStep_of {f : Frame P} {fs : List (Frame P)} {t : Store} {evs : List RowEvent} {ctl : Control P}
    (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl) :
    rowStep c env m st = applyControl env
      (m.afterStampedRow st.id t evs (rowStamp c m t st f fs ctl))
      (windowStrand st fs ctl (windowBoundary c m.store t st f fs ctl)) f fs ctl (RowEvent.accesses evs)
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  unfold rowStep
  rw [frames]
  dsimp only
  rw [row, Machine.afterStampedRow_eq] <;> rfl

theorem stepJoin {ids : List StrandId} {cells : List Cell} {next : P} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted env = false)
    (hp : st.pending = []) (hm : st.mode = .joining ids cells next) (wait : waitingAtJoin m ids = none)
    (first : reduceCells (m.emit s (ids.map EvKind.join)) s st.reach (ids.map fun i => (i, 0)) 0 cells = .ok m₁)
    (second : joinResults m₁ s st.reach ids = .ok m₂) :
    stepStrand c env m s =
      .next (((m₂.emit s ((ids.map fun i => (i, 0)).flatMap (activationEnd m₂))).dropActivations
        (ids.map fun i => (i, 0))).setStrand
          (Strand.goto { st with steps := st.steps + 1, mode := .run } next)) [] := by
  cases st
  dsimp only at hs hc hp hm
  subst hc hp hm
  simp only [Strand.reach] at first second
  unfold stepStrand
  simp only [hend, hs, hx, Bool.false_eq_true, ↓reduceIte, wait, Strand.reach, first, second]

theorem stepResume {k : Nat} {dest : Place} {ws : List Place} {next : P} {v : Held} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted env = false)
    (hp : st.pending = []) (hm : st.mode = .host k dest ws next (some v))
    (ok : lifecycleWrite (m.emit s [.hostResume k]) s st.writes (st.reached dest) v = .ok m₁) :
    stepStrand c env m s =
      .next (m₁.setStrand (Strand.goto { st with steps := st.steps + 1, mode := .run } next)) [.host] := by
  cases st
  dsimp only at hs hc hp hm
  subst hc hp hm
  simp only [Strand.writes, Strand.reached, Strand.reach] at ok
  unfold stepStrand
  simp only [hend, hs, hx, Bool.false_eq_true, ↓reduceIte, Strand.writes, Strand.reached, Strand.reach, ok]

theorem stepAtomic {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted env = false)
    (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next) :
    stepStrand c env m s = atomicStep m { st with steps := st.steps + 1 } o hd seen next := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte]

omit [Code C P] in
theorem waiting_of_clear {ids : List StrandId} (clear : Lineage.Clear m ids) : waitingAtJoin m ids = none := by
  refine List.find?_eq_none.mpr fun i hi => ?_
  cases look : m.strand? i with
  | none => simp
  | some w =>
    cases done : w.completed with
    | true => simp [done]
    | false => exact absurd ⟨w, look, done⟩ (clear i hi)

/-- The places a guard's test reads are admitted under the object it holds. -/
theorem test_holds {hs : List ObjId} {s : Store} {b : Bool} {reads : List Access} :
    ∀ {T : Test} {acc : List Access}, evalTest hs T s acc = .ok (b, reads) →
      (∀ a ∈ acc, ∀ i, a.place.root = .state i → i ∈ hs) →
        ∀ a ∈ reads, ∀ i, a.place.root = .state i → i ∈ hs := by
  intro T
  induction T with
  | read p k ih =>
    intro acc run old
    simp only [evalTest] at run
    split at run
    · cases run
    · rename_i h defined get _
      refine ih h run fun a ha i root => ?_
      rcases List.mem_append.mp ha with ha | ha
      · exact old a ha i root
      · rw [List.mem_singleton.mp ha] at root
        have admitted := (Bool.and_eq_true_iff.mp defined).2
        unfold Access.admitted at admitted
        rw [show ({ kind := .read, place := p } : Access).place.root = .state i from root] at admitted
        exact List.contains_iff_mem.mp admitted
    · cases run
  | result t =>
    intro acc run old
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact old
  | outside why =>
    intro acc run
    cases run

end shapes

section records
variable {P : Type} {o : LevelSite P} {st : Strand P} {l : List (Strand P)}

theorem stacked_holding (hold : ∀ z ∈ l, z.holding = []) : (stacked o st l).holding = st.holding := by
  have after : (Strand.goto { st with mode := .run } o.site.next).holding = st.holding := HeldLive.goto_holding _ _
  cases l with
  | nil => exact after
  | cons z later => simp [stacked, hold z List.mem_cons_self]

theorem stacked_result : (stacked o st l).resultTo = st.resultTo := by
  have after : (Strand.goto { st with mode := .run } o.site.next).resultTo = st.resultTo := by
    unfold Strand.goto
    split <;> rfl
  cases l with
  | nil => exact after
  | cons z later => exact after

end records

/-! ## What the step uses -/

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n n' n₁ : Machine P} {os : List (LevelSite P)} {x y : Strand P} {e : List Effect} {f : Frame P}

/-- A strand below holds what the one above does. -/
theorem _root_.Kernel.SerialSites.Between.holding {u : Machine P} {t : StrandId} (b : Between c env J T L m n u os)
    (look : m.strand? t = some y) (hw : u.strand? t = some x) : y.holding = x.holding := by
  have none := (b.back look).1
  by_cases here : ∃ o ∈ os, o.site.starter.id = t
  · obtain ⟨o, ho, id⟩ := here
    obtain ⟨st, wait, k⟩ := b.waiter ho
    obtain ⟨y₀, hy, bare, _⟩ := b.starter ho wait k
    rw [wait.id, id, look] at hy
    have look' := wait.look
    rw [wait.id, id, hw] at look'
    obtain rfl : y = y₀ := Option.some.inj hy
    obtain rfl : x = st := Option.some.inj look'
    exact (congrArg Strand.holding bare :).trans (stacked_holding (b.rest_holding wait))
  · have same := b.plain none fun o ho e => here ⟨o, ho, e⟩
    rw [look, hw] at same
    exact (congrArg Strand.holding (Option.some.inj same) :)

/-- The root is in no open site's region. -/
def Off (os : List (LevelSite P)) (r : Root) : Prop := ∀ o ∈ os, ¬ o.region r

/-- The strand is no member of a site that differs and no open site's starter. -/
def Kept (L : Nat) (n : Machine P) (os : List (LevelSite P)) (t : StrandId) : Prop :=
  n.levelMember L t = false ∧ ∀ o ∈ os, o.site.starter.id ≠ t

/-- The strand with record `x` takes a serial step of `n` outside every open
site, and `m` is related to `n`. -/
structure Mover (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat) (m n : Machine P)
    (os : List (LevelSite P)) (x : Strand P) : Prop where
  faithful : ChoiceFaithful (P := P) c env J T
  pair : LevelPair c env T L m n
  sites : n.LevelSites c env T L os
  holds : m.LevelAt L n os
  live : n.ended = none
  look : n.strand? x.id = some x
  active : x.completed = false
  out : ∀ o ∈ os, x.id ≠ o.site.starter.id ∧ ∀ z ∈ o.ids, ¬ z <+: x.id
  idle : ∀ js cells next, x.mode = .joining js cells next → x.pending = [] → Lineage.Clear n js
  early : ¬ AfterIncomplete n x.origin

/-- The strand's row at both levels: the row above and the one below make the
same events and end in the same control, they leave the same outside the
sites, and the row names places on the strand's side of each context. -/
structure RowPair (c : C) (m n : Machine P) (os : List (LevelSite P)) (x y : Strand P) (f : Frame P)
    (above below : Store) (evs : List RowEvent) (ctl : Control P) : Prop where
  high : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl
  low : execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .ok below evs ctl
  roots : ∀ r, Off os r → below.root? r = above.root? r
  acts : above.acts = n.store.acts ∧ below.acts = m.store.acts
  named : Ordinary.RowLocal n x f evs ctl

namespace Mover
variable (h : Mover c env J T L m n os x)
include h

theorem between : Between c env J T L m n n os :=
  ⟨everywhere h.faithful _, h.pair.outside, h.live, .refl n, h.pair.outside.reaches, h.sites, h.holds⟩

theorem mem : x ∈ n.strands := List.mem_of_find?_eq_some h.look

theorem ok : Ordinary.StrandOK n x := h.between.ordinary.strands x h.mem

theorem endM : m.ended = none := h.pair.related.shared.ended.1.trans h.live

theorem invM : FrameStep.Inv m := FrameStep.inv_reaches h.pair.inside.reaches (FrameStep.inv_start c)

theorem invN : FrameStep.Inv n := FrameStep.inv_reaches h.between.reach (FrameStep.inv_start c)

theorem apart {o : LevelSite P} (ho : o ∈ os) :
    ∃ st, SerialSites.Covers o n st ∧ ¬ Ordinary.Same n st.id x.id := by
  have b := h.between
  obtain ⟨st, w, _⟩ := b.waiter ho
  obtain ⟨z, ctx, cut⟩ := outside_apart b.all b.path b.live w h.look h.active h.idle (h.out o ho).1 (h.out o ho).2
    h.early
  exact ⟨st, w.covers b.all b.reach b.live, fun side => cut (side z ctx)⟩

/-- A place the strand may write is in no open site's region. -/
theorem issued {p : Place} (i : Ordinary.Issuable n n x p) : Off os p.root := by
  intro o ho
  have b := h.between
  obtain ⟨st, g, cut⟩ := h.apart ho
  obtain ⟨_, _, facts⟩ := b.all n b.reach
  exact g.unwritten b.ordinary (HeldLive.All.passed facts.faithful.counted ⟨b.reach, .refl _⟩)
    (facts.faithful.counted n ⟨b.reach, .refl _⟩) h.look h.active cut i

theorem admits {p : Place} (loc : Ordinary.Local n x.id p) : Admits (Off os) x.writes (x.reached p) := by
  intro admitted
  have loc' : Ordinary.Local n x.id (x.reached p) := h.ok.copies.redirect loc
  exact h.issued (.inl (Ordinary.Writable.admitted (a := { kind := .write, place := x.reached p }) loc' rfl admitted))

theorem binding {a : ActId} (same : Ordinary.Same n x.id a.1) (name : String) : Off os (.binding a name) := by
  intro o ho inside
  obtain ⟨st, g, cut⟩ := h.apart ho
  exact cut ((g.acts a inside).trans same.symm)

theorem word (w : ObjId) : Off os (.word w) := by
  intro o ho inside
  obtain ⟨st, g, _⟩ := h.apart ho
  rcases g.roots _ inside with ⟨_, _, eq⟩ | ⟨_, eq, _⟩ <;> cases eq

theorem constant (w : String) : Off os (.constant w) := by
  intro o ho inside
  obtain ⟨st, g, _⟩ := h.apart ho
  rcases g.roots _ inside with ⟨_, _, eq⟩ | ⟨_, eq, _⟩ <;> cases eq

theorem frozen (w : ObjId) : Off os (.frozen w) := by
  intro o ho inside
  obtain ⟨st, g, _⟩ := h.apart ho
  rcases g.roots _ inside with ⟨_, _, eq⟩ | ⟨_, eq, _⟩ <;> cases eq

theorem state {i : ObjId} (alone : n.strands.any (fun y => y.id != x.id && y.holding.contains i) = false) :
    Off os (.state i) := by
  intro o ho inside
  obtain ⟨st, g, cut⟩ := h.apart ho
  rcases g.roots _ inside with ⟨_, _, eq⟩ | ⟨j, eq, held⟩
  · cases eq
  · cases eq
    obtain ⟨t, mem, holds, pre, above⟩ := holder h.between.state g.look g.live i held
    have ne : t.id ≠ x.id := by
      intro eq
      refine cut fun z ctx => ⟨fun sub => ?_, fun sub => ?_⟩
      · rw [← eq]
        exact above z ctx sub
      · rw [← eq] at sub
        exact Lineage.chain sub pre
    exact List.any_eq_false.mp alone t mem (by simp [ne, holds])

/-! ## What the machines share at the start -/

theorem kept : Kept L n os x.id :=
  ⟨h.between.outside h.look h.active fun o ho => (h.out o ho).2, fun o ho eq => (h.out o ho).1 eq.symm⟩

theorem like : Like (Off os) (Kept L n os) (n.levelMember L) L x.id m n where
  recordL := h.invM.record
  recordR := h.invN.record
  ended := h.pair.related.shared.ended
  taken := h.pair.related.shared.taken
  objects := h.pair.related.shared.objects
  walks := h.pair.related.shared.walks
  counts := h.pair.related.shared.counts
  history := h.pair.related.shared.history
  roots := h.holds.roots
  live := fun r z => by
    have same := (outside_reads h.holds (p := ⟨r, []⟩) z).exist
    simpa [Store.placeExists] using same.symm
  strands := fun _ k => h.between.plain k.1 k.2
  gone := fun t g => h.holds.gone t g
  members := h.holds.members
  level := fun _ => rfl
  here := by rw [h.look]; rfl

theorem record : ∃ y, m.strand? x.id = some y ∧ y.bare = x.bare := by
  have same := h.between.plain h.kept.1 h.kept.2
  rw [h.look] at same
  cases look : m.strand? x.id with
  | none =>
    rw [look] at same
    cases same
  | some y =>
    rw [look] at same
    exact ⟨y, rfl, Option.some.inj same⟩

/-- A strand below holds what the one above holds, and has completed where it
has. -/
theorem holding {t : StrandId} (look : m.strand? t = some y) :
    ∃ w, n.strand? t = some w ∧ y.holding = w.holding ∧ y.completed = w.completed := by
  obtain ⟨_, w, hw, agree⟩ := h.between.back look
  exact ⟨w, hw, h.between.holding look hw, agree.completed⟩

/-! ## The strand's children and the strands it joins -/

/-- A context is no member of a site that differs. -/
theorem level_free {t : StrandId} {w : Strand P} (look : n.strand? t = some w) (free : w.member = false) :
    n.levelMember L t = false := by
  cases l : n.levelMember L t with
  | false => rfl
  | true =>
    obtain ⟨k, taken, _⟩ := level_member.mp l
    rw [h.between.state.member look taken] at free
    cases free

theorem children (hf : f ∈ x.frames) :
    ∀ i ∈ f.children, (n.strand? i).map (·.resultTo) = (m.strand? i).map (·.resultTo) := by
  intro i hi
  have b := h.between
  obtain ⟨_, _, facts⟩ := b.all n b.reach
  obtain ⟨w, hw, free⟩ := SerialChildren.contexts facts h.live x.id x h.look f hf i hi
  have none := h.level_free hw free
  by_cases here : ∃ o ∈ os, o.site.starter.id = i
  · obtain ⟨o, ho, id⟩ := here
    obtain ⟨st, wait, k⟩ := b.waiter ho
    obtain ⟨y, hy, bare, _⟩ := b.starter ho wait k
    have look := wait.look
    rw [wait.id, id] at hy look
    rw [hy, look]
    exact congrArg some ((congrArg Strand.resultTo bare :).trans stacked_result).symm
  · have same := b.plain none fun o ho e => here ⟨o, ho, e⟩
    have to : ∀ z : Option (Strand P), z.map (·.resultTo) = (z.map Strand.bare).map (·.resultTo) := by
      intro z
      cases z <;> rfl
    rw [to, to (m.strand? i), same]

theorem fresh : ∀ (o : StrandId) (j : Nat), (n.counts o).started ≤ j → n.levelMember L (o ++ [j]) = false := by
  intro o j le
  cases l : n.levelMember L (o ++ [j]) with
  | false => rfl
  | true =>
    obtain ⟨k, taken, _⟩ := level_member.mp l
    exact absurd (h.between.ordinary.index.members _ _ taken.1 o j (Ordinary.prefixSelf _)) (Nat.not_lt.mpr le)

theorem joins {ids : List StrandId} {cells : List Cell} {next : P} (mode : x.mode = .joining ids cells next)
    (idle : x.pending = []) : ∀ i ∈ ids, Kept L n os i := by
  intro i hi
  refine ⟨?_, fun o ho eq => ?_⟩
  · cases l : n.levelMember L i with
    | false => rfl
    | true =>
      obtain ⟨o, ho, id⟩ := h.sites.covers x h.mem i l (by
        rw [mode]
        exact List.contains_iff_mem.mpr hi)
      exact absurd id.symm (h.out o ho).1
  · obtain ⟨st, w, _⟩ := h.between.waiter ho
    refine h.idle _ _ _ mode idle i hi ⟨st, ?_, w.live⟩
    rw [← eq, ← w.id]
    exact w.look

theorem owes {p : Pending} (hp : p ∈ x.pending) : Owes (Off os) n p := by
  have owe := h.between.ordinary.pending x h.mem p hp
  cases p with
  | release p walk => exact h.issued (.inl owe)
  | endOfLife o r =>
    exact ⟨fun ob _ => h.issued (.inl (Ordinary.Writable.object owe.1 ob.kind)),
      fun p eq => h.issued (.inl (owe.2 p eq).1)⟩
  | drop act =>
    have own : act.1 = x.origin := owe
    exact fun name => h.binding (by rw [own]; exact h.ok.sameOrigin) name

/-! ## The step -/

/-- A begun statement's test reads outside the sites. -/
theorem tested {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : x.mode = .atomic o hd seen next) : ∀ t reads,
      (hd.held o).any (fun i => n.strands.any fun z => z.id != x.id && z.holding.contains i) = false →
      hd.words[seen.length]? = none → evalTest (hd.held o) (hd.test (seen.map (·.1))) n.store [] = .ok (t, reads) →
      ∀ r ∈ reads, Off os r.place.root := by
  intro t reads alone none test r hr
  have b := h.between
  obtain ⟨_, _, facts⟩ := b.all n b.reach
  obtain ⟨some', le, _⟩ := (Guards.fine_reaches b.reach x h.mem).waits o hd seen next mode
  have len : seen.length = hd.words.length := Nat.le_antisymm le (List.getElem?_eq_none_iff.mp none)
  obtain ⟨f, fs, frames⟩ := List.exists_cons_of_ne_nil some'
  have frame := h.ok.frames f (by rw [frames]; exact List.mem_cons_self)
  have loc := b.ordinary.refs.selected (by rw [frame.act]; exact frame.same) h.ok.copies
    ((facts.faithful.stayLocal.2.2.2 n x f fs o hd seen next t reads ⟨b.reach, .refl _⟩ h.mem mode frames
      len test).2 r hr)
  cases root : r.place.root with
  | binding a name => exact h.binding (loc a name root) name
  | state i =>
    have eq := test_holds test (fun _ ha => by cases ha) r hr i root
    exact h.state (Bool.eq_false_iff.mpr (List.any_eq_false.mp alone i eq))
  | constant w => exact h.constant w
  | frozen w => exact h.frozen w
  | word w => exact h.word w

theorem live_roots : ∀ r, (m.store.root? r).isSome = true → m.store.rootExists r = true := by
  intro r hr
  cases r with
  | binding a name => exact List.contains_iff_mem.mpr (h.invM.bound a name hr)
  | _ => rfl

/-- The receiver can observe only its own side of a context and the
object state it holds, even when the code requests additional operands. -/
theorem windowOff {p : Place} (loc : Ordinary.Local n x.id p)
    (read : Access.admitted { kind := .read, place := p } x.reach.holding = true) :
    Off os p.root := by
  intro o ho
  obtain ⟨_, covers, apart⟩ := h.apart ho
  refine SerialSites.Covers.untouched h.between.ordinary covers h.look h.active apart loc ?_
  intro i eq
  simpa [Access.admitted, eq] using read

theorem windowOperands {act : ActId} (own : Ordinary.Same n x.id act.1) (op : WinOp) :
    windowOperand m.store x act op = windowOperand n.store x act op ∧
    ∀ name p, windowOperand n.store x act op name = some p → Ordinary.Local n x.id p := by
  have param (name : String) : Ordinary.Local n x.id (x.reached (Place.binding act name)) := by
    apply h.ok.copies.redirect (p := Place.binding act name)
    intro a k root
    change Root.binding act name = Root.binding a k at root
    obtain ⟨rfl, rfl⟩ := Root.binding.inj root
    exact own
  constructor
  · funext name
    unfold windowOperand
    dsimp only
    split
    · rfl
    split
    · rename_i read
      rw [h.like.get (p := x.reached (Place.binding act name)) (h.windowOff (param name) read)]
    · rfl
  · intro name p found
    unfold windowOperand at found
    dsimp only at found
    split at found
    · cases found
      exact param name
    split at found
    · split at found
      · rename_i q keys got
        cases found
        have root : n.store.root? (x.reached (Place.binding act name)).root = some (.ref q keys) := by
          unfold Store.get? at got
          split at got
          · exact got
          · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp got
            cases eq
          · cases got
        obtain ⟨a, k, eq, side⟩ := h.between.ordinary.refs.get root q
          (by simp [Held.places, Held.targets])
        exact h.ok.copies.redirect (side.change (param name a k eq))
      · cases found
    · cases found

theorem windowBatch (own : Ordinary.Same n x.id f.act.1) (g : Frame P) :
    windowApplication c m.store x f g = windowApplication c n.store x f g ∧
    ∀ op ps direct, windowApplication c n.store x f g = some (op, ps, direct) →
      ∀ p ∈ ps, Ordinary.Local n x.id p := by
  constructor
  · have eq : windowOperand m.store x f.act = windowOperand n.store x f.act :=
      funext fun op => (h.windowOperands own op).1
    simp only [windowApplication, eq]
  · have all (kind : WinOp) (names : List String) (values : List Place)
        (got : names.mapM (windowOperand n.store x f.act kind) = some values) :
        ∀ p ∈ values, Ordinary.Local n x.id p := by
      induction names generalizing values with
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at got
        subst values
        simp
      | cons name names ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at got
        obtain ⟨q, first, rest, more, rfl⟩ := got
        intro p hp
        rcases List.mem_cons.mp hp with rfl | tail
        · exact (h.windowOperands own kind).2 name _ first
        · exact ih rest more p tail
    intro op ps direct found
    cases pick : Code.windowEntry c f.point g.point with
    | none => simp [windowApplication, pick] at found
    | some entry =>
      obtain ⟨kind, names, flag⟩ := entry
      cases got : names.mapM (windowOperand n.store x f.act kind) with
      | none => simp [windowApplication, pick, got] at found
      | some values =>
        have eq : some (kind, values, flag) = some (op, ps, direct) := by
          simpa [windowApplication, pick, got] using found
        have same := (Prod.mk.inj (Prod.mk.inj (Option.some.inj eq)).2).1
        rw [← same]
        exact all kind names values got

theorem windowChanges {above below : Store} (roots : ∀ r, Off os r → below.root? r = above.root? r)
    (ps : List Place) (side : ∀ p ∈ ps, Ordinary.Local n x.id p) :
    ps.filterMap (windowChange below x) = ps.filterMap (windowChange above x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have same : windowChange below x p = windowChange above x p := by
      unfold windowChange
      split
      · rename_i read
        have root := roots p.root (h.windowOff (side p List.mem_cons_self) read)
        simp only [Store.windowExtent, Store.get?, root]
      · rfl
    rw [List.filterMap_cons, List.filterMap_cons, same, ih (fun q mem => side q (List.mem_cons_of_mem _ mem))]

/-- Holder lists describe events in the separate histories. Only the receiving
activation and the final physical extents are carried on the strand. -/
theorem windowCarry {fs : List (Frame P)} {above below : Store} {ctl : Control P}
    (own : Ordinary.Same n x.id f.act.1) (bare : y.bare = x.bare)
    (roots : ∀ r, Off os r → below.root? r = above.root? r) :
    (windowStrand y fs ctl (windowBoundary c m.store below y f fs ctl)).windows =
      (windowStrand x fs ctl (windowBoundary c n.store above x f fs ctl)).windows := by
  rw [fromSame bare.symm]
  change (windowStrand x fs ctl (windowBoundary c m.store below x f fs ctl)).windows = _
  cases fs with
  | nil => cases ctl <;> rfl
  | cons g gs =>
    obtain ⟨app, side⟩ := h.windowBatch (f := f) own g
    by_cases same : f.origin = g.origin
    · cases got : windowApplication c n.store x f g with
      | none =>
        cases prior : x.windows.lookup g.act <;> cases ctl <;>
          simp [windowBoundary, same, guard, app, got, Control.returnsWindow, prior] <;> rfl
      | some entry =>
        obtain ⟨op, ps, direct⟩ := entry
        have changes := h.windowChanges roots ps (side op ps direct got)
        cases ctl <;> simp [windowBoundary, same, guard, app, got, changes] <;> rfl
    · cases ctl <;> simp [windowBoundary, same, guard] <;> rfl

/-- The row the strand is at, and its control under the choice `g`, are carried
out below too, where the row is alike at both levels. `g` may make another
choice at a site the row reaches than the execution does. -/
theorem rowBelow {g : Env} {fs : List (Frame P)} {above below : Store} {evs : List RowEvent} {ctl : Control P}
    (owed : x.pending = []) (mode : x.mode = .run) (frames : x.frames = f :: fs) (hy : m.strand? x.id = some y)
    (pair : RowPair c m n os x y f above below evs ctl) (room : m.exhausted (g.below L) = false)
    (level : ctl.serialKind = .launch → f.origin.length ≠ L ∨
      g.overlap f.origin (n.counts f.origin).sites = false)
    (ok : applyControl (g.below (L + 1))
      (n.afterStampedRow x.id above evs (rowStamp c n above x f fs ctl))
      (windowStrand { x with steps := x.steps + 1 } fs ctl (windowBoundary c n.store above x f fs ctl))
      f fs ctl
      (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next n₁ e) :
    ∃ m₁, stepStrand c (g.below L) m x.id = .next m₁ e ∧
      Like (Off os) (Kept L n os) (n.levelMember L) L x.id m₁ n₁ := by
  obtain ⟨y', hy', bare⟩ := h.record
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  have frame := h.ok.frames f (by rw [frames]; exact List.mem_cons_self)
  have own : Ordinary.Same n x.id f.act.1 := by rw [frame.act]; exact frame.same
  have hf : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
  let left := rowStamp c m below y f fs ctl
  let right := rowStamp c n above x f fs ctl
  let lo := windowStrand { y with steps := y.steps + 1 } fs ctl left.localBoundary
  let hi := windowStrand { x with steps := x.steps + 1 } fs ctl right.localBoundary
  have same : lo.bare = hi.bare := by
    change ({ y.bare with windows := lo.windows } : Strand P) = { x.bare with windows := hi.windows }
    have eq : lo.windows = hi.windows :=
      h.windowCarry (f := f) (fs := fs) (ctl := ctl) (above := above) (below := below) own bare pair.roots
    rw [bare, eq]
  have start : Like (Off os) (Kept L n os) (n.levelMember L) L x.id
      (m.afterStampedRow y.id below evs left) (n.afterStampedRow x.id above evs right) := by
    rw [Machine.afterStampedRow_eq, Machine.afterStampedRow_eq]
    refine ((h.like.store pair.roots fun r z => ?_).quietBoth y.id x.id
      (quiet_stamped left evs) (quiet_stamped right evs)).noteClaims _
    have old := h.like.live r z
    cases r with
    | binding a name =>
      show below.acts.contains a = above.acts.contains a
      rw [pair.acts.1, pair.acts.2]
      exact old
    | _ => rfl
  have use : Uses g (Off os) (n.levelMember L) L
      (m.afterStampedRow y.id below evs left) (n.afterStampedRow x.id above evs right) hi f ctl := by
    refine ⟨fun p hp => h.admits (pair.named.control p hp), fun p hp => h.admits (frame.dests p hp),
      fun name => h.binding own name, fun i hi => ?_, fun j le => ?_, fun kind => ?_, ?_⟩
    · unfold Machine.strand?
      rw [ReplaySteps.stamped_strands, ReplaySteps.stamped_strands]
      exact h.children hf i hi
    · rw [ReplaySteps.stamped_counts] at le
      exact h.fresh _ j le
    · rw [ReplaySteps.stamped_counts]
      exact level kind
    · rw [Machine.afterStampedRow_eq, Machine.noteClaims_store, Machine.emit_store]
      exact (Reachability.Clean.row _ (Reachability.reached h.pair.inside.reaches).1 pair.low).1
  obtain ⟨m₁, run, like⟩ := SerialStep.control (a := lo) (b := hi) start same h.kept use ok
  refine ⟨m₁, ?_, like⟩
  rw [stepStrand_row h.endM hy ((completedSame bare).trans h.active) room ((pendingSame bare).trans owed)
    ((modeSame bare).trans mode)]
  refine (rowStep_of (st := { y with steps := y.steps + 1 }) ((framesSame bare).trans frames) pair.low).trans ?_
  exact run

/-- The strand's step is one below too, where neither is exhausted and its row,
where it runs one, is alike at both levels. -/
theorem stepOf (ok : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e)
    (rows : ∀ f fs above evs ctl y, x.pending = [] → x.mode = .run → x.frames = f :: fs →
      execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl → m.strand? x.id = some y →
        ∃ below, RowPair c m n os x y f above below evs ctl)
    (room : m.exhausted (env.below L) = false)
    (level : serialKind c n (.strand x.id) = .launch → x.origin.length ≠ L ∨
      env.overlap x.origin (n.counts x.origin).sites = false) :
    ∃ m₁, stepStrand c (env.below L) m x.id = .next m₁ e ∧
      Like (Off os) (Kept L n os) (n.levelMember L) L x.id m₁ n₁ := by
  have b := h.between
  obtain ⟨_, _, facts⟩ := b.all n b.reach
  obtain ⟨y, hy, bare⟩ := h.record
  have roomN := (stepStrand_next_shape ok).2.2
  have ly : y.completed = false := (completedSame bare).trans h.active
  have modeM := modeSame bare
  have oweM := pendingSame bare
  have uniqueM := FrameReads.roots_nodup h.pair.inside.reaches
  have uniqueN := FrameReads.roots_nodup b.reach
  cases owed : x.pending with
  | cons p rest =>
    rw [stepStrand_pending h.live h.look h.active roomN owed] at ok
    obtain ⟨m₁, run, like⟩ := SerialStep.owed (a := { y with steps := y.steps + 1, pending := rest })
      (b := { x with steps := x.steps + 1, pending := rest }) h.like (alike bare) h.kept
      (h.owes (by rw [owed]; exact List.mem_cons_self)) uniqueM uniqueN ok
    exact ⟨m₁, by rw [stepStrand_pending h.endM hy ly room (oweM.trans owed)]; exact run, like⟩
  | nil =>
    rw [owed] at oweM
    cases mode : x.mode with
    | run =>
      rw [stepStrand_row h.live h.look h.active roomN owed mode] at ok
      unfold rowStep at ok
      split at ok
      · cases ok
      rename_i f fs frames'
      have frames : x.frames = f :: fs := frames'
      split at ok
      · cases ok
      rename_i store evs ctl row'
      have row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs ctl := row'
      have origin : x.origin = f.origin := by simp only [Strand.origin, frames]
      obtain ⟨below, pair⟩ := rows f fs store evs ctl y owed mode frames row hy
      exact h.rowBelow owed mode frames hy pair room (fun kind => by
        rw [← origin]
        refine level (Eq.trans ?_ kind)
        simp only [serialKind, h.look, owed, mode, frames, row, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]) (by rw [Machine.afterStampedRow_eq]; exact ok)
    | joining ids cells next =>
      rw [mode] at modeM
      have clear := h.idle ids cells next mode owed
      simp only [stepStrand, h.live, h.look, h.active, roomN, owed, mode, Bool.false_eq_true, ↓reduceIte] at ok
      split at ok
      · cases ok
      split at ok
      case h_2 => cases ok
      rename_i r₁ first
      split at ok
      case h_2 => cases ok
      rename_i r₂ second
      cases ok
      obtain ⟨edges, cellsAt, _⟩ := h.ok.joining ids cells next mode
      obtain ⟨m₁, m₂, runA, runB, like⟩ := SerialStep.joined (a := { y with steps := y.steps + 1 })
        (b := { x with steps := x.steps + 1 }) h.like (alike bare) h.kept (h.joins mode owed)
        (fun X hX => by
          obtain ⟨cl, hc, _, part⟩ := (joinedParts_in hX).mem
          exact h.admits (Ordinary.Local.part (c := cl.places) (cellsAt cl hc) part)) (fun some_ i hi name => by
          obtain ⟨j, edge⟩ := edges i hi
          obtain ⟨w, hw, member⟩ := SerialChildren.members facts h.live x.id x h.look ids cells next mode some_ i hi
          refine h.binding (h.ok.sameOrigin.trans ?_) name
          show Ordinary.Same n x.origin i
          rw [edge]
          refine Ordinary.Same.child ?_
          rintro ⟨t, ht, free⟩
          rw [← edge, hw] at ht
          rw [← Option.some.inj ht, member] at free
          cases free) (fun i hi w d hw to => by
          obtain ⟨j, edge⟩ := edges i hi
          exact h.admits (((b.ordinary.strands w (List.mem_of_find?_eq_some hw)).resultTo x.origin j
            ((Lineage.foundId hw).trans edge) d to).change h.ok.sameOrigin)) first second
      refine ⟨_, stepJoin (m₁ := m₁) (m₂ := m₂) h.endM hy ly room oweM modeM (waiting_of_clear ?_) ?_ ?_, ?_⟩
      · rintro i hi ⟨w, hw, live⟩
        obtain ⟨v, hv, _, done⟩ := h.holding hw
        exact clear i hi ⟨v, hv, done.symm.trans live⟩
      · rw [reachSame bare]
        exact runA
      · rw [reachSame bare]
        exact runB
      · simpa only [h.active, owed] using like
    | host k dest ws next produced =>
      rw [mode] at modeM
      simp only [stepStrand, h.live, h.look, h.active, roomN, owed, mode, Bool.false_eq_true, ↓reduceIte] at ok
      split at ok
      · cases ok
      rename_i v
      split at ok
      case h_2 => cases ok
      rename_i r wrote
      cases ok
      obtain ⟨m₁, run, like⟩ := SerialStep.resumed (a := { y with steps := y.steps + 1 })
        (b := { x with steps := x.steps + 1 }) (next := next) h.like (alike bare) h.kept
        (h.admits (h.ok.host _ _ _ _ _ mode).1) wrote
      refine ⟨_, stepResume (m₁ := m₁) h.endM hy ly room oweM modeM ?_, ?_⟩
      · rw [writesSame bare, reachedSame bare]
        exact run
      · simpa only [h.active, owed] using like
    | atomic o hd seen next =>
      rw [mode] at modeM
      rw [stepAtomic h.live h.look h.active roomN owed mode] at ok
      obtain ⟨m₁, run, like⟩ := SerialStep.atomic (a := { y with steps := y.steps + 1 })
        (b := { x with steps := x.steps + 1 }) h.like (alike bare) h.kept h.word (fun alone => by
          rw [List.any_eq_false]
          intro i named busy
          obtain ⟨z, hz, test⟩ := List.any_eq_true.mp busy
          have below := (everywhere h.faithful L).ordinary h.pair.inside.reaches h.endM
          obtain ⟨w, hw, hold, _⟩ := h.holding (below.index.lookup z hz)
          refine List.any_eq_false.mp alone i named
            (List.any_eq_true.mpr ⟨w, List.mem_of_find?_eq_some hw, ?_⟩)
          rw [← hold, Lineage.foundId hw]
          exact test) (h.tested mode) h.live_roots ok
      exact ⟨m₁, by rw [stepAtomic h.endM hy ly room oweM modeM]; exact run, like⟩

/-- The row of a step the strand takes in the execution above is alike at both
levels: what a row's places are is known of such steps. -/
theorem rowPair {fs : List (Frame P)} {above : Store} {evs : List RowEvent} {ctl : Control P}
    (whole : stepBy c (env.below (L + 1)) n x.id = some n') (owed : x.pending = []) (mode : x.mode = .run)
    (frames : x.frames = f :: fs)
    (row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl)
    (hy : m.strand? x.id = some y) : ∃ below, RowPair c m n os x y f above below evs ctl := by
  have b := h.between
  obtain ⟨_, _, after⟩ := b.all n' (b.reach.tail (s := .strand x.id) whole)
  obtain ⟨y', below, hy', _, rowM, roots, _, acts⟩ := outsideRow C P Q c env J T L m n n' os x.id x f fs above
    evs ctl h.faithful h.pair h.sites h.holds h.out h.live (by rw [Machine.originOf, h.look]; exact h.early) h.look
    h.active owed mode frames row whole
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  have frame := h.ok.frames f (by rw [frames]; exact List.mem_cons_self)
  exact ⟨below, row, rowM, roots, acts, Ordinary.RowLocal.ofSources
    (after.faithful.stayLocal.1 n x f fs above evs ctl ⟨b.reach, n', whole, .refl _⟩ h.mem mode owed frames row)
    b.ordinary.refs (by rw [frame.act]; exact frame.same) h.ok.copies⟩

/-- The strand's step is one below too, where neither is exhausted. -/
theorem strandStep (ok : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e)
    (whole : stepBy c (env.below (L + 1)) n x.id = some n') (room : m.exhausted (env.below L) = false)
    (level : serialKind c n (.strand x.id) = .launch → x.origin.length ≠ L ∨
      env.overlap x.origin (n.counts x.origin).sites = false) :
    ∃ m₁, stepStrand c (env.below L) m x.id = .next m₁ e ∧
      Like (Off os) (Kept L n os) (n.levelMember L) L x.id m₁ n₁ :=
  h.stepOf ok (fun _ _ _ _ _ _ owed mode frames row hy => h.rowPair whole owed mode frames row hy) room level

/-- The host's production of the strand's outcome is one below too. -/
theorem hostStep (ok : produceStep (env.below (L + 1)) n x.id = some n')
    (turn : stepInTurn (env.below L) m x.id [.host] = stepInTurn (env.below (L + 1)) n x.id [.host]) :
    ∃ m', produceStep (env.below L) m x.id = some m' ∧
      Like (Off os) (Kept L n os) (n.levelMember L) L x.id m' n' := by
  obtain ⟨y, hy, bare⟩ := h.record
  unfold produceStep at ok
  rw [h.look] at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i k dest ws next mode
  split at ok
  case isFalse => cases ok
  rename_i allowed
  split at ok
  case h_2 => cases ok
  rename_i r made
  cases ok
  obtain ⟨_, places, _⟩ := h.ok.host _ _ _ _ _ mode
  obtain ⟨m₁, run, like⟩ := (h.like.produce (hs := x.writes) (call := k) h.kept (by
    intro z hz
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp (List.of_mem_zip hz).1
    rw [← eq]
    exact h.admits (places q hq))).lower made
  have modes : ∀ mode, ({ y with mode } : Strand P).bare = ({ x with mode } : Strand P).bare := fun _ => alike bare
  have done := (like.setStrand
    (modes (.host k dest ws next (some ((env.below (L + 1)).inputs.hostOutcome x.origin k)))) rfl h.kept).commit
      [.host]
  refine ⟨_, ?_, done⟩
  have allowed' : (!y.completed && stepInTurn (env.below L) m x.id [.host]) = true := by
    rw [completedSame bare, turn]
    exact allowed
  unfold produceStep
  rw [hy]
  dsimp only
  rw [modeSame bare, mode]
  dsimp only
  rw [ite_eq_left allowed', writesSame bare, reachedSame bare, originSame bare]
  have run' : produce m x.id x.writes k ((env.below L).inputs.hostOutcome x.origin k)
      ((ws.map x.reached).zip ((env.below L).inputs.hostWrites x.origin k)) = .ok m₁ := run
  rw [run'] <;> rfl

end Mover

end

end Kernel.SerialLower

namespace Kernel

open SerialSites SerialLower in
theorem outsideStepLowers : OutsideStepLowers := by
  intro C P Q _ c env J T L m n n' os s faithful pair sites holds host out early kind step
  have all : SerialSites.Everywhere (P := P) c (env.below (L + 1)) J T := everywhere faithful _
  have reach := pair.outside.reaches
  have live : n.ended = none := by
    cases was : n.ended with
    | none => rfl
    | some w =>
      rw [endedTakesNoStep C P c (env.below (L + 1)) n s (by rw [was]; rfl)] at step
      cases step
  obtain ⟨x, look, active, idle⟩ := stepping all reach step host
  have id : x.id = s.concerns := Lineage.foundId look
  have origin : n.originOf s.concerns = x.origin := by rw [Machine.originOf, look]
  have h : Mover c env J T L m n os x :=
    ⟨faithful, pair, sites, holds, live, by rw [id]; exact look, active, fun o ho => by rw [id]; exact out o ho, idle,
      by rw [← origin]; exact early⟩
  have b := h.between
  have stays : (s.under L n).concerns = s.concerns := by
    cases s with
    | strand z =>
      have free : n.levelMember L z = false := by
        rw [← show x.id = z from id]
        exact h.kept.1
      simp [StepSource.under, free]
    | host z => rfl
    | terminate => rfl
  obtain ⟨sameOrigin, earlyM, ⟨_, room⟩, turn⟩ := serialTurnKept C P Q c env J T L m n s faithful pair
    (fun z eq => by
      subst eq
      rw [← show x.id = z from id]
      exact h.kept.1)
    ⟨x, look, active, fun ids cells next mode pending => waiting_of_clear (idle ids cells next mode pending)⟩ early
  rw [stays] at sameOrigin earlyM turn
  obtain ⟨m', stepM, like⟩ : ∃ m', stepAt c (env.below L) m s = some m' ∧
      SerialLike.Like (Off os) (Kept L n os) (n.levelMember L) L x.id m' n' := by
    cases s with
    | terminate => exact absurd rfl host
    | strand z =>
      obtain rfl : x.id = z := id
      obtain ⟨n₁, e, ok, inTurn, eq⟩ := FrameSample.stepAt_next step
      obtain ⟨m₁, run, like⟩ := h.strandStep ok step room fun launch => by
        rw [← origin]
        exact kind launch
      rw [eq]
      exact ⟨_, FrameSample.stepAt_of run ((turn e).trans inTurn), like.commit e⟩
    | host z =>
      obtain rfl : x.id = z := id
      simp only [stepAt] at step ⊢
      split at step
      case isFalse => cases step
      obtain ⟨m', run, like⟩ := h.hostStep step (turn _)
      refine ⟨m', ?_, like⟩
      have may : m.hostMay (env.below L) = true := by
        unfold Machine.hostMay
        rw [h.endM, room]
        rfl
      rw [ite_eq_left may]
      exact run
  have keeps := fun o ho => outsideKeepsOpen C P Q c env J T L n n' o s ⟨faithful, pair.outside⟩ (sites.sites o ho)
    host (out o ho) early step
  have stay := outsideKeepsBelow C P Q c env J T L m n m' os s faithful pair sites holds host out earlyM stepM
  have reach' := reach.tail step
  refine ⟨m', stepM, ⟨like.objects, like.walks, like.counts, like.history, like.ended, like.taken,
    like.recordL.trans like.recordR.symm⟩, ⟨sites.distinct, fun o ho => (keeps o ho).1, ?_⟩, ⟨?_, like.roots, ?_,
      ?_, ?_, like.members⟩⟩
  · intro st mem z member waits
    rw [like.level] at member
    cases ended : n'.ended with
    | some w =>
      have strands := (Invariants.endKeeps step live (by rw [ended]; exact Option.some_ne_none w)).1
      rw [strands] at mem
      exact sites.covers st mem z member waits
    | none =>
      have now := (all.ordinary reach' ended).index.lookup st mem
      obtain ⟨_, _, facts⟩ := all n reach
      cases mode : st.mode with
      | joining ids cells next =>
        have listed : z ∈ ids := by
          rw [mode] at waits
          exact List.contains_iff_mem.mp waits
        rcases SerialJoins.records reach step now with old | ⟨x₀, _, here, _, entered⟩ | ⟨_, _, _, never⟩ |
          ⟨run, _⟩
        · exact sites.covers st (List.mem_of_find?_eq_some old) z member waits
        · rcases entered ids cells next mode with ⟨_, kept⟩ | ⟨_, _, _, _, f, _, _, _, _, frames, _, how⟩
          · obtain ⟨o, ho, id⟩ := sites.covers x₀ (List.mem_of_find?_eq_some here) z member (by
              rw [← kept]
              exact waits)
            exact ⟨o, ho, id.trans (Lineage.foundId here)⟩
          · exfalso
            obtain ⟨k, taken, _⟩ := level_member.mp member
            rcases how with ⟨_, _, sub⟩ | ⟨_, _, _, _, _, _, new⟩
            · obtain ⟨w, hw, free⟩ := SerialChildren.contexts facts live _ x₀ here f
                (by rw [frames]; exact List.mem_cons_self) z (sub z listed)
              rw [b.state.member hw taken] at free
              cases free
            · obtain ⟨w, hw, _⟩ := b.state.taken z k taken
              rw [(new z listed).1] at hw
              cases hw
        · exact absurd mode (never ids cells next)
        · rw [run] at mode
          cases mode
      | _ =>
        rw [mode] at waits
        cases waits
  · intro o ho
    obtain ⟨r, low, roots, acts, starter⟩ := holds.sites o ho
    obtain ⟨r', low', same⟩ := (keeps o ho).2.2 r low
    have own := stay o ho
    refine ⟨r', low', fun x hx => (own.roots x hx).trans ((roots x hx).trans (same.roots x hx).symm),
      fun a ha => (own.acts a ha).trans ((acts a ha).trans (same.acts a ha).symm), ?_⟩
    rw [own.starter, same.starter]
    exact starter
  · intro a away
    have same := like.live (.binding a "") away
    have same : m'.store.acts.contains a = n'.store.acts.contains a := same
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem] at same
    exact same
  · intro t member
    rw [like.level] at member
    exact like.gone t member
  · intro t none other
    rw [like.level] at none
    exact like.strands t ⟨none, other⟩

end Kernel
