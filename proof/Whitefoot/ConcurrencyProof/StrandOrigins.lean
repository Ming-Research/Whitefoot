module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.ConcurrencyProof.ReplayEffects

/-! # What each strand of a reached machine runs in

At every machine an execution reaches, each frame of a strand runs in an
origin that strand owns (`Lineage.Owner`): the strand's id is the longest id
of a strand that prefixes the origin. So two strands never run in one origin
(`originsApart`), though one strand runs members in order in origins of their
own. Each activation a strand's frames run in, or that it still owes to
retire, exists, and no other strand drops it.

The invariant (`StrandAt`) is kept by one case split over the step function
(`own`), which says of the stepping strand's record what the walk over a
step's operations (`StepWalk`) does not carry: which activations its frames
have after the step and which the step dropped.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace StrandOrigins

open FrameStep Lineage

variable {P : Type}

/-! ## What a strand's record holds -/

/-- The activations the steps a strand owes retire. -/
def dropsOf : List Pending → List ActId
  | [] => []
  | .drop act :: ps => act :: dropsOf ps
  | .release _ _ :: ps => dropsOf ps
  | .endOfLife _ _ :: ps => dropsOf ps

theorem mem_dropsOf {act : ActId} : ∀ {ps : List Pending}, act ∈ dropsOf ps → Pending.drop act ∈ ps
  | .drop _ :: _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_dropsOf h)
  | .release _ _ :: _, h => List.mem_cons_of_mem _ (mem_dropsOf h)
  | .endOfLife _ _ :: _, h => List.mem_cons_of_mem _ (mem_dropsOf h)

theorem dropsOf_append : ∀ ps qs : List Pending, dropsOf (ps ++ qs) = dropsOf ps ++ dropsOf qs
  | [], _ => rfl
  | .drop act :: ps, qs => by
    show act :: dropsOf (ps ++ qs) = act :: (dropsOf ps ++ dropsOf qs)
    rw [dropsOf_append ps qs]
  | .release _ _ :: ps, qs => dropsOf_append ps qs
  | .endOfLife _ _ :: ps, qs => dropsOf_append ps qs

theorem dropsOf_map {α : Type} (F : α → Pending) (h : ∀ x, dropsOf [F x] = []) :
    ∀ l : List α, dropsOf (l.map F) = []
  | [] => rfl
  | x :: rest => by
    rw [List.map_cons, show F x :: rest.map F = [F x] ++ rest.map F from rfl, dropsOf_append, h,
      dropsOf_map F h rest]
    rfl

/-- The strands a mode waits to join. -/
def joined : Mode P → List StrandId
  | .joining ids _ _ => ids
  | .run => []
  | .host _ _ _ _ _ => []
  | .atomic _ _ _ _ => []

/-- The activations a strand's record holds: its frames' and those it owes to
retire. -/
def heldOf (fs : List (Frame P)) (ps : List Pending) : List ActId := fs.map Frame.act ++ dropsOf ps

/-- The strands a strand's record names: the ones its frames started and have
not joined, and the ones it is joining. -/
def kidsOf (fs : List (Frame P)) (md : Mode P) : List StrandId := fs.flatMap Frame.children ++ joined md

theorem childIds_include (st : Strand P) {i : StrandId} (hi : i ∈ kidsOf st.frames st.mode) :
    i ∈ st.childIds := by
  unfold Strand.childIds
  apply List.mem_append_left
  cases md : st.mode <;> rw [md] at hi <;> exact hi

theorem heldOf_eq {fs : List (Frame P)} {ps : List Pending} {D : List ActId} (h : dropsOf ps = D) :
    heldOf fs ps = fs.map Frame.act ++ D := by
  rw [heldOf, h]

theorem heldOf_nil {fs : List (Frame P)} {ps : List Pending} (h : dropsOf ps = []) :
    heldOf fs ps = fs.map Frame.act :=
  (heldOf_eq h).trans (List.append_nil _)

/-- Each activation is of the origin its frame runs in. -/
def Homed (fs : List (Frame P)) : Prop := ∀ f ∈ fs, f.act.1 = f.origin

/-- What a step leaves of the origins of a record's frames: they are the
activations' own where those of the frames before are, and each frame's is one
a frame before ran in or its own activation's. -/
structure Tame (xs ys : List (Frame P)) : Prop where
  homed : Homed xs → Homed ys
  ran : ∀ g ∈ ys, (∃ g' ∈ xs, g'.origin = g.origin) ∨ g.act.1 = g.origin

theorem Tame.refl (fs : List (Frame P)) : Tame fs fs := ⟨id, fun g hg => .inl ⟨g, hg, rfl⟩⟩

theorem Tame.nil {xs : List (Frame P)} : Tame xs [] := ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Tame.tail {g : Frame P} {fs : List (Frame P)} : Tame (g :: fs) fs :=
  ⟨fun h f hf => h f (List.mem_cons_of_mem _ hf), fun f hf => .inl ⟨f, List.mem_cons_of_mem _ hf, rfl⟩⟩

/-- One frame more, which runs in its activation's own origin. -/
theorem Tame.new {g : Frame P} {xs ys : List (Frame P)} (own : g.act.1 = g.origin) (h : Tame xs ys) :
    Tame xs (g :: ys) := by
  refine ⟨fun hs f hf => ?_, fun f hf => ?_⟩
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact own
    · exact h.homed hs f hf
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact .inr own
    · exact h.ran f hf

theorem Tame.append {gs xs ys : List (Frame P)} (own : ∀ g ∈ gs, g.act.1 = g.origin) (h : Tame xs ys) :
    Tame xs (gs ++ ys) := by
  induction gs with
  | nil => exact h
  | cons g gs ih =>
    exact .new (own g List.mem_cons_self) (ih fun x hx => own x (List.mem_cons_of_mem _ hx))

/-- The first frame at another point. -/
theorem Tame.here {g g' : Frame P} {fs : List (Frame P)} (act : g'.act = g.act) (org : g'.origin = g.origin) :
    Tame (g :: fs) (g' :: fs) := by
  refine ⟨fun hs f hf => ?_, fun f hf => ?_⟩
  · rcases List.mem_cons.mp hf with rfl | hf
    · rw [act, org]
      exact hs g List.mem_cons_self
    · exact hs f (List.mem_cons_of_mem _ hf)
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact .inl ⟨g, List.mem_cons_self, org.symm⟩
    · exact .inl ⟨f, List.mem_cons_of_mem _ hf, rfl⟩

/-- What the record `y` of strand `t` keeps at every machine an execution
reaches. -/
structure StrandAt (m : Machine P) (t : StrandId) (y : Strand P) : Prop where
  owner : ∀ act ∈ heldOf y.frames y.pending, Owner m t act.1
  live : ∀ act ∈ heldOf y.frames y.pending, act ∈ m.store.acts
  nodup : (heldOf y.frames y.pending).Nodup
  ran : ∀ f ∈ y.frames, Owner m t f.origin
  done : y.completed = true → heldOf y.frames y.pending = []
  kids : ∀ i ∈ kidsOf y.frames y.mode, Present m i

/-- What a step leaves of the strands' records and the activations. -/
def Everyone (m : Machine P) : Prop := ∀ t y, m.strand? t = some y → StrandAt m t y

/-- A record a strand started with: one activation, which exists. -/
structure Begun (b : Machine P) (t : StrandId) (y : Strand P) : Prop where
  frames : ∃ p, y.frames = [{ point := p, act := (t, 0), origin := t }]
  pending : y.pending = []
  mode : y.mode = .run
  completed : y.completed = false
  live : (t, 0) ∈ b.store.acts
  result : y.result = none
  /-- A member's result goes to no place: its site's join reads its copies. -/
  unbound : y.member = true → y.resultTo = none

/-- Machine `b`, built by a step from `a`, has every strand `a` has, and each
other strand it has is one that origin `o` started in the step. -/
structure Carries (o : StrandId) (a b : Machine P) : Prop where
  present : ∀ t, Present a t → Present b t
  others : ∀ t y, b.strand? t = some y → a.strand? t = some y ∨
    (Begun b t y ∧ ∃ j, (a.counts o).started ≤ j ∧ t = o ++ [j])

/-- Where an activation of `b`, built from `a` by a step of strand `s` in origin
`o`, is: among those (`L`) the strand's record holds after the step, one the
strand did not hold before it, the strand's first where it has completed
(`done`), or the first of a strand the step started. -/
def Rests (a b : Machine P) (s o : StrandId) (x : Strand P) (L : List ActId) (done : Bool)
    (act : ActId) : Prop :=
  act ∈ L ∨ (act ∈ a.store.acts ∧ act ∉ heldOf x.frames x.pending) ∨ (act = (s, 0) ∧ done = true) ∨
    ∃ j, (a.counts o).started ≤ j ∧ act = (o ++ [j], 0) ∧ Present b (o ++ [j])

/-- An activation that was there, where the record holds what it held. -/
theorem Rests.old {a b : Machine P} {s o : StrandId} {x : Strand P} {L : List ActId} {done : Bool}
    {act : ActId} (ha : act ∈ a.store.acts) (sub : act ∈ heldOf x.frames x.pending → act ∈ L) :
    Rests a b s o x L done act := by
  by_cases h : act ∈ heldOf x.frames x.pending
  · exact .inl (sub h)
  · exact .inr (.inl ⟨ha, h⟩)

/-- What a step of strand `s`, whose record at `a` was `x`, leaves at `n`, `y`
being its record there. -/
structure Moved (a n : Machine P) (s : StrandId) (x y : Strand P) : Prop where
  here : n.strand? s = some y
  live : ∀ act ∈ heldOf y.frames y.pending, act ∈ n.store.acts
  nodup : (heldOf y.frames y.pending).Nodup
  homed : Tame x.frames y.frames
  done : y.completed = true → heldOf y.frames y.pending = []
  kids : ∀ i ∈ kidsOf y.frames y.mode, Present n i
  sources : ∀ act ∈ heldOf y.frames y.pending,
    (∃ act' ∈ heldOf x.frames x.pending, act'.1 = act.1) ∨ act.1 = a.originOf s ∨
    ((∀ t, Present n t → Present a t) ∧
      ∃ j, (a.counts (a.originOf s)).started ≤ j ∧ act.1 = a.originOf s ++ [j])
  retained : ∀ t, Present a t → Present n t ∨
    (n.strand? t = none ∧ (t, 0) ∉ n.store.acts ∧
      (∀ z, a.strand? t = some z → z.completed = true) ∧
      ∀ i z, i ≠ s → n.strand? i = some z → t ∉ kidsOf z.frames z.mode)
  others : ∀ t y, t ≠ s → n.strand? t = some y → a.strand? t = some y ∨
    (Begun n t y ∧ ∃ j, (a.counts (a.originOf s)).started ≤ j ∧ t = a.originOf s ++ [j])
  dropped : ∀ act ∈ a.store.acts, act ∈ n.store.acts ∨ act ∈ heldOf x.frames x.pending ∨
    ∃ i z, act = (i, 0) ∧ a.strand? i = some z ∧ z.completed = true
  rests : ∀ act ∈ n.store.acts,
    Rests a n s (a.originOf s) x (heldOf y.frames y.pending) y.completed act

variable {a b m n : Machine P} {s o t : StrandId} {x y st : Strand P} {f f' : Frame P}
  {callers : List (Frame P)}

/-- Filtering out completed members cannot change the owner of a surviving
frame. The new bounds come from the surviving storage and frames, while
maximality only needs the inclusion of the new strand set in the old. -/
theorem Everyone.retire {g : GuardAttempt P} (all : Everyone m)
    (ready : g.canRetire m s = true) (inv : Inv (g.retire m)) : Everyone (g.retire m) := by
  have earlier : ∀ i, Present (g.retire m) i → Present m i := by
    rintro i ⟨z, hz⟩
    rw [StepWalk.strand_retire] at hz
    split at hz
    · cases hz
    · exact ⟨z, hz⟩
  intro i z hz
  have mem := List.mem_of_find?_eq_some hz
  rw [StepWalk.strand_retire] at hz
  split at hz
  · cases hz
  rename_i outside
  have safe : g.child z.id = false := by
    rw [foundId hz]
    exact Bool.eq_false_iff.mpr outside
  have old := all i z hz
  have keep : ∀ o, Owner m i o → Lineage.Reserved (g.retire m) o → Owner (g.retire m) i o :=
    fun _ own used => ⟨used, own.under, fun j hj => own.longest j (earlier j hj)⟩
  refine ⟨fun act ha => keep _ (old.owner act ha) (inv.acts act (old.live act ha)).2,
    old.live, old.nodup, fun f hf => keep _ (old.ran f hf) (inv.frames z mem f hf), old.done, ?_⟩
  intro j hj
  obtain ⟨u, hu⟩ := old.kids j hj
  exact ⟨u, (retire_child_lookup ready (List.mem_of_find?_eq_some hz) safe
    (childIds_include z hj)).trans hu⟩

/-! ## Strands and activations through the machine's operations -/

theorem strand?_same (e : n.strands = m.strands) (t : StrandId) : n.strand? t = m.strand? t := by
  unfold Machine.strand?
  rw [e]

theorem present_ids : Present m t ↔ t ∈ m.strands.map (·.id) := by
  constructor
  · rintro ⟨y, hy⟩
    exact List.mem_map.mpr ⟨y, List.mem_of_find?_eq_some hy, foundId hy⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    cases hf : m.strand? y.id with
    | some z => exact ⟨z, hf⟩
    | none =>
      have no := List.find?_eq_none.mp (show m.strands.find? (·.id == y.id) = none from hf) y hy
      simp at no

theorem present_set (b : Machine P) (st : Strand P) : Present (b.setStrand st) t ↔ Present b t := by
  rw [present_ids, present_ids, OwnStep.setStrand_ids]

/-- `n` has the strands and the activations of `m`. -/
def Calm (m n : Machine P) : Prop := n.strands = m.strands ∧ n.store.acts = m.store.acts

theorem Calm.refl (m : Machine P) : Calm m m := ⟨rfl, rfl⟩

theorem Calm.trans {u : Machine P} (h : Calm m n) (k : Calm n u) : Calm m u :=
  ⟨k.1.trans h.1, k.2.trans h.2⟩

theorem Calm.keep (h : Calm m n) {act : ActId} (ha : act ∈ m.store.acts) : act ∈ n.store.acts := by
  rw [h.2]
  exact ha

theorem carriesSame (e : b.strands = a.strands) : Carries o a b where
  present := fun t ⟨y, hy⟩ => ⟨y, (strand?_same e t).trans hy⟩
  others := fun t _ hy => .inl ((strand?_same e t).symm.trans hy)

theorem Calm.carries (h : Calm a b) : Carries o a b := carriesSame h.1

theorem calm_emit (m : Machine P) (y : StrandId) (ks : List EvKind) : Calm m (m.emit y ks) :=
  ⟨Machine.emit_strands _ _ _, by rw [Machine.emit_store]⟩

theorem calm_store {t : Store} (e : t.acts = m.store.acts) (y : StrandId) (ks : List EvKind) :
    Calm m (({ m with store := t } : Machine P).emit y ks) :=
  ⟨(Machine.emit_strands _ _ _).trans rfl, by rw [Machine.emit_store]; exact e⟩

theorem calm_setCounts (m : Machine P) (o : StrandId) (k : Counts) : Calm m (m.setCounts o k) := ⟨rfl, rfl⟩

theorem calm_noteLaunch (m : Machine P) (o : StrandId) (site : Nat) (pt : P) :
    Calm m (m.noteLaunch o site pt) := ⟨rfl, rfl⟩

theorem calm_write {y : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m y hs p v = .ok n) : Calm m n :=
  ⟨lifecycleWrite_strands ok, ReplayEffects.lifecycleWrite_acts ok⟩

theorem calm_writes {y : StrandId} {hs : List ObjId} {ps : List (Place × Held)}
    (ok : writePairs m y hs ps = .ok n) : Calm m n :=
  ⟨writePairs_strands ok, (ReplayEffects.writePairs_moves ok).1⟩

theorem calm_create {y : StrandId} {hs : List ObjId} {i : ObjId} {k : ObjKind} {w : Owned → List ObjId}
    {v : Owned} {p : Place} (ok : Kernel.create m y hs i k w v p = .ok n) : Calm m n :=
  ⟨create_strands ok, ReplayEffects.create_acts ok⟩

theorem calm_share {y : StrandId} {hs : List ObjId} {i : ObjId} {p : Place}
    (ok : Kernel.share m y hs i p = .ok n) : Calm m n :=
  ⟨OwnStep.share_strands ok, (ReplayEffects.share_moves ok).1⟩

theorem calm_begin {y : StrandId} {i : ObjId} (ok : beginStatement m y i = .ok n) : Calm m n := by
  refine ⟨OwnStep.begin_strands ok, ?_⟩
  simp only [beginStatement] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; rw [Machine.emit_store]; rfl)

theorem calm_begins {y : StrandId} {is : List ObjId} (ok : beginStatements m y is = .ok n) : Calm m n :=
  beginStatements_keeps (R := fun u => Calm m u) (fun _ kept one => kept.trans (calm_begin one)) (.refl _) ok

theorem calm_endHandle {y : StrandId} {i : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m y i r = .ok (n, ps)) : Calm m n ∧ dropsOf ps = [] := by
  refine ⟨⟨endHandle_strands ok, ?_⟩, ?_⟩ <;> simp only [endHandle] at ok
  all_goals repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; rw [Machine.emit_store]; rfl)
    | (cases ok; rfl)

theorem calm_endHandles {y : StrandId} : ∀ {is : List ObjId} {m n : Machine P} {ps : List Pending},
    endHandles m y is = .ok (n, ps) → Calm m n ∧ dropsOf ps = []
  | [], m, n, ps, ok => by
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨.refl _, rfl⟩
  | i :: is, m, n, ps, ok => by
    cases h1 : endHandle m y i none with
    | error e => simp [endHandles, h1] at ok
    | ok r1 =>
      obtain ⟨m1, p⟩ := r1
      cases h2 : endHandles m1 y is with
      | error e => simp [endHandles, h1, h2] at ok
      | ok r2 =>
        obtain ⟨m2, q⟩ := r2
        simp only [endHandles, h1, h2, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        obtain ⟨c1, d1⟩ := calm_endHandle h1
        obtain ⟨c2, d2⟩ := calm_endHandles h2
        exact ⟨c1.trans c2, by rw [dropsOf_append, d1, d2]; rfl⟩

theorem calm_complete {y : StrandId} : ∀ {is : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m y is = .ok (n, ps) → Calm m n ∧ dropsOf ps = []
  | [], m, n, ps, ok => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨.refl _, rfl⟩
  | i :: is, m, n, ps, ok => by
    cases h1 : endHandle (m.emit y [.atomicEnd i]) y i none with
    | error e => simp [completeStatement, h1] at ok
    | ok r1 =>
      obtain ⟨m1, p⟩ := r1
      cases h2 : completeStatement m1 y is with
      | error e => simp [completeStatement, h1, h2] at ok
      | ok r2 =>
        obtain ⟨m2, q⟩ := r2
        simp only [completeStatement, h1, h2, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        obtain ⟨c1, d1⟩ := calm_endHandle h1
        obtain ⟨c2, d2⟩ := calm_complete h2
        exact ⟨((calm_emit m y _).trans c1).trans c2, by rw [dropsOf_append, d1, d2]; rfl⟩

theorem calm_close {y : StrandId} {hs : List ObjId} {h d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs h d = .ok (n, ps)) : Calm m n ∧ dropsOf ps = [] := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i put
    obtain ⟨c, e⟩ := calm_endHandle ok
    exact ⟨(calm_store (put_acts put) _ _).trans c, e⟩
  · cases ok
  · cases ok

theorem calm_release {y : StrandId} {w : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release w m y p = .ok (n, ps)) : Calm m n ∧ dropsOf ps = [] := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i put
    have first := calm_store (m := m) (put_acts put) y [.access { kind := .consume, place := p }]
    repeat' split at ok
    all_goals first
      | (cases ok; exact ⟨first, rfl⟩)
      | (obtain ⟨c, e⟩ := calm_endHandles ok; exact ⟨first.trans c, e⟩)
      | (obtain ⟨c, e⟩ := calm_endHandles ok; exact ⟨(first.trans (calm_emit _ _ _)).trans c, e⟩)
  · cases ok

theorem calm_life {y : StrandId} {i : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m y i r = .ok (n, ps)) : Calm m n ∧ dropsOf ps = [] := by
  refine ⟨⟨endOfLife_strands ok, ?_⟩, ?_⟩ <;> simp only [endOfLife] at ok
  · repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok; rw [Machine.emit_store]; rfl)
      | (rename_i put
         cases ok
         rw [Machine.emit_store]
         refine (put_acts put).trans ((setRoot_acts _ _ _).trans ?_)
         rw [Machine.emit_store]
         rfl)
  · repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok; rfl)

theorem calm_reduceCell {y : StrandId} {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Calm m n := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | exact (calm_emit _ _ _).trans (calm_write ok)
    | (cases ok; exact calm_emit _ _ _)

theorem calm_reduceCells {y : StrandId} {r : StrandReach} {acts : List ActId} {cells : List Cell}
    {m n : Machine P} {i : Nat} (ok : reduceCells m y r acts i cells = .ok n) : Calm m n :=
  reduceCells_keeps (R := Calm m) ok (fun _ _ => calm_emit _ _ _)
    (fun _ _ _ _ g first => g.trans (calm_reduceCell first))

theorem calm_results {y : StrandId} {r : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, joinResults m y r ids = .ok n → Calm m n
  | [], m, n, ok => by
    simp only [joinResults, Except.ok.injEq] at ok
    rw [ok]
    exact .refl _
  | i :: is, m, n, ok => by
    simp only [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact calm_results ok
      | (rename_i hw; exact (calm_write hw).trans (calm_results ok))

theorem mem_dropAll {act : ActId} : ∀ {acts : List ActId} {m : Machine P},
    act ∈ (m.dropActivations acts).store.acts ↔ act ∈ m.store.acts ∧ act ∉ acts
  | [], m => ⟨fun h => ⟨h, by simp⟩, fun h => h.1⟩
  | act' :: acts, m => by
    show act ∈ ((m.dropActivation act').dropActivations acts).store.acts ↔ _
    rw [mem_dropAll (acts := acts) (m := m.dropActivation act')]
    show act ∈ (m.store.dropActivation act').acts ∧ act ∉ acts ↔ _
    rw [mem_drop, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨p, q⟩, r⟩ => ⟨p, q, r⟩, fun ⟨p, q, r⟩ => ⟨⟨p, q⟩, r⟩⟩

/-! ## Strands a step starts -/

theorem Begun.mono (h : Begun b t y) (keep : ∀ act ∈ b.store.acts, act ∈ n.store.acts) : Begun n t y :=
  ⟨h.frames, h.pending, h.mode, h.completed, keep _ h.live, h.result, h.unbound⟩

theorem Carries.append (h : Carries o a m) (le : (a.counts o).started ≤ (m.counts o).started)
    {z : Strand P} (strands : b.strands = m.strands ++ [z])
    (keep : ∀ act ∈ m.store.acts, act ∈ b.store.acts) (id : z.id = o ++ [(m.counts o).started])
    (begun : Begun b z.id z) : Carries o a b where
  present := by
    intro t ht
    obtain ⟨y, hy⟩ := h.present t ht
    refine ⟨y, ?_⟩
    unfold Machine.strand?
    rw [strands]
    exact find?_append_some hy
  others := by
    intro t y hy
    unfold Machine.strand? at hy
    rw [strands] at hy
    cases hf : m.strands.find? (·.id == t) with
    | some y' =>
      rw [find?_append_some hf] at hy
      cases hy
      rcases h.others t y hf with old | ⟨bg, new⟩
      · exact .inl old
      · exact .inr ⟨bg.mono keep, new⟩
    | none =>
      rw [find?_append_none hf] at hy
      have yz : y = z := List.mem_singleton.mp (List.mem_of_find?_eq_some hy)
      have tid : y.id = t := by simpa using List.find?_some hy
      subst yz
      subst tid
      exact .inr ⟨begun, _, le, id⟩

theorem startNext_acts (m : Machine P) (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    (k : Nat) (entry : P) (args : List (String × Held)) :
    (startNext m y o site cells r k entry args).store.acts =
      (o ++ [(m.counts o).started], 0) :: m.store.acts := by
  unfold startNext
  rw [Machine.emit_store]
  exact (bindArgs_roots _ _ _).1

theorem startNext_counts (m : Machine P) (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    (k : Nat) (entry : P) (args : List (String × Held)) :
    ((startNext m y o site cells r k entry args).counts o).started = (m.counts o).started + 1 := by
  unfold startNext
  rw [StepWalk.counts_emit]
  unfold startBase
  rw [StepWalk.counts_setCounts]

theorem startNext_begun (m : Machine P) (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    (k : Nat) (entry : P) (args : List (String × Held)) :
    ∃ z : Strand P, (startNext m y o site cells r k entry args).strands = m.strands ++ [z] ∧
      z.id = o ++ [(m.counts o).started] ∧ Begun (startNext m y o site cells r k entry args) z.id z := by
  have live : (o ++ [(m.counts o).started], 0) ∈ (startNext m y o site cells r k entry args).store.acts := by
    rw [startNext_acts]
    exact List.mem_cons_self
  refine ⟨{ id := o ++ [(m.counts o).started],
            frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                         origin := o ++ [(m.counts o).started] }],
            member := true, starter := y,
            redirect := (((List.range cells.length).zip cells).map fun (i, cl) =>
              (cl.places, copyPlace (o ++ [(m.counts o).started], 0) i)) ++ r.redirect,
            within := r.holding, withinReadOnly := r.readOnly }, ?_, ?_, ?_⟩
  · unfold startNext
    rw [Machine.emit_strands]
    rfl
  · rfl
  · exact ⟨⟨entry, rfl⟩, rfl, rfl, rfl, live, rfl, fun _ => rfl⟩

theorem present_append {z : Strand P} (strands : b.strands = m.strands ++ [z]) :
    (∀ t, Present m t → Present b t) ∧ Present b z.id := by
  constructor
  · intro t ht
    rw [present_ids] at ht ⊢
    rw [strands, List.map_append]
    exact List.mem_append_left _ ht
  · rw [present_ids, strands, List.map_append]
    exact List.mem_append_right _ (by simp)

theorem launched (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Carries o a m →
      (a.counts o).started ≤ (m.counts o).started →
      Carries o a (startMembers m y o site cells r k entries).1 ∧
      (∀ act ∈ m.store.acts, act ∈ (startMembers m y o site cells r k entries).1.store.acts) ∧
      (∀ t, Present m t → Present (startMembers m y o site cells r k entries).1 t) ∧
      ∀ i ∈ (startMembers m y o site cells r k entries).2,
        Present (startMembers m y o site cells r k entries).1 i
  | [], _, _, h, _ => ⟨h, fun _ ha => ha, fun _ ht => ht, fun _ hi => by cases hi⟩
  | (entry, args) :: rest, m, k, h, le => by
    obtain ⟨z, strands, id, begun⟩ := startNext_begun m y o site cells r k entry args
    have keep : ∀ act ∈ m.store.acts, act ∈ (startNext m y o site cells r k entry args).store.acts := by
      intro act ha
      rw [startNext_acts]
      exact List.mem_cons_of_mem _ ha
    have count := startNext_counts m y o site cells r k entry args
    obtain ⟨old, new⟩ := present_append strands
    obtain ⟨c, acts, pres, ids⟩ := launched y o site cells r rest
      (startNext m y o site cells r k entry args) (k + 1) (h.append le strands keep id begun) (by omega)
    rw [startMembers_cons]
    refine ⟨c, fun act ha => acts act (keep act ha), fun t ht => pres t (old t ht), ?_⟩
    intro i hi
    have hi' : i ∈ (o ++ [(m.counts o).started]) ::
        (startMembers (startNext m y o site cells r k entry args) y o site cells r (k + 1) rest).2 := hi
    rcases List.mem_cons.mp hi' with rfl | hi'
    · exact pres _ (id ▸ new)
    · exact ids i hi'

/-- An activation a launch leaves was there or is the first of a member it
started. -/
theorem launched_acts (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      ∀ act ∈ (startMembers m y o site cells r k entries).1.store.acts, act ∈ m.store.acts ∨
        ∃ j, (m.counts o).started ≤ j ∧ act = (o ++ [j], 0) ∧
          Present (startMembers m y o site cells r k entries).1 (o ++ [j])
  | [], _, _, _, ha => .inl ha
  | (entry, args) :: rest, m, k, act, ha => by
    rw [startMembers_cons] at ha ⊢
    have count := startNext_counts m y o site cells r k entry args
    rcases launched_acts y o site cells r rest _ (k + 1) act ha with h | ⟨j, le, eq, here⟩
    · rw [startNext_acts] at h
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨z, strands, id, _⟩ := startNext_begun m y o site cells r k entry args
        refine .inr ⟨_, Nat.le_refl _, rfl, ?_⟩
        exact (launched (a := startNext m y o site cells r k entry args) y o site cells r rest _ (k + 1)
          (carriesSame rfl) (Nat.le_refl _)).2.2.1 _ (id ▸ (present_append strands).2)
      · exact .inl h
    · exact .inr ⟨j, by omega, eq, here⟩

/-! ## A step of the stepping strand -/

/-- The record a step sets, over the machine it built before, `L` being the
activations the record holds. -/
theorem settle (hs : a.strand? s = some x) (ho : a.originOf s = o) (c : Carries o a b) (hid : st.id = s)
    {L : List ActId} (held : heldOf st.frames st.pending = L)
    (live : ∀ act ∈ L, act ∈ b.store.acts) (nodup : L.Nodup) (homed : Tame x.frames st.frames)
    (done : st.completed = true → L = []) (kids : ∀ i ∈ kidsOf st.frames st.mode, Present b i)
    (sources : ∀ act ∈ L, (∃ act' ∈ heldOf x.frames x.pending, act'.1 = act.1) ∨ act.1 = o ∨
      ((∀ t, Present b t → Present a t) ∧ ∃ j, (a.counts o).started ≤ j ∧ act.1 = o ++ [j]))
    (dropped : ∀ act ∈ a.store.acts, act ∈ b.store.acts ∨ act ∈ heldOf x.frames x.pending ∨
      ∃ i z, act = (i, 0) ∧ a.strand? i = some z ∧ z.completed = true)
    (rests : ∀ act ∈ b.store.acts, Rests a b s o x L st.completed act) :
    Moved a (b.setStrand st) s x st := by
  subst ho
  subst held
  exact {
    here := by
      obtain ⟨y, hy⟩ := c.present s ⟨x, hs⟩
      exact strand?_setStrand_self b hid hy
    live := live
    nodup := nodup
    homed := homed
    done := done
    kids := fun i hi => (present_set b st).mpr (kids i hi)
    sources := fun act ha => (sources act ha).imp id (.imp id fun ⟨same, new⟩ =>
      ⟨fun t ht => same t ((present_set b st).mp ht), new⟩)
    retained := fun t ht => .inl ((present_set b st).mpr (c.present t ht))
    others := by
      intro t y ne hy
      rw [strand?_setStrand_other b (by rw [hid]; exact ne)] at hy
      rcases c.others t y hy with old | ⟨bg, new⟩
      · exact .inl old
      · exact .inr ⟨⟨bg.frames, bg.pending, bg.mode, bg.completed, bg.live, bg.result, bg.unbound⟩, new⟩
    dropped := dropped
    rests := fun act ha => (rests act ha).imp id (.imp id (.imp id fun ⟨j, le, eq, here⟩ =>
      ⟨j, le, eq, (present_set b st).mpr here⟩)) }

/-- A step that sets no record. -/
theorem still (w : StrandAt a s x) (hs : a.strand? s = some x) (k : Calm a n) : Moved a n s x x where
  here := (strand?_same k.1 s).trans hs
  live := fun act ha => k.keep (w.live act ha)
  nodup := w.nodup
  homed := .refl _
  done := w.done
  kids := fun i hi => (k.carries (o := s)).present i (w.kids i hi)
  sources := fun act ha => .inl ⟨act, ha, rfl⟩
  retained := fun t ht => .inl ((k.carries (o := s)).present t ht)
  others := fun t _ _ hy => .inl ((strand?_same k.1 t).symm.trans hy)
  dropped := fun _ ha => .inl (k.keep ha)
  rests := fun act ha => .old (by rw [← k.2]; exact ha) id

/-- A step after which the strand's record holds what it held. -/
theorem same (w : StrandAt a s x) (hs : a.strand? s = some x) (active : x.completed = false)
    (k : Calm a b) (hid : st.id = s) (held : heldOf st.frames st.pending = heldOf x.frames x.pending)
    (homed : Tame x.frames st.frames) (done : st.completed = x.completed)
    (kids : ∀ i ∈ kidsOf st.frames st.mode, i ∈ kidsOf x.frames x.mode) :
    Moved a (b.setStrand st) s x st := by
  refine settle hs rfl k.carries hid held (fun act ha => k.keep (w.live act ha)) w.nodup homed ?_ ?_
    (fun act ha => .inl ⟨act, ha, rfl⟩) (fun _ ha => .inl (k.keep ha))
    (fun act ha => .old (by rw [← k.2]; exact ha) id)
  · intro h
    rw [done, active] at h
    cases h
  · exact fun i hi => (k.carries (o := s)).present i (w.kids i (kids i hi))

/-- What a strand about to run a row of its frame `f` holds. -/
structure Front (a : Machine P) (s : StrandId) (x : Strand P) (f : Frame P) (callers : List (Frame P)) :
    Prop where
  found : a.strand? s = some x
  held : heldOf x.frames x.pending = f.act :: callers.map Frame.act
  nodup : (f.act :: callers.map Frame.act).Nodup
  live : ∀ act ∈ f.act :: callers.map Frame.act, act ∈ a.store.acts
  frames : x.frames = f :: callers
  children : ∀ i ∈ f.children, Present a i
  kids : ∀ i ∈ callers.flatMap Frame.children, Present a i
  origin : a.originOf s = f.origin
  known : ∀ act ∈ a.store.acts, Allocated a act

theorem front (inv : Inv a) (g : StrandAt a s x) (hs : a.strand? s = some x) (e : x.frames = f :: callers)
    (owed : x.pending = []) : Front a s x f callers := by
  have held : heldOf x.frames x.pending = f.act :: callers.map Frame.act := by
    rw [e, owed]
    exact heldOf_nil rfl
  have nodup := g.nodup
  have live := g.live
  have kids := g.kids
  rw [held] at nodup live
  rw [e] at kids
  refine ⟨hs, held, nodup, live, e, ?_, ?_, ?_, fun act ha => inv.acts act ha⟩
  · intro i hi
    exact kids i (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, List.mem_cons_self, hi⟩))
  · intro i hi
    obtain ⟨h, hh, hi⟩ := List.mem_flatMap.mp hi
    exact kids i (List.mem_append_left _ (List.mem_flatMap.mpr ⟨h, List.mem_cons_of_mem _ hh, hi⟩))
  · simp only [Machine.originOf, hs, Strand.origin, e]

theorem homed_cons {fs : List (Frame P)} (h : f.act.1 = f.origin) (hs : Homed fs) : Homed (f :: fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h
  · exact hs g hg

theorem kids_cons {fs : List (Frame P)} {md : Mode P} {i : StrandId} (h : i ∈ kidsOf (f :: fs) md) :
    i ∈ f.children ++ joined md ∨ i ∈ fs.flatMap Frame.children := by
  rcases List.mem_append.mp h with h | h
  · rw [List.flatMap_cons] at h
    rcases List.mem_append.mp h with h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inr h
  · exact .inl (List.mem_append_right _ h)

/-- A mode that joins nothing adds no strand. -/
theorem idle {l : List StrandId} {md : Mode P} (hm : joined md = []) {i : StrandId} (h : i ∈ l ++ joined md) :
    i ∈ l := by
  rw [hm, List.append_nil] at h
  exact h

theorem notDone {q : Prop} (active : st.completed = false) (h : st.completed = true) : q := by
  rw [active] at h
  cases h

/-- A step that keeps the running frame's activation and drops none. -/
theorem Front.here (g : Front a s x f callers) (c : Carries f.origin a b)
    (acts : ∀ act ∈ a.store.acts, act ∈ b.store.acts) (hid : st.id = s) (fr : st.frames = f' :: callers)
    (act : f'.act = f.act) (org : f'.origin = f.origin) (dr : dropsOf st.pending = [])
    (active : st.completed = false) (kids : ∀ i ∈ f'.children ++ joined st.mode, Present b i)
    (news : ∀ act ∈ b.store.acts, act ∈ a.store.acts ∨
      ∃ j, (a.counts f.origin).started ≤ j ∧ act = (f.origin ++ [j], 0) ∧ Present b (f.origin ++ [j])) :
    Moved a (b.setStrand st) s x st := by
  have held : heldOf st.frames st.pending = f.act :: callers.map Frame.act := by
    rw [heldOf_nil dr, fr, List.map_cons, act]
  refine settle g.found g.origin c hid held (fun act ha => acts act (g.live act ha)) g.nodup ?_
    (notDone active) ?_ ?_ (fun _ ha => .inl (acts _ ha))
    (fun act ha => (news act ha).elim (fun h => .old h fun hx => by rw [← g.held]; exact hx)
      fun h => .inr (.inr (.inr h)))
  · rw [fr, g.frames]
    exact .here act org
  · intro i hi
    rw [fr] at hi
    rcases kids_cons hi with hi | hi
    · exact kids i hi
    · exact c.present i (g.kids i hi)
  · intro act ha
    exact .inl ⟨act, by rw [g.held]; exact ha, rfl⟩

theorem Front.calm (g : Front a s x f callers) (k : Calm a b) (hid : st.id = s) (fr : st.frames = f' :: callers)
    (act : f'.act = f.act) (org : f'.origin = f.origin) (dr : dropsOf st.pending = [])
    (active : st.completed = false) (kids : ∀ i ∈ f'.children ++ joined st.mode, i ∈ f.children) :
    Moved a (b.setStrand st) s x st :=
  g.here k.carries (fun _ ha => k.keep ha) hid fr act org dr active
    (fun i hi => (k.carries (o := s)).present i (g.children i (kids i hi)))
    fun act ha => .inl (by rw [← k.2]; exact ha)

/-- An activation `a` has not numbered is none the strand holds. -/
theorem Front.new (g : Front a s x f callers) {act : ActId} (fresh : ¬ Allocated a act) :
    act ∉ f.act :: callers.map Frame.act :=
  fun h => fresh (g.known act (g.live act h))

/-- The machine a call or a self-tail transfer begins its activation in. -/
def begun (m : Machine P) (y o : StrandId) (args : List (String × Held)) : Machine P :=
  (({ m with store := bindArgs m.store (o, (m.counts o).acts) args } : Machine P).emit y
    (bindEvents (o, (m.counts o).acts) args)).setCounts o { m.counts o with acts := (m.counts o).acts + 1 }

theorem begun_facts (m : Machine P) (y o : StrandId) (args : List (String × Held)) :
    (begun m y o args).strands = m.strands ∧
      (begun m y o args).store.acts = (o, (m.counts o).acts) :: m.store.acts := by
  refine ⟨?_, ?_⟩
  · show (Machine.emit _ _ _).strands = _
    rw [Machine.emit_strands]
  · show (Machine.emit _ _ _).store.acts = _
    rw [Machine.emit_store]
    exact (bindArgs_roots _ _ _).1

/-- A call: one activation more, above the caller's. -/
theorem Front.call (g : Front a s x f callers) (rel : FrameStep.Rel s a m) (k : Calm a m) (y : StrandId)
    (args : List (String × Held)) (hid : st.id = s)
    {fr' : Frame P} (frames : st.frames = fr' :: f' :: callers)
    (act : fr'.act = (f.origin, (m.counts f.origin).acts)) (org : fr'.origin = f.origin)
    (none : fr'.children = []) (act' : f'.act = f.act) (org' : f'.origin = f.origin)
    (ch : f'.children = f.children) (dr : dropsOf st.pending = []) (md : joined st.mode = [])
    (active : st.completed = false) : Moved a ((begun m y f.origin args).setStrand st) s x st := by
  obtain ⟨strands, acts⟩ := begun_facts m y f.origin args
  have fresh := g.new (rel.allocCall f.origin)
  have keep : ∀ act ∈ a.store.acts, act ∈ (begun m y f.origin args).store.acts := fun act ha => by
    rw [acts, k.2]
    exact List.mem_cons_of_mem _ ha
  refine settle g.found g.origin (carriesSame (strands.trans k.1)) hid
    (L := (f.origin, (m.counts f.origin).acts) :: f.act :: callers.map Frame.act) ?_ ?_
    (List.nodup_cons.mpr ⟨fresh, g.nodup⟩) ?_ (notDone active) ?_ ?_ (fun _ ha => .inl (keep _ ha)) ?rests
  · rw [heldOf_nil dr, frames, List.map_cons, List.map_cons, act, act']
  · intro act ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [acts]
      exact List.mem_cons_self
    · exact keep _ (g.live act ha)
  · rw [frames, g.frames]
    exact .new (by rw [act, org]) (.here act' org')
  · intro i hi
    refine (carriesSame (o := s) (strands.trans k.1)).present i ?_
    rw [frames] at hi
    rcases kids_cons hi with hi | hi
    · have hi := idle md hi
      rw [none] at hi
      cases hi
    · rw [List.flatMap_cons, ch] at hi
      rcases List.mem_append.mp hi with hi | hi
      · exact g.children i hi
      · exact g.kids i hi
  · intro act ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inr (.inl rfl)
    · exact .inl ⟨act, by rw [g.held]; exact ha, rfl⟩
  case rests =>
    intro act ha
    rw [acts, k.2] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl List.mem_cons_self
    · exact .old ha fun hx => List.mem_cons_of_mem _ (by rw [← g.held]; exact hx)

/-- A self-tail transfer: one activation in the place of the running one,
which the strand then owes to retire. -/
theorem Front.tail (g : Front a s x f callers) (rel : FrameStep.Rel s a m) (k : Calm a m) (y : StrandId)
    (args : List (String × Held)) (hid : st.id = s)
    {fr' : Frame P} (frames : st.frames = fr' :: callers)
    (act : fr'.act = (f.origin, (m.counts f.origin).acts)) (org : fr'.origin = f.origin)
    (none : fr'.children = []) (dr : dropsOf st.pending = [f.act]) (md : joined st.mode = [])
    (active : st.completed = false) : Moved a ((begun m y f.origin args).setStrand st) s x st := by
  obtain ⟨strands, acts⟩ := begun_facts m y f.origin args
  have fresh := g.new (rel.allocCall f.origin)
  have keep : ∀ act ∈ a.store.acts, act ∈ (begun m y f.origin args).store.acts := fun act ha => by
    rw [acts, k.2]
    exact List.mem_cons_of_mem _ ha
  have mem : ∀ act, act ∈ callers.map Frame.act ++ [f.act] → act ∈ f.act :: callers.map Frame.act := by
    intro act h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_cons_of_mem _ h
    · rw [List.mem_singleton.mp h]
      exact List.mem_cons_self
  refine settle g.found g.origin (carriesSame (strands.trans k.1)) hid
    (L := (f.origin, (m.counts f.origin).acts) :: (callers.map Frame.act ++ [f.act])) ?_ ?_ ?_ ?_
    (notDone active) ?_ ?_ (fun _ ha => .inl (keep _ ha)) ?rests
  · rw [heldOf_eq dr, frames, List.map_cons, act]
    rfl
  · intro act ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [acts]
      exact List.mem_cons_self
    · exact keep _ (g.live act (mem act ha))
  · refine List.nodup_cons.mpr ⟨fun h => fresh (mem _ h), ?_⟩
    have old := List.nodup_cons.mp g.nodup
    refine List.nodup_append.mpr ⟨old.2, by simp, ?_⟩
    intro u hu v hv eq
    rw [List.mem_singleton.mp hv] at eq
    exact old.1 (eq ▸ hu)
  · rw [frames, g.frames]
    exact .new (by rw [act, org]) .tail
  · intro i hi
    refine (carriesSame (o := s) (strands.trans k.1)).present i ?_
    rw [frames] at hi
    rcases kids_cons hi with hi | hi
    · have hi := idle md hi
      rw [none] at hi
      cases hi
    · exact g.kids i hi
  · intro act ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inr (.inl rfl)
    · exact .inl ⟨act, by rw [g.held]; exact mem act ha, rfl⟩
  case rests =>
    intro act ha
    rw [acts, k.2] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl List.mem_cons_self
    · refine .old ha fun hx => List.mem_cons_of_mem _ ?_
      rw [g.held] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ hx

/-- The activations a machine has after the running one ends. -/
theorem Front.leaves (g : Front a s x f callers) (k : Calm a m) : ∀ act ∈ a.store.acts,
    act ∈ (m.dropActivation f.act).store.acts ∨ act ∈ heldOf x.frames x.pending := by
  intro act ha
  by_cases eq : act = f.act
  · exact .inr (by rw [g.held, eq]; exact List.mem_cons_self)
  · exact .inl (mem_drop.mpr ⟨k.keep ha, eq⟩)

/-- A return to the caller. -/
theorem Front.pop {h : Frame P} {rest : List (Frame P)} (g : Front a s x f (h :: rest)) (k : Calm a m)
    (w : Calm (m.dropActivation f.act) b) (hid : st.id = s) (frames : st.frames = h :: rest)
    (dr : dropsOf st.pending = []) (md : joined st.mode = []) (active : st.completed = false) :
    Moved a (b.setStrand st) s x st := by
  have strands : b.strands = a.strands := w.1.trans k.1
  refine settle g.found g.origin (carriesSame strands) hid
    (L := (h :: rest).map Frame.act) (by rw [heldOf_nil dr, frames]) ?_ (List.nodup_cons.mp g.nodup).2
    (by rw [frames, g.frames]; exact .tail) (notDone active) ?_ ?_ ?_ ?_
  · intro act ha
    have ne : act ≠ f.act := fun eq => (List.nodup_cons.mp g.nodup).1 (eq ▸ ha)
    exact w.keep (mem_drop.mpr ⟨k.keep (g.live act (List.mem_cons_of_mem _ ha)), ne⟩)
  · intro i hi
    rw [frames] at hi
    refine (carriesSame (o := s) strands).present i (g.kids i (idle md hi))
  · intro act ha
    exact .inl ⟨act, by rw [g.held]; exact List.mem_cons_of_mem _ ha, rfl⟩
  · intro act ha
    rcases g.leaves k act ha with h | h
    · exact .inl (w.keep h)
    · exact .inr (.inl h)
  · intro act ha
    rw [w.2] at ha
    obtain ⟨there, ne⟩ := mem_drop.mp ha
    refine .old (by rw [← k.2]; exact there) fun hx => ?_
    rw [g.held] at hx
    exact (List.mem_cons.mp hx).resolve_left ne

/-- A strand's last return, whose result nothing is owed for. -/
theorem Front.last (g : Front a s x f []) (k : Calm a m) {y : StrandId} (same : y = s)
    (hid : st.id = s) (frames : st.frames = []) (dr : dropsOf st.pending = [])
    (md : joined st.mode = []) (over : st.completed = true) : Moved a ((m.lastReturn y f.act).setStrand st) s x st := by
  have strands : (m.lastReturn y f.act).strands = a.strands :=
    (Machine.lastReturn_strands m y f.act).trans k.1
  refine settle g.found g.origin (carriesSame strands) hid (L := []) (by rw [heldOf_nil dr, frames]; rfl)
    (fun _ h => by cases h) List.nodup_nil (by rw [frames]; exact .nil) (fun _ => rfl) ?_
    (fun _ h => by cases h) ?_ ?_
  · intro i hi
    rw [frames] at hi
    have hi : i ∈ ([] : List StrandId) := idle md hi
    cases hi
  · intro act ha
    rcases Machine.lastReturn_cases m y f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
    · exact .inl (k.keep ha)
    · rcases g.leaves (k.trans (calm_emit m y (activationEnd m f.act))) act ha with h | h
      · exact .inl h
      · exact .inr (.inl h)
  · intro act ha
    have only : act ∈ heldOf x.frames x.pending → act = f.act := fun hx => by
      rw [g.held] at hx
      exact List.mem_singleton.mp hx
    rcases Machine.lastReturn_cases m y f.act with ⟨first, eq⟩ | ⟨_, eq⟩ <;> rw [eq] at ha
    · by_cases mine : act = f.act
      · exact .inr (.inr (.inl ⟨by rw [mine, first, same], over⟩))
      · exact .inr (.inl ⟨by rw [← k.2]; exact ha, fun hx => mine (only hx)⟩)
    · obtain ⟨there, ne⟩ := mem_drop.mp ha
      rw [(k.trans (calm_emit m y (activationEnd m f.act))).2] at there
      exact .inr (.inl ⟨there, fun hx => ne (only hx)⟩)

/-- A strand's last return, whose result it owes to release and whose
activation it then owes to retire. -/
theorem Front.discard (g : Front a s x f []) (k : Calm a b) (hid : st.id = s)
    (frames : st.frames = []) (dr : dropsOf st.pending = [f.act]) (md : joined st.mode = [])
    (active : st.completed = false) : Moved a (b.setStrand st) s x st := by
  refine settle g.found g.origin k.carries hid (L := [f.act]) (by rw [heldOf_eq dr, frames]; rfl) ?_
    (by simp) (by rw [frames]; exact .nil) (notDone active) ?_ ?_ (fun _ ha => .inl (k.keep ha))
    (fun act ha => .old (by rw [← k.2]; exact ha) fun hx => by rw [g.held] at hx; exact hx)
  · intro act ha
    rw [List.mem_singleton.mp ha]
    exact k.keep (g.live _ List.mem_cons_self)
  · intro i hi
    rw [frames] at hi
    have hi : i ∈ ([] : List StrandId) := idle md hi
    cases hi
  · intro act ha
    rw [List.mem_singleton.mp ha]
    exact .inl ⟨f.act, by rw [g.held]; exact List.mem_cons_self, rfl⟩

/-- The machine a start begins the context in. -/
def startOne (m : Machine P) (y o : StrandId) (entry : P) (args : List (String × Held)) (dest : Option Place)
    (walk : Option (Owned → List ObjId)) : Machine P :=
  (({ m with
        store := bindArgs m.store (o ++ [(m.counts o).started], 0) args,
        strands := m.strands ++
          [{ id := o ++ [(m.counts o).started],
             frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                          origin := o ++ [(m.counts o).started] }],
             resultTo := dest, resultRelease := walk }] } : Machine P).setCounts o
    { m.counts o with started := (m.counts o).started + 1 }).emit y
    (.start (o ++ [(m.counts o).started]) :: bindEvents (o ++ [(m.counts o).started], 0) args)

theorem startOne_acts (m : Machine P) (y o : StrandId) (entry : P) (args : List (String × Held))
    (dest : Option Place) (walk : Option (Owned → List ObjId)) :
    (startOne m y o entry args dest walk).store.acts = (o ++ [(m.counts o).started], 0) :: m.store.acts := by
  unfold startOne
  rw [Machine.emit_store]
  exact (bindArgs_roots _ _ _).1

theorem startOne_facts (m : Machine P) (y o : StrandId) (entry : P) (args : List (String × Held))
    (dest : Option Place) (walk : Option (Owned → List ObjId)) :
    (∀ act ∈ m.store.acts, act ∈ (startOne m y o entry args dest walk).store.acts) ∧
    ∃ z : Strand P, (startOne m y o entry args dest walk).strands = m.strands ++ [z] ∧
      z.id = o ++ [(m.counts o).started] ∧ Begun (startOne m y o entry args dest walk) z.id z := by
  have acts := startOne_acts m y o entry args dest walk
  refine ⟨fun act ha => by rw [acts]; exact List.mem_cons_of_mem _ ha,
    { id := o ++ [(m.counts o).started],
      frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                   origin := o ++ [(m.counts o).started] }],
      resultTo := dest, resultRelease := walk }, ?_, ?_, ?_⟩
  · unfold startOne
    rw [Machine.emit_strands]
    rfl
  · rfl
  · exact ⟨⟨entry, rfl⟩, rfl, rfl, rfl, (by rw [acts]; exact List.mem_cons_self), rfl,
      fun h => (by cases h)⟩

/-- The members an overlap site runs in order: their activations are new and
exist, and they are numbered from the origin's count of starts. -/
theorem ordered (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      (∀ act ∈ m.store.acts, act ∈ (inOrderMembers m o site i entries).1.store.acts) ∧
      (((inOrderMembers m o site i entries).2.map Frame.act).Nodup) ∧
      ∀ g ∈ (inOrderMembers m o site i entries).2,
        g.act ∈ (inOrderMembers m o site i entries).1.store.acts ∧ g.act.1 = g.origin ∧ g.children = [] ∧
        ∃ j, (m.counts o).started ≤ j ∧ g.act = (o ++ [j], 0)
  | [], m, i => ⟨fun _ ha => ha, List.nodup_nil, by intro g hg; simp [inOrderMembers] at hg⟩
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    dsimp only
    obtain ⟨keep, nd, each⟩ := ordered o site rest (inOrderNext m o site i args) (i + 1)
    have next : ((inOrderNext m o site i args).counts o).started = (m.counts o).started + 1 := by
      simp only [inOrderNext, StepWalk.counts_setCounts]
    have acts : (inOrderNext m o site i args).store.acts = (o ++ [(m.counts o).started], 0) :: m.store.acts :=
      (bindArgs_roots _ _ _).1
    refine ⟨fun act ha => keep act (by rw [acts]; exact List.mem_cons_of_mem _ ha), ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun mem => ?_, nd⟩
      obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
      obtain ⟨_, _, _, j, le, eq'⟩ := each g hg
      have same := (Prod.mk.inj (eq'.symm.trans eq)).1
      have := (sameEdge same).2
      omega
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨keep _ (by rw [acts]; exact List.mem_cons_self), rfl, rfl, _, Nat.le_refl _, rfl⟩
      · obtain ⟨p, q, c, j, le, eq⟩ := each g hg
        exact ⟨p, q, c, j, by omega, eq⟩

/-- An overlap site whose members run in order, above the frame that reached
it. -/
theorem Front.inOrder (g : Front a s x f callers) (k : Calm a m)
    (le : (a.counts f.origin).started ≤ (m.counts f.origin).started) (site : Nat)
    (entries : List (P × List (String × Held))) (w : Calm (inOrderMembers m f.origin site 0 entries).1 b)
    (hid : st.id = s) (frames : st.frames = (inOrderMembers m f.origin site 0 entries).2 ++ f' :: callers)
    (act : f'.act = f.act) (org : f'.origin = f.origin) (ch : f'.children = f.children)
    (dr : dropsOf st.pending = []) (md : joined st.mode = []) (active : st.completed = false) :
    Moved a (b.setStrand st) s x st := by
  obtain ⟨keep, nd, each⟩ := ordered f.origin site entries m 0
  have strands : b.strands = a.strands :=
    w.1.trans ((OwnStep.inOrderMembers_strands f.origin site entries m 0).trans k.1)
  have kept : ∀ act ∈ a.store.acts, act ∈ b.store.acts := fun act ha => w.keep (keep act (k.keep ha))
  have numbered : ∀ act ∈ (inOrderMembers m f.origin site 0 entries).2.map Frame.act,
      act ∈ b.store.acts ∧ ∃ j, (a.counts f.origin).started ≤ j ∧ act = (f.origin ++ [j], 0) := by
    intro act ha
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p, _, _, j, l, e⟩ := each h hh
    exact ⟨w.keep p, j, Nat.le_trans le l, e⟩
  refine settle g.found g.origin (carriesSame strands) hid
    (L := (inOrderMembers m f.origin site 0 entries).2.map Frame.act ++ f.act :: callers.map Frame.act)
    ?_ ?_ ?_ ?_ (notDone active) ?_ ?_ (fun _ ha => .inl (kept _ ha)) ?rests
  · rw [heldOf_nil dr, frames, List.map_append, List.map_cons, act]
  · intro act ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (numbered act ha).1
    · exact kept act (g.live act ha)
  · refine List.nodup_append.mpr ⟨nd, g.nodup, ?_⟩
    intro u hu v hv eq
    obtain ⟨_, j, l, e⟩ := numbered u hu
    refine g.new (act := v) ?_ hv
    rw [← eq, e]
    intro al
    have lt : j < (a.counts f.origin).started := al.2 f.origin j (List.prefix_refl _)
    omega
  · rw [frames, g.frames]
    exact .append (fun h hh => (each h hh).2.1) (.here act org)
  · intro i hi
    refine (carriesSame (o := s) strands).present i ?_
    rw [frames] at hi
    have hi := idle md hi
    rw [List.flatMap_append] at hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨h, hh, hi⟩ := List.mem_flatMap.mp hi
      rw [(each h hh).2.2.1] at hi
      cases hi
    · rw [List.flatMap_cons, ch] at hi
      rcases List.mem_append.mp hi with hi | hi
      · exact g.children i hi
      · exact g.kids i hi
  · intro act ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨_, j, l, e⟩ := numbered act ha
      exact .inr (.inr ⟨fun t ht => (carriesSame (o := s) strands.symm).present t ht, j, l, by rw [e]⟩)
    · exact .inl ⟨act, by rw [g.held]; exact ha, rfl⟩
  case rests =>
    intro act ha
    rw [w.2] at ha
    rcases (ReplayEffects.inOrder_acts f.origin site entries m 0 act).mp ha with h | h
    · exact .old (by rw [← k.2]; exact h) fun hx => List.mem_append_right _ (by rw [← g.held]; exact hx)
    · exact .inl (List.mem_append_left _ h)

theorem Front.retry {g : GuardAttempt P} (front : Front a s x f callers)
    (saved : x.attempt = some g)
    (acts : callers.map Frame.act = g.frames.map Frame.act)
    (origins : callers.map Frame.origin = g.frames.map Frame.origin)
    (k : Calm a m) (w : Calm (m.dropActivation f.act) b)
    (ready : g.canRetire b s = true) (hid : y.id = s) (frames : y.frames = g.frames)
    (dr : dropsOf y.pending = []) (md : joined y.mode = []) (active : y.completed = false) :
    Moved a ((g.retire b).setStrand y) s x y := by
  have strands : b.strands = a.strands := w.1.trans k.1
  have found := (strand?_same strands s).trans front.found
  have outside : g.child s = false := by
    simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
    exact ready.1.1.1.2
  have keep : (g.retire b).strand? s = some x := by
    rw [StepWalk.strand_retire, outside]
    exact found
  have held : heldOf y.frames y.pending = callers.map Frame.act := by
    rw [heldOf_nil dr, frames, acts]
  have old (i : StrandId) (ne : i ≠ s) :
      ((g.retire b).setStrand y).strand? i = if g.child i then none else a.strand? i := by
    rw [strand?_setStrand_other _ (by rwa [hid]), StepWalk.strand_retire, strand?_same strands]
  have safe : g.child x.id = false := by rw [foundId found, outside]
  refine ⟨strand?_setStrand_self _ hid keep, ?_, by rw [held]; exact (List.nodup_cons.mp front.nodup).2,
    ?_, notDone active, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro act ha
    rw [held] at ha
    have ne : act ≠ f.act := fun eq => (List.nodup_cons.mp front.nodup).1 (eq ▸ ha)
    exact w.keep (mem_drop.mpr ⟨k.keep (front.live act (List.mem_cons_of_mem _ ha)), ne⟩)
  · rw [frames]
    constructor
    · intro home
      have eq : callers.map (fun z => z.act.1) = callers.map Frame.origin := by
        exact List.map_congr_left fun z hz => home z (by rw [front.frames]; exact List.mem_cons_of_mem _ hz)
      have eq' := congrArg (List.map (fun a : ActId => a.1)) acts
      simp only [List.map_map, Function.comp_def] at eq'
      rw [eq, origins] at eq'
      exact fun z hz => (List.map_inj_left.mp eq'.symm) z hz
    · intro z hz
      have mem := List.mem_map_of_mem (f := Frame.origin) hz
      rw [← origins] at mem
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
      exact .inl ⟨p, by rw [front.frames]; exact List.mem_cons_of_mem _ hp, eq⟩
  · intro i hi
    rw [kidsOf, md, List.append_nil, frames] at hi
    have named := retire_saved_child ready (List.mem_of_find?_eq_some found) safe saved hi
    have prior := front.kids i
    rw [front.frames, List.flatMap_cons] at named
    obtain ⟨z, hz⟩ := (List.mem_append.mp named).elim (front.children i) prior
    apply (present_set _ _).mpr
    refine ⟨z, ?_⟩
    rw [retire_child_lookup ready (List.mem_of_find?_eq_some found) safe
      (childIds_include x (List.mem_append_left _ (by rw [front.frames, List.flatMap_cons]; exact named))),
      strand?_same strands, hz]
  · intro act ha
    rw [held] at ha
    exact .inl ⟨act, by rw [front.held]; exact List.mem_cons_of_mem _ ha, rfl⟩
  · rintro t ⟨z, hz⟩
    cases hit : g.child t with
    | false =>
      left
      apply (present_set _ _).mpr
      exact ⟨z, by rw [StepWalk.strand_retire, hit, strand?_same strands]; exact hz⟩
    | true =>
      have ne : t ≠ s := by intro eq; rw [eq, outside] at hit; cases hit
      right
      refine ⟨by rw [old t ne, hit]; rfl, ?_, ?_, ?_⟩
      · intro mem
        have bad : b.store.acts.any g.localAct = true :=
          List.any_eq_true.mpr ⟨(t, 0), mem, by simp [GuardAttempt.localAct, hit]⟩
        simp [GuardAttempt.canRetire, bad] at ready
      · intro u hu
        cases done : u.completed with
        | true => rfl
        | false =>
          have bad : b.strands.any g.usesPrivate = true :=
            List.any_eq_true.mpr ⟨u, strands.symm ▸ List.mem_of_find?_eq_some hu,
              by simp [GuardAttempt.usesPrivate, foundId hu, hit, done]⟩
          simp [GuardAttempt.canRetire, bad] at ready
      · intro i u diff hu named
        rw [old i diff] at hu
        split at hu
        · cases hu
        rename_i out
        have same := retire_child_lookup ready (st := u)
          (strands.symm ▸ List.mem_of_find?_eq_some hu)
          (by rw [foundId hu]; exact Bool.eq_false_iff.mpr out) (childIds_include u named)
        rw [StepWalk.strand_retire, hit, strand?_same strands, hz] at same
        cases same
  · intro i z ne hz
    rw [old i ne] at hz
    split at hz
    · cases hz
    · exact .inl hz
  · intro act ha
    rcases front.leaves k act ha with h | h
    · exact .inl (w.keep h)
    · exact .inr (.inl h)
  · intro act ha
    change act ∈ b.store.acts at ha
    rw [w.2] at ha
    obtain ⟨there, ne⟩ := mem_drop.mp ha
    refine .old (by rw [← k.2]; exact there) fun hx => ?_
    rw [front.held] at hx
    rw [held]
    exact (List.mem_cons.mp hx).resolve_left ne

theorem Front.resume {h : Frame P} {rest : List (Frame P)}
    {order : List StrandId} {eff es : List Effect} {ds : List Place}
    (front : Front a s x f (h :: rest)) (k : Calm a m) (w : Calm (m.dropActivation f.act) b)
    (ok : resumeCaller order eff b st ds = .next n es)
    (same : st.attempt = x.attempt) (hid : st.id = s) (frames : st.frames = h :: rest)
    (dr : dropsOf st.pending = []) (md : joined st.mode = []) (active : st.completed = false) :
    ∃ y, Moved a n s x y := by
  unfold resumeCaller at ok
  split at ok
  · rename_i g saved
    split at ok
    · rename_i test
      have pair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).2
      obtain ⟨acts, origins⟩ := Bool.and_eq_true_iff.mp pair
      rw [frames] at acts origins
      split at ok <;> try contradiction
      unfold finishGuard at ok
      split at ok
      · cases ok
      · rename_i answer reads evaluated
        have cleared := w.trans (calm_store (setRoot_acts b.store g.result none) st.id (g.resultEvents reads))
        simp only [settleGuard] at ok
        split at ok
        · cases ok
          exact ⟨_, front.pop k (cleared.trans (calm_emit _ _ _)) hid frames dr md active⟩
        · by_cases ready : g.canRetire
              (({ b with store := b.store.setRoot g.result none } : Machine P).emit st.id (g.resultEvents reads))
              st.id = true
          · rw [ite_eq_left ready] at ok
            cases ok
            have valid := (congrArg (g.canRetire
              (({ b with store := b.store.setRoot g.result none } : Machine P).emit st.id
                (g.resultEvents reads))) hid).symm.trans ready
            exact ⟨_, front.retry (same.symm.trans saved) (beq_iff_eq.mp acts)
              (beq_iff_eq.mp origins) k cleared valid hid rfl dr rfl active⟩
          · rw [ite_eq_right ready] at ok
            cases ok
    · cases ok
      exact ⟨_, front.pop k w hid frames dr md active⟩
  · cases ok
    exact ⟨_, front.pop k w hid frames dr md active⟩

theorem controls {env : Env} (w : StrandAt a s x) (g : Front a s x f callers) (rel : FrameStep.Rel s a m) (k : Calm a m)
    {ctl : Control P} {accs : List Access} {eff es : List Effect}
    (ok : applyControl env m st f callers ctl accs eff = .next n es) (hid : st.id = s)
    (hfr : st.frames = f :: callers) (hp : st.pending = []) (hm : st.mode = .run)
    (active : st.completed = false) (attempt : st.attempt = x.attempt) : ∃ y, Moved a n s x y := by
  have nd : dropsOf st.pending = [] := by rw [hp]; rfl
  have md : joined st.mode = [] := by rw [hm]; rfl
  have own : ∀ i ∈ f.children ++ joined st.mode, i ∈ f.children := fun i hi => idle md hi
  have less : ∀ y, (a.counts y).started ≤ (m.counts y).started := fun y => (rel.grow y).2
  cases ctl <;> simp only [applyControl] at ok
  case goto =>
    cases ok
    exact ⟨_, g.calm (f' := { f with point := _ }) k hid rfl rfl rfl nd active own⟩
  case call entry args dests resume =>
    cases ok
    exact ⟨_, g.call (f' := { f with point := resume }) rel k st.id args hid rfl rfl rfl rfl rfl
      rfl rfl nd md active⟩
  case ret results =>
    have exit : Calm a (m.emit st.id (activationEnd m f.act)) := k.trans (calm_emit _ _ _)
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok
         exact ⟨x, still w g.found ⟨(Machine.emit_strands _ _ _).trans k.1,
           by rw [Machine.emit_store]; exact k.2⟩⟩)
      | (rename_i hw
         cases ok
         exact ⟨_, g.discard (k.trans (calm_write hw)) hid rfl rfl md active⟩)
      | (cases ok
         exact ⟨_, g.last k (y := st.id) hid hid rfl nd md rfl⟩)
      | (rename_i hw
         have back := Front.resume (x := x) (a := a) (s := s) g exit (calm_writes hw) ok
         exact back attempt hid rfl nd md active)
  case tail entry args rel' =>
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        refine ⟨_, g.tail rel k st.id args hid rfl rfl rfl rfl ?_ md active⟩
        show dropsOf (st.pending ++ _ ++ [Pending.drop f.act]) = [f.act]
        rw [dropsOf_append, dropsOf_append, nd, dropsOf_map]
        · rfl
        · rintro ⟨_, _⟩
          rfl
  case start entry args dest next walk =>
    cases ok
    obtain ⟨keep, z, strands, id, begun⟩ := startOne_facts m st.id f.origin entry args dest walk
    have c : Carries f.origin a (startOne m st.id f.origin entry args dest walk) :=
      k.carries.append (less _) strands keep id begun
    refine ⟨_, g.here (b := startOne m st.id f.origin entry args dest walk)
      (f' := { f with point := next, children := f.children ++ [f.origin ++ [(m.counts f.origin).started]] })
      c (fun act ha => keep act (k.keep ha)) hid rfl rfl rfl nd active ?_ ?_⟩
    · intro i hi
      rcases List.mem_append.mp (idle md hi) with hi | hi
      · exact c.present i (g.children i hi)
      · rw [List.mem_singleton.mp hi, ← id]
        exact (present_append strands).2
    · intro act ha
      rw [startOne_acts] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact .inr ⟨_, less _, rfl, id ▸ (present_append strands).2⟩
      · exact .inl (by rw [← k.2]; exact ha)
  case join =>
    cases ok
    exact ⟨_, g.calm (f' := { f with children := [] }) k hid rfl rfl rfl nd active (fun _ hi => hi)⟩
  case joinOne =>
    split at ok
    · rename_i hf
      cases ok
      refine ⟨_, g.calm (f' := { f with children := _ }) k hid rfl rfl rfl nd active ?_⟩
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact (List.mem_filter.mp hi).1
      · rw [List.mem_singleton.mp hi]
        exact List.mem_of_find?_eq_some hf
    · cases ok
  case overlap entries cells next =>
    have k' := k.trans (calm_setCounts m f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 })
    have le : (a.counts f.origin).started ≤ ((m.setCounts f.origin
        { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }).counts f.origin).started := by
      rw [StepWalk.counts_setCounts]
      exact less _
    split at ok
    · cases ok
      obtain ⟨c, keep, _, ids⟩ := launched st.id f.origin (m.counts f.origin).sites cells st.reach entries
        (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) 0 k'.carries le
      have others := fun t y (here : _) => (c.others t y here).imp_right fun ⟨b, j⟩ =>
        And.intro (⟨b.frames, b.pending, b.mode, b.completed, b.live, b.result, b.unbound⟩ : Begun (((startMembers
          (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) st.id f.origin
          (m.counts f.origin).sites cells st.reach 0 entries).1).noteLaunch f.origin (m.counts f.origin).sites
          f.point) t y) j
      refine ⟨_, g.here (f' := f) ⟨c.present, others⟩ (fun act ha => keep act (k'.keep ha)) hid hfr rfl rfl nd active ?_ ?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact c.present i (g.children i hi)
        · exact ids i hi
      · intro act ha
        rcases launched_acts _ _ _ _ _ _ _ _ act ha with h | ⟨j, l, eq, here⟩
        · exact .inl (by rw [← k'.2]; exact h)
        · exact .inr ⟨j, Nat.le_trans le l, eq, here⟩
    · cases ok
      exact ⟨_, g.inOrder (f' := { f with point := next }) k' le _ entries ((calm_emit _ _ _).trans (calm_noteLaunch _ _ _ _)) hid rfl rfl rfl rfl
        nd md active⟩
  case create =>
    split at ok
    · rename_i hc
      cases ok
      exact ⟨_, g.calm (f' := { f with point := _ }) ((k.trans (calm_create hc)).trans (calm_setCounts _ _ _))
        hid rfl rfl rfl nd active own⟩
    · cases ok
  case share =>
    split at ok
    · rename_i hc
      cases ok
      exact ⟨_, g.calm (f' := { f with point := _ }) (k.trans (calm_share hc)) hid rfl rfl rfl nd active own⟩
    · cases ok
  case close =>
    split at ok
    · rename_i hc
      cases ok
      obtain ⟨c, none⟩ := calm_close hc
      exact ⟨_, g.calm (f' := { f with point := _ }) (k.trans c) hid rfl rfl rfl
        ((dropsOf_append _ _).trans (by rw [none]; exact nd)) active own⟩
    · cases ok
  case scopeExit ends rel' next =>
    split at ok
    · cases ok
      have c : Calm m (if (ends.map (Root.binding f.act)).isEmpty then m
        else m.emit st.id [.scopeEnd (ends.map (Root.binding f.act))]) := by
        split
        · exact .refl _
        · exact calm_emit _ _ _
      refine ⟨_, g.calm (f' := { f with point := _ }) (k.trans c) hid rfl rfl rfl ?_ active own⟩
      refine (dropsOf_append _ _).trans ?_
      rw [nd, dropsOf_map]
      · rfl
      · rintro ⟨_, _⟩
        rfl
    · cases ok
  case atomicBegin =>
    split at ok
    · cases ok
    · split at ok
      · rename_i hc
        cases ok
        exact ⟨_, g.calm (f' := f) (k.trans (calm_begins hc)) hid hfr rfl rfl nd active
          (fun i hi => idle rfl hi)⟩
      · cases ok
  case atomicEnd =>
    split at ok
    · rename_i hc
      cases ok
      obtain ⟨c, none⟩ := calm_complete hc
      exact ⟨_, g.calm (f' := { f with point := _ }) (k.trans c) hid rfl rfl rfl
        ((dropsOf_append _ _).trans (by rw [none]; exact nd)) active own⟩
    · cases ok
  case host fn args waits dest writes next =>
    split at ok
    · split at ok
      · cases ok
      · cases ok
        exact ⟨_, g.calm (f' := { f with point := _ }) ((k.trans (calm_setCounts _ _ _)).trans (calm_emit _ _ _)) hid
          rfl rfl rfl nd active (fun i hi => idle rfl hi)⟩
    · split at ok
      · cases ok
      · rename_i hw
        split at ok
        · rename_i hd
          cases ok
          exact ⟨_, g.calm (f' := { f with point := _ })
            ((((k.trans (calm_setCounts _ _ _)).trans (calm_emit _ _ _)).trans (calm_writes hw)).trans
              (calm_write hd)) hid rfl rfl rfl nd active own⟩
        · cases ok
  case input =>
    split at ok
    · rename_i hw
      cases ok
      exact ⟨_, g.calm (f' := { f with point := _ }) ((k.trans (calm_write hw)).trans (calm_setCounts _ _ _))
        hid rfl rfl rfl nd active own⟩
    · cases ok
  case endExecution fn args status dest =>
    split at ok
    · cases ok
    · cases ok
      exact ⟨x, still w g.found ⟨(Machine.emit_strands _ _ _).trans k.1, by
        show (Machine.emit _ _ _).store.acts = _
        rw [Machine.emit_store]
        exact k.2⟩⟩

/-- A step the strand owes. -/
theorem owed (w : StrandAt a s x) (hs : a.strand? s = some x) (active : x.completed = false) {p : Pending}
    {es : List Effect} (ok : pendingStep a st p = .next n es) (hid : st.id = s)
    (hp : x.pending = p :: st.pending) (hfr : st.frames = x.frames) (hm : st.mode = x.mode)
    (live : st.completed = false) : ∃ y, Moved a n s x y := by
  have kids : ∀ i ∈ kidsOf st.frames st.mode, i ∈ kidsOf x.frames x.mode := fun i hi => by
    rw [← hfr, ← hm]
    exact hi
  have homed : Tame x.frames st.frames := by
    rw [hfr]
    exact .refl _
  cases p with
  | release q walk =>
    cases hr : Kernel.release walk a st.id q with
    | error _ => simp [pendingStep, hr] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, hr] at ok
      cases ok
      obtain ⟨c, none⟩ := calm_release hr
      refine ⟨_, same w hs active c hid ?_ homed (live.trans active.symm) kids⟩
      rw [hp, ← hfr]
      show st.frames.map Frame.act ++ dropsOf (more ++ st.pending) = _
      rw [dropsOf_append, none]
      rfl
  | endOfLife i r =>
    cases hr : endOfLife a st.id i r with
    | error _ => simp [pendingStep, hr] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, hr] at ok
      cases ok
      obtain ⟨c, none⟩ := calm_life hr
      refine ⟨_, same w hs active c hid ?_ homed (live.trans active.symm) kids⟩
      rw [hp, ← hfr]
      show st.frames.map Frame.act ++ dropsOf (more ++ st.pending) = _
      rw [dropsOf_append, none]
      rfl
  | drop act =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
    · cases ok
      have held : heldOf x.frames x.pending = st.frames.map Frame.act ++ act :: dropsOf st.pending := by
        rw [hp, ← hfr]
        rfl
      have nodup := w.nodup
      rw [held] at nodup
      obtain ⟨n1, n2, apart⟩ := List.nodup_append.mp nodup
      have k := calm_emit a st.id (activationEnd a act)
      have old : ∀ act' ∈ st.frames.map Frame.act ++ dropsOf st.pending,
          act' ∈ heldOf x.frames x.pending ∧ act' ≠ act := by
        intro act' ha
        rw [held]
        rcases List.mem_append.mp ha with ha | ha
        · exact ⟨List.mem_append_left _ ha, apart act' ha act List.mem_cons_self⟩
        · exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ ha),
            fun e => (List.nodup_cons.mp n2).1 (e ▸ ha)⟩
      refine ⟨_, settle hs rfl (carriesSame (b := (a.emit st.id (activationEnd a act)).dropActivation act) k.1)
        hid (L := st.frames.map Frame.act ++ dropsOf st.pending) rfl ?_ ?_ homed ?_ ?_ ?_ ?_ ?_⟩
      · intro act' ha
        obtain ⟨h, ne⟩ := old act' ha
        exact mem_drop.mpr ⟨k.keep (w.live act' h), ne⟩
      · exact List.nodup_append.mpr ⟨n1, (List.nodup_cons.mp n2).2,
          fun u hu v hv => apart u hu v (List.mem_cons_of_mem _ hv)⟩
      · intro h
        have h' : (st.completed || (st.frames.isEmpty && st.pending.isEmpty)) = true := h
        simp only [live, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at h'
        rw [h'.1, h'.2]
        rfl
      · exact fun i hi => (carriesSame (o := s) (b := (a.emit st.id (activationEnd a act)).dropActivation act)
          k.1).present i (w.kids i (kids i hi))
      · exact fun act' ha => .inl ⟨act', (old act' ha).1, rfl⟩
      · intro act' ha
        by_cases e : act' = act
        · exact .inr (.inl (by rw [held, e]; exact List.mem_append_right _ List.mem_cons_self))
        · exact .inl (mem_drop.mpr ⟨k.keep ha, e⟩)
      · intro act' ha
        obtain ⟨there, ne⟩ := mem_drop.mp ha
        refine .old (by rw [← k.2]; exact there) fun hx => ?_
        rw [held] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ ((List.mem_cons.mp hx).resolve_left ne)

/-! ## A record at another point -/

theorem goto_held (st : Strand P) (p : P) :
    heldOf (st.goto p).frames (st.goto p).pending = heldOf st.frames st.pending := by
  cases st with
  | mk id frames => cases frames <;> rfl

theorem goto_kids (st : Strand P) (p : P) :
    kidsOf (st.goto p).frames (st.goto p).mode = kidsOf st.frames st.mode := by
  cases st with
  | mk id frames => cases frames <;> rfl

theorem goto_completed (st : Strand P) (p : P) : (st.goto p).completed = st.completed := by
  cases st with
  | mk id frames => cases frames <;> rfl

theorem goto_homed (st : Strand P) (p : P) : Tame st.frames (st.goto p).frames := by
  cases st with
  | mk id frames =>
    cases frames with
    | nil => exact .refl _
    | cons f rest => exact .here rfl rfl

theorem less_kids {fs : List (Frame P)} {md md' : Mode P} (hm : joined md = []) :
    ∀ i ∈ kidsOf fs md, i ∈ kidsOf fs md' := fun _ hi => List.mem_append_left _ (idle hm hi)

/-- A strand a join waits for no more has completed or is absent. -/
theorem waited {ids : List StrandId} (h : waitingAtJoin a ids = none) {i : StrandId} (hi : i ∈ ids)
    {z : Strand P} (hz : a.strand? i = some z) : z.completed = true := by
  have := List.find?_eq_none.mp h i hi
  simp only [hz] at this
  simpa using this

theorem joins (w : StrandAt a s x) (hs : a.strand? s = some x) (active : x.completed = false)
    {ids : List StrandId} {cells : List Cell} {next pt : P} (mode : x.mode = .joining ids cells next)
    (done : waitingAtJoin a ids = none) (k : Calm a m) (hid : st.id = s) (hfr : st.frames = x.frames)
    (hp : st.pending = x.pending) (hm : st.mode = .run) (live : st.completed = false) :
    Moved a ((m.dropActivations (ids.map fun i => (i, 0))).setStrand (st.goto pt)) s x (st.goto pt) := by
  have here : ∀ i ∈ ids, Present a i := fun i hi => w.kids i (by
    rw [mode]
    exact List.mem_append_right _ hi)
  have held : heldOf (st.goto pt).frames (st.goto pt).pending = heldOf x.frames x.pending := by
    rw [goto_held, hfr, hp]
  have apart : ∀ act ∈ heldOf x.frames x.pending, act ∉ ids.map fun i => ((i, 0) : ActId) := by
    intro act ha mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    have own := w.owner _ ha
    have eq : i = s := equal (own.longest i (here i hi) (self i)) (lengthLe own.under)
    subst eq
    have := waited done hi hs
    rw [active] at this
    cases this
  have strands : (m.dropActivations (ids.map fun i => (i, 0))).strands = a.strands := k.1
  refine settle hs rfl (carriesSame strands) (by rw [StepWalk.goto_id]; exact hid) held ?_ w.nodup
    (by rw [← hfr]; exact goto_homed st pt) ?_ ?_ (fun act ha => .inl ⟨act, ha, rfl⟩) ?_
    (fun act ha => .old (by rw [← k.2]; exact (mem_dropAll.mp ha).1) id)
  · exact fun act ha => mem_dropAll.mpr ⟨k.keep (w.live act ha), apart act ha⟩
  · rw [goto_completed]
    exact notDone live
  · intro i hi
    rw [goto_kids, hfr] at hi
    exact (carriesSame (o := s) strands).present i (w.kids i (less_kids (by rw [hm]; rfl) i hi))
  · intro act ha
    by_cases mem : act ∈ ids.map fun i => ((i, 0) : ActId)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
      obtain ⟨z, hz⟩ := here i hi
      exact .inr (.inr ⟨i, z, rfl, hz, waited done hi hz⟩)
    · exact .inl (mem_dropAll.mpr ⟨k.keep ha, mem⟩)

/-- The record at another point, holding what it held, joining nothing. -/
theorem resumes (w : StrandAt a s x) (hs : a.strand? s = some x) (active : x.completed = false) (k : Calm a b)
    (pt : P) (hid : st.id = s) (hfr : st.frames = x.frames) (hp : st.pending = x.pending)
    (hm : joined st.mode = []) (live : st.completed = false) :
    Moved a (b.setStrand (st.goto pt)) s x (st.goto pt) :=
  same w hs active k (by rw [StepWalk.goto_id]; exact hid) (by rw [goto_held, hfr, hp])
    (by rw [← hfr]; exact goto_homed st pt) (by rw [goto_completed]; exact live.trans active.symm)
    (by rw [goto_kids, hfr]; exact less_kids hm)

/-- A step of strand `s`. -/
theorem own {C : Type} [Code C P] {c : C} {env : Env} (inv : Inv a) (w : StrandAt a s x)
    (hs : a.strand? s = some x) {es : List Effect} (ok : stepStrand c env a s = .next n es) :
    ∃ y, Moved a n s x y := by
  obtain ⟨going, ⟨x', hs', active⟩, room⟩ := stepStrand_next_shape ok
  obtain rfl : x = x' := Option.some.inj (hs.symm.trans hs')
  have hid : x.id = s := foundId hs
  simp only [stepStrand, going, hs, active, room, Bool.false_eq_true, ↓reduceIte] at ok
  cases hp : x.pending with
  | cons p rest =>
    simp only [hp] at ok
    exact owed w hs active ok hid hp rfl rfl rfl
  | nil =>
    cases mode : x.mode <;> simp only [hp, mode] at ok
    case run =>
      unfold rowStep at ok
      split at ok
      · cases ok
      · rename_i f callers hf
        split at ok
        · cases ok
        · rename_i store evs ctl hrow
          have hf : x.frames = f :: callers := hf
          refine controls w (front inv w hs hf hp) ((FrameStep.Rel.refl (s := s) inv).row hrow)
            ?_ ok hid hf rfl rfl rfl rfl
          refine ⟨?_, ?_⟩
          · rw [Machine.noteClaims_strands, Machine.emit_strands]
          · rw [Machine.noteClaims_store, Machine.emit_store]
            exact (execRow_frame _ _ _ _ _ _ hrow inv.bound).2.1
    case joining ids cells next =>
      split at ok
      · cases ok
      · rename_i done
        split at ok
        · rename_i hr
          split at ok
          · rename_i hj
            cases ok
            exact ⟨_, joins w hs active mode done ((((calm_emit a s _).trans (calm_reduceCells hr)).trans
              (calm_results hj)).trans (calm_emit _ _ _)) hid rfl hp.symm rfl rfl⟩
          · cases ok
        · cases ok
    case host k dest writes next produced =>
      split at ok
      · cases ok
      · split at ok
        · rename_i hw
          cases ok
          exact ⟨_, resumes w hs active ((calm_emit a s _).trans (calm_write hw)) _ hid rfl hp.symm rfl rfl⟩
        · cases ok
    case atomic o h seen next =>
      have held : ∀ md : Mode P, heldOf x.frames [] = heldOf x.frames x.pending := fun _ => by rw [hp]
      simp only [atomicStep] at ok
      repeat' split at ok
      all_goals first
        | (cases ok; done)
        | (cases ok
           exact ⟨_, same w hs active (.refl _) hid (held .run) (.refl _) active.symm (less_kids rfl)⟩)
        | (cases ok
           exact ⟨_, same w hs active (calm_emit _ _ _) hid (held .run) (.refl _) active.symm (less_kids rfl)⟩)
        | (cases ok
           exact ⟨_, resumes w hs active (.refl _) _ hid rfl hp.symm rfl rfl⟩)
        | (cases ok
           exact ⟨_, resumes w hs active (.refl _) _ hid rfl rfl rfl active⟩)
        | (cases ok
           exact ⟨_, resumes w hs active (calm_emit _ _ _) _ hid rfl rfl rfl active⟩)
        | (cases ok
           exact ⟨_, resumes w hs active (calm_emit _ _ _) _ hid rfl hp.symm rfl rfl⟩)

/-- The host's production of an outcome. -/
theorem produced {env : Env} (w : StrandAt a s x) (hs : a.strand? s = some x)
    (ok : produceStep env a s = some n) : ∃ y, Moved a n s x y := by
  have hid : x.id = s := foundId hs
  unfold produceStep at ok
  simp only [hs] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i k dest writes next hmode may
  split at ok <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost a.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases ok
    have active : x.completed = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at may
      exact may.1
    have wrote : Calm a u := (calm_emit _ _ _).trans (calm_writes hpairs)
    have c : Calm a (u.markHost a.trace.size) := ⟨wrote.1, wrote.2⟩
    have r := same (b := u.markHost a.trace.size)
      (st := { x with mode := .host k dest writes next (some (env.inputs.hostOutcome x.origin k)) })
      w hs active c hid rfl (.refl _) rfl (less_kids rfl)
    exact ⟨_, r.here, r.live, r.nodup, r.homed, r.done, r.kids, r.sources, r.retained,
      fun t y ne hy => (r.others t y ne hy).imp id fun ⟨bg, new⟩ =>
        ⟨⟨bg.frames, bg.pending, bg.mode, bg.completed, bg.live, bg.result, bg.unbound⟩, new⟩, r.dropped, r.rests⟩

/-! ## Every strand of a reached machine -/

theorem Moved.commits (h : Moved a n s x y) (es : List Effect) : Moved a (commit n es) s x y :=
  ⟨h.here, h.live, h.nodup, h.homed, h.done, h.kids, h.sources, h.retained,
    fun t y ne hy => (h.others t y ne hy).imp id fun ⟨bg, new⟩ =>
      ⟨⟨bg.frames, bg.pending, bg.mode, bg.completed, bg.live, bg.result, bg.unbound⟩, new⟩, h.dropped, h.rests⟩

theorem StrandAt.origin (inv : Inv a) (w : StrandAt a s x) (hs : a.strand? s = some x) :
    Owner a s (a.originOf s) := by
  have hid : x.id = s := foundId hs
  cases hf : x.frames with
  | nil =>
    have e : a.originOf s = s := by simp only [Machine.originOf, hs, Strand.origin, hf, hid]
    rw [e]
    exact ⟨hid ▸ inv.ids x (List.mem_of_find?_eq_some hs), self s, fun _ _ h => h⟩
  | cons f rest =>
    have e : a.originOf s = f.origin := by simp only [Machine.originOf, hs, Strand.origin, hf]
    rw [e]
    exact w.ran f (by rw [hf]; exact List.mem_cons_self)

/-- No fresh strand can occupy an already reserved origin. -/
theorem Moved.old (mv : Moved m n s x y) (hs : m.strand? s = some x) :
    ∀ t, Reserved m t → Present n t → Present m t := by
  intro t res ht
  by_cases e : t = s
  · exact ⟨x, by rw [e]; exact hs⟩
  · obtain ⟨z, hz⟩ := ht
    rcases mv.others t z e hz with old | ⟨_, j, le, rfl⟩
    · exact ⟨z, old⟩
    · have := res _ j (List.prefix_refl _)
      omega

/-- During a monotone interval the ordinary frame relation excludes removal. -/
theorem Moved.growth (mv : Moved m n s x y) (rel : FrameStep.Rel s m n) (hs : m.strand? s = some x) :
    Growth m n := by
  refine ⟨fun y => (rel.grow y).1, fun y => (rel.grow y).2, ?_, mv.old hs⟩
  rintro t ⟨z, hz⟩
  by_cases same : t = s
  · exact ⟨y, same.symm ▸ mv.here⟩
  by_cases eq : n.strand? t = m.strand? t
  · exact ⟨z, eq.trans hz⟩
  have impossible := (rel.strands t same eq).1
  rw [hz] at impossible
  cases impossible

theorem Moved.everyone (mv : Moved m n s x y) (inv : Inv m) (now : Inv n) (all : Everyone m)
    (hs : m.strand? s = some x) : Everyone n := by
  have w := all s x hs
  have transport : ∀ {i o}, Owner m i o → Reserved n o → Owner n i o := by
    intro i o own used
    refine ⟨used, own.under, fun j present pre => own.longest j (mv.old hs j ?_ present) pre⟩
    exact fun p k path => own.used p k (chain path pre)
  have present : ∀ i z, i ≠ s → n.strand? i = some z → ∀ j ∈ kidsOf z.frames z.mode,
      Present m j → Present n j := by
    intro i z ne hz j named prior
    exact (mv.retained j prior).resolve_right fun gone => gone.2.2.2 i z ne hz named
  intro t z hz
  by_cases e : t = s
  · subst e
    obtain rfl : y = z := Option.some.inj (mv.here.symm.trans hz)
    suffices owner : ∀ act ∈ heldOf y.frames y.pending, Owner n t act.1 by
      refine ⟨owner, mv.live, mv.nodup, fun f hf => ?_, mv.done, mv.kids⟩
      rcases mv.homed.ran f hf with ⟨g, hg, same⟩ | own
      · rw [← same]
        exact transport (w.ran g hg) (same.symm ▸ now.frames y (List.mem_of_find?_eq_some mv.here) f hf)
      · rw [← own]
        exact owner f.act (List.mem_append_left _ (List.mem_map_of_mem hf))
    intro act ha
    have res := (now.acts act (mv.live act ha)).2
    rcases mv.sources act ha with ⟨act', h', e⟩ | e | ⟨old, j, le, e⟩
    · rw [← e] at res ⊢
      exact transport (w.owner act' h') res
    · rw [e] at res ⊢
      exact transport (w.origin inv hs) res
    · rw [e] at res ⊢
      have base := transport (w.origin inv hs)
        (fun p k path => res p k (chain path ⟨[j], rfl⟩))
      refine ⟨res, chain base.under ⟨[j], rfl⟩, ?_⟩
      intro y hy pre
      rcases lastChild pre with sub | rfl
      · exact base.longest y hy sub
      · obtain ⟨u, hu⟩ := old _ hy
        have r := inv.ids u (List.mem_of_find?_eq_some hu)
        rw [foundId hu] at r
        have := r _ j (List.prefix_refl _)
        omega
  · rcases mv.others t z e hz with old | ⟨bg, _⟩
    · have v := all t z old
      suffices live : ∀ act ∈ heldOf z.frames z.pending, act ∈ n.store.acts from
        ⟨fun act ha => transport (v.owner act ha) (now.acts act (live act ha)).2, live, v.nodup,
          fun f hf => transport (v.ran f hf) (now.frames z (List.mem_of_find?_eq_some hz) f hf),
          v.done, fun i hi => present t z e hz i hi (v.kids i hi)⟩
      intro act ha
      rcases mv.dropped act (v.live act ha) with h | h | ⟨i, u, rfl, hu, done⟩
      · exact h
      · exact absurd ((v.owner act ha).unique (w.owner act h) ⟨z, old⟩ ⟨x, hs⟩) e
      · have own := v.owner _ ha
        have eq : i = t := equal (own.longest i ⟨u, hu⟩ (self i)) (lengthLe own.under)
        subst eq
        obtain rfl : z = u := Option.some.inj (old.symm.trans hu)
        rw [v.done done] at ha
        cases ha
    · obtain ⟨p, frames⟩ := bg.frames
      have held : heldOf z.frames z.pending = [(t, 0)] := by
        rw [frames, bg.pending]
        rfl
      refine ⟨?_, ?_, by rw [held]; simp, ?_, ?_, ?_⟩
      · intro act ha
        rw [held] at ha
        rw [List.mem_singleton.mp ha]
        exact ⟨(now.acts _ bg.live).2, self t, fun _ _ h => h⟩
      · intro act ha
        rw [held] at ha
        rw [List.mem_singleton.mp ha]
        exact bg.live
      · intro f hf
        rw [frames] at hf
        rw [List.mem_singleton.mp hf]
        exact ⟨(now.acts _ bg.live).2, self t, fun _ _ h => h⟩
      · intro h
        rw [bg.completed] at h
        cases h
      · intro i hi
        rw [frames, bg.mode] at hi
        cases hi

/-- A step other than the host's termination is one of a strand that is
there. -/
theorem moved {C : Type} [Code C P] {c : C} {env : Env} {src : StepSource} (inv : Inv m)
    (all : Everyone m) (step : stepAt c env m src = some n) :
    src = .terminate ∨ ∃ x y, m.strand? src.concerns = some x ∧ Moved m n src.concerns x y := by
  cases src with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨b, eff, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨x, hs, _⟩, _⟩ := stepStrand_next_shape raw
    simp only [stepBy, raw] at step
    split at step
    · cases step
      obtain ⟨y, mv⟩ := own inv (all s x hs) hs raw
      exact .inr ⟨x, y, hs, mv.commits eff⟩
    · cases step
  | host s =>
    simp only [stepAt] at step
    split at step
    · cases hs : m.strand? s with
      | none => simp [produceStep, hs] at step
      | some x =>
        obtain ⟨y, mv⟩ := produced (all s x hs) hs step
        exact .inr ⟨x, y, hs, mv⟩
    · cases step
  | terminate => exact .inl rfl

theorem everyone_step {C : Type} [Code C P] {c : C} {env : Env} {src : StepSource} (inv : Inv m)
    (all : Everyone m) (step : stepAt c env m src = some n) : Everyone n := by
  rcases moved inv all step with rfl | ⟨x, y, hs, mv⟩
  · simp only [stepAt] at step
    split at step
    · unfold terminateStep at step
      split at step
      · split at step
        · cases step
          intro t z hz
          have v := all t z hz
          exact ⟨fun act ha => ⟨(v.owner act ha).used, (v.owner act ha).under, (v.owner act ha).longest⟩,
            v.live, v.nodup, fun f hf => ⟨(v.ran f hf).used, (v.ran f hf).under, (v.ran f hf).longest⟩, v.done, v.kids⟩
        · cases step
      · cases step
    · cases step
  · exact mv.everyone inv (stepAt_rel inv step).now all hs

theorem everyone_start {C : Type} [Code C P] (c : C) : Everyone (Machine.start c : Machine P) := by
  intro t y hy
  have mem : y ∈ (Machine.start c : Machine P).strands := List.mem_of_find?_eq_some hy
  have eq : y = { id := [], frames :=
      [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] } :=
    List.mem_singleton.mp mem
  have tid : y.id = t := foundId hy
  subst eq
  subst tid
  have held : ∀ act ∈ [(Code.entryStart (P := P) c).act], act = (Code.entryStart (P := P) c).act :=
    fun _ h => List.mem_singleton.mp h
  refine ⟨?_, ?_, by simp [heldOf, dropsOf], ?_, ?_, ?_⟩
  · intro act ha
    rw [held act ha]
    exact ⟨reservedNil _, self [], fun _ _ h => h⟩
  · intro act ha
    rw [held act ha]
    exact EntryStart.act_mem _
  · intro f hf
    rw [List.mem_singleton.mp hf]
    exact ⟨reservedNil _, self [], fun _ _ h => h⟩
  · intro h
    cases h
  · intro i hi
    cases hi

theorem everyone {C : Type} [Code C P] {c : C} {env : Env}
    (reach : Reaches c env (Machine.start c) m) : Everyone m :=
  (reaches_invariant (c := c) (env := env) (fun m : Machine P => Inv m ∧ Everyone m)
    ⟨inv_start c, everyone_start c⟩
    (fun _ _ _ _ h step => ⟨(stepAt_rel h.1 step).now, everyone_step h.1 h.2 step⟩) reach).2

/-- Every frame of a machine's strands runs in the origin of its activation. -/
def Homes (m : Machine P) : Prop := ∀ t y, m.strand? t = some y → Homed y.frames

theorem homes {C : Type} [Code C P] {c : C} {env : Env}
    (reach : Reaches c env (Machine.start c) m) : Homes m := by
  refine (reaches_invariant (c := c) (env := env) (fun m : Machine P => (Inv m ∧ Everyone m) ∧ Homes m)
    ⟨⟨inv_start c, everyone_start c⟩, ?_⟩ ?_ reach).2
  · intro t y hy f hf
    obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some hy)
    rw [List.mem_singleton.mp hf]
    exact EntryStart.act_fst _
  · intro m n src _ h step
    refine ⟨⟨(stepAt_rel h.1.1 step).now, everyone_step h.1.1 h.1.2 step⟩, ?_⟩
    rcases moved h.1.1 h.1.2 step with rfl | ⟨x, y, hs, mv⟩
    · simp only [stepAt] at step
      split at step
      · unfold terminateStep at step
        split at step
        · split at step
          · cases step
            exact h.2
          · cases step
        · cases step
      · cases step
    · intro t z hz
      by_cases e : t = src.concerns
      · subst e
        obtain rfl : y = z := Option.some.inj (mv.here.symm.trans hz)
        exact mv.homed.homed (h.2 _ x hs)
      · rcases mv.others t z e hz with old | ⟨bg, _⟩
        · exact h.2 t z old
        · obtain ⟨p, frames⟩ := bg.frames
          rw [frames]
          exact homed_cons rfl (fun _ h => by cases h)

/-! ## The strand that holds an activation -/

/-- Each activation but those of `K` is held by the record of a strand, or is
the first of one that has completed. -/
def AllHeld (K : ActId → Prop) (m : Machine P) : Prop :=
  ∀ act ∈ m.store.acts, ¬ K act → ∃ t y, m.strand? t = some y ∧
    (act ∈ heldOf y.frames y.pending ∨ (act = (t, 0) ∧ y.completed = true))

theorem Moved.allHeld {K : ActId → Prop} (mv : Moved m n s x y) (inv : Inv m) (hs : m.strand? s = some x)
    (active : x.completed = false) (every : Everyone m) (all : AllHeld K m) : AllHeld K n := by
  have old : ∀ t z, t ≠ s → m.strand? t = some z → Present n t → n.strand? t = some z := by
    rintro t z ne hz ⟨z', hz'⟩
    rcases mv.others t z' ne hz' with same | ⟨_, j, le, e⟩
    · rw [hz', ← same, hz]
    · have res := inv.ids z (List.mem_of_find?_eq_some hz)
      rw [foundId hz, e] at res
      have := res _ j (List.prefix_refl _)
      omega
  intro act ha kept
  rcases mv.rests act ha with h | ⟨there, off⟩ | ⟨eq, done⟩ | ⟨j, le, eq, z, hz⟩
  · exact ⟨s, y, mv.here, .inl h⟩
  · obtain ⟨t, z, hz, holds⟩ := all act there kept
    by_cases e : t = s
    · subst e
      obtain rfl : x = z := Option.some.inj (hs.symm.trans hz)
      rcases holds with h | ⟨_, done⟩
      · exact absurd h off
      · rw [active] at done
        cases done
    · rcases mv.retained t ⟨z, hz⟩ with present | gone
      · exact ⟨t, z, old t z e hz present, holds⟩
      rcases holds with held | ⟨rfl, _⟩
      · rw [(every t z hz).done (gone.2.2.1 z hz)] at held
        cases held
      · exact (gone.2.1 ha).elim
  · exact ⟨s, y, mv.here, .inr ⟨eq, done⟩⟩
  · have absent : ∀ u, m.strand? (m.originOf s ++ [j]) = some u → False := by
      intro u hu
      have res := inv.ids u (List.mem_of_find?_eq_some hu)
      rw [foundId hu] at res
      have := res _ j (List.prefix_refl _)
      omega
    rcases mv.others _ z (fun e => absent x (by rw [e]; exact hs)) hz with same | ⟨bg, _⟩
    · exact (absent z same).elim
    · obtain ⟨p, frames⟩ := bg.frames
      refine ⟨_, z, hz, .inl ?_⟩
      rw [frames, bg.pending, eq]
      exact List.mem_cons_self

/-- A strand that takes a step has not completed. -/
theorem steps_active {C : Type} [Code C P] {c : C} {env : Env} {src : StepSource} (live : src ≠ .terminate)
    (step : stepAt c env m src = some n) (hs : m.strand? src.concerns = some x) : x.completed = false := by
  cases src with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨b, eff, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨x', hs', active⟩, _⟩ := stepStrand_next_shape raw
    obtain rfl : x = x' := Option.some.inj (hs.symm.trans hs')
    exact active
  | host s =>
    simp only [stepAt] at step
    replace hs : m.strand? s = some x := hs
    split at step
    · unfold produceStep at step
      simp only [hs] at step
      split at step <;> try contradiction
      split at step <;> try contradiction
      rename_i may
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at may
      exact may.1
    · cases step
  | terminate => exact absurd rfl live

/-- The activation of the entry's caller, where the start has one: it holds the
storage the entry's arguments refer to, and no strand runs in it. -/
def OfCaller {C : Type} (P : Type) [Code C P] (c : C) (act : ActId) : Prop :=
  act ∈ (Code.entryStart (P := P) c).acts ∧ act ≠ (Code.entryStart (P := P) c).act

/-- At a reached machine each activation but that of the entry's caller is held
by the record of a strand, or is the first of one that has completed. -/
theorem allHeld {C : Type} [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m) :
    AllHeld (OfCaller P c) m := by
  refine (reaches_invariant (c := c) (env := env)
    (fun m : Machine P => Inv m ∧ Everyone m ∧ AllHeld (OfCaller P c) m)
    ⟨inv_start c, everyone_start c, ?_⟩ ?_ reach).2.2
  · intro act ha kept
    have eq : act = (Code.entryStart (P := P) c).act := Classical.byContradiction fun ne => kept ⟨ha, ne⟩
    exact ⟨[], { id := [], frames :=
        [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] }, rfl,
      .inl (by rw [eq]; exact List.mem_cons_self)⟩
  · intro m n src _ h step
    refine ⟨(stepAt_rel h.1 step).now, everyone_step h.1 h.2.1 step, ?_⟩
    by_cases live : src = .terminate
    · subst live
      simp only [stepAt] at step
      split at step
      · unfold terminateStep at step
        split at step
        · split at step
          · cases step
            exact h.2.2
          · cases step
        · cases step
      · cases step
    · obtain ⟨x, y, hs, mv⟩ := (moved h.1 h.2.1 step).resolve_left live
      exact mv.allHeld h.1 hs (steps_active live step hs) h.2.1 h.2.2

/-- At a reached machine the strand whose id is the longest that prefixes an
activation's origin holds the activation, unless it is the first of that
strand and the strand has completed. The origin is not the root's, which the
activation of the entry's caller has too. -/
theorem holder {C : Type} [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m)
    {act : ActId} (ha : act ∈ m.store.acts) (inner : act.1 ≠ []) (own : Owner m s act.1)
    (hs : m.strand? s = some x) :
    act ∈ heldOf x.frames x.pending ∨ (act = (s, 0) ∧ x.completed = true) := by
  obtain ⟨t, y, hy, holds⟩ := allHeld reach act ha fun of => inner (EntryStart.of_mem_acts of.1).1
  have mine : Owner m t act.1 := by
    rcases holds with h | ⟨eq, _⟩
    · exact (everyone reach t y hy).owner act h
    · refine ⟨own.used, by rw [eq]; exact self t, ?_⟩
      intro u _ pre
      rw [eq] at pre
      exact pre
  obtain rfl := own.unique mine ⟨x, hs⟩ ⟨y, hy⟩
  obtain rfl : x = y := Option.some.inj (hs.symm.trans hy)
  exact holds

/-- At a reached machine a strand owns the origin of each of its frames: its
id is the longest id of a strand that prefixes the origin. -/
theorem frameOwner {C : Type} [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m)
    (hs : m.strand? s = some x) (hf : f ∈ x.frames) : Owner m s f.origin :=
  (everyone reach s x hs).ran f hf

/-- At a reached machine no two strands have frames that run in one origin. -/
theorem originsApart {C : Type} [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m)
    (hs : m.strand? s = some x) (ht : m.strand? t = some y) (hf : f ∈ x.frames) (hf' : f' ∈ y.frames)
    (one : f.origin = f'.origin) : s = t :=
  (frameOwner reach hs hf).unique (one ▸ frameOwner reach ht hf') ⟨x, hs⟩ ⟨y, ht⟩

/-- At a reached machine the activation of each frame of each strand exists. -/
theorem frameLive {C : Type} [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m)
    (hs : m.strand? s = some x) (hf : f ∈ x.frames) : f.act ∈ m.store.acts :=
  (everyone reach s x hs).live f.act (List.mem_append_left _ (List.mem_map_of_mem hf))

/-- At a reached machine two strands that are there run in different
origins. -/
theorem runningApart {C : Type} [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m)
    (hs : m.strand? s = some x) (ht : m.strand? t = some y) (one : m.originOf s = m.originOf t) : s = t :=
  have inv := inv_reaches reach (inv_start c)
  ((everyone reach s x hs).origin inv hs).unique (one ▸ (everyone reach t y ht).origin inv ht) ⟨x, hs⟩ ⟨y, ht⟩

/-- A strand a step adds is one its running origin started. -/
theorem started {C : Type} [Code C P] {c : C} {env : Env} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) (live : src ≠ .terminate)
    (ne : t ≠ src.concerns) (absent : m.strand? t = none) (here : n.strand? t = some y) :
    ∃ j, t = m.originOf src.concerns ++ [j] := by
  obtain ⟨_, _, _, mv⟩ := (moved (inv_reaches reach (inv_start c)) (everyone reach) step).resolve_left live
  rcases mv.others t y ne here with old | ⟨_, j, _, e⟩
  · rw [absent] at old
    cases old
  · exact ⟨j, e⟩

end StrandOrigins
/-! ## At a machine of a run -/

section
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m n : Machine P} {s : StrandId}

omit [Code C P] in
/-- A shift ends no activation but that of a member that has ended. -/
theorem SeqRun.Shift.acts (sh : R.Shift m s n) :
    ∀ act ∈ m.store.acts, act ∈ n.store.acts ∨ (act = sh.last ∧ sh.Retires) := by
  intro act ha
  rcases sh.begun with ⟨store, _⟩ | ⟨args, _, _, _, _, _, store, _⟩ | ⟨_, _, gone, store, _⟩
  · rw [store]
    exact .inl ha
  · rw [store, (FrameStep.bindArgs_roots _ _ _).1]
    exact .inl (List.mem_cons_of_mem _ ha)
  · by_cases same : act = sh.last
    · exact .inr ⟨same, gone⟩
    · rw [store]
      exact .inl (List.mem_filter.mpr ⟨ha, bne_iff_ne.mpr same⟩)

omit [Code C P] in
/-- A shift ends the activation of no frame. -/
theorem SeqRun.Shift.framed (sh : R.Shift m s n) {y : Strand P} (mem : y ∈ m.strands) {act : ActId}
    (held : act ∈ y.frames.map Frame.act ∨ Pending.drop act ∈ y.pending) (ha : act ∈ m.store.acts) :
    act ∈ n.store.acts := by
  rcases sh.acts act ha with there | ⟨rfl, gone⟩
  · exact there
  · rcases held with held | held
    · obtain ⟨g, hg, same⟩ := List.mem_map.mp held
      exact absurd same ((gone.unheld y mem).1 g hg)
    · exact absurd held (gone.unheld y mem).2

open FrameStep Lineage StrandOrigins in
/-- A shift keeps what `StrandAt` says of every strand. -/
theorem SeqRun.Shift.everyone (sh : R.Shift m s n) (inv : FrameStep.Inv m) (all : Everyone m) : Everyone n := by
  have rel : FrameStep.Rel s m n :=
    ((SeqRun.Steps.shift sh).rel inv).of_running sh.now sh.mode
  have now := sh.now
  have others := fun t (ne : t ≠ s) => sh.others ne
  have framed : ∀ t y, m.strand? t = some y → ∀ act ∈ heldOf y.frames y.pending, act ∈ m.store.acts →
      act ∈ n.store.acts := fun t y hy act ha => by
    refine sh.framed (List.mem_of_find?_eq_some hy) ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact .inl ha
    · exact .inr (mem_dropsOf ha)
  obtain ⟨x, f, rest, pt, origin, base, live, found, going, pending, mode, frames, waits, node, shifts, after⟩ := sh
  have now : n.strand? s = some (SeqRun.shiftedTo x f rest pt origin) := now
  have there : ∀ t, Present n t ↔ Present m t := fun t => by
    by_cases e : t = s
    · subst e
      exact ⟨fun _ => ⟨x, found⟩, fun _ => ⟨_, now⟩⟩
    · unfold Present
      rw [others t e]
  have growth : Growth m n :=
    ⟨fun y => (rel.grow y).1, fun y => (rel.grow y).2, fun t => (there t).mpr, fun t _ => (there t).mp⟩
  have w := all s x found
  have top : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
  have org : Owner m s origin := by
    cases shifts with
    | turn _ _ used under longest _ =>
      refine ⟨used, under, fun t ht pre => ?_⟩
      obtain ⟨y, hy⟩ := ht
      have id := foundId hy
      rw [← id] at pre ⊢
      exact longest y (List.mem_of_find?_eq_some hy) pre
    | note _ => exact w.ran f top
    | begins _ _ _ _ _ _ _ _ => exact w.ran f top
    | retires _ _ _ _ _ _ => exact w.ran f top
  have held : heldOf (SeqRun.shiftedTo x f rest pt origin).frames (SeqRun.shiftedTo x f rest pt origin).pending =
      heldOf x.frames x.pending := by
    rw [pending, frames]
    rfl
  intro t z hz
  by_cases e : t = s
  · subst e
    obtain rfl := Option.some.inj (now.symm.trans hz)
    refine ⟨fun act ha => ?_, fun act ha => ?_, ?_, fun g hg => ?_, fun done => ?_, fun i hi => ?_⟩
    · rw [held] at ha
      exact growth.owner (w.owner act ha)
    · rw [held] at ha
      exact framed t x found act ha (w.live act ha)
    · rw [held]
      exact w.nodup
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact growth.owner org
      · exact growth.owner (w.ran g (by rw [frames]; exact List.mem_cons_of_mem _ hg))
    · have done : x.completed = true := done
      rw [going] at done
      cases done
    · refine growth.present i (w.kids i ?_)
      rw [frames]
      exact hi
  · have before := (others t e).symm.trans hz
    have v := all t z before
    exact ⟨fun act ha => growth.owner (v.owner act ha), fun act ha => framed t z before act ha (v.live act ha),
      v.nodup, fun g hg => growth.owner (v.ran g hg), v.done, fun i hi => growth.present i (v.kids i hi)⟩

theorem SeqRun.At.everyone (h : R.At m) : StrandOrigins.Everyone m := by
  refine h.invariant StrandOrigins.Everyone (StrandOrigins.everyone_start R.code) fun u v src here old goes => ?_
  cases here.steps goes with
  | honest step => exact StrandOrigins.everyone_step here.inv old step
  | shift sh => exact sh.everyone here.inv old

theorem SeqRun.At.frameLive (h : R.At m) {x : Strand P} {f : Frame P} (hs : m.strand? s = some x)
    (hf : f ∈ x.frames) : f.act ∈ m.store.acts :=
  (h.everyone s x hs).live f.act (List.mem_append_left _ (List.mem_map_of_mem hf))

end

end Kernel
