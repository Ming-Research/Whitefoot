module

public import Whitefoot.ConcurrencyProof.CleanupMachines
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.StepCongr
public import Whitefoot.Unrecorded

/-!
# A step where some objects are cleaned up already

Compare a step of two machines. The second still has the roots of some frozen
and one-word objects, and the handles their values hold; the first has neither,
and may owe the cleanup of objects whose last other handle is gone. At each
operation of a step the two do the same, but where the operation needs one of
the further roots or handles: then the first is stuck. So a step of the first
machine is one of the second, and a step of the second that needs nothing
further (`Clear`) is one of the first; the machines after it differ as those
before it do. The traces they began with are each followed by the same events, window
records left out: the two hold different records, as a gone root can hold the
descriptor a record reads.

`StepBesideCleanup` compares a machine with one whose owed cleanups are done
(`CleanupBeside.lean`). The proof splits the step function as
`StepCongr.lean` does, whose operations these follow.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- The store without the roots `gone` names. -/
def Store.without (s : Store) (gone : Root → Bool) : Store :=
  { s with roots := s.roots.filter fun x => !gone x.1 }

namespace MoreHandles

/-! ## The store without some roots -/

section
variable {G : Root → Bool} {s t : Store} {r : Root} {p : Place}

private theorem find_without {l : List (Root × Held)} (h : G r = false) :
    (l.filter fun x => !G x.1).find? (·.1 == r) = l.find? (·.1 == r) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = r
    · have shown : (!G x.1) = true := by rw [hx, h]; rfl
      have here : (x.1 == r) = true := by rw [hx]; exact beq_self_eq_true r
      rw [List.filter_cons_of_pos (by exact shown), List.find?_cons_of_pos (by exact here),
        List.find?_cons_of_pos (by exact here)]
    · have other : ¬ (x.1 == r) = true := fun e => hx (eq_of_beq e)
      rw [List.find?_cons_of_neg (by exact other)]
      by_cases g : (!G x.1) = true
      · rw [List.filter_cons_of_pos (by exact g), List.find?_cons_of_neg (by exact other), ih]
      · rw [List.filter_cons_of_neg (by exact g), ih]

theorem root?_without (s : Store) (h : G r = false) : (s.without G).root? r = s.root? r :=
  congrArg (Option.map fun x : Root × Held => x.2) (find_without h)

theorem root?_gone (s : Store) (h : G r = true) : (s.without G).root? r = none := by
  have none : (s.without G).roots.find? (·.1 == r) = none := by
    rw [List.find?_eq_none]
    intro x hx e
    have := (List.mem_filter.mp hx).2
    rw [eq_of_beq e, h] at this
    cases this
  unfold Store.root?
  rw [none]
  rfl

theorem get?_without (s : Store) (h : G p.root = false) : (s.without G).get? p = s.get? p :=
  FrameStep.get?_of_root (root?_without s h)

theorem get?_gone (s : Store) (h : G p.root = true) : (s.without G).get? p = none :=
  FrameStep.get?_of_root?_none (root?_gone s h)

theorem exists_without (s : Store) (h : G p.root = false) : (s.without G).placeExists p = s.placeExists p := by
  have part : ∀ path, (s.without G).get? ⟨p.root, path⟩ = s.get? ⟨p.root, path⟩ :=
    fun path => get?_without (p := ⟨p.root, path⟩) s h
  have root : (s.without G).rootExists p.root = s.rootExists p.root := by
    cases p.root <;> rfl
  simp only [Store.placeExists, Store.holds, part, root]

theorem defined_without (s : Store) {a : Access} (hs : List ObjId) (h : G a.place.root = false) :
    a.defined (s.without G) hs = a.defined s hs := by
  simp only [Access.defined, Store.holds, exists_without s h, get?_without s h]

theorem setRoot_without (s : Store) (h : G r = false) (v : Option Held) :
    (s.without G).setRoot r v = (s.setRoot r v).without G := by
  have swap : (s.roots.filter fun x => !G x.1).filter (·.1 != r) =
      (s.roots.filter (·.1 != r)).filter fun x => !G x.1 := by
    rw [List.filter_filter, List.filter_filter]
    congr 1
    funext x
    exact Bool.and_comm _ _
  cases v with
  | none => simp only [Store.setRoot, Store.without, swap]
  | some v =>
    have shown : (!G ((r, v) : Root × Held).1) = true := by simp [h]
    simp only [Store.setRoot, Store.without, swap, List.filter_cons, shown, ↓reduceIte]

theorem put_without (s : Store) (h : G p.root = false) (w : Option Held) :
    (s.without G).put p w = (s.put p w).map (·.without G) := by
  obtain ⟨r, path⟩ := p
  have h : G r = false := h
  cases path with
  | nil => simp only [Store.put, Option.map_some, setRoot_without s h]
  | cons i rest =>
    simp only [Store.put, root?_without s h]
    cases s.root? r with
    | none => cases w <;> rfl
    | some held =>
      cases held with
      | owned v =>
        cases w with
        | none => (simp only [Option.map_map, setRoot_without s h]) <;> rfl
        | some x =>
          cases x with
          | owned x => (simp only [Option.map_map, setRoot_without s h]) <;> rfl
          | ref => rfl
          | range => rfl
      | ref => cases w <;> rfl
      | range => cases w <;> rfl

theorem put_is {w : Option Held} (h : s.put p w = some t) : ∃ v, t = s.setRoot p.root v := by
  unfold Store.put at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, rfl⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, rfl⟩
    · cases h

/-- What the store holds at the roots `gone` names. -/
def goneRoots (G : Root → Bool) (s : Store) : List (Root × Held) := s.roots.filter fun x => G x.1

theorem goneRoots_setRoot (h : G r = false) (v : Option Held) : goneRoots G (s.setRoot r v) = goneRoots G s := by
  have rest : (s.roots.filter (·.1 != r)).filter (fun x => G x.1) = s.roots.filter fun x => G x.1 := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases e : x.1 = r
    · rw [e, h]
      rfl
    · simp [e]
  cases v with
  | none => exact rest
  | some v =>
    show ((r, v) :: s.roots.filter (·.1 != r)).filter (fun x => G x.1) = _
    rw [List.filter_cons_of_neg (by simp [h])]
    exact rest

theorem goneRoots_put {w : Option Held} (h : G p.root = false) (put : s.put p w = some t) :
    goneRoots G t = goneRoots G s := by
  obtain ⟨v, rfl⟩ := put_is put
  exact goneRoots_setRoot h v

variable (bind : ∀ a n, G (.binding a n) = false)
include bind

theorem bindArgs_without (s : Store) (act : ActId) (args : List (String × Held)) :
    bindArgs (s.without G) act args = (bindArgs s act args).without G := by
  unfold bindArgs
  have start : (s.without G).beginActivation act = (s.beginActivation act).without G := rfl
  rw [start]
  generalize s.beginActivation act = t
  induction args generalizing t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n, v⟩ := x
    rw [List.foldl_cons, List.foldl_cons]
    dsimp only
    rw [setRoot_without t (bind act n)]
    exact ih _

theorem goneRoots_bindArgs (s : Store) (act : ActId) (args : List (String × Held)) :
    goneRoots G (bindArgs s act args) = goneRoots G s := by
  unfold bindArgs
  have start : goneRoots G (s.beginActivation act) = goneRoots G s := rfl
  rw [← start]
  generalize s.beginActivation act = t
  induction args generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact (ih _).trans (goneRoots_setRoot (bind act x.1) _)

omit bind in
theorem drop_without (s : Store) (act : ActId) :
    (s.without G).dropActivation act = (s.dropActivation act).without G := by
  simp only [Store.dropActivation, Store.without, List.filter_filter]
  congr 2
  funext x
  exact Bool.and_comm _ _

theorem goneRoots_drop (s : Store) (act : ActId) : goneRoots G (s.dropActivation act) = goneRoots G s := by
  unfold goneRoots Store.dropActivation
  dsimp only
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  obtain ⟨r, v⟩ := x
  cases r with
  | binding a n => simp [bind a n]
  | _ => simp

omit bind in
private theorem filterMap_without {α : Type} (f : Root × Held → Option α)
    (none : ∀ x, G x.1 = true → f x = none) (l : List (Root × Held)) :
    (l.filter fun x => !G x.1).filterMap f = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases g : (!G x.1) = true
    · rw [List.filter_cons_of_pos (by exact g), List.filterMap_cons, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg (by exact g), List.filterMap_cons, none x (by simpa using g), ih]

theorem activationRoots_without (s : Store) (act : ActId) :
    (s.without G).activationRoots act = s.activationRoots act := by
  refine filterMap_without _ (fun x g => ?_) s.roots
  obtain ⟨r, v⟩ := x
  cases r with
  | binding a n => rw [bind a n] at g; cases g
  | _ => rfl

theorem activation_without (s : Store) (act : ActId) : (s.without G).activation act = s.activation act := by
  refine filterMap_without _ (fun x g => ?_) s.roots
  obtain ⟨r, v⟩ := x
  cases r with
  | binding a n => rw [bind a n] at g; cases g
  | _ => rfl

theorem held_without (s : Store) (act : ActId) (copies : List Place) :
    (s.without G).held act copies = s.held act copies := by
  refine filterMap_without _ (fun x g => ?_) s.roots
  obtain ⟨r, v⟩ := x
  cases r with
  | binding a n => rw [bind a n] at g; cases g
  | _ => rfl

end

/-! ## The two machines -/

/-- What the first machine lacks: the roots it no longer has and what they
hold; for each object, how many handles fewer it counts and whether only there
its life has ended; and the owed steps that are not compared. -/
structure Gone where
  root : Root → Bool
  kept : List (Root × Held)
  less : ObjId → Nat
  dead : ObjId → Bool
  entry : Pending → Bool

/-- Only roots of frozen and one-word objects are gone. -/
def Gone.Fits (g : Gone) : Prop := ∀ r, g.root r = true → ∃ o, r = .frozen o ∨ r = .word o

theorem Gone.Fits.binding {g : Gone} (h : g.Fits) (a : ActId) (n : String) : g.root (.binding a n) = false := by
  cases e : g.root (.binding a n) with
  | false => rfl
  | true => obtain ⟨_, h | h⟩ := h _ e <;> cases h

theorem Gone.Fits.state {g : Gone} (h : g.Fits) (o : ObjId) : g.root (.state o) = false := by
  cases e : g.root (.state o) with
  | false => rfl
  | true => obtain ⟨_, h | h⟩ := h _ e <;> cases h

/-- No write of a lifecycle step and no consumption is admitted at a gone
root. -/
theorem Gone.Fits.refuses {g : Gone} (h : g.Fits) {a : Access} (gone : g.root a.place.root = true)
    (kind : a.kind ≠ .read) (claim : a.claim = false) (hs : List ObjId) : a.admitted hs = false := by
  obtain ⟨o, r | r⟩ := h _ gone <;> simp [Access.admitted, r, kind, claim]

theorem Gone.Fits.undefined {g : Gone} (h : g.Fits) {a : Access} (gone : g.root a.place.root = true)
    (kind : a.kind ≠ .read) (claim : a.claim = false) (s : Store) (hs : List ObjId) : a.defined s hs = false := by
  simp [Access.defined, h.refuses gone kind claim hs]

/-- An object's records in the two machines. -/
def ObjLess (g : Gone) (o : ObjId) : Option Obj → Option Obj → Prop
  | none, none => True
  | some x, some y =>
    x.kind = y.kind ∧ x.claims = y.claims ∧ y.handles = x.handles + g.less o ∧ x.ended = y.ended + g.less o ∧
      x.live = (y.live && !g.dead o) ∧ (y.kind = .shared → g.less o = 0 ∧ g.dead o = false)
  | _, _ => False

theorem ObjLess.out {g : Gone} {o : ObjId} {x y : Option Obj} (h : ObjLess g o x y) :
    (x = none ∧ y = none) ∨ ∃ x' y', x = some x' ∧ y = some y' ∧ ObjLess g o (some x') (some y') := by
  cases x <;> cases y
  · exact .inl ⟨rfl, rfl⟩
  · exact h.elim
  · exact h.elim
  · exact .inr ⟨_, _, rfl, rfl, h⟩

/-- A strand's record without its count of steps, the window changes it
carries and the owed steps that are not compared. -/
def strip (g : Gone) (st : Strand P) : Strand P :=
  { st with steps := 0, windows := [], pending := st.pending.filter fun q => !g.entry q }

/-- The machine without what is compared apart. -/
def core (m : Machine P) : Machine P :=
  { m with store := {}, objects := [], strands := [], trace := #[], memberWindows := [] }

/-- `g` says nothing of object `o`, as of each that no origin has counted
yet. -/
def Unborn (g : Gone) (o : ObjId) : Prop :=
  g.less o = 0 ∧ g.dead o = false ∧ ∀ k : ObjKind, g.root (k.root o) = false

/-- Machine `a` is `b` without what `g` says it lacks, and their traces are
`T` and `V`, with the same events after them but for window records. -/
structure Fewer (g : Gone) (T V : Array Event) (a b : Machine P) : Prop where
  fits : g.Fits
  store : a.store = b.store.without g.root
  kept : goneRoots g.root b.store = g.kept
  obj : ∀ o, ObjLess g o (a.obj? o) (b.obj? o)
  strands : a.strands.map (strip g) = b.strands.map (strip g)
  core : core a = core b
  trace : ∃ es es' : Array Event, a.trace = T ++ es ∧ b.trace = V ++ es' ∧
    Kernel.unrecorded es.toList = Kernel.unrecorded es'.toList
  /-- The end of life of an object `g` speaks of is not compared. -/
  kinds : ∀ o, ¬ Unborn g o → ∀ r, g.entry (.endOfLife o r) = true

namespace Fewer

variable {g : Gone} {T V : Array Event} {a b : Machine P}

theorem view {α : Type} (h : Fewer g T V a b) (f : Machine P → α) :
    f (MoreHandles.core a) = f (MoreHandles.core b) := congrArg f h.core

theorem counts (h : Fewer g T V a b) (s : StrandId) : a.counts s = b.counts s :=
  h.view fun m => m.counts s

theorem get (h : Fewer g T V a b) {p : Place} (shown : g.root p.root = false) :
    a.store.get? p = b.store.get? p := by
  rw [h.store, get?_without _ shown]

theorem look (h : Fewer g T V a b) (s : StrandId) :
    (a.strand? s).map (strip g) = (b.strand? s).map (strip g) := by
  have k : ∀ l : List (Strand P), (l.find? (·.id == s)).map (strip g) = (l.map (strip g)).find? (·.id == s) := by
    intro l
    rw [List.find?_map]
    rfl
  unfold Machine.strand?
  rw [k, k, h.strands]

theorem unstrip {x y : Strand P} (h : strip g x = strip g y) :
    x = { y with steps := x.steps, windows := x.windows, pending := x.pending } :=
  congrArg (fun z : Strand P => { z with steps := x.steps, windows := x.windows, pending := x.pending }) h

theorem lookup (h : Fewer g T V a b) (s : StrandId) :
    (a.strand? s = none ∧ b.strand? s = none) ∨
      ∃ (y : Strand P) (k : Nat) (wn : StepCongr.Carried) (ps : List Pending), a.strand? s = some
        { y with steps := k, windows := wn, pending := ps } ∧
        b.strand? s = some y ∧ strip g { y with steps := k, windows := wn, pending := ps } = strip g y := by
  have e := h.look s
  cases ha : a.strand? s with
  | none =>
    cases hb : b.strand? s with
    | none => exact .inl ⟨rfl, rfl⟩
    | some => simp [ha, hb] at e
  | some x =>
    cases hb : b.strand? s with
    | none => simp [ha, hb] at e
    | some y =>
      simp only [ha, hb, Option.map_some, Option.some.injEq] at e
      refine .inr ⟨y, x.steps, x.windows, x.pending, ?_, rfl, ?_⟩
      · rw [← unstrip e]
      · rw [← unstrip e]
        exact e

theorem origin (h : Fewer g T V a b) (s : StrandId) : a.originOf s = b.originOf s := by
  unfold Machine.originOf
  rcases h.lookup s with ⟨ha, hb⟩ | ⟨_, _, _, _, ha, hb, _⟩ <;> rw [ha, hb] <;> rfl

theorem withStore (h : Fewer g T V a b) {t : Store} (kept : goneRoots g.root t = goneRoots g.root b.store) :
    Fewer g T V { a with store := t.without g.root } { b with store := t } :=
  ⟨h.fits, rfl, kept.trans h.kept, h.obj, h.strands, h.core, h.trace, h.kinds⟩

theorem finish (h : Fewer g T V a b) (v : List Held) :
    Fewer g T V { a with ended := some v } { b with ended := some v } :=
  ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.view fun m => ({ m with ended := some v } : Machine P), h.trace,
    h.kinds⟩

theorem setCounts (h : Fewer g T V a b) (s : StrandId) (c : Counts) :
    Fewer g T V (a.setCounts s c) (b.setCounts s c) :=
  ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.view fun m => m.setCounts s c, h.trace, h.kinds⟩

theorem noteLaunch (h : Fewer g T V a b) (o : StrandId) (site : Nat) (pt : P) :
    Fewer g T V (a.noteLaunch o site pt) (b.noteLaunch o site pt) :=
  ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.view fun m => m.noteLaunch o site pt, h.trace, h.kinds⟩

theorem push (h : Fewer g T V a b) (st : Strand P) :
    Fewer g T V { a with strands := a.strands ++ [st] } { b with strands := b.strands ++ [st] } :=
  ⟨h.fits, h.store, h.kept, h.obj, by simp only [List.map_append, h.strands], h.core, h.trace, h.kinds⟩

theorem key (h : Fewer g T V a b) (x : StrandId × MemberKey) :
    Fewer g T V { a with members := a.members ++ [x] } { b with members := b.members ++ [x] } :=
  ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.view fun m => ({ m with members := m.members ++ [x] } : Machine P),
    h.trace, h.kinds⟩

theorem strip_set (m : Machine P) (st : Strand P) :
    (m.setStrand st).strands.map (strip g) =
      (m.strands.map (strip g)).map fun x => if x.id == st.id then strip g st else x := by
  simp only [Machine.setStrand, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  by_cases e : (x.id == st.id) = true
  · have e' : ((strip g x).id == st.id) = true := e
    rw [ite_eq_left e, ite_eq_left e']
  · have e' : ¬ ((strip g x).id == st.id) = true := e
    rw [ite_eq_right e, ite_eq_right e']

theorem set (h : Fewer g T V a b) {x y : Strand P} (hs : strip g x = strip g y) :
    Fewer g T V (a.setStrand x) (b.setStrand y) := by
  refine ⟨h.fits, h.store, h.kept, h.obj, ?_, h.core, h.trace, h.kinds⟩
  have same : (strip g x).id = (strip g y).id := congrArg Strand.id hs
  have id : x.id = y.id := same
  rw [strip_set, strip_set, h.strands, hs, id]

theorem append (h : Fewer g T V a b) {es es' : Array Event}
    (same : Kernel.unrecorded es.toList = Kernel.unrecorded es'.toList) :
    Fewer g T V { a with trace := a.trace ++ es } { b with trace := b.trace ++ es' } := by
  obtain ⟨xs, xs', hx, hy, hxs⟩ := h.trace
  exact ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.core,
    ⟨xs ++ es, xs' ++ es', by simp only [hx, Array.append_assoc], by simp only [hy, Array.append_assoc], by
      rw [Array.toList_append, Array.toList_append, unrecorded_append, unrecorded_append, hxs, same]⟩, h.kinds⟩

/-- Events that differ in window records alone. -/
theorem emitLike (h : Fewer g T V a b) (s : StrandId) {ks ks' : List EvKind}
    (same : Unrecorded.clearKinds ks = Unrecorded.clearKinds ks') : Fewer g T V (a.emit s ks) (b.emit s ks') := by
  have ended : ks.foldl Machine.noteBindingEvent a.endedBindings =
      ks'.foldl Machine.noteBindingEvent b.endedBindings := by
    rw [← Unrecorded.noteBindings_clear ks, ← Unrecorded.noteBindings_clear ks', same,
      show a.endedBindings = b.endedBindings from h.view Machine.endedBindings]
  have hn : Fewer g T V (a.noteBindings ks) (b.noteBindings ks') := by
    refine ⟨h.fits, h.store, h.kept, h.obj, h.strands, ?_, h.trace, h.kinds⟩
    show ({ MoreHandles.core a with endedBindings := ks.foldl Machine.noteBindingEvent a.endedBindings } : Machine P) =
      { MoreHandles.core b with endedBindings := ks'.foldl Machine.noteBindingEvent b.endedBindings }
    rw [h.core, ended]
  have hr : a.record = b.record := h.view Machine.record
  simp only [Machine.emit, h.origin]
  by_cases ha : a.record = true
  · rw [ite_eq_left ha, ite_eq_left (hr.symm.trans ha)]
    refine hn.append ?_
    simp only [List.toList_toArray, Unrecorded.unrecorded_events, same]
  · rw [ite_eq_right ha, ite_eq_right (fun hb : b.record = true => ha (hr.trans hb))]
    exact hn

theorem emit (h : Fewer g T V a b) (s : StrandId) (ks : List EvKind) :
    Fewer g T V (a.emit s ks) (b.emit s ks) := h.emitLike s rfl

theorem ends (h : Fewer g T V a b) (act : ActId) : activationEnd a act = activationEnd b act := by
  have hs : a.endedBindings = b.endedBindings := h.view Machine.endedBindings
  simp only [activationEnd, h.store, hs, activationRoots_without h.fits.binding]

theorem emitActivationEnds (h : Fewer g T V a b) (s : StrandId) (acts : List ActId) :
    Fewer g T V (a.emit s (acts.flatMap (activationEnd a))) (b.emit s (acts.flatMap (activationEnd b))) := by
  rw [funext h.ends]
  exact h.emit s _

theorem emitActivationEnd (h : Fewer g T V a b) (s : StrandId) (act : ActId) :
    Fewer g T V (a.emit s (activationEnd a act)) (b.emit s (activationEnd b act)) := by
  rw [h.ends]
  exact h.emit s _

theorem dropActivations (h : Fewer g T V a b) (acts : List ActId) :
    Fewer g T V (a.dropActivations acts) (b.dropActivations acts) := by
  have both : ∀ t : Store, acts.foldl Store.dropActivation (t.without g.root) =
        (acts.foldl Store.dropActivation t).without g.root ∧
      goneRoots g.root (acts.foldl Store.dropActivation t) = goneRoots g.root t := by
    induction acts with
    | nil => exact fun t => ⟨rfl, rfl⟩
    | cons x xs ih =>
      intro t
      rw [List.foldl_cons, List.foldl_cons, drop_without]
      exact ⟨(ih _).1, (ih _).2.trans (goneRoots_drop h.fits.binding t x)⟩
  refine ⟨h.fits, ?_, (both b.store).2.trans h.kept, h.obj, h.strands, ?_, h.trace, h.kinds⟩
  · show acts.foldl Store.dropActivation a.store = _
    rw [h.store]
    exact (both b.store).1
  · exact h.view fun m => ({ m with endedBindings := (m.dropActivations acts).endedBindings } : Machine P)

theorem lastReturn (h : Fewer g T V a b) (s : StrandId) (act : ActId) :
    Fewer g T V (a.lastReturn s act) (b.lastReturn s act) := by
  by_cases hc : act = (s, 0)
  · rw [Machine.lastReturn_first hc, Machine.lastReturn_first hc]
    exact h
  · rw [Machine.lastReturn_replaced hc, Machine.lastReturn_replaced hc]
    exact (h.emitActivationEnd s act).dropActivations [act]

theorem bind (h : Fewer g T V a b) (act : ActId) (args : List (String × Held)) :
    Fewer g T V { a with store := bindArgs a.store act args } { b with store := bindArgs b.store act args } := by
  rw [h.store, bindArgs_without h.fits.binding]
  exact h.withStore (goneRoots_bindArgs h.fits.binding _ _ _)

end Fewer

/-! ## Objects -/

namespace Fewer

variable {g : Gone} {T V : Array Event} {a b : Machine P}

theorem setObj (h : Fewer g T V a b) {o : ObjId} {x y : Obj} (less : ObjLess g o (some x) (some y)) :
    Fewer g T V (a.setObj o x) (b.setObj o y) := by
  refine ⟨h.fits, h.store, h.kept, fun i => ?_, h.strands, h.core, h.trace, h.kinds⟩
  rw [ReplayOwed.obj_set, ReplayOwed.obj_set]
  rcases (h.obj i).out with ⟨ha, hb⟩ | ⟨x', y', ha, hb, l⟩
  · rw [ha, hb]
    trivial
  · rw [ha, hb]
    by_cases e : i = o
    · subst e
      simpa using less
    · simpa [e] using l

theorem claims (h : Fewer g T V a b) (xs : List Access) : Fewer g T V (a.noteClaims xs) (b.noteClaims xs) := by
  unfold Machine.noteClaims
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · rename_i w _ _
      rcases (h.obj w).out with ⟨ha, hb⟩ | ⟨x', y', ha, hb, l⟩
      · simp only [ha, hb]
        exact h
      · simp only [ha, hb]
        obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
        exact h.setObj ⟨l₁, congrArg (· + 1) l₂, l₃, l₄, l₅, l₆⟩
    · exact h

end Fewer

/-! ## Operations -/

/-- The two results of an operation: both come, related by `R`; both are
errors; or only the first is, and the operation needed what is gone. -/
inductive Res (clear : Prop) {α : Type} (R : α → α → Prop) : Except String α → Except String α → Prop
  | ok {x y : α} (h : R x y) : Res clear R (.ok x) (.ok y)
  | error (e e' : String) : Res clear R (.error e) (.error e')
  | needs (e : String) (y : Except String α) (h : ¬ clear) : Res clear R (.error e) y

namespace Res

variable {clear clear' : Prop} {α : Type} {R : α → α → Prop} {x y : Except String α}

theorem out (h : Res clear R x y) :
    (∃ e e', x = .error e ∧ y = .error e') ∨ (∃ e, x = .error e ∧ ¬ clear) ∨
      ∃ m n, R m n ∧ x = .ok m ∧ y = .ok n := by
  cases h with
  | ok h => exact .inr (.inr ⟨_, _, h, rfl, rfl⟩)
  | error e e' => exact .inl ⟨e, e', rfl, rfl⟩
  | needs e _ h => exact .inr (.inl ⟨e, rfl, h⟩)

theorem sure (h : Res True R x y) :
    (∃ e e', x = .error e ∧ y = .error e') ∨ ∃ m n, R m n ∧ x = .ok m ∧ y = .ok n := by
  rcases h.out with h | ⟨_, _, no⟩ | h
  · exact .inl h
  · exact (no trivial).elim
  · exact .inr h

theorem mono (h : Res clear R x y) (weak : clear' → clear) : Res clear' R x y := by
  cases h with
  | ok h => exact .ok h
  | error e e' => exact .error e e'
  | needs e y no => exact .needs e y (no ∘ weak)

end Res

/-- Two results of an operation that owes steps. -/
def Owing (g : Gone) (T V : Array Event) (x y : Machine P × List Pending) : Prop :=
  Fewer g T V x.1 y.1 ∧ (x.2.filter fun q => !g.entry q) = y.2.filter fun q => !g.entry q

namespace Fewer

variable {g : Gone} {T V : Array Event} {a b : Machine P}

theorem write (h : Fewer g T V a b) (s : StrandId) (hs : List ObjId) (d : Place) (v : Held) :
    Res True (Fewer g T V) (lifecycleWrite a s hs d v) (lifecycleWrite b s hs d v) := by
  cases gone : g.root d.root with
  | true =>
    have no : ∀ t, ({ kind := .write, place := d } : Access).defined t hs = false :=
      fun t => h.fits.undefined (a := { kind := .write, place := d }) gone (by simp) rfl t hs
    simp only [lifecycleWrite, no]
    exact .error _ _
  | false =>
    simp only [lifecycleWrite, h.store, put_without b.store gone,
      defined_without b.store (a := { kind := .write, place := d }) hs gone]
    cases ({ kind := .write, place := d } : Access).defined b.store hs with
    | false => exact .error _ _
    | true =>
      cases put : b.store.put d (some v) with
      | none => exact .error _ _
      | some t => exact .ok ((h.withStore (goneRoots_put gone put)).emit _ _)

theorem writePairs (h : Fewer g T V a b) (s : StrandId) (hs : List ObjId) (ps : List (Place × Held)) :
    Res True (Fewer g T V) (writePairs a s hs ps) (writePairs b s hs ps) := by
  induction ps generalizing a b with
  | nil => exact .ok h
  | cons p ps ih =>
    obtain ⟨q, v⟩ := p
    simp only [Kernel.writePairs]
    rcases (h.write s hs q v).sure with ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .error _ _
    · exact ih he

theorem create (h : Fewer g T V a b) (s : StrandId) (hs : List ObjId) {o : ObjId} (new : Unborn g o)
    (kind : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) :
    Res True (Fewer g T V) (Kernel.create a s hs o kind w v d) (Kernel.create b s hs o kind w v d) := by
  have added : ∀ (m : Machine P) (st : Store) (ws : List (ObjId × (Owned → List ObjId))) (i : ObjId),
      ({ m with store := st, objects := m.objects ++ [(o, { kind, handles := 1 })], walks := ws } :
        Machine P).obj? i =
        (m.obj? i).or (if o = i then some { kind, handles := 1 } else none) := by
    intro m st ws i
    simp only [Machine.obj?, List.find?_append]
    cases m.objects.find? (·.1 == i) with
    | some x => rfl
    | none => by_cases e : o = i <;> simp [e]
  have ha : Fewer g T V
      { a with store := a.store.setRoot (kind.root o) (some (.owned v)),
               objects := a.objects ++ [(o, { kind, handles := 1 })], walks := a.walks ++ [(o, w)] }
      { b with store := b.store.setRoot (kind.root o) (some (.owned v)),
               objects := b.objects ++ [(o, { kind, handles := 1 })], walks := b.walks ++ [(o, w)] } := by
    refine ⟨h.fits, ?_, (goneRoots_setRoot (new.2.2 kind) _).trans h.kept, fun i => ?_, h.strands,
      h.view fun m => ({ m with walks := m.walks ++ [(o, w)] } : Machine P), h.trace, h.kinds⟩
    · show a.store.setRoot (kind.root o) (some (.owned v)) =
        (b.store.setRoot (kind.root o) (some (.owned v))).without g.root
      rw [h.store, setRoot_without _ (new.2.2 kind)]
    · rw [added, added]
      rcases (h.obj i).out with ⟨x, y⟩ | ⟨x', y', x, y, l⟩
      · rw [x, y]
        by_cases e : o = i
        · subst e
          simp [ObjLess, new.1, new.2.1]
        · simp [e, ObjLess]
      · rw [x, y]
        exact l
  exact (ha.emit s [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }]).write
    s hs d (.owned (.handle o))

theorem share (h : Fewer g T V a b) (s : StrandId) (hs : List ObjId) (o : ObjId) (d : Place) :
    Res (0 < a.outstanding o) (Fewer g T V) (Kernel.share a s hs o d) (Kernel.share b s hs o d) := by
  simp only [Kernel.share]
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> simp only [ha, hb]
  · exact .error _ _
  · obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
    by_cases z : x.handles = 0
    · have e : (x.handles != 0) = false := by simp [z]
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      exact .needs _ _ (by rw [outstanding_some ha, z]; exact Nat.lt_irrefl 0)
    · have e : (x.handles != 0) = true := by simp [z]
      have e' : (y.handles != 0) = true := by simp [l₃]; omega
      simp only [e, e', ↓reduceIte]
      have set : Fewer g T V (a.setObj o { x with handles := x.handles + 1 })
          (b.setObj o { y with handles := y.handles + 1 }) :=
        h.setObj ⟨l₁, l₂, (by show y.handles + 1 = x.handles + 1 + _; omega), l₄, l₅, l₆⟩
      exact ((set.emit s [.share o]).write _ _ _ _).mono fun _ => trivial

theorem beginAtomic (h : Fewer g T V a b) (s : StrandId) (o : ObjId) :
    Res (0 < a.outstanding o) (Fewer g T V) (beginStatement a s o) (beginStatement b s o) := by
  simp only [beginStatement]
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> simp only [ha, hb]
  · exact .error _ _
  · obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
    by_cases z : x.handles = 0
    · have e : (x.handles != 0) = false := by simp [z]
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      exact .needs _ _ (by rw [outstanding_some ha, z]; exact Nat.lt_irrefl 0)
    · have e : (x.handles != 0) = true := by simp [z]
      have e' : (y.handles != 0) = true := by simp [l₃]; omega
      simp only [e, e', ↓reduceIte]
      have set : Fewer g T V (a.setObj o { x with handles := x.handles + 1 })
          (b.setObj o { y with handles := y.handles + 1 }) :=
        h.setObj ⟨l₁, l₂, (by show y.handles + 1 = x.handles + 1 + _; omega), l₄, l₅, l₆⟩
      exact .ok (set.emit s [.atomicBegin o])

/-- The first machine has every handle that the ends of `os` need. -/
def _root_.Kernel.MoreHandles.Enough (m : Machine P) (os : List ObjId) : Prop :=
  ∀ o, os.count o ≤ m.outstanding o

theorem _root_.Kernel.MoreHandles.Enough.head {m : Machine P} {o : ObjId} {os : List ObjId}
    (h : Enough m (o :: os)) : 0 < m.outstanding o := by
  have := h o
  rw [List.count_cons_self] at this
  omega

/-- A begin on one object leaves each object at least the handles it had. -/
theorem _root_.Kernel.MoreHandles.Enough.begun {m n : Machine P} {s : StrandId} {o : ObjId} {os : List ObjId}
    (h : Enough m (o :: os)) (e : beginStatement m s o = .ok n) : Enough n os := by
  intro i
  have le : m.outstanding i ≤ n.outstanding i := by
    simp only [beginStatement] at e
    split at e
    · rename_i ob found
      split at e
      · cases e
        rw [HandleCount.outstanding_emit]
        have written : ∀ v, (m.setObj o v).obj? o = some v := fun v => by
          simp [HeldLive.obj?_setObj_self, found]
        by_cases same : i = o
        · subst same
          rw [outstanding_some found, outstanding_some (written _)]
          exact Nat.le_succ _
        · unfold Machine.outstanding
          rw [FrameStep.obj?_setObj_other m _ same]
          exact Nat.le_refl _
      · cases e
    · cases e
  have all := h i
  rw [show o :: os = [o] ++ os from rfl, List.count_append] at all
  omega

theorem beginAll (h : Fewer g T V a b) (s : StrandId) (os : List ObjId) :
    Res (Enough a os) (Fewer g T V) (beginStatements a s os) (beginStatements b s os) := by
  induction os generalizing a b with
  | nil => exact .ok h
  | cons o os ih =>
    simp only [beginStatements]
    rcases (h.beginAtomic s o).out with ⟨_, _, ha, hb⟩ | ⟨_, ha, no⟩ | ⟨_, _, he, ha, hb⟩
    · simp only [ha, hb]
      exact .error _ _
    · simp only [ha]
      exact .needs _ _ fun e => no e.head
    · simp only [ha, hb]
      rcases (ih he).out with ⟨_, _, hm, hn⟩ | ⟨_, hm, no⟩ | ⟨_, _, hg, hm, hn⟩
      · simp only [hm, hn]
        exact .error _ _
      · simp only [hm]
        exact .needs _ _ fun e => no (e.begun ha)
      · simp only [hm, hn]
        exact .ok hg

theorem endOne (h : Fewer g T V a b) (s : StrandId) (o : ObjId) (r : Option Place) :
    Res (0 < a.outstanding o) (Owing g T V) (endHandle a s o r) (endHandle b s o r) := by
  simp only [endHandle]
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> simp only [ha, hb]
  · exact .error _ _
  · obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
    obtain ⟨xk, xh, xe, xl, xc⟩ := x
    dsimp only at l₁ l₂ l₃ l₄ l₅
    subst l₁
    by_cases z : xh = 0
    · have e : (xh == 0) = true := by simp [z]
      simp only [e, ↓reduceIte]
      exact .needs _ _ (by rw [outstanding_some ha]; exact fun pos => absurd z (Nat.pos_iff_ne_zero.mp pos))
    · have e : (xh == 0) = false := by simp [z]
      have e' : (y.handles == 0) = false := by simp [l₃]; omega
      simp only [e, e', Bool.false_eq_true, ↓reduceIte]
      have next : Fewer g T V
          ((a.setObj o { kind := y.kind, handles := xh - 1, ended := xe + 1, live := xl, claims := xc }).emit s
            [.handleEnd o])
          ((b.setObj o { y with handles := y.handles - 1, ended := y.ended + 1 }).emit s [.handleEnd o]) := by
        refine (h.setObj (x := { kind := y.kind, handles := xh - 1, ended := xe + 1, live := xl, claims := xc })
          (y := { y with handles := y.handles - 1, ended := y.ended + 1 }) ⟨rfl, l₂, ?_, ?_, l₅, l₆⟩).emit _ _
        · show y.handles - 1 = xh - 1 + g.less o
          omega
        · show xe + 1 = y.ended + 1 + g.less o
          omega
      by_cases same : g.less o = 0
      · have hz : y.handles = xh := by rw [l₃, same]; rfl
        simp only [hz] at next
        simp only [hz]
        split <;> exact .ok ⟨next, rfl⟩
      · have kind : (y.kind == .shared) = false := by
          cases e : y.kind == .shared with
          | false => rfl
          | true => exact absurd (l₆ (eq_of_beq e)).1 same
        have hidden : g.entry (.endOfLife o none) = true := h.kinds o (fun plain => same plain.1) _
        simp only [kind, Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> exact .ok ⟨next, by simp [hidden]⟩

theorem _root_.Kernel.MoreHandles.Enough.tail {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {ps : List Pending} {os : List ObjId} (h : Enough m (o :: os)) (e : endHandle m s o r = .ok (n, ps)) :
    Enough n os := by
  intro i
  have one := outstanding_endHandle e i
  have all := h i
  rw [show o :: os = [o] ++ os from rfl, List.count_append] at all
  omega

theorem endMany (h : Fewer g T V a b) (s : StrandId) (os : List ObjId) :
    Res (Enough a os) (Owing g T V) (endHandles a s os) (endHandles b s os) := by
  induction os generalizing a b with
  | nil => exact .ok ⟨h, rfl⟩
  | cons o os ih =>
    simp only [endHandles]
    rcases (h.endOne s o none).out with
      ⟨_, _, ha, hb⟩ | ⟨_, ha, no⟩ | ⟨⟨m, p⟩, ⟨n, q⟩, ⟨he, hp⟩, ha, hb⟩
    · simp only [ha, hb]
      exact .error _ _
    · simp only [ha]
      exact .needs _ _ fun e => no e.head
    · simp only [ha, hb]
      rcases (ih he).out with
        ⟨_, _, hm, hn⟩ | ⟨_, hm, no⟩ | ⟨⟨m', p'⟩, ⟨n', q'⟩, ⟨hg, hq⟩, hm, hn⟩
      · simp only [hm, hn]
        exact .error _ _
      · simp only [hm]
        exact .needs _ _ fun e => no (e.tail ha)
      · simp only [hm, hn]
        exact .ok ⟨hg, by simp only [List.filter_append]; rw [hp, hq]⟩

theorem complete (h : Fewer g T V a b) (s : StrandId) (os : List ObjId) :
    Res (Enough a os) (Owing g T V) (completeStatement a s os) (completeStatement b s os) := by
  induction os generalizing a b with
  | nil => exact .ok ⟨h, rfl⟩
  | cons o os ih =>
    have emitted : Enough a (o :: os) → Enough (a.emit s [.atomicEnd o]) (o :: os) := fun e i => by
      rw [HandleCount.outstanding_emit]
      exact e i
    simp only [completeStatement]
    rcases ((h.emit s [.atomicEnd o]).endOne s o none).out with
      ⟨_, _, ha, hb⟩ | ⟨_, ha, no⟩ | ⟨⟨m, p⟩, ⟨n, q⟩, ⟨he, hp⟩, ha, hb⟩
    · simp only [ha, hb]
      exact .error _ _
    · simp only [ha]
      exact .needs _ _ fun e => no (emitted e).head
    · simp only [ha, hb]
      rcases (ih he).out with
        ⟨_, _, hm, hn⟩ | ⟨_, hm, no⟩ | ⟨⟨m', p'⟩, ⟨n', q'⟩, ⟨hg, hq⟩, hm, hn⟩
      · simp only [hm, hn]
        exact .error _ _
      · simp only [hm]
        exact .needs _ _ fun e => no ((emitted e).tail ha)
      · simp only [hm, hn]
        exact .ok ⟨hg, by simp only [List.filter_append]; rw [hp, hq]⟩

/-- The end of life of an object `g` does not speak of, whose state goes to no
gone root. -/
theorem life (h : Fewer g T V a b) (s : StrandId) {o : ObjId} {r : Option Place}
    (plain : Unborn g o) (shown : ∀ d, r = some d → g.root d.root = false) :
    Res True (Owing g T V) (endOfLife a s o r) (endOfLife b s o r) := by
  simp only [endOfLife]
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> simp only [ha, hb]
  · exact .error _ _
  · obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
    obtain ⟨xk, xh, xe, xl, xc⟩ := x
    dsimp only at l₁ l₂ l₃ l₄ l₅
    subst l₁
    have alive : xl = y.live := by rw [l₅, plain.2.1]; simp
    have he := (h.setObj (x := { kind := y.kind, handles := xh, ended := xe, live := false, claims := xc })
      (y := { y with live := false }) ⟨rfl, l₂, l₃, l₄, by simp, l₆⟩).emit s [.endOfLife o r.isSome]
    have walks : ∀ i, ((a.setObj o { kind := y.kind, handles := xh, ended := xe, live := false, claims := xc }).emit
        s [.endOfLife o r.isSome]).walk? i =
        ((b.setObj o { y with live := false }).emit s [.endOfLife o r.isSome]).walk? i :=
      fun i => he.view fun m => m.walk? i
    simp only [alive, walks]
    split
    · exact .error _ _
    · cases r with
      | none =>
        dsimp only
        split
        · exact .ok ⟨he, rfl⟩
        · exact .error _ _
      | some d =>
        have dest := shown d rfl
        have root : g.root (y.kind.root o) = false := plain.2.2 y.kind
        dsimp only
        simp only [he.store, exists_without _ dest]
        split
        · exact .error _ _
        · simp only [get?_without _ (p := ⟨y.kind.root o, []⟩) root]
          split
          · exact .error _ _
          · rename_i state _
            simp only [setRoot_without _ root, put_without _ dest]
            cases put : Store.put _ d (some state.received) with
            | none => exact .error _ _
            | some t =>
              exact .ok ⟨(he.withStore ((goneRoots_put dest put).trans (goneRoots_setRoot root _))).emit _ _, rfl⟩

theorem release (h : Fewer g T V a b) (w : Owned → List ObjId) (s : StrandId) {p : Place}
    (shown : g.root p.root = false) :
    Res (∀ v, b.store.get? p = some (.owned v) → Enough a (w v)) (Owing g T V)
      (Kernel.release w a s p) (Kernel.release w b s p) := by
  simp only [Kernel.release, h.store, get?_without _ shown, put_without _ shown]
  cases held : b.store.get? p with
  | none => exact .error _ _
  | some x =>
    cases put : b.store.put p none with
    | none => exact .error _ _
    | some t =>
      have he := (h.withStore (goneRoots_put shown put)).emit s [.access { kind := .consume, place := p }]
      cases x with
      | ref => exact .ok ⟨he, rfl⟩
      | range => exact .ok ⟨he, rfl⟩
      | owned v =>
        have count : ∀ (m : Machine P), (∀ i, m.outstanding i = a.outstanding i) →
            (∀ v', some (Held.owned v) = some (.owned v') → Enough a (w v')) → Enough m (w v) :=
          fun m same e i => by rw [same]; exact e v rfl i
        simp only [Option.map_some]
        split
        · exact (he.endMany s (w v)).mono (count _ fun i => HandleCount.outstanding_emit _ _ _ _)
        · exact ((he.emit s [.free v.allocations]).endMany s (w v)).mono
            (count _ fun i => (HandleCount.outstanding_emit _ _ _ _).trans (HandleCount.outstanding_emit _ _ _ _))

theorem _root_.Kernel.MoreHandles.Gone.Fits.closes (fits : g.Fits) {p : Place} (gone : g.root p.root = true)
    (m : Machine P) (s : StrandId) (hs : List ObjId) (d : Place) : ∃ e, Kernel.close m s hs p d = .error e := by
  have no : ({ kind := .consume, place := p } : Access).defined m.store hs = false :=
    fits.undefined (a := { kind := .consume, place := p }) gone (by simp) rfl m.store hs
  simp only [Kernel.close, no]
  split <;> first | contradiction | exact ⟨_, rfl⟩

theorem close (h : Fewer g T V a b) (s : StrandId) (hs : List ObjId) (p d : Place) :
    Res (∀ o, b.store.get? p = some (.owned (.handle o)) → 0 < a.outstanding o) (Owing g T V)
      (Kernel.close a s hs p d) (Kernel.close b s hs p d) := by
  cases gone : g.root p.root with
  | true =>
    obtain ⟨_, hl⟩ := h.fits.closes gone a s hs d
    obtain ⟨_, hr⟩ := h.fits.closes gone b s hs d
    rw [hl, hr]
    exact .error _ _
  | false =>
    simp only [Kernel.close, h.store, get?_without _ gone, put_without _ gone,
      defined_without b.store (a := { kind := .consume, place := p }) hs gone]
    cases ({ kind := .consume, place := p } : Access).defined b.store hs <;>
      cases ({ kind := .write, place := d } : Access).admitted hs <;> try exact .error _ _
    cases held : b.store.get? p with
    | none => exact .error _ _
    | some x =>
      cases x with
      | ref => exact .error _ _
      | range => exact .error _ _
      | owned v =>
        cases v with
        | handle o =>
          cases put : b.store.put p none with
          | none => exact .error _ _
          | some t =>
            exact (((h.withStore (goneRoots_put gone put)).emit s _).endOne s o (some d)).mono fun e => by
              rw [HandleCount.outstanding_emit]
              exact e o rfl
        | _ => exact .error _ _

/-! ## Starting and joining members -/

/-- Two results of starting members: related machines and one list. -/
def Together (g : Gone) (T V : Array Event) {α : Type} (x y : Machine P × List α) : Prop :=
  Fewer g T V x.1 y.1 ∧ x.2 = y.2

theorem Together.cons {α : Type} {x y : Machine P × List α} {v : α} (h : Together g T V x y) :
    Together g T V (x.1, v :: x.2) (y.1, v :: y.2) :=
  ⟨h.1, congrArg (List.cons v) h.2⟩

theorem start (h : Fewer g T V a b) (s o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (i : Nat) (ms : List (P × List (String × Held))) :
    Together g T V (startMembers a s o site cs r i ms) (startMembers b s o site cs r i ms) := by
  induction ms generalizing a b i with
  | nil => exact ⟨h, rfl⟩
  | cons m ms ih =>
    obtain ⟨entry, args⟩ := m
    simp only [startMembers, h.counts]
    apply Together.cons
    apply ih
    exact ((((h.bind _ _).push _).key _).setCounts _ _).emit _ _

theorem inOrder (h : Fewer g T V a b) (o : StrandId) (site i : Nat)
    (ms : List (P × List (String × Held))) :
    Together g T V (inOrderMembers a o site i ms) (inOrderMembers b o site i ms) := by
  induction ms generalizing a b i with
  | nil => exact ⟨h, rfl⟩
  | cons m ms ih =>
    obtain ⟨entry, args⟩ := m
    simp only [inOrderMembers, h.counts]
    apply Together.cons
    apply ih
    exact ((h.bind _ _).key _).setCounts _ _

theorem copies (h : Fewer g T V a b) (act : ActId) (c : CellPart) :
    a.store.get? (c.copy act) = b.store.get? (c.copy act) :=
  h.get (p := c.copy act) (h.fits.binding act (copyName c.index))

theorem reduce (h : Fewer g T V a b) (s : StrandId) (r : StrandReach)
    (acts : List ActId) (c : CellPart) :
    Res True (Fewer g T V) (reduceCell a s r acts c) (reduceCell b s r acts c) := by
  simp only [reduceCell, h.copies]
  split
  · cases gone : g.root (c.cell.redirectBy r.redirect).root with
    | false =>
      rw [h.get gone]
      split
      · split
        · exact .error _ _
        · exact (h.emit _ _).write _ _ _ _
      · exact .error _ _
    | true =>
      have none : a.store.get? (c.cell.redirectBy r.redirect) = none := by rw [h.store, get?_gone _ gone]
      have no : ∀ (m : Machine P) (v : Held),
          lifecycleWrite m s r.writeHolding (c.cell.redirectBy r.redirect) v = .error whyWriteUndefined := by
        intro m v
        simp only [lifecycleWrite, h.fits.undefined
          (a := { kind := .write, place := c.cell.redirectBy r.redirect }) gone (by simp) rfl]
      simp only [none, no]
      split
      · split <;> exact .error _ _
      · exact .error _ _
  · split
    · exact (h.emit _ _).write _ _ _ _
    · exact .ok (h.emit _ _)

theorem reduceParts (h : Fewer g T V a b) (s : StrandId) (r : StrandReach) (acts : List ActId)
    (cs : List CellPart) :
    Res True (Fewer g T V) (Kernel.reduceParts a s r acts cs) (Kernel.reduceParts b s r acts cs) := by
  induction cs generalizing a b with
  | nil => exact .ok h
  | cons c cs ih =>
    simp only [Kernel.reduceParts]
    rcases (h.reduce s r acts c).sure with ⟨_, _, ha, hb⟩ | ⟨_, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _ _
    · apply ih; exact he

theorem reduceAll (h : Fewer g T V a b) (s : StrandId) (r : StrandReach)
    (acts : List ActId) (i : Nat) (cs : List Cell) :
    Res True (Fewer g T V) (reduceCells a s r acts i cs) (reduceCells b s r acts i cs) := by
  unfold reduceCells
  rw [joinedParts_congr (fun act _ j => h.get (p := copyPlace act j) (h.fits.binding act (copyName j))) cs i]
  exact (h.emit _ _).reduceParts s r acts _

theorem results (h : Fewer g T V a b) (s : StrandId) (r : StrandReach) (ids : List StrandId) :
    Res True (Fewer g T V) (joinResults a s r ids) (joinResults b s r ids) := by
  induction ids generalizing a b with
  | nil => exact .ok h
  | cons i ids ih =>
    simp only [joinResults]
    rcases h.lookup i with ⟨ha, hb⟩ | ⟨x, k, wn, ps, ha, hb, _⟩ <;> simp only [ha, hb]
    · exact ih h
    · cases x.resultTo with
      | none => exact ih h
      | some d =>
        cases x.result with
        | none => exact .error _ _
        | some v =>
          rcases (h.write s r.writeHolding (d.redirectBy r.redirect) v).sure with
            ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
          · exact .error _ _
          · exact ih he

theorem waiting (h : Fewer g T V a b) (ids : List StrandId) :
    waitingAtJoin a ids = waitingAtJoin b ids := by
  unfold waitingAtJoin
  congr 1
  funext i
  rcases h.lookup i with ⟨ha, hb⟩ | ⟨_, _, _, _, ha, hb, _⟩ <;> rw [ha, hb] <;> rfl

theorem child (h : Fewer g T V a b) (ids : List StrandId) (d : Place) :
    (ids.find? fun i => match a.strand? i with
      | some x => x.resultTo == some d
      | none => false) =
    (ids.find? fun i => match b.strand? i with
      | some x => x.resultTo == some d
      | none => false) := by
  congr 1
  funext i
  rcases h.lookup i with ⟨ha, hb⟩ | ⟨_, _, _, _, ha, hb, _⟩ <;> rw [ha, hb] <;> rfl

/-! ## The accesses of a row and of a guard's test -/

end Fewer

/-- The two results of a row: the same events and control, on the store
without the gone roots and on the whole; both stuck; or only the first stuck,
and the row's accesses on the whole store name a gone root. -/
inductive RowRes (g : Gone) : RowResult P → RowResult P → Prop
  | ok (t : Store) (evs : List RowEvent) (ctl : Control P) (kept : goneRoots g.root t = g.kept) :
      RowRes g (.ok (t.without g.root) evs ctl) (.ok t evs ctl)
  | stuck (why why' : String) : RowRes g (.stuck why) (.stuck why')
  | needs (why : String) (y : RowResult P)
      (names : ∀ t evs ctl, y = .ok t evs ctl → ∃ a ∈ RowEvent.accesses evs, g.root a.place.root = true) :
      RowRes g (.stuck why) y

private theorem named {g : Gone} {r : StrandReach} {row : Row P} {s t : Store} {acc : List RowEvent} {a : Access}
    {v : Option Held} {evs : List RowEvent} {ctl : Control P} (gone : g.root a.place.root = true)
    (h : execRow r row s (acc ++ [.access a v]) = .ok t evs ctl) :
    ∃ a ∈ RowEvent.accesses evs, g.root a.place.root = true := by
  obtain ⟨more, rfl⟩ := own_execRow_extends _ _ _ _ _ _ _ h
  exact ⟨a, by simp [RowEvent.accesses], gone⟩

theorem row {g : Gone} (fits : g.Fits) (r : StrandReach) (row : Row P) :
    ∀ (s : Store) (acc : List RowEvent), goneRoots g.root s = g.kept →
      RowRes g (execRow r row (s.without g.root) acc) (execRow r row s acc) := by
  induction row with
  | read p k ih =>
    intro s acc kept
    cases gone : g.root (p.redirectBy r.redirect).root with
    | false =>
      simp only [execRow, get?_without s gone,
        defined_without s (a := { kind := .read, place := p.redirectBy r.redirect }) r.holding gone]
      split
      · exact ih _ s _ kept
      · exact .stuck _ _
    | true =>
      have stuck : ∃ why, execRow r (.read p k) (s.without g.root) acc = .stuck why := by
        simp only [execRow, get?_gone s gone]
        split <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨why, e⟩ := stuck
      rw [e]
      refine .needs _ _ fun t evs ctl h => ?_
      simp only [execRow] at h
      split at h
      · exact named gone h
      · cases h
  | consume p k mark ih =>
    intro s acc kept
    cases gone : g.root (p.redirectBy r.redirect).root with
    | false =>
      simp only [execRow, get?_without s gone, put_without s gone,
        defined_without s (a := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark })
          r.writeHolding gone]
      cases ({ kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } : Access).defined s
        r.writeHolding with
      | false => exact .stuck _ _
      | true =>
        cases s.get? (p.redirectBy r.redirect) with
        | none => exact .stuck _ _
        | some v =>
          cases put : s.put (p.redirectBy r.redirect) none with
          | none => exact .stuck _ _
          | some t => exact ih _ t _ ((goneRoots_put gone put).trans kept)
    | true =>
      have no := fun t => fits.undefined
        (a := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }) gone (by simp) rfl t
          r.writeHolding
      simp only [execRow, no]
      exact .stuck _ _
  | write p v next ih =>
    intro s acc kept
    cases gone : g.root (p.redirectBy r.redirect).root with
    | false =>
      simp only [execRow, put_without s gone,
        defined_without s (a := { kind := .write, place := p.redirectBy r.redirect }) r.writeHolding gone]
      cases ({ kind := .write, place := p.redirectBy r.redirect } : Access).defined s r.writeHolding with
      | false => exact .stuck _ _
      | true =>
        cases put : s.put (p.redirectBy r.redirect) (some v) with
        | none => exact .stuck _ _
        | some t => exact ih t _ ((goneRoots_put gone put).trans kept)
    | true =>
      have no := fun t => fits.undefined (a := { kind := .write, place := p.redirectBy r.redirect }) gone
        (by simp) rfl t r.writeHolding
      simp only [execRow, no]
      exact .stuck _ _
  | claim p update k ih =>
    intro s acc kept
    cases gone : g.root (p.redirectBy r.redirect).root with
    | false =>
      simp only [execRow, get?_without s gone, put_without s gone,
        defined_without s (a := { kind := .write, place := p.redirectBy r.redirect, claim := true })
          r.writeHolding gone]
      split
      · split
        · exact ih _ s _ kept
        · rename_i new _
          cases put : s.put (p.redirectBy r.redirect) (some new) with
          | none => exact .stuck _ _
          | some t => exact ih _ t _ ((goneRoots_put gone put).trans kept)
      · exact .stuck _ _
    | true =>
      have stuck : ∃ why, execRow r (.claim p update k) (s.without g.root) acc = .stuck why := by
        simp only [execRow, get?_gone s gone]
        split <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨why, e⟩ := stuck
      rw [e]
      refine .needs _ _ fun t evs ctl h => ?_
      simp only [execRow] at h
      split at h
      · split at h
        · exact named gone h
        · split at h
          · exact named gone h
          · cases h
      · cases h
  | outside why =>
    intro s acc kept
    exact .stuck _ _
  | finish c =>
    intro s acc kept
    exact .ok s acc c kept

/-- The two results of a guard's test, as `RowRes` has them of a row. -/
inductive TestRes (g : Gone) : Except String (Bool × List Access) → Except String (Bool × List Access) → Prop
  | ok (v : Bool × List Access) : TestRes g (.ok v) (.ok v)
  | error (e e' : String) : TestRes g (.error e) (.error e')
  | needs (e : String) (y : Except String (Bool × List Access))
      (names : ∀ v reads, y = .ok (v, reads) → ∃ a ∈ reads, g.root a.place.root = true) : TestRes g (.error e) y

theorem evalTest_extends {hs : List ObjId} (test : Test) : ∀ {s : Store} {acc : List Access} {v : Bool}
    {reads : List Access}, evalTest hs test s acc = .ok (v, reads) → ∃ more, reads = acc ++ more := by
  induction test with
  | read p k ih =>
    intro s acc v reads h
    simp only [evalTest] at h
    split at h
    · cases h
    · obtain ⟨more, rfl⟩ := ih _ h
      exact ⟨_, List.append_assoc _ _ _⟩
    · cases h
  | result b =>
    intro s acc v reads h
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨[], by rw [List.append_nil]; exact h.2.symm⟩
  | outside why =>
    intro s acc v reads h
    cases h

theorem test {g : Gone} (hs : List ObjId) (test : Test) (s : Store) : ∀ acc : List Access,
    TestRes g (evalTest hs test (s.without g.root) acc) (evalTest hs test s acc) := by
  induction test with
  | read p k ih =>
    intro acc
    cases gone : g.root p.root with
    | false =>
      simp only [evalTest, get?_without s gone, defined_without s (a := { kind := .read, place := p }) hs gone]
      split
      · exact .error _ _
      · exact ih _ _
      · exact .error _ _
    | true =>
      have none : ∃ e, evalTest hs (.read p k) (s.without g.root) acc = .error e := by
        simp only [evalTest, get?_gone s gone]
        split <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨why, e⟩ := none
      rw [e]
      refine .needs _ _ fun v reads h => ?_
      simp only [evalTest] at h
      split at h
      · cases h
      · obtain ⟨more, rfl⟩ := evalTest_extends _ h
        exact ⟨{ kind := .read, place := p }, by simp, gone⟩
      · cases h
  | result b =>
    intro acc
    exact .ok _
  | outside why =>
    intro acc
    exact .error _ _

/-! ## The control of a row -/

/-- A strand that takes no step. -/
def Halts (x : StrandStep P) : Prop := ∀ m e, x ≠ .next m e

theorem halts_stop {s : Stop} : Halts (.stop s : StrandStep P) := by
  intro m e h
  cases h

/-- The two results of a strand's turn, as `Res` has them of an operation. -/
inductive Ans (g : Gone) (T V : Array Event) (clear : Prop) : StrandStep P → StrandStep P → Prop
  | next {m n : Machine P} (h : Fewer g T V m n) (es : List Effect) : Ans g T V clear (.next m es) (.next n es)
  | halt {x y : StrandStep P} (hx : Halts x) (hy : Halts y) : Ans g T V clear x y
  | needs {x y : StrandStep P} (hx : Halts x) (h : ¬ clear) : Ans g T V clear x y

namespace Ans

variable {g : Gone} {T V : Array Event} {clear clear' : Prop} {x y : StrandStep P}

theorem mono (h : Ans g T V clear x y) (weak : clear' → clear) : Ans g T V clear' x y := by
  cases h with
  | next h es => exact .next h es
  | halt hx hy => exact .halt hx hy
  | needs hx no => exact .needs hx (no ∘ weak)

theorem stops {s s' : Stop} : Ans g T V clear (.stop s : StrandStep P) (.stop s') := .halt halts_stop halts_stop

end Ans

private theorem claims_rest (m : Machine P) (xs : List Access) :
    (m.noteClaims xs).origins = m.origins ∧ (m.noteClaims xs).store = m.store := by
  unfold Machine.noteClaims
  induction xs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ⟨(ih _).1.trans ?_, (ih _).2.trans ?_⟩ <;> (split <;> first | rfl | (split <;> rfl))

private theorem counts_after (m : Machine P) (t : Store) (s : StrandId) (ks : List EvKind) (xs : List Access)
    (o : StrandId) : ((({ m with store := t } : Machine P).emit s ks).noteClaims xs).counts o = m.counts o := by
  unfold Machine.counts
  rw [(claims_rest _ _).1]
  unfold Machine.emit
  split <;> rfl

theorem store_after (m : Machine P) (t : Store) (s : StrandId) (ks : List EvKind) (xs : List Access) :
    ((({ m with store := t } : Machine P).emit s ks).noteClaims xs).store = t := by
  rw [(claims_rest _ _).2, Machine.emit_store]

/-- What a control needs of the first machine `a` beyond what both have: each
handle it ends, and one of the object it takes a further handle of. `t` is
the second machine's store after the row's accesses, `st` the strand. -/
def CtlClear (a : Machine P) (t : Store) (st : Strand P) : Control P → Prop
  | .share o _ _ => 0 < a.outstanding o
  | .close p _ _ => ∀ o, t.get? (st.reached p) = some (.owned (.handle o)) → 0 < a.outstanding o
  | .atomicBegin o hd _ => Enough a (hd.held o)
  | .atomicEnd _ => Enough a st.holding
  | _ => True

namespace Fewer

variable {g : Gone} {T V : Array Event} {a b : Machine P} {clear : Prop}

theorem install (h : Fewer g T V a b) {x y : Strand P} {es : List Effect} (hs : strip g x = strip g y) :
    Ans g T V clear (.next (a.setStrand x) es) (.next (b.setStrand y) es) := .next (h.set hs) es

theorem held (h : Fewer g T V a b) (act : ActId) (cs : List Place) :
    a.store.held act cs = b.store.held act cs := by
  rw [h.store, held_without h.fits.binding]

theorem activation (h : Fewer g T V a b) (act : ActId) : a.store.activation act = b.store.activation act := by
  rw [h.store, activation_without h.fits.binding]

private theorem ok_ok {x y : Except String (Machine P)} (p : Res True (Fewer g T V) x y) {m n : Machine P}
    (hx : x = .ok m) (hy : y = .ok n) : Fewer g T V m n := by
  subst hx hy
  cases p with
  | ok h => exact h

private theorem ok_error {x y : Except String (Machine P)} (p : Res True (Fewer g T V) x y) {m : Machine P}
    {e : String} (hx : x = .ok m) (hy : y = .error e) : False := by
  subst hx hy
  cases p

private theorem error_ok {x y : Except String (Machine P)} (p : Res True (Fewer g T V) x y) {n : Machine P}
    {e : String} (hx : x = .error e) (hy : y = .ok n) : False := by
  subst hx hy
  cases p with
  | needs _ _ no => exact no trivial

private theorem goto_strip {x y : Strand P} {p : P} (h : strip g x = strip g y) :
    strip g (x.goto p) = strip g (y.goto p) := by
  have same : (strip g x).frames = (strip g y).frames := congrArg Strand.frames h
  have hf : x.frames = y.frames := same
  cases he : y.frames with
  | nil => simpa only [Strand.goto, hf, he] using h
  | cons f fs =>
    simp only [Strand.goto, hf, he]
    exact congrArg (fun t : Strand P => { t with frames := { f with point := p } :: fs }) h

section
variable (h : Fewer g T V a b) (env : Env) (st : Strand P) (k : Nat) (wn : StepCongr.Carried) (f : Frame P)
  (fs : List (Frame P))
  (xs : List Access) (es : List Effect)
include h

set_option maxHeartbeats 2000000 in
theorem ctlReturn (results : List Owned) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs (.ret results) xs es)
      (applyControl env b st f fs (.ret results) xs es) := by
  cases fs with
  | nil =>
    simp only [applyControl, h.held, List.isEmpty_nil, Bool.and_true, ↓reduceIte, StepCongr.changeSteps_writes]
    repeat' split
    all_goals first
      | exact .stops
      | exact .next ((h.finish _).emit _ _) _
      | exact (h.lastReturn _ _).install rfl
      | (rename_i hx _ _ hy; exact (ok_ok (h.write _ _ _ _) hx hy).install rfl)
      | (rename_i hx _ _ hy; exact (ok_error (h.write _ _ _ _) hx hy).elim)
      | (rename_i hx _ _ hy; exact (error_ok (h.write _ _ _ _) hx hy).elim)
  | cons g' rest =>
    have hd := (h.emitActivationEnd st.id f.act).dropActivations [f.act]
    simp only [applyControl, h.held, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals first
      | exact .stops
      | (rename_i hx _ _ hy; exact (ok_ok (hd.writePairs _ _ _) hx hy).install rfl)
      | (rename_i hx _ _ hy; exact (ok_error (hd.writePairs _ _ _) hx hy).elim)
      | (rename_i hx _ _ hy; exact (error_ok (hd.writePairs _ _ _) hx hy).elim)

theorem ctlCall (entry : P) (args : List (String × Held)) (dests : List Place) (resume : P) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs
      (.call entry args dests resume) xs es)
      (applyControl env b st f fs (.call entry args dests resume) xs es) := by
  simp only [applyControl, h.counts]
  exact (((h.bind _ _).emit _ _).setCounts _ _).install rfl

theorem ctlTail (entry : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs (.tail entry args rel) xs es)
      (applyControl env b st f fs (.tail entry args rel) xs es) := by
  simp only [applyControl, h.counts, StepCongr.changeSteps_writes, StepCongr.changeSteps_reached]
  repeat' split
  all_goals first
    | exact .stops
    | exact (((h.bind _ _).emit _ _).setCounts _ _).install rfl

theorem ctlStart (entry : P) (args : List (String × Held)) (dest : Option Place) (next : P)
    (w : Option (Owned → List ObjId)) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs
      (.start entry args dest next w) xs es)
      (applyControl env b st f fs (.start entry args dest next w) xs es) := by
  simp only [applyControl, h.counts]
  exact ((((h.bind _ _).push _).setCounts _ _).emit _ _).install rfl

theorem ctlJoinOne (d : Place) (next : P) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs (.joinOne d next) xs es)
      (applyControl env b st f fs (.joinOne d next) xs es) := by
  have same := h.child f.children d
  simp only [applyControl]
  generalize (f.children.find? fun i => match a.strand? i with
    | some x => x.resultTo == some d
    | none => false) = found at same ⊢
  subst same
  split
  · rename_i heq
    erw [heq]
    exact h.install rfl
  · rename_i heq
    erw [heq]
    exact .stops

theorem ctlOverlap (ms : List (P × List (String × Held))) (cs : List Cell) (next : P) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs (.overlap ms cs next) xs es)
      (applyControl env b st f fs (.overlap ms cs next) xs es) := by
  let c := b.counts f.origin
  have hc := h.setCounts f.origin { c with sites := c.sites + 1 }
  simp only [applyControl, h.counts, StepCongr.changeSteps_reach]
  split
  · obtain ⟨hp, hi⟩ := hc.start st.id f.origin c.sites cs st.reach 0 ms
    apply (hp.noteLaunch _ _ _).install
    rw [hi]
    rfl
  · obtain ⟨hp, hi⟩ := hc.inOrder f.origin c.sites 0 ms
    rw [hi]
    exact ((hp.emit _ _).noteLaunch _ _ _).install rfl

theorem ctlCreate (new : ∀ o : ObjId, ¬ o.2 < (b.counts o.1).creations → Unborn g o)
    (kind : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (next : P) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs (.create kind w v d next) xs es)
      (applyControl env b st f fs (.create kind w v d next) xs es) := by
  simp only [applyControl, h.counts, StepCongr.changeSteps_writes, StepCongr.changeSteps_reached]
  rcases (h.create st.id st.writes (new (f.origin, (b.counts f.origin).creations) (Nat.lt_irrefl _)) kind w v
      (st.reached d)).sure with ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
  · exact .stops
  · exact (he.setCounts _ _).install rfl

theorem ctlShare (o : ObjId) (d : Place) (next : P) :
    Ans g T V (0 < a.outstanding o) (applyControl env a { st with steps := k, windows := wn } f fs
      (.share o d next) xs es)
      (applyControl env b st f fs (.share o d next) xs es) := by
  simp only [applyControl, StepCongr.changeSteps_writes, StepCongr.changeSteps_reached]
  rcases (h.share st.id st.writes o (st.reached d)).out with
    ⟨_, _, hl, hr⟩ | ⟨_, hl, no⟩ | ⟨_, _, he, hl, hr⟩
  · simp only [hl, hr]
    exact .stops
  · simp only [hl]
    exact .needs halts_stop no
  · simp only [hl, hr]
    exact he.install rfl

theorem ctlClose (p d : Place) (next : P) :
    Ans g T V (∀ o, b.store.get? (st.reached p) = some (.owned (.handle o)) → 0 < a.outstanding o)
      (applyControl env a { st with steps := k, windows := wn } f fs (.close p d next) xs es)
      (applyControl env b st f fs (.close p d next) xs es) := by
  simp only [applyControl, StepCongr.changeSteps_writes, StepCongr.changeSteps_reached]
  cases gone : g.root (st.reached p).root with
  | true =>
    obtain ⟨_, hl⟩ := h.fits.closes gone a st.id st.writes (st.reached d)
    obtain ⟨_, hr⟩ := h.fits.closes gone b st.id st.writes (st.reached d)
    simp only [hl, hr]
    exact .stops
  | false =>
    rw [h.get gone]
    rcases (h.close st.id st.writes (st.reached p) (st.reached d)).out with
      ⟨_, _, hl, hr⟩ | ⟨_, hl, no⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, ⟨he, hp⟩, hl, hr⟩
    · simp only [hl, hr]
      exact .stops
    · simp only [hl]
      exact .needs halts_stop no
    · simp only [hl, hr]
      exact he.install (by simp only [strip, List.filter_append]; rw [hp])

theorem ctlScopeExit (ends : List String) (rel : List (Place × (Owned → List ObjId))) (next : P) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs (.scopeExit ends rel next) xs es)
      (applyControl env b st f fs (.scopeExit ends rel next) xs es) := by
  simp only [applyControl, StepCongr.changeSteps_writes, StepCongr.changeSteps_reached]
  split
  · split
    · exact h.install rfl
    · exact (h.emit _ _).install rfl
  · exact .stops

theorem ctlAtomicBegin (o : ObjId) (hd : Atomic) (next : P) :
    Ans g T V (Enough a (hd.held o)) (applyControl env a { st with steps := k, windows := wn } f fs
      (.atomicBegin o hd next) xs es)
      (applyControl env b st f fs (.atomicBegin o hd next) xs es) := by
  simp only [applyControl, StepCongr.changeSteps_reach]
  by_cases ht : (!st.reach.holding.isEmpty) = true
  · erw [ite_eq_left ht, ite_eq_left ht]
    exact .stops
  · erw [ite_eq_right ht, ite_eq_right ht]
    rcases (h.beginAll st.id (hd.held o)).out with ⟨_, _, hl, hr⟩ | ⟨_, hl, no⟩ | ⟨_, _, he, hl, hr⟩
    · simp only [hl, hr]
      exact .stops
    · simp only [hl]
      exact .needs halts_stop no
    · simp only [hl, hr]
      exact he.install rfl

theorem ctlAtomicEnd (next : P) :
    Ans g T V (Enough a st.holding) (applyControl env a { st with steps := k, windows := wn } f fs
      (.atomicEnd next) xs es)
      (applyControl env b st f fs (.atomicEnd next) xs es) := by
  simp only [applyControl]
  rcases (h.complete st.id st.holding).out with
    ⟨_, _, hl, hr⟩ | ⟨_, hl, no⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, ⟨he, hp⟩, hl, hr⟩
  · simp only [hl, hr]
    exact .stops
  · simp only [hl]
    exact .needs halts_stop no
  · simp only [hl, hr]
    exact he.install (by simp only [strip, List.filter_append]; rw [hp])

set_option maxHeartbeats 2000000 in
theorem ctlHost (fn : HostFn) (args : List Owned) (waits : Bool) (d : Place) (ws : List Place) (next : P) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs
      (.host fn args waits d ws next) xs es)
      (applyControl env b st f fs (.host fn args waits d ws next) xs es) := by
  have hc := h.setCounts f.origin
    { b.counts f.origin with hostCalls := (b.counts f.origin).hostCalls + 1 }
  cases waits with
  | true =>
    simp only [applyControl, h.counts, ↓reduceIte]
    split
    · exact .stops
    · exact (hc.emit _ _).install rfl
  | false =>
    simp only [applyControl, h.counts, StepCongr.changeSteps_writes, StepCongr.changeSteps_reached,
      Bool.false_eq_true, ↓reduceIte]
    rcases ((hc.emit st.id [.hostNow fn args (b.counts f.origin).hostCalls
          (env.inputs.hostOutcome f.origin (b.counts f.origin).hostCalls)
          (((ws.map st.reached).zip (env.inputs.hostWrites f.origin (b.counts f.origin).hostCalls)).map Prod.snd)
          xs]).writePairs st.id st.writes
        ((ws.map st.reached).zip (env.inputs.hostWrites f.origin (b.counts f.origin).hostCalls))).sure with
      ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .stops
    · rcases (he.write st.id st.writes (st.reached d)
          (env.inputs.hostOutcome f.origin (b.counts f.origin).hostCalls)).sure with
        ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
      · exact .stops
      · exact he.install rfl

theorem ctlInput (d : Place) (next : P) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs (.input d next) xs es)
      (applyControl env b st f fs (.input d next) xs es) := by
  simp only [applyControl, h.counts, StepCongr.changeSteps_writes, StepCongr.changeSteps_reached]
  rcases (h.write st.id st.writes (st.reached d) (env.inputs.inputValue f.origin (b.counts f.origin).inputs)).sure
    with ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
  · exact .stops
  · exact (he.setCounts _ _).install rfl

theorem ctlEnd (fn : HostFn) (args : List Owned) (status : Held) (dest : Option Place) :
    Ans g T V clear (applyControl env a { st with steps := k, windows := wn } f fs
      (.endExecution fn args status dest) xs es)
      (applyControl env b st f fs (.endExecution fn args status dest) xs es) := by
  simp only [applyControl, h.counts]
  split
  · exact .stops
  · exact .next (((h.finish _).emit _ _).setCounts _ _) _

/-- A control, whatever it is. -/
theorem control (new : ∀ o : ObjId, ¬ o.2 < (b.counts o.1).creations → Unborn g o) (ctl : Control P) :
    Ans g T V (CtlClear a b.store st ctl) (applyControl env a { st with steps := k, windows := wn } f fs ctl xs es)
      (applyControl env b st f fs ctl xs es) := by
  cases ctl with
  | goto => exact h.install rfl
  | call => exact h.ctlCall env st k wn f fs xs es _ _ _ _
  | ret => exact h.ctlReturn env st k wn f fs xs es _
  | tail => exact h.ctlTail env st k wn f fs xs es _ _ _
  | start => exact h.ctlStart env st k wn f fs xs es _ _ _ _ _
  | join => exact h.install rfl
  | joinOne => exact h.ctlJoinOne env st k wn f fs xs es _ _
  | overlap => exact h.ctlOverlap env st k wn f fs xs es _ _ _
  | create => exact h.ctlCreate env st k wn f fs xs es new _ _ _ _ _
  | share => exact h.ctlShare env st k wn f fs xs es _ _ _
  | close => exact h.ctlClose env st k wn f fs xs es _ _ _
  | scopeExit => exact h.ctlScopeExit env st k wn f fs xs es _ _ _
  | atomicBegin => exact h.ctlAtomicBegin env st k wn f fs xs es _ _ _
  | atomicEnd => exact h.ctlAtomicEnd env st k wn f fs xs es _
  | host => exact h.ctlHost env st k wn f fs xs es _ _ _ _ _ _
  | input => exact h.ctlInput env st k wn f fs xs es _ _
  | endExecution => exact h.ctlEnd env st k wn f fs xs es _ _ _ _

end

/-! ## A row, an owed step and a step of a begun statement -/

/-- What the row at the head of strand `st` needs of the first machine: its
accesses name no gone root, and `CtlClear`. -/
def _root_.Kernel.MoreHandles.RowClear [Code C P] (c : C) (g : Gone) (a b : Machine P) (st : Strand P) : Prop :=
  ∀ f callers, st.frames = f :: callers → ∀ t evs ctl,
    execRow st.reach (Code.rowAt c f.point f.act) b.store [] = .ok t evs ctl →
    (∀ x ∈ RowEvent.accesses evs, g.root x.place.root = false) ∧ CtlClear a t st ctl

theorem stepRow [Code C P] (h : Fewer g T V a b)
    (new : ∀ o : ObjId, ¬ o.2 < (b.counts o.1).creations → Unborn g o) (c : C) (env : Env) (st : Strand P)
    (k : Nat) (wn : StepCongr.Carried) : Ans g T V (RowClear c g a b st)
      (rowStep c env a { st with steps := k, windows := wn }) (rowStep c env b st) := by
  simp only [rowStep, StepCongr.changeSteps_reach]
  split
  · exact .stops
  · rename_i f fs frames
    have r := row h.fits st.reach (Code.rowAt c f.point f.act) b.store [] h.kept
    rw [← h.store] at r
    generalize left : execRow st.reach (Code.rowAt c f.point f.act) a.store [] = x at r ⊢
    generalize right : execRow st.reach (Code.rowAt c f.point f.act) b.store [] = y at r ⊢
    cases r with
    | stuck => exact .stops
    | needs why y names =>
      cases y with
      | stuck => exact .stops
      | ok t evs ctl =>
        refine .needs halts_stop fun clear => ?_
        obtain ⟨x, mem, gone⟩ := names t evs ctl rfl
        have := (clear f fs frames t evs ctl right).1 x mem
        rw [gone] at this
        cases this
    | ok t evs ctl kept =>
      have start : Fewer g T V { a with store := t.without g.root } { b with store := t } :=
        h.withStore (kept.trans h.kept.symm)
      have plain := execRow_plain _ right fun _ mem => absurd mem List.not_mem_nil
      have at1 := (start.emitLike st.id
        ((Unrecorded.clearKinds_stamp (rowStamp c a (t.without g.root) { st with steps := k, windows := wn } f fs ctl)
          plain).trans (Unrecorded.clearKinds_stamp (rowStamp c b t st f fs ctl) plain).symm)).claims
            (RowEvent.accesses evs)
      have counted : ∀ o, ((({ b with store := t } : Machine P).emit st.id
          ((rowStamp c b t st f fs ctl).kinds evs)).noteClaims (RowEvent.accesses evs)).counts o = b.counts o :=
        fun o => counts_after _ _ _ _ _ _
      refine (at1.control env (windowStrand st fs ctl (windowBoundary c b.store t st f fs ctl)) k
        (windowStrand { st with steps := k, windows := wn } fs ctl
          (windowBoundary c a.store (t.without g.root) { st with steps := k, windows := wn } f fs ctl)).windows f fs _ _
        (fun o no => new o (by rw [← counted]; exact no)) ctl).mono fun clear => ?_
      have ready := (clear f fs frames t evs ctl right).2
      have same : ∀ o, ((({ a with store := t.without g.root } : Machine P).emit st.id
          ((rowStamp c a (t.without g.root) { st with steps := k, windows := wn } f fs ctl).kinds evs)).noteClaims
            (RowEvent.accesses evs)).outstanding o = a.outstanding o :=
        fun o => (outstanding_claims _ _ _).trans (HandleCount.outstanding_emit _ _ _ _)
      rw [store_after]
      cases ctl <;> simp only [CtlClear, Enough, same] at ready ⊢ <;> exact ready

/-- An owed step that is compared reaches no gone root. -/
def _root_.Kernel.MoreHandles.Shown (g : Gone) : Pending → Prop
  | .release p _ => g.root p.root = false
  | .endOfLife _ r => ∀ d, r = some d → g.root d.root = false
  | .drop _ => True

/-- The first machine has the handles that an owed step ends. -/
def _root_.Kernel.MoreHandles.OwedClear (a b : Machine P) : Pending → Prop
  | .release p w => ∀ v, b.store.get? p = some (.owned v) → Enough a (w v)
  | _ => True

section
variable (h : Fewer g T V a b) (st : Strand P) (k : Nat) (wn : StepCongr.Carried) {ps : List Pending}
  (rest : (ps.filter fun q => !g.entry q) = st.pending.filter fun q => !g.entry q)
include h rest

theorem owedRelease {p : Place} (w : Owned → List ObjId) (shown : g.root p.root = false) :
    Ans g T V (∀ v, b.store.get? p = some (.owned v) → Enough a (w v))
      (pendingStep a { st with steps := k, windows := wn, pending := ps } (.release p w))
        (pendingStep b st (.release p w)) := by
  simp only [pendingStep, h.get shown]
  rcases (h.release w st.id shown).out with
    ⟨_, _, hl, hr⟩ | ⟨_, hl, no⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, ⟨he, hp⟩, hl, hr⟩
  · simp only [hl, hr]
    exact .stops
  · simp only [hl]
    exact .needs halts_stop no
  · simp only [hl, hr]
    exact he.install (by simp only [strip, List.filter_append]; rw [hp, rest])

theorem owedLife {o : ObjId} {r : Option Place} (kept : g.entry (.endOfLife o r) = false)
    (shown : ∀ d, r = some d → g.root d.root = false) :
    Ans g T V clear (pendingStep a { st with steps := k, windows := wn, pending := ps } (.endOfLife o r))
      (pendingStep b st (.endOfLife o r)) := by
  have plain : Unborn g o := Classical.byContradiction fun no => by
    rw [h.kinds o no r] at kept
    cases kept
  simp only [pendingStep]
  rcases (h.life st.id plain shown).sure with ⟨_, _, hl, hr⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, ⟨he, hp⟩, hl, hr⟩
  · simp only [hl, hr]
    exact .stops
  · simp only [hl, hr]
    exact he.install (by simp only [strip, List.filter_append]; rw [hp, rest])

theorem owedDrop (act : ActId) (empty : ps.isEmpty = st.pending.isEmpty) :
    Ans g T V clear (pendingStep a { st with steps := k, windows := wn, pending := ps } (.drop act))
      (pendingStep b st (.drop act)) := by
  simp only [pendingStep, h.activation]
  split
  · exact .stops
  · exact ((h.emitActivationEnd st.id act).dropActivations [act]).install
      (by simp only [strip, empty]; rw [rest])

/-- An owed step, whichever it is. -/
theorem owed (x : Pending) (kept : g.entry x = false) (shown : Shown g x)
    (last : ∀ act, x = .drop act → ps.isEmpty = st.pending.isEmpty) :
    Ans g T V (OwedClear a b x) (pendingStep a { st with steps := k, windows := wn, pending := ps } x)
      (pendingStep b st x) := by
  cases x with
  | release => exact h.owedRelease st k wn rest _ shown
  | endOfLife => exact h.owedLife st k wn rest kept shown
  | drop act => exact h.owedDrop st k wn rest act (last act rfl)

end

/-- A step of a begun statement reads no gone root. -/
def _root_.Kernel.MoreHandles.AtomicClear (g : Gone) (b : Machine P) (o : ObjId) (hd : Atomic)
    (seen : List (Held × Nat)) : Prop :=
  (∀ p, hd.words[seen.length]? = some p → g.root p.root = false) ∧
    (hd.words[seen.length]? = none → ∀ v reads, evalTest (hd.held o) (hd.test (seen.map (·.1))) b.store [] =
      .ok (v, reads) → ∀ x ∈ reads, g.root x.place.root = false)

theorem claimCount (h : Fewer g T V a b) (w : ObjId) :
    (a.obj? w).map (·.claims) = (b.obj? w).map (·.claims) := by
  rcases (h.obj w).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> rw [ha, hb]
  exact congrArg some l.2.1

theorem claimMoved (h : Fewer g T V a b) (w : ObjId) (n : Nat) :
    (a.obj? w).map (·.claims != n) = (b.obj? w).map (·.claims != n) := by
  rcases (h.obj w).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> rw [ha, hb]
  exact congrArg (fun c => some (c != n)) l.2.1

theorem busy (h : Fewer g T V a b) (s : StrandId) (o : ObjId) :
    (a.strands.any fun x => x.id != s && x.holding.contains o) =
      (b.strands.any fun x => x.id != s && x.holding.contains o) := by
  have e := congrArg (fun l : List (Strand P) => l.any fun x => x.id != s && x.holding.contains o) h.strands
  simp only [List.any_map] at e
  exact e

theorem atomic (h : Fewer g T V a b) (st : Strand P) (k : Nat) (wn : StepCongr.Carried) (o : ObjId) (hd : Atomic)
    (seen : List (Held × Nat)) (next : P) :
    Ans g T V (AtomicClear g b o hd seen) (atomicStep a { st with steps := k, windows := wn } o hd seen next)
      (atomicStep b st o hd seen next) := by
  cases word : hd.words[seen.length]? with
  | some p =>
    simp only [atomicStep, word]
    cases gone : g.root p.root with
    | true =>
      refine .needs (fun m e eq => ?_) fun clear => ?_
      · have none : a.store.get? p = none := by rw [h.store, get?_gone _ gone]
        rw [none] at eq
        split at eq <;> first | contradiction | cases eq
      · have := clear.1 p word
        rw [gone] at this
        cases this
    | false =>
      have def' : ({ kind := .read, place := p } : Access).defined a.store [] =
          ({ kind := .read, place := p } : Access).defined b.store [] := by
        rw [h.store, defined_without b.store (a := { kind := .read, place := p }) [] gone]
      simp only [h.get gone, def', h.claimCount]
      split
      · exact (h.emit _ _).install rfl
      · exact .stops
  | none =>
    simp only [atomicStep, word, h.busy]
    split
    · exact .stops
    · have t := test (g := g) (hd.held o) (hd.test (seen.map (·.1))) b.store []
      rw [← h.store] at t
      generalize left : evalTest (hd.held o) (hd.test (seen.map (·.1))) a.store [] = x at t ⊢
      generalize right : evalTest (hd.held o) (hd.test (seen.map (·.1))) b.store [] = y at t ⊢
      cases t with
      | error => exact .stops
      | needs _ y names =>
        cases y with
        | error => exact .stops
        | ok v =>
          obtain ⟨v, reads⟩ := v
          refine .needs halts_stop fun clear => ?_
          obtain ⟨x, mem, gone⟩ := names v reads rfl
          have := clear.2 word v reads right x mem
          rw [gone] at this
          cases this
      | ok v =>
        obtain ⟨v, reads⟩ := v
        cases v with
        | true => exact (h.emit _ _).install (goto_strip rfl)
        | false =>
          simp only [h.claimMoved]
          split
          · exact h.install rfl
          · exact .stops

/-! ## A strand and its turn -/

/-- The next owed steps of a strand in the two machines: none in either, or
one step that is compared. -/
def _root_.Kernel.MoreHandles.Lined (g : Gone) (x y : Strand P) : Prop :=
  (x.pending = [] ∧ y.pending = []) ∨ ∃ p ps qs, x.pending = p :: ps ∧ y.pending = p :: qs ∧
    g.entry p = false ∧ Shown g p ∧ ∀ act, p = .drop act → ps.isEmpty = qs.isEmpty

/-- What the next step of strand `st` of `b` needs of `a` beyond what both
have. -/
def _root_.Kernel.MoreHandles.StrandClear [Code C P] (c : C) (g : Gone) (a b : Machine P) (st : Strand P) : Prop :=
  match st.pending with
  | p :: _ => OwedClear a b p
  | [] =>
    match st.mode with
    | .run => RowClear c g a b st
    | .atomic o hd seen _ => AtomicClear g b o hd seen
    | _ => True

theorem joining (h : Fewer g T V a b) (s : StrandId) (y : Strand P) (k : Nat) (wn : StepCongr.Carried)
    (ids : List StrandId)
    (cells : List Cell) (next : P) :
    Ans g T V clear
      (match waitingAtJoin a ids with
      | some i => .stop (.waits (.join i))
      | none =>
        match reduceCells (a.emit s (ids.map EvKind.join)) s y.reach (ids.map fun i => (i, 0)) 0 cells with
        | .ok m =>
          match joinResults m s y.reach ids with
          | .ok m =>
            .next (((m.emit s ((ids.map fun i => (i, 0)).flatMap (activationEnd m))).dropActivations
              (ids.map fun i => (i, 0))).setStrand
                (Strand.goto { y with steps := k, windows := wn, mode := .run } next)) []
          | .error e => .stop (.stuck e)
        | .error e => .stop (.stuck e))
      (match waitingAtJoin b ids with
      | some i => .stop (.waits (.join i))
      | none =>
        match reduceCells (b.emit s (ids.map EvKind.join)) s y.reach (ids.map fun i => (i, 0)) 0 cells with
        | .ok m =>
          match joinResults m s y.reach ids with
          | .ok m =>
            .next (((m.emit s ((ids.map fun i => (i, 0)).flatMap (activationEnd m))).dropActivations
              (ids.map fun i => (i, 0))).setStrand (Strand.goto { y with mode := .run } next)) []
          | .error e => .stop (.stuck e)
        | .error e => .stop (.stuck e)) := by
  rw [h.waiting]
  split
  · exact .stops
  · rcases ((h.emit s (ids.map EvKind.join)).reduceAll s y.reach (ids.map fun i => (i, 0)) 0 cells).sure with
      ⟨_, _, ht, hu⟩ | ⟨_, _, hr, ht, hu⟩ <;> simp only [ht, hu]
    · exact .stops
    · rcases (hr.results s y.reach ids).sure with ⟨_, _, hm, hn⟩ | ⟨_, _, hj, hm, hn⟩ <;> simp only [hm, hn]
      · exact .stops
      · exact ((hj.emitActivationEnds s _).dropActivations _).install (goto_strip rfl)

theorem resuming (h : Fewer g T V a b) (s : StrandId) (y : Strand P) (k call : Nat) (dest : Place) (v : Held)
    (next : P) :
    Ans g T V clear
      (match lifecycleWrite (a.emit s [.hostResume call]) s y.writes (y.reached dest) v with
      | .ok m => .next (m.setStrand (Strand.goto { y with steps := k, windows := wn, mode := .run } next)) [.host]
      | .error e => .stop (.stuck e))
      (match lifecycleWrite (b.emit s [.hostResume call]) s y.writes (y.reached dest) v with
      | .ok m => .next (m.setStrand (Strand.goto { y with mode := .run } next)) [.host]
      | .error e => .stop (.stuck e)) := by
  rcases ((h.emit s [.hostResume call]).write s y.writes (y.reached dest) v).sure with
    ⟨_, _, ht, hu⟩ | ⟨_, _, he, ht, hu⟩ <;> simp only [ht, hu]
  · exact .stops
  · exact he.install (goto_strip rfl)

/-- A strand's step, whatever it does next. -/
theorem strandStep [Code C P] (h : Fewer g T V a b)
    (new : ∀ o : ObjId, ¬ o.2 < (b.counts o.1).creations → Unborn g o) (c : C) (env : Env) (s : StrandId)
    (lined : ∀ x y, a.strand? s = some x → b.strand? s = some y → Lined g x y) :
    Ans g T V (∀ y, b.strand? s = some y → StrandClear c g a b y) (stepStrand c env.unordered a s)
      (stepStrand c env.unordered b s) := by
  have same : a.ended = b.ended := h.view Machine.ended
  cases ended : b.ended with
  | some _ =>
    simp only [stepStrand, same, ended]
    exact .stops
  | none =>
  rcases h.lookup s with ⟨ha, hb⟩ | ⟨y, k, wn, ps, ha, hb, e⟩
  · simp only [stepStrand, same, ended, ha, hb]
    exact .halt (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · have l := lined _ _ ha hb
    have rest : (ps.filter fun q => !g.entry q) = y.pending.filter fun q => !g.entry q := congrArg Strand.pending e
    refine Ans.mono (clear := StrandClear c g a b y) ?_ fun all => all y hb
    obtain ⟨id, frames, mode, pending, holding, readOnly, completed, member, starter, redirect, within,
      withinReadOnly, resultTo, result, resultRelease, steps, windows⟩ := y
    dsimp only [Lined] at ha hb l rest
    cases completed with
    | true =>
      simp only [stepStrand, same, ended, ha, hb, ↓reduceIte]
      exact .halt (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    | false =>
      rcases l with ⟨hp, hq⟩ | ⟨p, ps', qs, hp, hq, entry, shown, last⟩
      · subst hp hq
        cases mode with
        | run =>
          simp only [stepStrand, same, ended, ha, hb, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]
          exact (h.stepRow new c env.unordered ⟨id, frames, .run, [], holding, readOnly, false, member, starter,
            redirect, within, withinReadOnly, resultTo, result, resultRelease, steps + 1, windows⟩ (k + 1) wn).mono
              fun clear => clear
        | joining ids cells next =>
          simp only [stepStrand, same, ended, ha, hb, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]
          exact h.joining s ⟨id, frames, .joining ids cells next, [], holding, readOnly, false, member, starter,
            redirect, within, withinReadOnly, resultTo, result, resultRelease, steps + 1, windows⟩
              (k + 1) wn ids cells next
        | host call dest ws next produced =>
          simp only [stepStrand, same, ended, ha, hb, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]
          cases produced with
          | none => exact .stops
          | some v =>
            exact h.resuming s ⟨id, frames, .host call dest ws next (some v), [], holding, readOnly, false, member,
              starter, redirect, within, withinReadOnly, resultTo, result, resultRelease, steps + 1, windows⟩
                (k + 1) wn call
              dest v next
        | atomic o hd seen next =>
          simp only [stepStrand, same, ended, ha, hb, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]
          exact (h.atomic ⟨id, frames, .atomic o hd seen next, [], holding, readOnly, false, member, starter,
            redirect, within, withinReadOnly, resultTo, result, resultRelease, steps + 1, windows⟩ (k + 1) wn o hd seen
              next).mono fun clear => clear
      · subst hp hq
        have shownHead : (!g.entry p) = true := by rw [entry]; rfl
        rw [List.filter_cons_of_pos (by exact shownHead), List.filter_cons_of_pos (by exact shownHead)] at rest
        simp only [stepStrand, same, ended, ha, hb, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]
        exact (h.owed ⟨id, frames, mode, qs, holding, readOnly, false, member, starter, redirect, within,
          withinReadOnly, resultTo, result, resultRelease, steps + 1, windows⟩ (k + 1) wn
            (List.cons.inj rest).2 p entry shown
            last).mono fun clear => clear

/-! ## A step of a source -/

theorem commit (h : Fewer g T V a b) (es : List Effect) : Fewer g T V (Kernel.commit a es) (Kernel.commit b es) :=
  ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.view fun m => Kernel.commit m es, h.trace, h.kinds⟩

theorem turn (h : Fewer g T V a b) (env : Env) (s : StrandId) (es : List Effect) :
    stepInTurn env.unordered a s es = stepInTurn env.unordered b s es := by
  have one : ∀ k x, inTurn env.unordered a s k x = inTurn env.unordered b s k x := by
    intro k x
    have done : a.hostDone = b.hostDone := h.view Machine.hostDone
    by_cases hx : x = .host
    · subst hx
      simp only [inTurn, h.origin, done]
    · rw [inTurn_unordered env a s k x fun e => (hx e).elim, inTurn_unordered env b s k x fun e => (hx e).elim]
  simp only [stepInTurn, one]

/-- The comparison begun anew at these machines. -/
theorem rebase (h : Fewer g T V a b) : Fewer g a.trace b.trace a b :=
  ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.core, ⟨#[], #[], by simp, by simp, rfl⟩, h.kinds⟩

theorem after (h : Fewer g T V a b) {m n : Machine P} (k : Fewer g a.trace b.trace m n) : Fewer g T V m n := by
  obtain ⟨xs, xs', hx, hy, same⟩ := h.trace
  obtain ⟨es, es', ex, ey, same'⟩ := k.trace
  exact ⟨k.fits, k.store, k.kept, k.obj, k.strands, k.core,
    ⟨xs ++ es, xs' ++ es', by rw [ex, hx, Array.append_assoc], by rw [ey, hy, Array.append_assoc], by
      rw [Array.toList_append, Array.toList_append, unrecorded_append, unrecorded_append, same, same']⟩, k.kinds⟩

private theorem marks {m : Machine P} {es : Array Event} (e : m.trace = T ++ es) :
    (m.markHost T.size).trace = T ++ es.map fun e => { e with byHost := true } := by
  apply Array.ext'
  have := Machine.markHost_append (m := { m with trace := T }) (n := m) (es := es.toList)
    (by rw [e, Array.toList_append])
  rw [Array.toList_append, Array.toList_map]
  exact this

theorem marked (h : Fewer g T V a b) : Fewer g T V (a.markHost T.size) (b.markHost V.size) := by
  obtain ⟨es, es', hx, hy, same⟩ := h.trace
  exact ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.core, ⟨_, _, marks hx, marks hy, by
    rw [Array.toList_map, Array.toList_map, Unrecorded.unrecorded_mark, Unrecorded.unrecorded_mark, same]⟩, h.kinds⟩

theorem produce (h : Fewer g T V a b) (s : StrandId) (hs : List ObjId) (call : Nat) (v : Held)
    (ws : List (Place × Held)) :
    Res True (Fewer g T V) (Kernel.produce a s hs call v ws) (Kernel.produce b s hs call v ws) := by
  simp only [Kernel.produce]
  rcases ((h.rebase.emit s [.hostProduce call v (ws.map Prod.snd)]).writePairs s hs ws).sure with
    ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
  · exact .error _ _
  · exact .ok (h.after he.marked)

private theorem produceStep_host {m : Machine P} {env : Env} {s : StrandId} {st : Strand P} {call : Nat}
    {dest : Place} {ws : List Place} {next : P} (look : m.strand? s = some st)
    (mode : st.mode = .host call dest ws next none) :
    produceStep env m s =
      if (!st.completed && stepInTurn env m s [.host]) = true then
        match Kernel.produce m s st.writes call (env.inputs.hostOutcome st.origin call)
            ((ws.map st.reached).zip (env.inputs.hostWrites st.origin call)) with
        | .ok m' => some (Kernel.commit (m'.setStrand { st with
            mode := .host call dest ws next (some (env.inputs.hostOutcome st.origin call)) }) [.host])
        | .error _ => none
      else none := by
  simp only [produceStep, look, mode]
  rfl

/-- The host's production of an outcome: in both machines or in neither. -/
theorem hostStep (h : Fewer g T V a b) (env : Env) (s : StrandId) :
    (produceStep env.unordered a s = none ∧ produceStep env.unordered b s = none) ∨
      ∃ m n, produceStep env.unordered a s = some m ∧ produceStep env.unordered b s = some n ∧
        Fewer g T V m n := by
  rcases h.lookup s with ⟨ha, hb⟩ | ⟨y, k, wn, ps, ha, hb, e⟩
  · exact .inl ⟨by simp only [produceStep, ha], by simp only [produceStep, hb]⟩
  · have writes : ({ y with steps := k, windows := wn, pending := ps } : Strand P).writes = y.writes := rfl
    have origin : ({ y with steps := k, windows := wn, pending := ps } : Strand P).origin = y.origin := rfl
    have reached : ({ y with steps := k, windows := wn, pending := ps } : Strand P).reached = y.reached := rfl
    cases mode : y.mode with
    | host call dest ws next produced =>
      cases produced with
      | some _ => exact .inl ⟨by simp only [produceStep, ha, mode], by simp only [produceStep, hb, mode]⟩
      | none =>
        rw [produceStep_host ha mode, produceStep_host hb mode, h.turn]
        simp only [writes, origin, reached]
        by_cases may : (!y.completed && stepInTurn env.unordered b s [.host]) = true
        · rw [ite_eq_left may, ite_eq_left may]
          rcases (h.produce s y.writes call (env.unordered.inputs.hostOutcome y.origin call)
              ((ws.map y.reached).zip (env.unordered.inputs.hostWrites y.origin call))).sure with
            ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> rw [hl, hr]
          · exact .inl ⟨rfl, rfl⟩
          · refine .inr ⟨_, _, rfl, rfl, (he.set ?_).commit _⟩
            exact congrArg (fun t : Strand P => { t with
              mode := .host call dest ws next (some (env.unordered.inputs.hostOutcome y.origin call)) }) e
        · rw [ite_eq_right may, ite_eq_right may]
          exact .inl ⟨rfl, rfl⟩
    | _ => exact .inl ⟨by simp only [produceStep, ha, mode], by simp only [produceStep, hb, mode]⟩

/-- What a source's next step needs of `a` beyond what both machines have:
only a strand's step needs anything. -/
def _root_.Kernel.MoreHandles.SourceClear [Code C P] (c : C) (g : Gone) (a b : Machine P) : StepSource → Prop
  | .strand s => ∀ y, b.strand? s = some y → StrandClear c g a b y
  | _ => True

/-- A step of a source other than the host's termination: one of the first
machine is one of the second, and one of the second that is clear is one of the
first, to machines compared as these are. -/
theorem step [Code C P] (h : Fewer g T V a b)
    (new : ∀ o : ObjId, ¬ o.2 < (b.counts o.1).creations → Unborn g o) (c : C) (env : Env) (src : StepSource)
    (strands : src ≠ .terminate)
    (lined : ∀ s, src = .strand s → ∀ x y, a.strand? s = some x → b.strand? s = some y → Lined g x y) :
    (∀ m, stepAt c env.unordered a src = some m →
      ∃ n, stepAt c env.unordered b src = some n ∧ Fewer g T V m n) ∧
      ∀ n, stepAt c env.unordered b src = some n → SourceClear c g a b src →
        ∃ m, stepAt c env.unordered a src = some m ∧ Fewer g T V m n := by
  cases src with
  | terminate => exact (strands rfl).elim
  | strand s =>
    have ans := h.strandStep new c env s (lined s rfl)
    simp only [stepAt, stepBy, h.turn]
    generalize stepStrand c env.unordered a s = x at ans ⊢
    generalize stepStrand c env.unordered b s = y at ans ⊢
    cases ans with
    | next he es =>
      dsimp only
      split
      · refine ⟨fun m hm => ?_, fun n hn _ => ?_⟩
        · cases hm
          exact ⟨_, rfl, he.commit es⟩
        · cases hn
          exact ⟨_, rfl, he.commit es⟩
      · exact ⟨fun _ hm => (nomatch hm), fun _ hn => (nomatch hn)⟩
    | halt hx hy =>
      refine ⟨fun m hm => ?_, fun n hn _ => ?_⟩
      · cases x with
        | next m' es => exact (hx m' es rfl).elim
        | _ => cases hm
      · cases y with
        | next n' es => exact (hy n' es rfl).elim
        | _ => cases hn
    | needs hx no =>
      refine ⟨fun m hm => ?_, fun n hn clear => (no clear).elim⟩
      cases x with
      | next m' es => exact (hx m' es rfl).elim
      | _ => cases hm
  | host s =>
    have may : a.hostMay env.unordered = b.hostMay env.unordered := by
      have same : a.ended = b.ended := h.view Machine.ended
      simp only [Machine.hostMay, exhausted_unordered, same]
    simp only [stepAt, may]
    split
    · rcases h.hostStep env s with ⟨ha, hb⟩ | ⟨m, n, ha, hb, he⟩ <;> rw [ha, hb]
      · exact ⟨fun _ hm => (nomatch hm), fun _ hn => (nomatch hn)⟩
      · refine ⟨fun m hm => ?_, fun n hn _ => ?_⟩
        · cases hm
          exact ⟨_, rfl, he⟩
        · cases hn
          exact ⟨_, rfl, he⟩
    · exact ⟨fun _ hm => (nomatch hm), fun _ hn => (nomatch hn)⟩

end Fewer
end MoreHandles
end Kernel
