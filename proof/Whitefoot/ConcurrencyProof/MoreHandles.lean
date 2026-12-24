import Whitefoot.ConcurrencyProof.CleanupMachines
import Whitefoot.ConcurrencyProof.FrameStep

/-!
# A step where some objects are cleaned up already

Compare a step of two machines. The second still has the roots of some frozen
and one-word objects, and the handles their values hold; the first has neither,
and may owe the cleanup of objects whose last other handle is gone. At each
operation of a step the two do the same, but where the operation needs one of
the further roots or handles: then the first is stuck. So a step of the first
machine is one of the second, and a step of the second that needs nothing
further (`Clear`) is one of the first; the machines after it differ as those
before it do. The traces they began with are each followed by the same events.

`StepBesideCleanup` compares a machine with one whose owed cleanups are done
(`CleanupBeside.lean`). The proof splits the step function as
`ForgetProof.lean` does, whose operations these follow.
-/

namespace Kernel

variable {C P : Type}

/-- The store without the roots `gone` names. -/
def Store.without (s : Store) (gone : Root → Bool) : Store :=
  { s with roots := s.roots.filter fun x => !gone x.1 }

/-- How many handles of `o` have not ended. -/
def Machine.handlesOf (m : Machine P) (o : ObjId) : Nat := ((m.obj? o).map (·.handles)).getD 0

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
  congrArg (Option.map (·.2)) (find_without h)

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
        | none => cases v.setAt (i :: rest) none <;> simp [setRoot_without s h]
        | some x =>
          cases x with
          | owned x => cases v.setAt (i :: rest) (some x) <;> simp [setRoot_without s h]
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
    rw [List.foldl_cons, List.foldl_cons, setRoot_without t (bind act x.1)]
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
theorem drop_without (s : Store) (act : ActId) : (s.without G).dropActivation act = (s.dropActivation act).without G := by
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

private theorem filterMap_without {α : Type} (f : Root × Held → Option α)
    (none : ∀ x, G x.1 = true → f x = none) (l : List (Root × Held)) :
    (l.filter fun x => !G x.1).filterMap f = l.filterMap f := by
  clear bind
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases g : (!G x.1) = true
    · rw [List.filter_cons_of_pos (by exact g), List.filterMap_cons, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg (by exact g), List.filterMap_cons, none x (by simpa using g), ih]

theorem activationRoots_without (s : Store) (act : ActId) :
    (s.without G).activationRoots act = s.activationRoots act := by
  refine filterMap_without bind _ (fun x g => ?_) s.roots
  obtain ⟨r, v⟩ := x
  cases r with
  | binding a n => rw [bind a n] at g; cases g
  | _ => rfl

theorem activation_without (s : Store) (act : ActId) : (s.without G).activation act = s.activation act := by
  refine filterMap_without bind _ (fun x g => ?_) s.roots
  obtain ⟨r, v⟩ := x
  cases r with
  | binding a n => rw [bind a n] at g; cases g
  | _ => rfl

theorem held_without (s : Store) (act : ActId) (copies : List Place) :
    (s.without G).held act copies = s.held act copies := by
  refine filterMap_without bind _ (fun x g => ?_) s.roots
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

/-- A strand's record without its count of steps and the owed steps that are
not compared. -/
def strip (g : Gone) (st : Strand P) : Strand P :=
  { st with steps := 0, pending := st.pending.filter fun q => !g.entry q }

/-- The machine without what is compared apart. -/
def core (m : Machine P) : Machine P := { m with store := {}, objects := [], strands := [], trace := #[] }

/-- Machine `a` is `b` without what `g` says it lacks, and their traces are
`T` and `V`, with the same events after them. -/
structure Fewer (g : Gone) (T V : Array Event) (a b : Machine P) : Prop where
  fits : g.Fits
  store : a.store = b.store.without g.root
  kept : goneRoots g.root b.store = g.kept
  obj : ∀ o, ObjLess g o (a.obj? o) (b.obj? o)
  strands : a.strands.map (strip g) = b.strands.map (strip g)
  core : core a = core b
  trace : ∃ es : Array Event, a.trace = T ++ es ∧ b.trace = V ++ es
  /-- The end of life of an object that is not shared is not compared. -/
  kinds : ∀ o, (∀ ob, b.obj? o = some ob → ob.kind ≠ .shared) → ∀ r, g.entry (.endOfLife o r) = true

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
    x = { y with steps := x.steps, pending := x.pending } :=
  congrArg (fun z : Strand P => { z with steps := x.steps, pending := x.pending }) h

theorem lookup (h : Fewer g T V a b) (s : StrandId) :
    (a.strand? s = none ∧ b.strand? s = none) ∨
      ∃ (y : Strand P) (k : Nat) (ps : List Pending), a.strand? s = some { y with steps := k, pending := ps } ∧
        b.strand? s = some y ∧ strip g { y with steps := k, pending := ps } = strip g y := by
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
      refine .inr ⟨y, x.steps, x.pending, ?_, rfl, ?_⟩
      · rw [← unstrip e]
      · rw [← unstrip e]
        exact e

theorem origin (h : Fewer g T V a b) (s : StrandId) : a.originOf s = b.originOf s := by
  unfold Machine.originOf
  rcases h.lookup s with ⟨ha, hb⟩ | ⟨_, _, _, ha, hb, _⟩ <;> rw [ha, hb] <;> rfl

theorem withStore (h : Fewer g T V a b) {t : Store} (kept : goneRoots g.root t = goneRoots g.root b.store) :
    Fewer g T V { a with store := t.without g.root } { b with store := t } :=
  ⟨h.fits, rfl, kept.trans h.kept, h.obj, h.strands, h.core, h.trace, h.kinds⟩

theorem finish (h : Fewer g T V a b) (v : Held) :
    Fewer g T V { a with ended := some v } { b with ended := some v } :=
  ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.view fun m => ({ m with ended := some v } : Machine P), h.trace,
    h.kinds⟩

theorem setCounts (h : Fewer g T V a b) (s : StrandId) (c : Counts) :
    Fewer g T V (a.setCounts s c) (b.setCounts s c) :=
  ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.view fun m => m.setCounts s c, h.trace, h.kinds⟩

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
  have id : x.id = y.id := congrArg Strand.id hs
  rw [strip_set, strip_set, h.strands, hs, id]

theorem append (h : Fewer g T V a b) (es : Array Event) :
    Fewer g T V { a with trace := a.trace ++ es } { b with trace := b.trace ++ es } := by
  obtain ⟨xs, hx, hy⟩ := h.trace
  exact ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.core,
    ⟨xs ++ es, by simp only [hx, Array.append_assoc], by simp only [hy, Array.append_assoc]⟩, h.kinds⟩

theorem emit (h : Fewer g T V a b) (s : StrandId) (ks : List EvKind) :
    Fewer g T V (a.emit s ks) (b.emit s ks) := by
  have hn : Fewer g T V (a.noteBindings ks) (b.noteBindings ks) :=
    ⟨h.fits, h.store, h.kept, h.obj, h.strands, h.view fun m => m.noteBindings ks, h.trace, h.kinds⟩
  have hr : a.record = b.record := h.view Machine.record
  simp only [Machine.emit, h.origin]
  by_cases ha : a.record = true
  · rw [ite_eq_left ha, ite_eq_left (hr.symm.trans ha)]
    exact hn.append _
  · rw [ite_eq_right ha, ite_eq_right (fun hb : b.record = true => ha (hr.trans hb))]
    exact hn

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

theorem obj_set (m : Machine P) (o i : ObjId) (b : Obj) :
    (m.setObj o b).obj? i = (m.obj? i).map fun x => if i = o then b else x := by
  simp only [Machine.obj?, Machine.setObj]
  induction m.objects with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨j, x⟩ := v
    by_cases e : j = i
    · subst e
      by_cases h : j = o <;> simp [h]
    · have ne : (j == i) = false := by simp [e]
      by_cases h : (j == o) = true <;>
        simp only [List.map_cons, List.find?_cons, h, ite_true, Bool.false_eq_true, ite_false, ne] <;> exact ih

theorem handlesOf_some {m : Machine P} {o : ObjId} {ob : Obj} (h : m.obj? o = some ob) :
    m.handlesOf o = ob.handles := by simp [Machine.handlesOf, h]

namespace Fewer

variable {g : Gone} {T V : Array Event} {a b : Machine P}

theorem setObj (h : Fewer g T V a b) {o : ObjId} {x y y₀ : Obj} (less : ObjLess g o (some x) (some y))
    (was : b.obj? o = some y₀) (kind : y.kind = y₀.kind) : Fewer g T V (a.setObj o x) (b.setObj o y) := by
  refine ⟨h.fits, h.store, h.kept, fun i => ?_, h.strands, h.core, h.trace, fun i no r => h.kinds i ?_ r⟩
  · rw [obj_set, obj_set]
    rcases (h.obj i).out with ⟨ha, hb⟩ | ⟨x', y', ha, hb, l⟩
    · rw [ha, hb]
      trivial
    · rw [ha, hb]
      by_cases e : i = o
      · subst e
        simpa using less
      · simpa [e] using l
  · intro ob hob
    by_cases e : i = o
    · subst e
      rw [was] at hob
      cases hob
      rw [← kind]
      exact no y (by rw [obj_set, was]; simp)
    · exact no ob (by rw [obj_set, hob]; simp [e])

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
        exact h.setObj ⟨l₁, congrArg (· + 1) l₂, l₃, l₄, l₅, l₆⟩ hb rfl
    · exact h

end Fewer

theorem handlesOf_claims (m : Machine P) (xs : List Access) (o : ObjId) :
    (m.noteClaims xs).handlesOf o = m.handlesOf o := by
  unfold Machine.noteClaims
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    split
    · split
      · rename_i ob hob
        unfold Machine.handlesOf
        rw [obj_set]
        cases h : m.obj? o with
        | none => rfl
        | some y =>
          by_cases e : o = _
          · subst e
            rw [hob] at h
            cases h
            simp
          · simp [e]
      · rfl
    · rfl

theorem handlesOf_emit (m : Machine P) (s : StrandId) (ks : List EvKind) (o : ObjId) :
    (m.emit s ks).handlesOf o = m.handlesOf o := by
  unfold Machine.emit
  split <;> rfl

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

/-- An object no origin has counted yet is none that `g` speaks of. -/
def _root_.Kernel.MoreHandles.Unborn (g : Gone) (o : ObjId) : Prop :=
  g.less o = 0 ∧ g.dead o = false ∧ ∀ k : ObjKind, g.root (k.root o) = false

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
      h.view fun m => ({ m with walks := m.walks ++ [(o, w)] } : Machine P), h.trace,
      fun i no r => h.kinds i (fun ob hob => no ob ?_) r⟩
    · show a.store.setRoot _ _ = _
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
    · rw [added, hob]
      rfl
  exact (ha.emit s [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }]).write
    s hs d (.owned (.handle o))

theorem share (h : Fewer g T V a b) (s : StrandId) (hs : List ObjId) (o : ObjId) (d : Place) :
    Res (0 < a.handlesOf o) (Fewer g T V) (Kernel.share a s hs o d) (Kernel.share b s hs o d) := by
  simp only [Kernel.share]
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> simp only [ha, hb]
  · exact .error _ _
  · obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
    by_cases z : x.handles = 0
    · have e : (x.handles != 0) = false := by simp [z]
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      exact .needs _ _ (by rw [handlesOf_some ha, z]; exact Nat.lt_irrefl 0)
    · have e : (x.handles != 0) = true := by simp [z]
      have e' : (y.handles != 0) = true := by simp [l₃]; omega
      simp only [e, e', ↓reduceIte]
      have set : Fewer g T V (a.setObj o { x with handles := x.handles + 1 })
          (b.setObj o { y with handles := y.handles + 1 }) :=
        h.setObj ⟨l₁, l₂, (by show y.handles + 1 = x.handles + 1 + _; omega), l₄, l₅, l₆⟩ hb rfl
      exact ((set.emit s [.share o]).write _ _ _ _).mono fun _ => trivial

theorem beginAtomic (h : Fewer g T V a b) (s : StrandId) (o : ObjId) :
    Res (0 < a.handlesOf o) (Fewer g T V) (beginStatement a s o) (beginStatement b s o) := by
  simp only [beginStatement]
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> simp only [ha, hb]
  · exact .error _ _
  · obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
    by_cases z : x.handles = 0
    · have e : (x.handles != 0) = false := by simp [z]
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      exact .needs _ _ (by rw [handlesOf_some ha, z]; exact Nat.lt_irrefl 0)
    · have e : (x.handles != 0) = true := by simp [z]
      have e' : (y.handles != 0) = true := by simp [l₃]; omega
      simp only [e, e', ↓reduceIte]
      have set : Fewer g T V (a.setObj o { x with handles := x.handles + 1 })
          (b.setObj o { y with handles := y.handles + 1 }) :=
        h.setObj ⟨l₁, l₂, (by show y.handles + 1 = x.handles + 1 + _; omega), l₄, l₅, l₆⟩ hb rfl
      exact .ok (set.emit s [.atomicBegin o])

theorem endOne (h : Fewer g T V a b) (s : StrandId) (o : ObjId) (r : Option Place) :
    Res (0 < a.handlesOf o) (Owing g T V) (endHandle a s o r) (endHandle b s o r) := by
  simp only [endHandle]
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> simp only [ha, hb]
  · exact .error _ _
  · obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
    by_cases z : x.handles = 0
    · have e : (x.handles == 0) = true := by simp [z]
      simp only [e, ↓reduceIte]
      exact .needs _ _ (by rw [handlesOf_some ha, z]; exact Nat.lt_irrefl 0)
    · have e : (x.handles == 0) = false := by simp [z]
      have e' : (y.handles == 0) = false := by simp [l₃]; omega
      simp only [e, e', Bool.false_eq_true, ↓reduceIte]
      have next : Fewer g T V
          ((a.setObj o { x with handles := x.handles - 1, ended := x.ended + 1 }).emit s [.handleEnd o])
          ((b.setObj o { y with handles := y.handles - 1, ended := y.ended + 1 }).emit s [.handleEnd o]) :=
        (h.setObj ⟨l₁, l₂, (by show y.handles - 1 = x.handles - 1 + _; omega),
          (by show x.ended + 1 = y.ended + 1 + _; omega), l₅, l₆⟩ hb rfl).emit _ _
      cases kind : y.kind == .shared with
      | true =>
        have same := (l₆ (eq_of_beq kind)).1
        have hz : y.handles = x.handles := by rw [l₃, same]; rfl
        simp only [l₁, kind, hz]
        split <;> exact .ok ⟨next, rfl⟩
      | false =>
        have none : g.entry (.endOfLife o none) = true := h.kinds o (fun ob hob => by
          rw [hb] at hob
          cases hob
          intro e
          rw [e] at kind
          cases kind) none
        simp only [l₁, kind, Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> exact .ok ⟨next, by simp [none]⟩

theorem handles_after {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : endHandle m s o r = .ok (n, ps)) (i : ObjId) :
    n.handlesOf i + [o].count i = m.handlesOf i := by
  unfold endHandle at h
  split at h
  · cases h
  · rename_i ob hob
    split at h
    · cases h
    · rename_i z
      have z : ob.handles ≠ 0 := by simpa using z
      have after : ((m.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit s
          [.handleEnd o]).handlesOf i + [o].count i = m.handlesOf i := by
        rw [handlesOf_emit]
        unfold Machine.handlesOf
        rw [obj_set]
        by_cases e : i = o
        · subst e
          rw [hob]
          simp
          omega
        · have c : [o].count i = 0 := List.count_eq_zero.mpr (by simpa using e)
          rw [c]
          cases m.obj? i <;> simp [e]
      dsimp only at h
      split at h <;> (cases h; exact after)

/-- The first machine has every handle that the ends of `os` need. -/
def _root_.Kernel.MoreHandles.Enough (m : Machine P) (os : List ObjId) : Prop :=
  ∀ o, os.count o ≤ m.handlesOf o

theorem _root_.Kernel.MoreHandles.Enough.head {m : Machine P} {o : ObjId} {os : List ObjId}
    (h : Enough m (o :: os)) : 0 < m.handlesOf o := by
  have := h o
  rw [List.count_cons_self] at this
  omega

theorem _root_.Kernel.MoreHandles.Enough.tail {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {ps : List Pending} {os : List ObjId} (h : Enough m (o :: os)) (e : endHandle m s o r = .ok (n, ps)) :
    Enough n os := by
  intro i
  have one := handles_after e i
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
      rw [handlesOf_emit]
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

/-- The end of life of a shared object, whose state goes to no gone root. -/
theorem life (h : Fewer g T V a b) (s : StrandId) {o : ObjId} {r : Option Place}
    (shared : ∀ ob, b.obj? o = some ob → ob.kind = .shared) (shown : ∀ d, r = some d → g.root d.root = false) :
    Res True (Owing g T V) (endOfLife a s o r) (endOfLife b s o r) := by
  simp only [endOfLife]
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> simp only [ha, hb]
  · exact .error _ _
  · have kind := shared y hb
    obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
    have alive : x.live = y.live := by rw [l₅, (l₆ kind).2]; simp
    have he := (h.setObj (x := { x with live := false }) (y := { y with live := false })
      ⟨l₁, l₂, l₃, l₄, by simp, l₆⟩ hb rfl).emit s [.endOfLife o r.isSome]
    have walks : ∀ i, ((a.setObj o { x with live := false }).emit s [.endOfLife o r.isSome]).walk? i =
        ((b.setObj o { y with live := false }).emit s [.endOfLife o r.isSome]).walk? i :=
      fun i => he.view fun m => m.walk? i
    simp only [alive, walks]
    split
    · exact .error _ _
    · cases r with
      | none =>
        dsimp only
        split
        · simp only [l₁]
          exact .ok ⟨he, rfl⟩
        · exact .error _ _
      | some d =>
        have dest := shown d rfl
        have root : g.root (x.kind.root o) = false := by rw [l₁, kind]; exact h.fits.state o
        have root' : g.root (y.kind.root o) = false := by rw [kind]; exact h.fits.state o
        dsimp only
        simp only [he.store, exists_without _ dest]
        split
        · exact .error _ _
        · simp only [l₁, get?_without _ (p := ⟨y.kind.root o, []⟩) root']
          split
          · exact .error _ _
          · rename_i state _
            simp only [setRoot_without _ root', put_without _ dest]
            cases put : Store.put _ d (some state) with
            | none => exact .error _ _
            | some t =>
              exact .ok ⟨(he.withStore ((goneRoots_put dest put).trans (goneRoots_setRoot root' _))).emit _ _, rfl⟩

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
        have count : ∀ (m : Machine P), (∀ i, m.handlesOf i = a.handlesOf i) →
            (∀ v', some (Held.owned v) = some (.owned v') → Enough a (w v')) → Enough m (w v) :=
          fun m same e i => by rw [same]; exact e v rfl i
        simp only [Option.map_some]
        split
        · exact (he.endMany s (w v)).mono (count _ fun i => handlesOf_emit _ _ _ _)
        · exact ((he.emit s [.free v.allocations]).endMany s (w v)).mono
            (count _ fun i => (handlesOf_emit _ _ _ _).trans (handlesOf_emit _ _ _ _))

theorem close (h : Fewer g T V a b) (s : StrandId) (hs : List ObjId) (p d : Place) :
    Res (∀ o, b.store.get? p = some (.owned (.handle o)) → 0 < a.handlesOf o) (Owing g T V)
      (Kernel.close a s hs p d) (Kernel.close b s hs p d) := by
  cases gone : g.root p.root with
  | true =>
    have no : ∀ t, ({ kind := .consume, place := p } : Access).defined t hs = false :=
      fun t => h.fits.undefined (a := { kind := .consume, place := p }) gone (by simp) rfl t hs
    simp only [Kernel.close, no]
    split <;> split <;> first | exact .error _ _ | (rename_i e _ _ _; cases e) | (rename_i e _ _; cases e)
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
              rw [handlesOf_emit]
              exact e o rfl
        | _ => exact .error _ _

/-! ## Starting and joining members -/

private def Together (g : Gone) (T V : Array Event) {α : Type} (x y : Machine P × List α) : Prop :=
  Fewer g T V x.1 y.1 ∧ x.2 = y.2

private theorem Together.cons {α : Type} {x y : Machine P × List α} {v : α} (h : Together g T V x y) :
    Together g T V (x.1, v :: x.2) (y.1, v :: y.2) :=
  ⟨h.1, congrArg (List.cons v) h.2⟩

private theorem start (h : Fewer g T V a b) (s o : StrandId) (site : Nat) (cs : List Cell)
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

private theorem inOrder (h : Fewer g T V a b) (o : StrandId) (site i : Nat)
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

private theorem copies (h : Fewer g T V a b) (act : ActId) (i : Nat) :
    a.store.get? (copyPlace act i) = b.store.get? (copyPlace act i) :=
  h.get (p := copyPlace act i) (h.fits.binding act (copyName i))

private theorem reduce (h : Fewer g T V a b) (s : StrandId) (r : StrandReach)
    (acts : List ActId) (i : Nat) (c : Cell) :
    Res True (Fewer g T V) (reduceCell a s r acts i c) (reduceCell b s r acts i c) := by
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

private theorem reduceAll (h : Fewer g T V a b) (s : StrandId) (r : StrandReach)
    (acts : List ActId) (i : Nat) (cs : List Cell) :
    Res True (Fewer g T V) (reduceCells a s r acts i cs) (reduceCells b s r acts i cs) := by
  induction cs generalizing a b i with
  | nil => exact .ok h
  | cons c cs ih =>
    simp only [reduceCells]
    rcases (h.reduce s r acts i c).sure with ⟨_, _, ha, hb⟩ | ⟨_, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _ _
    · apply ih; exact he

private theorem results (h : Fewer g T V a b) (s : StrandId) (r : StrandReach) (ids : List StrandId) :
    Res True (Fewer g T V) (joinResults a s r ids) (joinResults b s r ids) := by
  induction ids generalizing a b with
  | nil => exact .ok h
  | cons i ids ih =>
    simp only [joinResults]
    rcases h.lookup i with ⟨ha, hb⟩ | ⟨x, k, ps, ha, hb, _⟩ <;> simp only [ha, hb]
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

private theorem waiting (h : Fewer g T V a b) (ids : List StrandId) :
    waitingAtJoin a ids = waitingAtJoin b ids := by
  unfold waitingAtJoin
  congr 1
  funext i
  rcases h.lookup i with ⟨ha, hb⟩ | ⟨_, _, _, ha, hb, _⟩ <;> rw [ha, hb] <;> rfl

private theorem child (h : Fewer g T V a b) (ids : List StrandId) (d : Place) :
    (ids.find? fun i => match a.strand? i with
      | some x => x.resultTo == some d
      | none => false) =
    (ids.find? fun i => match b.strand? i with
      | some x => x.resultTo == some d
      | none => false) := by
  congr 1
  funext i
  rcases h.lookup i with ⟨ha, hb⟩ | ⟨_, _, _, ha, hb, _⟩ <;> rw [ha, hb] <;> rfl

end Fewer
end MoreHandles
end Kernel
