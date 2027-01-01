module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-! # What a waiting frame can name stays while it waits (#828)

A strand that takes no step keeps every activation its top frame may name
(`FrameReach.kept`): no step of another source ends one. `Guards.lean` uses
it for the bindings a guard's test reads, and nothing here depends on what
the strand waits for.

Three layers, each resting on the one before:

- `Moved`: what a step does to the frames, the owed drops and the children of
  the strand it concerns, to the strands it starts, and to the activations
  that exist (`Turn` lists the shapes), and which references it puts in the
  store.
- `Struct`: each activation a strand's frames or owed drops name exists and
  belongs to that strand alone, and each context a frame started, or a strand
  joins, has a record. It holds of every machine an execution reaches and
  takes no premise. From it: a frame below the top stays while the top does
  (`stays`), and the frame that started a strand, or whose site did, stays
  while that strand has a frame (`Kid.path`).
- `Refs`: what a reference selects outlasts the frame that holds the
  reference. The storage of the entry's caller, which no frame runs, is there
  throughout (`lends_reaches`). This layer needs that each step names only its
  frame's places (`RowsStayLocalIn`).

That a frame outlasts another is said of the machines to come (`Safe`): in
each machine reached while the one frame stays, the other is still there. So
a step keeps it with no argument, and only a new frame needs one.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace FrameReach

open Lineage (Reserved)
open FrameStep (Allocated)
open Strands (setL)

variable {C P : Type}

/-! ## References in the store -/

theorem owned_places (v : Owned) : (Held.owned v).places = [] := by
  simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]

theorem value_places {v : Held} (h : v.targets = none) : v.places = [] := by
  cases v with
  | owned w => exact owned_places w
  | _ => cases h

/-- A write puts a reference only at the root it writes whole. -/
theorem put_root {s t : Store} {p : Place} {w : Option Held} (eq : s.put p w = some t) {q : Root}
    {h : Held} (found : t.root? q = some h) (ne : h.places ≠ []) :
    s.root? q = some h ∨ (q = p.root ∧ w = some h ∧ p.path = []) := by
  unfold Store.put at eq
  split at eq
  · rename_i path
    cases eq
    by_cases e : q = p.root
    · subst e
      rw [Store.root?_setRoot_self] at found
      exact .inr ⟨rfl, found, path⟩
    · rw [Store.root?_setRoot_other _ _ e] at found
      exact .inl found
  · split at eq
    · simp only [Option.map_eq_some_iff] at eq
      obtain ⟨v, _, rfl⟩ := eq
      by_cases e : q = p.root
      · subst e
        rw [Store.root?_setRoot_self] at found
        cases found
        exact absurd (owned_places _) ne
      · rw [Store.root?_setRoot_other _ _ e] at found
        exact .inl found
    · simp only [Option.map_eq_some_iff] at eq
      obtain ⟨v, _, rfl⟩ := eq
      by_cases e : q = p.root
      · subst e
        rw [Store.root?_setRoot_self] at found
        cases found
        exact absurd (owned_places _) ne
      · rw [Store.root?_setRoot_other _ _ e] at found
        exact .inl found
    · contradiction

/-- Store `t` has the activations of `s`, and each reference it holds `s`
held at the same root or `V` admits. -/
structure Quiet (V : Held → Prop) (s t : Store) : Prop where
  acts : t.acts = s.acts
  refs : ∀ r h, t.root? r = some h → h.places ≠ [] → s.root? r = some h ∨ V h

/-- No reference is new. -/
abbrev Still : Store → Store → Prop := Quiet fun _ => False

namespace Quiet

variable {V W : Held → Prop} {s t u : Store} {m n : Machine P} {y : StrandId} {hs : List ObjId}
  {p : Place} {v : Held} {ps : List Pending}

theorem refl : Quiet V s s := ⟨rfl, fun _ _ h _ => .inl h⟩

theorem trans (h : Quiet V s t) (k : Quiet V t u) : Quiet V s u :=
  ⟨k.acts.trans h.acts, fun r x eq ne => (k.refs r x eq ne).elim (fun e => h.refs r x e ne) .inr⟩

theorem mono (h : Quiet V s t) (le : ∀ x : Held, x.places ≠ [] → V x → W x) : Quiet W s t :=
  ⟨h.acts, fun r x eq ne => (h.refs r x eq ne).imp_right (le x ne)⟩

theorem value (h : Quiet (· = v) s t) (hv : v.targets = none) : Still s t :=
  h.mono fun x ne e => ne (by rw [e]; exact value_places hv)

theorem setRoot (s : Store) (r : Root) (w : Option Held)
    (ok : ∀ v, w = some v → v.places ≠ [] → V v) : Quiet V s (s.setRoot r w) := by
  refine ⟨FrameStep.setRoot_acts _ _ _, fun q h eq ne => ?_⟩
  by_cases e : q = r
  · subst e
    rw [Store.root?_setRoot_self] at eq
    exact .inr (ok h eq ne)
  · rw [Store.root?_setRoot_other _ _ e] at eq
    exact .inl eq

theorem put {w : Option Held} (eq : s.put p w = some t)
    (ok : ∀ v, w = some v → v.places ≠ [] → V v) : Quiet V s t :=
  ⟨FrameStep.put_acts eq, fun _ h found ne =>
    (put_root eq found ne).imp_right fun ⟨_, e, _⟩ => ok h e ne⟩

theorem ofWrite (ok : lifecycleWrite m y hs p v = .ok n) : Quiet (· = v) m.store n.store := by
  unfold lifecycleWrite at ok
  dsimp only at ok
  split at ok
  · rename_i t _ put
    cases ok
    rw [Machine.emit_store]
    exact .put put (by intro w e _; cases e; rfl)
  · cases ok

theorem ofPairs : ∀ {ps : List (Place × Held)} {m : Machine P}, writePairs m y hs ps = .ok n →
    Quiet (fun h => ∃ p, (p, h) ∈ ps) m.store n.store
  | [], _, ok => by
    rw [writePairs] at ok
    cases ok
    exact .refl
  | (p, v) :: ps, m, ok => by
    rw [writePairs] at ok
    split at ok
    · rename_i b hw
      exact ((ofWrite hw).mono fun x _ e => ⟨p, by rw [e]; exact List.mem_cons_self⟩).trans
        ((ofPairs ok).mono fun x _ ⟨q, hq⟩ => ⟨q, List.mem_cons_of_mem _ hq⟩)
    · cases ok

theorem ofCreate {o : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned}
    (ok : Kernel.create m y hs o k w v p = .ok n) : Still m.store n.store := by
  unfold Kernel.create at ok
  dsimp only at ok
  have first : Still m.store (m.store.setRoot (k.root o) (some (.owned v))) :=
    setRoot _ _ _ (by intro x e ne; cases e; exact ne (owned_places _))
  have last := (ofWrite ok).value rfl
  rw [Machine.emit_store] at last
  exact first.trans last

theorem ofShare {o : ObjId} (ok : Kernel.share m y hs o p = .ok n) : Still m.store n.store := by
  unfold Kernel.share at ok
  split at ok
  · split at ok
    · have last := (ofWrite ok).value rfl
      rw [Machine.emit_store] at last
      exact last
    · cases ok
  · cases ok

theorem ofBegin {o : ObjId} (ok : beginStatement m y o = .ok n) : Still m.store n.store := by
  unfold beginStatement at ok
  split at ok
  · split at ok
    · cases ok
      rw [Machine.emit_store]
      exact .refl
    · cases ok
  · cases ok

theorem ofBegins {os : List ObjId} (ok : beginStatements m y os = .ok n) : Still m.store n.store :=
  beginStatements_keeps (R := fun u => Still m.store u.store) (fun _ kept one => kept.trans (ofBegin one)) .refl ok

theorem ofEnd {o : ObjId} {r : Option Place} (ok : endHandle m y o r = .ok (n, ps)) :
    Still m.store n.store := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok <;>
      · cases ok
        rw [Machine.emit_store]
        exact .refl

theorem ofEnds : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → Still m.store n.store
  | [], _, _, ok => by cases ok; exact .refl
  | o :: os, m, ps, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact (ofEnd first).trans (ofEnds rest)

theorem ofComplete : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → Still m.store n.store
  | [], _, _, ok => by cases ok; exact .refl
  | o :: os, m, ps, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        have h := ofEnd first
        rw [Machine.emit_store] at h
        exact h.trans (ofComplete rest)

theorem ofClose {h d : Place} (ok : Kernel.close m y hs h d = .ok (n, ps)) :
    Still m.store n.store := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i x t dfd adm get put
    have last := ofEnd ok
    rw [Machine.emit_store] at last
    exact (Quiet.put put (by intro _ e; cases e)).trans last
  all_goals cases ok

theorem ofRelease {walk : Owned → List ObjId} (ok : Kernel.release walk m y p = .ok (n, ps)) :
    Still m.store n.store := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i x t get put
    have first : Still m.store t := .put put (by intro _ e; cases e)
    split at ok
    · cases ok
      rw [Machine.emit_store]
      exact first
    · cases ok
      rw [Machine.emit_store]
      exact first
    · have last := ofEnds ok
      split at last
      · rw [Machine.emit_store] at last
        exact first.trans last
      · rw [Machine.emit_store, Machine.emit_store] at last
        exact first.trans last
  · cases ok

/-- An object's end of life moves what the object's own root held, a reference as it is. -/
theorem ofLife {o : ObjId} {r : Option Place} (ok : endOfLife m y o r = .ok (n, ps)) :
    Quiet (fun h => ∃ k : ObjKind, m.store.root? (k.root o) = some h) m.store n.store := by
  unfold endOfLife at ok
  split at ok
  · cases ok
  · rename_i ob _
    split at ok
    · cases ok
    · dsimp only at ok
      split at ok
      · split at ok
        · cases ok
          rw [Machine.emit_store]
          exact .refl
        · cases ok
      · split at ok
        · cases ok
        · split at ok
          · cases ok
          · rename_i state get
            split at ok
            · cases ok
            · rename_i t put
              cases ok
              rw [Machine.emit_store]
              rw [Machine.emit_store] at get put
              refine (setRoot _ _ none (by intro _ e; cases e)).trans (.put put ?_)
              intro x e ne
              cases e
              cases state with
              | owned _ => exact absurd (owned_places _) ne
              | ref | range => exact ⟨ob.kind, get⟩

theorem ofReduce {r : StrandReach} {acts : List ActId} {c : CellPart}
    (ok : reduceCell m y r acts c = .ok n) : Still m.store n.store := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · have last := (ofWrite ok).value rfl
        rw [Machine.emit_store] at last
        exact last
    · cases ok
  · split at ok
    · have last := (ofWrite ok).value rfl
      rw [Machine.emit_store] at last
      exact last
    · cases ok
      rw [Machine.emit_store]
      exact .refl

theorem ofReduces {r : StrandReach} {acts : List ActId} {cells : List Cell} {m : Machine P} {i : Nat}
    (ok : reduceCells m y r acts i cells = .ok n) : Still m.store n.store :=
  reduceCells_keeps (R := fun n => Still m.store n.store) ok
    (fun _ _ => by rw [Machine.emit_store]; exact .refl)
    (fun _ _ _ _ g first => g.trans (ofReduce first))

theorem ofResults {r : StrandReach} : ∀ {ids : List StrandId} {m : Machine P},
    joinResults m y r ids = .ok n →
    Quiet (fun h => ∃ i ∈ ids, ∃ x, m.strand? i = some x ∧ x.result = some h) m.store n.store
  | [], _, ok => by cases ok; exact .refl
  | i :: is, m, ok => by
    have more : ∀ x : Held, x.places ≠ [] →
        (∃ j ∈ is, ∃ z, m.strand? j = some z ∧ z.result = some x) →
        ∃ j ∈ i :: is, ∃ z, m.strand? j = some z ∧ z.result = some x :=
      fun _ _ ⟨j, hj, rest⟩ => ⟨j, List.mem_cons_of_mem _ hj, rest⟩
    rw [joinResults] at ok
    split at ok
    · rename_i x look
      split at ok
      · rename_i d v _ hv
        split at ok
        · rename_i b hw
          have same : ∀ j, b.strand? j = m.strand? j := fun j => by
            unfold Machine.strand?
            rw [lifecycleWrite_strands hw]
          refine ((ofWrite hw).mono fun z _ e => ⟨i, List.mem_cons_self, x, look, by rw [e]; exact hv⟩).trans
            ((ofResults ok).mono fun z ne h => more z ne ?_)
          obtain ⟨j, hj, w, hw, hr⟩ := h
          exact ⟨j, hj, w, (same j).symm.trans hw, hr⟩
        · cases ok
      · cases ok
      · exact (ofResults ok).mono more
    · exact (ofResults ok).mono more

end Quiet

/-- A row puts a reference only in a binding of its own activation or of one
that could name, before the row, every place the reference names, and records
each of those places. -/
theorem row_refs {r : StrandReach} {row : Row P} {s t s₀ : Store} {acc evs : List RowEvent}
    {ctl : Control P} {a : ActId} (valid : evs.all (RowEvent.validOrigin s₀ a) = true)
    (run : execRow r row s acc = .ok t evs ctl) :
    (∀ e ∈ acc, e ∈ evs) ∧ ∀ q h, t.root? q = some h → h.places ≠ [] →
      s.root? q = some h ∨ ∃ b n, q = .binding b n ∧ (b = a ∨ ∀ p ∈ h.places, LocalTo [s₀] b [] p) ∧
        ∀ p ∈ h.places, p ∈ RowEvent.places evs := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at run
    split at run
    · obtain ⟨mem, post⟩ := ih _ run
      exact ⟨fun e he => mem e (List.mem_append_left _ he), post⟩
    · cases run
  | consume p k mark ih =>
    simp only [execRow] at run
    split at run
    · rename_i v u _ _ hp
      obtain ⟨mem, post⟩ := ih v run
      refine ⟨fun e he => mem e (List.mem_append_left _ he), fun q h found ne => ?_⟩
      rcases post q h found ne with old | new
      · rcases put_root hp old ne with was | ⟨_, e, _⟩
        · exact .inl was
        · cases e
      · exact .inr new
    · cases run
  | write p v next ih =>
    simp only [execRow] at run
    split at run
    · rename_i u _ hp
      obtain ⟨mem, post⟩ := ih run
      refine ⟨fun e he => mem e (List.mem_append_left _ he), fun q h found ne => ?_⟩
      rcases post q h found ne with old | new
      · rcases put_root hp old ne with was | ⟨root, e, path⟩
        · exact .inl was
        · cases e
          cases ht : v.targets with
          | none => exact absurd (value_places ht) ne
          | some ts =>
            have bind := mem (.refBind (p.redirectBy r.redirect).root ts v.support)
              (List.mem_append_right _ (by simp [RowEvent.ofWrite, path, ht]))
            have origin := List.all_eq_true.mp valid _ bind
            rw [← root] at bind origin
            cases q with
            | binding b n =>
              refine .inr ⟨b, n, rfl, (RowEvent.validOrigin_bind origin).imp id fun all z hz =>
                all z (by simpa [Held.places, ht] using hz), fun z hz => ?_⟩
              apply List.mem_flatMap.mpr
              exact ⟨_, bind, by simpa [Held.places, ht] using hz⟩
            | _ => simp [RowEvent.validOrigin] at origin
      · exact .inr new
    · cases run
  | claim p update k ih =>
    simp only [execRow] at run
    split at run
    · rename_i old _ _
      split at run
      · obtain ⟨mem, post⟩ := ih old run
        exact ⟨fun e he => mem e (List.mem_append_left _ he), post⟩
      · rename_i new _
        split at run
        · rename_i u hp
          obtain ⟨mem, post⟩ := ih old run
          refine ⟨fun e he => mem e (List.mem_append_left _ he), fun q h found ne => ?_⟩
          rcases post q h found ne with prior | next
          · rcases put_root hp prior ne with was | ⟨_, e, _⟩
            · exact .inl was
            · cases e
              have v := List.all_eq_true.mp valid _ (mem _ (List.mem_append_right _ List.mem_cons_self))
              cases new with
              | owned w => exact absurd (owned_places w) ne
              | _ => simp [RowEvent.validOrigin] at v
          · exact .inr next
        · cases run
    · cases run
  | outside => cases run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨fun _ h => h, fun _ _ h _ => .inl h⟩

theorem bind_root {args : List (String × Held)} {t : Store} {act : ActId} {r : Root} {h : Held}
    (found : (bindArgs t act args).root? r = some h) :
    t.root? r = some h ∨ ∃ n, r = .binding act n ∧ (n, h) ∈ args := by
  suffices ∀ (l : List (String × Held)) (u : Store),
      (l.foldl (fun s d => s.setRoot (.binding act d.1) (some d.2)) u).root? r = some h →
      u.root? r = some h ∨ ∃ n, r = .binding act n ∧ (n, h) ∈ l from
    this args (t.beginActivation act) found
  intro l
  induction l with
  | nil => exact fun _ h => .inl h
  | cons d ds ih =>
    intro u at'
    rcases ih _ at' with old | ⟨n, e, hx⟩
    · by_cases e : r = .binding act d.1
      · rw [e, Store.root?_setRoot_self] at old
        cases old
        exact .inr ⟨d.1, e, List.mem_cons_self⟩
      · rw [Store.root?_setRoot_other _ _ e] at old
        exact .inl old
    · exact .inr ⟨n, e, List.mem_cons_of_mem _ hx⟩

theorem bind_acts (args : List (String × Held)) (t : Store) (act a : ActId) :
    a ∈ (bindArgs t act args).acts ↔ a = act ∨ a ∈ t.acts := by
  rw [(FrameStep.bindArgs_roots t act args).1, List.mem_cons]

theorem drops_acts : ∀ (acts : List ActId) (t : Store) (a : ActId),
    a ∈ (acts.foldl Store.dropActivation t).acts ↔ a ∈ t.acts ∧ a ∉ acts
  | [], _, _ => by simp
  | b :: bs, t, a => by
    rw [List.foldl_cons, drops_acts bs, FrameStep.mem_drop]
    simp only [List.mem_cons, not_or]
    constructor
    · rintro ⟨⟨h, ne⟩, no⟩
      exact ⟨h, ne, no⟩
    · rintro ⟨h, ne, no⟩
      exact ⟨⟨h, ne⟩, no⟩

theorem drops_root : ∀ (acts : List ActId) (t : Store) {r : Root} {h : Held},
    (acts.foldl Store.dropActivation t).root? r = some h → t.root? r = some h
  | [], _, _, _, e => e
  | b :: bs, t, _, _, e => Store.root?_of_dropActivation (drops_root bs (t.dropActivation b) e)

/-! ## Frames, children and owed drops -/

/-- A frame's activation and the contexts it started and has not joined. -/
abbrev Key := ActId × List StrandId

def key (f : Frame P) : Key := (f.act, f.children)

/-- The frames of a record, the running one first. -/
def keys (x : Strand P) : List Key := x.frames.map key

/-- The activations the owed steps end. -/
def drops (ps : List Pending) : List ActId :=
  ps.filterMap fun
    | .drop a => some a
    | _ => none

/-- The activations a strand's own steps end: its frames' and those it owes
the end of. -/
def owned (x : Strand P) : List ActId := (keys x).map (·.1) ++ drops x.pending

theorem drops_append (ps qs : List Pending) : drops (ps ++ qs) = drops ps ++ drops qs :=
  List.filterMap_append

theorem drops_none : ∀ {ps : List Pending}, (∀ a, Pending.drop a ∉ ps) → drops ps = []
  | [], _ => rfl
  | p :: ps, h => by
    have rest := drops_none (ps := ps) fun a m => h a (List.mem_cons_of_mem _ m)
    cases p with
    | drop a => exact absurd List.mem_cons_self (h a)
    | _ => exact rest

theorem drops_releases (rel : List (Place × (Owned → List ObjId))) :
    drops (rel.map fun x => Pending.release x.1 x.2) = [] :=
  drops_none fun a m => by
    obtain ⟨_, _, e⟩ := List.mem_map.mp m
    cases e

theorem keys_goto (x : Strand P) (p : P) : keys (x.goto p) = keys x := by
  unfold Strand.goto
  split
  · rename_i f rest e
    simp only [keys, e]
    rfl
  · rfl

/-- An activation the step begins on the strand whose running frame's is `a`:
numbered by no count before the step, of the same origin or of one that no
strand or activation had. -/
def Fresh (m : Machine P) (a b : ActId) : Prop :=
  ¬ Allocated m b ∧ (b.1 = a.1 ∨ ¬ Reserved m b.1)

/-- A strand the step of a strand with redirects `r` starts. -/
structure Born (m : Machine P) (r : List (CellPlaces × Place)) (z : Strand P) : Prop where
  fresh : ¬ Reserved m z.id
  keys : keys z = [((z.id, 0), [])]
  pending : z.pending = []
  live : z.completed = false
  result : z.result = none
  mode : z.mode = .run
  holding : z.holding = []
  org : ∀ g ∈ z.frames, g.act.1 = g.origin
  redirect : ∀ d ∈ z.redirect, d ∈ r ∨ ∃ n, d.2.root = .binding (z.id, 0) n

/-- What the step of a strand does to its record `x`, which becomes `X`: the
activations it begins on the strand itself, those it ends, and the strands it
starts. -/
inductive Turn (m : Machine P) (x X : Strand P) : List ActId → List ActId → List (Strand P) → Prop where
  /-- The frames stay. -/
  | same : keys X = keys x → drops X.pending = drops x.pending →
      (∀ z, X.mode.joins z = x.mode.joins z) → Turn m x X [] [] []
  /-- An owed drop. -/
  | drop {a : ActId} : keys X = keys x → drops x.pending = a :: drops X.pending →
      X.mode = x.mode → Turn m x X [] [a] []
  /-- Frames above the running one: a call's, or a site's members in order. -/
  | push {a : ActId} {ks : List StrandId} {A N : List Key} : x.mode = .run → x.pending = [] →
      keys x = (a, ks) :: A → keys X = N ++ (a, ks) :: A → (∀ e ∈ N, e.2 = []) →
      (N.map (·.1)).Nodup → (∀ e ∈ N, Fresh m a e.1) → X.pending = [] → X.mode = .run →
      Turn m x X (N.map (·.1)) [] []
  /-- A return. A strand's last leaves its first activation to the join. -/
  | pop {a : ActId} {A : List Key} {g : List ActId} : x.mode = .run → x.pending = [] →
      keys x = (a, []) :: A → keys X = A → g = [a] ∨ (A = [] ∧ g = []) → X.pending = [] →
      X.mode = .run → Turn m x X [] g []
  /-- A last return that owes the release of its result. -/
  | discard {a : ActId} : x.mode = .run → x.pending = [] → keys x = [(a, [])] → keys X = [] →
      drops X.pending = [a] → X.mode = .run → Turn m x X [] [] []
  /-- A self-tail transfer. -/
  | tail {a b : ActId} {A : List Key} : x.mode = .run → x.pending = [] → keys x = (a, []) :: A →
      keys X = (b, []) :: A → b.1 = a.1 → ¬ Allocated m b → drops X.pending = [a] →
      X.mode = .run → Turn m x X [b] [] []
  /-- A start, a site whose members are strands, or the beginning of a join:
  each child stays with the frame or is one the strand joins, and a child
  that does both is one the step started, which the frame had not. -/
  | link {a : ActId} {ks ks' : List StrandId} {A : List Key} {B : List (Strand P)} : x.mode = .run →
      x.pending = [] → keys x = (a, ks) :: A → keys X = (a, ks') :: A → X.pending = [] →
      (∀ z ∈ ks, z ∈ ks' ∨ X.mode.joins z = true) →
      (∀ z, z ∈ ks' ∨ X.mode.joins z = true → z ∈ ks ∨ z ∈ B.map (·.id)) →
      (∀ z ∈ B, z.id ∈ ks' ∨ X.mode.joins z.id = true) → (∀ z ∈ B, Born m x.redirect z) →
      (∀ z, X.mode.joins z = true → z ∈ ks' → z ∈ ks ∧ ¬ Reserved m z) →
      Turn m x X [] [] B
  /-- The end of a join, once every strand it waits for has completed. -/
  | joined {ids : List StrandId} : x.pending = [] → keys X = keys x → X.pending = [] →
      (∀ i, x.mode.joins i = true ↔ i ∈ ids) →
      (∀ i ∈ ids, ∀ y, m.strand? i = some y → y.completed = true) → X.mode = .run →
      Turn m x X [] (ids.map fun i => (i, 0)) []

/-- A step of a strand with record `x` leads from `m` to the strands `L` and
the store `t`, where that record is `X`. -/
structure Moved (m : Machine P) (L : List (Strand P)) (t : Store) (x X : Strand P)
    (new gone : List ActId) (B : List (Strand P)) : Prop where
  turn : Turn m x X new gone B
  live : x.completed = false
  id : X.id = x.id
  redirect : X.redirect = x.redirect
  done : X.completed = true → owned X = []
  org : (∀ g ∈ x.frames, g.act.1 = g.origin) → ∀ g ∈ X.frames, g.act.1 = g.origin
  result : ∀ v, X.result = some v → x.result = some v ∨ (v.targets = none ∧ X.completed = true)
  has : X ∈ L
  strands : ∀ y ∈ L, y = X ∨ (y ∈ m.strands ∧ y.id ≠ x.id) ∨ y ∈ B
  rest : ∀ y ∈ m.strands, y.id ≠ x.id → y ∈ L
  started : ∀ z ∈ B, z ∈ L
  acts : ∀ a, a ∈ t.acts ↔ a ∈ new ∨ a ∈ B.map (fun z => (z.id, 0)) ∨ (a ∈ m.store.acts ∧ a ∉ gone)

/-- A value a frame of activation `a` may pass on: every place it names is
the frame's, or it is what a binding the frame may name holds. -/
def Named (m : Machine P) (x : Strand P) (a : ActId) (h : Held) : Prop :=
  (∀ p ∈ h.places, LocalTo [m.store] a x.redirect p) ∨
    ∃ q b n, LocalTo [m.store] a x.redirect q ∧ q.root = .binding b n ∧ m.store.root? q.root = some h

/-- Each reference in `t` was in the store before, or the step put it in a
binding of its frame, of an activation it began, or of one that could already
name what it names, and it is one the frame may pass on. -/
def Feeds (m : Machine P) (t : Store) (x : Strand P) : Prop :=
  ∀ r h, t.root? r = some h → h.places ≠ [] → m.store.root? r = some h ∨
    ∃ a ks A b n, keys x = (a, ks) :: A ∧ x.pending = [] ∧ r = .binding b n ∧
      (b = a ∨ ¬ Allocated m b ∨ ∀ p ∈ h.places, LocalTo [m.store] b [] p) ∧ Named m x a h

/-- Keep the row that installed a reference, including references from
arguments bound as part of applying the control. -/
def FromRow [Code C P] (c : C) (m : Machine P) (x : Strand P) (h : Held) : Prop :=
  ∃ f fs t evs ctl, x.frames = f :: fs ∧ x.mode = .run ∧
    execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl ∧
    ((∃ r, t.root? r = some h) ∨ h ∈ ctl.passes)

/-- The arguments a control binds in the activations it begins, each under
its name. -/
def binds : Control P → List (String × Held)
  | .call _ args _ _ => args
  | .tail _ args _ => args
  | .start _ args _ _ _ => args
  | .overlap members _ _ => members.flatMap (·.2)
  | _ => []

theorem binds_passes {ctl : Control P} {n : String} {h : Held} (mem : (n, h) ∈ binds ctl) : h ∈ ctl.passes := by
  cases ctl with
  | overlap members cells next =>
    obtain ⟨e, he, inside⟩ := List.mem_flatMap.mp mem
    exact List.mem_flatMap.mpr ⟨e, he, List.mem_map_of_mem (f := Prod.snd) inside⟩
  | call entry args dests resume => exact List.mem_map_of_mem (f := Prod.snd) mem
  | tail entry args rel => exact List.mem_map_of_mem (f := Prod.snd) mem
  | start entry args dest next walk => exact List.mem_map_of_mem (f := Prod.snd) mem
  | _ => exact absurd mem List.not_mem_nil

/-- Keep the slot with the value. The row left the value in that slot, or
its control bound it there in an activation that begins. -/
def SlotFrom [Code C P] (c : C) (m : Machine P) (x : Strand P) (b : ActId) (n : String) (h : Held) : Prop :=
  ∃ f fs t evs ctl, x.frames = f :: fs ∧ x.mode = .run ∧
    execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl ∧
    (t.root? (.binding b n) = some h ∨ (¬ Allocated m b ∧ (n, h) ∈ binds ctl))

theorem SlotFrom.fromRow [Code C P] {c : C} {m : Machine P} {x : Strand P} {b : ActId} {n : String} {h : Held}
    (made : SlotFrom c m x b n h) : FromRow c m x h := by
  obtain ⟨f, fs, t, evs, ctl, frames, mode, ran, found | ⟨_, mem⟩⟩ := made
  · exact ⟨f, fs, t, evs, ctl, frames, mode, ran, .inl ⟨_, found⟩⟩
  · exact ⟨f, fs, t, evs, ctl, frames, mode, ran, .inr (binds_passes mem)⟩

def RowFeeds [Code C P] (c : C) (m : Machine P) (t : Store) (x : Strand P) : Prop :=
  ∀ r h, t.root? r = some h → h.places ≠ [] → m.store.root? r = some h ∨
    ∃ a ks A b n, keys x = (a, ks) :: A ∧ x.pending = [] ∧ r = .binding b n ∧
      (b = a ∨ ¬ Allocated m b ∨ ∀ p ∈ h.places, LocalTo [m.store] b [] p) ∧
      Named m x a h ∧ SlotFrom c m x b n h

theorem RowFeeds.feeds [Code C P] {c : C} {m : Machine P} {t : Store} {x : Strand P}
    (rows : RowFeeds c m t x) : Feeds m t x := by
  intro r h found ne
  rcases rows r h found ne with old | ⟨a, ks, A, b, n, top, clear, root, home, named, _⟩
  · exact .inl old
  · exact .inr ⟨a, ks, A, b, n, top, clear, root, home, named⟩

/-- The outcome the host produced for a strand's call names no place. -/
def HostValue (x : Strand P) : Prop :=
  ∀ k d w nx v, x.mode = .host k d w nx (some v) → v.targets = none

/-- What the machine a step is taken from gives of the values the step
writes without a row, and of its row. -/
structure Sources [Code C P] (c : C) (env : Env) (m : Machine P) (x : Strand P) : Prop where
  row : ∀ f fs t evs ctl, x.frames = f :: fs → x.mode = .run → x.pending = [] →
    execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl → RowSources env m x f evs ctl
  plain : ∀ r h, m.store.root? r = some h → h.places ≠ [] → ∃ a n, r = .binding a n
  result : ∀ y ∈ m.strands, ∀ v, y.result = some v → v.targets = none
  host : HostValue x

/-! ## The strands and frames a site begins -/

theorem startNext_counts (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (i : Nat) (entry : P) (args : List (String × Held)) (y : StrandId) :
    (startNext m s o site cells r i entry args).counts y =
      if y = o then { m.counts o with started := (m.counts o).started + 1 } else m.counts y := by
  unfold startNext
  rw [StepWalk.counts_emit]
  exact FrameStep.counts_ite _ _ _ _

theorem inOrderNext_counts (m : Machine P) (o : StrandId) (site i : Nat)
    (args : List (String × Held)) (y : StrandId) :
    (inOrderNext m o site i args).counts y =
      if y = o then { m.counts o with started := (m.counts o).started + 1 } else m.counts y :=
  FrameStep.counts_ite _ _ _ _

theorem notReserved (m : Machine P) (o : StrandId) : ¬ Reserved m (o ++ [(m.counts o).started]) :=
  fun h => Nat.lt_irrefl _ (h o _ (List.prefix_refl _))

theorem grown {m n : Machine P} {o : StrandId}
    (h : ∀ y, n.counts y =
      if y = o then { m.counts o with started := (m.counts o).started + 1 } else m.counts y)
    {z : StrandId} (r : Reserved m z) : Reserved n z :=
  FrameStep.reservedGrow r fun y => by
    rw [h y]
    split
    · rename_i e
      subst e
      exact Nat.le_succ _
    · exact Nat.le_refl _

theorem startMembers_strands (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∃ B : List (Strand P), (startMembers m s o site cells r i entries).1.strands = m.strands ++ B ∧
        (startMembers m s o site cells r i entries).2 = B.map (·.id) ∧
        (∀ z ∈ B, Born m r.redirect z) ∧
        (∀ a, a ∈ (startMembers m s o site cells r i entries).1.store.acts ↔
          a ∈ B.map (fun z => ((z.id, 0) : ActId)) ∨ a ∈ m.store.acts) ∧
        ∀ q h, (startMembers m s o site cells r i entries).1.store.root? q = some h → h.places ≠ [] →
          m.store.root? q = some h ∨
            ∃ z ∈ B, ∃ n, q = .binding (z.id, 0) n ∧ ∃ e ∈ entries, (n, h) ∈ e.2
  | [], m, i => ⟨[], by simp [startMembers], rfl, by simp, by simp [startMembers],
      fun _ _ h _ => .inl h⟩
  | (entry, args) :: rest, m, i => by
    obtain ⟨B, hs, hi, born, acts, roots⟩ :=
      startMembers_strands s o site cells r rest (startNext m s o site cells r i entry args) (i + 1)
    obtain ⟨z, initial, str, sto, hid, hz, plain⟩ : ∃ (z : Strand P) (initial : List (String × Held)),
        (startNext m s o site cells r i entry args).strands = m.strands ++ [z] ∧
        (startNext m s o site cells r i entry args).store = bindArgs m.store (z.id, 0) (args ++ initial) ∧
        z.id = o ++ [(m.counts o).started] ∧ Born m r.redirect z ∧
        ∀ d ∈ initial, d.2.places = [] := by
      unfold startNext
      rw [Machine.emit_strands, Machine.emit_store]
      refine ⟨_, _, rfl, rfl, rfl, ⟨notReserved m o, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
      · intro g hg
        cases List.mem_singleton.mp hg
        rfl
      · intro d hd
        rcases List.mem_append.mp hd with new | old
        · obtain ⟨⟨j, cl⟩, _, rfl⟩ := List.mem_map.mp new
          exact .inr ⟨_, rfl⟩
        · exact .inl old
      · intro d hd
        obtain ⟨⟨j, cl⟩, _, e⟩ := List.mem_filterMap.mp hd
        obtain ⟨h₀, first, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨v, rfl⟩ := Cell.initial_owned first
        exact owned_places _
    refine ⟨z :: B, ?_, ?_, ?_, ?_, ?_⟩
    · rw [startMembers_cons, hs, str, List.append_assoc]
      rfl
    · show (o ++ [(m.counts o).started]) :: _ = _
      rw [List.map_cons, hid, ← hi]
      rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | later
      · exact hz
      · have b := born y later
        exact { b with fresh := fun h => b.fresh (grown (startNext_counts m s o site cells r i entry args) h) }
    · intro a
      rw [startMembers_cons, acts, sto, bind_acts, List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
    · intro q h found ne
      rw [startMembers_cons] at found
      rcases roots q h found ne with old | ⟨y, hy, n, e, x, hx, hd⟩
      · rw [sto] at old
        rcases bind_root old with was | ⟨n, e, hd⟩
        · exact .inl was
        · rcases List.mem_append.mp hd with given | first
          · exact .inr ⟨z, List.mem_cons_self, n, e, _, List.mem_cons_self, given⟩
          · exact absurd (plain (n, h) first) ne
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, n, e, x, List.mem_cons_of_mem _ hx, hd⟩

theorem inOrder_frames (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), Reserved m o →
      (∀ g ∈ (inOrderMembers m o site i entries).2,
        g.act.1 = g.origin ∧ g.children = [] ∧ ¬ Reserved m g.act.1) ∧
      ((inOrderMembers m o site i entries).2.map (·.act)).Nodup ∧
      (∀ a, a ∈ (inOrderMembers m o site i entries).1.store.acts ↔
        a ∈ (inOrderMembers m o site i entries).2.map (·.act) ∨ a ∈ m.store.acts) ∧
      ∀ q h, (inOrderMembers m o site i entries).1.store.root? q = some h →
        m.store.root? q = some h ∨ ∃ g ∈ (inOrderMembers m o site i entries).2, ∃ n,
          q = .binding g.act n ∧ ∃ e ∈ entries, (n, h) ∈ e.2
  | [], m, i, _ => ⟨by simp [inOrderMembers], by simp [inOrderMembers], by simp [inOrderMembers],
      fun _ _ h => .inl h⟩
  | (entry, args) :: rest, m, i, res => by
    have counts := inOrderNext_counts m o site i args
    obtain ⟨each, once, acts, roots⟩ :=
      inOrder_frames o site rest (inOrderNext m o site i args) (i + 1) (grown counts res)
    rw [inOrderMembers_cons]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | later
      · exact ⟨rfl, rfl, notReserved m o⟩
      · obtain ⟨h1, h2, h3⟩ := each g later
        exact ⟨h1, h2, fun h => h3 (grown counts h)⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun mem => ?_, once⟩
      obtain ⟨g, hg, e⟩ := List.mem_map.mp mem
      refine (each g hg).2.2 ?_
      rw [e]
      exact FrameStep.reservedChild (grown counts res) (by rw [counts, ite_eq_left rfl]; exact Nat.lt_succ_self _)
    · intro a
      rw [acts, List.map_cons, List.mem_cons]
      show _ ∨ a ∈ (bindArgs m.store (o ++ [(m.counts o).started], 0) args).acts ↔ _
      rw [bind_acts]
      constructor
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
    · intro q h found
      rcases roots q h found with old | ⟨g, hg, n, e, x, hx, hd⟩
      · have old' : (bindArgs m.store (o ++ [(m.counts o).started], 0) args).root? q = some h := old
        rcases bind_root old' with was | ⟨n, e, hd⟩
        · exact .inl was
        · exact .inr ⟨_, List.mem_cons_self, n, e, _, List.mem_cons_self, hd⟩
      · exact .inr ⟨g, List.mem_cons_of_mem _ hg, n, e, x, List.mem_cons_of_mem _ hx, hd⟩

/-! ## A step's shape -/

section
variable {m : Machine P} {x X : Strand P} {L : List (Strand P)} {t : Store} {new gone : List ActId}
  {B : List (Strand P)}

theorem found_unique (nd : (m.strands.map (·.id)).Nodup) {y z : Strand P} (hy : y ∈ m.strands)
    (hz : z ∈ m.strands) (e : y.id = z.id) : y = z :=
  Option.some.inj ((strand?_of_nodup nd hy).symm.trans (e ▸ strand?_of_nodup nd hz))

/-- The step sets one record over the strands and those it starts. -/
theorem Moved.set (inv : FrameStep.Inv m) (mem : x ∈ m.strands)
    (hL : L = setL (m.strands ++ B) X) (born : ∀ z ∈ B, ¬ Reserved m z.id)
    (turn : Turn m x X new gone B) (live : x.completed = false) (id : X.id = x.id)
    (redirect : X.redirect = x.redirect) (done : X.completed = true → owned X = [])
    (org : (∀ g ∈ x.frames, g.act.1 = g.origin) → ∀ g ∈ X.frames, g.act.1 = g.origin)
    (result : ∀ v, X.result = some v → x.result = some v ∨ (v.targets = none ∧ X.completed = true))
    (acts : ∀ a, a ∈ t.acts ↔
      a ∈ new ∨ a ∈ B.map (fun z => (z.id, 0)) ∨ (a ∈ m.store.acts ∧ a ∉ gone)) :
    Moved m L t x X new gone B := by
  subst hL
  have keep : ∀ y, y.id ≠ x.id → y ∈ m.strands ++ B → y ∈ setL (m.strands ++ B) X := by
    intro y ne hy
    refine List.mem_map.mpr ⟨y, hy, ?_⟩
    have no : (y.id == X.id) = false := by rw [id]; simpa using ne
    rw [no]
    rfl
  refine ⟨turn, live, id, redirect, done, org, result, ?_, ?_, ?_, ?_, acts⟩
  · refine List.mem_map.mpr ⟨x, List.mem_append_left _ mem, ?_⟩
    rw [id, beq_self_eq_true]
    rfl
  · intro y hy
    obtain ⟨z, hz, e⟩ := List.mem_map.mp hy
    split at e
    · exact .inl e.symm
    · rename_i ne
      subst e
      rcases List.mem_append.mp hz with old | fresh
      · refine .inr (.inl ⟨old, fun e => ne ?_⟩)
        rw [id, e, beq_self_eq_true]
      · exact .inr (.inr fresh)
  · exact fun y hy ne => keep y ne (List.mem_append_left _ hy)
  · intro z hz
    refine keep z (fun e => born z hz ?_) (List.mem_append_right _ hz)
    rw [e]
    exact inv.ids x mem

/-- The step sets no record and leaves the activations. -/
theorem Moved.idle (nd : (m.strands.map (·.id)).Nodup) (mem : x ∈ m.strands) (hL : L = m.strands)
    (live : x.completed = false) (acts : t.acts = m.store.acts) : Moved m L t x x [] [] [] := by
  subst hL
  refine ⟨.same rfl rfl fun _ => rfl, live, rfl, rfl, fun h => ?_, fun h => h, fun _ h => .inl h, mem,
    fun y hy => ?_, fun _ hy _ => hy, by simp, by simp [acts]⟩
  · rw [live] at h
    cases h
  · by_cases e : y.id = x.id
    · exact .inl (found_unique nd hy mem e)
    · exact .inr (.inl ⟨hy, e⟩)

end

/-- What a control does, from the machine `m1` its row leaves, for the strand
whose record at the step's machine `m` was `x`. -/
def Runs (env : Env) (m m1 n : Machine P) (x : Strand P) (ctl : Control P) (o : StrandId) : Prop :=
  ∃ X new gone B, Moved m n.strands n.store x X new gone B ∧ HostValue X ∧
    (ctl.receivesValue env m1 o = true → ∀ r h, n.store.root? r = some h → h.places ≠ [] →
      m1.store.root? r = some h ∨
        ∃ b n', r = .binding b n' ∧ ¬ Allocated m b ∧ (n', h) ∈ binds ctl)

section
variable {env : Env} {m m1 n : Machine P} {x : Strand P} {f : Frame P} {fs : List (Frame P)}
  {accs : List Access} {eff e : List Effect} {ctl : Control P} {wins : List (ActId × List WindowExtent)}

/-- What a control's step starts from. -/
structure Ready (m m1 : Machine P) (x : Strand P) (f : Frame P) (fs : List (Frame P)) : Prop where
  inv : FrameStep.Inv m
  nd : (m.strands.map (·.id)).Nodup
  mem : x ∈ m.strands
  live : x.completed = false
  pending : x.pending = []
  mode : x.mode = .run
  frames : x.frames = f :: fs
  org : f.act.1 = f.origin
  strands : m1.strands = m.strands
  counts : ∀ o, m1.counts o = m.counts o
  acts : m1.store.acts = m.store.acts

/-- A record at no join and with no outcome of the host. -/
def Calm (x : Strand P) : Prop := (∀ z, x.mode.joins z = false) ∧ HostValue x

namespace Ready

theorem keyed (w : Ready m m1 x f fs) : keys x = (f.act, f.children) :: fs.map key := by
  simp only [keys, w.frames]
  rfl

theorem redirected (x : Strand P) : x.reach.redirect = x.redirect := by
  unfold Strand.reach
  split <;> rfl

theorem reserved (w : Ready m m1 x f fs) : Reserved m f.origin :=
  w.inv.frames x w.mem f (by rw [w.frames]; exact List.mem_cons_self)

theorem runs (w : Ready m m1 x f fs) : Calm x := by
  unfold Calm HostValue
  rw [w.mode]
  exact ⟨fun _ => rfl, fun _ _ _ _ _ h => by cases h⟩

theorem going (w : Ready m m1 x f fs) {X : Strand P} (h : X.completed = x.completed) :
    X.completed = true → owned X = [] := by
  rw [h, w.live]
  intro no
  cases no

theorem orgs (w : Ready m m1 x f fs) {g : Frame P} (ha : g.act.1 = g.origin)
    (h : ∀ y ∈ x.frames, y.act.1 = y.origin) : ∀ y ∈ g :: fs, y.act.1 = y.origin := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | later
  · exact ha
  · exact h y (by rw [w.frames]; exact List.mem_cons_of_mem _ later)

/-- A control that goes on in the same frames and writes no reference. -/
theorem settle (w : Ready m m1 x f fs) {X : Strand P} (hs : n.strands = setL m1.strands X)
    (id : X.id = x.id) (redirect : X.redirect = x.redirect) (live : X.completed = false)
    (mode : Calm X) (result : X.result = x.result) (hk : keys X = keys x) (hd : drops X.pending = [])
    (org : (∀ g ∈ x.frames, g.act.1 = g.origin) → ∀ g ∈ X.frames, g.act.1 = g.origin)
    (acts : n.store.acts = m1.store.acts)
    (refs : ctl.receivesValue env m1 f.origin = true → Still m1.store n.store) :
    Runs env m m1 n x ctl f.origin := by
  refine ⟨X, [], [], [], Moved.set w.inv w.mem (by rw [hs, w.strands, List.append_nil]) (by simp)
    (.same hk (by rw [hd, w.pending]; rfl) fun z => (mode.1 z).trans (w.runs.1 z).symm) w.live id redirect
    (fun h => by rw [live] at h; cases h) org (fun v h => .inl (result ▸ h))
    (by simp [acts, w.acts]), mode.2, fun value r h found ne => ?_⟩
  exact ((refs value).refs r h found ne).imp_right False.elim

theorem quiet (w : Ready m m1 x f fs) {X : Strand P} (hs : n.strands = setL m1.strands X)
    (id : X.id = x.id) (redirect : X.redirect = x.redirect) (live : X.completed = false)
    (mode : Calm X) (result : X.result = x.result) (hk : keys X = keys x) (hd : drops X.pending = [])
    (org : (∀ g ∈ x.frames, g.act.1 = g.origin) → ∀ g ∈ X.frames, g.act.1 = g.origin)
    (still : Still m1.store n.store) : Runs env m m1 n x ctl f.origin :=
  w.settle hs id redirect live mode result hk hd org still.acts fun _ => still

theorem call (w : Ready m m1 x f fs) :
    ¬ Allocated m (f.origin, (m1.counts f.origin).acts) := by
  intro al
  have lt := al.1
  rw [w.counts] at lt
  exact Nat.lt_irrefl _ lt

theorem idle (w : Ready m m1 x f fs) (hs : n.strands = m1.strands) (still : Still m1.store n.store) :
    Runs env m m1 n x ctl f.origin :=
  ⟨x, [], [], [], Moved.idle w.nd w.mem (hs.trans w.strands) w.live (still.acts.trans w.acts), w.runs.2,
    fun _ r h found ne => (still.refs r h found ne).imp_right False.elim⟩

theorem ret (w : Ready m m1 x f fs) {results : List Owned}
    (h : applyControl env m1 { x with steps := x.steps + 1, windows := wins } f fs (.ret results) accs eff = .next n e) :
    Runs env m m1 n x (.ret results) f.origin := by
  have values : ∀ ds : List Place, ∀ v : Held,
      (∃ p, (p, v) ∈ ds.zip (results.map Held.owned)) → v.places = [] := by
    rintro ds v ⟨p, hp⟩
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hp).2
    exact owned_places u
  simp only [applyControl] at h
  split at h
  · cases h
  rename_i kids
  have none' : f.children = [] := by simpa using kids
  have ks : keys x = (f.act, []) :: fs.map key := by rw [w.keyed, none']
  split at h
  · cases h
    exact w.idle (Machine.emit_strands _ _ _) (by rw [Machine.emit_store]; exact .refl)
  cases fs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · split at h
      · cases h
      · split at h
        · split at h
          · split at h
            · rename_i walk none₁ some₁ _ b hw
              cases h
              have q := (Quiet.ofWrite hw).value rfl
              refine ⟨_, [], [], [], Moved.set w.inv w.mem
                (X := { x with
                  steps := x.steps + 1, windows := wins
                  frames := []
                  resultRelease := none
                  pending := [.release (discardedResultPlace f.act) walk, .drop f.act] })
                (by rw [Strands.setStrand_strands, lifecycleWrite_strands hw, w.strands, List.append_nil, none₁])
                (by simp) (.discard w.mode w.pending ks rfl rfl w.mode) w.live rfl rfl
                (w.going rfl)
                (fun _ g hg => by cases hg) (fun v h => .inl h)
                (by intro a; show a ∈ b.store.acts ↔ _; rw [q.acts, w.acts]; simp), w.runs.2,
                fun _ r v found ne => (q.refs r v found ne).imp_right False.elim⟩
            · cases h
          · cases h
        · cases h
    · cases h
      have finish : ∀ g : List ActId, (g = [f.act] ∨ (([] : List Key) = [] ∧ g = [])) →
          (∀ a, a ∈ (m1.lastReturn x.id f.act).store.acts ↔ a ∈ m.store.acts ∧ a ∉ g) →
          ∀ res : Option Held, (∀ v, res = some v → v.targets = none) →
          Moved m (setL m1.strands { x with
              steps := x.steps + 1, windows := wins, completed := true, frames := [], result := res })
            (m1.lastReturn x.id f.act).store x { x with
              steps := x.steps + 1, windows := wins, completed := true, frames := [], result := res } [] g [] := by
        intro g hg acts res hres
        refine Moved.set w.inv w.mem (by rw [w.strands, List.append_nil]) (by simp)
          (.pop w.mode w.pending ks rfl hg w.pending w.mode) w.live rfl rfl
          (fun _ => by simp [owned, keys, w.pending, drops]) (fun _ g hg => by cases hg)
          (fun v h => .inr ⟨hres v h, rfl⟩) (by intro a; rw [acts]; simp)
      have res : ∀ v, (if (!(({ x with steps := x.steps + 1, windows := wins } : Strand P).resultTo.toList).isEmpty) = true
          then results.head?.map Held.owned else none) = some v → v.targets = none := by
        intro v hv
        split at hv
        · obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hv
          rfl
        · cases hv
      by_cases first : f.act = (x.id, 0)
      · have e := Machine.lastReturn_first (m := m1) first
        have moved := finish [] (.inr ⟨rfl, rfl⟩) (by intro a; rw [e, w.acts]; simp) _ res
        rw [← Machine.lastReturn_strands m1 x.id f.act] at moved
        refine ⟨_, [], [], [], moved, w.runs.2, fun _ r v found _ => .inl ?_⟩
        · have found' : (m1.lastReturn x.id f.act).store.root? r = some v := found
          rw [e] at found'
          exact found'
      · have e := Machine.lastReturn_store m1 x.id f.act
        rw [ite_eq_right first] at e
        have moved := finish [f.act] (.inl rfl)
          (by intro a; rw [e, FrameStep.mem_drop, w.acts]; simp) _ res
        rw [← Machine.lastReturn_strands m1 x.id f.act] at moved
        refine ⟨_, [], [f.act], [], moved, w.runs.2, fun _ r v found _ => .inl ?_⟩
        · have found' : (m1.lastReturn x.id f.act).store.root? r = some v := found
          rw [e] at found'
          exact Store.root?_of_dropActivation found'
  | cons g rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i b hw
      cases h
      have q := Quiet.ofPairs hw
      have base : ∀ r v, b.store.root? r = some v → v.places ≠ [] → m1.store.root? r = some v := by
        intro r v found ne
        rcases q.refs r v found ne with old | ⟨p, hp⟩
        · have old' : ((m1.emit x.id (activationEnd m1 f.act)).store.dropActivation f.act).root? r =
              some v := old
          rw [Machine.emit_store] at old'
          exact Store.root?_of_dropActivation old'
        · split at hp
          · exact absurd (values _ v ⟨p, hp⟩) ne
          · cases hp
      refine ⟨_, [], [f.act], [], Moved.set w.inv w.mem
        (X := { x with steps := x.steps + 1, windows := wins, frames := g :: rest })
        (by
          rw [Strands.setStrand_strands, writePairs_strands hw, Machine.dropActivation_strands,
            Machine.emit_strands, w.strands, List.append_nil])
        (by simp) (.pop w.mode w.pending ks rfl (.inl rfl) w.pending w.mode) w.live rfl rfl
        (w.going rfl)
        (fun org g' hg => org g' (by rw [w.frames]; exact List.mem_cons_of_mem _ hg)) (fun v h => .inl h)
        ?_, w.runs.2, fun _ r v found ne => .inl (base r v found ne)⟩
      intro a
      show a ∈ b.store.acts ↔ _
      rw [q.acts]
      show a ∈ ((m1.emit x.id (activationEnd m1 f.act)).store.dropActivation f.act).acts ↔ _
      rw [Machine.emit_store, FrameStep.mem_drop, w.acts]
      simp
    · cases h

theorem overlap (w : Ready m m1 x f fs) {members : List (P × List (String × Held))} {cells : List Cell}
    {next : P}
    (h : applyControl env m1 { x with steps := x.steps + 1, windows := wins } f fs (.overlap members cells next) accs eff =
      .next n e) : Runs env m m1 n x (.overlap members cells next) f.origin := by
  let site := (m1.counts f.origin).sites
  let m1' := m1.setCounts f.origin { m1.counts f.origin with sites := site + 1 }
  have started : ∀ y, (m1'.counts y).started = (m.counts y).started := by
    intro y
    show ((m1.setCounts _ _).counts y).started = _
    rw [FrameStep.counts_ite, ← w.counts y]
    split
    · rename_i e
      rw [e]
    · rfl
  have back : ∀ z, Reserved m z → Reserved m1' z :=
    fun z r => FrameStep.reservedGrow r fun y => Nat.le_of_eq (started y).symm
  have passed : ∀ {n : String} {h : Held}, (∃ e ∈ members, (n, h) ∈ e.2) →
      (n, h) ∈ binds (Control.overlap members cells next) :=
    fun ⟨e, he, hd⟩ => List.mem_flatMap.mpr ⟨e, he, hd⟩
  simp only [applyControl] at h
  split at h
  · cases h
    obtain ⟨B, hs, hi, born, acts, roots⟩ := startMembers_strands x.id f.origin site cells
      ({ x with steps := x.steps + 1, windows := wins } : Strand P).reach members m1' 0
    have born' : ∀ z ∈ B, Born m x.redirect z := by
      intro z hz
      have b := born z hz
      rw [redirected] at b
      exact { b with fresh := fun r => b.fresh (back _ r) }
    refine ⟨_, [], [], B, Moved.set w.inv w.mem
      (X := { x with
        steps := x.steps + 1, windows := wins
        mode := .joining (startMembers m1' x.id f.origin site cells
          ({ x with steps := x.steps + 1, windows := wins } : Strand P).reach 0 members).2 cells next })
      (by
        rw [Strands.setStrand_strands]
        show setL (startMembers m1' _ _ _ _ _ _ _).1.strands _ = _
        rw [hs]
        show setL (m1.strands ++ B) _ = _
        rw [w.strands]) (fun z hz => (born' z hz).fresh)
      (.link w.mode w.pending w.keyed w.keyed w.pending (fun z hz => .inl hz) ?_ ?_ born' ?_)
      w.live rfl rfl (w.going rfl)
      (fun h => h) (fun v h => .inl h) ?_, (fun _ _ _ _ _ h => by cases h), fun _ r v found ne => ?_⟩
    · intro z hz
      rcases hz with old | j
      · exact .inl old
      · rw [hi] at j
        exact .inr (List.contains_iff_mem.mp j)
    · intro z hz
      refine .inr ?_
      rw [hi]
      exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
    · intro z j kid
      rw [hi] at j
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp j)
      exact ⟨kid, (born' y hy).fresh⟩
    · intro a
      show a ∈ (startMembers m1' _ _ _ _ _ _ _).1.store.acts ↔ _
      rw [acts]
      show _ ∨ a ∈ m1.store.acts ↔ _
      rw [w.acts]
      simp
    · rcases roots r v found ne with old | ⟨z, hz, n', er, given⟩
      · exact .inl old
      · exact .inr ⟨_, n', er, fun al => (born' z hz).fresh al.2, passed given⟩
  · cases h
    obtain ⟨each, once, acts, roots⟩ := inOrder_frames f.origin site members m1' 0 (back _ w.reserved)
    have shape : (inOrderMembers m1' f.origin site 0 members).2.map key =
        ((inOrderMembers m1' f.origin site 0 members).2.map (·.act)).map fun a => (a, []) := by
      rw [List.map_map]
      refine List.map_congr_left fun g hg => ?_
      show (g.act, g.children) = (g.act, [])
      rw [(each g hg).2.1]
    have firsts : (((inOrderMembers m1' f.origin site 0 members).2.map key).map (·.1)) =
        (inOrderMembers m1' f.origin site 0 members).2.map (·.act) := by
      rw [List.map_map]
      rfl
    refine ⟨_, _, [], [], Moved.set w.inv w.mem
      (X := { x with
        steps := x.steps + 1, windows := wins
        frames := (inOrderMembers m1' f.origin site 0 members).2 ++ { f with point := next } :: fs })
      (by
        rw [Strands.setStrand_strands, Machine.noteLaunch_strands, Machine.emit_strands]
        show setL (inOrderMembers m1' _ _ _ _).1.strands _ = _
        rw [OwnStep.inOrderMembers_strands]
        show setL m1.strands _ = _
        rw [w.strands, List.append_nil]) (by simp)
      (.push (N := (inOrderMembers m1' f.origin site 0 members).2.map key) w.mode w.pending w.keyed
        (by simp only [keys, List.map_append, List.map_cons]; rfl) ?_ (by rw [firsts]; exact once) ?_ w.pending w.mode)
      w.live rfl rfl (w.going rfl) ?_
      (fun v h => .inl h) ?_, w.runs.2, fun _ r v found ne => ?_⟩
    · intro e he
      rw [shape] at he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      rfl
    · intro e he
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
      have no : ¬ Reserved m g.act.1 := fun r => (each g hg).2.2 (back _ r)
      exact ⟨fun al => no al.2, .inr no⟩
    · intro org g hg
      rcases List.mem_append.mp hg with new | old
      · exact (each g new).1
      · exact w.orgs (g := { f with point := next }) w.org org g old
    · intro a
      rw [firsts]
      show a ∈ ((inOrderMembers m1' f.origin site 0 members).1.emit x.id _).store.acts ↔ _
      rw [Machine.emit_store, acts]
      show _ ∨ a ∈ m1.store.acts ↔ _
      rw [w.acts]
      simp
    · have found' : ((inOrderMembers m1' f.origin site 0 members).1.emit x.id _).store.root? r = some v :=
        found
      rw [Machine.emit_store] at found'
      rcases roots r v found' with old | ⟨g, hg, n', er, given⟩
      · exact .inl old
      · exact .inr ⟨_, n', er, fun al => (each g hg).2.2 (back _ al.2), passed given⟩

/-- Each control does what `Runs` says. -/
theorem control (w : Ready m m1 x f fs)
    (h : applyControl env m1 { x with steps := x.steps + 1, windows := wins } f fs ctl accs eff = .next n e) :
    Runs env m m1 n x ctl f.origin := by
  have dropsNil : drops x.pending = [] := by rw [w.pending]; rfl
  have goes : ∀ next : P, keys ({ x with
      steps := x.steps + 1, windows := wins, frames := { f with point := next } :: fs } : Strand P) = keys x := by
    intro next
    rw [w.keyed]
    rfl
  have orgs : ∀ next : P, (∀ g ∈ x.frames, g.act.1 = g.origin) →
      ∀ g ∈ ({ f with point := next } : Frame P) :: fs, g.act.1 = g.origin :=
    fun next org => w.orgs (g := { f with point := next }) w.org org
  cases ctl with
  | goto next =>
    have hs := Strands.goto_strands h
    simp only [applyControl] at h
    cases h
    exact w.quiet hs rfl rfl w.live w.runs rfl (goes next) dropsNil (orgs next) .refl
  | call entry args dests resume =>
    have hs := Strands.call_strands h
    simp only [applyControl] at h
    cases h
    refine ⟨_, _, [], [], Moved.set w.inv w.mem
      (X := { x with
        steps := x.steps + 1, windows := wins
        frames := { point := entry, act := (f.origin, (m1.counts f.origin).acts), dests, origin := f.origin } ::
          { f with point := resume } :: fs })
      (by rw [hs, w.strands, List.append_nil]) (by simp)
      (.push (N := [((f.origin, (m1.counts f.origin).acts), [])]) w.mode w.pending w.keyed rfl
        (by simp) (by simp) ?_ w.pending w.mode) w.live rfl rfl
      (w.going rfl) ?_ (fun v h => .inl h) ?_,
      w.runs.2, fun _ r v found ne => ?_⟩
    · intro e he
      cases List.mem_singleton.mp he
      exact ⟨w.call, .inl w.org.symm⟩
    · intro org g hg
      rcases List.mem_cons.mp hg with rfl | old
      · rfl
      · exact orgs resume org g old
    · intro a
      show a ∈ (Machine.emit _ _ _).store.acts ↔ _
      rw [Machine.emit_store]
      show a ∈ (bindArgs m1.store _ args).acts ↔ _
      rw [bind_acts, w.acts]
      simp
    · have found' : (Machine.emit _ _ _).store.root? r = some v := found
      rw [Machine.emit_store] at found'
      rcases bind_root found' with old | ⟨n', er, hd⟩
      · exact .inl old
      · exact .inr ⟨_, n', er, w.call, hd⟩
  | ret results => exact w.ret h
  | tail entry args rel =>
    have hs := Strands.tail_strands h
    simp only [applyControl] at h
    split at h
    · cases h
    rename_i kids
    have none' : f.children = [] := by simpa using kids
    split at h
    · cases h
    cases h
    refine ⟨_, _, [], [], Moved.set w.inv w.mem
      (X := { x with
        steps := x.steps + 1, windows := wins
        frames := { point := entry, act := (f.origin, (m1.counts f.origin).acts), dests := f.dests,
                    origin := f.origin } :: fs
        pending := x.pending ++ (rel.map fun y =>
          (({ x with steps := x.steps + 1, windows := wins } : Strand P).reached y.1, y.2)).map
            (fun y => Pending.release y.1 y.2) ++ [Pending.drop f.act] })
      (by rw [hs, w.strands, List.append_nil]) (by simp)
      (.tail w.mode w.pending (by rw [w.keyed, none']) rfl w.org.symm w.call ?_ w.mode) w.live rfl rfl
      (w.going rfl)
      (fun org => w.orgs (g := { point := entry, act := (f.origin, (m1.counts f.origin).acts),
                                 dests := f.dests, origin := f.origin }) rfl org)
      (fun v h => .inl h) ?_, w.runs.2, fun _ r v found ne => ?_⟩
    · show drops (x.pending ++ _ ++ [Pending.drop f.act]) = _
      rw [drops_append, drops_append, dropsNil, drops_releases]
      rfl
    · intro a
      show a ∈ (Machine.emit _ _ _).store.acts ↔ _
      rw [Machine.emit_store]
      show a ∈ (bindArgs m1.store _ args).acts ↔ _
      rw [bind_acts, w.acts]
      simp
    · have found' : (Machine.emit _ _ _).store.root? r = some v := found
      rw [Machine.emit_store] at found'
      rcases bind_root found' with old | ⟨n', er, hd⟩
      · exact .inl old
      · exact .inr ⟨_, n', er, w.call, hd⟩
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    let S : Strand P :=
      { id := f.origin ++ [(m1.counts f.origin).started]
        frames := [{ point := entry
                     act := (f.origin ++ [(m1.counts f.origin).started], 0)
                     origin := f.origin ++ [(m1.counts f.origin).started] }]
        resultTo := dest
        resultRelease := walk }
    have fresh : ¬ Reserved m S.id := by
      show ¬ Reserved m (f.origin ++ [(m1.counts f.origin).started])
      rw [w.counts]
      exact notReserved m f.origin
    have born : ∀ z ∈ [S], Born m x.redirect z := by
      intro z hz
      cases List.mem_singleton.mp hz
      refine ⟨fresh, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun d hd => by cases hd⟩
      intro g hg
      cases List.mem_singleton.mp hg
      rfl
    refine ⟨_, [], [], [S], Moved.set w.inv w.mem
      (X := { x with
        steps := x.steps + 1, windows := wins
        frames := { f with point := next, children := f.children ++ [S.id] } :: fs })
      (by
        rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]
        show setL (m1.strands ++ [S]) _ = _
        rw [w.strands]) (fun z hz => (born z hz).fresh)
      (.link w.mode w.pending w.keyed rfl w.pending (fun z hz => .inl (List.mem_append_left _ hz)) ?_
        ?_ born ?_) w.live rfl rfl
      (w.going rfl)
      (fun org => w.orgs (g := { f with point := next, children := f.children ++ [S.id] }) w.org org)
      (fun v h => .inl h) ?_, w.runs.2, fun _ r v found ne => ?_⟩
    · intro z hz
      rcases hz with mem | j
      · rcases List.mem_append.mp mem with old | new
        · exact .inl old
        · exact .inr (by simpa using new)
      · rw [show ({ x with
          steps := x.steps + 1, windows := wins
          frames := { f with point := next, children := f.children ++ [S.id] } :: fs } : Strand P).mode =
            x.mode from rfl, w.mode] at j
        cases j
    · intro z hz
      cases List.mem_singleton.mp hz
      exact .inl (List.mem_append_right _ List.mem_cons_self)
    · intro z j _
      rw [show ({ x with
        steps := x.steps + 1, windows := wins
        frames := { f with point := next, children := f.children ++ [S.id] } :: fs } : Strand P).mode =
          x.mode from rfl, w.mode] at j
      cases j
    · intro a
      show a ∈ (Machine.emit _ _ _).store.acts ↔ _
      rw [Machine.emit_store]
      show a ∈ (bindArgs m1.store _ args).acts ↔ _
      rw [bind_acts, w.acts]
      simp
      exact Iff.rfl
    · have found' : (Machine.emit _ _ _).store.root? r = some v := found
      rw [Machine.emit_store] at found'
      rcases bind_root found' with old | ⟨n', er, hd⟩
      · exact .inl old
      · exact .inr ⟨_, n', er, fun al => fresh al.2, hd⟩
  | join next =>
    have hs := Strands.join_strands h
    simp only [applyControl] at h
    cases h
    refine ⟨_, [], [], [], Moved.set w.inv w.mem
      (X := { x with
        steps := x.steps + 1, windows := wins
        mode := .joining f.children [] next
        frames := { f with children := [] } :: fs })
      (by rw [hs, w.strands, List.append_nil]) (by simp)
      (.link (ks' := []) w.mode w.pending w.keyed rfl w.pending
        (fun z hz => .inr (List.contains_iff_mem.mpr hz)) ?_ (by simp) (by simp) (fun _ _ kid => by cases kid)) w.live rfl rfl
      (w.going rfl)
      (fun org => w.orgs (g := { f with children := [] }) w.org org) (fun v h => .inl h)
      (by intro a; show a ∈ m1.store.acts ↔ _; rw [w.acts]; simp), (fun _ _ _ _ _ h => by cases h),
      fun _ r v found ne => .inl found⟩
    intro z hz
    rcases hz with mem | j
    · cases mem
    · exact .inl (List.contains_iff_mem.mp j)
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · rename_i i hi
      have hm : i ∈ f.children := List.mem_of_find?_eq_some hi
      cases h
      refine ⟨_, [], [], [], Moved.set w.inv w.mem
        (X := { x with
          steps := x.steps + 1, windows := wins
          mode := .joining [i] [] next
          frames := { f with children := f.children.filter (· != i) } :: fs })
        (by rw [Strands.setStrand_strands, w.strands, List.append_nil]) (by simp)
        (.link (ks' := f.children.filter (· != i)) w.mode w.pending w.keyed rfl w.pending ?_ ?_
          (by simp) (by simp) (fun z j kid => ?_)) w.live rfl rfl
        (w.going rfl)
        (fun org => w.orgs (g := { f with children := f.children.filter (· != i) }) w.org org)
        (fun v h => .inl h) (by intro a; show a ∈ m1.store.acts ↔ _; rw [w.acts]; simp), (fun _ _ _ _ _ h => by cases h),
        fun _ r v found ne => .inl found⟩
      · intro z hz
        by_cases e : z = i
        · exact .inr (by rw [e]; simp [Mode.joins])
        · exact .inl (List.mem_filter.mpr ⟨hz, by simpa using e⟩)
      · intro z hz
        rcases hz with mem | j
        · exact .inl (List.mem_filter.mp mem).1
        · have : z = i := by simpa [Mode.joins] using j
          exact .inl (this ▸ hm)
      · have e : z = i := by simpa [Mode.joins] using j
        simp [e] at kid
    · cases h
  | overlap members cells next => exact w.overlap h
  | create kind walk value dest next =>
    have hs := Strands.ctlCreate_strands h
    simp only [applyControl] at h
    split at h
    · rename_i b hc
      cases h
      exact w.quiet hs rfl rfl w.live w.runs rfl (goes next) dropsNil (orgs next)
        (show Still m1.store b.store from Quiet.ofCreate hc)
    · cases h
  | share o dest next =>
    have hs := Strands.ctlShare_strands h
    simp only [applyControl] at h
    split at h
    · rename_i b hc
      cases h
      exact w.quiet hs rfl rfl w.live w.runs rfl (goes next) dropsNil (orgs next)
        (show Still m1.store b.store from Quiet.ofShare hc)
    · cases h
  | close handle dest next =>
    simp only [applyControl] at h
    split at h
    · rename_i b pend hc
      cases h
      refine w.quiet (X := { x with
          steps := x.steps + 1, windows := wins
          frames := { f with point := next } :: fs
          pending := pend ++ x.pending }) ?_ rfl rfl w.live w.runs rfl (goes next) ?_ (orgs next)
          (show Still m1.store b.store from Quiet.ofClose hc)
      · rw [Strands.setStrand_strands, OwnStep.close_strands hc]
      · show drops (pend ++ x.pending) = []
        rw [drops_append, dropsNil, drops_none (ReplaySteps.close_noDrop hc)]
        rfl
    · cases h
  | scopeExit ends rel next =>
    have hs := ReplaySteps.scopeExit_exact h
    have pend : drops (x.pending ++ (rel.map fun y => (x.reached y.1, y.2)).map
        fun y => Pending.release y.1 y.2) = [] := by
      rw [drops_append, dropsNil, drops_releases]
      rfl
    simp only [applyControl] at h
    split at h
    · cases h
      refine w.quiet hs rfl rfl w.live w.runs rfl (goes next) pend (orgs next) ?_
      show Still m1.store (if (ends.map (Root.binding f.act)).isEmpty then m1
        else m1.emit x.id [.scopeEnd (ends.map (Root.binding f.act))]).store
      split
      · exact .refl
      · rw [Machine.emit_store]
        exact .refl
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    split at h
    · cases h
    · split at h
      · rename_i b hb
        cases h
        exact w.quiet (X := { x with steps := x.steps + 1, windows := wins, mode := .atomic target header [] next })
          (by rw [Strands.setStrand_strands, OwnStep.begins_strands hb]) rfl rfl w.live ⟨fun _ => rfl, fun _ _ _ _ _ h => by cases h⟩ rfl rfl dropsNil
          (fun org => org) (show Still m1.store b.store from Quiet.ofBegins hb)
      · cases h
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · rename_i b pend hc
      cases h
      refine w.quiet (X := { x with
          steps := x.steps + 1, windows := wins
          holding := []
          readOnly := false
          frames := { f with point := next } :: fs
          pending := pend ++ x.pending }) ?_ rfl rfl w.live w.runs rfl (goes next) ?_ (orgs next)
          (show Still m1.store b.store from Quiet.ofComplete hc)
      · rw [Strands.setStrand_strands, OwnStep.complete_strands _ hc]
      · show drops (pend ++ x.pending) = []
        rw [drops_append, dropsNil, drops_none (ReplaySteps.complete_noDrop _ hc)]
        rfl
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine w.quiet (X := { x with
            steps := x.steps + 1, windows := wins
            frames := { f with point := next } :: fs
            mode := .host (m1.counts f.origin).hostCalls dest writes next none })
          (by rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]) rfl rfl w.live
          ⟨fun _ => rfl, fun _ _ _ _ _ h => by cases h⟩ rfl (goes next) dropsNil (orgs next) ?_
        show Still m1.store (Machine.emit _ _ _).store
        rw [Machine.emit_store]
        exact .refl
    · rename_i now
      have now' : waits = false := by simpa using now
      subst now'
      split at h
      · cases h
      · rename_i b hp
        split at h
        · rename_i d hw
          cases h
          have q := Quiet.ofPairs hp
          rw [Machine.emit_store] at q
          have q2 := Quiet.ofWrite hw
          refine w.settle (X := { x with steps := x.steps + 1, windows := wins, frames := { f with point := next } :: fs })
            (by
              rw [Strands.setStrand_strands, lifecycleWrite_strands hw, writePairs_strands hp,
                Machine.emit_strands, Strands.setCounts_strands]) rfl rfl w.live w.runs rfl (goes next) dropsNil
            (orgs next) (q2.acts.trans q.acts) fun value => ?_
          have hv : env.inputs.hostValues f.origin (m1.counts f.origin).hostCalls writes = true := value
          simp only [Inputs.hostValues, Bool.and_eq_true, List.all_eq_true] at hv
          refine (q.mono ?_).trans (q2.value (by simpa using hv.1))
          rintro v ne ⟨p, mem⟩
          rw [List.zip_map_left] at mem
          obtain ⟨⟨q', w'⟩, hq, eq⟩ := List.mem_map.mp mem
          cases eq
          exact ne (value_places (by simpa using hv.2 _ hq))
        · cases h
  | input dest next =>
    have hs := ReplaySteps.input_strands h
    simp only [applyControl] at h
    split at h
    · rename_i b hw
      cases h
      have q := Quiet.ofWrite hw
      refine w.settle hs rfl rfl w.live w.runs rfl (goes next) dropsNil (orgs next) q.acts fun value => ?_
      exact q.value (by simpa [Control.receivesValue] using value)
    · cases h
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      refine w.idle (by rw [Strands.setCounts_strands, Machine.emit_strands]) ?_
      show Still m1.store (Machine.emit _ _ _).store
      rw [Machine.emit_store]
      exact .refl

end Ready
end

/-! ## Every step of a strand -/

section
variable [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId} {x : Strand P} {e : List Effect}

/-- What a step of a strand whose record is `x` does. -/
def Steps (c : C) (env : Env) (m n : Machine P) (x : Strand P) : Prop :=
  ∃ X new gone B, Moved m n.strands n.store x X new gone B ∧
    (Sources c env m x → RowFeeds c m n.store x ∧ HostValue X)

/-- A step that keeps the frames and the owed drops. -/
theorem Steps.keep (inv : FrameStep.Inv m) (mem : x ∈ m.strands) (live : x.completed = false)
    {X : Strand P} (hs : n.strands = setL m.strands X) (id : X.id = x.id)
    (redirect : X.redirect = x.redirect) (live' : X.completed = false) (result : X.result = x.result)
    (hk : keys X = keys x) (hd : drops X.pending = drops x.pending)
    (mode : ∀ z, X.mode.joins z = x.mode.joins z)
    (org : (∀ g ∈ x.frames, g.act.1 = g.origin) → ∀ g ∈ X.frames, g.act.1 = g.origin)
    (acts : n.store.acts = m.store.acts)
    (refs : Sources c env m x → Still m.store n.store) (host : HostValue x → HostValue X) :
    Steps c env m n x :=
  ⟨X, [], [], [], Moved.set inv mem (by rw [hs, List.append_nil]) (by simp) (.same hk hd mode) live id
    redirect (fun h => by rw [live'] at h; cases h) org (fun v h => .inl (result ▸ h)) (by simp [acts]),
    fun src => ⟨fun r h found ne => ((refs src).refs r h found ne).imp_right False.elim, host src.host⟩⟩

theorem org_goto {x : Strand P} (p : P) (h : ∀ g ∈ x.frames, g.act.1 = g.origin) :
    ∀ g ∈ (x.goto p).frames, g.act.1 = g.origin := by
  unfold Strand.goto
  split
  · rename_i f rest eq
    intro g hg
    rcases List.mem_cons.mp hg with rfl | old
    · exact h f (by rw [eq]; exact List.mem_cons_self)
    · exact h g (by rw [eq]; exact List.mem_cons_of_mem _ old)
  · exact h

theorem goto_fields (x : Strand P) (p : P) : (x.goto p).redirect = x.redirect ∧
    (x.goto p).completed = x.completed ∧ (x.goto p).result = x.result ∧ (x.goto p).mode = x.mode := by
  unfold Strand.goto
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem drops_other {p : Pending} {ps : List Pending} (h : ∀ a, p ≠ .drop a) :
    drops (p :: ps) = drops ps := by
  cases p with
  | drop a => exact absurd rfl (h a)
  | _ => rfl

theorem pending_steps (inv : FrameStep.Inv m) (mem : x ∈ m.strands) (live : x.completed = false)
    {p : Pending} {ps : List Pending} (owes : x.pending = p :: ps)
    (h : pendingStep m { x with steps := x.steps + 1, pending := ps } p = .next n e) :
    Steps c env m n x := by
  have shape := ReplaySteps.pending_strands h
  cases p with
  | release q walk =>
    rcases shape with ⟨pend, noDrop, _, hs⟩ | ⟨_, no, _⟩
    · simp only [pendingStep] at h
      split at h
      · rename_i b pend' rel
        cases h
        have q := Quiet.ofRelease rel
        refine Steps.keep inv mem live hs rfl rfl live rfl rfl ?_ (fun _ => rfl) (fun h => h) q.acts
          (fun _ => q) (fun h => h)
        rw [owes, drops_other (by simp)]
        show drops (pend ++ ps) = _
        rw [drops_append, drops_none noDrop]
        rfl
      · cases h
    · cases no
  | endOfLife o r =>
    rcases shape with ⟨pend, noDrop, _, hs⟩ | ⟨_, no, _⟩
    · simp only [pendingStep] at h
      split at h
      · rename_i b pend' rel
        cases h
        have q := Quiet.ofLife rel
        refine Steps.keep inv mem live hs rfl rfl live rfl rfl ?_ (fun _ => rfl) (fun h => h) q.acts
          (fun src => q.mono fun v ne ⟨k, found⟩ => ?_) (fun h => h)
        · rw [owes, drops_other (by simp)]
          show drops (pend ++ ps) = _
          rw [drops_append, drops_none noDrop]
          rfl
        · obtain ⟨a, n', no⟩ := src.plain _ _ found ne
          cases k <;> cases no
      · cases h
    · cases no
  | drop act =>
    rcases shape with ⟨_, _, no, _⟩ | ⟨_, _, hs⟩
    · exact absurd rfl (no act)
    · simp only [pendingStep] at h
      split at h
      · cases h
      · cases h
        have acts : ∀ a, a ∈ ((m.emit x.id (activationEnd m act)).store.dropActivation act).acts ↔
            a ∈ m.store.acts ∧ a ≠ act := by
          intro a
          rw [FrameStep.mem_drop, Machine.emit_store]
        refine ⟨_, [], [act], [], Moved.set inv mem
          (X := { x with
            steps := x.steps + 1
            pending := ps
            completed := x.completed || (x.frames.isEmpty && ps.isEmpty) })
          (by rw [hs, List.append_nil]) (by simp)
          (.drop rfl (by rw [owes]; rfl) rfl) live rfl rfl ?_ (fun h => h) (fun v h => .inl h) ?_,
          fun src => ⟨fun r v found _ => .inl ?_, src.host⟩⟩
        · intro done
          have both : (x.completed || (x.frames.isEmpty && ps.isEmpty)) = true := done
          rw [live, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at both
          obtain ⟨hf, hp⟩ := both
          simp [owned, keys, hf, hp, drops]
        · intro a
          show a ∈ ((m.emit x.id (activationEnd m act)).store.dropActivation act).acts ↔ _
          rw [acts]
          simp
        · have found' : ((m.emit x.id (activationEnd m act)).store.dropActivation act).root? r = some v :=
            found
          rw [Machine.emit_store] at found'
          exact Store.root?_of_dropActivation found'

theorem joining_steps (inv : FrameStep.Inv m) (mem : x ∈ m.strands) (hend : m.ended = none)
    (look : m.strand? s = some x) (live : x.completed = false) (room : m.exhausted env = false)
    (hp : x.pending = []) {ids : List StrandId} {cells : List Cell} {next : P}
    (hm : x.mode = .joining ids cells next) (h : stepStrand c env m s = .next n e) :
    Steps c env m n x := by
  have hs := ReplaySteps.joining_strands hend look live room hp hm h
  simp only [stepStrand, hend, look, live, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  rename_i waited
  have complete : ∀ i ∈ ids, ∀ y, m.strand? i = some y → y.completed = true := by
    intro i hi y found
    have no := List.find?_eq_none.mp waited i hi
    simpa [found] using no
  split at h
  · rename_i m₃ h₃
    split at h
    · rename_i m₄ h₄
      cases h
      have q := Quiet.ofReduces h₃
      rw [Machine.emit_store] at q
      have q2 := Quiet.ofResults h₄
      have sto : ∀ ks (X : Strand P), (((m₄.emit s ks).dropActivations (ids.map fun i => (i, 0))).setStrand
          X).store = (ids.map fun i => ((i, 0) : ActId)).foldl Store.dropActivation m₄.store := by
        intro ks X
        show (ids.map fun i => ((i, 0) : ActId)).foldl Store.dropActivation (m₄.emit s ks).store = _
        rw [Machine.emit_store]
      have fields := goto_fields ({ x with steps := x.steps + 1, mode := .run } : Strand P) next
      refine ⟨_, [], ids.map fun i => (i, 0), [], Moved.set inv mem
        (X := ({ x with steps := x.steps + 1, mode := .run } : Strand P).goto next)
        (by rw [hs, List.append_nil]) (by simp)
        (.joined hp (keys_goto _ _) ?_ ?_ complete ?_) live (StepWalk.goto_id _ _) ?_ ?_
        (fun org => org_goto next org) ?_ ?_, fun src => ⟨fun r v found ne => .inl ?_, ?_⟩⟩
      · rw [StepWalk.goto_pending]
        exact hp
      · intro i
        rw [hm]
        exact List.contains_iff_mem
      · rw [fields.2.2.2]
      · rw [fields.1]
      · intro done
        rw [fields.2.1] at done
        exact absurd (live.symm.trans done) (by simp)
      · intro v hv
        rw [fields.2.2.1] at hv
        exact .inl hv
      · intro a
        rw [sto, drops_acts, q2.acts, q.acts]
        simp
      · rw [sto] at found
        have base := drops_root _ _ found
        rcases q2.refs r v base ne with old | ⟨i, _, y, hy, hr⟩
        · rcases q.refs r v old ne with was | no
          · exact was
          · exact no.elim
        · have same : m₃.strand? i = m.strand? i := by
            unfold Machine.strand?
            rw [Strands.reduceCells_strands _ _ _ _ h₃, Machine.emit_strands]
          rw [same] at hy
          exact absurd (value_places (src.result y (List.mem_of_find?_eq_some hy) v hr)) ne
      · intro k d w nx v h
        rw [fields.2.2.2] at h
        cases h
    · cases h
  · cases h

theorem resume_steps (inv : FrameStep.Inv m) (mem : x ∈ m.strands) (hend : m.ended = none)
    (look : m.strand? s = some x) (live : x.completed = false) (room : m.exhausted env = false)
    (hp : x.pending = []) {k : Nat} {dest : Place} {writes : List Place} {next : P}
    {produced : Option Held} (hm : x.mode = .host k dest writes next produced)
    (h : stepStrand c env m s = .next n e) : Steps c env m n x := by
  have hs := ReplaySteps.resume_strands hend look live room hp hm h
  simp only [stepStrand, hend, look, live, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i v
    split at h
    · rename_i b hw
      cases h
      have q := Quiet.ofWrite hw
      rw [Machine.emit_store] at q
      have fields := goto_fields ({ x with steps := x.steps + 1, mode := .run } : Strand P) next
      exact Steps.keep inv mem live hs (StepWalk.goto_id _ _) fields.1 (fields.2.1.trans live) fields.2.2.1
        (keys_goto _ _) (by rw [StepWalk.goto_pending]) (by rw [fields.2.2.2, hm]; exact fun _ => rfl)
        (fun org => org_goto next org) q.acts (fun src => q.value (src.host _ _ _ _ _ hm))
        (fun _ k d w nx v h => by rw [fields.2.2.2] at h; cases h)
    · cases h

theorem atomic_steps (inv : FrameStep.Inv m) (mem : x ∈ m.strands) (hend : m.ended = none)
    (look : m.strand? s = some x) (live : x.completed = false) (room : m.exhausted env = false)
    (hp : x.pending = []) {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : P}
    (hm : x.mode = .atomic o header seen next) (h : stepStrand c env m s = .next n e) :
    Steps c env m n x := by
  simp only [stepStrand, hend, look, live, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  simp only [atomicStep] at h
  split at h
  · split at h
    · rename_i w v _ _ _
      cases h
      exact Steps.keep inv mem live (X := { x with
          steps := x.steps + 1, mode := .atomic o header (seen ++ [(v, ((m.obj? w).map (·.claims)).getD 0)]) next })
        (by (simp only [Strands.setStrand_strands, Machine.emit_strands, hp, live]) <;> rfl) rfl rfl live rfl rfl rfl
        (by rw [hm]; exact fun _ => rfl) (fun h => h) (by show (Machine.emit _ _ _).store.acts = _; rw [Machine.emit_store])
        (fun _ => by show Still _ (Machine.emit _ _ _).store; rw [Machine.emit_store]; exact .refl)
        (fun _ k d w nx v h => by cases h)
    · cases h
  · split at h
    · cases h
    · split at h
      · rename_i name _
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i f _ _
            cases h
            let running : Strand P := { x with
              steps := x.steps + 1, mode := .run, holding := header.held o, readOnly := true
              waitStates := none, waitTurn := none
              attempt := some {
                target := o, header, entry := next, frames := x.frames
                receiver := f.act, name, origin := f.origin, base := m.counts f.origin } }
            have fields := goto_fields running next
            exact Steps.keep inv mem live (X := running.goto next)
              (by (simp only [Strands.setStrand_strands, hp, live]) <;> rfl)
              (StepWalk.goto_id _ _) fields.1 (fields.2.1.trans live) fields.2.2.1
              (keys_goto _ _) (by rw [StepWalk.goto_pending])
              (by rw [fields.2.2.2, hm]; exact fun _ => rfl) (fun org => org_goto next org)
              rfl (fun _ => .refl) (fun _ k d w nx v h => by rw [fields.2.2.2] at h; cases h)
      · split at h
        · cases h
        · cases h
          have fields := goto_fields ({ x with
            steps := x.steps + 1, mode := .run, holding := header.held o, readOnly := header.readOnly } : Strand P) next
          exact Steps.keep inv mem live (X := ({ x with
              steps := x.steps + 1, mode := .run, holding := header.held o, readOnly := header.readOnly } : Strand P).goto next)
            (by (simp only [Strands.setStrand_strands, Machine.emit_strands, hp, live]) <;> rfl) (StepWalk.goto_id _ _) fields.1
            (fields.2.1.trans live) fields.2.2.1 (keys_goto _ _) (by rw [StepWalk.goto_pending])
            (by rw [fields.2.2.2, hm]; exact fun _ => rfl) (fun org => org_goto next org)
            (by show (Machine.emit _ _ _).store.acts = _; rw [Machine.emit_store])
            (fun _ => by show Still _ (Machine.emit _ _ _).store; rw [Machine.emit_store]; exact .refl)
            (fun _ k d w nx v h => by rw [fields.2.2.2] at h; cases h)
        · split at h
          · cases h
            exact Steps.keep inv mem live (X := { x with steps := x.steps + 1, mode := .atomic o header [] next })
              (by (simp only [Strands.setStrand_strands, hp, live]) <;> rfl) rfl rfl live rfl rfl rfl (by rw [hm]; exact fun _ => rfl) (fun h => h)
              rfl (fun _ => .refl)
              (fun _ k d w nx v h => by cases h)
          · cases h

/-- What a value a control passes on names, traced to the frame before the
row. -/
theorem named_of_sources {f : Frame P} {evs : List RowEvent} {ctl : Control P} {v : Held}
    (src : ∀ p ∈ v.sources m.store (ctl.argumentReads m f evs),
      LocalTo [m.store] f.act x.redirect p) : Named m x f.act v := by
  unfold Held.sources at src
  cases hx : (ctl.argumentReads m f evs).find?
      (forwardsRead m.store (ctl.argumentReads m f evs) v) with
  | none =>
    rw [hx] at src
    exact .inl src
  | some a =>
    rw [hx] at src
    have read := List.find?_some hx
    unfold forwardsRead at read
    simp only [Bool.and_eq_true] at read
    obtain ⟨⟨⟨_, bound⟩, _⟩, eq⟩ := read
    cases hr : a.place.root with
    | binding b n => exact .inr ⟨a.place, b, n, src _ List.mem_cons_self, hr, beq_iff_eq.mp eq⟩
    | _ => rw [hr] at bound; cases bound

/-- A strand's step, whatever its kind. -/
theorem steps (inv : FrameStep.Inv m) (nd : (m.strands.map (·.id)).Nodup)
    (org : ∀ y ∈ m.strands, ∀ g ∈ y.frames, g.act.1 = g.origin) (step : stepBy c env m s = some n) :
    ∃ x, m.strand? s = some x ∧ Steps c env m n x := by
  obtain ⟨n', e, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw]
  obtain ⟨hend, ⟨x, look, live⟩, room⟩ := stepStrand_next_shape raw
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some look
  refine ⟨x, look, ?_⟩
  suffices done : Steps c env m n' x from done
  cases hp : x.pending with
  | cons p ps =>
    rw [stepStrand_pending hend look live room hp] at raw
    exact pending_steps inv mem live hp raw
  | nil =>
    cases hm : x.mode with
    | joining ids cells next => exact joining_steps inv mem hend look live room hp hm raw
    | host k dest writes next produced => exact resume_steps inv mem hend look live room hp hm raw
    | atomic o header seen next => exact atomic_steps inv mem hend look live room hp hm raw
    | run =>
      cases frames : x.frames with
      | nil =>
        rw [stepStrand_row hend look live room hp hm] at raw
        simp [rowStep, frames] at raw
      | cons f fs =>
        obtain ⟨t, evs, ctl, run, control⟩ := ReplaySteps.rowRaw raw look hp hm frames
        have rowActs := (FrameStep.execRow_frame _ _ _ _ _ _ run inv.bound).2.1
        have ready : Ready m (m.afterStampedRow x.id t evs (rowStamp c m t x f fs ctl)) x f fs :=
          { inv, nd, mem, live, pending := hp, mode := hm, frames
            org := org x mem f (by rw [frames]; exact List.mem_cons_self)
            strands := ReplaySteps.stamped_strands _ _ _ _ _
            counts := ReplaySteps.stamped_counts _ _ _ _ _
            acts := by rw [ReplaySteps.stamped_store]; exact rowActs }
        obtain ⟨X, new, gone, B, moved, host, refs⟩ := ready.control control
        refine ⟨X, new, gone, B, moved, fun src => ⟨fun r h found ne => ?_, host⟩⟩
        obtain ⟨value, valid, _, _, localAt⟩ := src.row f fs t evs ctl frames hm hp run
        rw [Ready.redirected] at localAt
        have value' : ctl.receivesValue env
            (m.afterStampedRow x.id t evs (rowStamp c m t x f fs ctl)) f.origin = true := by
          cases ctl <;> simp only [Control.receivesValue, ReplaySteps.stamped_counts] at value ⊢ <;>
            exact value
        rcases refs value' r h found ne with old | ⟨b, n'', er, new', hv⟩
        · rw [ReplaySteps.stamped_store] at old
          rcases (row_refs valid run).2 r h old ne with was | ⟨b'', n'', er, home, places⟩
          · exact .inl was
          · refine .inr ⟨f.act, f.children, fs.map key, b'', n'', ready.keyed, hp, er, home.imp id .inr, .inl ?_,
              f, fs, t, evs, ctl, frames, hm, run, .inl (er ▸ old)⟩
            exact fun p hq => localAt p (by simp [places p hq])
        · refine .inr ⟨f.act, f.children, fs.map key, b, n'', ready.keyed, hp, er, .inr (.inl new'), ?_,
            f, fs, t, evs, ctl, frames, hm, run, .inr ⟨new', hv⟩⟩
          exact named_of_sources fun q hq =>
            localAt q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, binds_passes hv, hq⟩))

end

/-! ## What every machine keeps -/

/-- Each activation the strands' own steps end exists, and one strand's steps
end it; each context a frame started, or a strand joins, has a record. -/
structure Struct (m : Machine P) : Prop where
  inv : FrameStep.Inv m
  nd : (m.strands.map (·.id)).Nodup
  org : ∀ y ∈ m.strands, ∀ g ∈ y.frames, g.act.1 = g.origin
  /-- An origin is one strand's: the one whose id it is, or the one whose
  frame or owed drop is of it. -/
  apart : ∀ p ∈ m.strands, ∀ q ∈ m.strands, ∀ a ∈ owned p,
    (∀ b ∈ owned q, a.1 = b.1 → p.id = q.id) ∧ (a.1 = q.id → p.id = q.id)
  once : ∀ p ∈ m.strands, (owned p).Nodup
  alive : ∀ p ∈ m.strands, ∀ a ∈ owned p, a ∈ m.store.acts
  done : ∀ p ∈ m.strands, p.completed = true → owned p = []
  kids : ∀ p ∈ m.strands, ∀ i, (p.mode.joins i = true ∨ ∃ e ∈ keys p, i ∈ e.2) →
    ∃ y ∈ m.strands, y.id = i

theorem struct_start [Code C P] (c : C) : Struct (Machine.start c : Machine P) := by
  have one : ∀ y ∈ (Machine.start c : Machine P).strands,
      y = { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart c).act, origin := [] }] } :=
    fun y hy => List.mem_singleton.mp hy
  refine ⟨FrameStep.inv_start c, by simp [Machine.start, Machine.startAt], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy g hg
    rw [one y hy] at hg
    cases List.mem_singleton.mp hg
    rfl
  · intro p hp q hq a _
    have e : p.id = q.id := by rw [one p hp, one q hq]
    exact ⟨fun _ _ _ => e, fun _ => e⟩
  · intro p hp
    rw [one p hp]
    simp [owned, keys, key, drops]
  · intro p hp a ha
    rw [one p hp] at ha
    have e : a = (Code.entryStart c).act := by simpa [owned, keys, key, drops] using ha
    rw [e]
    exact EntryStart.act_mem _
  · intro p hp done
    rw [one p hp] at done
    cases done
  · intro p hp i h
    rw [one p hp] at h
    simp [Mode.joins, keys, key] at h

namespace Turn

variable {m : Machine P} {x X : Strand P} {new gone : List ActId} {B : List (Strand P)}

theorem owned_new (turn : Turn m x X new gone B) :
    ∀ a ∈ owned X, a ∈ owned x ∨ (a ∈ new ∧ B = [] ∧ ∃ b ∈ owned x, Fresh m b a) := by
  intro a ha
  cases turn with
  | same hk hd _ => exact .inl (by simpa [owned, hk, hd] using ha)
  | drop hk hd _ =>
    rw [owned, hk] at ha
    rw [owned, hd]
    rcases List.mem_append.mp ha with h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  | @push b ks A N _ hp hk hK _ _ fresh hP _ =>
    rw [owned, hK, hP] at ha
    simp only [List.map_append, List.map_cons, drops, List.filterMap_nil, List.append_nil,
      List.mem_append] at ha
    have top : b ∈ owned x := by simp [owned, hk]
    rcases ha with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨h, rfl, b, top, fresh e he⟩
    · exact .inl (by rw [owned, hk]; exact List.mem_append_left _ h)
  | pop _ _ hk hK _ hP _ =>
    rw [owned, hK, hP] at ha
    refine .inl ?_
    rw [owned, hk]
    simp only [drops, List.filterMap_nil, List.append_nil] at ha
    exact List.mem_append_left _ (List.mem_cons_of_mem _ ha)
  | discard _ _ hk hK hd _ =>
    rw [owned, hK, hd] at ha
    refine .inl ?_
    rw [owned, hk]
    exact List.mem_append_left _ (by simpa using ha)
  | @tail b b' A _ _ hk hK org no hd _ =>
    rw [owned, hK, hd] at ha
    have top : b ∈ owned x := by simp [owned, hk]
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, List.mem_nil_iff,
      or_false] at ha
    rcases ha with rfl | h | rfl
    · exact .inr ⟨List.mem_cons_self, rfl, b, top, no, .inl org⟩
    · exact .inl (by rw [owned, hk]; exact List.mem_append_left _ (List.mem_cons_of_mem _ h))
    · exact .inl top
  | link _ hp hk hK hP _ _ _ _ =>
    rw [owned, hK, hP] at ha
    exact .inl (by rw [owned, hk, hp]; exact ha)
  | joined hp hk hP _ _ _ =>
    rw [owned, hk, hP] at ha
    exact .inl (by rw [owned, hp]; exact ha)

theorem once (turn : Turn m x X new gone B) (nd : (owned x).Nodup)
    (al : ∀ a ∈ owned x, Allocated m a) : (owned X).Nodup := by
  cases turn with
  | same hk hd _ => simpa [owned, hk, hd] using nd
  | drop hk hd _ =>
    rw [owned, hd] at nd
    rw [owned, hk]
    exact nd.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
  | push _ hp hk hK _ once fresh hP _ =>
    rw [owned, hk, hp] at nd
    rw [owned, hk, hp] at al
    rw [owned, hK, hP]
    simp only [List.map_append, drops, List.filterMap_nil, List.append_nil] at nd al ⊢
    refine List.nodup_append.mpr ⟨once, nd, ?_⟩
    rintro a ha b hb rfl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (fresh e he).1 (al _ hb)
  | pop _ _ hk hK _ hP _ =>
    rw [owned, hk] at nd
    rw [owned, hK, hP]
    simp only [drops, List.filterMap_nil, List.append_nil]
    simp only [List.map_cons, List.cons_append, List.nodup_cons] at nd
    exact (List.nodup_append.mp nd.2).1
  | discard _ _ hk hK hd _ =>
    rw [owned, hK, hd]
    simp
  | tail _ hp hk hK _ no hd _ =>
    rw [owned, hk, hp] at nd al
    rw [owned, hK, hd]
    simp only [drops, List.filterMap_nil, List.append_nil, List.map_cons, List.nodup_cons] at nd al ⊢
    rw [List.cons_append, List.nodup_cons]
    constructor
    · intro mem
      rcases List.mem_append.mp mem with h | h
      · exact no (al _ (List.mem_cons_of_mem _ h))
      · cases List.mem_singleton.mp h
        exact no (al _ List.mem_cons_self)
    · refine List.nodup_append.mpr ⟨nd.2, by simp, ?_⟩
      rintro a ha b hb rfl
      cases List.mem_singleton.mp hb
      exact nd.1 ha
  | link _ hp hk hK hP _ _ _ _ =>
    rw [owned, hk, hp] at nd
    rw [owned, hK, hP]
    exact nd
  | joined hp hk hP _ _ _ =>
    rw [owned, hp] at nd
    rw [owned, hk, hP]
    exact nd

/-- An activation the step ends is one the strand's own steps end, no longer
named after it, or the first of a strand that has completed. -/
theorem gone_owned (turn : Turn m x X new gone B) (nd : (owned x).Nodup) :
    ∀ a ∈ gone, (a ∈ owned x ∧ a ∉ owned X) ∨
      ∃ i, a = (i, 0) ∧ x.mode.joins i = true ∧ ∀ y, m.strand? i = some y → y.completed = true := by
  intro a ha
  cases turn with
  | same | push | discard | tail | link => cases ha
  | drop hk hd _ =>
    cases List.mem_singleton.mp ha
    rw [owned, hd] at nd
    refine .inl ⟨by rw [owned, hd]; exact List.mem_append_right _ List.mem_cons_self, ?_⟩
    rw [owned, hk]
    intro mem
    obtain ⟨_, two, cross⟩ := List.nodup_append.mp nd
    rcases List.mem_append.mp mem with h | h
    · exact cross _ h _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp two).1 h
  | pop _ hp hk hK hg hP _ =>
    rcases hg with rfl | ⟨_, rfl⟩
    · cases List.mem_singleton.mp ha
      rw [owned, hk, hp] at nd
      refine .inl ⟨by simp [owned, hk], ?_⟩
      rw [owned, hK, hP]
      simp only [drops, List.filterMap_nil, List.append_nil, List.map_cons, List.nodup_cons] at nd ⊢
      exact nd.1
    · cases ha
  | joined _ _ _ ids complete _ =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact .inr ⟨i, rfl, (ids i).mpr hi, complete i hi⟩

theorem kids (turn : Turn m x X new gone B) {i : StrandId}
    (h : X.mode.joins i = true ∨ ∃ e ∈ keys X, i ∈ e.2) :
    (x.mode.joins i = true ∨ ∃ e ∈ keys x, i ∈ e.2) ∨ i ∈ B.map (·.id) := by
  cases turn with
  | same hk _ hm => exact .inl (by simpa [hk, hm] using h)
  | drop hk _ hm => exact .inl (by simpa [hk, hm] using h)
  | joined _ hk _ _ _ hm =>
    rcases h with j | below
    · rw [hm] at j
      cases j
    · exact .inl (.inr (hk ▸ below))
  | push run _ hk hK bare _ _ _ hm =>
    rcases h with j | ⟨e, he, hi⟩
    · rw [hm] at j
      cases j
    · rw [hK] at he
      rcases List.mem_append.mp he with new | old
      · rw [bare e new] at hi
        cases hi
      · exact .inl (.inr ⟨e, hk ▸ old, hi⟩)
  | pop run _ hk hK _ _ hm =>
    rcases h with j | ⟨e, he, hi⟩
    · rw [hm] at j
      cases j
    · exact .inl (.inr ⟨e, by rw [hk]; exact List.mem_cons_of_mem _ (hK ▸ he), hi⟩)
  | discard run _ hk hK _ hm =>
    rcases h with j | ⟨e, he, hi⟩
    · rw [hm] at j
      cases j
    · rw [hK] at he
      cases he
  | tail run _ hk hK _ _ _ hm =>
    rcases h with j | ⟨e, he, hi⟩
    · rw [hm] at j
      cases j
    · rw [hK] at he
      rcases List.mem_cons.mp he with rfl | old
      · cases hi
      · exact .inl (.inr ⟨e, by rw [hk]; exact List.mem_cons_of_mem _ old, hi⟩)
  | link run _ hk hK _ _ from' _ _ =>
    have back : ∀ e ∈ keys x, i ∈ e.2 → (x.mode.joins i = true ∨ ∃ e ∈ keys x, i ∈ e.2) :=
      fun e he hi => .inr ⟨e, he, hi⟩
    rcases h with j | ⟨e, he, hi⟩
    · rcases from' i (.inr j) with old | new
      · exact .inl (back _ (by rw [hk]; exact List.mem_cons_self) old)
      · exact .inr new
    · rw [hK] at he
      rcases List.mem_cons.mp he with rfl | old
      · rcases from' i (.inl hi) with was | new
        · exact .inl (back _ (by rw [hk]; exact List.mem_cons_self) was)
        · exact .inr new
      · exact .inl (back e (by rw [hk]; exact List.mem_cons_of_mem _ old) hi)

end Turn

namespace Struct

variable {m : Machine P} {x X : Strand P} {L : List (Strand P)} {t : Store} {new gone : List ActId}
  {B : List (Strand P)}

theorem allocated (w : Struct m) {p : Strand P} (hp : p ∈ m.strands) {a : ActId} (ha : a ∈ owned p) :
    Allocated m a :=
  w.inv.acts a (w.alive p hp a ha)

theorem moved_born (h : Moved m L t x X new gone B) : ∀ z ∈ B, Born m x.redirect z := by
  intro z hz
  cases h.turn with
  | link _ _ _ _ _ _ _ _ born => exact born z hz
  | _ => cases hz

theorem born_owned {r : List (CellPlaces × Place)} {z : Strand P} (b : Born m r z) :
    owned z = [(z.id, 0)] := by
  simp [owned, b.keys, b.pending, drops]

/-- An activation the step ends is no strand's after it. -/
theorem ended (w : Struct m) (hx : x ∈ m.strands) (h : Moved m L t x X new gone B) {p : Strand P}
    (old : p = X ∨ (p ∈ m.strands ∧ p.id ≠ x.id)) {a : ActId} (ha : a ∈ owned p)
    (was : p = X → a ∈ owned x) : a ∉ gone := by
  intro mem
  obtain ⟨q, hq, same, own⟩ : ∃ q ∈ m.strands, q.id = p.id ∧ a ∈ owned q := by
    rcases old with rfl | ⟨hm, _⟩
    · exact ⟨x, hx, h.id.symm, was rfl⟩
    · exact ⟨p, hm, rfl, ha⟩
  rcases h.turn.gone_owned (w.once x hx) a mem with ⟨inX, notX⟩ | ⟨i, rfl, joins, complete⟩
  · rcases old with rfl | ⟨hm, ne⟩
    · exact notX ha
    · exact ne ((w.apart p hm x hx a ha).1 a inX rfl)
  · obtain ⟨y, hy, rfl⟩ := w.kids x hx i (.inl joins)
    have e : q = y := found_unique w.nd hq hy ((w.apart q hq y hy _ own).2 rfl)
    subst e
    rw [w.done q hy (complete q (strand?_of_nodup w.nd hy))] at own
    cases own

/-- A step of a strand keeps the structure. -/
theorem step (w : Struct m) (hx : x ∈ m.strands) {n : Machine P} (inv : FrameStep.Inv n)
    (nd : (n.strands.map (·.id)).Nodup) (h : Moved m n.strands n.store x X new gone B) : Struct n := by
  have born := moved_born h
  have res : ∀ p ∈ m.strands, ∀ a ∈ owned p, Reserved m a.1 := fun p hp a ha => (w.allocated hp ha).2
  -- Where a strand's owned activation is from.
  have from' : ∀ p ∈ n.strands, ∀ a ∈ owned p,
      (∃ q ∈ m.strands, q.id = p.id ∧ ∃ b ∈ owned q, b.1 = a.1) ∨
        (¬ Reserved m a.1 ∧ ((p = X ∧ B = []) ∨ (p ∈ B ∧ a.1 = p.id))) := by
    intro p hp a ha
    rcases h.strands p hp with rfl | ⟨old, _⟩ | new'
    · rcases h.turn.owned_new a ha with old | ⟨_, none', b, hb, _, same | fresh⟩
      · exact .inl ⟨x, hx, h.id.symm, a, old, rfl⟩
      · exact .inl ⟨x, hx, h.id.symm, b, hb, same.symm⟩
      · exact .inr ⟨fresh, .inl ⟨rfl, none'⟩⟩
    · exact .inl ⟨p, old, rfl, a, ha, rfl⟩
    · rw [born_owned (born p new')] at ha
      cases List.mem_singleton.mp ha
      exact .inr ⟨(born p new').fresh, .inr ⟨new', rfl⟩⟩
  have ids : ∀ q ∈ n.strands, (∃ q' ∈ m.strands, q'.id = q.id) ∨ (q ∈ B ∧ ¬ Reserved m q.id) := by
    intro q hq
    rcases h.strands q hq with rfl | ⟨old, _⟩ | new'
    · exact .inl ⟨x, hx, h.id.symm⟩
    · exact .inl ⟨q, old, rfl⟩
    · exact .inr ⟨new', (born q new').fresh⟩
  have grow : ∀ y ∈ m.strands, ∃ y' ∈ n.strands, y'.id = y.id := by
    intro y hy
    by_cases e : y.id = x.id
    · exact ⟨X, h.has, h.id.trans e.symm⟩
    · exact ⟨y, h.rest y hy e, rfl⟩
  refine ⟨inv, nd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases h.strands y hy with rfl | ⟨old, _⟩ | new'
    · exact h.org (w.org x hx)
    · exact w.org y old
    · exact (born y new').org
  · intro p hp q hq a ha
    constructor
    · intro b hb same
      rcases from' p hp a ha with ⟨p', hp', ep, a', ha', ea⟩ | ⟨fresh, cls⟩
      · rcases from' q hq b hb with ⟨q', hq', eq, b', hb', eb⟩ | ⟨fresh', _⟩
        · rw [← ep, ← eq]
          exact (w.apart p' hp' q' hq' a' ha').1 b' hb' (ea.trans (same.trans eb.symm))
        · exact absurd (by rw [← same, ← ea]; exact res p' hp' a' ha') fresh'
      · rcases from' q hq b hb with ⟨q', hq', eq, b', hb', eb⟩ | ⟨_, cls'⟩
        · exact absurd (by rw [same, ← eb]; exact res q' hq' b' hb') fresh
        · rcases cls with ⟨rfl, none'⟩ | ⟨hB, e⟩
          · rcases cls' with ⟨rfl, _⟩ | ⟨hB', _⟩
            · rfl
            · rw [none'] at hB'
              cases hB'
          · rcases cls' with ⟨rfl, none'⟩ | ⟨_, e'⟩
            · rw [none'] at hB
              cases hB
            · exact e.symm.trans (same.trans e')
    · intro same
      rcases from' p hp a ha with ⟨p', hp', ep, a', ha', ea⟩ | ⟨fresh, cls⟩
      · rcases ids q hq with ⟨q', hq', eq⟩ | ⟨_, fresh'⟩
        · rw [← ep, ← eq]
          exact (w.apart p' hp' q' hq' a' ha').2 (ea.trans (same.trans eq.symm))
        · exact absurd (by rw [← same, ← ea]; exact res p' hp' a' ha') fresh'
      · rcases ids q hq with ⟨q', hq', eq⟩ | ⟨hB', _⟩
        · exact absurd (by rw [same, ← eq]; exact w.inv.ids q' hq') fresh
        · rcases cls with ⟨rfl, none'⟩ | ⟨_, e⟩
          · rw [none'] at hB'
            cases hB'
          · exact e.symm.trans same
  · intro p hp
    rcases h.strands p hp with rfl | ⟨old, _⟩ | new'
    · exact h.turn.once (w.once x hx) fun a ha => w.allocated hx ha
    · exact w.once p old
    · rw [born_owned (born p new')]
      simp
  · intro p hp a ha
    rw [h.acts]
    rcases h.strands p hp with rfl | ⟨old, ne⟩ | new'
    · rcases h.turn.owned_new a ha with old | ⟨mem, _⟩
      · exact .inr (.inr ⟨w.alive x hx a old, ended w hx h (.inl rfl) ha fun _ => old⟩)
      · exact .inl mem
    · refine .inr (.inr ⟨w.alive p old a ha, ended w hx h (.inr ⟨old, ne⟩) ha fun e => ?_⟩)
      exact absurd (e ▸ h.id) ne
    · rw [born_owned (born p new')] at ha
      exact .inr (.inl (List.mem_map.mpr ⟨p, new', (List.mem_singleton.mp ha).symm⟩))
  · intro p hp done
    rcases h.strands p hp with rfl | ⟨old, _⟩ | new'
    · exact h.done done
    · exact w.done p old done
    · rw [(born p new').live] at done
      cases done
  · intro p hp i kid
    rcases h.strands p hp with rfl | ⟨old, _⟩ | new'
    · rcases h.turn.kids kid with was | fresh
      · obtain ⟨y, hy, e⟩ := w.kids x hx i was
        obtain ⟨y', hy', e'⟩ := grow y hy
        exact ⟨y', hy', e'.trans e⟩
      · obtain ⟨z, hz, e⟩ := List.mem_map.mp fresh
        exact ⟨z, h.started z hz, e⟩
    · obtain ⟨y, hy, e⟩ := w.kids p old i kid
      obtain ⟨y', hy', e'⟩ := grow y hy
      exact ⟨y', hy', e'.trans e⟩
    · rw [(born p new').mode, (born p new').keys] at kid
      rcases kid with j | ⟨e, he, hi⟩
      · cases j
      · cases List.mem_singleton.mp he
        cases hi

end Struct

/-! ## The steps of any source -/

section
variable [Code C P] {c : C} {env : Env} {m n : Machine P}

/-- What the machine a step is taken from gives of the values the step of a
source writes. -/
def Given (c : C) (env : Env) (m : Machine P) (x : Strand P) : StepSource → Prop
  | .strand _ => Sources c env m x
  | .host _ => ∀ k d w nx, x.mode = .host k d w nx none → env.inputs.hostValues x.origin k w = true
  | .terminate => True

/-- A step of any source: the host's termination changes no strand and no
store, and any other concerns one strand. -/
theorem takenWithRows (inv : FrameStep.Inv m) (nd : (m.strands.map (·.id)).Nodup)
    (org : ∀ y ∈ m.strands, ∀ g ∈ y.frames, g.act.1 = g.origin) {src : StepSource}
    (step : stepAt c env m src = some n) :
    (n.strands = m.strands ∧ n.store = m.store) ∨
      ∃ x X new gone B, m.strand? src.concerns = some x ∧ Moved m n.strands n.store x X new gone B ∧
        (Given c env m x src → RowFeeds c m n.store x ∧ HostValue X) := by
  cases src with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨x, look, X, new, gone, B, moved, more⟩ := steps inv nd org step
    exact .inr ⟨x, X, new, gone, B, look, moved, more⟩
  | terminate =>
    simp only [stepAt] at step
    split at step
    · unfold terminateStep at step
      split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      exact .inl ⟨rfl, rfl⟩
    · cases step
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i x look
    split at step <;> try contradiction
    rename_i k dest writes next mode
    split at step <;> try contradiction
    rename_i allowed
    have live : x.completed = false := by
      simp only [Bool.and_eq_true] at allowed
      simpa using allowed.1
    dsimp only at step
    split at step <;> try contradiction
    rename_i b made
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok u =>
      change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
      cases made
      cases step
      have mem : x ∈ m.strands := List.mem_of_find?_eq_some look
      have q := Quiet.ofPairs hpairs
      rw [Machine.emit_store] at q
      refine .inr ⟨x, _, [], [], [], look, Moved.set inv mem
        (X := { x with mode := .host k dest writes next (some (env.inputs.hostOutcome x.origin k)) })
        ?_ (by simp) (.same rfl rfl (by rw [mode]; exact fun _ => rfl)) live rfl rfl
        (fun h => absurd (live.symm.trans h) (by simp)) (fun h => h) (fun v h => .inl h) ?_,
        fun given => ⟨fun r h found ne => ?_, ?_⟩⟩
      · show setL u.strands _ = _
        rw [writePairs_strands hpairs, Machine.emit_strands, List.append_nil]
      · intro a
        show a ∈ u.store.acts ↔ _
        rw [q.acts]
        simp
      · have hv := given k dest writes next mode
        simp only [Inputs.hostValues, Bool.and_eq_true, List.all_eq_true] at hv
        have found' : u.store.root? r = some h := found
        rcases q.refs r h found' ne with old | ⟨p, hp⟩
        · exact .inl old
        · rw [List.zip_map_left] at hp
          obtain ⟨⟨q', w'⟩, hq, eq⟩ := List.mem_map.mp hp
          cases eq
          exact absurd (value_places (by simpa using hv.2 _ hq)) ne
      · intro k' d w nx v h
        have hv := given k dest writes next mode
        simp only [Inputs.hostValues, Bool.and_eq_true] at hv
        cases h
        simpa using hv.1

theorem taken (inv : FrameStep.Inv m) (nd : (m.strands.map (·.id)).Nodup)
    (org : ∀ y ∈ m.strands, ∀ g ∈ y.frames, g.act.1 = g.origin) {src : StepSource}
    (step : stepAt c env m src = some n) :
    (n.strands = m.strands ∧ n.store = m.store) ∨
      ∃ x X new gone B, m.strand? src.concerns = some x ∧ Moved m n.strands n.store x X new gone B ∧
        (Given c env m x src → Feeds m n.store x ∧ HostValue X) := by
  rcases takenWithRows inv nd org step with same | ⟨x, X, new, gone, B, look, moved, more⟩
  · exact .inl same
  · exact .inr ⟨x, X, new, gone, B, look, moved, fun h => ⟨(more h).1.feeds, (more h).2⟩⟩

/-- Every machine an execution reaches has the structure. -/
theorem struct_reaches (reach : Reaches c env (Machine.start c) m) : Struct m := by
  suffices ∀ {a b : Machine P}, Reaches c env (Machine.start c) a → Struct a → Reaches c env a b →
      Struct b from this (.refl _) (struct_start c) reach
  intro a b ra sa path
  induction path with
  | refl => exact sa
  | step a a' b src step _ ih =>
    have ra' := ra.tail step
    refine ih ra' ?_
    have inv := (FrameStep.stepAt_rel sa.inv step).now
    have nd := strandIds_nodup ra'
    rcases taken sa.inv sa.nd sa.org step with ⟨hs, ht⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
    · exact { inv, nd
              org := by rw [hs]; exact sa.org
              apart := by rw [hs]; exact sa.apart
              once := by rw [hs]; exact sa.once
              alive := by rw [hs, ht]; exact sa.alive
              done := by rw [hs]; exact sa.done
              kids := by rw [hs]; exact sa.kids }
    · exact sa.step (List.mem_of_find?_eq_some look) inv nd moved

end

/-! ## The storage of the entry's caller

What the entry's caller lends lies in an activation that no frame runs, so it
is there at every machine. -/

/-- The entry's caller lends storage, and `d` is its activation. -/
def Lends [Code C P] (c : C) (d : ActId) : Prop :=
  d = ([], 0) ∧ (Code.entryStart c).caller ≠ []

theorem Lends.act_ne [Code C P] {c : C} {d : ActId} (h : Lends c d) : (Code.entryStart c).act ≠ d := by
  obtain ⟨rfl, some'⟩ := h
  unfold EntryStart.act
  cases e : (Code.entryStart c).caller with
  | nil => exact absurd e some'
  | cons => simp

section
variable [Code C P] {c : C} {env : Env} {m : Machine P}

/-- No strand starts or joins the root context. -/
theorem kids_named (reach : Reaches c env (Machine.start c) m) : ∀ p ∈ m.strands, ∀ i,
    (p.mode.joins i = true ∨ ∃ e ∈ keys p, i ∈ e.2) → i ≠ [] := by
  refine reaches_invariant (fun x => ∀ p ∈ x.strands, ∀ i,
    (p.mode.joins i = true ∨ ∃ e ∈ keys p, i ∈ e.2) → i ≠ []) ?_ ?_ reach
  · intro p hp i h
    have hp : p ∈ [({ id := [], frames := [{ point := Code.entry c, act := (Code.entryStart c).act, origin := [] }] } :
      Strand P)] := hp
    rw [List.mem_singleton.mp hp] at h
    simp [Mode.joins, keys, key] at h
  · intro a b src before ih step p hp i h
    have w := struct_reaches before
    rcases taken w.inv w.nd w.org step with ⟨hs, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
    · rw [hs] at hp
      exact ih p hp i h
    · have born := Struct.moved_born moved
      rcases moved.strands p hp with rfl | ⟨old, _⟩ | hB
      · rcases moved.turn.kids h with was | new'
        · exact ih x (List.mem_of_find?_eq_some look) i was
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp new'
          intro none'
          refine (born z hz).fresh ?_
          rw [none']
          exact FrameStep.reservedNil a
      · exact ih p old i h
      · rcases h with j | ⟨e, he, hi⟩
        · rw [(born p hB).mode] at j
          cases j
        · rw [(born p hB).keys] at he
          cases List.mem_singleton.mp he
          cases hi

/-- The activation of the entry's caller exists at every machine, and no
strand's steps end it. -/
theorem lends_reaches (reach : Reaches c env (Machine.start c) m) {d : ActId} (lent : Lends c d) :
    Allocated m d ∧ d ∈ m.store.acts ∧ ∀ y ∈ m.strands, d ∉ owned y := by
  refine reaches_invariant (fun x => Allocated x d ∧ d ∈ x.store.acts ∧ ∀ y ∈ x.strands, d ∉ owned y)
    ?_ ?_ reach
  · have alive : d ∈ (Machine.start c : Machine P).store.acts := by
      obtain ⟨rfl, _⟩ := lent
      show (([], 0) : ActId) ∈ (Code.entryStart c).acts
      unfold EntryStart.acts
      cases (Code.entryStart c).caller.isEmpty <;> simp
    refine ⟨(FrameStep.inv_start c).acts d alive, alive, fun y hy own => ?_⟩
    have hy : y ∈ [({ id := [], frames := [{ point := Code.entry c, act := (Code.entryStart c).act, origin := [] }] } :
      Strand P)] := hy
    rw [List.mem_singleton.mp hy] at own
    have e : d = (Code.entryStart c).act := by simpa [owned, keys, key, drops] using own
    exact lent.act_ne e.symm
  · rintro a b src before ⟨al, alive, none'⟩ step
    have w := struct_reaches before
    have rel := FrameStep.stepAt_rel w.inv step
    rcases taken w.inv w.nd w.org step with ⟨hs, ht⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
    · have kept : d ∈ b.store.acts := by rw [ht]; exact alive
      exact ⟨rel.now.acts d kept, kept, by rw [hs]; exact none'⟩
    · have mem : x ∈ a.strands := List.mem_of_find?_eq_some look
      suffices d ∈ b.store.acts ∧ (∀ y ∈ b.strands, d ∉ owned y) from
        ⟨rel.now.acts d this.1, this⟩
      refine ⟨(moved.acts d).mpr (.inr (.inr ⟨alive, fun ends => ?_⟩)), fun y hy own => ?_⟩
      · rcases moved.turn.gone_owned (w.once x mem) d ends with ⟨own, _⟩ | ⟨i, e, joins, _⟩
        · exact none' x mem own
        · refine kids_named before x mem i (.inl joins) ?_
          exact (congrArg Prod.fst e).symm.trans (congrArg Prod.fst lent.1)
      · rcases moved.strands y hy with rfl | ⟨old, _⟩ | hB
        · rcases moved.turn.owned_new d own with was | ⟨_, _, _, _, fresh⟩
          · exact none' x mem was
          · exact fresh.1 al
        · exact none' y old own
        · rw [Struct.born_owned (Struct.moved_born moved y hB)] at own
          have e := List.mem_singleton.mp own
          rw [e] at al
          exact (Struct.moved_born moved y hB).fresh al.2

end

/-! ## Frames that stay -/

/-- Strand `u` has a frame of activation `a` above `k` others, and where that
frame is the running one, owes no drop. -/
def At (m : Machine P) (u : StrandId) (k : Nat) (a : ActId) : Prop :=
  ∃ x ks A, m.strand? u = some x ∧ (a, ks) :: A <:+ keys x ∧ A.length = k ∧
    (keys x = (a, ks) :: A → drops x.pending = [])

/-- Strand `z` was started by the frame of activation `a` above `k` others of
strand `u`, or by its site, and has not been joined. -/
def Kid (m : Machine P) (u : StrandId) (k : Nat) (a : ActId) (z : StrandId) : Prop :=
  ∃ x ks A, m.strand? u = some x ∧ (a, ks) :: A <:+ keys x ∧ A.length = k ∧
    (keys x = (a, ks) :: A → drops x.pending = []) ∧
    (z ∈ ks ∨ (keys x = (a, ks) :: A ∧ x.mode.joins z = true))

theorem Kid.at {m : Machine P} {u z : StrandId} {k : Nat} {a : ActId} (h : Kid m u k a z) : At m u k a := by
  obtain ⟨x, ks, A, look, suf, len, calm, _⟩ := h
  exact ⟨x, ks, A, look, suf, len, calm⟩

/-- Strand `u`, where it has a record, has more than `k` frames. -/
def Deep (m : Machine P) (u : StrandId) (k : Nat) : Prop :=
  ∀ x, m.strand? u = some x → k < x.frames.length

theorem At.deep {m : Machine P} {u : StrandId} {k : Nat} {a : ActId} (h : At m u k a) : Deep m u k := by
  obtain ⟨x, ks, A, look, suf, len, _⟩ := h
  intro y hy
  cases look.symm.trans hy
  have le := suf.length_le
  simp only [keys, List.length_map, List.length_cons] at le
  omega

theorem suffix_below {α : Type} {l A : List α} {e : α} (h : l <:+ e :: A) (lt : l.length < (e :: A).length) :
    l <:+ A := by
  rcases List.suffix_cons_iff.mp h with rfl | h
  · exact absurd lt (Nat.lt_irrefl _)
  · exact h

namespace Turn

variable {m : Machine P} {x X : Strand P} {new gone : List ActId} {B : List (Strand P)}

/-- The frames below the running one stay. -/
theorem below (turn : Turn m x X new gone B) {l : List Key} (h : l <:+ keys x)
    (lt : l.length < (keys x).length) : l <:+ keys X := by
  cases turn with
  | same hk | drop hk | joined _ hk => rw [hk]; exact h
  | push _ _ hk hK =>
    rw [hk] at h
    rw [hK]
    exact h.trans (List.suffix_append _ _)
  | pop _ _ hk hK =>
    rw [hk] at h lt
    rw [hK]
    exact suffix_below h lt
  | discard _ _ hk hK =>
    rw [hk] at h lt
    rw [hK]
    exact suffix_below h lt
  | tail _ _ hk hK | link _ _ hk hK =>
    rw [hk] at h lt
    rw [hK]
    exact (suffix_below h lt).trans (List.suffix_cons _ _)

/-- A step that leaves fewer frames, some still there, leaves no owed drop. -/
theorem fewer (turn : Turn m x X new gone B) (lt : (keys X).length < (keys x).length)
    (some' : keys X ≠ []) : drops X.pending = [] := by
  cases turn with
  | same hk | drop hk | joined _ hk => rw [hk] at lt; exact absurd lt (Nat.lt_irrefl _)
  | push _ _ hk hK =>
    rw [hk, hK, List.length_append] at lt
    omega
  | pop _ _ _ _ _ hP => rw [hP]; rfl
  | discard _ _ _ hK => exact absurd hK some'
  | tail _ _ hk hK | link _ _ hk hK =>
    rw [hk, hK] at lt
    simp at lt

/-- A frame below the running one keeps its place and its children, and owes
no drop once it runs. -/
theorem lower (turn : Turn m x X new gone B) {a : ActId} {ks : List StrandId} {A : List Key}
    (h : (a, ks) :: A <:+ keys x) (lt : ((a, ks) :: A).length < (keys x).length) :
    (a, ks) :: A <:+ keys X ∧ (keys X = (a, ks) :: A → drops X.pending = []) :=
  ⟨turn.below h lt, fun e => turn.fewer (by rw [e]; exact lt) (by rw [e]; simp)⟩

end Turn

section
variable [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource}

/-- What a step does to one strand's record. -/
theorem record (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {u : StrandId} {x : Strand P} (look : m.strand? u = some x) :
    n.strand? u = some x ∨ ∃ X new gone B, n.strand? u = some X ∧
      Moved m n.strands n.store x X new gone B := by
  have w := struct_reaches reach
  have nd := strandIds_nodup (reach.tail step)
  have id : x.id = u := Lineage.foundId look
  rcases taken w.inv w.nd w.org step with ⟨hs, _⟩ | ⟨y, Y, new, gone, B, lookY, moved, _⟩
  · exact .inl (by unfold Machine.strand? at look ⊢; rw [hs]; exact look)
  · have idY : y.id = src.concerns := Lineage.foundId lookY
    by_cases e : u = src.concerns
    · subst e
      cases lookY.symm.trans look
      refine .inr ⟨Y, new, gone, B, ?_, moved⟩
      have found := strand?_of_nodup nd moved.has
      rwa [moved.id, id] at found
    · refine .inl ?_
      have there := moved.rest x (List.mem_of_find?_eq_some look) (by rw [id, idY]; exact e)
      have found := strand?_of_nodup nd there
      rwa [id] at found

/-- One step keeps a frame below the running one, where the strand still has
frames above it. -/
theorem stays_one (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {u : StrandId} {k j : Nat} {a : ActId} (lt : j < k) (before : Deep m u k) (h : At m u j a) :
    At n u j a := by
  obtain ⟨x, ks, A, look, suf, len, calm⟩ := h
  rcases record reach step look with same | ⟨X, new, gone, B, found, moved⟩
  · exact ⟨x, ks, A, same, suf, len, calm⟩
  · have deep := before x look
    obtain ⟨suf', calm'⟩ := moved.turn.lower suf (by
      simp only [keys, List.length_map, List.length_cons]
      omega)
    exact ⟨X, ks, A, found, suf', len, calm'⟩

/-- A frame below another stays while that one does. -/
theorem stays (reach : Reaches c env (Machine.start c) m) {u : StrandId} {k j : Nat} {a : ActId}
    (lt : j < k) (path : ReachesAbove c env u k m n) (before : Deep m u k) (h : At m u j a) :
    At n u j a := by
  induction path with
  | refl => exact h
  | step m m' n src step deep _ ih =>
    exact ih (reach.tail step) deep (stays_one reach step lt before h)

theorem Kid.step (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {u z : StrandId} {k : Nat} {a : ActId} (runs : Deep m z 0) (h : Kid m u k a z) : Kid n u k a z := by
  have w := struct_reaches reach
  obtain ⟨x, ks, A, look, suf, len, calm, kid⟩ := h
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some look
  rcases record reach step look with same | ⟨X, new, gone, B, found, moved⟩
  · exact ⟨x, ks, A, same, suf, len, calm, kid⟩
  by_cases lt : ((a, ks) :: A).length < (keys x).length
  · obtain ⟨suf', calm'⟩ := moved.turn.lower suf lt
    refine ⟨X, ks, A, found, suf', len, calm', .inl ?_⟩
    rcases kid with old | ⟨whole, _⟩
    · exact old
    · rw [whole] at lt
      exact absurd lt (Nat.lt_irrefl _)
  -- The frame is the running one.
  have whole : keys x = (a, ks) :: A :=
    (suf.eq_of_length_le (Nat.not_lt.mp lt)).symm
  have waits : x.mode = .run → z ∈ ks := by
    intro run
    rcases kid with old | ⟨_, j⟩
    · exact old
    · rw [run] at j
      cases j
  have top : ∀ {ks'}, keys X = (a, ks') :: A → drops X.pending = [] →
      (z ∈ ks' ∨ X.mode.joins z = true) → Kid n u k a z := by
    intro ks' hK hd hz
    exact ⟨X, ks', A, found, by rw [hK]; exact List.suffix_refl _, len, fun _ => hd,
      hz.imp_right fun j => ⟨hK, j⟩⟩
  cases moved.turn with
  | same hk hd hm =>
    refine top (hk.trans whole) (hd.trans (calm whole)) (kid.imp_right fun j => ?_)
    rw [hm]
    exact j.2
  | drop hk hd _ =>
    rw [calm whole] at hd
    cases hd
  | push run _ hk hK _ _ _ hP _ =>
    cases whole.symm.trans hk
    refine ⟨X, ks, A, found, by rw [hK]; exact List.suffix_append _ _, len, fun _ => ?_, .inl (waits run)⟩
    rw [hP]
    rfl
  | pop run _ hk | discard run _ hk | tail run _ hk =>
    cases whole.symm.trans hk
    cases waits run
  | link run _ hk hK hP keep _ _ _ =>
    cases whole.symm.trans hk
    exact top hK (by rw [hP]; rfl) (keep z (waits run))
  | joined _ hk hP ids complete _ =>
    refine top (hk.trans whole) (by rw [hP]; rfl) (.inl ?_)
    rcases kid with old | ⟨_, j⟩
    · exact old
    · obtain ⟨y, hy, e⟩ := w.kids x mem z (.inl j)
      subst e
      have found' := strand?_of_nodup w.nd hy
      have none' := w.done y hy (complete _ ((ids _).mp j) y found')
      have deep := runs y found'
      simp only [owned, List.append_eq_nil_iff, List.map_eq_nil_iff, keys] at none'
      rw [none'.1] at deep
      cases deep

/-- The frame a strand was started by, or whose site it is a member of, stays
while the strand has a frame. -/
theorem Kid.path (reach : Reaches c env (Machine.start c) m) {u z : StrandId} {k : Nat} {a : ActId}
    (path : ReachesAbove c env z 0 m n) (runs : Deep m z 0) (h : Kid m u k a z) : Kid n u k a z := by
  induction path with
  | refl => exact h
  | step m m' n src step deep _ ih => exact ih (reach.tail step) deep (h.step reach step runs)

/-! ## What outlasts a frame -/

/-- In every machine to come, while strand `u` has more than `k` frames, one
strand has a frame of activation `d` at one place. -/
def Safe (c : C) (env : Env) (m : Machine P) (u : StrandId) (k : Nat) (d : ActId) : Prop :=
  ∃ v j, ∀ n, ReachesAbove c env u k m n → At n v j d

theorem lowerDepth {u : StrandId} {k j : Nat} (le : j ≤ k) (path : ReachesAbove c env u k m n) :
    ReachesAbove c env u j m n := by
  induction path with
  | refl => exact .refl _
  | step m m' n src step deep _ ih =>
    exact .step _ _ _ src step (fun x hx => Nat.lt_of_le_of_lt le (deep x hx)) ih

/-- A path on which one frame is always there is one that stays above the
frames below it. -/
theorem along {u v : StrandId} {k j : Nat} {d : ActId}
    (always : ∀ n, ReachesAbove c env u k m n → At n v j d) (path : ReachesAbove c env u k m n) :
    ReachesAbove c env v j m n := by
  induction path with
  | refl => exact .refl _
  | step m m' n src step deep _ ih =>
    exact .step _ _ _ src step (always m' (.step _ _ _ src step deep (.refl _))).deep
      (ih fun b more => always b (.step _ _ _ src step deep more))

theorem Safe.step {u : StrandId} {k : Nat} {d : ActId} (h : Safe c env m u k d)
    (step : stepAt c env m src = some n) (deep : Deep n u k) : Safe c env n u k d := by
  obtain ⟨v, j, always⟩ := h
  exact ⟨v, j, fun b path => always b (.step _ _ _ src step deep path)⟩

theorem Safe.higher {u : StrandId} {k j : Nat} {d : ActId} (h : Safe c env m u j d) (le : j ≤ k) :
    Safe c env m u k d := by
  obtain ⟨v, i, always⟩ := h
  exact ⟨v, i, fun b path => always b (lowerDepth le path)⟩

/-- No later step ends `d`: it is the activation of the entry's caller, or it
has ended. -/
def Settled (c : C) (m : Machine P) (d : ActId) : Prop :=
  Lends c d ∨ (Allocated m d ∧ d ∉ m.store.acts)

/-- What the frame of activation `b` above `k` others of strand `u` may name
of activation `d`: `d` is the entry's caller's or has ended, is the frame's
own, outlasts the frame, or is the one a self-tail transfer replaced by the
frame, whose end the strand owes before the frame runs. -/
def Vis (c : C) (env : Env) (m : Machine P) (u : StrandId) (k : Nat) (b d : ActId) : Prop :=
  Settled c m d ∨ d = b ∨ Safe c env m u k d ∨
    ∃ x, m.strand? u = some x ∧ (keys x).length = k + 1 ∧ d ∈ drops x.pending

theorem allocated_grows (inv : FrameStep.Inv m) (step : stepAt c env m src = some n) {d : ActId}
    (h : Allocated m d) : Allocated n d := by
  have rel := FrameStep.stepAt_rel inv step
  exact ⟨Nat.lt_of_lt_of_le h.1 (rel.grow d.1).1, FrameStep.reservedGrow h.2 fun y => (rel.grow y).2⟩

theorem gone_stays (inv : FrameStep.Inv m) (step : stepAt c env m src = some n) {d : ActId}
    (h : Settled c m d) : Settled c n d := by
  rcases h with lent | h
  · exact .inl lent
  refine .inr ⟨allocated_grows inv step h.1, fun mem => ?_⟩
  rcases (FrameStep.stepAt_rel inv step).numbered d mem with old | no
  · exact h.2 old
  · exact no h.1

theorem Vis.step (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {u : StrandId} {k : Nat} {b d : ActId} (deep : Deep n u k) (h : Vis c env m u k b d) :
    Vis c env n u k b d := by
  have w := struct_reaches reach
  rcases h with gone | own | safe | ⟨x, look, len, owes⟩
  · exact .inl (gone_stays w.inv step gone)
  · exact .inr (.inl own)
  · exact .inr (.inr (.inl (safe.step step deep)))
  · rcases record reach step look with same | ⟨X, new, gone, B, found, moved⟩
    · exact .inr (.inr (.inr ⟨x, same, len, owes⟩))
    · have mem : x ∈ m.strands := List.mem_of_find?_eq_some look
      have al : Allocated m d := w.allocated mem (List.mem_append_right _ owes)
      have acts := moved.acts d
      cases moved.turn with
      | same hk hd _ => exact .inr (.inr (.inr ⟨X, found, by rw [hk]; exact len, by rw [hd]; exact owes⟩))
      | drop hk hd _ =>
        rw [hd] at owes
        rcases List.mem_cons.mp owes with rfl | later
        · exact .inl (.inr ⟨allocated_grows w.inv step al, by rw [acts]; simp⟩)
        · exact .inr (.inr (.inr ⟨X, found, by rw [hk]; exact len, later⟩))
      | push _ hp | pop _ hp | discard _ hp | tail _ hp | link _ hp | joined hp =>
        rw [hp] at owes
        cases owes

/-! ## What a reference selects outlasts its frame -/

/-- The activation of a place, where its root is a binding, is one that the
frame of activation `b` above `k` others of strand `u` may name. -/
def Sees (c : C) (env : Env) (m : Machine P) (u : StrandId) (k : Nat) (b : ActId) (p : Place) : Prop :=
  ∀ d i, p.root = .binding d i → Vis c env m u k b d

/-- Every reference a frame's binding holds, and every cell a member's
redirect leads to, is of an activation the frame may name. -/
structure Refs (c : C) (env : Env) (m : Machine P) : Prop where
  bind : ∀ u x b ks A i h, m.strand? u = some x → (b, ks) :: A <:+ keys x →
    m.store.root? (.binding b i) = some h → ∀ p ∈ h.places, Sees c env m u A.length b p
  red : ∀ u x b ks, m.strand? u = some x → [(b, ks)] <:+ keys x →
    ∀ e ∈ x.redirect, Sees c env m u 0 b e.2
  plain : ∀ r h, m.store.root? r = some h → h.places ≠ [] → ∃ a i, r = .binding a i
  result : ∀ y ∈ m.strands, ∀ v, y.result = some v → v.targets = none
  host : ∀ y ∈ m.strands, HostValue y
  /-- A binding reached through the entry's caller is itself the caller's.
  No frame runs there, so a row can bind a reference there only to places
  the caller could already name. -/
  lent : ∀ d i h, Lends c d → m.store.root? (.binding d i) = some h →
    ∀ p ∈ h.places, ∀ b j, p.root = .binding b j → Lends c b

theorem deep_of {u : StrandId} {x : Strand P} {b : ActId} {ks : List StrandId} {A : List Key}
    (look : m.strand? u = some x) (suf : (b, ks) :: A <:+ keys x) : Deep m u A.length := by
  intro y hy
  cases look.symm.trans hy
  have le := suf.length_le
  simp only [keys, List.length_map, List.length_cons] at le
  omega

/-- What outlasts a frame outlasts each frame that the first one does. -/
theorem Safe.under {u v : StrandId} {k j : Nat} {a d : ActId} (h : Safe c env m v j d)
    (always : ∀ n, ReachesAbove c env u k m n → At n v j a) : Safe c env m u k d := by
  obtain ⟨w, i, keeps⟩ := h
  exact ⟨w, i, fun b path => keeps b (along always path)⟩

/-- What the running frame of a strand may name, a frame it began or a
strand it started may name after the step. -/
theorem Vis.lift (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {u v : StrandId} {x : Strand P} {k j : Nat} {a b d : ActId} (h : Vis c env m v j a d)
    (look : m.strand? v = some x) (clear : drops x.pending = []) (deep : Deep n v j)
    (always : ∀ b, ReachesAbove c env u k n b → At b v j a) : Vis c env n u k b d := by
  have w := struct_reaches reach
  rcases h with gone | rfl | safe | ⟨y, hy, _, owes⟩
  · exact .inl (gone_stays w.inv step gone)
  · exact .inr (.inr (.inl ⟨v, j, always⟩))
  · exact .inr (.inr (.inl ((safe.step step deep).under always)))
  · cases look.symm.trans hy
    rw [clear] at owes
    cases owes

/-- What a strand's first frame may name, its running frame may. -/
theorem Vis.raise (reach : Reaches c env (Machine.start c) m) {u : StrandId} {x : Strand P}
    {a b d : ActId} {ks ks' : List StrandId} {A : List Key} (h : Vis c env m u 0 b d)
    (look : m.strand? u = some x) (clear : drops x.pending = []) (top : keys x = (a, ks) :: A)
    (first : [(b, ks')] <:+ keys x) : Vis c env m u A.length a d := by
  rcases h with gone | rfl | safe | ⟨y, hy, _, owes⟩
  · exact .inl gone
  · cases A with
    | nil =>
      rw [top] at first
      have e := first.eq_of_length rfl
      cases e
      exact .inr (.inl rfl)
    | cons e A =>
      refine .inr (.inr (.inl ⟨u, 0, fun b path => ?_⟩))
      exact stays reach (Nat.succ_pos _) path (deep_of (A := e :: A) look (by rw [top]; exact List.suffix_refl _))
        ⟨x, ks', [], look, first, rfl, fun _ => clear⟩
  · exact .inr (.inr (.inl (safe.higher (Nat.zero_le _))))
  · cases look.symm.trans hy
    rw [clear] at owes
    cases owes

theorem last_suffix : ∀ {l : List Key}, l ≠ [] → ∃ b ks, [(b, ks)] <:+ l
  | [], h => absurd rfl h
  | [(b, ks)], _ => ⟨b, ks, List.suffix_refl _⟩
  | _ :: e :: l, _ => by
    obtain ⟨b, ks, h⟩ := last_suffix (l := e :: l) (by simp)
    exact ⟨b, ks, h.trans (List.suffix_cons _ _)⟩

/-- A place the running frame may name (`LocalTo`) is of an activation that
outlasts the frame. -/
theorem Refs.local (refs : Refs c env m) (reach : Reaches c env (Machine.start c) m) {u : StrandId}
    {x : Strand P} {a : ActId} {ks : List StrandId} {A : List Key} {p : Place}
    (look : m.strand? u = some x) (clear : drops x.pending = []) (top : keys x = (a, ks) :: A)
    (loc : LocalTo [m.store] a x.redirect p) : Sees c env m u A.length a p := by
  have rootOf : ∀ q : Place, q.covers p = true → q.root = p.root := by
    intro q cov
    unfold Place.covers at cov
    simp only [Bool.and_eq_true, beq_iff_eq] at cov
    exact cov.1.symm
  intro d i hd
  rcases loc d i hd with own | ⟨e, he, cov⟩ | ⟨s, hs, name, h, found, q, hq, cov⟩
  · exact .inr (.inl own)
  · obtain ⟨b, ks', first⟩ := last_suffix (l := keys x) (by rw [top]; simp)
    exact (refs.red u x b ks' look first e he d i ((rootOf _ cov).trans hd)).raise reach look clear top first
  · cases List.mem_singleton.mp hs
    exact refs.bind u x a ks A name h look (by rw [top]; exact List.suffix_refl _) found q hq d i
      ((rootOf _ cov).trans hd)

/-- A value the running frame may pass on (`Named`) names only what the frame
may. -/
theorem Refs.named (refs : Refs c env m) (reach : Reaches c env (Machine.start c) m) {u : StrandId}
    {x : Strand P} {a : ActId} {ks : List StrandId} {A : List Key} {h : Held}
    (look : m.strand? u = some x) (clear : drops x.pending = []) (top : keys x = (a, ks) :: A)
    (named : Named m x a h) : ∀ p ∈ h.places, Sees c env m u A.length a p := by
  intro p hp
  rcases named with all | ⟨q, b, i, loc, root, found⟩
  · exact refs.local reach look clear top (all p hp)
  · rw [root] at found
    intro d j hd
    have w := struct_reaches reach
    rcases refs.local reach look clear top loc b i root with gone | own | ⟨v, l, always⟩ | ⟨y, hy, _, owes⟩
    · rcases gone with lent | gone
      · exact .inl (.inl (refs.lent b i h lent found p hp d j hd))
      · exact absurd (w.inv.bound b i (by rw [found]; rfl)) gone.2
    · subst own
      exact refs.bind u x b ks A i h look (by rw [top]; exact List.suffix_refl _) found p hp d j hd
    · obtain ⟨y, ks', A', hy, suf, len, calm⟩ := always m (.refl _)
      have sees := refs.bind v y b ks' A' i h hy suf found p hp d j hd
      rw [len] at sees
      rcases sees with gone | rfl | safe | ⟨y', hy', len', owes⟩
      · exact .inl gone
      · exact .inr (.inr (.inl ⟨v, l, always⟩))
      · exact .inr (.inr (.inl (safe.under always)))
      · cases hy.symm.trans hy'
        have whole := suf.eq_of_length (by rw [List.length_cons, len, len'])
        rw [calm whole.symm] at owes
        cases owes
    · cases look.symm.trans hy
      rw [clear] at owes
      cases owes

/-- A strand's record after a step is the one the step set, one that it left,
or one that it started. -/
theorem Moved.found {t : Store} {x X : Strand P} {new gone : List ActId}
    {B : List (Strand P)} (h : Moved m n.strands t x X new gone B) (nd : (m.strands.map (·.id)).Nodup)
    {u : StrandId} {y : Strand P} (look : n.strand? u = some y) :
    y = X ∨ m.strand? u = some y ∨ (y ∈ B ∧ y.id = u) := by
  have id : y.id = u := Lineage.foundId look
  rcases h.strands y (List.mem_of_find?_eq_some look) with e | ⟨old, _⟩ | new
  · exact .inl e
  · refine .inr (.inl ?_)
    have there := strand?_of_nodup nd old
    rwa [id] at there
  · exact .inr (.inr ⟨new, id⟩)

theorem nodup_same {l A A' : List Key} {a : ActId} {ks ks' : List StrandId} (nd : (l.map (·.1)).Nodup)
    (h : (a, ks) :: A <:+ l) (h' : (a, ks') :: A' <:+ l) : (a, ks) :: A = (a, ks') :: A' := by
  have key : ∀ {B B' : List Key} {kb kb' : List StrandId}, (a, kb) :: B <:+ l → (a, kb') :: B' <:+ l →
      (a, kb) :: B <:+ (a, kb') :: B' → (a, kb) :: B = (a, kb') :: B' := by
    intro B B' kb kb' _ hb' le
    rcases List.suffix_cons_iff.mp le with e | below
    · exact e
    · have part := (hb'.sublist.map (·.1)).nodup nd
      rw [List.map_cons, List.nodup_cons] at part
      exact absurd (List.mem_map.mpr ⟨_, below.subset List.mem_cons_self, rfl⟩) part.1
  rcases List.suffix_or_suffix_of_suffix h h' with le | le
  · exact key h h' le
  · exact (key h' h le).symm

theorem Refs.start : Refs c env (Machine.start c : Machine P) := by
  -- A reference is an argument's, and selects a binding of the caller only.
  have argument : ∀ r h, (Machine.start c : Machine P).store.root? r = some h → ∀ p ∈ h.places,
      ∃ x, r = .binding (Code.entryStart c).act x ∧ ∀ d i, p.root = .binding d i → Lends c d := by
    intro r h found p hp
    obtain ⟨x, e, _, admits⟩ := Machine.start_selects (EntryStart.mem_of_lookup found) hp
    refine ⟨x, e, fun d i hd => ?_⟩
    rw [hd] at admits
    obtain ⟨rfl, mem⟩ : d = ([], 0) ∧ i ∈ (Code.entryStart c).caller.map (fun z : String × Owned => z.1) := admits
    refine ⟨rfl, fun none' => ?_⟩
    rw [none'] at mem
    simp at mem
  have one : ∀ y ∈ (Machine.start c : Machine P).strands,
      y = { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart c).act, origin := [] }] } :=
    fun y hy => List.mem_singleton.mp hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u x b ks A i h _ _ found p hp d j hd
    obtain ⟨_, _, lends⟩ := argument _ h found p hp
    exact .inl (.inl (lends d j hd))
  · intro u x b ks look _ e he
    rw [one x (List.mem_of_find?_eq_some look)] at he
    cases he
  · intro r h found ne
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨x, e, _⟩ := argument r h found p hp
    exact ⟨_, x, e⟩
  · intro y hy v h
    rw [one y hy] at h
    cases h
  · intro y hy k d w nx v h
    rw [one y hy] at h
    cases h
  · intro d i h _ found p hp
    obtain ⟨_, _, lends⟩ := argument _ h found p hp
    exact lends

/-- A reference handed back to `b` selects a binding of `b` or one a
reference of `b` already selected before the row. -/
private theorem handed_root {s : Store} {b d : ActId} {p : Place} {j : String}
    (localAt : LocalTo [s] b [] p) (root : p.root = .binding d j) :
    d = b ∨ ∃ i h, s.root? (.binding b i) = some h ∧ ∃ q ∈ h.places, q.root = .binding d j := by
  rcases localAt d j root with own | ⟨_, he, _⟩ | ⟨t, ht, i, h, found, q, hq, cov⟩
  · exact .inl own
  · cases he
  · cases List.mem_singleton.mp ht
    simp only [Place.covers, Bool.and_eq_true, beq_iff_eq] at cov
    exact .inr ⟨i, h, found, q, hq, cov.1.symm.trans root⟩

/-- A step keeps the references in their frames' reach. -/
theorem Refs.step (refs : Refs c env m) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n)
    (given : ∀ x, m.strand? src.concerns = some x → Given c env m x src) : Refs c env n := by
  have w := struct_reaches reach
  have reach' := reach.tail step
  have w' := struct_reaches reach'
  rcases taken w.inv w.nd w.org step with ⟨hs, ht⟩ | ⟨x, X, new, gone, B, look, moved, more⟩
  · have same : ∀ u, n.strand? u = m.strand? u := fun u => by unfold Machine.strand?; rw [hs]
    refine ⟨?_, ?_, by rw [ht]; exact refs.plain, by rw [hs]; exact refs.result, by rw [hs]; exact refs.host,
      by rw [ht]; exact refs.lent⟩
    · intro u y b ks A i h found suf held p hp d j hd
      rw [ht] at held
      exact (refs.bind u y b ks A i h (same u ▸ found) suf held p hp d j hd).step reach step (deep_of found suf)
    · intro u y b ks found suf e he d j hd
      exact (refs.red u y b ks (same u ▸ found) suf e he d j hd).step reach step (deep_of found suf)
  obtain ⟨feeds, host⟩ := more (given x look)
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some look
  have idx : x.id = src.concerns := Lineage.foundId look
  have lookX : n.strand? src.concerns = some X := by
    have there := strand?_of_nodup w'.nd moved.has
    rwa [moved.id, idx] at there
  have born := Struct.moved_born moved
  -- A frame the strand had, unchanged but for its children.
  have oldBind : ∀ u y b ks A i h, m.strand? u = some y → (b, ks) :: A <:+ keys y → Deep n u A.length →
      n.store.root? (.binding b i) = some h → ∀ p ∈ h.places, Sees c env n u A.length b p := by
    intro u y b ks A i h found suf deep held p hp d j hd
    refine Vis.step reach step deep ?_
    rcases feeds _ _ held (fun e => by rw [e] at hp; cases hp) with was | ⟨a, ks', A', b', i', top, idle, er, own, named⟩
    · exact refs.bind u y b ks A i h found suf was p hp d j hd
    · cases er
      have hy : y ∈ m.strands := List.mem_of_find?_eq_some found
      have owns : b ∈ owned y :=
        List.mem_append_left _ (List.mem_map.mpr ⟨_, suf.subset List.mem_cons_self, rfl⟩)
      rcases own with rfl | fresh | handed
      · have e : y.id = x.id := (w.apart y hy x mem b owns).1 b
          (List.mem_append_left _ (by rw [top]; exact List.mem_cons_self)) rfl
        cases found_unique w.nd hy mem e
        have eu : u = src.concerns := (Lineage.foundId found).symm.trans idx
        subst eu
        have keysNd : ((keys x).map (·.1)).Nodup := (List.nodup_append.mp (w.once x mem)).1
        have e' := nodup_same keysNd suf (by rw [top]; exact List.suffix_refl _)
        cases e'
        exact refs.named reach look (by rw [idle]; rfl) top named p hp d j hd
      · exact absurd (w.allocated hy owns) fresh
      · rcases handed_root (handed p hp) hd with own | ⟨name, h', found', q, hq, root⟩
        · exact .inr (.inl own)
        · exact refs.bind u y b ks A name h' found suf found' q hq d j root
  -- A reference in an activation the step begins.
  have newBind : ∀ b i h, ¬ Allocated m b → n.store.root? (.binding b i) = some h → ∀ p ∈ h.places,
      ∃ a ks A, keys x = (a, ks) :: A ∧ x.pending = [] ∧ Sees c env m src.concerns A.length a p := by
    intro b i h fresh held p hp
    rcases feeds _ _ held (fun e => by rw [e] at hp; cases hp) with was | ⟨a, ks, A, b', i', top, none', er, _, named⟩
    · exact absurd (w.inv.acts b (w.inv.bound b i (by rw [was]; rfl))) fresh
    · exact ⟨a, ks, A, top, none', refs.named reach look (by rw [none']; rfl) top named p hp⟩
  -- What the running frame may name, once a new frame stands on it or for it.
  have onto : ∀ {a ks A N}, keys x = (a, ks) :: A → drops x.pending = [] →
      keys X = N ++ (a, ks) :: A → ∀ {u k b d}, (∀ b', ReachesAbove c env u k n b' → At b' src.concerns A.length a) →
      Vis c env m src.concerns A.length a d → Vis c env n u k b d := by
    intro a ks A N top clear hK u k b d always sees
    exact sees.lift reach step look clear (deep_of lookX (by rw [hK]; exact List.suffix_append _ _)) always
  have replaced : ∀ {a b : ActId} {A : List Key}, keys x = (a, []) :: A → x.pending = [] →
      keys X = (b, []) :: A → drops X.pending = [a] → ∀ {d}, Vis c env m src.concerns A.length a d →
      Vis c env n src.concerns A.length b d := by
    intro a b A top none' hK hd d sees
    have deep : Deep n src.concerns A.length := deep_of lookX (by rw [hK]; exact List.suffix_refl _)
    rcases sees with gone | rfl | safe | ⟨y, hy, _, owes⟩
    · exact .inl (gone_stays w.inv step gone)
    · exact .inr (.inr (.inr ⟨X, lookX, by rw [hK]; rfl, by rw [hd]; exact List.mem_singleton.mpr rfl⟩))
    · exact .inr (.inr (.inl (safe.step step deep)))
    · cases look.symm.trans hy
      rw [none'] at owes
      cases owes
  -- A strand the step starts, whose starter's running frame stays while it does.
  have started : ∀ z ∈ B, ∃ a ks ks' A, keys x = (a, ks) :: A ∧ x.pending = [] ∧ keys X = (a, ks') :: A ∧
      ∀ b', ReachesAbove c env z.id 0 n b' → At b' src.concerns A.length a := by
    intro z hz
    cases moved.turn with
    | link run none' top hK clear _ _ all _ =>
      refine ⟨_, _, _, _, top, none', hK, fun b' path => Kid.at (Kid.path reach' path ?_ ?_)⟩
      · have there := strand?_of_nodup w'.nd (moved.started z hz)
        exact deep_of (A := []) there (by rw [(born z hz).keys]; exact List.suffix_refl _)
      · exact ⟨X, _, _, lookX, by rw [hK]; exact List.suffix_refl _, rfl, fun _ => by rw [clear]; rfl,
          (all z hz).imp_right fun j => ⟨hK, j⟩⟩
    | _ => cases hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u y b ks A i h found suf held
    have deep := deep_of found suf
    rcases moved.found w.nd found with rfl | old | ⟨hB, id⟩
    · have eu : u = src.concerns := (Lineage.foundId found).symm.trans (moved.id.trans idx)
      subst eu
      cases moved.turn with
      | same hk | drop hk | joined _ hk =>
        rw [hk] at suf
        exact oldBind _ x b ks A i h look suf deep held
      | pop _ _ hk hK =>
        rw [hK] at suf
        exact oldBind _ x b ks A i h look (by rw [hk]; exact suf.trans (List.suffix_cons _ _)) deep held
      | discard _ _ _ hK =>
        rw [hK] at suf
        exact absurd (List.suffix_nil.mp suf) (by simp)
      | tail _ none' hk hK _ fresh hd =>
        rw [hK] at suf
        rcases List.suffix_cons_iff.mp suf with e | below
        · cases e
          intro p hp d j hd'
          obtain ⟨a', ks', A', top, _, sees⟩ := newBind b i h fresh held p hp
          cases hk.symm.trans top
          exact replaced hk none' hK hd (sees d j hd')
        · exact oldBind _ x b ks A i h look (by rw [hk]; exact below.trans (List.suffix_cons _ _)) deep held
      | link _ _ hk hK =>
        rw [hK] at suf
        rcases List.suffix_cons_iff.mp suf with e | below
        · cases e
          exact oldBind _ x b _ A i h look (by rw [hk]; exact List.suffix_refl _) deep held
        · exact oldBind _ x b ks A i h look (by rw [hk]; exact below.trans (List.suffix_cons _ _)) deep held
      | @push a kids A₀ N _ none' hk hK _ _ fresh hP _ =>
        by_cases short : ((b, ks) :: A).length ≤ ((a, kids) :: A₀).length
        · have below : (b, ks) :: A <:+ (a, kids) :: A₀ :=
            List.suffix_of_suffix_length_le suf (by rw [hK]; exact List.suffix_append _ _) short
          exact oldBind _ x b ks A i h look (by rw [hk]; exact below) deep held
        · have long : A₀.length < A.length := by
            simp only [List.length_cons] at short
            omega
          have inN : (b, ks) ∈ N := by
            obtain ⟨T, hT⟩ := suf
            rw [hK] at hT
            have at' : (N ++ (a, kids) :: A₀)[T.length]? = some (b, ks) := by
              rw [← hT, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
              rfl
            have len := congrArg List.length hT
            simp only [List.length_append, List.length_cons] at len
            rw [List.getElem?_append_left (by omega)] at at'
            exact List.mem_of_getElem? at'
          intro p hp d j hd
          obtain ⟨a', ks', A', top, _, sees⟩ := newBind b i h (fresh _ inN).1 held p hp
          cases hk.symm.trans top
          refine onto hk (by rw [none']; rfl) hK (fun b' path => ?_) (sees d j hd)
          exact stays reach' long path deep
            ⟨_, kids, A₀, lookX, by rw [hK]; exact List.suffix_append _ _, rfl, fun _ => by rw [hP]; rfl⟩
    · exact oldBind u y b ks A i h old suf deep held
    · rw [(born y hB).keys] at suf
      have e := suf.eq_of_length_le (by simp)
      cases e
      intro p hp d j hd
      have fresh : ¬ Allocated m (y.id, 0) := fun h => (born y hB).fresh h.2
      obtain ⟨a, ks, A', top, none', sees⟩ := newBind _ i h fresh held p hp
      obtain ⟨a', ks', ks'', A'', top', _, hK, always⟩ := started y hB
      cases top.symm.trans top'
      subst id
      exact (sees d j hd).lift reach step look (by rw [none']; rfl)
        (deep_of lookX (by rw [hK]; exact List.suffix_refl _)) always
  · intro u y b ks found first e he d j hd
    have deep : Deep n u 0 := deep_of (A := []) found first
    rcases moved.found w.nd found with rfl | old | ⟨hB, id⟩
    · have eu : u = src.concerns := (Lineage.foundId found).symm.trans (moved.id.trans idx)
      subst eu
      rw [moved.redirect] at he
      have keep : ∀ {ks'}, [(b, ks')] <:+ keys x → Vis c env n src.concerns 0 b d := fun h =>
        (refs.red _ x b _ look h e he d j hd).step reach step deep
      have one : ∀ {l : List Key} {k : Key}, [(b, ks)] <:+ k :: l → l ≠ [] → [(b, ks)] <:+ l := by
        intro l k h ne
        refine suffix_below h ?_
        have := List.length_pos_iff.mpr ne
        simp only [List.length_cons, List.length_nil]
        omega
      cases moved.turn with
      | same hk | drop hk | joined _ hk =>
        rw [hk] at first
        exact keep first
      | pop _ _ hk hK =>
        rw [hK] at first
        exact keep (by rw [hk]; exact first.trans (List.suffix_cons _ _))
      | discard _ _ _ hK =>
        rw [hK] at first
        exact absurd (List.suffix_nil.mp first) (by simp)
      | push _ _ hk hK =>
        rw [hK] at first
        refine keep (ks' := ks) ?_
        rw [hk]
        exact List.suffix_of_suffix_length_le first (List.suffix_append _ _) (by simp)
      | @link a kids kids' A₀ _ _ _ hk hK _ _ _ _ _ =>
        rw [hK] at first
        cases A₀ with
        | nil =>
          cases first.eq_of_length rfl
          exact keep (by rw [hk]; exact List.suffix_refl _)
        | cons k l => exact keep (by rw [hk]; exact (one first (by simp)).trans (List.suffix_cons _ _))
      | @tail a b' A₀ _ none' hk hK _ _ hd' _ =>
        rw [hK] at first
        cases A₀ with
        | nil =>
          cases first.eq_of_length rfl
          exact replaced hk none' hK hd' (refs.red _ x a [] look (by rw [hk]; exact List.suffix_refl _) e he d j hd)
        | cons k l => exact keep (by rw [hk]; exact (one first (by simp)).trans (List.suffix_cons _ _))
    · exact (refs.red u y b ks old first e he d j hd).step reach step deep
    · rw [(born y hB).keys] at first
      cases first.eq_of_length rfl
      rcases (born y hB).redirect e he with old | ⟨i, root⟩
      · obtain ⟨a, ks, ks', A, top, none', hK, always⟩ := started y hB
        obtain ⟨b₀, k₀, first₀⟩ := last_suffix (l := keys x) (by rw [top]; simp)
        have clear : drops x.pending = [] := by rw [none']; rfl
        subst id
        exact ((refs.red _ x b₀ k₀ look first₀ e old d j hd).raise reach look clear top first₀).lift reach step
          look clear (deep_of lookX (by rw [hK]; exact List.suffix_refl _)) always
      · rw [root] at hd
        cases hd
        exact .inr (.inl rfl)
  · intro r h found ne
    rcases feeds r h found ne with was | ⟨_, _, _, b, i, _, _, er, _⟩
    · exact refs.plain r h was ne
    · exact ⟨b, i, er⟩
  · intro y hy v h
    rcases moved.strands y hy with rfl | ⟨old, _⟩ | hB
    · rcases moved.result v h with was | ⟨plain, _⟩
      · exact refs.result x mem v was
      · exact plain
    · exact refs.result y old v h
    · rw [(born y hB).result] at h
      cases h
  · intro y hy
    rcases moved.strands y hy with rfl | ⟨old, _⟩ | hB
    · exact host
    · exact refs.host y old
    · intro k d w nx v h
      rw [(born y hB).mode] at h
      cases h
  · intro b i h lent held p hp d j hd
    obtain ⟨al, _, none'⟩ := lends_reaches reach lent
    rcases feeds _ _ held (fun e => by rw [e] at hp; cases hp) with was | ⟨a, ks, A, b', i', top, _, er, own, _⟩
    · exact refs.lent b i h lent was p hp d j hd
    · cases er
      rcases own with rfl | fresh | handed
      · exact (none' x mem (List.mem_append_left _ (by rw [top]; exact List.mem_cons_self))).elim
      · exact absurd al fresh
      · rcases handed_root (handed p hp) hd with rfl | ⟨name, h', found, q, hq, root⟩
        · exact lent
        · exact refs.lent b name h' lent found q hq d j root

/-- Where each step names only its frame's places, every machine on the way
has its references in their frames' reach. -/
theorem refs_reaches (stay : RowsStayLocalIn c env m) (reach : Reaches c env (Machine.start c) m) :
    Refs c env m := by
  suffices ∀ {a b : Machine P}, Reaches c env a b → Reaches c env (Machine.start c) a → b = m →
      Refs c env a → Refs c env b from this reach (.refl _) rfl .start
  intro a b path
  induction path with
  | refl => exact fun _ _ h => h
  | step a a' b src step rest ih =>
    intro ra e refs
    subst e
    refine ih (ra.tail step) rfl (refs.step ra step fun x look => ?_)
    have idx : x.id = src.concerns := Lineage.foundId look
    have mem : x ∈ a.strands := List.mem_of_find?_eq_some look
    cases src with
    | terminate => trivial
    | host s =>
      intro k d w nx mode
      change x.id = s at idx
      subst idx
      exact stay.2.1 a a' x k d w nx ra step rest look mode
    | strand s =>
      change x.id = s at idx
      subst idx
      refine ⟨fun f fs t evs ctl frames mode none' run => ?_, refs.plain, refs.result, refs.host x mem⟩
      exact stay.1 a x f fs t evs ctl ⟨ra, a', step, rest⟩ mem mode none' frames run

/-- **What a waiting frame can name stays while it waits.** A step of a
source that concerns another strand ends no activation of a place that a
strand's running frame may name. -/
theorem kept (stay : RowsStayLocalIn c env m) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) {s : StrandId} {x : Strand P} {f : Frame P} {fs : List (Frame P)}
    (look : m.strand? s = some x) (same : n.strand? s = some x) (frames : x.frames = f :: fs)
    (clear : x.pending = []) {p : Place} (loc : LocalTo [m.store] f.act x.redirect p) {d : ActId}
    {i : String} (root : p.root = .binding d i) (alive : d ∈ m.store.acts) : d ∈ n.store.acts := by
  have w' := struct_reaches (reach.tail step)
  have top : keys x = (f.act, f.children) :: fs.map key := by
    unfold keys
    rw [frames]
    rfl
  have owns : ∀ {v y} {k : Key}, n.strand? v = some y → k ∈ keys y → k.1 ∈ n.store.acts := fun hy hk =>
    w'.alive _ (List.mem_of_find?_eq_some hy) _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hk, rfl⟩))
  rcases (refs_reaches stay reach).local reach look (by rw [clear]; rfl) top loc d i root with
    gone | rfl | ⟨v, j, always⟩ | ⟨y, hy, _, owes⟩
  · rcases gone with lent | gone
    · exact (lends_reaches (reach.tail step) lent).2.1
    · exact absurd alive gone.2
  · exact owns same (k := (f.act, f.children)) (by rw [top]; exact List.mem_cons_self)
  · obtain ⟨y, ks, A, hy, suf, _⟩ := always n (.step _ _ _ src step
      (deep_of same (by rw [top]; exact List.suffix_refl _)) (.refl _))
    exact owns hy (k := (d, ks)) (suf.subset List.mem_cons_self)
  · cases look.symm.trans hy
    rw [clear] at owes
    cases owes

end

end FrameReach
end Kernel
