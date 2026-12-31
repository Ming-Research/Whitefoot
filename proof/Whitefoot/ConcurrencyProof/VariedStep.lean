module

public import Whitefoot.ConcurrencyProof.VariedStore

/-! # One step from two stores apart from some bindings

A strand's step whose events touch none of the bindings `V` is the same step
from a machine that differs only in what `V` holds: it makes the same events
and leaves the same difference (`stepAlike`). The proof splits the step
function as `StepCongr.lean` does, but compares only a step that is taken from
the first machine, since a step that touches `V` may be taken from one alone.

Beside the events, three things a step does speak of whole activations: it may
begin one, end one, and check what a returning one holds. `V` has no binding of
one that begins, since `V`'s activations were there before, nor of one that
ends, since the step leaves them there (`live`); and the bindings of `V` in the
strand's own first activation are its copies, which a return does not check.

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine for #2186, which proves of a derived site what
`CellsAccumulate` and `MemberSite.Contributions` ask.
-/

@[expose] public section


namespace Kernel
namespace Varied

variable {mask : Root → Bool}

open FrameStep

variable {C P : Type} {V : Root → Bool} {ks ls : List (Root × Held)}

/-- Machine `n` is `m` with a store that differs at `V` alone. -/
structure Vary (mask V : Root → Bool) (ks ls : List (Root × Held)) (m n : Machine P) : Prop where
  rest : n = { m with store := n.store }
  store : Alike mask V ks ls m.store n.store

variable {m m' n : Machine P} {s : StrandId} {b : Nat}

namespace Vary

theorem of {t : Store} (e : n = { m with store := t }) (h : Alike mask V ks ls m.store t) : Vary mask V ks ls m n := by
  subst e
  exact ⟨rfl, h⟩

theorem out (h : Vary mask V ks ls m n) : ∃ t, n = { m with store := t } ∧ Alike mask V ks ls m.store t := ⟨_, h.rest, h.store⟩

theorem emit_on (m : Machine P) (t : Store) (s : StrandId) (es : List EvKind) :
    ({ m with store := t } : Machine P).emit s es = { m.emit s es with store := t } := by
  obtain ⟨_, _, _, _, record, _, _, _, _, _, _, _, _, _, _⟩ := m
  cases record <;> rfl

theorem emit (h : Vary mask V ks ls m n) (s : StrandId) (es : List EvKind) : Vary mask V ks ls (m.emit s es) (n.emit s es) := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (emit_on m t s es) (by rw [emit_store]; exact al)

theorem withStore {t u : Store} (h : Vary mask V ks ls m n) (al : Alike mask V ks ls t u) :
    Vary mask V ks ls { m with store := t } { n with store := u } := by
  obtain ⟨_, rfl, _⟩ := h.out
  exact .of rfl al

theorem setCounts (h : Vary mask V ks ls m n) (o : StrandId) (c : Counts) :
    Vary mask V ks ls (m.setCounts o c) (n.setCounts o c) := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := t) rfl al

theorem setStrand (h : Vary mask V ks ls m n) (st : Strand P) : Vary mask V ks ls (m.setStrand st) (n.setStrand st) := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := t) rfl al

theorem setObj (h : Vary mask V ks ls m n) (o : ObjId) (v : Obj) : Vary mask V ks ls (m.setObj o v) (n.setObj o v) := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := t) rfl al

theorem note (h : Vary mask V ks ls m n) (o : StrandId) (site : Nat) (pt : P) :
    Vary mask V ks ls (m.noteLaunch o site pt) (n.noteLaunch o site pt) := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := t) rfl al

theorem push (h : Vary mask V ks ls m n) (st : Strand P) :
    Vary mask V ks ls { m with strands := m.strands ++ [st] } { n with strands := n.strands ++ [st] } := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := t) rfl al

theorem finish (h : Vary mask V ks ls m n) (v : List Held) :
    Vary mask V ks ls { m with ended := some v } { n with ended := some v } := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := t) rfl al

theorem commits (h : Vary mask V ks ls m n) (es : List Effect) : Vary mask V ks ls (commit m es) (commit n es) := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := t) rfl al

theorem obj (h : Vary mask V ks ls m n) (o : ObjId) : n.obj? o = m.obj? o := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem claims (h : Vary mask V ks ls m n) (xs : List Access) : Vary mask V ks ls (m.noteClaims xs) (n.noteClaims xs) := by
  unfold Machine.noteClaims
  induction xs generalizing m n with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    cases x.claim with
    | false => exact h
    | true =>
      cases x.place.root with
      | word w =>
        show Vary mask V ks ls
          (match m.obj? w with
            | some ob => m.setObj w { ob with claims := ob.claims + 1 }
            | none => m)
          (match n.obj? w with
            | some ob => n.setObj w { ob with claims := ob.claims + 1 }
            | none => n)
        rw [h.obj]
        cases m.obj? w with
        | none => exact h
        | some ob => exact h.setObj _ _
      | _ => exact h

theorem counts (h : Vary mask V ks ls m n) (o : StrandId) : n.counts o = m.counts o := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem strand (h : Vary mask V ks ls m n) (x : StrandId) : n.strand? x = m.strand? x := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem strands (h : Vary mask V ks ls m n) : n.strands = m.strands := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem walks (h : Vary mask V ks ls m n) (o : ObjId) : n.walk? o = m.walk? o := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

theorem ends (h : Vary mask V ks ls m n) {act : ActId} (away : Away V act) : activationEnd n act = activationEnd m act := by
  obtain ⟨t, rfl, al⟩ := h.out
  unfold activationEnd
  dsimp only
  rw [al.activationRoots away]

theorem drop (h : Vary mask V ks ls m n) {act : ActId} (away : Away V act) :
    Vary mask V ks ls (m.dropActivation act) (n.dropActivation act) := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := t.dropActivation act) rfl (al.drop away)

theorem drops (h : Vary mask V ks ls m n) {acts : List ActId} (away : ∀ act ∈ acts, Away V act) :
    Vary mask V ks ls (m.dropActivations acts) (n.dropActivations acts) := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := acts.foldl Store.dropActivation t) rfl (al.drops away)

/-! ## Lifecycle operations -/

theorem write (h : Vary mask V ks ls m n) {hs : List ObjId} {d : Place} {v : Held}
    (ok : lifecycleWrite m s hs d v = .ok m') (free : V d.root = false) :
    ∃ n', lifecycleWrite n s hs d v = .ok n' ∧ Vary mask V ks ls m' n' := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t def_ put
  cases ok
  have def' := (h.store.defined (a := { kind := .write, place := d }) hs free).trans def_
  obtain ⟨u, put', al⟩ := h.store.put free put
  exact ⟨_, by simp only [lifecycleWrite, def', put'], (h.withStore al).emit _ _⟩

theorem writes {ps : List (Place × Held)} (h : Vary mask V ks ls m n) {hs : List ObjId}
    (ok : writePairs m s hs ps = .ok m') (free : ∀ x ∈ ps, V x.1.root = false) :
    ∃ n', writePairs n s hs ps = .ok n' ∧ Vary mask V ks ls m' n' := by
  induction ps generalizing m n with
  | nil =>
    rw [writePairs] at ok
    cases ok
    exact ⟨n, by rw [writePairs], h⟩
  | cons p ps ih =>
    obtain ⟨q, v⟩ := p
    rw [writePairs] at ok
    split at ok <;> try contradiction
    rename_i first
    obtain ⟨n₁, e₁, h₁⟩ := h.write first (free _ List.mem_cons_self)
    obtain ⟨n', e', h'⟩ := ih h₁ ok fun x hx => free x (List.mem_cons_of_mem _ hx)
    exact ⟨n', by rw [writePairs, e₁]; exact e', h'⟩

theorem create (h : Vary mask V ks ls m n) {hs : List ObjId} {o : ObjId} {k : ObjKind} {w : Owned → List ObjId}
    {v : Owned} {d : Place} (ok : Kernel.create m s hs o k w v d = .ok m') (root : V (k.root o) = false)
    (free : V d.root = false) : ∃ n', Kernel.create n s hs o k w v d = .ok n' ∧ Vary mask V ks ls m' n' := by
  simp only [Kernel.create] at ok ⊢
  refine write (Vary.emit ?_ _ _) ok free
  obtain ⟨t, rfl, al⟩ := h.out
  have made : Alike mask V ks ls (m.store.setRoot (k.root o) (some (.owned v))) (t.setRoot (k.root o) (some (.owned v))) :=
    al.setRoot root _
  exact .of (t := t.setRoot (k.root o) (some (.owned v))) rfl made

theorem share (h : Vary mask V ks ls m n) {hs : List ObjId} {o : ObjId} {d : Place}
    (ok : Kernel.share m s hs o d = .ok m') (free : V d.root = false) :
    ∃ n', Kernel.share n s hs o d = .ok n' ∧ Vary mask V ks ls m' n' := by
  unfold Kernel.share at ok ⊢
  rw [h.obj]
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  rename_i some_
  simp only [some_, ↓reduceIte]
  exact write ((h.setObj _ _).emit _ _) ok free

theorem begin (h : Vary mask V ks ls m n) {o : ObjId} (ok : beginStatement m s o = .ok m') :
    ∃ n', beginStatement n s o = .ok n' ∧ Vary mask V ks ls m' n' := by
  unfold beginStatement at ok ⊢
  rw [h.obj]
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  rename_i some_
  cases ok
  simp only [some_, ↓reduceIte]
  exact ⟨_, rfl, (h.setObj _ _).emit _ _⟩

theorem begins : ∀ {os : List ObjId} {m n m' : Machine P}, Vary mask V ks ls m n →
    beginStatements m s os = .ok m' → ∃ n', beginStatements n s os = .ok n' ∧ Vary mask V ks ls m' n'
  | [], _, n, _, h, ok => by cases ok; exact ⟨n, rfl, h⟩
  | o :: os, m, n, m', h, ok => by
    rw [beginStatements] at ok
    split at ok <;> try contradiction
    rename_i first
    obtain ⟨n₁, e₁, h₁⟩ := h.begin first
    obtain ⟨n₂, e₂, h₂⟩ := begins h₁ ok
    exact ⟨n₂, by rw [beginStatements, e₁]; exact e₂, h₂⟩

theorem endOne (h : Vary mask V ks ls m n) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m s o r = .ok (m', ps)) : ∃ n', endHandle n s o r = .ok (n', ps) ∧ Vary mask V ks ls m' n' := by
  simp only [endHandle] at ok ⊢
  rw [h.obj]
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  rename_i some_
  simp only [some_, Bool.false_eq_true, ↓reduceIte]
  split at ok
  · rename_i last
    cases ok
    exact ⟨_, by rw [ite_eq_left last], (h.setObj _ _).emit _ _⟩
  · rename_i more
    cases ok
    exact ⟨_, by rw [ite_eq_right more], (h.setObj _ _).emit _ _⟩

theorem endMany : ∀ {os : List ObjId} {m n m' : Machine P} {ps : List Pending}, Vary mask V ks ls m n →
    endHandles m s os = .ok (m', ps) → ∃ n', endHandles n s os = .ok (n', ps) ∧ Vary mask V ks ls m' n'
  | [], _, n, _, _, h, ok => by cases ok; exact ⟨n, rfl, h⟩
  | o :: os, m, n, m', ps, h, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.endOne first
    obtain ⟨n₂, e₂, h₂⟩ := endMany h₁ rest
    exact ⟨n₂, by simp only [endHandles, e₁, e₂], h₂⟩

theorem complete : ∀ {os : List ObjId} {m n m' : Machine P} {ps : List Pending}, Vary mask V ks ls m n →
    completeStatement m s os = .ok (m', ps) → ∃ n', completeStatement n s os = .ok (n', ps) ∧ Vary mask V ks ls m' n'
  | [], _, n, _, _, h, ok => by cases ok; exact ⟨n, rfl, h⟩
  | o :: os, m, n, m', ps, h, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := (h.emit s [.atomicEnd o]).endOne first
    obtain ⟨n₂, e₂, h₂⟩ := complete h₁ rest
    exact ⟨n₂, by simp only [completeStatement, e₁, e₂], h₂⟩

theorem close (h : Vary mask V ks ls m n) {hs : List ObjId} {p d : Place} {ps : List Pending}
    (ok : Kernel.close m s hs p d = .ok (m', ps)) (free : V p.root = false) :
    ∃ n', Kernel.close n s hs p d = .ok (n', ps) ∧ Vary mask V ks ls m' n' := by
  simp only [Kernel.close] at ok ⊢
  split at ok <;> try contradiction
  rename_i o t def_ adm held put
  have def' := (h.store.defined (a := { kind := .consume, place := p }) hs free).trans def_
  have held' := (h.store.get free).trans held
  obtain ⟨u, put', al⟩ := h.store.put free put
  simp only [def', adm, held', put']
  exact ((h.withStore al).emit _ _).endOne ok

theorem release (h : Vary mask V ks ls m n) {w : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release w m s p = .ok (m', ps)) (free : V p.root = false) :
    ∃ n', Kernel.release w n s p = .ok (n', ps) ∧ Vary mask V ks ls m' n' := by
  simp only [Kernel.release] at ok ⊢
  split at ok <;> try contradiction
  rename_i x t held put
  have held' := (h.store.get free).trans held
  obtain ⟨u, put', al⟩ := h.store.put free put
  simp only [held', put']
  have base := (h.withStore al).emit s [.access { kind := .consume, place := p }]
  cases x with
  | owned v =>
    simp only at ok ⊢
    split at ok
    · rename_i none_
      rw [ite_eq_left none_]
      exact endMany base ok
    · rename_i some_
      rw [ite_eq_right some_]
      exact endMany (base.emit s [.free v.allocations]) ok
  | _ => cases ok; exact ⟨_, rfl, base⟩

theorem life (h : Vary mask V ks ls m n) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m s o r = .ok (m', ps)) (roots : ∀ k : ObjKind, V (k.root o) = false)
    (free : ∀ d, r = some d → V d.root = false) :
    ∃ n', endOfLife n s o r = .ok (n', ps) ∧ Vary mask V ks ls m' n' := by
  cases found : m.obj? o with
  | none => simp [endOfLife, found] at ok
  | some ob =>
    have found' := (h.obj o).trans found
    have base := (h.setObj o { ob with live := false }).emit s [.endOfLife o r.isSome]
    cases r with
    | none =>
      simp only [endOfLife, found] at ok
      simp only [endOfLife, found']
      split at ok <;> try contradiction
      rename_i alive
      split at ok <;> try contradiction
      rename_i w walk
      cases ok
      rw [ite_eq_right alive]
      have walk' := (base.walks o).trans walk
      simp only [Option.isSome_none] at walk' ⊢
      rw [walk']
      exact ⟨_, rfl, base⟩
    | some d =>
      simp only [endOfLife, found] at ok
      simp only [endOfLife, found']
      split at ok <;> try contradiction
      rename_i alive
      split at ok <;> try contradiction
      rename_i there
      split at ok <;> try contradiction
      rename_i state held
      split at ok <;> try contradiction
      rename_i t put
      cases ok
      have there' := base.store.exist (p := d) (free d rfl)
      have held' := (base.store.get (p := ⟨ob.kind.root o, []⟩) (roots _)).trans held
      obtain ⟨u, put', al⟩ := (base.store.setRoot (roots ob.kind) none).put (free d rfl) put
      simp only [Option.isSome_some] at there there' held' put' ⊢
      rw [ite_eq_right alive, there', ite_eq_right there]
      simp only [held', put']
      exact ⟨_, rfl, (base.withStore al).emit _ _⟩

/-! ## Members and joins -/

theorem inOrder {o : StrandId} {site : Nat} : ∀ {ms : List (P × List (String × Held))} {m n : Machine P} {i : Nat},
    Vary mask V ks ls m n → (∀ j, (m.counts o).started ≤ j → Away V (o ++ [j], 0)) →
      Vary mask V ks ls (inOrderMembers m o site i ms).1 (inOrderMembers n o site i ms).1 ∧
        (inOrderMembers n o site i ms).2 = (inOrderMembers m o site i ms).2
  | [], _, _, _, h, _ => ⟨h, rfl⟩
  | (entry, args) :: rest, m, n, i, h, fresh => by
    have next : Vary mask V ks ls (inOrderNext m o site i args) (inOrderNext n o site i args) := by
      obtain ⟨t, rfl, al⟩ := h.out
      exact .of (t := bindArgs t (o ++ [(m.counts o).started], 0) args) rfl (al.bind (fresh _ (Nat.le_refl _)) args)
    have count : (inOrderNext m o site i args).counts o =
        { m.counts o with started := (m.counts o).started + 1 } := StepWalk.counts_setCounts _ _ _
    obtain ⟨later, same⟩ := inOrder (site := site) (ms := rest) (i := i + 1) next fun j le =>
      fresh j (Nat.le_of_succ_le (by rw [count] at le; exact le))
    rw [inOrderMembers_cons, inOrderMembers_cons]
    exact ⟨later, by rw [same, h.counts]⟩

theorem reduceOne (h : Vary mask V ks ls m n) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m s r acts cl = .ok m') (rec : Open b m) (q : Quiet V b m') :
    ∃ n', reduceCell n s r acts cl = .ok n' ∧ Vary mask V ks ls m' n' := by
  have copy : ∀ {es : List EvKind}, Quiet V b (m.emit s es) →
      (∀ a ∈ acts, EvKind.access { kind := .read, place := cl.copy a } ∈ es) →
      ∀ a ∈ acts, n.store.get? (cl.copy a) = m.store.get? (cl.copy a) :=
    fun q' among a ha => h.store.get (q'.new rec (among a ha))
  unfold reduceCell at ok ⊢
  dsimp only at ok ⊢
  cases fam : cl.family with
  | op identity combine =>
    simp only [fam] at ok ⊢
    split at ok <;> try contradiction
    rename_i v₀ held
    split at ok <;> try contradiction
    rename_i whole
    have q' := q.back ((Goes.refl _).write ok) (rec.goes ((Goes.refl _).emit _ _))
    have free := q'.new rec List.mem_cons_self
    have copies : acts.filterMap (fun a => match n.store.get? (cl.copy a) with
          | some (.owned w) => some w
          | _ => none) = acts.filterMap (fun a => match m.store.get? (cl.copy a) with
          | some (.owned w) => some w
          | _ => none) := by
      refine WinFacts.filterMap_congr_mem _ fun a ha => ?_
      rw [copy q' (fun a ha => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩)) a ha]
    rw [(h.store.get free).trans held]
    erw [copies]
    obtain ⟨n', e', h'⟩ := (h.emit _ _).write ok free
    exact ⟨n', (ite_eq_right whole).trans e', h'⟩
  | mark constant =>
    simp only [fam] at ok ⊢
    have reads : ∀ a ∈ acts, EvKind.access { kind := .read, place := cl.copy a } ∈
        acts.map fun a => EvKind.access { kind := .read, place := cl.copy a } :=
      fun a ha => List.mem_map.mpr ⟨a, ha, rfl⟩
    have marked : ∀ q' : Quiet V b (m.emit s (acts.map fun a =>
          EvKind.access { kind := .read, place := cl.copy a })),
        (acts.any fun a => (n.store.get? (cl.copy a)).isSome) =
          acts.any fun a => (m.store.get? (cl.copy a)).isSome := by
      intro q'
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨a, ha, some_⟩
        exact ⟨a, ha, by rw [← copy q' reads a ha]; exact some_⟩
      · rintro ⟨a, ha, some_⟩
        exact ⟨a, ha, by rw [copy q' reads a ha]; exact some_⟩
    split at ok
    · rename_i some_
      have open' : Open b (m.emit s (acts.map fun a =>
          EvKind.access { kind := .read, place := cl.copy a })) := rec.goes ((Goes.refl _).emit _ _)
      have q' := q.back ((Goes.refl _).write ok) open'
      rw [marked q', ite_eq_left some_]
      refine (h.emit _ _).write ok ?_
      simp only [lifecycleWrite] at ok
      split at ok <;> try contradiction
      cases ok
      rename_i t _ _
      exact Quiet.new (m := { m.emit s (acts.map fun a =>
        EvKind.access { kind := .read, place := cl.copy a }) with store := t }) q ⟨open'.record, open'.old⟩
        (access_mem_ofWrite _ _ _)
    · rename_i none_
      cases ok
      rw [marked q, ite_eq_right none_]
      exact ⟨_, rfl, h.emit _ _⟩

/-- A lifecycle write that gives a quiet machine writes no place under `V`. -/
theorem _root_.Kernel.Varied.Quiet.write {hs : List ObjId} {d : Place} {v : Held} (q : Quiet V b m')
    (ok : lifecycleWrite m s hs d v = .ok m') (rec : Open b m) : V d.root = false := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t _ _
  cases ok
  exact Quiet.new (m := { m with store := t }) q ⟨rec.record, rec.old⟩ (access_mem_ofWrite _ _ _)

theorem _root_.Kernel.Varied.Quiet.writes {hs : List ObjId} : ∀ {ps : List (Place × Held)} {m m' : Machine P},
    Quiet V b m' → writePairs m s hs ps = .ok m' → Open b m → ∀ x ∈ ps, V x.1.root = false
  | [], _, _, _, _, _ => fun _ hx => absurd hx List.not_mem_nil
  | (p, v) :: ps, m, m', q, ok, rec => by
    rw [writePairs] at ok
    split at ok <;> try contradiction
    rename_i first
    have rec' := rec.goes ((Goes.refl _).write first)
    have q' := q.back ((Goes.refl _).writes ok) rec'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact q'.write first rec
    · exact Quiet.writes q ok rec' x hx

theorem reduceList {r : StrandReach} {acts : List ActId} : ∀ {cs : List CellPart} {m n m' : Machine P},
    Vary mask V ks ls m n → reduceParts m s r acts cs = .ok m' → Open b m → Quiet V b m' →
      ∃ n', reduceParts n s r acts cs = .ok n' ∧ Vary mask V ks ls m' n'
  | [], _, n, _, h, ok, _, _ => by cases ok; exact ⟨n, rfl, h⟩
  | cl :: cs, m, n, m', h, ok, rec, q => by
    rw [reduceParts] at ok
    split at ok <;> try contradiction
    rename_i first
    have rec' := rec.goes ((Goes.refl _).reduceOne first)
    obtain ⟨n₁, e₁, h₁⟩ := h.reduceOne first rec (q.back ((Goes.refl _).reduceList ok) rec')
    obtain ⟨n₂, e₂, h₂⟩ := reduceList h₁ ok rec' q
    exact ⟨n₂, by rw [reduceParts, e₁]; exact e₂, h₂⟩

/-- The copies whose keys select the parts to combine belong to activations
the join ends. None of the varied bindings is in one of them. -/
theorem reduceAll {r : StrandReach} {acts : List ActId} {cs : List Cell} {i : Nat}
    (h : Vary mask V ks ls m n) (ok : reduceCells m s r acts i cs = .ok m') (rec : Open b m)
    (q : Quiet V b m') (gone : ∀ act ∈ acts, Away V act) :
    ∃ n', reduceCells n s r acts i cs = .ok n' ∧ Vary mask V ks ls m' n' := by
  unfold reduceCells at ok ⊢
  rw [joinedParts_congr (fun a ha j => h.store.get (p := copyPlace a j) (gone a ha (copyName j))) cs i]
  exact (h.emit s (familyReads acts i cs)).reduceList ok (rec.goes ((Goes.refl _).emit _ _)) q

theorem results {r : StrandReach} : ∀ {ids : List StrandId} {m n m' : Machine P},
    Vary mask V ks ls m n → joinResults m s r ids = .ok m' → Open b m → Quiet V b m' →
      ∃ n', joinResults n s r ids = .ok n' ∧ Vary mask V ks ls m' n'
  | [], _, n, _, h, ok, _, _ => by cases ok; exact ⟨n, rfl, h⟩
  | i :: is, m, n, m', h, ok, rec, q => by
    rw [joinResults] at ok ⊢
    rw [h.strand]
    split at ok
    · rename_i x found
      split at ok
      · rename_i d v dest given
        split at ok <;> try contradiction
        rename_i first
        have rec' := rec.goes ((Goes.refl _).write first)
        have q' := q.back ((Goes.refl _).results ok) rec'
        obtain ⟨n₁, e₁, h₁⟩ := h.write first (q'.write first rec)
        obtain ⟨n₂, e₂, h₂⟩ := results h₁ ok rec' q
        exact ⟨n₂, by simp only [e₁]; exact e₂, h₂⟩
      · contradiction
      · rename_i none_
        obtain ⟨n₁, e₁, h₁⟩ := results h ok rec q
        exact ⟨n₁, e₁, h₁⟩
    · exact results h ok rec q

end Vary

/-! ## The control of a row -/

/-- The copies the strand accumulates into. -/
def Copied (V : Root → Bool) (st : Strand P) (act : ActId) : Prop :=
  ∀ n, V (.binding act n) = true → (st.redirect.map (·.2)).any (fun p => p.root == .binding act n) = true

/-- Each binding of an activation among the entries `xs` is a copy the strand
accumulates into, or holds a value with nothing to release. -/
def Loose (xs : List (Root × Held)) (st : Strand P) (act : ActId) : Prop :=
  ∀ x v, (Root.binding act x, v) ∈ xs →
    (st.redirect.map (·.2)).any (fun p => p.root == .binding act x) = true ∨ v.releaseWork = false

theorem Copied.loose {st : Strand P} {act : ActId} (h : Copied V st act) {s t : Store} (al : Alike mask V ks ls s t) :
    Loose (ks ++ ls) st act := by
  intro x v mem
  refine .inl (h x ?_)
  rcases List.mem_append.mp mem with mem | mem
  · rw [← al.left] at mem
    exact (List.mem_filter.mp mem).2
  · rw [← al.right] at mem
    exact (List.mem_filter.mp mem).2

/-- What the comparison asks of `V` at a machine whose strand runs a row in the
origin `o`: every binding of `V` is of an activation begun before. -/
structure Old (V : Root → Bool) (m : Machine P) (o : StrandId) : Prop where
  calls : ∀ j, (m.counts o).acts ≤ j → Away V (o, j)
  starts : ∀ j, (m.counts o).started ≤ j → Away V (o ++ [j], 0)

private theorem away_of_ended {act : ActId} {t : Store} (live : ∀ a x, V (.binding a x) = true → a ∈ t.acts)
    (ended : act ∉ t.acts) : Away V act := by
  intro x
  cases e : V (.binding act x) with
  | false => rfl
  | true => exact absurd (live act x e) ended

private theorem writes_acts {hs : List ObjId} : ∀ {ps : List (Place × Held)} {m m' : Machine P},
    writePairs m s hs ps = .ok m' → m'.store.acts = m.store.acts
  | [], _, _, ok => by
    rw [writePairs] at ok
    cases ok
    rfl
  | (p, v) :: ps, m, m', ok => by
    rw [writePairs] at ok
    split at ok <;> try contradiction
    rename_i first
    refine (writes_acts ok).trans ?_
    simp only [lifecycleWrite] at first
    split at first <;> try contradiction
    rename_i put
    cases first
    rw [emit_store]
    exact put_acts put

/-- From two machines that differ at `V` alone, a control whose events touch
none of `V` does the same. -/
theorem controlAlike {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    {xs : List Access} {es es' : List Effect} (h : Vary mask V ks ls m n)
    (ok : applyControl env m st f fs ctl xs es = .next m' es') (rec : Open b m) (quiet : Quiet V b m')
    (binds : ∀ r, V r = true → ∃ act x, r = .binding act x) (old : Old V m f.origin)
    (live : ∀ act x, V (.binding act x) = true → act ∈ m'.store.acts)
    (last : fs = [] → Loose (ks ++ ls) st f.act) (inOrder : ∀ o k, env.overlap o k = false) :
    ∃ n', applyControl env n st f fs ctl xs es = .next n' es' ∧ Vary mask V ks ls m' n' := by
  have object : ∀ (k : ObjKind) (o : ObjId), V (k.root o) = false := by
    intro k o
    cases e : V (k.root o) with
    | false => rfl
    | true =>
      obtain ⟨act, x, eq⟩ := binds _ e
      exact absurd eq (root_not_binding k o act x)
  cases ctl <;> simp only [applyControl] at ok ⊢
  case goto next =>
    cases ok
    exact ⟨_, rfl, h.setStrand _⟩
  case call entry args dests resume =>
    cases ok
    rw [h.counts]
    have bound := h.withStore (h.store.bind (old.calls _ (Nat.le_refl _)) args)
    exact ⟨_, rfl, ((bound.emit _ _).setCounts _ _).setStrand _⟩
  case ret results =>
    by_cases joined : (!f.children.isEmpty) = true
    · rw [ite_eq_left joined] at ok
      cases ok
    rw [ite_eq_right joined] at ok ⊢
    cases fs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at ok ⊢
      by_cases root : (st.id.isEmpty && true) = true
      · rw [ite_eq_left root] at ok ⊢
        cases ok
        exact ⟨_, rfl, (h.finish _).emit _ _⟩
      rw [ite_eq_right root] at ok ⊢
      by_cases each : (!st.resultTo.toList.isEmpty && results.length != st.resultTo.toList.length) = true
      · rw [ite_eq_left each] at ok
        cases ok
      rw [ite_eq_right each] at ok ⊢
      rw [h.store.held_work (last rfl)]
      by_cases kept : (m.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = true
      · rw [ite_eq_left kept] at ok
        cases ok
      rw [ite_eq_right kept] at ok ⊢
      by_cases discarded : (!!st.resultTo.toList.isEmpty && results.any Owned.releaseWork) = true
      · rw [ite_eq_left discarded] at ok ⊢
        by_cases context : st.member = true
        · rw [ite_eq_left context] at ok
          cases ok
        rw [ite_eq_right context] at ok ⊢
        by_cases own : f.act.1 = st.id
        · rw [ite_eq_left own] at ok ⊢
          revert ok
          cases st.resultTo with
          | some d => intro ok; cases ok
          | none =>
            cases st.resultRelease with
            | none => intro ok; cases ok
            | some walk =>
              intro ok
              dsimp only at ok ⊢
              split at ok <;> try contradiction
              rename_i m₁ first
              cases ok
              obtain ⟨n₁, e₁, h₁⟩ := h.write first (Quiet.write (m' := m₁) quiet first rec)
              simp only [e₁]
              exact ⟨_, rfl, h₁.setStrand _⟩
        · rw [ite_eq_right own] at ok
          cases ok
      · rw [ite_eq_right discarded] at ok ⊢
        cases ok
        rcases Machine.lastReturn_cases m st.id f.act with ⟨first, eq⟩ | ⟨ne, eq⟩
        · refine ⟨_, rfl, ?_⟩
          rw [eq, Machine.lastReturn_first first]
          exact h.setStrand _
        · have gone : Away V f.act := by
            refine away_of_ended live ?_
            rw [eq]
            exact fun mem => (mem_drop.mp mem).2 rfl
          refine ⟨_, rfl, ?_⟩
          rw [eq, Machine.lastReturn_replaced ne, h.ends gone]
          exact ((h.emit _ _).drop gone).setStrand _
    | cons g rest =>
      simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok ⊢
      by_cases each : (!f.dests.isEmpty && results.length != f.dests.length) = true
      · rw [ite_eq_left each] at ok
        cases ok
      rw [ite_eq_right each] at ok ⊢
      by_cases kept : (m.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = true
      · rw [ite_eq_left kept] at ok
        cases ok
      rw [ite_eq_right kept] at ok
      by_cases received : (!!f.dests.isEmpty && results.any Owned.releaseWork) = true
      · rw [ite_eq_left received] at ok
        cases ok
      rw [ite_eq_right received] at ok
      split at ok <;> try contradiction
      rename_i m₁ writes
      cases ok
      have gone : Away V f.act := by
        refine away_of_ended live ?_
        have acts := writes_acts writes
        intro mem
        have mem : f.act ∈ m₁.store.acts := mem
        rw [acts] at mem
        exact (mem_drop.mp mem).2 rfl
      have rec' : Open b ((m.emit st.id (activationEnd m f.act)).dropActivation f.act) :=
        rec.goes (((Goes.refl _).emit _ _).same rfl rfl)
      obtain ⟨n₁, e₁, h₁⟩ := ((h.emit st.id (activationEnd m f.act)).drop gone).writes writes
        (Quiet.writes (m' := m₁) quiet writes rec')
      rw [h.store.held fun x e => absurd e (by rw [gone x]; exact Bool.false_ne_true), ite_eq_right kept,
        ite_eq_right received, h.ends gone]
      simp only [e₁]
      exact ⟨_, rfl, h₁.setStrand _⟩
  case tail entry args rel =>
    split at ok
    · cases ok
    rename_i joined
    rw [ite_eq_right joined]
    split at ok
    · cases ok
    rename_i admitted
    rw [ite_eq_right admitted, h.counts]
    cases ok
    have bound := h.withStore (h.store.bind (old.calls _ (Nat.le_refl _)) args)
    exact ⟨_, rfl, ((bound.emit _ _).setCounts _ _).setStrand _⟩
  case start entry args dest next walk =>
    cases ok
    rw [h.counts]
    exact ⟨_, rfl, ((((h.withStore (h.store.bind (old.starts _ (Nat.le_refl _)) args)).push _).setCounts _ _).emit
      _ _).setStrand _⟩
  case join next =>
    cases ok
    exact ⟨_, rfl, h.setStrand _⟩
  case joinOne dest next =>
    simp only [h.strand]
    split at ok <;> try contradiction
    rename_i i found
    cases ok
    exact ⟨_, rfl, h.setStrand _⟩
  case overlap members cells next =>
    rw [h.counts]
    simp only [inOrder, Bool.false_eq_true, ↓reduceIte] at ok ⊢
    cases ok
    have counted : ((m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }).counts
        f.origin).started = (m.counts f.origin).started := by
      rw [StepWalk.counts_setCounts]
    obtain ⟨begun, frames⟩ := Vary.inOrder (site := (m.counts f.origin).sites) (ms := members) (i := 0)
      (h.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 })
      fun j le => old.starts j (by rw [counted] at le; exact le)
    rw [frames]
    exact ⟨_, rfl, ((begun.emit _ _).note _ _ _).setStrand _⟩
  case create kind walk value dest next =>
    rw [h.counts]
    split at ok <;> try contradiction
    rename_i m₁ made
    cases ok
    have free : V (st.reached dest).root = false := by
      simp only [create] at made
      exact Quiet.write (m' := m₁) quiet made (rec.goes (Goes.logged rfl rfl))
    obtain ⟨n₁, e₁, h₁⟩ := h.create made (object _ _) free
    simp only [e₁]
    exact ⟨_, rfl, (h₁.setCounts _ _).setStrand _⟩
  case share o dest next =>
    split at ok <;> try contradiction
    rename_i m₁ made
    cases ok
    have free : V (st.reached dest).root = false := by
      unfold Kernel.share at made
      split at made <;> try contradiction
      split at made <;> try contradiction
      exact Quiet.write (m' := m₁) quiet made (rec.goes (((Goes.refl _).setObj _ _).emit _ _))
    obtain ⟨n₁, e₁, h₁⟩ := h.share made free
    simp only [e₁]
    exact ⟨_, rfl, h₁.setStrand _⟩
  case close handle dest next =>
    split at ok <;> try contradiction
    rename_i m₁ pend made
    cases ok
    have free : V (st.reached handle).root = false := by
      simp only [Kernel.close] at made
      split at made <;> try contradiction
      rename_i t _ _ _ _
      have rec' : Open b ({ m with store := t } : Machine P) := ⟨rec.record, rec.old⟩
      have q' := Quiet.back (m := m₁) quiet ((Goes.refl _).endOne made) (rec'.goes ((Goes.refl _).emit _ _))
      exact q'.new rec' List.mem_cons_self
    obtain ⟨n₁, e₁, h₁⟩ := h.close made free
    rw [h.store.get free]
    simp only [e₁]
    exact ⟨_, rfl, h₁.setStrand _⟩
  case scopeExit ends rel next =>
    split at ok
    · rename_i admitted
      rw [ite_eq_left admitted]
      cases ok
      refine ⟨_, rfl, Vary.setStrand ?_ _⟩
      split
      · exact h
      · exact h.emit _ _
    · cases ok
  case atomicBegin target header next =>
    split at ok
    · cases ok
    rename_i outside
    rw [ite_eq_right outside]
    split at ok <;> try contradiction
    rename_i m₁ made
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.begins made
    simp only [e₁]
    exact ⟨_, rfl, h₁.setStrand _⟩
  case atomicEnd next =>
    split at ok <;> try contradiction
    rename_i m₁ pend made
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.complete made
    simp only [e₁]
    exact ⟨_, rfl, h₁.setStrand _⟩
  case host fn args waits dest writes next =>
    rw [h.counts]
    split at ok
    · rename_i waiting
      rw [ite_eq_left waiting]
      split at ok
      · cases ok
      rename_i context
      rw [ite_eq_right context]
      cases ok
      exact ⟨_, rfl, ((h.setCounts _ _).emit _ _).setStrand _⟩
    · rename_i now
      rw [ite_eq_right now]
      split at ok <;> try contradiction
      rename_i m₁ first
      split at ok <;> try contradiction
      rename_i m₂ second
      cases ok
      have rec₀ : Open b ((m.setCounts f.origin { m.counts f.origin with
          hostCalls := (m.counts f.origin).hostCalls + 1 }).emit st.id [.hostNow fn args (m.counts f.origin).hostCalls
          (env.inputs.hostOutcome f.origin (m.counts f.origin).hostCalls)
          (((writes.map st.reached).zip (env.inputs.hostWrites f.origin (m.counts f.origin).hostCalls)).map Prod.snd)
          xs]) := rec.goes (Goes.logged rfl rfl)
      have rec₁ := rec₀.goes ((Goes.refl _).writes first)
      have quiet₁ := Quiet.back (m := m₂) quiet ((Goes.refl _).write second) rec₁
      obtain ⟨n₁, e₁, h₁⟩ := ((h.setCounts _ _).emit _ _).writes first (quiet₁.writes first rec₀)
      obtain ⟨n₂, e₂, h₂⟩ := h₁.write second (Quiet.write (m' := m₂) quiet second rec₁)
      simp only [e₁, e₂]
      exact ⟨_, rfl, h₂.setStrand _⟩
  case input dest next =>
    rw [h.counts]
    split at ok <;> try contradiction
    rename_i m₁ first
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.write first (Quiet.write (m' := m₁) quiet first rec)
    simp only [e₁]
    exact ⟨_, rfl, (h₁.setCounts _ _).setStrand _⟩
  case endExecution fn args status dest =>
    split at ok
    · cases ok
    rename_i context
    rw [ite_eq_right context, h.counts]
    cases ok
    exact ⟨_, rfl, ((h.finish _).emit _ _).setCounts _ _⟩

/-! ## A step a strand owes -/

/-- The same of a step a strand owes. -/
theorem owedAlike {st : Strand P} {p : Pending} {es : List Effect} (h : Vary mask V ks ls m n)
    (ok : pendingStep m st p = .next m' es) (rec : Open b m) (quiet : Quiet V b m')
    (binds : ∀ r, V r = true → ∃ act x, r = .binding act x)
    (live : ∀ act x, V (.binding act x) = true → act ∈ m'.store.acts) :
    ∃ n', pendingStep n st p = .next n' es ∧ Vary mask V ks ls m' n' := by
  cases p with
  | release p w =>
    simp only [pendingStep] at ok ⊢
    split at ok <;> try contradiction
    rename_i m₁ pend made
    cases ok
    have free : V p.root = false := by
      simp only [release] at made
      split at made <;> try contradiction
      rename_i x t _ _
      have rec' : Open b ({ m with store := t } : Machine P) := ⟨rec.record, rec.old⟩
      have rec'' := rec'.goes ((Goes.refl _).emit st.id [.access { kind := .consume, place := p }])
      have q' : Quiet V b (({ m with store := t } : Machine P).emit st.id
          [.access { kind := .consume, place := p }]) := by
        cases x with
        | owned v =>
          simp only at made
          split at made
          · exact Quiet.back (m := m₁) quiet ((Goes.refl _).endMany made) rec''
          · exact Quiet.back (m := m₁) quiet (((Goes.refl _).emit _ _).endMany made) rec''
        | _ => cases made; exact quiet
      exact q'.new rec' List.mem_cons_self
    obtain ⟨n₁, e₁, h₁⟩ := h.release made free
    rw [h.store.get free]
    simp only [e₁]
    exact ⟨_, rfl, h₁.setStrand _⟩
  | endOfLife o r =>
    simp only [pendingStep] at ok ⊢
    split at ok <;> try contradiction
    rename_i m₁ pend made
    cases ok
    have object : ∀ k : ObjKind, V (k.root o) = false := by
      intro k
      cases e : V (k.root o) with
      | false => rfl
      | true =>
        obtain ⟨act, x, eq⟩ := binds _ e
        exact absurd eq (root_not_binding k o act x)
    have free : ∀ d, r = some d → V d.root = false := by
      rintro d rfl
      cases found : m.obj? o with
      | none => simp [endOfLife, found] at made
      | some ob =>
        simp only [endOfLife, found] at made
        split at made <;> try contradiction
        split at made <;> try contradiction
        split at made <;> try contradiction
        split at made <;> try contradiction
        rename_i t _
        cases made
        have begun : Goes m (({ (m.setObj o { ob with live := false }).emit st.id
            [.endOfLife o (some d).isSome] with store := t }) : Machine P) :=
          (((Goes.refl m).setObj _ _).emit _ _).same rfl rfl
        exact Quiet.new (y := st.id) quiet (rec.goes begun) (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨n₁, e₁, h₁⟩ := h.life made object free
    simp only [e₁]
    exact ⟨_, rfl, h₁.setStrand _⟩
  | drop act =>
    simp only [pendingStep] at ok ⊢
    split at ok
    · cases ok
    rename_i kept
    cases ok
    have gone : Away V act := by
      refine away_of_ended live ?_
      exact fun mem => (mem_drop.mp mem).2 rfl
    rw [h.store.activation gone, ite_eq_right kept, h.ends gone]
    exact ⟨_, rfl, ((h.emit _ _).drop gone).setStrand _⟩

/-! ## A strand's step -/

theorem Vary.turn (h : Vary mask V ks ls m n) (env : Env) (s : StrandId) (es : List Effect) :
    stepInTurn env n s es = stepInTurn env m s es := by
  obtain ⟨_, rfl, _⟩ := h.out
  rfl

/-- What a comparison of runs asks of `V` where strand `s` takes a step. -/
structure Fits (V : Root → Bool) (m : Machine P) (s : StrandId) : Prop where
  binds : ∀ r, V r = true → ∃ act x, r = .binding act x
  begun : ∀ act x, V (.binding act x) = true → act ∈ m.store.acts
  copies : ∀ st f, m.strand? s = some st → st.frames = [f] → Copied V st f.act
  guards : ∀ st o hd seen next, m.strand? s = some st → st.mode = .atomic o hd seen next → hd.words = []

/-- The machine a row leaves, before its control. -/
abbrev rowEnd (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) : Machine P :=
  (({ m with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)

/-- A step at a row that is defined is that row's control, where no window
record is held or made. -/
theorem rowStep_ok [Code C P] [RecordFree C P] {c : C} {env : Env} {m : Machine P} {st : Strand P} {f : Frame P}
    {fs : List (Frame P)} {s₁ : Store} {evs : List RowEvent} {ctl : Control P} (none_ : m.memberWindows = [])
    (bare : st.windows = []) (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s₁ evs ctl) :
    rowStep c env m st = applyControl env
      ((({ m with store := s₁ } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs))
      st f fs ctl (RowEvent.accesses evs)
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) :=
  rowStep_bare c env none_ bare frames row

/-- A step at a row that is stuck is stuck for the row's reason. -/
theorem rowStep_stuck [Code C P] {c : C} {env : Env} {m : Machine P} {st : Strand P} {f : Frame P}
    {fs : List (Frame P)} {why : String} (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) :
    rowStep c env m st = .stop (.stuck why) := by
  unfold rowStep
  split
  · rename_i none_
    cases none_.symm.trans frames
  · rename_i g gs some_
    cases some_.symm.trans frames
    rw [row]

/-- The row of a step that touches none of `V` accesses none of it. `next` is the
strand with the step counted. -/
theorem rowFree [Code C P] {c : C} {env : Env} {m₁ : Machine P} {st next : Strand P} {f : Frame P}
    {fs : List (Frame P)} {t : Store} {evs : List RowEvent} {ctl : Control P} {eff es : List Effect}
    (found : m.strand? s = some st) (active : st.completed = false) (mode : st.mode = .run)
    (owed : st.pending = []) (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl)
    (counted : next = { st with steps := st.steps + 1 })
    (raw : applyControl env (rowEnd m st.id t evs) next f fs ctl (RowEvent.accesses evs) eff = .next m₁ es)
    (opened : Open b m) (quiet : Quiet V b m₁) :
    Open b (rowEnd m st.id t evs) ∧ ∀ z ∈ RowEvent.accesses evs, V z.place.root = false := by
  subst counted
  have hid : st.id = s := StepWalk.found_id found
  have step : Goes m ((({ m with store := t } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims
      (RowEvent.accesses evs)) := by
    obtain ⟨os, eq⟩ := FrameReads.noteClaims_objects (RowEvent.accesses evs)
      (({ m with store := t } : Machine P).emit st.id (evs.map RowEvent.toEvKind))
    rw [eq]
    exact (((Goes.refl m).same (n := { m with store := t }) rfl rfl).emit _ _).same rfl rfl
  have origin : m.originOf s = f.origin := by
    simp only [Machine.originOf, found, Strand.origin, frames]
  have control := (Goes.walk c env s _).controls (Goes.refl _) found frames raw hid owed rfl origin rfl
    mode rfl (fun _ all => own_execRow_finishes _ all row) active rfl rfl
    (fun y => by rw [Strands.noteClaims_counts, StepWalk.counts_emit] <;> rfl) owed mode rfl
  have quiet₁ : Quiet V b ((({ m with store := t } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims
      (RowEvent.accesses evs)) := quiet.back control (opened.goes step)
  have free : ∀ z ∈ RowEvent.accesses evs, V z.place.root = false := by
    intro z hz
    obtain ⟨v, hv⟩ : ∃ v, RowEvent.access z v ∈ evs := by
      obtain ⟨e, he, hk⟩ := List.mem_filterMap.mp hz
      cases e with
      | access x v =>
        simp only [Option.some.injEq] at hk
        exact ⟨v, hk ▸ he⟩
      | refBind _ _ _ => cases hk
    have emitted : Quiet V b (({ m with store := t } : Machine P).emit st.id
        (evs.map RowEvent.toEvKind)) := by
      obtain ⟨os, eq⟩ := FrameReads.noteClaims_objects (RowEvent.accesses evs)
        (({ m with store := t } : Machine P).emit st.id (evs.map RowEvent.toEvKind))
      rw [eq] at quiet₁
      exact quiet₁
    exact emitted.new ⟨opened.record, opened.old⟩ (List.mem_map.mpr ⟨_, hv, rfl⟩)
  exact ⟨opened.goes step, free⟩

/-- A step whose events touch none of `V` is taken alike from a machine that
differs at `V` alone, with the same effects, and leaves the machines so. `loose`
is of a strand's first activation, whose return asks that it holds nothing to
release. -/
theorem stepAlikeLoose [Code C P] [RecordFree C P] {c : C} {env : Env} {m₁ : Machine P} {es : List Effect} (h : Vary mask V ks ls m n)
    (raw : stepStrand c env m s = .next m₁ es) (bare : m.unrecorded = m) (inv : Inv m)
    (binds : ∀ r, V r = true → ∃ act x, r = .binding act x)
    (began : ∀ act x, V (.binding act x) = true → act ∈ m.store.acts)
    (guards : ∀ st o hd seen next, m.strand? s = some st → st.mode = .atomic o hd seen next → hd.words = [])
    (loose : ∀ st f, m.strand? s = some st → st.frames = [f] → Loose (ks ++ ls) st f.act)
    (quiet : Quiet V m.trace.size m₁)
    (live : ∀ act x, V (.binding act x) = true → act ∈ m₁.store.acts)
    (inOrder : ∀ o k, env.overlap o k = false) :
    ∃ n₁, stepStrand c env n s = .next n₁ es ∧ Vary mask V ks ls m₁ n₁ := by
  have opened : Open m.trace.size m := ⟨inv.record, Nat.le_refl _⟩
  obtain ⟨running, ⟨st, found, active⟩, room⟩ := stepStrand_next_shape raw
  have running' : n.ended = none := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact running
  have room' : n.exhausted env = false := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact room
  have found' := (h.strand s).trans found
  have hid : st.id = s := StepWalk.found_id found
  cases owed : st.pending with
  | cons p rest =>
    rw [stepStrand_pending running found active room owed] at raw
    rw [stepStrand_pending running' found' active room' owed]
    exact owedAlike h raw opened quiet binds live
  | nil =>
    by_cases run : st.mode = .run
    · have noneM := Machine.bare_members bare
      have noneN : n.memberWindows = [] := by
        obtain ⟨_, rfl, _⟩ := h.out
        exact noneM
      have windows := Machine.bare_strand bare found
      have here : stepStrand c env m s = rowStep c env m { st with steps := st.steps + 1 } := by
        simp only [stepStrand, running, found, active, room, owed, run, Bool.false_eq_true, ↓reduceIte]
      have next : stepStrand c env n s = rowStep c env n { st with steps := st.steps + 1 } := by
        simp only [stepStrand, running', found', active, room', owed, run, Bool.false_eq_true, ↓reduceIte]
      rw [here] at raw
      rw [next]
      cases frames : st.frames with
      | nil =>
        unfold rowStep at raw
        split at raw
        · cases raw
        · rename_i eq
          cases frames.symm.trans eq
      | cons f fs =>
        cases row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | stuck why =>
          rw [rowStep_stuck (st := { st with steps := st.steps + 1 }) frames row] at raw
          cases raw
        | ok t evs ctl =>
          rw [rowStep_ok noneM (st := { st with steps := st.steps + 1 }) windows frames row] at raw
          obtain ⟨opened', free⟩ := rowFree found active run owed frames row rfl raw opened quiet
          obtain ⟨u, row', al⟩ := h.store.row _ row free
          rw [← frames, rowStep_ok noneN (st := { st with steps := st.steps + 1 }) windows frames row']
          have base := ((h.withStore al).emit st.id (evs.map RowEvent.toEvKind)).claims (RowEvent.accesses evs)
          refine controlAlike base raw opened' quiet binds ?_ live ?_ inOrder
          · have counts : ((({ m with store := t } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims
                (RowEvent.accesses evs)).counts f.origin = m.counts f.origin := by
              rw [Strands.noteClaims_counts, StepWalk.counts_emit] <;> rfl
            constructor
            · intro j le
              rw [counts] at le
              refine away_of_ended began fun mem => ?_
              exact absurd (inv.acts _ mem).1 (Nat.not_lt.mpr le)
            · intro j le
              rw [counts] at le
              refine away_of_ended began fun mem => ?_
              exact absurd ((inv.acts _ mem).2 f.origin j (List.prefix_refl _)) (Nat.not_lt.mpr le)
          · rintro rfl
            exact loose st f found frames
    simp only [stepStrand, running, found, active, room, Bool.false_eq_true, ↓reduceIte] at raw
    simp only [stepStrand, running', found', active, room', Bool.false_eq_true, ↓reduceIte]
    cases mode : st.mode <;> simp only [owed, mode] at raw ⊢
    case run => exact absurd mode run
    case joining ids cells next =>
      have waits : waitingAtJoin n ids = waitingAtJoin m ids := by
        unfold waitingAtJoin
        simp only [h.strand]
      rw [waits]
      split at raw <;> try contradiction
      rename_i done
      split at raw <;> try contradiction
      rename_i m₂ reduced
      split at raw <;> try contradiction
      rename_i m₃ joined
      cases raw
      have rec₁ : Open m.trace.size (m.emit s (ids.map EvKind.join)) := opened.goes ((Goes.refl _).emit _ _)
      have rec₂ := rec₁.goes ((Goes.refl _).reduceAll reduced)
      have rec₃ := rec₂.goes ((Goes.refl _).results joined)
      have quiet₃ : Quiet V m.trace.size m₃ := Quiet.back
        (m := m₃.emit s ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₃))) quiet
        ((Goes.refl _).emit _ _) rec₃
      have quiet₂ := quiet₃.back ((Goes.refl _).results joined) rec₂
      have gone : ∀ act ∈ ids.map fun i => ((i, 0) : ActId), Away V act := by
        intro act mem
        refine away_of_ended live ?_
        have out : ∀ (acts : List ActId) (t : Store), act ∈ acts → act ∉ (acts.foldl Store.dropActivation t).acts := by
          intro acts
          induction acts with
          | nil => exact fun _ h => absurd h List.not_mem_nil
          | cons x xs ih =>
            intro t mem there
            rcases List.mem_cons.mp mem with rfl | mem
            · have less : ∀ (ys : List ActId) (v : Store),
                  act ∈ (ys.foldl Store.dropActivation v).acts → act ∈ v.acts := by
                intro ys
                induction ys with
                | nil => exact fun _ h => h
                | cons z zs ihz => exact fun v h => (mem_drop.mp (ihz _ h)).1
              exact (mem_drop.mp (less xs _ there)).2 rfl
            · exact ih _ mem there
        exact out _ _ mem
      obtain ⟨n₂, e₂, h₂⟩ := (h.emit s (ids.map EvKind.join)).reduceAll reduced rec₁ quiet₂ gone
      obtain ⟨n₃, e₃, h₃⟩ := h₂.results joined rec₂ quiet₃
      have ends : (ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd n₃) =
          (ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₃) := by
        rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun act mem => h₃.ends (gone act mem)]
      simp only [e₂, e₃, ends]
      exact ⟨_, rfl, ((h₃.emit _ _).drops gone).setStrand _⟩
    case host k dest ws next produced =>
      split at raw <;> try contradiction
      rename_i v
      split at raw <;> try contradiction
      rename_i m₂ first
      cases raw
      have rec₁ : Open m.trace.size (m.emit s [.hostResume k]) := opened.goes ((Goes.refl _).emit _ _)
      obtain ⟨n₂, e₂, h₂⟩ := (h.emit s [.hostResume k]).write first (Quiet.write (m' := m₂) quiet first rec₁)
      simp only [e₂]
      exact ⟨_, rfl, h₂.setStrand _⟩
    case atomic o hd seen next =>
      have none_ := guards st o hd seen next found mode
      simp only [atomicStep, none_, List.getElem?_nil] at raw ⊢
      rw [h.strands]
      split at raw <;> try contradiction
      rename_i alone
      rw [ite_eq_right alone]
      split at raw
      · contradiction
      · rename_i reads test
        cases raw
        have free : ∀ a ∈ reads, V a.place.root = false := fun a ha =>
          Quiet.new (m := m) (y := st.id) quiet opened
            (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
        simp only [h.store.test _ test free]
        exact ⟨_, rfl, (h.emit _ _).setStrand _⟩
      · simp at raw

/-- `stepAlikeLoose` where the bindings of `V` in a strand's first activation are
copies it accumulates into. -/
theorem stepAlike [Code C P] [RecordFree C P] {c : C} {env : Env} {m₁ : Machine P} {es : List Effect} (h : Vary mask V ks ls m n)
    (raw : stepStrand c env m s = .next m₁ es) (bare : m.unrecorded = m) (inv : Inv m) (fits : Fits V m s)
    (quiet : Quiet V m.trace.size m₁)
    (live : ∀ act x, V (.binding act x) = true → act ∈ m₁.store.acts)
    (inOrder : ∀ o k, env.overlap o k = false) :
    ∃ n₁, stepStrand c env n s = .next n₁ es ∧ Vary mask V ks ls m₁ n₁ :=
  stepAlikeLoose h raw bare inv fits.binds fits.begun fits.guards
    (fun st f found frames => (fits.copies st f found frames).loose h.store) quiet live inOrder

end Varied
end Kernel
