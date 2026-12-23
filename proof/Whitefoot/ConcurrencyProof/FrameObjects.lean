import Whitefoot.ConcurrencyProof.FrameSample
import Whitefoot.ConcurrencyProof.StepSquare

/-!
# The frame of reads at the class of objects: block F2 of part L12's proofs (#1859)

`frameRepeatsObjects` proves `FrameRepeatsObjects`: a step of the class of
objects is taken alike from every machine that agrees on what it reads. The
class holds the row that creates an object, shares one, closes a handle,
exits a scope, or begins or ends an atomic statement; the release, the end of
life and the drop of a replaced activation that a strand owes; and each step
of a begun statement: a read of a guard's word, the point, and the return to
the guard's words where a claim made its test out of date (`sourceClass`,
`ConcurrencyLemmas.lean`).

Each step is built at both machines side by side. `FrameSample.Pair` keeps
what the two compare of their stores, strands and events. These steps also
read objects' records, so `Twin` adds, at each object the step's events name,
what `ReadsAgree` compares of it, and keeps it while the step ends or adds
handles. `Goes` says of an operation that it goes the same way from both,
wherever the two agree at the places and objects its events name; the
operations of one step compose (`Goes.comp`). `repeats_from` gives the whole
conclusion of the frame of reads for a step so built. The share is
`repeats_share` of `FrameSample.lean`.

It takes no premise. The plan of part L12's proofs is
`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7.
-/

namespace Kernel
namespace FrameObjects

open FrameStep FrameReads FrameSample StorePut

variable {C P : Type} {m n m' m₁ n₁ a b : Machine P} {s y o : StrandId} {ks new new' : List EvKind}

/-! ## The objects of a machine -/

/-- What `ReadsAgree` compares of the record of an object a step uses. -/
def face (ob : Obj) : ObjKind × Bool × Nat := (ob.kind, ob.live, ob.handles)

theorem emit_objects (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).objects = m.objects := by
  unfold Machine.emit
  split <;> rfl

theorem emit_walks (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).walks = m.walks := by
  unfold Machine.emit
  split <;> rfl

theorem walk?_emit (m : Machine P) (y : StrandId) (ks : List EvKind) (x : ObjId) :
    (m.emit y ks).walk? x = m.walk? x := by
  unfold Machine.walk?
  rw [emit_walks]

theorem setObj_walk? (m : Machine P) (x : ObjId) (v : Obj) (z : ObjId) : (m.setObj x v).walk? z = m.walk? z := rfl

theorem setObj_store (m : Machine P) (x : ObjId) (v : Obj) : (m.setObj x v).store = m.store := rfl

/-! ## Two steps side by side, with the objects they name -/

/-- The places, activations and objects at which two steps are compared:
`used` are the objects whose whole face is, `added` those of which only
whether a handle is left. -/
structure Scope where
  place : Place → Prop
  act : ActId → Prop
  used : ObjId → Prop
  added : ObjId → Prop

/-- Two steps built side by side (`Pair`) that agree on the objects they
name, the strand `y` still there and no member added. -/
structure Twin (S : Scope) (y o : StrandId) (a b : Machine P) (ks : List EvKind) (m n : Machine P) : Prop where
  pair : Pair S.place S.act (· = y) o a b ks m n
  used : ∀ x, S.used x → (m.obj? x).map face = (n.obj? x).map face ∧ m.walk? x = n.walk? x
  added : ∀ x, S.added x → (m.obj? x).map (·.handles == 0) = (n.obj? x).map (·.handles == 0)
  here : (m.strand? y).isSome = true
  membersL : m.members = a.members
  membersR : n.members = b.members

namespace Twin

variable {S : Scope}

/-- An operation that changes no object, strand or member. -/
theorem next (h : Twin S y o a b ks m n) (p : Pair S.place S.act (· = y) o a b new m₁ n₁)
    (ol : m₁.objects = m.objects) (or : n₁.objects = n.objects) (wl : m₁.walks = m.walks)
    (wr : n₁.walks = n.walks) (sl : m₁.strands = m.strands) (ml : m₁.members = m.members)
    (mr : n₁.members = n.members) : Twin S y o a b new m₁ n₁ := by
  refine ⟨p, fun x hx => ?_, fun x hx => ?_, ?_, ml.trans h.membersL, mr.trans h.membersR⟩
  · have g := h.used x hx
    unfold Machine.obj? Machine.walk? at g ⊢
    rw [ol, or, wl, wr]
    exact g
  · have g := h.added x hx
    unfold Machine.obj? at g ⊢
    rw [ol, or]
    exact g
  · have g := h.here
    unfold Machine.strand? at g ⊢
    rw [sl]
    exact g

theorem emit (h : Twin S y o a b ks m n) (new : List EvKind) :
    Twin S y o a b (ks ++ new) (m.emit y new) (n.emit y new) :=
  h.next (h.pair.emit (y := y) rfl new) (emit_objects _ _ _) (emit_objects _ _ _) (emit_walks _ _ _)
    (emit_walks _ _ _) (Machine.emit_strands _ _ _) (emit_members _ _ _) (emit_members _ _ _)

/-- Events after a change of the stores that keeps every agreement. -/
theorem stores (h : Twin S y o a b ks m n) {t u : Store} (ta : t.acts = m.store.acts) (ua : u.acts = n.store.acts)
    (keep : ∀ q, Reads m.store n.store q → Reads t u q) (new : List EvKind) :
    Twin S y o a b (ks ++ new) (({ m with store := t } : Machine P).emit y new)
      (({ n with store := u } : Machine P).emit y new) :=
  h.next ((h.pair.silent (h.pair.agree.stores ta ua keep) rfl rfl).emit (y := y) rfl new) (emit_objects _ _ _)
    (emit_objects _ _ _) (emit_walks _ _ _) (emit_walks _ _ _) (Machine.emit_strands _ _ _) (emit_members _ _ _)
    (emit_members _ _ _)

theorem setCounts (h : Twin S y o a b ks m n) (k : Counts) :
    Twin S y o a b ks (m.setCounts o k) (n.setCounts o k) :=
  h.next (h.pair.silent (h.pair.agree.setCounts k) rfl rfl) rfl rfl rfl rfl rfl rfl rfl

theorem setStrand (h : Twin S y o a b ks m n) (x : Strand P) (hx : x.id = y) :
    Twin S y o a b ks (m.setStrand x) (n.setStrand x) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h.here
  refine ⟨h.pair.setStrand x hx (by rw [hx]; exact h.here), h.used, h.added, ?_, h.membersL, h.membersR⟩
  rw [strand?_setStrand_self m hx hz]
  rfl

/-- An object's record changes at both, to records alike in what the two
compare of it. -/
theorem setObj (h : Twin S y o a b ks m n) (x : ObjId) (v w : Obj) (used : S.used x → face v = face w)
    (added : S.added x → (v.handles == 0) = (w.handles == 0)) :
    Twin S y o a b ks (m.setObj x v) (n.setObj x w) := by
  refine ⟨h.pair.silent (h.pair.agree.setObj x v w) rfl rfl, fun z hz => ⟨?_, (h.used z hz).2⟩, fun z hz => ?_,
    h.here, h.membersL, h.membersR⟩
  · have g := (h.used z hz).1
    by_cases e : z = x
    · subst e
      rw [ChildWalk.obj?_setObj_self, ChildWalk.obj?_setObj_self]
      cases hm : m.obj? z <;> cases hn : n.obj? z <;> rw [hm, hn] at g
      · rfl
      · cases g
      · cases g
      · exact congrArg some (used hz)
    · rw [obj?_setObj_other m v e, obj?_setObj_other n w e]
      exact g
  · have g := h.added z hz
    by_cases e : z = x
    · subst e
      rw [ChildWalk.obj?_setObj_self, ChildWalk.obj?_setObj_self]
      cases hm : m.obj? z <;> cases hn : n.obj? z <;> rw [hm, hn] at g
      · rfl
      · cases g
      · cases g
      · exact congrArg some (added hz)
    · rw [obj?_setObj_other m v e, obj?_setObj_other n w e]
      exact g

/-- A machine beside itself. -/
theorem self (hr : m.record = true) (here : (m.strand? y).isSome = true) (o : StrandId) :
    Twin ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩ y o m m [] m m :=
  ⟨Pair.self hr _ o, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, here, rfl, rfl⟩

end Twin

/-- Whether the step from `m` to `m'` makes an event that uses the object,
`adds` where the event only adds a handle. -/
def Uses (m m' : Machine P) (adds : Bool) (x : ObjId) : Prop :=
  ∃ e ∈ stepEvents m m', e.kind.objectUse = some (x, adds)

/-- What two machines are compared at for the step of `s` from `m` to `m'`
(`ReadsAgree`). -/
def scopeOf (m m' : Machine P) (s : StrandId) : Scope :=
  ⟨Named m m', (· ∈ m.stepActs m' s), Uses m m' false, Uses m m' true⟩

theorem Twin.start {env : Env} (im : Inv m) (inn : Inv n) (here : (m.strand? s).isSome = true)
    (ag : ReadsAgree env m n m' s) : Twin (scopeOf m m' s) s (m.originOf s) m n [] m n :=
  ⟨Pair.start im inn ag, fun x ⟨e, he, k⟩ => ⟨(ag.used e he x k).1.symm, (ag.used e he x k).2.symm⟩,
    fun x ⟨e, he, k⟩ => (ag.added e he x k).symm, here, rfl, rfl⟩

/-! ## An operation that goes the same way from both -/

/-- The two steps are compared at every place and object the events name. -/
structure Covers (S : Scope) (new : List EvKind) : Prop where
  place : ∀ x, EvKind.access x ∈ new → S.place x.place
  used : ∀ k ∈ new, ∀ x, k.objectUse = some (x, false) → S.used x
  added : ∀ k ∈ new, ∀ x, k.objectUse = some (x, true) → S.added x

theorem Covers.of {S : Scope} (h : Covers S new) (sub : ∀ k ∈ new', k ∈ new) : Covers S new' :=
  ⟨fun x hx => h.place x (sub _ hx), fun k hk => h.used k (sub _ hk), fun k hk => h.added k (sub _ hk)⟩

/-- An operation takes `m` to `m'` with the events `new`, and wherever two
steps built so far are compared at what those events name, it takes `n` to
some `n'` with `R n n'`, the two still in agreement. -/
def Goes (y o : StrandId) (new : List EvKind) (m m' : Machine P) (R : Machine P → Machine P → Prop) : Prop :=
  ∀ (S : Scope) (a b : Machine P) (ks : List EvKind) (n : Machine P), Covers S new → Twin S y o a b ks m n →
    ∃ n', R n n' ∧ Twin S y o a b (ks ++ new) m' n'

/-- The same of the first operation of a step. -/
def Begins (y o : StrandId) (new : List EvKind) (m m' : Machine P) (R : Machine P → Machine P → Prop) : Prop :=
  ∀ (S : Scope) (n : Machine P), Covers S new → Twin S y o m n [] m n → ∃ n', R n n' ∧ Twin S y o m n new m' n'

variable {R R' : Machine P → Machine P → Prop}

theorem Goes.begins (h : Goes y o new m m' R) : Begins y o new m m' R :=
  fun S n cov t => h S m n [] n cov t

theorem Goes.imp (h : Goes y o new m m' R) (i : ∀ n n', R n n' → R' n n') : Goes y o new m m' R' := by
  intro S a b ks n cov t
  obtain ⟨n', r, t'⟩ := h S a b ks n cov t
  exact ⟨n', i _ _ r, t'⟩

theorem Goes.comp (h : Goes y o new m m₁ R) (h' : Goes y o new' m₁ m' R') :
    Goes y o (new ++ new') m m' fun n n' => ∃ n₁, R n n₁ ∧ R' n₁ n' := by
  intro S a b ks n cov t
  obtain ⟨n₁, r, t₁⟩ := h S a b ks n (cov.of fun _ hk => List.mem_append_left _ hk) t
  obtain ⟨n', r', t'⟩ := h' S a b _ n₁ (cov.of fun _ hk => List.mem_append_right _ hk) t₁
  exact ⟨n', ⟨n₁, r, r'⟩, by rw [← List.append_assoc]; exact t'⟩

theorem Begins.comp (h : Begins y o new m m₁ R) (h' : Goes y o new' m₁ m' R') :
    Begins y o (new ++ new') m m' fun n n' => ∃ n₁, R n n₁ ∧ R' n₁ n' := by
  intro S n cov t
  obtain ⟨n₁, r, t₁⟩ := h S n (cov.of fun _ hk => List.mem_append_left _ hk) t
  obtain ⟨n', r', t'⟩ := h' S m n _ n₁ (cov.of fun _ hk => List.mem_append_right _ hk) t₁
  exact ⟨n', ⟨n₁, r, r'⟩, t'⟩

/-- The strand's record after the operation. -/
theorem Goes.set (h : Goes y o new m m₁ R) (x : Strand P) (hx : x.id = y) :
    Goes y o new m (m₁.setStrand x) fun n n' => ∃ n₁, R n n₁ ∧ n' = n₁.setStrand x := by
  intro S a b ks n cov t
  obtain ⟨n₁, r, t₁⟩ := h S a b ks n cov t
  exact ⟨_, ⟨n₁, r, rfl⟩, t₁.setStrand x hx⟩

/-- The origin's counts after the operation. -/
theorem Goes.count (h : Goes y o new m m₁ R) (k : Counts) :
    Goes y o new m (m₁.setCounts o k) fun n n' => ∃ n₁, R n n₁ ∧ n' = n₁.setCounts o k := by
  intro S a b ks n cov t
  obtain ⟨n₁, r, t₁⟩ := h S a b ks n cov t
  exact ⟨_, ⟨n₁, r, rfl⟩, t₁.setCounts k⟩

/-- The origin's counts are the same before it. -/
theorem Goes.counted (h : Goes y o new m m₁ R) :
    Goes y o new m m₁ fun n n' => R n n' ∧ n.counts o = m.counts o := by
  intro S a b ks n cov t
  obtain ⟨n₁, r, t₁⟩ := h S a b ks n cov t
  exact ⟨n₁, ⟨r, t.pair.agree.counts.symm⟩, t₁⟩

/-- The stores agree before it at the place of an access it makes. -/
theorem Goes.reads (h : Goes y o new m m₁ R) {x : Access} (mem : EvKind.access x ∈ new) :
    Goes y o new m m₁ fun n n' => R n n' ∧ Reads m.store n.store x.place := by
  intro S a b ks n cov t
  obtain ⟨n₁, r, t₁⟩ := h S a b ks n cov t
  exact ⟨n₁, ⟨r, t.pair.agree.places _ (cov.place x mem)⟩, t₁⟩

theorem goes_stay (m : Machine P) : Goes y o [] m m fun n n' => n' = n :=
  fun _ _ _ _ n _ t => ⟨n, rfl, by rw [List.append_nil]; exact t⟩

theorem goes_emit (m : Machine P) (new : List EvKind) :
    Goes y o new m (m.emit y new) fun n n' => n' = n.emit y new :=
  fun _ _ _ _ _ _ t => ⟨_, rfl, t.emit new⟩

/-- An access that puts a value, or none, at its place. -/
theorem goes_put {p : Place} {v : Option Held} {t : Store} {x : Access} (put : m.store.put p v = some t)
    (live : m.store.placeExists p = true) (mem : EvKind.access x ∈ new) (at_ : x.place = p) :
    Goes y o new m (({ m with store := t } : Machine P).emit y new) fun n n' =>
      Reads m.store n.store p ∧ ∃ u, n.store.put p v = some u ∧ n' = ({ n with store := u } : Machine P).emit y new := by
  intro S a b ks n cov h
  have same := h.pair.agree.places p (by rw [← at_]; exact cov.place x mem)
  have live' : n.store.placeExists p = true := by rw [← same.exist]; exact live
  obtain ⟨u, put'⟩ := put_reads same put live'
  exact ⟨_, ⟨same, u, put', rfl⟩,
    h.stores (put_acts put) (put_acts put') (fun q hq => hq.put put put' live live') new⟩

/-- An event that uses an object, with a change of its record that what the
two compare of it decides. -/
theorem goes_touch {x : ObjId} {ob : Obj} {k : EvKind} (hm : m.obj? x = some ob)
    (use : k.objectUse = some (x, false)) (change : Obj → Obj)
    (keep : ∀ v w, face v = face w → face (change v) = face (change w)) :
    Goes y o [k] m ((m.setObj x (change ob)).emit y [k]) fun n n' => ∃ ob', n.obj? x = some ob' ∧
      face ob' = face ob ∧ n.walk? x = m.walk? x ∧ n' = (n.setObj x (change ob')).emit y [k] := by
  intro S a b ks n cov h
  obtain ⟨same, walk⟩ := h.used x (cov.used k List.mem_cons_self x use)
  rw [hm] at same
  cases hn : n.obj? x with
  | none =>
    rw [hn] at same
    cases same
  | some ob' =>
    rw [hn] at same
    have eq : face ob = face ob' := Option.some.inj same
    have eq' := keep _ _ eq
    exact ⟨_, ⟨ob', hn, eq.symm, walk.symm, rfl⟩,
      (h.setObj x _ _ (fun _ => eq') fun _ => congrArg (fun f => f.2.2 == 0) eq').emit [k]⟩

/-! ## The ends of handles -/

/-- The record of an object one of whose handles has ended. -/
def less (ob : Obj) : Obj := { ob with handles := ob.handles - 1, ended := ob.ended + 1 }

/-- What the end of a handle of an object of kind `k` that had `h` owes. -/
def owed (x : ObjId) (r : Option Place) (k : ObjKind) (h : Nat) : List Pending :=
  if (h - 1 == 0) = true then [.endOfLife x (if (k == .shared) = true then r else none)] else []

theorem endHandle_shape {x : ObjId} {r : Option Place} {ob : Obj} (hm : m.obj? x = some ob)
    (some_ : (ob.handles == 0) = false) :
    endHandle m y x r = .ok ((m.setObj x (less ob)).emit y [.handleEnd x], owed x r ob.kind ob.handles) := by
  simp only [endHandle, hm, some_, Bool.false_eq_true, ↓reduceIte, owed, less]
  by_cases last : (ob.handles - 1 == 0) = true
  · simp only [last, ↓reduceIte]
  · simp only [last, Bool.false_eq_true, ↓reduceIte]

theorem goes_endHandle {x : ObjId} {r : Option Place} {q : List Pending} (ok : endHandle m y x r = .ok (m', q)) :
    Goes y o [.handleEnd x] m m' fun n n' => endHandle n y x r = .ok (n', q) := by
  cases hm : m.obj? x with
  | none => simp [endHandle, hm] at ok
  | some ob =>
    cases zero : ob.handles == 0 with
    | true =>
      simp only [endHandle, hm, zero, ↓reduceIte] at ok
      cases ok
    | false =>
      rw [endHandle_shape hm zero] at ok
      cases ok
      refine (goes_touch hm rfl less fun v w e => ?_).imp ?_
      · unfold face less at *
        simp only [Prod.mk.injEq] at e ⊢
        exact ⟨e.1, e.2.1, by rw [e.2.2]⟩
      · rintro n n' ⟨ob', hn, e, _, rfl⟩
        unfold face at e
        simp only [Prod.mk.injEq] at e
        rw [endHandle_shape hn (by rw [e.2.2]; exact zero), e.1, e.2.2]

theorem goes_endHandles : ∀ (xs : List ObjId) {m m' : Machine P} {q : List Pending},
    endHandles m y xs = .ok (m', q) →
      Goes y o (xs.map .handleEnd) m m' fun n n' => endHandles n y xs = .ok (n', q)
  | [], m, m', q, ok => by
    cases ok
    refine (goes_stay m).imp ?_
    rintro n n' rfl
    rfl
  | x :: xs, m, m', q, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i m₁ p₁ first
    split at ok <;> try contradiction
    rename_i m₂ p₂ rest
    cases ok
    refine ((goes_endHandle first).comp (goes_endHandles xs rest)).imp ?_
    rintro n n' ⟨n₁, e, e'⟩
    simp only [endHandles, e, e']

theorem goes_complete : ∀ (xs : List ObjId) {m m' : Machine P} {q : List Pending},
    completeStatement m y xs = .ok (m', q) →
      Goes y o (xs.flatMap fun x => [.atomicEnd x, .handleEnd x]) m m' fun n n' =>
        completeStatement n y xs = .ok (n', q)
  | [], m, m', q, ok => by
    cases ok
    refine (goes_stay m).imp ?_
    rintro n n' rfl
    rfl
  | x :: xs, m, m', q, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i m₁ p₁ first
    split at ok <;> try contradiction
    rename_i m₂ p₂ rest
    cases ok
    refine (((goes_emit m [.atomicEnd x]).comp (goes_endHandle first)).comp (goes_complete xs rest)).imp ?_
    rintro n n' ⟨n₁, ⟨_, rfl, e⟩, e'⟩
    simp only [completeStatement, e, e']

theorem ends_plain {xs : List ObjId} : ∀ k ∈ xs.map EvKind.handleEnd, Plain k := by
  intro k hk
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
  exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-- Events none of which creates an object or starts a strand. -/
theorem plain_cons {k : EvKind} (h : Plain k) (h' : ∀ k ∈ new, Plain k) : ∀ x ∈ k :: new, Plain x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact h' x hx

theorem plain_none : ∀ k ∈ ([] : List EvKind), Plain k := fun _ h => absurd h List.not_mem_nil

theorem plain_both (h : ∀ k ∈ new, Plain k) (h' : ∀ k ∈ new', Plain k) : ∀ k ∈ new ++ new', Plain k :=
  fun k hk => (List.mem_append.mp hk).elim (h k) (h' k)

theorem plain_access (x : Access) : Plain (.access x) := ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-! ## A release and a close -/

/-- A place that holds a value exists. -/
theorem exists_of_get {t : Store} (bound : FrameStep.Bound t) {p : Place} {h : Held} (g : t.get? p = some h) :
    t.placeExists p = true := by
  have root : ∀ r, (t.root? r).isSome = true → t.rootExists r = true := by
    intro r hr
    cases r with
    | binding act name => exact List.contains_iff_mem.mpr (bound act name hr)
    | _ => rfl
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    have e : t.root? r = some h := g
    have live := root r (by rw [e]; rfl)
    simp [Store.placeExists, live]
  | cons i l =>
    cases h with
    | owned v => exact (rel_placeExists_of_get root g).1
    | ref =>
      exfalso
      simp only [Store.get?] at g
      cases hr : t.root? r with
      | none => simp [hr] at g
      | some z => cases z <;> simp [hr] at g
    | range =>
      exfalso
      simp only [Store.get?] at g
      cases hr : t.root? r with
      | none => simp [hr] at g
      | some z => cases z <;> simp [hr] at g

theorem goes_release {walk : Owned → List ObjId} {p : Place} {q : List Pending} (bound : FrameStep.Bound m.store)
    (ok : release walk m y p = .ok (m', q)) :
    ∃ new, (∀ k ∈ new, Plain k) ∧
      Goes y o new m m' fun n n' => release walk n y p = .ok (n', q) ∧ n.store.get? p = m.store.get? p := by
  have parts : ∃ h t, m.store.get? p = some h ∧ m.store.put p none = some t := by
    cases hg : m.store.get? p with
    | none => simp [release, hg] at ok
    | some h =>
      cases hp : m.store.put p none with
      | none => simp [release, hg, hp] at ok
      | some t => exact ⟨h, t, rfl, rfl⟩
  obtain ⟨h, t, hg, hp⟩ := parts
  have first := goes_put (y := y) (o := o) (new := [.access { kind := .consume, place := p }]) hp
    (exists_of_get bound hg) List.mem_cons_self rfl
  have one : ∀ k ∈ [EvKind.access { kind := .consume, place := p }], Plain k :=
    plain_cons (plain_access _) plain_none
  cases h with
  | ref _ _ =>
    simp only [release, hg, hp] at ok
    cases ok
    refine ⟨_, one, first.imp ?_⟩
    rintro n n' ⟨same, u, put, rfl⟩
    have g := same.get.symm.trans hg
    exact ⟨by simp only [release, g, put], same.get.symm⟩
  | range _ _ _ =>
    simp only [release, hg, hp] at ok
    cases ok
    refine ⟨_, one, first.imp ?_⟩
    rintro n n' ⟨same, u, put, rfl⟩
    have g := same.get.symm.trans hg
    exact ⟨by simp only [release, g, put], same.get.symm⟩
  | owned v =>
    by_cases no : (v.allocations == 0) = true
    · simp only [release, hg, hp, no, ↓reduceIte] at ok
      refine ⟨_, plain_both one ends_plain, (first.comp (goes_endHandles _ ok)).imp ?_⟩
      rintro n n' ⟨n₁, ⟨same, u, put, rfl⟩, e⟩
      have g := same.get.symm.trans hg
      exact ⟨by simp only [release, g, put, no, ↓reduceIte]; exact e, same.get.symm⟩
    · simp only [release, hg, hp, no, Bool.false_eq_true, ↓reduceIte] at ok
      refine ⟨_, plain_both one (plain_both (plain_cons ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩ plain_none)
        ends_plain), (first.comp ((goes_emit _ [.free v.allocations]).comp (goes_endHandles _ ok))).imp ?_⟩
      rintro n n' ⟨n₁, ⟨same, u, put, rfl⟩, _, rfl, e⟩
      have g := same.get.symm.trans hg
      exact ⟨by simp only [release, g, put, no, Bool.false_eq_true, ↓reduceIte]; exact e, same.get.symm⟩

theorem goes_close {hs : List ObjId} {hd dest : Place} {q : List Pending}
    (ok : close m y hs hd dest = .ok (m', q)) :
    ∃ new, (∀ k ∈ new, Plain k) ∧ Goes y o new m m' fun n n' =>
      close n y hs hd dest = .ok (n', q) ∧ n.store.get? hd = m.store.get? hd := by
  simp only [close] at ok
  split at ok <;> try contradiction
  rename_i x t defined admits get put
  have first := goes_put (y := y) (o := o)
    (new := [.access { kind := .consume, place := hd }, .close x]) put (defined_exists defined) List.mem_cons_self rfl
  refine ⟨_, plain_both (plain_cons (plain_access _)
    (plain_cons ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩ plain_none))
    (plain_cons ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩ plain_none),
    (first.comp (goes_endHandle ok)).imp ?_⟩
  rintro n n' ⟨n₁, ⟨same, u, put', rfl⟩, e⟩
  have g := same.get.symm.trans get
  have d := same.defined (acc := { kind := .consume, place := hd }) defined
  exact ⟨by simp only [close, d, admits, g, put']; exact e, same.get.symm⟩

/-! ## An end of life -/

/-- The record of an object whose life has ended. -/
def dead (ob : Obj) : Obj := { ob with live := false }

theorem face_dead (v w : Obj) (e : face v = face w) : face (dead v) = face (dead w) := by
  unfold face dead at *
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨e.1, trivial, e.2.2⟩

theorem life_none {x : ObjId} {ob : Obj} {w : Owned → List ObjId} (hm : m.obj? x = some ob) (live : ob.live = true)
    (hw : m.walk? x = some w) : endOfLife m y x none =
      .ok ((m.setObj x (dead ob)).emit y [.endOfLife x false], [.release ⟨ob.kind.root x, []⟩ w]) := by
  simp only [endOfLife, hm, live, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, walk?_emit,
    setObj_walk?, hw, dead]

theorem life_some {x : ObjId} {ob : Obj} {r : Place} {v : Held} {t : Store} (hm : m.obj? x = some ob)
    (live : ob.live = true) (ex : m.store.placeExists r = true)
    (get : m.store.get? ⟨ob.kind.root x, []⟩ = some v)
    (put : (m.store.setRoot (ob.kind.root x) none).put r (some v) = some t) : endOfLife m y x (some r) =
      .ok (({ (m.setObj x (dead ob)).emit y [.endOfLife x true] with store := t } : Machine P).emit y
        [.access { kind := .consume, place := ⟨ob.kind.root x, []⟩ }, .access { kind := .write, place := r }], []) := by
  simp only [endOfLife, hm, live, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, emit_store,
    setObj_store, ex, get, put, dead]

theorem root_there {root : Root} (no : ∀ act name, root ≠ .binding act name) (u : Store) :
    u.placeExists ⟨root, []⟩ = true := by
  cases root with
  | binding act name => exact absurd rfl (no act name)
  | _ => simp [Store.placeExists, Store.rootExists]

theorem kind_root (k : ObjKind) (x : ObjId) : ∀ act name, k.root x ≠ .binding act name := by
  intro act name e
  cases k <;> cases e

/-- A state moves from its root to the place a close gives it. -/
theorem goes_move {root : Root} (no : ∀ act name, root ≠ .binding act name) {r : Place} {v : Held} {t : Store}
    (get : m.store.get? ⟨root, []⟩ = some v) (ex : m.store.placeExists r = true)
    (put : (m.store.setRoot root none).put r (some v) = some t) :
    Goes y o [.access { kind := .consume, place := ⟨root, []⟩ }, .access { kind := .write, place := r }] m
      (({ m with store := t } : Machine P).emit y
        [.access { kind := .consume, place := ⟨root, []⟩ }, .access { kind := .write, place := r }])
      fun n n' => n.store.placeExists r = true ∧ n.store.get? ⟨root, []⟩ = some v ∧
        ∃ u, (n.store.setRoot root none).put r (some v) = some u ∧
          n' = ({ n with store := u } : Machine P).emit y
            [.access { kind := .consume, place := ⟨root, []⟩ }, .access { kind := .write, place := r }] := by
  intro S a b ks n cov h
  have atRoot := h.pair.agree.places ⟨root, []⟩ (cov.place { kind := .consume, place := ⟨root, []⟩ } List.mem_cons_self)
  have atR := h.pair.agree.places r
    (cov.place { kind := .write, place := r } (List.mem_cons_of_mem _ List.mem_cons_self))
  have keep : ∀ q, Reads m.store n.store q → Reads (m.store.setRoot root none) (n.store.setRoot root none) q :=
    fun q hq => hq.put (p := ⟨root, []⟩) (x := none) rfl rfl (root_there no _) (root_there no _)
  have stay : (m.store.setRoot root none).placeExists r = true := by
    by_cases e : r.root = root
    · obtain ⟨z, l⟩ := r
      have e : z = root := e
      subst e
      cases l with
      | nil => exact root_there no _
      | cons i l =>
        obtain ⟨_, _, _, held, _⟩ := putPart put
        rw [Store.root?_setRoot_self] at held
        cases held
    · rw [(reads_of_root (Store.root?_setRoot_other _ _ e) (rootExists_setRoot _ _ _ _)).exist]
      exact ex
  have stay' : (n.store.setRoot root none).placeExists r = true := by
    rw [← (keep r atR).exist]
    exact stay
  obtain ⟨u, put'⟩ := put_reads (keep r atR) put stay'
  exact ⟨_, ⟨by rw [← atR.exist]; exact ex, atRoot.get.symm.trans get, u, put', rfl⟩,
    h.stores ((put_acts put).trans (setRoot_acts _ _ _)) ((put_acts put').trans (setRoot_acts _ _ _))
      (fun q hq => (keep q hq).put put put' stay stay') _⟩

theorem goes_life {x : ObjId} {r : Option Place} {q : List Pending} (ok : endOfLife m y x r = .ok (m', q)) :
    ∃ new, (∀ k ∈ new, Plain k) ∧ Goes y o new m m' fun n n' => endOfLife n y x r = .ok (n', q) := by
  have plain : ∀ b, Plain (.endOfLife x b) := fun _ => ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  cases hm : m.obj? x with
  | none => simp [endOfLife, hm] at ok
  | some ob =>
    cases live : ob.live with
    | false => simp [endOfLife, hm, live] at ok
    | true =>
      cases r with
      | none =>
        cases hw : m.walk? x with
        | none =>
          simp [endOfLife, hm, live, walk?_emit, setObj_walk?, hw] at ok
        | some w =>
          rw [life_none hm live hw] at ok
          cases ok
          refine ⟨_, plain_cons (plain false) plain_none, (goes_touch hm rfl dead face_dead).imp ?_⟩
          rintro n n' ⟨ob', hn, e, walk, rfl⟩
          have e' := e
          unfold face at e'
          simp only [Prod.mk.injEq] at e'
          rw [life_none hn (e'.2.1.trans live) (walk.trans hw), e'.1]
      | some r =>
        cases ex : m.store.placeExists r with
        | false => simp [endOfLife, hm, live, emit_store, setObj_store, ex] at ok
        | true =>
          cases get : m.store.get? ⟨ob.kind.root x, []⟩ with
          | none => simp [endOfLife, hm, live, emit_store, setObj_store, ex, get] at ok
          | some v =>
            cases put : (m.store.setRoot (ob.kind.root x) none).put r (some v) with
            | none => simp [endOfLife, hm, live, emit_store, setObj_store, ex, get, put] at ok
            | some t =>
              rw [life_some hm live ex get put] at ok
              cases ok
              have move := goes_move (y := y) (o := o) (m := (m.setObj x (dead ob)).emit y [.endOfLife x true])
                (kind_root ob.kind x) (r := r) (v := v) (t := t) (by rw [emit_store]; exact get)
                (by rw [emit_store]; exact ex) (by rw [emit_store]; exact put)
              refine ⟨_, plain_both (plain_cons (plain true) plain_none)
                (plain_cons (plain_access _) (plain_cons (plain_access _) plain_none)),
                ((goes_touch hm rfl dead face_dead).comp move).imp ?_⟩
              rintro n n' ⟨n₁, ⟨ob', hn, e, _, rfl⟩, ex', get', u, put', rfl⟩
              rw [emit_store] at ex' get' put'
              unfold face at e
              simp only [Prod.mk.injEq] at e
              rw [life_some hn (e.2.1.trans live) ex' (by rw [e.1]; exact get') (by rw [e.1]; exact put'), e.1]

/-! ## The beginning of a statement -/

theorem goes_begin {x : ObjId} (ok : beginStatement m y x = .ok m') :
    Goes y o [.atomicBegin x] m m' fun n n' => beginStatement n y x = .ok n' := by
  unfold beginStatement at ok
  split at ok <;> try contradiction
  rename_i ob hm
  split at ok <;> try contradiction
  rename_i some_
  cases ok
  intro S a b ks n cov h
  have same := h.added x (cov.added _ List.mem_cons_self x rfl)
  rw [hm] at same
  cases hn : n.obj? x with
  | none =>
    rw [hn] at same
    cases same
  | some ob' =>
    rw [hn] at same
    have zero : (ob.handles == 0) = (ob'.handles == 0) := Option.some.inj same
    have some' : (ob'.handles != 0) = true := by
      show (!(ob'.handles == 0)) = true
      rw [← zero]
      exact some_
    refine ⟨(n.setObj x { ob' with handles := ob'.handles + 1 }).emit y [.atomicBegin x],
      by simp only [beginStatement, hn, some', ↓reduceIte], (h.setObj x _ _ (fun hx => ?_) fun _ => ?_).emit _⟩
    · have g := (h.used x hx).1
      rw [hm, hn] at g
      have g : face ob = face ob' := Option.some.inj g
      unfold face at g ⊢
      simp only [Prod.mk.injEq] at g ⊢
      exact ⟨g.1, g.2.1, by rw [g.2.2]⟩
    · rfl

/-! ## A creation -/

/-- The machine that holds a new object, its value and its walk. -/
def born (m : Machine P) (i : ObjId) (k : ObjKind) (w : Owned → List ObjId) (v : Owned) : Machine P :=
  { m with store := m.store.setRoot (k.root i) (some (.owned v)),
           objects := m.objects ++ [(i, { kind := k, handles := 1 })],
           walks := m.walks ++ [(i, w)] }

section Born

variable {i : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned}

theorem find?_new {β : Type} (l : List (ObjId × β)) (i : ObjId) (z : β) (x : ObjId) :
    ((l ++ [(i, z)]).find? (·.1 == x)).map (·.2) =
      ((l.find? (·.1 == x)).map (·.2)).or (if i = x then some z else none) := by
  cases hf : l.find? (·.1 == x) with
  | some u =>
    rw [find?_append_some hf]
    rfl
  | none =>
    rw [find?_append_none hf]
    by_cases e : i = x
    · subst e
      simp [List.find?]
    · have miss : (i == x) = false := by simp [e]
      simp [List.find?, miss, e]

theorem born_obj? (x : ObjId) : (born m i k w v).obj? x =
    (m.obj? x).or (if i = x then some { kind := k, handles := 1 } else none) := find?_new _ _ _ _

theorem born_walk? (x : ObjId) : (born m i k w v).walk? x = (m.walk? x).or (if i = x then some w else none) :=
  find?_new _ _ _ _

theorem or_map {α β : Type} (f : α → β) {u u' : Option α} (z : Option α) (h : u.map f = u'.map f) :
    (u.or z).map f = (u'.or z).map f := by
  cases u <;> cases u' <;> simp_all

theorem goes_born :
    Goes y o [.create i, .access { kind := .write, place := ⟨k.root i, []⟩ }] m
      ((born m i k w v).emit y [.create i, .access { kind := .write, place := ⟨k.root i, []⟩ }]) fun n n' =>
        n' = (born n i k w v).emit y [.create i, .access { kind := .write, place := ⟨k.root i, []⟩ }] ∧
          (n.obj? i).map face = (m.obj? i).map face ∧ n.walk? i = m.walk? i := by
  intro S a b ks n cov h
  have mine := h.used i (cov.used _ List.mem_cons_self i rfl)
  have agree := h.pair.agree.stores (t := m.store.setRoot (k.root i) (some (.owned v)))
    (u := n.store.setRoot (k.root i) (some (.owned v))) (setRoot_acts _ _ _) (setRoot_acts _ _ _)
    fun q hq => hq.put (p := ⟨k.root i, []⟩) (x := some (.owned v)) rfl rfl (root_there (kind_root k i) _)
      (root_there (kind_root k i) _)
  have t : Twin S y o a b ks (born m i k w v) (born n i k w v) := by
    refine ⟨h.pair.silent ⟨agree.recordL, agree.recordR, agree.ended, agree.counts, agree.strands, agree.places,
      fun act ha => ⟨(agree.acts act ha).live, (agree.acts act ha).roots, (agree.acts act ha).ended⟩⟩ rfl rfl,
      fun x hx => ⟨?_, ?_⟩, fun x hx => ?_, h.here, h.membersL, h.membersR⟩
    · rw [born_obj?, born_obj?]
      exact or_map _ _ (h.used x hx).1
    · rw [born_walk?, born_walk?, (h.used x hx).2]
    · rw [born_obj?, born_obj?]
      exact or_map _ _ (h.added x hx)
  exact ⟨_, ⟨rfl, mine.1.symm, mine.2.symm⟩, t.emit _⟩

end Born

theorem write_objects {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok m') :
    m'.objects = m.objects ∧ m'.walks = m.walks := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨emit_objects _ _ _, emit_walks _ _ _⟩

theorem goes_write {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok m') :
    Goes y o (written p v) m m' fun n n' => lifecycleWrite n y hs p v = .ok n' := by
  intro S a b ks n cov h
  obtain ⟨t, u, rfl, right, ta, ua, keep⟩ := writeAlike (h.pair.agree.places p
    (cov.place { kind := .write, place := p } (access_mem_ofWrite _ _ _))) ok
  exact ⟨_, right, h.stores ta ua keep _⟩

/-- A creation of an object the machine has not: the two machines hold one
record and one walk of it after. -/
theorem goes_create {hs : List ObjId} {i : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {p : Place}
    (absent : m.obj? i = none) (ok : create m y hs i k w v p = .ok m') :
    ∃ new, (∀ e ∈ new, ∀ t, e ≠ .start t) ∧ (∀ x, EvKind.create x ∈ new → x = i) ∧
      Goes y o new m m' fun n n' => create n y hs i k w v p = .ok n' ∧ n'.obj? i = m'.obj? i ∧
        n'.walk? i = m'.walk? i := by
  have ok : lifecycleWrite ((born m i k w v).emit y [.create i, .access { kind := .write, place := ⟨k.root i, []⟩ }])
      y hs p (.owned (.handle i)) = .ok m' := ok
  refine ⟨_, fun e he t => ?_, fun x hx => ?_, (goes_born.comp (goes_write ok)).imp ?_⟩
  · rintro rfl
    rcases List.mem_append.mp he with h | h
    · simp at h
    · exact (row_plain h).2 t rfl
  · rcases List.mem_append.mp hx with h | h
    · simpa using h
    · exact absurd rfl ((row_plain h).1 x)
  · rintro n n' ⟨n₁, ⟨rfl, face_, walk⟩, right⟩
    obtain ⟨ol, wl⟩ := write_objects ok
    obtain ⟨or_, wr⟩ := write_objects right
    rw [absent] at face_
    have absent' : n.obj? i = none := by
      cases hn : n.obj? i with
      | none => rfl
      | some _ =>
        rw [hn] at face_
        cases face_
    rw [emit_objects] at ol or_
    rw [emit_walks] at wl wr
    refine ⟨right, ?_, ?_⟩
    · have l : m'.obj? i = (born m i k w v).obj? i := by unfold Machine.obj?; rw [ol]
      have r : n'.obj? i = (born n i k w v).obj? i := by unfold Machine.obj?; rw [or_]
      rw [l, r, born_obj?, born_obj?, absent, absent']
    · have l : m'.walk? i = (born m i k w v).walk? i := by unfold Machine.walk?; rw [wl]
      have r : n'.walk? i = (born n i k w v).walk? i := by unfold Machine.walk?; rw [wr]
      rw [l, r, born_walk?, born_walk?, walk]

/-! ## A row -/

theorem afterRow_face (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) (x : ObjId) :
    ((afterRow m y t evs).obj? x).map face = (m.obj? x).map face := by
  unfold afterRow
  rw [noteClaims_keeps face (fun _ _ => rfl), ChildWalk.obj?_emit]
  rfl

theorem afterRow_walk? (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) (x : ObjId) :
    (afterRow m y t evs).walk? x = m.walk? x := by
  unfold afterRow
  obtain ⟨os, e⟩ := noteClaims_objects (RowEvent.accesses evs)
    (({ m with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind))
  rw [e]
  exact walk?_emit _ _ _ _

/-- The accesses of a row, the first operation of its step. -/
theorem begins_row {r : StrandReach} {code : Row P} {t : Store} {evs : List RowEvent} {ctl : Control P}
    (run : execRow r code m.store [] = .ok t evs ctl) :
    Begins y o (evs.map RowEvent.toEvKind) m (afterRow m y t evs) fun n n' =>
      ∃ u, execRow r code n.store [] = .ok u evs ctl ∧ n' = afterRow n y u evs := by
  intro S n cov h
  obtain ⟨u, run', p⟩ := h.pair.row (y := y) rfl run fun x hx => cov.place x (access_kind hx)
  refine ⟨_, ⟨u, run', rfl⟩, p, fun x hx => ?_, fun x hx => ?_, ?_, afterRow_members _ _ _ _, afterRow_members _ _ _ _⟩
  · rw [afterRow_face, afterRow_face, afterRow_walk?, afterRow_walk?]
    exact h.used x hx
  · rw [afterRow_handles, afterRow_handles]
    exact h.added x hx
  · rw [afterRow_strand]
    exact h.here

/-! ## A step built so -/

section Step

variable [Code C P] {c : C} {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {e : List Effect}

theorem hostEvents (t : StepCounts.Tally m m₁ e) :
    ((stepEvents m (commit m₁ e)).filter Event.host).length = e.count .host := by
  obtain ⟨more, tr, _, host, _⟩ := t.events
  have ev : stepEvents m (commit m₁ e) = more := by
    show m₁.trace.toList.drop m.trace.size = more
    rw [tr, ← Array.length_toList, List.drop_left]
  rw [ev, ← List.countP_eq_length_filter, host]

/-- A step built of operations that go the same way from every machine that
agrees at what their events name is taken alike, with the whole conclusion of
the frame of reads. -/
theorem repeats_from (rm : Reaches c env.unordered (Machine.start c) m)
    (rn : Reaches c env.unordered (Machine.start c) n) (here : (m.strand? s).isSome = true)
    (step : stepStrand c env.unordered m s = .next m₁ e) (turn : stepInTurn env.unordered m s e = true)
    (ag : ReadsAgree env.unordered m n (commit m₁ e) s) (goes : Begins s (m.originOf s) new m m₁ R)
    (starts : ∀ k ∈ new, ∀ t, k ≠ .start t)
    (made : ∀ x, EvKind.create x ∈ new → ∀ n₁, R n n₁ → n₁.obj? x = m₁.obj? x ∧ n₁.walk? x = m₁.walk? x)
    (again : (stepEvents m (commit m₁ e)).map (·.kind) = new → ∀ n₁, R n n₁ →
      stepStrand c env.unordered n s = .next n₁ e) :
    Repeats c env m (commit m₁ e) n (.strand s) := by
  have im := inv_reaches rm (inv_start c)
  have inn := inv_reaches rn (inv_start c)
  obtain ⟨_, _, own⟩ := goes _ m ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    (Twin.self im.record here _)
  have kinds : (stepEvents m (commit m₁ e)).map (·.kind) = new := own.pair.kinds
  have event : ∀ k ∈ new, ∃ ev ∈ stepEvents m (commit m₁ e), ev.kind = k := fun k hk =>
    List.mem_map.mp (by rw [kinds]; exact hk)
  have cov : Covers (scopeOf m (commit m₁ e) s) new := by
    refine ⟨fun x hx => named_of kinds hx, fun k hk x u => ?_, fun k hk x u => ?_⟩
    · obtain ⟨ev, hv, rfl⟩ := event k hk
      exact ⟨ev, hv, u⟩
    · obtain ⟨ev, hv, rfl⟩ := event k hk
      exact ⟨ev, hv, u⟩
  obtain ⟨n₁, r, t⟩ := goes _ n cov (Twin.start im inn here ag)
  refine t.pair.repeatsMade rfl (stepAt_of (again kinds n₁ r) (turnAlike (fun i hi => ag.terminates i ?_) turn))
    t.membersL t.membersR (fun x hx => made x hx n₁ r) fun t ht => absurd rfl (starts _ ht t)
  rw [hostEvents (StepCounts.strandTally im.record step)]
  exact hi

/-- What a row's control does goes the same way, and leaves one record and
one walk of each object it creates. -/
def Taken (env : Env) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (ctl : Control P)
    (accs : List Access) (eff : List Effect) (m m₁ : Machine P) (e : List Effect) : Prop :=
  ∃ new, (∀ k ∈ new, ∀ t, k ≠ .start t) ∧ Goes st.id f.origin new m m₁ fun n n₁ =>
    applyControl env.unordered n st f callers ctl accs eff = .next n₁ e ∧
      ∀ x, EvKind.create x ∈ new → n₁.obj? x = m₁.obj? x ∧ n₁.walk? x = m₁.walk? x

/-- A row whose control goes the same way. -/
theorem repeats_control {t : Store} {evs : List RowEvent} {ctl : Control P}
    (rm : Reaches c env.unordered (Machine.start c) m) (rn : Reaches c env.unordered (Machine.start c) n)
    (hs : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .run)
    (top : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl)
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s)
    (goes : ∀ (st : Strand P) (accs : List Access) (eff : List Effect) (m₁ : Machine P) (e : List Effect),
      applyControl env.unordered (afterRow m s t evs) st f callers ctl accs eff = .next m₁ e →
        Taken env st f callers ctl accs eff (afterRow m s t evs) m₁ e) :
    Repeats c env m m' n (.strand s) := by
  obtain ⟨m₁, e, hn, turn, rfl⟩ := stepAt_next step
  obtain ⟨going, ⟨st', hs', active⟩, _⟩ := stepStrand_next_shape hn
  obtain rfl : st = st' := Option.some.inj (hs.symm.trans hs')
  obtain rfl : st.id = s := StepWalk.found_id hs
  have ho := originOf_top hs top
  have run := hn
  rw [stepRow going hs active owes mode top row] at run
  obtain ⟨new, starts, g⟩ := goes _ _ _ _ _ run
  refine repeats_from rm rn (by rw [hs]; rfl) hn turn ag (by rw [ho]; exact (begins_row row).comp g) ?_ ?_ ?_
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact (row_plain h).2
    · exact starts k h
  · rintro x hx n₁ ⟨_, _, _, made⟩
    rcases List.mem_append.mp hx with h | h
    · exact absurd rfl ((row_plain h).1 x)
    · exact made x h
  · rintro _ n₁ ⟨_, ⟨u, run', rfl⟩, again, _⟩
    exact (stepRow (ag.ended.trans going) (ag.strand.trans hs) active owes mode top run').trans again

end Step

/-! ## The controls of the class -/

section Control

variable {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {accs : List Access}
  {eff e : List Effect} {ctl : Control P} {next : P}

theorem taken_plain (plain : ∀ k ∈ new, Plain k) (g : Goes st.id f.origin new m m₁ fun n n₁ =>
    applyControl env.unordered n st f callers ctl accs eff = .next n₁ e) :
    Taken env st f callers ctl accs eff m m₁ e :=
  ⟨new, fun k hk => (plain k hk).2, g.imp fun _ _ h => ⟨h, fun x hx => absurd rfl ((plain _ hx).1 x)⟩⟩

theorem taken_create {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {dest : Place}
    (absent : m.obj? (f.origin, (m.counts f.origin).creations) = none)
    (ok : applyControl env.unordered m st f callers (.create k w v dest next) accs eff = .next m₁ e) :
    Taken env st f callers (.create k w v dest next) accs eff m m₁ e := by
  cases hc : create m st.id st.writes (f.origin, (m.counts f.origin).creations) k w v (st.reached dest) with
  | error why =>
    simp only [applyControl, hc] at ok
    cases ok
  | ok m₂ =>
    simp only [applyControl, hc] at ok
    cases ok
    obtain ⟨new, starts, only, g⟩ := goes_create (o := f.origin) absent hc
    refine ⟨new, starts, (((g.count _).set _ ?_).counted).imp ?_⟩
    · rfl
    · rintro n n' ⟨⟨_, ⟨n₂, ⟨right, ob, walk⟩, rfl⟩, rfl⟩, same⟩
      refine ⟨by simp only [applyControl, same, right], fun x hx => ?_⟩
      obtain rfl := only x hx
      exact ⟨ob, walk⟩

theorem taken_close {hd dest : Place}
    (ok : applyControl env.unordered m st f callers (.close hd dest next) accs eff = .next m₁ e) :
    Taken env st f callers (.close hd dest next) accs eff m m₁ e := by
  cases hc : close m st.id st.writes (st.reached hd) (st.reached dest) with
  | error why =>
    simp only [applyControl, hc] at ok
    cases ok
  | ok r =>
    obtain ⟨m₂, q⟩ := r
    simp only [applyControl, hc] at ok
    cases ok
    obtain ⟨new, plain, g⟩ := goes_close (o := f.origin) hc
    refine taken_plain plain ((g.set _ ?_).imp ?_)
    · rfl
    · rintro n n' ⟨n₂, ⟨right, get⟩, rfl⟩
      simp only [applyControl, right, get]

/-- The events of a scope's exit: none where the scope has no binding. -/
def leave (rs : List Root) : List EvKind := if rs.isEmpty = true then [] else [.scopeEnd rs]

theorem leave_eq (m : Machine P) (y : StrandId) (rs : List Root) :
    (if rs.isEmpty = true then m else m.emit y [.scopeEnd rs]) = m.emit y (leave rs) := by
  unfold leave
  split
  · exact (emit_nil m y).symm
  · rfl

theorem leave_plain (rs : List Root) : ∀ k ∈ leave rs, Plain k := by
  unfold leave
  split
  · exact plain_none
  · exact plain_cons ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩ plain_none

theorem taken_exit {ends : List Root} {rel : List (Place × (Owned → List ObjId))}
    (ok : applyControl env.unordered m st f callers (.scopeExit ends rel next) accs eff = .next m₁ e) :
    Taken env st f callers (.scopeExit ends rel next) accs eff m m₁ e := by
  simp only [applyControl] at ok
  split at ok
  · rename_i admits
    cases ok
    rw [leave_eq]
    refine taken_plain (leave_plain ends) (((goes_emit _ _).set _ ?_).imp ?_)
    · rfl
    · rintro n n' ⟨_, rfl, rfl⟩
      simp only [applyControl]
      rw [ite_eq_left admits, leave_eq]
  · cases ok

theorem taken_begin {target : ObjId} {header : Atomic}
    (ok : applyControl env.unordered m st f callers (.atomicBegin target header next) accs eff = .next m₁ e) :
    Taken env st f callers (.atomicBegin target header next) accs eff m m₁ e := by
  cases hb : beginStatement m st.id target with
  | error why =>
    simp only [applyControl, hb] at ok
    split at ok <;> cases ok
  | ok m₂ =>
    simp only [applyControl, hb] at ok
    split at ok
    · cases ok
    · rename_i alone
      cases ok
      refine taken_plain (plain_cons ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩ plain_none)
        (((goes_begin hb).set _ ?_).imp ?_)
      · rfl
      · rintro n n' ⟨n₂, right, rfl⟩
        simp only [applyControl, right]
        rw [ite_eq_right alone]

theorem complete_plain {xs : List ObjId} :
    ∀ k ∈ xs.flatMap fun x => [EvKind.atomicEnd x, EvKind.handleEnd x], Plain k := by
  intro k hk
  obtain ⟨x, _, h⟩ := List.mem_flatMap.mp hk
  exact plain_cons ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
    (plain_cons ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩ plain_none) k h

theorem taken_end (ok : applyControl env.unordered m st f callers (.atomicEnd next) accs eff = .next m₁ e) :
    Taken env st f callers (.atomicEnd next) accs eff m m₁ e := by
  cases hc : completeStatement m st.id st.holding with
  | error why =>
    simp only [applyControl, hc] at ok
    cases ok
  | ok r =>
    obtain ⟨m₂, q⟩ := r
    simp only [applyControl, hc] at ok
    cases ok
    refine taken_plain complete_plain (((goes_complete _ hc).set _ ?_).imp ?_)
    · rfl
    · rintro n n' ⟨n₂, right, rfl⟩
      simp only [applyControl, right]

end Control

/-! ## A step a strand owes -/

section Owed

variable [Code C P] {c : C} {env : Env} {st : Strand P} {p : Pending} {rest : List Pending} {e : List Effect}

theorem stepOwed (going : m.ended = none) (hs : m.strand? st.id = some st) (active : st.completed = false)
    (owes : st.pending = p :: rest) : stepStrand c env.unordered m st.id =
      pendingStep m { st with steps := st.steps + 1, pending := rest } p := by
  cases st
  dsimp only at hs active owes
  subst active owes
  unfold stepStrand
  simp only [going, hs, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]

/-- A release or an end of life goes the same way. -/
theorem goes_owed (bound : FrameStep.Bound m.store) (no : ∀ act, p ≠ .drop act) (ok : pendingStep m st p = .next m₁ e) :
    ∃ new, (∀ k ∈ new, Plain k) ∧ Goes st.id o new m m₁ fun n n₁ => pendingStep n st p = .next n₁ e := by
  cases p with
  | drop act => exact absurd rfl (no act)
  | release q walk =>
    cases hr : release walk m st.id q with
    | error why =>
      simp only [pendingStep, hr] at ok
      cases ok
    | ok r =>
      obtain ⟨m₂, more⟩ := r
      simp only [pendingStep, hr] at ok
      cases ok
      obtain ⟨new, plain, g⟩ := goes_release (o := o) bound hr
      refine ⟨new, plain, (g.set _ ?_).imp ?_⟩
      · rfl
      · rintro n n' ⟨n₂, ⟨right, get⟩, rfl⟩
        simp only [pendingStep, right, get]
  | endOfLife x r =>
    cases hl : endOfLife m st.id x r with
    | error why =>
      simp only [pendingStep, hl] at ok
      cases ok
    | ok z =>
      obtain ⟨m₂, more⟩ := z
      simp only [pendingStep, hl] at ok
      cases ok
      obtain ⟨new, plain, g⟩ := goes_life (o := o) hl
      refine ⟨new, plain, (g.set _ ?_).imp ?_⟩
      · rfl
      · rintro n n' ⟨n₂, right, rfl⟩
        simp only [pendingStep, right]

theorem repeats_owed (rm : Reaches c env.unordered (Machine.start c) m)
    (rn : Reaches c env.unordered (Machine.start c) n) (hs : m.strand? s = some st)
    (owes : st.pending = p :: rest) (no : ∀ act, p ≠ .drop act)
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s) :
    Repeats c env m m' n (.strand s) := by
  obtain ⟨m₁, e, hn, turn, rfl⟩ := stepAt_next step
  obtain ⟨going, ⟨st', hs', active⟩, _⟩ := stepStrand_next_shape hn
  obtain rfl : st = st' := Option.some.inj (hs.symm.trans hs')
  obtain rfl : st.id = s := StepWalk.found_id hs
  have run := hn
  rw [stepOwed going hs active owes] at run
  obtain ⟨new, plain, g⟩ := goes_owed (o := m.originOf st.id) (inv_reaches rm (inv_start c)).bound no run
  refine repeats_from rm rn (by rw [hs]; rfl) hn turn ag g.begins (fun k hk => (plain k hk).2)
    (fun x hx => absurd rfl ((plain _ hx).1 x)) fun _ n₁ again => ?_
  exact (stepOwed (ag.ended.trans going) (ag.strand.trans hs) active owes).trans again

/-- Two machines that agree on an activation find the same of the values its
bindings hold. -/
theorem activation_alike {act : ActId} (h : SameAct m n act) (um : (m.store.roots.map (·.1)).Nodup)
    (un : (n.store.roots.map (·.1)).Nodup) (q : Held → Bool) :
    (m.store.activation act).any q = (n.store.activation act).any q := by
  have one : ∀ {m n : Machine P}, SameAct m n act → (m.store.roots.map (·.1)).Nodup →
      (m.store.activation act).any q = true → (n.store.activation act).any q = true := by
    intro m n h um found
    obtain ⟨v, hv, qv⟩ := List.any_eq_true.mp found
    refine List.any_eq_true.mpr ⟨v, ?_, qv⟩
    unfold Store.activation at hv ⊢
    obtain ⟨⟨r, x⟩, mem, eq⟩ := List.mem_filterMap.mp hv
    cases r with
    | binding z name =>
      dsimp only at eq
      split at eq
      · rename_i hz
        have hz : z = act := beq_iff_eq.mp hz
        subst hz
        have there := (h.roots name).symm.trans (Store.root?_of_mem um mem)
        unfold Store.root? at there
        obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp there
        have k : w.1 = .binding z name := by simpa using List.find?_some hw
        refine List.mem_filterMap.mpr ⟨w, List.mem_of_find?_eq_some hw, ?_⟩
        obtain ⟨w₁, w₂⟩ := w
        dsimp only at k e
        subst k e
        simpa using eq
      · cases eq
    | _ => cases eq
  exact Bool.eq_iff_iff.mpr ⟨one h um,
    one ⟨h.live.symm, fun x => (h.roots x).symm, fun x => (h.ended x).symm⟩ un⟩

/-- The end of an activation, its bindings' ends of scope in an order of each
machine's store. -/
theorem dropped {Z : Place → Prop} {A : ActId → Prop} {act : ActId} (h : Pair Z A (· = y) o a b ks m n)
    (ha : A act) (um : (m.store.roots.map (·.1)).Nodup) (un : (n.store.roots.map (·.1)).Nodup)
    (here : (m.strand? y).isSome = true) (x : Strand P) (hx : x.id = y) :
    Pair Z A (· = y) o a b (ks ++ activationEnd m act)
      (((m.emit y (activationEnd m act)).dropActivation act).setStrand x)
      (((n.emit y (activationEnd n act)).dropActivation act).setStrand x) := by
  have same := activationEnd_alike (h.agree.acts act ha) um un
  have p : Pair Z A (· = y) o a b (ks ++ activationEnd m act) (m.emit y (activationEnd m act))
      (n.emit y (activationEnd n act)) :=
    ⟨h.agree.emit y same, h.preL.trans (emit_grows h.agree.recordL y _),
      h.preR.trans (emit_grows h.agree.recordR y _),
      stepEvents_alike h.preL h.preR h.agree.recordL h.agree.recordR h.events same (h.agree.origin (y := y) rfl), by
      rw [stepEvents_emit h.preL h.agree.recordL, List.map_append, h.kinds, emitted_kinds]⟩
  refine (p.silent (p.agree.drop act) rfl rfl).setStrand x hx ?_
  rw [hx]
  show ((m.emit y (activationEnd m act)).strands.find? (·.id == y)).isSome = true
  rw [Machine.emit_strands]
  exact here

theorem repeats_drop {act : ActId} (rm : Reaches c env.unordered (Machine.start c) m)
    (rn : Reaches c env.unordered (Machine.start c) n) (hs : m.strand? s = some st)
    (owes : st.pending = .drop act :: rest) (step : stepAt c env.unordered m (.strand s) = some m')
    (ag : ReadsAgree env.unordered m n m' s) : Repeats c env m m' n (.strand s) := by
  have im := inv_reaches rm (inv_start c)
  have inn := inv_reaches rn (inv_start c)
  obtain ⟨m₁, e, hn, turn, rfl⟩ := stepAt_next step
  obtain ⟨going, ⟨st', hs', active⟩, _⟩ := stepStrand_next_shape hn
  obtain rfl : st = st' := Option.some.inj (hs.symm.trans hs')
  obtain rfl : st.id = s := StepWalk.found_id hs
  rw [stepOwed going hs active owes] at hn
  simp only [pendingStep] at hn
  split at hn
  · cases hn
  · rename_i idle
    cases hn
    have p := Pair.start im inn ag
    have mine : ∀ u, act ∈ m.stepActs u st.id := fun u => by
      unfold Machine.stepActs
      refine List.mem_append_right _ ?_
      rw [hs]
      dsimp only
      rw [owes]
      exact List.mem_singleton.mpr rfl
    have q := dropped p (mine _) (roots_nodup rm) (roots_nodup rn) (by rw [hs]; rfl)
      { st with steps := st.steps + 1, pending := rest,
                completed := st.completed || (st.frames.isEmpty && rest.isEmpty) } rfl
    refine q.repeats rfl (stepAt_of ((stepOwed (ag.ended.trans going) (ag.strand.trans hs) active owes).trans ?_)
      (turnAlike (fun i hi => absurd hi (Nat.not_lt_zero i)) turn)) (emit_members _ _ _) (emit_members _ _ _) ?_ ?_
    · rw [activation_alike (p.agree.acts act (mine _)) (roots_nodup rm) (roots_nodup rn)] at idle
      simp only [pendingStep]
      rw [ite_eq_right idle]
    · intro x hx
      obtain ⟨_, h⟩ := activationEnd_scope hx
      cases h
    · intro x hx
      obtain ⟨_, h⟩ := activationEnd_scope hx
      cases h

end Owed

/-! ## A step of a begun statement -/

section Atomic

variable [Code C P] {c : C} {env : Env} {st : Strand P} {x : ObjId} {h : Atomic} {seen : List (Held × Nat)}
  {next : P} {e : List Effect}

theorem stepAtomic (going : m.ended = none) (hs : m.strand? st.id = some st) (active : st.completed = false)
    (owes : st.pending = []) (mode : st.mode = .atomic x h seen next) :
    stepStrand c env.unordered m st.id = atomicStep m { st with steps := st.steps + 1 } x h seen next := by
  cases st
  dsimp only at hs active owes mode
  subst active owes mode
  unfold stepStrand
  simp only [going, hs, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]

/-- Whether another strand holds the statement's object. -/
def held (m : Machine P) (s : StrandId) (x : ObjId) : Bool := m.strands.any fun z => z.id != s && z.holding.contains x

theorem held_iff : held m s x = true ↔ ∃ z ∈ m.strands, z.id ≠ s ∧ x ∈ z.holding := by
  simp [held, List.any_eq_true]

/-- Whether a word the guard read has been claimed since. -/
def claimed (m : Machine P) (xs : List (Place × Held × Nat)) : Bool :=
  xs.any fun (p, (_, k)) =>
    match p.root with
    | .word w => ((m.obj? w).map (·.claims != k)).getD true
    | _ => true

/-- A statement whose guard has read every word: it waits while another holds
the object, takes effect where the test is true, and otherwise reads the
words again or waits. -/
theorem atomic_point (read : h.words[seen.length]? = none) : atomicStep m st x h seen next =
    if held m st.id x then .stop (.waits (.atomic x))
    else
      match evalTest [x] (h.test (seen.map (·.1))) m.store [] with
      | .error why => .stop (.stuck why)
      | .ok (true, reads) =>
        .next ((m.emit st.id (.atomicEffect x :: reads.map EvKind.access)).setStrand
          (Strand.goto { st with mode := .run, holding := [x], readOnly := h.readOnly } next)) [.shared]
      | .ok (false, _) =>
        if claimed m (h.words.zip seen) then .next (m.setStrand { st with mode := .atomic x h [] next }) []
        else .stop (.waits (.atomic x)) := by
  unfold atomicStep
  rw [read]
  rfl

theorem goto_id (st : Strand P) (next : P) : (Strand.goto st next).id = st.id := by
  unfold Strand.goto
  split <;> rfl

theorem any_same {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ z ∈ l, f z = g z) → l.any f = l.any g
  | [], _ => rfl
  | z :: l, same => by
    rw [List.any_cons, List.any_cons, same z List.mem_cons_self,
      any_same fun w hw => same w (List.mem_cons_of_mem _ hw)]

/-- The claims of the guard's words are the same, so is whether one has been
claimed since its read. -/
theorem claimed_same {words : List Place} (same : ∀ p ∈ words, ∀ w, p.root = .word w →
    (n.obj? w).map (·.claims) = (m.obj? w).map (·.claims)) :
    claimed n (words.zip seen) = claimed m (words.zip seen) := by
  refine any_same ?_
  rintro ⟨p, v, k⟩ hz
  have one : ∀ u u' : Option Obj, u.map (·.claims) = u'.map (·.claims) →
      (u.map (·.claims != k)).getD true = (u'.map (·.claims != k)).getD true := by
    intro u u' g
    cases u <;> cases u' <;> simp_all
  have hp := (List.of_mem_zip hz).1
  dsimp only
  cases hr : p.root with
  | word w =>
    have g := same p hp w hr
    exact one _ _ g
  | _ => rfl

theorem repeats_atomic (rm : Reaches c env.unordered (Machine.start c) m)
    (rn : Reaches c env.unordered (Machine.start c) n) (hs : m.strand? s = some st) (owes : st.pending = [])
    (mode : st.mode = .atomic x h seen next) (step : stepAt c env.unordered m (.strand s) = some m')
    (ag : ReadsAgree env.unordered m n m' s) : Repeats c env m m' n (.strand s) := by
  obtain ⟨m₁, e, hn, turn, rfl⟩ := stepAt_next step
  obtain ⟨going, ⟨st', hs', active⟩, _⟩ := stepStrand_next_shape hn
  obtain rfl : st = st' := Option.some.inj (hs.symm.trans hs')
  obtain rfl : st.id = s := StepWalk.found_id hs
  have here : (m.strand? st.id).isSome = true := by rw [hs]; rfl
  have run := hn
  rw [stepAtomic going hs active owes mode] at run
  have there := stepAtomic (c := c) (env := env) (ag.ended.trans going) (ag.strand.trans hs) active owes mode
  cases word : h.words[seen.length]? with
  | some p =>
    simp only [atomicStep, word] at run
    split at run <;> try contradiction
    rename_i w v root defined get
    cases run
    refine repeats_from rm rn here hn turn ag
      (((goes_emit m [.access { kind := .read, place := p }]).reads List.mem_cons_self).set _ ?_).begins ?_ ?_ ?_
    · rfl
    · exact fun k hk => (plain_cons (plain_access _) plain_none k hk).2
    · exact fun z hz => absurd rfl ((plain_cons (plain_access _) plain_none _ hz).1 z)
    · rintro kinds n₁ ⟨_, ⟨rfl, same⟩, rfl⟩
      obtain ⟨ev, hv, k⟩ := List.mem_map.mp (show EvKind.access { kind := .read, place := p } ∈ _ by
        rw [kinds]; exact List.mem_cons_self)
      have claims := ag.claims ev hv _ w k root
      have d := same.defined (acc := { kind := .read, place := p }) defined
      have g : n.store.get? p = some v := same.get.symm.trans get
      rw [there]
      simp only [atomicStep, word, root, d, g, claims]
  | none =>
    have full : h.words.length ≤ seen.length := List.getElem?_eq_none_iff.mp word
    obtain ⟨holders, words, places⟩ := ag.guard _ (show m.guardReads st.id = some _ by
      unfold Machine.guardReads
      simp only [hs, owes, mode, full, ↓reduceIte]
      rfl)
    have free : held n st.id x = held m st.id x := Bool.eq_iff_iff.mpr (by rw [held_iff, held_iff]; exact holders)
    rw [atomic_point word] at run there
    rw [free] at there
    cases hh : held m st.id x with
    | true =>
      simp only [hh, ↓reduceIte] at run
      cases run
    | false =>
      simp only [hh, Bool.false_eq_true, ↓reduceIte] at run there
      cases test : evalTest [x] (h.test (seen.map (·.1))) m.store [] with
      | error why =>
        simp only [test] at run
        cases run
      | ok r =>
        obtain ⟨v, reads⟩ := r
        rw [test] at places
        have test' := StepSquare.test_alike _ test (u := n.store) places
        cases v with
        | true =>
          simp only [test] at run
          simp only [test'] at there
          cases run
          have plain : ∀ k ∈ EvKind.atomicEffect x :: reads.map EvKind.access, Plain k := by
            refine plain_cons ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩ fun k hk => ?_
            obtain ⟨z, _, rfl⟩ := List.mem_map.mp hk
            exact plain_access z
          refine repeats_from rm rn here hn turn ag
            ((goes_emit m (.atomicEffect x :: reads.map EvKind.access)).set _ ?_).begins
            (fun k hk => (plain k hk).2) (fun z hz => absurd rfl ((plain _ hz).1 z)) ?_
          · exact goto_id _ _
          · rintro _ n₁ ⟨_, rfl, rfl⟩
            exact there
        | false =>
          simp only [test] at run
          simp only [test'] at there
          rw [claimed_same words] at there
          split at run
          · rename_i again
            cases run
            rw [ite_eq_left again] at there
            refine repeats_from rm rn here hn turn ag ((goes_stay m).set _ ?_).begins
              (fun k hk => (plain_none k hk).2) (fun z hz => absurd rfl ((plain_none _ hz).1 z)) ?_
            · rfl
            · rintro _ n₁ ⟨_, rfl, rfl⟩
              exact there
          · cases run

end Atomic

end FrameObjects

open FrameStep FrameSample FrameObjects in
/-- A step of the class of objects is taken alike from every machine that
agrees on what it reads. -/
theorem frameRepeatsObjects : FrameRepeatsObjects := by
  intro C P _ c env m m' n s rm rn cls step ag
  cases s with
  | host s => exact absurd (show StepClass.rows = .objects from cls) (by decide)
  | terminate => exact absurd (show StepClass.rows = .objects from cls) (by decide)
  | strand s =>
    have cls : stepClass c m s = .objects := cls
    obtain ⟨_, _, hn, _, _⟩ := stepAt_next step
    obtain ⟨_, ⟨st, hs, _⟩, _⟩ := stepStrand_next_shape hn
    cases owes : st.pending with
    | cons p rest =>
      cases p with
      | drop act => exact repeats_drop rm rn hs owes step ag
      | release => exact repeats_owed rm rn hs owes (fun _ e => (by cases e)) step ag
      | endOfLife => exact repeats_owed rm rn hs owes (fun _ e => (by cases e)) step ag
    | nil =>
      cases mode : st.mode with
      | joining => simp [stepClass, hs, owes, mode] at cls
      | host => simp [stepClass, hs, owes, mode] at cls
      | atomic => exact repeats_atomic rm rn hs owes mode step ag
      | run =>
        cases top : st.frames with
        | nil => simp [stepClass, hs, owes, mode, top] at cls
        | cons f callers =>
          cases row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | stuck why => simp [stepClass, hs, owes, mode, top, row] at cls
          | ok t evs ctl =>
            simp only [stepClass, hs, owes, mode, top, row] at cls
            cases ctl with
            | create =>
              refine repeats_control rm rn hs owes mode top row step ag fun _ _ _ _ _ => taken_create ?_
              have gone := afterRow_face m s t evs (f.origin, (m.counts f.origin).creations)
              rw [afterRow_counts]
              cases old : m.obj? (f.origin, (m.counts f.origin).creations) with
              | none =>
                rw [old] at gone
                cases new : (afterRow m s t evs).obj? (f.origin, (m.counts f.origin).creations) with
                | none => rfl
                | some _ =>
                  rw [new] at gone
                  cases gone
              | some ob =>
                exfalso
                unfold Machine.obj? at old
                obtain ⟨z, hz, _⟩ := Option.map_eq_some_iff.mp old
                have e : z.1 = (f.origin, (m.counts f.origin).creations) := by simpa using List.find?_some hz
                have low := (Reachability.reached rm).bound z.1 z.2 (List.mem_of_find?_eq_some hz)
                rw [e] at low
                exact Nat.lt_irrefl _ low
            | share => exact repeats_share rm rn hs owes mode top row step ag
            | close => exact repeats_control rm rn hs owes mode top row step ag fun _ _ _ _ _ => taken_close
            | scopeExit => exact repeats_control rm rn hs owes mode top row step ag fun _ _ _ _ _ => taken_exit
            | atomicBegin => exact repeats_control rm rn hs owes mode top row step ag fun _ _ _ _ _ => taken_begin
            | atomicEnd => exact repeats_control rm rn hs owes mode top row step ag fun _ _ _ _ _ => taken_end
            | _ => cases cls

end Kernel
