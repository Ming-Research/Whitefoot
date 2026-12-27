import Whitefoot.OwnProofs.ReleaseWork
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.Joins

/-!
# A creation keeps the frame invariant

EXEC-2 writes the new object's root, of whichever kind the object is, and then
the handle binding. REF-2 judges
these writes against the last recorded binding, including the base of a
range with no elements. We relate that record to the reference in the store
and keep both away from an object that has not yet been created.
-/

namespace Kernel
namespace Creation

/-! ## Extending the history -/

private theorem fold_eq {α β : Type} {f g : α → β → α} (xs : List β)
    (h : ∀ x ∈ xs, ∀ a, f a x = g a x) (a : α) :
    xs.foldl f a = xs.foldl g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, h x (by simp)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem get_old (t : History) (e : Event) {i : Nat} (hi : i < t.size) :
    (t.push e)[i]? = t[i]? := by
  rw [← Array.getElem?_toList, Array.toList_push, List.getElem?_append_left (by simpa using hi),
    Array.getElem?_toList]

private theorem get_new (t : History) (e : Event) : (t.push e)[t.size]? = some e := by
  simp

theorem last_push (t : History) (e : Event) (r : Root) :
    lastBind (t.push e) r =
      match e.kind with
      | .refBind q ts b => if q == r then some (t.size, ts, b) else lastBind t r
      | _ => lastBind t r := by
  let read := fun (u : History) (acc : Option (Nat × List Place × RefSupport)) (i : Nat) =>
    match (u[i]? : Option Event) with
    | some x =>
      match x.kind with
      | .refBind q ts b => if q == r then some (i, ts, b) else acc
      | _ => acc
    | none => acc
  have he : (List.range t.size).foldl (read (t.push e)) none =
      (List.range t.size).foldl (read t) none := by
    apply fold_eq
    intro i hi acc
    simp only [read, get_old t e (List.mem_range.mp hi)]
  unfold lastBind
  change (List.range (t.push e).size).foldl (read (t.push e)) none = _
  rw [Array.size_push, List.range_succ, List.foldl_append, he, List.foldl_cons, List.foldl_nil]
  simp only [read, get_new]
  cases e with
  | mk s k a _ => cases k <;> rfl

/-- An event that completes no atomic statement completes none a reference was
formed under. -/
theorem completes_none {r : Root} {ts : List Place} {base : RefSupport} {e : Event}
    (h : ∀ o, e.kind ≠ .atomicEnd o) : completesState r ts base e = false := by
  unfold completesState
  split
  · rename_i o kind
    exact absurd kind (h o)
  · rfl

/-- The completion of a statement ends no reference that lies in no object's
state. -/
theorem completes_away {r : Root} {ts : List Place} {base : RefSupport} {e : Event}
    (h : ∀ q ∈ ts ++ base.places, ∀ o, q.root ≠ .state o) : completesState r ts base e = false := by
  unfold completesState
  split
  · rename_i o _
    have none : ((ts ++ base.places).any fun q => q.root == .state o) = false :=
      List.any_eq_false.mpr fun q hq hit => h q hq o (beq_iff_eq.mp hit)
    rw [none, Bool.and_false]
  · rfl

/-- The completion of a statement by another strand ends no reference of this
one. -/
theorem completes_other {r : Root} {ts : List Place} {base : RefSupport} {e : Event}
    (h : ∀ o, e.kind = .atomicEnd o → r.strand? ≠ some e.strand) : completesState r ts base e = false := by
  unfold completesState
  split
  · rename_i o kind
    rw [beq_false_of_ne (h o kind), Bool.false_and]
  · rfl

/-- A new event that neither binds nor invalidates the reference, and does not
complete its statement, keeps validity. The index recorded for the binding is
unchanged. -/
theorem valid_push {t : History} {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (hb : lastBind t r = some (i, ts, base)) (hv : refValid t r = true) (e : Event)
    (same : lastBind (t.push e) r = lastBind t r)
    (ok : ∀ ev, invEvOf (fun _ => none) e = some ev →
      ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
        (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false)
    (calm : completesState r ts base e = false := by rfl) :
    refValid (t.push e) r = true := by
  simp only [refValid, refValidWith, same, hb, List.all_eq_true, List.mem_filter,
    List.mem_range, Array.size_push] at hv ⊢
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk.1) with lt | eq
  · rw [get_old t e lt]
    exact hv k ⟨lt, hk.2⟩
  · subst k
    simp only [get_new, calm, Bool.not_false, Bool.true_and]
    cases h : invEvOf (fun _ => none) e with
    | none => rfl
    | some ev =>
      obtain ⟨h₁, h₂, h₃⟩ := ok ev h
      cases ev <;> simp_all only [Bool.not_false, Bool.and_true]

/-- The same strand and origin label all events of one emission. -/
def appendEvents (t : History) (s a : StrandId) (ks : List EvKind) : History :=
  t ++ (ks.map fun k => (⟨s, k, a, false⟩ : Event)).toArray

@[simp] theorem append_nil (t : History) (s a : StrandId) : appendEvents t s a [] = t := by
  simp [appendEvents]

theorem append_cons (t : History) (s a : StrandId) (k : EvKind) (ks : List EvKind) :
    appendEvents t s a (k :: ks) = appendEvents (t.push ⟨s, k, a, false⟩) s a ks := by
  apply Array.ext'
  simp [appendEvents]

theorem append_more (t : History) (s a : StrandId) (xs ys : List EvKind) :
    appendEvents t s a (xs ++ ys) = appendEvents (appendEvents t s a xs) s a ys := by
  induction xs generalizing t with
  | nil => simp
  | cons k ks ih => rw [List.cons_append, append_cons, append_cons t s a k ks, ih]

/-! ## The store and the last bindings for one as yet uncreated object -/

variable {o : ObjId} {u v : Store} {t : History} {s a : StrandId}

def Away (o : ObjId) (ts : List Place) (b : Option RunBase) : Prop :=
  (∀ q ∈ ts, q.root ≠ .state o) ∧ ∀ q, b = some q → q.root ≠ .state o

structure Tracked (o : ObjId) (u : Store) (t : History) : Prop where
  empty : u.root? (.state o) = none
  refs : ∀ r x ts, u.root? r = some x → x.targets = some ts →
    Away o ts x.base ∧ ∃ i, lastBind t r = some (i, ts, x.support)

private def rootObjects : Root → List ObjId
  | .state o => [o]
  | _ => []

private theorem exists_unused (used : List ObjId) : ∃ o, o ∉ used := by
  have bound : ∃ n, ∀ o ∈ used, o.2 < n := by
    induction used with
    | nil => exact ⟨0, fun _ h => by cases h⟩
    | cons x xs ih =>
      obtain ⟨n, h⟩ := ih
      refine ⟨n + x.2 + 1, fun o ho => ?_⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · omega
      · have := h o ho
        omega
  obtain ⟨n, h⟩ := bound
  exact ⟨([], n), fun hm => Nat.lt_irrefl n (h ([], n) hm)⟩

/-- A store has finitely many roots, so some object is named by none of them
and by no reference they hold. -/
theorem tracked_unused
    (logged : ∀ r x ts, u.root? r = some x → x.targets = some ts →
      ∃ i, lastBind t r = some (i, ts, x.support)) : ∃ o, Tracked o u t := by
  obtain ⟨o, free⟩ := exists_unused (u.roots.flatMap fun z =>
    rootObjects z.1 ++ (z.2.targets.getD [] ++ z.2.basePlace.toList).flatMap fun q => rootObjects q.root)
  have away : ∀ z ∈ u.roots, ∀ r : Root,
      (r = z.1 ∨ ∃ q ∈ z.2.targets.getD [] ++ z.2.basePlace.toList, r = q.root) → r ≠ .state o := by
    intro z hz r named eq
    apply free
    refine List.mem_flatMap.mpr ⟨z, hz, ?_⟩
    rcases named with here | ⟨q, hq, here⟩
    · exact List.mem_append_left _ (by simp [← here, eq, rootObjects])
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp [← here, eq, rootObjects]⟩)
  refine ⟨o, ?_, fun r x ts hr ht => ⟨⟨fun q hq => ?_, fun q hq => ?_⟩, logged r x ts hr ht⟩⟩
  · cases hr : u.root? (.state o) with
    | none => rfl
    | some x => exact (away _ (ov_root?_mem hr) _ (.inl rfl) rfl).elim
  · exact away (r, x) (ov_root?_mem hr) _ (.inr ⟨q, List.mem_append_left _ (by simpa [ht] using hq), rfl⟩)
  · exact away (r, x) (ov_root?_mem hr) _ (.inr ⟨q.toPlace, List.mem_append_right _ (by simp [hq]), rfl⟩)

theorem Tracked.push (h : Tracked o u t) (e : Event)
    (quiet : ∀ r ts b, e.kind ≠ .refBind r ts b) : Tracked o u (t.push e) := by
  refine ⟨h.empty, ?_⟩
  intro r x ts hr ht
  obtain ⟨ha, i, hi⟩ := h.refs r x ts hr ht
  refine ⟨ha, i, ?_⟩
  rw [last_push]
  cases hk : e.kind <;> first | exact hi | exact (quiet _ _ _ hk).elim

variable {P : Type}

/-! ## From the row to the next node -/

variable {C Ty : Type} [Code C P] [DecidableEq Ty]

theorem next_of_create {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {node : Node Ty}
    {act : ActId} {k : ObjKind} {w : Owned → List ObjId} {x : Owned} {d : Place} {n : P}
    (hn : c.body.nodes[c.node]? = some node)
    (hc : controlMatches c fn prog nodeOf val st0 node.evs u act (.create k w x d n) = true) :
    (∃ name src ty, node.evs.getLast? = some (.share name src ty) ∧ d = Place.binding act name) ∧
      ∃ k, nodeOf n = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  simp only [hn, Option.map_some, Option.getD_some, Bool.and_eq_true] at hc
  have h := hc.2
  cases he : node.evs.getLast? with
  | none => simp [he] at h
  | some e =>
    cases e <;> simp only [he, Bool.false_eq_true] at h
    rename_i name src ty
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨⟨name, src, ty, rfl, h.1.2⟩, ?_⟩
    have hx := h.2
    cases hp : nodeOf n with
    | none => simp [hp] at hx
    | some y =>
      obtain ⟨g, k⟩ := y
      simp [hp] at hx
      exact ⟨k, by simp [hx.1], hx.2⟩

theorem formed_at {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn j : Nat} {b : Body Ty} {input : AState Ty} {node : Node Ty}
    (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b)
    (hi : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some input))
    (hn : b.nodes[j]? = some node) :
    nodeFormed (ctxAt tc (pr fn) b j) input node.evs = true := by
  simp only [programFormed, programNodesFormed, Bool.and_eq_true] at hf
  obtain ⟨lf, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨lj, _⟩ := List.getElem?_eq_some_iff.mp hn
  have h := List.all_eq_true.mp hf.1.1.1.1 fn (List.mem_range.mpr lf)
  simp only [hb, List.all_eq_true, List.mem_range] at h
  have he := h j lj
  simpa only [hi, hn, Option.bind_some, id, ctxAt] using he

theorem ordinary {c : Ctx Ty} {input : AState Ty} {node : Node Ty}
    {x : String} {src : Src Ty} {ty : Ty}
    (hf : nodeFormed c input node.evs = true)
    (hl : node.evs.getLast? = some (.share x src ty)) : node.transfers = false := by
  simp only [nodeFormed, Bool.and_eq_true] at hf
  unfold Node.transfers
  cases he : node.evs.any Ev.isTransfer with
  | false => rfl
  | true =>
    have alone : node.evs.any Ev.standsAlone = true := by
      obtain ⟨e, hm, hi⟩ := List.any_eq_true.mp he
      exact List.any_eq_true.mpr ⟨e, hm, by cases e <;> first | rfl | cases hi⟩
    have h := hf.1.1.2
    simp [alone] at h
    obtain ⟨e, eq⟩ := List.length_eq_one_iff.mp h
    simp [eq] at hl
    subst e
    simp [eq, Ev.isTransfer] at he

omit [Code C P] in
theorem stack_types {R : Realized C P Ty} {m : Machine P} {fs gs : List (Frame P)}
    (ht : R.rootTy gs = R.rootTy fs) (holes : List Place) (f : Frame P) (callers : List (Frame P))
    (h : R.SuspendedAgree m fs holes f callers) : R.SuspendedAgree m gs holes f callers := by
  induction callers generalizing f holes with
  | nil => trivial
  | cons g rest ih =>
    simp only [Realized.SuspendedAgree] at h ⊢
    refine ⟨?_, h.2.1, h.2.2.1, ih _ _ h.2.2.2⟩
    unfold Realized.FrameAgreesAt
    rw [ht]
    exact h.1

variable {m m' : Machine P}

/-! ## Roots of references formed by a row -/

open Joins

variable {tc : TypeCells Ty} {val : Valuation} {act : ActId} {b : Body Ty} {prog : OwnProgram Ty}
  {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {node : Node Ty} {c : Ctx Ty}
  {input : AState Ty} {ts : List Place} {base : Option RunBase}

def OffState (r : SRoot) : Prop := ∀ x, r ≠ .state x

theorem typed_event (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b) :
    ∀ nd ∈ b.nodes, ∀ e ∈ nd.evs, evTyped tc prog fn b e = true :=
  fun _ hn _ he => (callsTyped_at ht hb hn he).1

omit [DecidableEq Ty] in
theorem typed_root {p : RPlace Ty} {ty : Ty} (ht : b.placeTy tc p = some ty) : OffState p.root := by
  intro name he
  simp [Body.placeTy, he] at ht

/-- Every place a formation names has a typed root. The other roots a holder
starts from are the states that atomic statements open. -/
theorem formation_roots_of {allow : SRoot → Prop} (ht : callsTyped tc prog = true)
    (hb : prog[fn]? = some b) (off : ∀ r, OffState r → allow r)
    (opened : ∀ nd ∈ b.nodes, ∀ x p g, Ev.atomicBegin x p g ∈ nd.evs → allow (.state x)) :
    ∀ nd ∈ b.nodes, ∀ e ∈ nd.evs, FormationRoot allow e := by
  intro nd hn e he
  have h := typed_event ht hb nd hn e he
  cases e <;> try exact True.intro
  case atomicBegin => exact opened nd hn _ _ _ he
  case selectRef =>
    simp only [evTyped, Bool.and_eq_true] at h
    obtain ⟨_, h⟩ := h
    split at h <;> first | contradiction | exact off _ (typed_root (b := b) (tc := tc) (by assumption))
  all_goals
    simp only [evTyped] at h
    split at h <;> first | contradiction | exact off _ (typed_root (b := b) (tc := tc) (by assumption))

/-- No reference of a body is formed at the state of an atomic statement named
by an own-mode binding: a statement's binding is reference-mode [SHARE-2]. -/
theorem formation_roots_own (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b) {name : String} {ty : Ty}
    (own : b.decl? name = some (ty, .own)) :
    ∀ nd ∈ b.nodes, ∀ e ∈ nd.evs, FormationRoot (· ≠ .state name) e := by
  refine formation_roots_of ht hb (fun _ h => h name) ?_
  intro nd hn x p g he same
  have h := typed_event ht hb nd hn _ he
  cases same
  simp [evTyped, own] at h

/-- Restrict the roots of selected places and also the root of a range's
base. A subrange of an empty range can still retain that base. -/
def RootsAt (pred : Root → Prop) (sel : Option Sel) : Prop :=
  ∀ q, UnderBase sel q → pred q.root

variable {pred : Root → Prop} {sel : Option Sel}

theorem RootsAt.none : RootsAt pred none := by
  rintro q (⟨p, hp, _⟩ | ⟨es, he⟩)
  · exact (ov_cell_none hp).elim
  · cases he

theorem RootsAt.one {p : Place} (h : pred p.root) : RootsAt pred (some (.one p)) := by
  rintro q (⟨x, hx, hc⟩ | ⟨es, he⟩)
  · rw [(ov_covers_iff.mp hc).1, ov_cell_one.mp hx]
    exact h
  · cases he

theorem RootsAt.elems {p : RunBase} (hb : pred p.root) (hs : ∀ x ∈ ts, pred x.root) :
    RootsAt pred (some (.elems p ts)) := by
  rintro q (⟨x, hx, hc⟩ | ⟨es, he⟩)
  · rw [(ov_covers_iff.mp hc).1]
    rcases ov_cell_elems.mp hx with hx | ⟨_, n, rfl⟩
    · exact hs x hx
    · exact hb
  · cases he
    exact hb

theorem RootsAt.step (h : RootsAt pred sel) (frozen : ∀ i, pred (.frozen i)) {step : StepR Ty}
    (hd : step ≠ .deref) : RootsAt pred (ovStep tc val u sel step) := by
  intro q hq
  cases r : q.root with
  | frozen i => exact frozen i
  | _ =>
    have := h q (base_step hd (by rw [r]; rfl) hq)
    rwa [r] at this

/-- What such a selection reaches has a root of the kind too. -/
theorem RootsAt.reach (h : RootsAt pred sel) : ∀ p ∈ ovReach sel, pred p.root := by
  intro p hp
  cases sel with
  | none => exact absurd hp ov_reach_none
  | some y =>
    cases y with
    | one q =>
      rw [ov_reach_one.mp hp]
      exact h q.run (.inl (.of_mem (ov_mem_one.mpr rfl) (ov_covers_refl q)))
    | elems b es =>
      rcases ov_reach_elems.mp hp with mem | ⟨_, rfl⟩
      · exact h p.run (.inl (.of_mem (ov_mem_elems.mpr mem) (ov_covers_refl p)))
      · exact h b (.inr ⟨es, rfl⟩)

variable {evs : List (Ev Ty)}

omit [DecidableEq Ty] in
theorem last_event {e : Ev Ty} (he : evs.getLast? = some e) : evs = evs.dropLast ++ [e] := by
  induction evs with
  | nil => cases he
  | cons x xs ih =>
    cases xs with
    | nil => cases he; rfl
    | cons => exact congrArg (List.cons x) (ih he)

/-! ## Static effect of the handle write -/

variable {name : String} {ty : Ty} {out : AState Ty} {rootTy : Root → Option Ty}

theorem argument_name (i : Nat) : isArgName (tempName "arg" i) = true := by
  have eq : tempName "arg" i = "$arg" ++ toString i := by rfl
  rw [isArgName, eq, String.startsWith_string_iff, String.toList_append]
  exact ⟨_, rfl⟩

theorem entry_machine (x : String) : machineName (entryName x) = true := by
  have eq : entryName x = "$in" ++ x := by rfl
  apply Bool.or_eq_true_iff.mpr
  left
  rw [eq, String.startsWith_string_iff, String.toList_append]
  exact ⟨['i', 'n'] ++ x.toList, rfl⟩

theorem arg_reserved {n : String} (hn : isArgName n = true) : machineName n = true := by
  rw [isArgName, String.startsWith_string_iff] at hn
  obtain ⟨rest, eq⟩ := hn
  apply Bool.or_eq_true_iff.mpr
  left
  rw [String.startsWith_string_iff]
  exact ⟨['a', 'r', 'g'] ++ rest, eq⟩

theorem argument_machine (i : Nat) : machineName (tempName "arg" i) = true :=
  arg_reserved (argument_name i)

omit [DecidableEq Ty] in
theorem declared_name (hn : namesFormed prog = true) (hb : prog[fn]? = some b)
    {mode : BindMode} (hd : b.decl? name = some (ty, mode)) : machineName name = false := by
  have hs := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b (List.mem_of_getElem? hb))).2
  obtain ⟨p, hp, _⟩ := Option.map_eq_some_iff.mp hd
  have hm : name ∈ (b.params ++ b.locals).map Prod.fst :=
    List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩
  have he := List.all_eq_true.mp hs name (List.mem_append_left _ (List.mem_append_left _ hm))
  simpa using he

/-- A cover of this binding could include proper descendants. Every
nonempty resolved path into it already has positive depth. -/
theorem survives {l : Loc Ty} (hr : Joins.Resolved l) (hn : l.known.root = .binding name)
    (hs : mayProperPrefix c.tc c.proves (.path (wholeOf name)) l = false) :
    l = .path (wholeOf name) := by
  cases l with
  | cover a token suffix _ =>
    change a.root = _ at hn
    simp [mayProperPrefix, judgeLoc, separatedBefore, wholeOf, RPlace.take, judge, hn,
      judgeSteps] at hs
  | path p =>
    obtain ⟨r, steps⟩ := p
    change r = _ at hn
    subst r
    cases steps with
    | nil => rfl
    | cons x xs =>
      have nd : x ≠ .deref := hr x List.mem_cons_self
      have pos : 0 < levelsOf (x :: xs) := by
        have hx : 0 < (levelStep (0, false) x).1 := by
          cases x <;> first | contradiction | simp [levelStep]
        exact Nat.lt_of_lt_of_le hx (foldl_levelStep_ge xs _)
      have hj (ss : List (StepR Ty)) :
          (judge c.tc c.proves (wholeOf name) ⟨.binding name, ss⟩ != .disjoint) = true := by
        cases ss <;> simp [judge, wholeOf, judgeSteps]
      have hz : levelsOf ([] : List (StepR Ty)) = 0 := rfl
      simp only [mayProperPrefix, wholeOf, depthsUnknown_self, Bool.false_eq_true, ↓reduceIte,
        hz, decide_eq_true pos, Bool.true_or, Bool.true_and] at hs
      exact Bool.noConfusion ((hj _).symm.trans hs)

/-- The row excludes nothing of a write of a whole binding. -/
theorem reachedApart_binding {l : Loc Ty} :
    reachedApart c (.path (wholeOf name)) l = false := by
  cases l <;> rfl

theorem valid_after_write {st : AState Ty} {h : Holder Ty} {l : Loc Ty}
    (hd : c.body.decl? name = some (ty, .own)) (hn : c.tc.primitive ty = false)
    (hm : h ∈ (writeEffect c st (wholeOf name)).holders) (hv : h.invalid = none)
    (hl : l ∈ h.targets) : mayProperPrefix c.tc c.proves (.path (wholeOf name)) l = false := by
  simp only [writeEffect, Body.placeTy, wholeOf, hd, Option.map_some, Option.bind_some, stepsTy,
    List.foldl_nil, hn, Option.getD_some, Bool.false_eq_true, ↓reduceIte, resolve, List.foldl_cons,
    AState.invalidate] at hm
  obtain ⟨g, _, eq⟩ := List.mem_map.mp hm
  split at eq
  · subst h
    cases hv
  · rename_i no
    subst h
    have kept : g.endedBy c (.write (.path (wholeOf name))) = false := by
      simpa [hv, wholeOf] using no
    unfold Holder.endedBy at kept
    have hno := (Bool.or_eq_false_iff.mp kept).1
    simpa [invalidates, staticRel, mayProperPrefixAt, reachedApart_binding] using List.any_eq_false.mp hno l hl

omit [DecidableEq Ty] in
theorem bind_live_self (st : AState Ty) (x : String) : x ∈ (st.bind x).live := by
  simp only [AState.bind]
  split
  · rename_i yes
    simpa using yes
  · simp

omit [DecidableEq Ty] in
theorem bind_live_keeps {st : AState Ty} {y : String} (h : y ∈ st.live) (x : String) : y ∈ (st.bind x).live := by
  simp only [AState.bind]
  split
  · exact h
  · exact List.mem_append_left _ h

/-- A write ends no binding, and a holder valid after it was so before it. -/
theorem write_earlier (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : (writeEffect c st p).live = st.live ∧
    ∀ z ∈ (writeEffect c st p).holders, z.invalid = none → z ∈ st.holders := by
  unfold writeEffect
  split
  · exact ⟨rfl, fun _ mem _ => mem⟩
  refine Joins.fold_inv (fun s : AState Ty => s.live = st.live ∧ ∀ z ∈ s.holders, z.invalid = none → z ∈ st.holders)
    ⟨rfl, fun _ mem _ => mem⟩ (fun s kept w _ => ⟨kept.1, fun z mem valid => ?_⟩)
  obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
  split at eq
  · subst eq
    cases valid
  · subst eq
    exact kept.2 _ hg valid

/-- Binding a call's results in order leaves each name live, and each holder
still valid was so after the write of that name. -/
theorem results_bound (c : Ctx Ty) {names : List String} (mem : name ∈ names) (st : AState Ty) : ∃ u,
    name ∈ (names.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) st).live ∧
      ∀ z ∈ (names.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) st).holders, z.invalid = none →
        z ∈ (writeEffect c u (wholeOf name)).holders := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  rw [List.foldl_append, List.foldl_cons]
  refine ⟨pre.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) st, ?_⟩
  generalize pre.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) st = u
  refine Joins.fold_inv (fun s : AState Ty => name ∈ s.live ∧
    ∀ z ∈ s.holders, z.invalid = none → z ∈ (writeEffect c u (wholeOf name)).holders)
    ⟨bind_live_self _ _, fun _ mem _ => mem⟩ (fun s kept x _ => ⟨bind_live_keeps ?_ x, fun z mem valid => ?_⟩)
  · rw [(write_earlier c s (wholeOf x)).1]
    exact kept.1
  · exact kept.2 z ((write_earlier c s (wholeOf x)).2 z mem valid) valid

/-- The whole binding that receives a control's owned result. -/
structure Receiver (rootTy : Root → Option Ty) (b : Body Ty)
    (out : AState Ty) (act : ActId) (name : String) (ty : Ty) : Prop where
  decl : b.decl? name = some (ty, .own)
  stack : rootTy (.binding act name) = some ty
  user : machineName name = false
  live : name ∈ out.live

theorem share_output {src : Src Ty} {stateTy : Ty}
    (he : evs.getLast? = some (.share name src stateTy))
    (ho : out = (passEvents c input evs).1) :
    ∃ st, out = (writeEffect c st (wholeOf name)).bind name := by
  subst out
  rw [last_event he]
  unfold passEvents
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact ⟨(useLeaves c (passEvents c input evs.dropLast).1 src.leaves).1, rfl⟩

/-- The binding a creation names is an own-mode one of a handle type. -/
theorem created_handle {src : Src Ty} {stateTy : Ty} (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (he : node.evs.getLast? = some (.share name src stateTy))
    (own : b.isOwn name = true) : ∃ ty, b.decl? name = some (ty, .own) ∧ tc.handle ty = true := by
  have typed := typed_event ht hb node (List.mem_of_getElem? hn) _ (Ev.mem_of_getLast? he)
  cases eq : b.decl? name with
  | none => simp [Body.isOwn, eq] at own
  | some pair =>
    obtain ⟨ty, mode⟩ := pair
    simp [Body.isOwn, eq] at own
    subst mode
    exact ⟨ty, rfl, by simp only [evTyped, eq, Bool.and_eq_true] at typed; exact typed.1⟩

/-! ## The three events appended by creation -/

def written (d : Place) : EvKind := .access {kind := .write, place := d}

def createdTrace (t : History) (s a : StrandId) (k : ObjKind) (o : ObjId) (d : Place) : History :=
  appendEvents (appendEvents t s a [.create o, written ⟨k.root o, []⟩]) s a [written d]

theorem creation_trace {k : ObjKind} {walk : Owned → List ObjId} {x : Owned} {holding : List ObjId} {d : Place}
    (recOn : m.record = true)
    (he : Kernel.create m s holding o k walk x d = .ok m') :
    m'.trace = createdTrace m.trace s (m.originOf s) k o d := by
  simp only [Kernel.create, lifecycleWrite] at he
  split at he
  · cases he
    simp only [Machine.emit, recOn, ↓reduceIte]
    cases d with
    | mk r path => cases path <;> rfl
  · cases he

def Untouched (o : ObjId) (act : ActId) (name : String) (r : Root) : Prop :=
  r ≠ .state o ∧ r ≠ .binding act name

/-- A frozen value is neither the created object's state nor a binding. -/
theorem untouched_frozen {o : ObjId} {act : ActId} {name : String} (i : ObjId) :
    Untouched o act name (.frozen i) := ⟨by simp, by simp⟩

def Apart (o : ObjId) (act : ActId) (name : String) (ts : List Place) (base : Option RunBase) : Prop :=
  (∀ q ∈ ts, Untouched o act name q.root) ∧ ∀ q, base = some q → Untouched o act name q.root

def Protected (o : ObjId) (act : ActId) (name : String) (ts : List Place) (base : Option RunBase) : Prop :=
  Apart o act name ts base ∨ (ts = [Place.binding act name] ∧ base = none)

theorem write_valid {d : Place} {r : Root} {i : Nat} {ks : List Place}
    (hb : lastBind t r = some (i, ts, ⟨base, ks⟩))
    (hv : refValid t r = true) (ht : ∀ q ∈ ts, q.root ≠ d.root ∨ q = d)
    (hr : ∀ q, base = some q → q.root ≠ d.root) (hk : ∀ q ∈ ks, q.root ≠ d.root) (s a : StrandId) :
    refValid (t.push ⟨s, written d, a, false⟩) r = true := by
  refine valid_push hb hv _ (by simp [last_push, written]) ?_
  intro ev he
  change some (.write d : InvEv Place Root) = some ev at he
  cases he
  refine ⟨List.any_eq_false.mpr ?_, ?_, rfl⟩
  · intro q hq
    rcases ht q hq with ne | eq
    · simp [invalidates, machineRel, Ne.symm ne]
    · simp [invalidates, machineRel, eq]
  · change (base.toList.map (·.toPlace) ++ ks).any (rangePathEnds (.write d)) = false
    apply List.any_eq_false.mpr
    intro q hq
    have diff : q.root ≠ d.root := by
      rcases List.mem_append.mp hq with h | h
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        exact hr b (Option.mem_toList.mp hb)
      · exact hk q h
    simp [rangePathEnds, invalidates, rangePathRel, Place.covers, diff]

theorem Protected.write {r : Root} {i : Nat} {ks : List Place} (p : Protected o act name ts base)
    (away : ∀ q ∈ ks, Untouched o act name q.root)
    (hb : lastBind t r = some (i, ts, ⟨base, ks⟩)) (hv : refValid t r = true) (s a : StrandId) :
    refValid (t.push ⟨s, written (Place.binding act name), a, false⟩) r = true := by
  apply write_valid hb hv
  · intro x hx
    rcases p with ha | ⟨rfl, _⟩
    · exact .inl (ha.1 x hx).2
    · exact .inr (List.mem_singleton.mp hx)
  · intro x hx
    rcases p with ha | ⟨_, rfl⟩
    · exact (ha.2 x hx).2
    · cases hx
  · exact fun x hx => (away x hx).2

/-! ## Installing an owned result in a whole binding -/

/-- A return and a creation both end by writing one whole binding. The
references the store holds avoid an object it does not have, and their last
bindings agree with the trace. -/
structure Installed (o : ObjId) (act : ActId) (name : String) (u v : Store) (t : History)
    (value : Owned) : Prop where
  stores : v = u.setRoot (.binding act name) (some (.owned value))
  tracked : Tracked o u t
  outside : passedRefsOutside u act = true
  user : machineName name = false

variable {value : Owned}

namespace Installed

variable (h : Installed o act name u v t value)
include h

theorem root {r : Root} (hr : Untouched o act name r) : v.root? r = u.root? r := by
  obtain rfl := h.stores
  exact Store.root?_setRoot_other _ _ hr.2

theorem binding {x : String} (hx : x ≠ name) :
    v.root? (.binding act x) = u.root? (.binding act x) :=
  h.root ⟨by simp, by simp [hx]⟩

theorem machine {x : String} (hx : machineName x = true) :
    v.root? (.binding act x) = u.root? (.binding act x) :=
  h.binding (by intro e; rw [e, h.user] at hx; contradiction)

theorem result : v.root? (.binding act name) = some (.owned value) := by
  obtain rfl := h.stores
  exact Store.root?_setRoot_self _ _ _

theorem get {p : Place} (hp : Untouched o act name p.root) : v.get? p = u.get? p := by
  simp only [Store.get?, h.root hp]

theorem existing {p : Place} (hp : Untouched o act name p.root ∨ p = Place.binding act name) :
    v.placeExists p = u.placeExists p := by
  have existsRoot : v.rootExists p.root = u.rootExists p.root := by
    obtain rfl := h.stores
    cases p.root <;> rfl
  rcases hp with hp | rfl
  · simp only [Store.placeExists, existsRoot, Store.holds, Store.get?, h.root hp]
  · simpa [Store.placeExists, Place.binding] using existsRoot

/-- What an entry or argument temporary was passed cannot have either
written root. The test on the base does not require an element. -/
theorem passed {n : String} {x : Held} (hn : (isEntryName n || isArgName n) = true)
    (hx : u.root? (.binding act n) = some x) (ht : x.targets = some ts) :
    Apart o act name ts x.base := by
  have ha := (h.tracked.refs _ _ ts hx ht).1
  have hp : passedOutside act (.binding act n, x) = true :=
    List.all_eq_true.mp h.outside _ (ov_root?_mem hx)
  have self : (act != act) = false := by simp
  simp only [passedOutside, self, hn, Bool.not_true, Bool.false_or, ht,
    Option.getD_some, Bool.and_eq_true, List.all_eq_true] at hp
  refine ⟨fun q hq => ⟨ha.1 q hq, ?_⟩, fun q hq => ⟨ha.2 q hq, ?_⟩⟩
  · intro e
    have hh := hp.1 q hq
    simp [outsideAct, e] at hh
  · intro e
    have hh := hp.2 q (by simp [Held.support, RefSupport.places, hq])
    simp [outsideAct, e] at hh

/-- The root of an atomic statement's state is read from the statement's
binding, which is not the one written, and names an object some reference
selects. -/
theorem start {r : SRoot} (hs : r ≠ .state name) (hn : r ≠ .binding name) :
    rootSel v act r = rootSel u act r ∧ RootsAt (Untouched o act name) (rootSel u act r) := by
  cases r with
  | state x =>
    have hx : x ≠ name := by
      intro e
      exact hs (by rw [e])
    simp only [rootSel, h.binding hx, true_and]
    split
    · rename_i q ks hq
      have away := (h.tracked.refs _ _ [⟨.state q, []⟩] hq rfl).1.1 _ List.mem_cons_self
      exact RootsAt.one ⟨away, by intro e; cases e⟩
    · exact RootsAt.none
  | constant => exact ⟨rfl, RootsAt.one ⟨by simp, by simp⟩⟩
  | binding x =>
    have hx : x ≠ name := by simpa using hn
    exact ⟨rfl, RootsAt.one ⟨by simp [Place.binding], by simp [Place.binding, hx]⟩⟩
  | refParam x =>
    simp only [rootSel, h.machine (entry_machine x), true_and]
    have hn' : (isEntryName (entryName x) || isArgName (entryName x)) = true := by
      simp [ov_isEntryName]
    split
    · rename_i p ks hp
      exact RootsAt.one ((h.passed (ts := [p]) hn' hp rfl).1 p List.mem_cons_self)
    · rename_i p ps ks hp
      have ha := h.passed (ts := ps) hn' hp rfl
      exact RootsAt.elems (ha.2 p rfl) ha.1
    · exact RootsAt.none

theorem word {q : Place} (hq : Untouched o act name q.root) (i : Nat) :
    wordAt v q i = wordAt u q i := by
  unfold wordAt
  rw [h.get (p := q.below [i]) hq]

theorem select_step {step : StepR Ty} (hs : RootsAt (Untouched o act name) sel) :
    ovStep tc val v sel step = ovStep tc val u sel step := by
  cases sel with
  | none => rfl
  | some y =>
    rw [ov_step_some, ov_step_some]
    cases y with
    | elems => cases step <;> rfl
    | one q =>
      have hq : Untouched o act name q.root := hs q.run (.inl (.of_mem (ov_mem_one.mpr rfl) (ov_covers_refl q)))
      have hd : descriptor v q = descriptor u q := by simp only [descriptor, h.word hq]
      cases step <;> simp only [selStep, h.get hq, hd]

theorem select_steps (steps : List (StepR Ty)) (hd : ∀ s ∈ steps, s ≠ .deref)
    (hs : RootsAt (Untouched o act name) sel) :
    steps.foldl (ovStep tc val v) sel = steps.foldl (ovStep tc val u) sel ∧
    RootsAt (Untouched o act name) (steps.foldl (ovStep tc val u) sel) := by
  induction steps generalizing sel with
  | nil => exact ⟨rfl, hs⟩
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, h.select_step hs]
    exact ih (fun y hy => hd y (List.mem_cons_of_mem _ hy)) (hs.step untouched_frozen (hd x List.mem_cons_self))

theorem select {p : RPlace Ty} (hs : p.root ≠ .state name) (hn : p.root ≠ .binding name)
    (hd : ∀ s ∈ p.steps, s ≠ .deref) :
    concretize tc val v act p = concretize tc val u act p ∧
    RootsAt (Untouched o act name) (concretize tc val u act p) := by
  obtain ⟨eq, initial⟩ := h.start hs hn
  unfold concretize
  rw [eq]
  exact h.select_steps (tc := tc) (val := val) p.steps hd initial

theorem bounded {p : RPlace Ty} (hs : p.root ≠ .state name) (hn : p.root ≠ .binding name)
    (hd : ∀ s ∈ p.steps, s ≠ .deref) :
    boundedIn (fun q => q.holds tc val v act) p = boundedIn (fun q => q.holds tc val u act) p := by
  unfold boundedIn
  apply own_all_congr
  intro n _
  try dsimp only
  obtain ⟨eq, roots⟩ := h.select (tc := tc) (val := val) (p := p.take n) hs hn
    (fun x hx => hd x (List.mem_of_mem_take hx))
  have len : lenOf tc val v act (p.take n) = lenOf tc val u act (p.take n) := by
    unfold lenOf
    rw [eq]
    cases he : concretize tc val u act (p.take n) with
    | none => rfl
    | some z =>
      rw [he] at roots
      cases z with
      | elems => rfl
      | one q => exact h.word (roots q.run (.inl (.of_mem (ov_mem_one.mpr rfl) (ov_covers_refl _)))) _
  cases p.steps[n]? with
  | none => rfl
  | some step =>
    cases step <;> simp only [Query.holds, len]
    case page t i =>
      rw [eq]
      cases he : concretize tc val u act (p.take n) with
      | none => rfl
      | some z =>
        rw [he] at roots
        cases z with
        | elems => rfl
        | one q =>
          have hq : Untouched o act name q.root := roots q.run (.inl (.of_mem (ov_mem_one.mpr rfl) (ov_covers_refl _)))
          simp only [Option.any_some, Sel.pageBound, h.word hq]

theorem shaped {p : RPlace Ty} (hs : p.root ≠ .state name) (hn : p.root ≠ .binding name)
    (hd : ∀ s ∈ p.steps, s ≠ .deref) :
    shapedAlong tc val v act p = shapedAlong tc val u act p := by
  unfold shapedAlong
  apply own_all_congr
  intro n _
  try dsimp only
  obtain ⟨eq, roots⟩ := h.select (tc := tc) (val := val) (p := p.take n) hs hn
    (fun x hx => hd x (List.mem_of_mem_take hx))
  cases p.steps[n]? with
  | none => rfl
  | some step =>
    simp only [eq]
    cases he : concretize tc val u act (p.take n) with
    | none => rfl
    | some sel =>
      rw [he] at roots
      change sel.stepShaped tc val v step = sel.stepShaped tc val u step
      cases sel with
      | elems => cases step <;> rfl
      | one q =>
        have hq : Untouched o act name q.root := roots q.run (.inl (.of_mem (ov_mem_one.mpr rfl) (ov_covers_refl _)))
        have hd : descriptor v q = descriptor u q := by simp only [descriptor, h.word hq]
        cases step <;> simp only [Sel.stepShaped, Sel.lenShaped, hd, h.get hq]

theorem location {l : Loc Ty} (hr : Joins.Resolved l) (hs : l.known.root ≠ .state name)
    (he : l.known.root = .binding name → ts = [Place.binding act name] ∧ base = none)
    (hl : locHolds tc val u act l ts base = true) :
    locHolds tc val v act l ts base = true ∧ Protected o act name ts base := by
  by_cases hn : l.known.root = .binding name
  · -- A join can give a cover even when its actual target is the
    -- binding. A nonempty resolved anchor could not cover that root.
    obtain ⟨rfl, rfl⟩ := he hn
    have hg := (encloses_of_selects (Bool.and_eq_true_iff.mp hl).1).1 _ List.mem_cons_self rfl
    have empty : l.known.steps = [] := by
      obtain ⟨q, hq, hc⟩ := hg.reach
      have hp : q.path = [] := by simpa [Place.binding] using (ov_covers_iff.mp hc).2.length_le
      cases eq : l.known.steps with
      | nil => rfl
      | cons step steps =>
        have nd := hr step (by rw [eq]; exact List.mem_cons_self)
        have hd : DeepO (concretize tc val u act l.known) := by
          rw [concretize, eq, hn, List.foldl_cons]
          have deep := ov_deep_step (tc := tc) (val := val) (st := u)
            (o := some (.one (Place.binding act name))) trivial nd
          exact (ov_fold_deep (tc := tc) (val := val) (st := u) steps _ deep).1
        rcases hd q hq with ne | inside
        · exact (ne hp).elim
        · rw [← (ov_covers_iff.mp hc).1] at inside
          exact Bool.noConfusion (show false = true from inside)
    refine ⟨?_, .inr ⟨rfl, rfl⟩⟩
    cases l <;> simp only [Loc.known] at hn empty <;>
      simp [locHolds, locSelects, Sel.matchesCapture, concretizesB, Loc.boundedAt, Loc.known,
        concretize, boundedIn, shapedAlong, empty, hn, rootSel, Sel.places, Sel.holds, ov_covers_refl]
  obtain ⟨eq, roots⟩ := h.select (tc := tc) (val := val) (p := l.known) hs hn hr
  have encl := encloses_of_selects (Bool.and_eq_true_iff.mp hl).1
  have away {q : Place} (at' : q.root.isFrozen = false → Untouched o act name q.root) :
      Untouched o act name q.root := by
    cases r : q.root with
    | frozen i => exact untouched_frozen i
    | _ =>
      have := at' (by rw [r]; rfl)
      rwa [r] at this
  refine ⟨?_, .inl ⟨fun q hq => away fun nf => roots q.run (.inl (encl.1 q hq nf)),
    fun q hq => away (q := q.toPlace) fun nf => roots q (encl.2 q hq nf)⟩⟩
  have boundedEq : l.boundedAt tc val v act = l.boundedAt tc val u act := by
    unfold Loc.boundedAt
    rw [h.bounded (p := l.known) hs hn hr, h.shaped (p := l.known) hs hn hr]
  unfold locHolds at hl ⊢
  rw [boundedEq]
  have ⟨selects, bounds⟩ := Bool.and_eq_true_iff.mp hl
  exact Bool.and_eq_true_iff.mpr ⟨Joins.selects_moved eq (fun q _ entered =>
    entered.kept (fun p hp => h.root (roots.reach p hp)) fun x => h.root (untouched_frozen x)) selects, bounds⟩

/-! ## Types and shapes after the binding write -/

omit [DecidableEq Ty] in
theorem fit {p : Place} (hp : Untouched o act name p.root) (tc : TypeCells Ty) (ty : Ty) :
    holdsFitExcept tc v ty p [] = holdsFitExcept tc u ty p [Place.binding act name] := by
  simp [holdsFitExcept, h.get hp, exemptUnder, Place.covers, Place.binding, hp.2, Ne.symm hp.2]

omit [DecidableEq Ty] in
theorem fit_result (ht : fitsTy tc ty value = true) :
    holdsFitExcept tc v ty (Place.binding act name) [] = true := by
  simpa [holdsFitExcept, exemptUnder, Store.get?, Place.binding, h.result, fitsTyExcept,
    fitsTy] using ht

theorem typed {p : Place} (hp : Untouched o act name p.root) (tc : TypeCells Ty)
    (rt : Root → Option Ty) (ty : Ty) : typedAt tc v rt ty p = typedAt tc u rt ty p := by
  have eq := h.get (p := ⟨p.root, []⟩) hp
  obtain ⟨r, path⟩ := p
  cases r <;> simp only [typedAt, typeUnder, eq]

omit [DecidableEq Ty] in
theorem selected {x : Held} (ha : ∀ q ∈ x.targets.getD [], Untouched o act name q.root)
    (tc : TypeCells Ty) (ty : Ty) :
    selFitsExcept tc v [] ty x.sel? =
      selFitsExcept tc u [Place.binding act name] ty x.sel? := by
  cases x with
  | owned => rfl
  | ref q => exact h.fit (p := q) (ha q List.mem_cons_self) _ _
  | range b es =>
    simp only [Held.sel?, selFitsExcept]
    cases tc.rangeElem? ty with
    | none => rfl
    | some e => exact own_all_congr (fun q hq => h.fit (p := q) (ha q hq) _ _)

theorem binding_type {n : String} {x : Held} (hn : n ≠ name) (hr : u.root? (.binding act n) = some x)
    (ha : ∀ q ∈ x.targets.getD [], Untouched o act name q.root)
    (tc : TypeCells Ty) (rt : Root → Option Ty) (ty : Ty) :
    bindingTyped tc v rt act ty n = bindingTyped tc u rt act ty n := by
  simp only [bindingTyped, h.binding hn, hr]
  cases x with
  | owned => rfl
  | ref q => exact h.typed (p := q) (ha q List.mem_cons_self) _ _ _
  | range b es =>
    cases tc.elem ty with
    | none => rfl
    | some e => exact own_all_congr (fun q hq => h.typed (p := q) (ha q hq) _ _ _)

theorem binding_word {n : String} {x : Held} (hn : n ≠ name) (hr : u.root? (.binding act n) = some x)
    (ha : ∀ q ∈ x.targets.getD [], Untouched o act name q.root)
    (tc : TypeCells Ty) (rt : Root → Option Ty) (ty : Ty) :
    bindingWord tc v rt act ty n = bindingWord tc u rt act ty n :=
  bindingWord_moved hr ((h.binding hn).trans hr) (by
    rintro p ks rfl
    exact ⟨rfl, h.get (p := ⟨p.root, []⟩) (ha p List.mem_cons_self)⟩)

theorem passed_targets {n : String} {x : Held} (hn : (isEntryName n || isArgName n) = true)
    (hx : u.root? (.binding act n) = some x) :
    ∀ q ∈ x.targets.getD [], Untouched o act name q.root := by
  cases ht : x.targets with
  | none => simp
  | some ts => exact (h.passed hn hx ht).1

theorem passed_type {n : String} (hn : (isEntryName n || isArgName n) = true)
    (hm : machineName n = true) (tc : TypeCells Ty) (rt : Root → Option Ty) (ty : Ty) :
    bindingTyped tc v rt act ty n = bindingTyped tc u rt act ty n := by
  cases hx : u.root? (.binding act n) with
  | none => simp only [bindingTyped, h.machine hm, hx]
  | some x =>
    apply h.binding_type _ hx (h.passed_targets hn hx)
    intro eq
    rw [eq, h.user] at hm
    cases hm

theorem passed_word {n : String} (hn : (isEntryName n || isArgName n) = true)
    (hm : machineName n = true) (tc : TypeCells Ty) (rt : Root → Option Ty) (ty : Ty) :
    bindingWord tc v rt act ty n = bindingWord tc u rt act ty n := by
  cases hx : u.root? (.binding act n) with
  | none => simp only [bindingWord, h.machine hm, hx]
  | some x =>
    apply h.binding_word _ hx (h.passed_targets hn hx)
    intro eq
    rw [eq, h.user] at hm
    cases hm

theorem entries_typed (tc : TypeCells Ty) (rt : Root → Option Ty) (b : Body Ty) :
    entriesTyped tc v rt b act = entriesTyped tc u rt b act := by
  unfold entriesTyped
  apply own_all_congr
  intro k _
  have he (x : String) := h.passed_type (by simp [ov_isEntryName]) (entry_machine x) tc rt
  have ha := h.passed_type (by simp [argument_name]) (argument_machine k) tc rt
  have hew (x : String) := h.passed_word (by simp [ov_isEntryName]) (entry_machine x) tc rt
  have haw := h.passed_word (by simp [argument_name]) (argument_machine k) tc rt
  cases b.params[k]? with
  | none => rfl
  | some param =>
    obtain ⟨x, ty, mode⟩ := param
    cases mode <;> first | rfl | simp only [argTyped, he, ha, hew, haw]

omit [DecidableEq Ty] in
theorem entry_fit (tc : TypeCells Ty) (b : Body Ty) :
    entryTargetsFit tc v b act [] = entryTargetsFit tc u b act [Place.binding act name] := by
  unfold entryTargetsFit
  apply own_all_congr
  rintro ⟨x, ty, mode⟩ _
  have eq : selFitsExcept tc v [] ty (rootSel v act (.refParam x)) =
      selFitsExcept tc u [Place.binding act name] ty (rootSel u act (.refParam x)) := by
    simp only [rootSel, h.machine (entry_machine x)]
    cases hx : u.root? (.binding act (entryName x)) with
    | none => rfl
    | some held =>
      have ht := h.selected (h.passed_targets (by simp [ov_isEntryName]) hx) tc ty
      cases held <;> exact ht
  simp only [eq]

omit [DecidableEq Ty] in
theorem live_fit (dest : Receiver rootTy b out act name ty) (hv : fitsTy tc ty value = true)
    (hold : liveFit tc u b act [Place.binding act name] out = true) :
    liveFit tc v b act [] out = true := by
  apply List.all_eq_true.mpr
  intro x hx
  by_cases he : x = name
  · subst x
    simp only [dest.decl, h.fit_result hv]
  have hp : Untouched o act name (Place.binding act x).root :=
    ⟨by simp [Place.binding], by simp [Place.binding, he]⟩
  have before := List.all_eq_true.mp hold x hx
  cases eq : b.decl? x with
  | none => rfl
  | some pair =>
    obtain ⟨valueTy, mode⟩ := pair
    cases mode with
    | ref => rfl
    | own =>
      simpa only [eq, h.fit (p := Place.binding act x) hp] using before

/-- A valid holder selects either unchanged roots or the destination
itself. In the latter case its referent type is the result type. -/
theorem reference {n : String} {x : Held} {want : Ty} {marked : Bool}
    (dest : Receiver rootTy b out act name ty) (hv : fitsTy tc ty value = true) (hn : n ≠ name)
    (hr : u.root? (.binding act n) = some x) (ht : x.targets = some ts)
    (hp : Protected o act name ts x.base)
    (typed : (bindingTyped tc u rootTy act want n || (marked && bindingWord tc u rootTy act want n)) = true)
    (fit : selFitsExcept tc u [Place.binding act name] want x.sel? = true) :
    (bindingTyped tc v rootTy act want n || (marked && bindingWord tc v rootTy act want n)) = true ∧
      selFitsExcept tc v [] want x.sel? = true := by
  rcases hp with ha | ⟨he, hb⟩
  · have away : ∀ q ∈ x.targets.getD [], Untouched o act name q.root := by
      rw [ht]
      exact ha.1
    rw [h.binding_type hn hr away, h.binding_word hn hr away, h.selected away]
    exact ⟨typed, fit⟩
  cases x with
  | owned => cases ht
  | range => cases hb
  | ref p =>
    have hp : p = Place.binding act name := by simpa [Held.targets, he] using ht
    subst p
    have eq : ty = want := by
      simpa [bindingTyped, bindingWord, wordTyped_root, hr, typedAt, Place.binding, dest.stack, typeUnder, Place.covers] using typed
    subst want
    exact ⟨by simp [bindingTyped, h.binding hn, hr, typedAt, Place.binding, dest.stack,
      typeUnder, Place.covers], h.fit_result hv⟩

end Installed

/-! ## Bindings in the running activation -/

theorem held_set (r : Root) (x : Owned) (hf : heldWellFormed u act = true) :
    heldWellFormed (u.setRoot r (some (.owned x))) act = true := by
  obtain ⟨hp, hg⟩ := Bool.and_eq_true_iff.mp hf
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | old
    · cases r <;> simp [passedOutside, Held.targets, Held.support, Held.base, Held.selectors, RefSupport.places]
    exact List.all_eq_true.mp hp _ (List.mem_filter.mp old).1
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | old
    · rfl
    exact List.all_eq_true.mp hg _ (List.mem_filter.mp old).1

/-- For the actual selection of a valid holder, the only permitted
target in this binding is the binding itself. A range also has a base,
even if it selected no elements. -/
def WholeTargets (tc : TypeCells Ty) (val : Valuation) (u : Store) (act : ActId)
    (out : AState Ty) (name : String) : Prop :=
  ∀ z ∈ out.holders, z.invalid = none → ∀ l ∈ z.targets, Joins.Resolved l ∧ l.known.root ≠ .state name ∧
    (l.known.root = .binding name → ∀ x ts, u.root? (.binding act z.name) = some x →
      x.targets = some ts → locHolds tc val u act l ts x.base = true →
      ts = [Place.binding act name] ∧ x.base = none)

omit [DecidableEq Ty] in
theorem selected_whole (sel : locHolds tc val u act (.path (wholeOf name)) ts base = true) :
    ts = [Place.binding act name] ∧ base = none := by
  simpa [locHolds, locSelects, Sel.matchesCapture, wholeOf, concretize, rootSel, Loc.boundedAt,
    Loc.known, boundedIn, shapedAlong] using sel

/-- A write of a whole binding leaves selecting the binding, of the references
the analysis holds valid, only those to the whole of it, where none of them
selects inside it. -/
theorem wholeTargets_of_clear {allow : SRoot → Prop} (hg : Joins.Good allow out) (off : ∀ r, allow r → r ≠ .state name)
    (clear : ∀ z ∈ out.holders, z.invalid = none → ∀ x, u.root? (.binding act z.name) = some x →
      x.selectsInside (Place.binding act name) = false) :
    WholeTargets tc val u act out name := by
  intro z hz hv l hl
  obtain ⟨nd, root⟩ := hg.holders.paths z hz l hl
  refine ⟨nd, by rw [Joins.known_root]; exact off _ root, ?_⟩
  intro same x ts hx ht hit
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp hit).1
  have start := Joins.enclose_prefix (tc := tc) (v := val) (st := u) l.known.steps
    (rootSel u act l.known.root) nd encl
  rw [same] at start
  have roots : RootsAt (· = Root.binding act name) (rootSel u act (.binding name)) :=
    RootsAt.one (p := Place.binding act name) rfl
  have avoid := clear z hz hv x hx
  cases x with
  | owned => cases ht
  | range q es =>
    have hr : q.root = Root.binding act name := roots q (start.2 q rfl)
    obtain ⟨⟨r, path⟩, _⟩ := q
    change r = _ at hr
    subst hr
    simp [Held.selectsInside, Place.covers, Place.binding] at avoid
  | ref q =>
    have eq : [q] = ts := Option.some.inj ht
    subst ts
    have hr : q.root = Root.binding act name := roots q.run (.inl (start.1 q List.mem_cons_self))
    obtain ⟨r, path⟩ := q
    change r = _ at hr
    subst hr
    have hp : path = [] := by simpa [Held.selectsInside, Place.covers, Place.binding] using avoid
    subst hp
    exact ⟨rfl, rfl⟩

omit [DecidableEq Ty] in
/-- Where the one location of a valid holder rooted at the binding is the
binding itself, a selection of it is the whole binding. -/
theorem whole_of_paths (paths : ∀ h ∈ out.holders, h.invalid = none → ∀ l ∈ h.targets,
    Joins.Resolved l ∧ l.known.root ≠ .state name ∧ (l.known.root = .binding name → l = .path (wholeOf name))) :
    WholeTargets tc val u act out name := by
  intro z hz hv l hl
  obtain ⟨hr, hs, he⟩ := paths z hz hv l hl
  refine ⟨hr, hs, ?_⟩
  intro hn x ts _ _ sel
  rw [he hn] at sel
  exact selected_whole sel

namespace Installed

variable (h : Installed o act name u v t value)
include h

theorem activation {r : Root} (hr : r ∈ v.activationRoots act) :
    ∃ n, r = .binding act n ∧ (n = name ∨ r ∈ u.activationRoots act) := by
  obtain ⟨⟨q, x⟩, hx, he⟩ := List.mem_filterMap.mp hr
  cases q with
  | binding a n =>
    by_cases ha : a = act
    · subst a
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at he
      subst r
      refine ⟨n, rfl, ?_⟩
      obtain rfl := h.stores
      rcases List.mem_cons.mp hx with eq | tail
      · exact .inl (Root.binding.inj (Prod.mk.inj eq).1).2
      · exact .inr (List.mem_filterMap.mpr ⟨(_, _), (List.mem_filter.mp tail).1, by simp⟩)
    · simp [ha] at he
  | _ => simp at he

omit [DecidableEq Ty] in
theorem owners (dest : Receiver rootTy b out act name ty)
    (hold : ownersLive u b act [Place.binding act name] [] out = true) :
    ownersLive v b act [] [] out = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, rfl⟩
  intro r hr
  obtain ⟨n, rfl, hx⟩ := h.activation hr
  by_cases e : n = name
  · subst n
    simp [h.result, dest.decl, dest.live]
  have old := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hold).1 _ (hx.resolve_left e)
  simpa only [h.binding e] using old

omit [DecidableEq Ty] in
/-- At a pending write, the destination owns no allocation, so it can contain
no live selecting set. -/
theorem selector_roots {x : Held}
    (own : ownersLive u b act [Place.binding act name] [] out = true)
    (live : selectorRootsLive u x = true) :
    (∀ q ∈ x.selectors, Untouched o act name q.root) ∧ selectorRootsLive v x = true := by
  have free := List.all_eq_true.mp (Bool.and_eq_true_iff.mp own).2 _ List.mem_cons_self
  have away : ∀ q ∈ x.selectors, Untouched o act name q.root := by
    intro q hq
    have work := RowOwners.selector_owner (s := u) (q := q) (List.all_eq_true.mp live q hq)
    constructor
    · intro eq
      rw [eq, h.tracked.empty] at work
      cases work
    · intro eq
      rw [eq] at work
      cases hr : u.root? (.binding act name) with
      | none => simp [hr] at work
      | some val =>
        simp [hr] at work
        simp [Store.get?, Place.binding, hr, work] at free
  refine ⟨away, List.all_eq_true.mpr ?_⟩
  intro q hq
  rw [h.get (away q hq)]
  exact List.all_eq_true.mp live q hq

omit [DecidableEq Ty] in
theorem temporaries (own : ownersLive u b act [Place.binding act name] [] out = true)
    (hold : temporariesFit tc u b act [Place.binding act name] = true) :
    temporariesFit tc v b act [] = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨n, rfl, hx⟩ := h.activation hr
  cases arg : isArgName n with
  | false => simp only [arg, Bool.not_false, Bool.true_or]
  | true =>
    have ne : n ≠ name := by
      intro e
      have hm := arg_reserved arg
      rw [e, h.user] at hm
      cases hm
    have old := List.all_eq_true.mp hold _ (hx.resolve_left ne)
    have hp : Untouched o act name (Place.binding act n).root :=
      ⟨by simp [Place.binding], by simp [Place.binding, ne]⟩
    simp only [arg, Bool.not_true, Bool.false_or] at old
    simp only [h.binding ne, arg, Bool.not_true, Bool.false_or]
    cases hx' : u.root? (.binding act n) with
    | none => cases (List.range b.params.length).find? (tempName "arg" · == n) <;> rfl
    | some held =>
      have eq := h.selected (h.passed_targets (by simp [arg]) hx') tc
      cases hi : (List.range b.params.length).find? (tempName "arg" · == n) with
      | none => simpa only [hx', hi] using old
      | some i =>
        have keep (live : selectorRootsLive u held = true) := (h.selector_roots own live).2
        cases he : b.params[i]? with
        | none => cases held <;> simpa only [hx', hi, he] using old
        | some param =>
          obtain ⟨x, ty, mode⟩ := param
          cases mode <;> cases held <;>
            simp only [hx', hi, he, h.fit (p := Place.binding act n) hp, eq, Bool.and_eq_true] at old ⊢
          all_goals first | exact old | exact ⟨old.1, keep old.2⟩

omit [DecidableEq Ty] in
theorem apart (b : Body Ty) : rowsApartHeld v b act = rowsApartHeld u b act := by
  have same (x n : String)
      (hn : n ∈ entryName x :: ((b.params.findIdx? (·.1 == x)).map (tempName "arg")).toList) :
      v.root? (.binding act n) = u.root? (.binding act n) := by
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.machine (entry_machine x)
    cases hi : b.params.findIdx? (·.1 == x) with
    | none => simp [hi] at hn
    | some i =>
      have he : n = tempName "arg" i := by simpa [hi] using hn
      subst n
      exact h.machine (argument_machine i)
  unfold rowsApartHeld
  apply own_all_congr
  intro e _
  apply congrArg (fun x => (e.cat != .writes) || x)
  apply own_all_congr
  intro e' _
  apply congrArg (fun x => (e'.path.param == e.path.param) || x)
  apply own_all_congr
  rintro ⟨n, m⟩ hm
  obtain ⟨ha, hb⟩ := List.of_mem_zip hm
  simp only [same e.path.param n ha, same e'.path.param m hb]

/-- Use the same selection for the holder's type, fit and trace validity.
The trace test also examines the base when the list of targets is empty. -/
theorem holder {after : History} (dest : Receiver rootTy b out act name ty)
    (resultFit : fitsTy tc ty value = true) (paths : WholeTargets tc val u act out name)
    (before : frameAgrees tc val u t rootTy b act [Place.binding act name] [] out = true)
    (s a : StrandId) (trace : after = t.push ⟨s, written (Place.binding act name), a, false⟩)
    (z : Holder Ty) (hm : z ∈ out.holders) (hv : z.invalid = none) :
    holderTyped tc v rootTy b act z = true ∧
    ∃ x ts, v.root? (.binding act z.name) = some x ∧ x.targets = some ts ∧
      z.targets.any (fun l => locHolds tc val v act l ts x.base) = true ∧
      ts.all v.placeExists = true ∧
      refValid after (.binding act z.name) = true ∧
      heldFits tc v [] b z.name x = true := by
  obtain ⟨x, ts, hx, ht, locs, exist, valid, fit⟩ := holder_of_frameAgrees before hm hv
  obtain ⟨l, hl, sel⟩ := List.any_eq_true.mp locs
  obtain ⟨hr, hs, he⟩ := paths z hm hv l hl
  obtain ⟨kept, protectedPlaces⟩ := h.location hr hs (fun hn => he hn x ts hx ht sel) sel
  obtain ⟨i, last⟩ := (h.tracked.refs _ _ _ hx ht).2
  simp only [frameAgrees, refsTyped, Bool.and_eq_true, List.all_eq_true] at before
  have typed := before.1.2.1.2.2 z hm
  obtain ⟨want, decl, shape, live⟩ : ∃ want, b.decl? z.name = some (want, .ref) ∧
      selFitsExcept tc u [Place.binding act name] want x.sel? = true ∧ selectorRootsLive u x = true := by
    unfold heldFits at fit
    split at fit
    · exact ⟨_, by assumption, Bool.and_eq_true_iff.mp fit⟩
    · contradiction
  obtain ⟨away, live'⟩ := h.selector_roots before.1.1.2 live
  have valid' : refValid after (.binding act z.name) = true := by
    subst trace
    exact protectedPlaces.write away last valid s a
  have ne : z.name ≠ name := by
    intro eq
    rw [eq, dest.decl] at decl
    cases decl
  simp only [hv, Option.isSome_none, Bool.false_or, holderTyped, decl] at typed
  obtain ⟨typed', fit'⟩ := h.reference dest resultFit ne hx ht protectedPlaces typed shape
  refine ⟨by simpa only [holderTyped, decl] using typed', x, ts, (h.binding ne).trans hx, ht,
    List.any_eq_true.mpr ⟨l, hl, kept⟩, List.all_eq_true.mpr ?_, valid',
    by simp only [heldFits, decl, fit', live', Bool.and_true]⟩
  intro q hq
  have ok : Untouched o act name q.root ∨ q = Place.binding act name := by
    rcases protectedPlaces with ha | ⟨rfl, _⟩
    · exact .inl (ha.1 q hq)
    · exact .inr (List.mem_singleton.mp hq)
  rw [h.existing ok]
  exact List.all_eq_true.mp exist q hq

/-- Discharge the one exemption left by the row. No release is pending. -/
theorem agrees {after : History} (dest : Receiver rootTy b out act name ty)
    (resultFit : fitsTy tc ty value = true) (paths : WholeTargets tc val u act out name)
    (before : frameAgrees tc val u t rootTy b act [Place.binding act name] [] out = true)
    (s a : StrandId) (trace : after = t.push ⟨s, written (Place.binding act name), a, false⟩) :
    frameAgrees tc val v after rootTy b act [] [] out = true := by
  have kept := h.holder dest resultFit paths before s a trace
  simp only [frameAgrees, refsTyped, fitsIn, Bool.and_eq_true] at before ⊢
  obtain ⟨⟨⟨⟨⟨live, entry⟩, temps⟩, owners⟩, ⟨⟨apart, entries, _⟩, wf⟩⟩, _⟩ := before
  rw [h.entry_fit, h.apart, h.entries_typed]
  refine ⟨⟨⟨⟨⟨h.live_fit dest resultFit live, entry⟩, h.temporaries owners temps⟩, h.owners dest owners⟩,
    ⟨⟨apart, entries, List.all_eq_true.mpr ?_⟩, ?_⟩⟩, List.all_eq_true.mpr ?_⟩
  · intro z hz
    cases hv : z.invalid with
    | some => rfl
    | none => exact (kept z hz hv).1
  · obtain rfl := h.stores
    exact held_set _ _ wf
  · intro z hz
    cases hv : z.invalid with
    | some => rfl
    | none =>
      obtain ⟨_, x, ts, hx, ht, sel, exist, valid, fit⟩ := kept z hz hv
      simp only [Option.isSome_none, Bool.false_or, hx, ht, Bool.and_eq_true]
      exact ⟨⟨⟨sel, exist⟩, valid⟩, fit⟩

end Installed

end Creation
end Kernel
