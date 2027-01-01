module

public import Whitefoot.DescribeProof.Others.Edges
public import Whitefoot.DescribeProof.ScopeRoots

/-!
# What each edge of a statement does to the bindings of a state (part L8, #2350)

Each edge of the symbolic code gives a root only to a binding its statement
binds by then, and goes where `keeps_to` can compare the scopes
(`symEdges_brings`). So after its acts each root a point keeps leaves or is one
that the edge's target keeps.
-/

@[expose] public section


namespace Kernel.DescribeProof.ScopeRoots

open FormsProof (leavingScope)
open RootTypes (Finishing leaving)
open _root_.Kernel.DescribeProof.Formed hiding Plain Goes

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt} {t : Tree} {r : String} {est : List String}

/-! ## The acts of an edge -/

/-- The bindings an edge's acts may give a root. -/
def Given (f : SourceFn) (pt : SourcePt) (est : List String) (r : String) : Prop :=
  r ∈ est ∨ (pt.phase < 20 ∧ Receives f pt.pos r) ∨ Here f pt.pos pt.phase r

/-- The act gives the state the root. -/
def Roots : Act σ → String → Prop
  | .declare _ root _ _, r => r = root
  | .atomic root _ _ _, r => r = root
  | .constant _ k, r => r = State.constRootName k
  | _, _ => False

/-- An act gives a root to no binding but one of those. -/
def Fair (f : SourceFn) (pt : SourcePt) (est : List String) : Act σ → Prop
  | .declare _ r _ _ => r ∈ bindingRoots f → Given f pt est r
  | .atomic r _ _ _ => r ∈ bindingRoots f → Given f pt est r
  | .constant _ k => State.constRootName k ∈ bindingRoots f → Given f pt est (State.constRootName k)
  | _ => True

def Named (f : SourceFn) (pt : SourcePt) (est : List String) (acts : List (Act σ)) : Prop :=
  ∀ act ∈ acts, Fair f pt est act

/-- One of the acts gives the state the root. -/
def Makes (acts : List (Act σ)) (r : String) : Prop := ∃ act ∈ acts, Roots act r

theorem named_nil : Named (σ := σ) f pt est [] := fun _ h => by cases h

theorem named_append {xs ys : List (Act σ)} (h : Named f pt est xs) (h' : Named f pt est ys) :
    Named f pt est (xs ++ ys) := fun a mem => (List.mem_append.mp mem).elim (h a) (h' a)

theorem named_cons {a : Act σ} {xs : List (Act σ)} (h : Fair f pt est a) (h' : Named f pt est xs) :
    Named f pt est (a :: xs) := fun b mem => (List.mem_cons.mp mem).elim (fun e => e ▸ h) (h' b)

theorem named_map {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x ∈ l, Fair f pt est (g x)) :
    Named f pt est (l.map g) := fun a mem => by
  obtain ⟨x, there, rfl⟩ := List.mem_map.mp mem
  exact h x there

theorem named_flat {α : Type _} {l : List α} {g : α → List (Act σ)} (h : ∀ x ∈ l, Named f pt est (g x)) :
    Named f pt est (l.flatMap g) := fun a mem => by
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.mp mem
  exact h x there a mem

theorem named_rootless {acts : List (Act σ)} (h : Rootless acts) : Named f pt est acts := fun a mem => by
  have := h a mem
  cases a <;> first | trivial | exact absurd this (by simp [rooting])

theorem Named.wider {acts : List (Act σ)} (h : Named f pt [] acts) : Named f pt est acts := fun a mem => by
  have := h a mem
  cases a <;> first
    | trivial
    | exact fun root => (this root).elim (fun no => absurd no List.not_mem_nil) .inr

theorem Named.made {acts : List (Act σ)} (h : Named f pt est acts) (root : r ∈ bindingRoots f)
    (made : Makes acts r) : Given f pt est r := by
  obtain ⟨act, mem, is⟩ := made
  have fair := h act mem
  cases act <;> first
    | exact False.elim is
    | (cases is
       exact fair root)

theorem makes_append {xs ys : List (Act σ)} : Makes (xs ++ ys) r → Makes xs r ∨ Makes ys r := by
  rintro ⟨act, mem, is⟩
  exact (List.mem_append.mp mem).imp (fun h => ⟨act, h, is⟩) fun h => ⟨act, h, is⟩

theorem makes_leaving {left : List String} : ¬Makes (leaving (σ := σ) left) r := by
  rintro ⟨_, mem, is⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  exact is

theorem makes_rootless {acts : List (Act σ)} (h : Rootless acts) : ¬Makes acts r := by
  rintro ⟨act, mem, is⟩
  have still := h act mem
  cases act <;> first
    | exact False.elim is
    | exact absurd still (by simp [rooting])

/-! ## Where an edge goes -/

/-- A point an edge may go to, where `keeps_to` compares the scopes. -/
structure Goes (f : SourceFn) (pt : SourcePt) (d : SPos) (ph : Nat) : Prop where
  part : ph ≠ afterPartMove
  value : Valued f d → ph = 0 ∨ d = pt.pos
  ends : prodAt f.body pt.pos = some "let_stmt" → Finishing pt.phase → d = pt.pos ∧ Finishing ph
  completes : pt.phase = 12 → d = pt.pos ∧ (ph = 12 ∨ ph = 13)

def Aims (f : SourceFn) (pt : SourcePt) (q : Option Arrival) : Prop := ∀ a, q = some a → Goes f pt a.1.1 a.1.2

/-- The point is at no phase that finishes a return from a binding statement and
at no completion. -/
def Quiet (f : SourceFn) (pt : SourcePt) : Prop :=
  (prodAt f.body pt.pos = some "let_stmt" → ¬Finishing pt.phase) ∧ pt.phase ≠ 12

theorem goes_through {a : Arrival} (h : Goes f pt a.1.1 a.1.2) :
    Goes f pt (throughCompletion f.body pt.pos pt.phase a).1.1 (throughCompletion f.body pt.pos pt.phase a).1.2 := by
  unfold throughCompletion
  split
  · exact ⟨show (12 : Nat) ≠ 11 by decide, fun _ => .inr rfl, fun _ _ => ⟨rfl, .inr (.inr (.inl rfl))⟩,
      fun _ => ⟨rfl, .inl rfl⟩⟩
  · exact h

theorem Quiet.goes (quiet : Quiet f pt) {d : SPos} {ph : Nat} (part : ph ≠ afterPartMove)
    (value : Valued f d → ph = 0 ∨ d = pt.pos) : Goes f pt d ph :=
  ⟨part, value, fun kind fin => absurd fin (quiet.1 kind), fun twelve => absurd twelve quiet.2⟩

theorem valued_prod {pos : SPos} (h : Valued f pos) : prodAt f.body pos = some "let_stmt" := by
  obtain ⟨t, at_, is⟩ := h
  unfold prodAt
  rw [at_, Option.map_some, value_let is]

theorem other_valued {pos : SPos} {p : String} (prod : prodAt f.body pos = some p) (ne : p ≠ "let_stmt") :
    ¬Valued f pos := fun h => ne (Option.some.inj (prod.symm.trans (valued_prod h)))

theorem block_even {body ss : List Tree} {b : SPos} (block : blockAt body b = some ss) : b.length % 2 = 0 := by
  rcases List.eq_nil_or_concat b with rfl | ⟨q, k, rfl⟩
  · rfl
  · rw [List.concat_eq_append, blockAt_snoc] at block
    obtain ⟨s, at_, _⟩ := Option.bind_eq_some_iff.mp block
    have odd := stmtAt_length _ _ _ at_
    rw [List.concat_eq_append, List.length_append, List.length_singleton]
    omega

/-- A join point is at a binding of a started call, whose value is no block. -/
theorem joined_valued {ss : List Tree} {b : SPos} {key : Option Nat} {s : Nat} (block : blockAt f.body b = some ss)
    (mem : s ∈ joinsAt f.body b ss key) : ¬Valued f (b ++ [s]) := by
  rintro ⟨t, at_, is⟩
  obtain ⟨t', _, _, at', spawn, _⟩ := mem_joinsAt mem
  rw [stmtAt_snoc b _ _ (block_even block), block, Option.bind_some, at'] at at_
  cases at_
  rw [spawn_plain spawn] at is
  cases is

/-- Between statements control arrives at a statement whose value is a block only
at its first row. -/
theorem resume_valued : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival),
    resumeCore f.body fuel here b i = some a → a.1.2 ≠ afterPartMove ∧ (Valued f a.1.1 → a.1.2 = 0) := by
  intro fuel
  induction fuel with
  | zero => intro here b i a h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i a h
    cases block : blockAt f.body b with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      rcases resume_cases block h with ⟨s, mem, eq⟩ | ⟨j, _, eq, _⟩ | ⟨_, _, _, rest⟩
      · rw [eq]
        exact ⟨show (5 : Nat) ≠ 11 by decide, fun v => absurd v (joined_valued block mem)⟩
      · rw [eq]
        exact ⟨show (0 : Nat) ≠ 11 by decide, fun _ => rfl⟩
      · rcases rest with ⟨kind, eq⟩ | ⟨_, _, r, inner, eq⟩ | ⟨kind, eq⟩ | ⟨kind, eq⟩ | ⟨_, r, inner, eq⟩
        · rw [eq]
          exact ⟨show (1 : Nat) ≠ 11 by decide, fun v => absurd v (other_valued kind (by decide))⟩
        · rw [← eq]
          exact ih _ _ _ _ inner
        · rw [eq]
          exact ⟨show (3 : Nat) ≠ 11 by decide, fun v => absurd v (other_valued kind (by decide))⟩
        · rw [eq]
          exact ⟨show (7 : Nat) ≠ 11 by decide, fun v => absurd v (other_valued kind (by decide))⟩
        · rw [← eq]
          exact ih _ _ _ _ inner

section Places

variable (quiet : Quiet f pt)
include quiet

theorem aims_walk {fuel : Nat} {here : Bool} {b : SPos} {i : Nat} : Aims f pt (resumeCore f.body fuel here b i) :=
  fun a h => quiet.goes (resume_valued _ _ _ _ a h).1 fun v => .inl ((resume_valued _ _ _ _ a h).2 v)

theorem aims_follow (q : SPos) : Aims f pt (followingWith f.body q) := aims_walk quiet

theorem aims_enter (q : SPos) (k : Nat) : Aims f pt (enterWith f.body q k) := aims_walk quiet

theorem aims_join (b : SPos) (ss : List Tree) (key : Option Nat) : Aims f pt (joinTarget f.body b ss key) :=
  aims_walk quiet

theorem aims_own (phase : Nat) {passed : List Passed} (part : phase ≠ 11) :
    Aims f pt (some ((pt.pos, phase), passed)) := fun _ e => by
  cases e
  exact quiet.goes part fun _ => .inr rfl

theorem aims_resume {q : Option Arrival} (h : Aims f pt q) :
    Aims f pt (q.map (stmtContinuation posInfo f pt.pos)) := fun a e => by
  obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.mp e
  unfold stmtContinuation
  split
  · exact h b found
  · exact quiet.goes (show (1 : Nat) ≠ 11 by decide) fun _ => .inr rfl

theorem aims_test {s : Tree} {k : Nat} : Aims f pt (testEdge f.body pt.pos s (followingWith f.body pt.pos) k) := by
  unfold testEdge
  split
  · exact aims_enter quiet _ _
  · exact aims_follow quiet _

theorem aims_target {gone : List String} {s : Tree} {k : Nat} {q : Option Arrival} (h : Aims f pt q) :
    Aims f pt (testTarget posInfo f pt.pos pt.phase gone s k q) := fun a e => by
  unfold testTarget at e
  obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.mp e
  dsimp only
  split
  · exact goes_through (h b found)
  · refine quiet.goes (fun e => ?_) fun _ => .inr rfl
    have e : 20 + k = 11 := e
    omega

theorem aims_loop {q : SPos} (kind : ((stmtAt f.body q).map (·.stmt.prod) == some "for_stmt") = true) :
    Aims f pt (some ((q, 3), [])) := fun _ e => by
  cases e
  exact quiet.goes (show (3 : Nat) ≠ 11 by decide) fun v =>
    absurd v (other_valued (p := "for_stmt") (beq_iff_eq.mp kind) (by decide))

end Places

theorem aims_none : Aims f pt none := fun _ h => by cases h

/-- A return that is being finished goes on at its own statement. -/
theorem aims_finish {p : Nat} (fin : Finishing p) (twelve : pt.phase = 12 → p = 13) :
    Aims f pt (some ((pt.pos, p), [])) := fun _ e => by
  cases e
  refine ⟨fun h => ?_, fun _ => .inr rfl, fun _ _ => ⟨rfl, fin⟩, fun h => ⟨rfl, .inr (twelve h)⟩⟩
  unfold Finishing at fin
  have h : p = 11 := h
  omega

/-! ## What an edge does -/

/-- After an edge's acts each root its source keeps, or its acts make, leaves the
state or is one its target keeps. -/
def Brings (f : SourceFn) (pt : SourcePt) (e : SymEdge σ) : Prop :=
  ∃ core left, (match e.call with
    | some c => c.after
    | none => e.acts) = core ++ leaving left ∧
    ∀ r ∈ bindingRoots f, (Kept f pt.pos pt.phase r ∨ Makes e.acts r ∨ ∃ c, e.call = some c ∧ Makes c.after r) →
      r ∈ left ∨ Kept f e.dst.pos e.dst.phase r

def AllBring (f : SourceFn) (pt : SourcePt) (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, e.exit = none → Brings f pt e

theorem bring_nil : AllBring (σ := σ) f pt [] := fun _ h => by cases h

theorem bring_append {xs ys : List (SymEdge σ)} (h : AllBring f pt xs) (h' : AllBring f pt ys) :
    AllBring f pt (xs ++ ys) := fun e mem => (List.mem_append.mp mem).elim (h e) (h' e)

theorem bring_flat {α : Type _} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, AllBring f pt (g x)) :
    AllBring f pt (l.flatMap g) := fun e mem => by
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.mp mem
  exact h x there e mem

theorem bring_zip {α : Type _} {l : List α} {g : α × Nat → List (SymEdge σ)}
    (h : ∀ x ∈ l, ∀ k, AllBring f pt (g (x, k))) : AllBring f pt (l.zipIdx.flatMap g) :=
  bring_flat fun ⟨x, k⟩ mem => h x (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)) k

theorem bring_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ}
    (same : ∀ e, (g e).dst = e.dst ∧ (g e).exit = e.exit ∧ (g e).call = e.call ∧ (g e).acts = e.acts)
    (h : AllBring f pt es) : AllBring f pt (es.map g) := fun e mem none_ => by
  obtain ⟨e', there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨dst, exit, call, acts⟩ := same e'
  have := h e' there (exit.symm.trans none_)
  unfold Brings at this ⊢
  rwa [dst, call, acts]

section Source

variable {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

/-- An edge made to a point with the scopes' releases brings each root on, where
each root its acts make is one of `Given` or one its target keeps. -/
theorem mk_brings_to (stands : stmtAt f.body pt.pos = some t) {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} (goes : Aims f pt q)
    (apart : ∀ x ∈ est, ¬Own f pt.pos x)
    (made : ∀ r ∈ bindingRoots f, (Makes acts r ∨ ∃ c, call = some c ∧ Makes c.after r) → Given f pt est r ∨
      ∀ a, q = some a → Kept f (throughCompletion f.body pt.pos pt.phase a).1.1
        (throughCompletion f.body pt.pos pt.phase a).1.2 r) :
    AllBring f pt (mkEdge f pt est k q acts call owns) := by
  have prod : prodAt f.body pt.pos = some t.stmt.prod := by simp [prodAt, stands]
  intro e he _
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, at_, he⟩ := List.mem_map.mp he
  obtain ⟨a, found, through⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp at_)
  have to := goes_through (goes a found)
  rw [through] at to
  have moves : ∀ r, Kept f pt.pos pt.phase r ∨ Given f pt est r →
      r ∈ leavingRootsBy posInfo f pt.pos pt.phase pos phase est ∨ Kept f pos phase r := fun r has =>
    keeps_to reads hf stands has to.part to.value (fun kind => to.ends (prod.trans (congrArg some kind)))
      to.completes apart
  have makes : ∀ r ∈ bindingRoots f, (Makes acts r ∨ ∃ c, call = some c ∧ Makes c.after r) →
      r ∈ leavingRootsBy posInfo f pt.pos pt.phase pos phase est ∨ Kept f pos phase r := fun r root has => by
    rcases made r root has with given | kept
    · exact moves r (.inr given)
    · have kept := kept a found
      rw [through] at kept
      exact .inr kept
  dsimp only at he
  cases call with
  | none =>
    subst he
    refine ⟨acts, _, rfl, fun r root has => ?_⟩
    rcases has with kept | made | ⟨_, no, _⟩
    · exact moves r (.inl kept)
    · exact makes r root (.inl ((makes_append made).resolve_right makes_leaving))
    · cases no
  | some c =>
    subst he
    refine ⟨c.after, _, rfl, fun r root has => ?_⟩
    rcases has with kept | made | ⟨_, same, made⟩
    · exact moves r (.inl kept)
    · exact makes r root (.inl made)
    · cases same
      exact makes r root (.inr ⟨c, rfl, (makes_append made).resolve_right makes_leaving⟩)

theorem mk_brings (stands : stmtAt f.body pt.pos = some t) {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} (goes : Aims f pt q)
    (apart : ∀ x ∈ est, ¬Own f pt.pos x) (named : Named f pt est acts)
    (after : ∀ c, call = some c → Named f pt est c.after) : AllBring f pt (mkEdge f pt est k q acts call owns) :=
  mk_brings_to reads hf stands goes apart fun _ root has => .inl <| has.elim (named.made root)
    fun ⟨c, called, made⟩ => (after c called).made root made

end Source

end Kernel.DescribeProof.ScopeRoots
