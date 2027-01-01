module

public import Whitefoot.CalleeLedger
public import Whitefoot.ConcurrencyProof.JoinLaunch

/-! # The frames from a running strand through its waiting starters

Only a function's origin must be a prefix of those above it. Two adjacent
member frames can be siblings. Each such frame reads in the same body as
the next frame below it, on this stack or on its starter's stack. -/

@[expose] public section


namespace Kernel.CalleeRows

open DescribeProof.MemberStacks FrameStep StrandOrigins

abbrev Frames := List (Frame SourcePt)

variable {ms : Ledger} {c : Started SiteCode} {f g h : Frame SourcePt} {fs gs : Frames}
  {m n : Machine SourcePt} {st t : Strand SourcePt} {p : Option (Frame SourcePt)}
  {s y : StrandId} {q : SourcePt}

def BelowOrigin (o : StrandId) (fs : Frames) : Prop :=
  ∀ f ∈ fs, f.point.memberOf = none → f.origin <+: o

def Chain (c : Started SiteCode) : Frames → Prop
  | [] => True
  | f :: fs => c.code.Good f.point ∧ BelowOrigin f.origin fs ∧
      (f.point.memberOf ≠ none → ∀ g rest, fs = g :: rest → f.readAct = g.readAct) ∧ Chain c fs

theorem Chain.rest (ch : Chain c (f :: fs)) : Chain c fs := ch.2.2.2

theorem Chain.below (ch : Chain c (f :: fs)) : BelowOrigin f.origin (f :: fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | mem
  · exact fun _ => List.prefix_refl _
  · exact ch.2.1 g mem

theorem Chain.resume (ch : Chain c (f :: fs)) (good : c.code.Good g.point)
    (act : g.act = f.act) (origin : g.origin = f.origin)
    (same : g.point.memberOf = f.point.memberOf) : Chain c (g :: fs) := by
  refine ⟨good, origin.symm ▸ ch.2.1, ?_, ch.rest⟩
  intro role next rest eq
  exact (same_read act same).trans (ch.2.2.1 (same ▸ role) next rest eq)

theorem fresh (good : c.code.Good h.point) (body : h.point.memberOf = none)
    (below : BelowOrigin h.origin fs) (ch : Chain c fs) : Chain c (h :: fs) :=
  ⟨good, below, fun role => (role body).elim, ch⟩

theorem wrap (good : c.code.Good h.point) (role : Wraps f.readAct h.point)
    (pre : f.origin <+: h.origin) (ch : Chain c (f :: fs)) : Chain c (h :: f :: fs) := by
  obtain ⟨_, _, entry⟩ := role
  refine ⟨good, fun g mem body => (ch.below g mem body).trans pre, ?_, ch⟩
  intro _ g rest eq
  cases eq
  exact readAct_of_some entry

/-- Members installed in order have a common reading even though their
activation numbers and origins differ. -/
theorem ordered (ch : Chain c (f :: fs)) (o : StrandId) (base : o = f.origin)
    (es : Launch.Entries SourcePt) (entries : ∀ e ∈ es, c.code.Good e.1 ∧ Wraps f.readAct e.1)
    (d : Nat) : Chain c (ReplayEffects.orderedFrames o d es ++ f :: fs) ∧
    ∀ h rest, ReplayEffects.orderedFrames o d es ++ f :: fs = h :: rest → h.readAct = f.readAct := by
  induction es generalizing d with
  | nil =>
    refine ⟨ch, ?_⟩
    intro h rest eq
    cases eq
    rfl
  | cons e es ih =>
    obtain ⟨pt,args⟩ := e
    obtain ⟨tail, first⟩ := ih (fun e mem => entries e (List.mem_cons_of_mem _ mem)) (d+1)
    obtain ⟨good, _, _, role⟩ := entries (pt,args) List.mem_cons_self
    let x : Frame SourcePt := { point := pt, origin := o ++ [d], act := (o ++ [d], 0) }
    have read : x.readAct = f.readAct := readAct_of_some role
    have below : BelowOrigin x.origin (ReplayEffects.orderedFrames o (d+1) es ++ f :: fs) := by
      intro g mem body
      rcases List.mem_append.mp mem with member | past
      · have all : ∀ (l : Launch.Entries SourcePt) (i : Nat), (∀ e ∈ l, Wraps f.readAct e.1) →
            ∀ v ∈ ReplayEffects.orderedFrames o i l, v.point.memberOf ≠ none := by
          intro l
          induction l with
          | nil => simp [ReplayEffects.orderedFrames]
          | cons e l rec_ =>
            obtain ⟨u,vs⟩ := e
            intro i roles v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · obtain ⟨_, _, eq⟩ := roles (u,vs) List.mem_cons_self
              exact fun bad => by cases eq.symm.trans bad
            · exact rec_ (i+1) (fun e he => roles e (List.mem_cons_of_mem _ he)) v hv
        exact (all es (d+1) (fun e he => (entries e (List.mem_cons_of_mem _ he)).2) g member body).elim
      · exact (ch.below g past body).trans (by rw [← base]; exact List.prefix_append _ _)
    refine ⟨⟨good, below, fun _ g rest eq => read.trans (first g rest eq).symm, tail⟩, ?_⟩
    intro h rest eq
    cases eq
    exact read

/-- A live member strand has a waiting starter. Its first frame can
therefore use the starter's head as the next frame down. -/
def Waiting (m : Machine SourcePt) (st : Strand SourcePt) (p : Option (Frame SourcePt)) : Prop :=
  (st.member = false → p = none) ∧
  (st.member = true → st.completed = false →
    st.starter ≠ st.id ∧ ∃ parent h rest ids cells next,
      m.strand? st.starter = some parent ∧ parent.completed = false ∧ parent.pending = [] ∧
      parent.frames = h :: rest ∧ p = some h ∧ parent.mode = .joining ids cells next ∧ st.id ∈ ids)

/-- A saved name refers down the stack or to the same name at the
waiting starter. In-order siblings need not refer to each other. -/
def Below (p : Option (Frame SourcePt)) (fs : Frames) (name : String) (a : ActId) : Prop :=
  (∃ f ∈ fs, f.act = a) ∨ ∃ g, p = some g ∧ homeIn g.point.inside g.act name = a

def Homes (p : Option (Frame SourcePt)) : Frames → Prop
  | [] => True
  | f :: fs => (∀ w, f.point.inside = some w → ∀ name a, (name, a) ∈ w.seen →
      Below p fs name a) ∧ Homes p fs

theorem Homes.free (plain : f.point.memberOf = none) (tail : Homes p fs) :
    Homes p (f :: fs) := by
  refine ⟨?_, tail⟩
  intro w eq
  rw [outside_of_free plain] at eq
  cases eq

private theorem selected {name : String} {a : ActId} {xs : List (String × ActId)}
    (hit : xs.lookup name = some a) : (name, a) ∈ xs := by
  induction xs with
  | nil => cases hit
  | cons e xs ih =>
    obtain ⟨key, value⟩ := e
    cases eq : name == key
    · simp only [List.lookup, eq] at hit
      exact List.mem_cons_of_mem _ (ih hit)
    · simp only [List.lookup, eq, Option.some.injEq] at hit
      subst value
      rw [beq_iff_eq.mp eq]
      exact List.mem_cons_self

theorem Homes.resolve (homes : Homes p (f :: fs)) (name : String) :
    Below p (f :: fs) name (homeIn f.point.inside f.act name) := by
  have own : Below p (f :: fs) name f.act := .inl ⟨f, List.mem_cons_self, rfl⟩
  cases inside : f.point.inside with
  | none => exact own
  | some w =>
    change Below _ _ _ (w.home f.act name)
    unfold MemberAt.home
    split
    · exact own
    cases hit : w.seen.lookup name with
    | none => exact own
    | some a =>
      rcases homes.1 w inside name a (selected hit) with ⟨g, mem, eq⟩ | parent
      · exact .inl ⟨g, List.mem_cons_of_mem _ mem, eq⟩
      · exact .inr parent

theorem SavedAt.fromStarter (saved : SavedAt f q) {w : MemberAt} (inside : q.inside = some w)
    {name : String} {a : ActId} (mem : (name, a) ∈ w.seen) :
    homeIn f.point.inside f.act name = a := by
  obtain ⟨names, eq⟩ := saved w inside
  rw [eq] at mem
  obtain ⟨_, _, pair⟩ := List.mem_map.mp mem
  cases pair
  rfl

theorem Homes.ordered (homes : Homes p (f :: fs)) (es : Launch.Entries SourcePt)
    (saved : ∀ e ∈ es, SavedAt f e.1) (d : Nat) :
    Homes p (ReplayEffects.orderedFrames f.origin d es ++ f :: fs) := by
  induction es generalizing d with
  | nil => exact homes
  | cons e es ih =>
    obtain ⟨q, args⟩ := e
    simp only [ReplayEffects.orderedFrames, List.cons_append]
    refine ⟨?_, ih (fun e he => saved e (List.mem_cons_of_mem _ he)) (d+1)⟩
    intro w inside name a mem
    rw [← (saved (q, args) List.mem_cons_self).fromStarter inside mem]
    rcases homes.resolve name with ⟨g, here, eq⟩ | parent
    · exact .inl ⟨g, List.mem_append_right _ here, eq⟩
    · exact .inr parent

/-- Frame `h` of a member was made by a launch of frame `g`; that of a call by one
outside any member. -/
def Born (code : SiteCode) (g h : Frame SourcePt) : Prop :=
  (∃ d, h.origin = g.origin ++ [d]) ∧ h.act = (h.origin, 0) ∧
    (∀ w, h.point.inside = some w → LaunchedAt code g.point.inside g.act w) ∧
    ∀ a, h.point.callAct? = some a → a = g.act ∧ g.point.memberOf = none

/-- The frame that launched each member lies below the
member's, or waits at the head of the starter. -/
def Parents (code : SiteCode) (p : Option (Frame SourcePt)) : Frames → Prop
  | [] => True
  | h :: fs => (h.point.memberOf ≠ none → ∃ g, (g ∈ fs ∨ p = some g) ∧ Born code g h) ∧ Parents code p fs

theorem Parents.onward {code : SiteCode} (par : Parents code p (f :: fs)) (act : g.act = f.act)
    (origin : g.origin = f.origin) (same : SameRole g.point f.point) : Parents code p (g :: fs) := by
  refine ⟨fun some_ => ?_, par.2⟩
  obtain ⟨v, here, ⟨d, at_⟩, own, made, called⟩ := par.1 (same.1 ▸ some_)
  exact ⟨v, here, ⟨d, origin.trans at_⟩, by rw [act, own, origin], fun w eq => made w (same.2 ▸ eq),
    fun a eq => called a (called_same same eq)⟩

theorem Parents.free {code : SiteCode} (par : Parents code p fs) (plain : f.point.memberOf = none) :
    Parents code p (f :: fs) := ⟨fun some_ => (some_ plain).elim, par⟩

theorem Parents.children {code : SiteCode} (par : Parents code p (f :: fs)) (es : Launch.Entries SourcePt)
    (made : ∀ e ∈ es, (∀ w, e.1.inside = some w → LaunchedAt code f.point.inside f.act w) ∧
      ∀ a, e.1.callAct? = some a → a = f.act ∧ f.point.memberOf = none) (d : Nat) :
    Parents code p (ReplayEffects.orderedFrames f.origin d es ++ f :: fs) := by
  induction es generalizing d with
  | nil => exact par
  | cons e es ih =>
    obtain ⟨q, args⟩ := e
    simp only [ReplayEffects.orderedFrames, List.cons_append]
    refine ⟨fun _ => ⟨f, .inl (List.mem_append_right _ List.mem_cons_self), ⟨d, rfl⟩, rfl,
      made (q, args) List.mem_cons_self⟩, ih (fun e he => made e (List.mem_cons_of_mem _ he)) (d+1)⟩

structure Stack (ms : Ledger) (c : Started SiteCode) (p : Option (Frame SourcePt)) (xs : Frames) : Prop where
  extend : ∀ tail : Frames, (tail = [] ∨ ∃ h rest, tail = h :: rest ∧ p = some h) →
    Chain c tail → Chain c (xs ++ tail)
  tags : ∀ g ∈ xs, Tagged ms g
  homes : Homes p xs

def Onward (c : Started SiteCode) (xs : Frames) (q : SourcePt) : Prop :=
  c.code.Good q ∧ ∀ h rest, xs = h :: rest → SameRole q h.point

def Fits (ms : Ledger) (c : Started SiteCode) (p : Option (Frame SourcePt)) (st : Strand SourcePt) : Prop :=
  Stack ms c p st.frames ∧ st.mode.Onward (Onward c st.frames) ∧ Parents c.code p st.frames

def Aligned (ms : Ledger) (c : Started SiteCode) (m : Machine SourcePt) : Prop :=
  ∀ s st, m.strand? s = some st → ∃ p, Waiting m st p ∧ Fits ms c p st

theorem Stack.chain (ok : Stack ms c p fs) : Chain c fs := by
  simpa using ok.extend [] (.inl rfl) True.intro

theorem Aligned.line (ok : Aligned ms c m) (fuel : Nat) (look : m.strand? s = some st)
    (live : st.completed = false) : Chain c (m.frameLine fuel s) := by
  induction fuel generalizing s st with
  | zero => exact True.intro
  | succ k ih =>
    obtain ⟨p, waits, stack, _⟩ := ok s st look
    simp only [Machine.frameLine, look]
    split
    · rename_i member
      obtain ⟨_, parent, h, rest, _, _, _, found, active, _, frames, eq, _⟩ := waits.2 member live
      refine stack.extend _ ?_ (ih found active)
      cases k with
      | zero => exact .inl rfl
      | succ k =>
        simp only [Machine.frameLine, found, frames, List.cons_append]
        exact .inr ⟨h, _, rfl, eq⟩
    · simpa using stack.chain

/-- Filtering out a sibling cannot hide an intervening function. Its
origin would have to extend the selected body's origin. -/
theorem Chain.to_body (ch : Chain c (h :: fs)) {a : ActId}
    (present : ∃ g ∈ h :: fs, g.act = a ∧ y <+: g.origin)
    (body : ∀ g ∈ h :: fs, g.act = a → g.point.memberOf = none)
    (through : (((h :: fs).filter fun g => y.isPrefixOf g.origin).takeWhile
      (·.act != a)).all (·.point.memberRole) = true) : h.readAct = a := by
  induction fs generalizing h with
  | nil =>
    obtain ⟨g, mem, eq, _⟩ := present
    obtain rfl := List.mem_singleton.mp mem
    exact (readAct_of_none (body _ List.mem_cons_self eq)).trans eq
  | cons next rest ih =>
    by_cases same : h.act = a
    · exact (readAct_of_none (body _ List.mem_cons_self same)).trans same
    obtain ⟨g, mem, eq, pre⟩ := present
    have below : g ∈ next :: rest := (List.mem_cons.mp mem).resolve_left (fun e => same (e ▸ eq))
    have selected := List.isPrefixOf_iff_prefix.mpr
      (pre.trans (ch.2.1 g below (body g mem eq)))
    rw [List.filter_cons, ite_eq_left selected] at through
    simp only [ ↓reduceIte, List.takeWhile_cons,
      bne_iff_ne.mpr same, List.all_cons, Bool.and_eq_true] at through
    exact (ch.2.2.1 (role_iff.mp through.1) next rest rfl).trans
      (ih ch.rest ⟨g, below, eq, pre⟩ (fun v hv => body v (List.mem_cons_of_mem _ hv)) through.2)


theorem Aligned.tag (ok : Aligned ms c m) {fuel : Nat} (mem : f ∈ m.frameLine fuel s) :
    Tagged ms f := by
  induction fuel generalizing s with
  | zero => simp [Machine.frameLine] at mem
  | succ fuel ih =>
    cases look : m.strand? s with
    | none => simp [Machine.frameLine, look] at mem
    | some x =>
      simp only [Machine.frameLine, look] at mem
      rcases List.mem_append.mp mem with here | more
      · obtain ⟨_, _, stack, _⟩ := ok _ _ look
        exact stack.tags f here
      · split at more
        · exact ih more
        · cases more

/-- Only function activations remain, even if an ordered sibling has
already been installed on this stack. -/
theorem Aligned.called (ok : Aligned ms c m) :
    m.CalledBy y s f ↔ f ∈ m.memberLine y s ∧ f.act ≠ (y, 0) ∧ ¬ FirstOf ms f := by
  have tag : f ∈ m.memberLine y s → (f.point.memberRole = true ↔ FirstOf ms f) :=
    fun mem => role_iff.trans (ok.tag (List.mem_filter.mp mem).1)
  constructor
  · rintro ⟨mem, ne, no⟩
    exact ⟨mem, ne, fun first => Bool.false_ne_true (no.symm.trans ((tag mem).mpr first))⟩
  · rintro ⟨mem, ne, no⟩
    exact ⟨mem, ne, Bool.eq_false_iff.mpr fun role => no ((tag mem).mp role)⟩

theorem Aligned.read (ok : Aligned ms c m) {a : ActId} (look : m.strand? s = some st)
    (live : st.completed = false) (frames : st.frames = h :: fs)
    (row : m.rowOf y s a h = true) (body : ¬ (a.2 = 0 ∧ ∃ k, (a.1,k) ∈ ms)) :
    h.readAct = a := by
  have chain := ok.line (m.strands.length + 1) look live
  have tags : ∀ g ∈ m.frameLine (m.strands.length + 1) s, Tagged ms g := fun _ hg => ok.tag hg
  simp only [Machine.rowOf, Machine.memberLine, Bool.and_eq_true, List.any_eq_true,
    beq_iff_eq, Machine.frameLine, look, frames, List.cons_append] at row
  simp only [Machine.frameLine, look, frames, List.cons_append] at chain tags
  obtain ⟨⟨_, g, mem, eq⟩, through⟩ := row
  obtain ⟨inside, pre⟩ := List.mem_filter.mp mem
  refine chain.to_body ⟨g, inside, eq, List.isPrefixOf_iff_prefix.mp pre⟩ ?_ through
  intro v hv same
  apply Classical.byContradiction
  intro member
  have first := (tags v hv).mp member
  unfold FirstOf at first
  rw [same] at first
  exact body first

end Kernel.CalleeRows
