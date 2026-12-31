module

public import Whitefoot.ConcurrencyProof.LateSteps
public import Whitefoot.ConcurrencyProof.MemberHolders
public import Whitefoot.ConcurrencyProof.SerialBelow
public import Whitefoot.ConcurrencyProof.SerialOrder

/-!
# The members of taken sites as a tree of names (#1870)

At a machine that has not ended, the taken members give the serial order what
it takes of their names (`tree`), and a late name is one after an unfinished
member (`late_iff`). Of an earlier machine of the execution: a member at or
under which a strand steps is there and has not completed (`listed`,
`openAt`), so are the others of its site (`siblingBack`), and the site's
starter takes no step while one of them has not completed (`starterWaits`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace ReorderTree

open Lineage StrandTrace StrandOrder LateSteps

variable {C P Q : Type}

/-- `a` and `b` are members of one taken site, `a` before `b`. -/
def Sib (m : Machine P) (a b : StrandId) : Prop :=
  ∃ k k', (a, k) ∈ m.members ∧ (b, k') ∈ m.members ∧ k.taken = true ∧ k'.taken = true ∧
    k.origin = k'.origin ∧ k.site = k'.site ∧ k.index < k'.index

/-- Strand `a` is there and has not completed. -/
def Open (m : Machine P) (a : StrandId) : Prop := ∃ st, m.strand? a = some st ∧ st.completed = false

/-- `x` stands under a member after an unfinished one, by the machine `m`. -/
abbrev Late (m : Machine P) : StrandId → Prop := SerialOrder.Late (Sib m) (Open m)

theorem late_iff {m : Machine P} {x : StrandId} : Late m x ↔ AfterIncomplete m x := by
  constructor
  · rintro ⟨a, b, ⟨k, k', ha, hb, taken, taken', origin, site, less⟩, ⟨st, look, active⟩, pre⟩
    exact ⟨k', ⟨b, pre, hb⟩, taken', a, k, st, ha, taken, origin, site, less, look, active⟩
  · rintro ⟨k', ⟨b, pre, hb⟩, taken', a, k, st, ha, taken, origin, site, less, look, active⟩
    exact ⟨a, b, ⟨k, k', ha, hb, taken, taken', origin, site, less⟩, ⟨st, look, active⟩, pre⟩

theorem late_above {m : Machine P} {x y : StrandId} (h : Late m x) (pre : x <+: y) : Late m y := by
  obtain ⟨a, b, s, op, below⟩ := h
  exact ⟨a, b, s, op, chain below pre⟩

variable [Code C P] {c : C} {E : Env} {J : Judges Q} {T : CellDomain}
  {a d l m n : Machine P} {src : StepSource} {s t x y z : StrandId} {k k' : MemberKey}

/-! ## One key for each member -/

theorem keyOnce (reach : Reaches c E (Machine.start c) m) : ∀ y k k', (y, k) ∈ m.members →
    (y, k') ∈ m.members → k.taken = true → k'.taken = true → k = k' := by
  refine reaches_invariant (fun m : Machine P => ∀ y k k', (y, k) ∈ m.members →
    (y, k') ∈ m.members → k.taken = true → k'.taken = true → k = k') ?_ ?_ reach
  · intro y k k' mem
    simp [Machine.start, Machine.startAt] at mem
  · intro a n src before ih step y k k' mem mem' taken taken'
    have clash : ∀ {k k' : MemberKey}, (y, k) ∈ a.members → k.taken = true → (y, k') ∈ n.members →
        (y, k') ∉ a.members → k'.taken = true → False := by
      intro k k' old taken mem' new taken'
      obtain ⟨st, look⟩ := Birth.listed before y k old taken
      rw [Birth.bornAbsent before step mem' new taken'] at look
      cases look
    by_cases old : (y, k) ∈ a.members <;> by_cases old' : (y, k') ∈ a.members
    · exact ih y k k' old old' taken taken'
    · exact (clash old taken mem' old' taken').elim
    · exact (clash old' taken' mem old taken).elim
    · obtain ⟨b, _, here, _, starts⟩ := LaunchAccesses.bornAt before step y k mem old taken
      obtain ⟨b', _, here', _, starts'⟩ := LaunchAccesses.bornAt before step y k' mem' old' taken'
      obtain ⟨_, site, _, _, id, _⟩ := starts
      obtain ⟨_, site', _, _, id', _⟩ := starts'
      rw [here] at site id
      rw [here'] at site' id'
      obtain ⟨origin, index⟩ := sameEdge (id.symm.trans id')
      obtain ⟨o, u, i, tk⟩ := k
      obtain ⟨o', u', i', tk'⟩ := k'
      simp only at origin site site' index taken taken'
      subst origin
      subst taken
      subst taken'
      rw [site, site']
      congr 1
      omega

/-! ## The tree -/

theorem tree (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) m)
    (live : m.ended = none) : SerialOrder.Tree (Sib m) (Open m) where
  shape := by
    rintro a b ⟨k, k', ha, hb, taken, taken', origin, site, less⟩
    exact taken_edges reach ha hb taken taken' origin site (by omega)
  trans := by
    rintro a b d ⟨k₁, k₂, ha, hb, t₁, t₂, o₁, s₁, l₁⟩ ⟨k₃, k₄, hb', hd, t₃, t₄, o₂, s₂, l₂⟩
    obtain rfl := keyOnce reach b k₂ k₃ hb hb' t₂ t₃
    exact ⟨k₁, k₄, ha, hd, t₁, t₄, o₁.trans o₂, s₁.trans s₂, by omega⟩
  opens := by
    rintro a b d e ⟨k, _, ha, _, taken, _⟩ _ pre ⟨st, look, active⟩
    have log := logged reach
    have inner := MemberHolders.membersUnder (memberState all reach live) ha taken
    obtain ⟨x, hx⟩ := Birth.listed reach a k ha taken
    have under := MemberHolders.underBelow log ⟨x, hx⟩ inner _ d st (Nat.lt_succ_self _) look pre
    refine ⟨x, hx, ?_⟩
    cases done : x.completed with
    | false => rfl
    | true =>
      rw [MemberBeside.doneBelow log under hx done st look] at active
      cases active

/-! ## What an earlier machine has -/

theorem keepsAny (reach : Reaches c E (Machine.start c) a) (step : stepAt c E a src = some d) :
    MemberBeside.Keeps a d := by
  by_cases live : src = .terminate
  · subst live
    have was := HeldLive.terminateStrands step
    refine ⟨fun t y hy => ⟨y, (StrandOrigins.strand?_same was t).trans hy, HeldLive.Same.refl y, id⟩, ?_,
      prefixStep reach step⟩
    rw [Birth.terminate_members step]
    exact fun _ h => h
  · exact MemberBeside.keepsStep reach step live

theorem keepsPath (path : Reaches c E a l) : Reaches c E (Machine.start c) a → MemberBeside.Keeps a l := by
  induction path with
  | refl => exact fun _ => .refl _
  | step a b d src step _ ih => exact fun reach => (keepsAny reach step).trans (ih (reach.tail step))

/-- An unfinished strand was unfinished before. -/
theorem openBack (keeps : MemberBeside.Keeps a l) (here : ∃ st, a.strand? z = some st) (h : Open l z) :
    Open a z := by
  obtain ⟨st, look⟩ := here
  obtain ⟨st', look', _, back⟩ := keeps.records z st look
  obtain ⟨y, hy, active⟩ := h
  cases Option.some.inj (hy.symm.trans look')
  exact ⟨st, look, back active⟩

/-- A taken member whose strand is there is listed there. -/
theorem listedBack (path : Reaches c E a l) : Reaches c E (Machine.start c) a →
    (∃ st, a.strand? z = some st) → (z, k) ∈ l.members → k.taken = true → (z, k) ∈ a.members := by
  induction path with
  | refl => exact fun _ _ h _ => h
  | step a b d src step _ ih =>
    intro reach here mem taken
    have was := ih (reach.tail step) ((growStep reach step).present z here) mem taken
    by_cases old : (z, k) ∈ a.members
    · exact old
    · obtain ⟨st, look⟩ := here
      rw [Birth.bornAbsent reach step was old taken] at look
      cases look

/-- The members of a taken site are listed together. -/
theorem siblingBack (path : Reaches c E a l) : Reaches c E (Machine.start c) a →
    (y, k) ∈ a.members → (z, k') ∈ l.members → k.taken = true → k'.taken = true →
      k.origin = k'.origin → k.site = k'.site → (z, k') ∈ a.members := by
  induction path with
  | refl => exact fun _ _ h _ _ _ _ => h
  | step a b d src step _ ih =>
    intro reach mem mem' taken taken' origin site
    exact LaunchAccesses.siblingListed reach step mem
      (ih (reach.tail step) ((keepsAny reach step).members _ mem) mem' taken taken' origin site)
      taken taken' origin site

/-- A name that prefixes the origin a strand runs in is of a strand that is
there, if it is of one later. -/
theorem presentAbove (reach : Reaches c E (Machine.start c) a) (path : Reaches c E a l) {st : Strand P}
    (look : a.strand? s = some st) (pre : z <+: a.originOf s) (here : ∃ y, l.strand? z = some y) :
    ∃ y, a.strand? z = some y :=
  (grow reach path).old z ((MemberBeside.ownerOf reach look).used.above pre) here

/-- A taken member in whose part a strand runs is listed. -/
theorem listed (reach : Reaches c E (Machine.start c) a) (path : Reaches c E a l) {st : Strand P}
    (look : a.strand? s = some st) (pre : z <+: a.originOf s) (mem : (z, k) ∈ l.members)
    (taken : k.taken = true) : (z, k) ∈ a.members :=
  listedBack path reach (presentAbove reach path look pre
    (Birth.listed (append reach path) z k mem taken)) mem taken

/-- A taken member in whose part a strand takes a step has not completed. -/
theorem openAt (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) a)
    (step : stepAt c E a src = some d) (no : src ≠ .terminate) (mem : (z, k) ∈ a.members)
    (taken : k.taken = true) (pre : z <+: a.originOf src.concerns) : Open a z := by
  have log := logged reach
  obtain ⟨x, _, mv⟩ := moves reach step no
  obtain ⟨st, look⟩ := Birth.listed reach z k mem taken
  have inner := MemberHolders.membersUnder (memberState all reach (goingBefore step)) mem taken
  have below := (MemberBeside.ownerOf reach mv.before).longest z ⟨st, look⟩ pre
  have under := MemberHolders.underBelow log ⟨st, look⟩ inner _ _ x (Nat.lt_succ_self _) mv.before below
  refine ⟨st, look, ?_⟩
  cases done : st.completed with
  | false => rfl
  | true =>
    have active := mv.adds.active _ _ rfl mv.before
    rw [MemberBeside.doneBelow log under look done x mv.before] at active
    cases active

/-- While a taken member has not completed, no step is taken in the origin
its site was reached in. -/
theorem starterWaits (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) a)
    (step : stepAt c E a src = some d) (no : src ≠ .terminate) (mem : (z, k) ∈ a.members)
    (taken : k.taken = true) (h : Open a z) : a.originOf src.concerns ≠ k.origin := by
  intro eq
  obtain ⟨st, look, active⟩ := h
  have log := logged reach
  have state := memberState all reach (goingBefore step)
  have is := state.member look ⟨mem, taken⟩
  obtain ⟨x, _, mv⟩ := moves reach step no
  obtain ⟨_, _, b⟩ := log.begun z st look (log.apart look is).2.1
  rcases b.span is with ⟨⟨p, hp, _, pending, joins⟩, _⟩ | ⟨done, _⟩
  · have origin := MemberBeside.starterOrigin state mem taken look active
    have same := StrandOrigins.runningApart reach hp mv.before (origin.trans eq.symm)
    rw [same] at hp
    have := (joinsFirst mv.record step no hp pending joins).1 st look
    rw [active] at this
    cases this
  · rw [active] at done
    cases done

/-! ## The origin a strand runs in, and late strands -/

theorem originSame {u v : Machine P} (h : v.strand? t = u.strand? t) : v.originOf t = u.originOf t := by
  simp only [Machine.originOf, h]

/-- A step leaves the origin of every other strand. -/
theorem originKept (reach : Reaches c E (Machine.start c) a) (step : stepAt c E a src = some d)
    (no : src ≠ .terminate) (ne : t ≠ src.concerns) {st : Strand P} (look : a.strand? t = some st) :
    d.strand? t = some st ∧ d.originOf t = a.originOf t := by
  obtain ⟨_, _, mv⟩ := moves reach step no
  have kept := mv.adds.kept t st ne look
  exact ⟨kept, originSame (kept.trans look.symm)⟩

/-- A strand is late where its running origin is. -/
theorem lateOrigin (reach : Reaches c E (Machine.start c) a) (path : Reaches c E a l) {st : Strand P}
    (look : a.strand? s = some st) : Late l (a.originOf s) ↔ Late l s := by
  have owner := MemberBeside.ownerOf reach look
  constructor
  · rintro ⟨y, z, sib, op, pre⟩
    have ⟨_, k', _, mem, _, taken, _⟩ := sib
    exact ⟨y, z, sib, op, owner.longest z (presentAbove reach path look pre
      (Birth.listed (append reach path) z k' mem taken)) pre⟩
  · exact fun h => late_above h owner.under

end ReorderTree
end Kernel
