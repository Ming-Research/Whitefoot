module

public import Whitefoot.Concurrency

/-!
# The view of a site by the place its launch was reached at (part L12)

Chapter 12's statements read the view of an overlap site by the origin that
reaches it and how many sites that origin reached before (`Views`). A
program's text gives a view by the place in the program (`P → SiteView Q`).
This file relates the two at one machine: the machine records the point each
site was launched at (`Machine.launches`), and a frame that stands at a site
it has not launched shows its own point, so each key a statement about that
machine asks for has the view of the place its launch is at (`viewsAt`).

What a place of a view stands for depends on the values the program holds at
the launch, so it is read from the machine a launch was taken at and the frame
that took it (`denotesAt`). The machine of a statement may be the first whose
trace has a race, after which no chapter says what a value is; the launching
machine is one whose trace has none (`Launched`). A site that is not launched
has no member yet and its view's places stand for nothing.

`LaunchViewsProof.lean` proves what the definitions need: a launched site has
one recorded point, which later machines keep; every launch recorded one step
from a machine with no race has a launching machine with no race; and a site
of a source keeps its point from the machine at which a frame stands at it.
-/

@[expose] public section


namespace Kernel

variable {C P Q : Type} [Code C P]

/-- Strand `st` of machine `m` stands at an overlap site: its next step runs
the row of its running frame `f`, which ends in the launch of `members`. -/
def AtSite (c : C) (m : Machine P) (st : Strand P) (f : Frame P)
    (members : List (P × List (String × Held))) (cells : List Cell) (next : P) : Prop :=
  m.strand? st.id = some st ∧ st.pending = [] ∧ st.mode = .run ∧ (∃ callers, st.frames = f :: callers) ∧
    ∃ store evs, execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.overlap members cells next)

/-- The point of the site a strand stands at in origin `o`, if it stands at
one. -/
def Strand.sitePoint? (c : C) (m : Machine P) (o : StrandId) (st : Strand P) : Option P :=
  match st.pending with
  | _ :: _ => none
  | [] =>
    match st.mode with
    | .run =>
      match st.frames with
      | [] => none
      | f :: _ =>
        if f.origin = o then
          match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | .ok _ _ (.overlap _ _ _) => some f.point
          | _ => none
        else none
    | _ => none

/-- The point of the site that origin `o` reaches after `n` sites, at machine
`m`: the recorded one where it is launched, and otherwise the point of the
frame that stands at it. -/
def Machine.sitePoint? (c : C) (m : Machine P) (o : StrandId) (n : Nat) : Option P :=
  match m.launches.find? (·.1 == (o, n)) with
  | some x => some x.2
  | none => if (m.counts o).sites = n then m.strands.findSome? (Strand.sitePoint? c m o) else none

/-- The views of a machine's sites, each the view of the place its launch is
at. A key that names no site the machine shows has the view of a site with no
member. -/
def viewsAt (c : C) (views : P → SiteView Q) (m : Machine P) : Views Q := fun o n =>
  match m.sitePoint? c o n with
  | some pt => views pt
  | none => .run []

/-- Follow a particular launch through the steps that retain its record.
Reusing the same key and point after a gap cannot extend this path. -/
inductive LaunchSpan (c : C) (env : Env) (x : (StrandId × Nat) × P) (first : Machine P) :
    Machine P → Prop where
  | here : x ∈ first.launches → LaunchSpan c env x first first
  | next {m n : Machine P} {src : StepSource} : LaunchSpan c env x first m →
      stepAt c env m src = some n → x ∈ n.launches → LaunchSpan c env x first n

theorem LaunchSpan.reaches {c : C} {env : Env} {x : (StrandId × Nat) × P} {a b : Machine P}
    (h : LaunchSpan c env x a b) : Reaches c env a b := by
  induction h with
  | here => exact .refl _
  | next _ step _ ih => exact ih.tail step

theorem LaunchSpan.recorded {c : C} {env : Env} {x : (StrandId × Nat) × P} {a b : Machine P}
    (h : LaunchSpan c env x a b) : x ∈ b.launches := by
  cases h with
  | here mem | next _ _ mem => exact mem

/-- Machine `m₀` launched the site that origin `o` reached after `n` sites on
the way to `m`, by its frame `f`, and its trace has no race. -/
structure Launched (c : C) (env : Env) (m : Machine P) (o : StrandId) (n : Nat) (m₀ : Machine P)
    (f : Frame P) : Prop where
  reached : Reaches c env (Machine.start c) m₀
  raceFree : ¬ Race m₀.trace
  origin : f.origin = o
  count : (m₀.counts o).sites = n
  installed : ∃ st members cells next m₁, AtSite c m₀ st f members cells next ∧
    stepAt c env m₀ (.strand st.id) = some m₁ ∧ LaunchSpan c env ((o, n), f.point) m₁ m

theorem Launched.passed {c : C} {env : Env} {m m₀ : Machine P} {o : StrandId} {n : Nat} {f : Frame P}
    (h : Launched c env m o n m₀ f) :
    ∃ st members cells next m₁, AtSite c m₀ st f members cells next ∧
      stepAt c env m₀ (.strand st.id) = some m₁ ∧ Reaches c env m₁ m := by
  obtain ⟨st, es, cells, next, m₁, site, step, span⟩ := h.installed
  exact ⟨st, es, cells, next, m₁, site, step, span.reaches⟩

/-- What a view's places stand for at a machine, and the words that say which
places those are, where `den` reads it at a
launching machine and its frame. One launching machine is read for all the
members and places of a site; a site that is not launched has none. -/
def denotesAt (c : C) (env : Env) (den : Machine P → Frame P → PlaceReading Q) (m : Machine P) :
    Denotes Q := fun o n =>
  { place := fun k p x =>
      ∃ h : ∃ y : Machine P × Frame P, Launched c env m o n y.1 y.2, den h.choose.1 h.choose.2 k p x
    words := fun k p w =>
      ∃ h : ∃ y : Machine P × Frame P, Launched c env m o n y.1 y.2, (den h.choose.1 h.choose.2).words k p w
    found := fun k p x w =>
      ∃ h : ∃ y : Machine P × Frame P, Launched c env m o n y.1 y.2, (den h.choose.1 h.choose.2).found k p x w }

-- spec PAR-1 900d25299ffe4cf7
/-- The implementation's choice is permitted at each launch an execution from
`start` reaches: where it takes the site, the judgment permits the view of the
place the launch is at. A site no execution reaches is no launch. -/
def PermittedLaunches (c : C) (env : Env) (J : Judges Q) (views : P → SiteView Q) (start : Machine P) : Prop :=
  ∀ (m : Machine P) (st : Strand P) (f : Frame P) (members : List (P × List (String × Held)))
    (cells : List Cell) (next : P),
    Reaches c env start m → AtSite c m st f members cells next →
    env.overlap f.origin (m.counts f.origin).sites = true → (views f.point).permits J = true

/-- Whether a row launches a site, and which, does not depend on the store. -/
def SitesAnyStore (c : C) : Prop :=
  ∀ (r : StrandReach) (pt : P) (act : ActId) (s s' : Store) (evs : List RowEvent)
    (members : List (P × List (String × Held))) (cells : List Cell) (next : P),
    execRow r (Code.rowAt c pt act) s [] = .ok s' evs (.overlap members cells next) →
    ∀ t, ∃ t' evs', execRow r (Code.rowAt c pt act) t [] = .ok t' evs' (.overlap members cells next)

end Kernel
