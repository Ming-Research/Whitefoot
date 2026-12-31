module

public import Whitefoot.ConcurrencyProof.WaitOrigins
public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.StepSquare
public import Whitefoot.ContextParts
public import Whitefoot.ConcurrencyProof.StandingFrames

/-! # Carry a waiting row to the views of its enclosing members

A point has a static wait flag. The flag travels backwards across a row's
continuations, calls and nested launches. At a member's own entry the view
must report that entry's flag. The machine supplies the index, including
when the member runs on its starter's strand. -/

@[expose] public section


namespace Kernel.WaitFrames

open StandingFrames WaitOrigins LaunchViews FrameReach

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource}
  {views : P → SiteView Q} {good flag : P → Prop} {act : ActId} {p : P}

/-- The local obligations at a control, before any scheduling choice. -/
structure Carries (good flag : P → Prop) (v : SiteView Q) (p : P) (ctl : Control P) : Prop where
  waits : ctl.waits = true → flag p
  onward : let next := fun q => good q ∧ (flag q → flag p)
           ctl.LeadsTo next next next
  indexed : ∀ es cs q, ctl = .overlap es cs q → ∀ (i : Nat) e, es[i]? = some e →
    flag e.1 → (v.member i).mayWait = true

structure Assignment (c : C) (views : P → SiteView Q) (good flag : P → Prop) : Prop where
  entry : good (Code.entry c)
  row : ∀ p a, good p → RowFinishes (Carries good flag (views p) p) (Code.rowAt c p a)

def Marked (c : C) (views : P → SiteView Q) (m : Machine P) (o : StrandId) : Prop :=
  ∀ y k, (y,k) ∈ m.members → y <+: o → ((viewsAt c views m k.origin k.site).member k.index).mayWait = true

def AtPoint (c : C) (views : P → SiteView Q) (good flag : P → Prop) (m : Machine P)
    (a : ActId) (p : P) : Prop :=
  good p ∧ (flag p → Marked c views m a.1)

private theorem keep (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (alive : act ∈ m.store.acts) (marked : Marked c views m act.1) : Marked c views n act.1 := by
  intro y k mem pre
  have old := earlier step act alive reach mem pre
  rw [viewsAt_member views reach ((Reaches.refl m).tail step) old]
  exact marked _ _ old pre

private theorem child {o : StrandId} {j : Nat} (reach : Reaches c env (Machine.start c) m)
    (low : (m.counts o).started ≤ j)
    (parent : Marked c views n o)
    (direct : ∀ k, (o ++ [j], k) ∈ n.members → (o ++ [j], k) ∉ m.members →
      ((viewsAt c views n k.origin k.site).member k.index).mayWait = true) :
    Marked c views n (o ++ [j]) := by
  intro y k mem pre
  rcases Lineage.lastChild pre with prev | rfl
  · exact parent y k mem prev
  · exact direct k mem fun old => Nat.not_lt_of_le low (reserved reach _ old o j (List.prefix_refl _))

private theorem frameAt {s : StrandId} {st : Strand P} {f : Frame P} (look : m.strand? s = some st)
    (frame : rowFrame? m (.strand s) = some f) :
    st.pending = [] ∧ st.mode = .run ∧ ∃ fs, st.frames = f :: fs := by
  simp only [rowFrame?, look, Option.bind_some] at frame
  cases hp : st.pending <;> cases hm : st.mode <;> simp [hp, hm] at frame
  refine ⟨rfl, rfl, ?_⟩
  cases hs : st.frames with
  | nil => simp [hs] at frame
  | cons g gs =>
    simp [hs] at frame
    exact ⟨gs, by rw [frame]⟩

private theorem advance (laws : Assignment c views good flag) (reach : Reaches c env (Machine.start c) m)
    {s : StrandId} (step : stepAt c env m (.strand s) = some n)
    {f : Frame P} (frame : rowFrame? m (.strand s) = some f) (alive : f.act ∈ m.store.acts)
    (atF : AtPoint c views good flag m f.act f.point) {st : Strand P} (look : m.strand? s = some st)
    {t : Store} {evs : List RowEvent} {ctl : Control P}
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl) :
    LeadsAt (AtPoint c views good flag n) f (m.counts f.origin) m.store.acts
      (n.members.drop m.members.length) ctl := by
  obtain ⟨empty, run, fs, frames⟩ := frameAt look frame
  have org := (struct_reaches reach).org st (List.mem_of_find?_eq_some look) f (by rw [frames]; simp)
  have law := own_execRow_finishes st.reach (laws.row _ _ atF.1) ran
  have parent : flag f.point → Marked c views n f.origin := by
    rw [← org]
    exact fun h => keep reach step alive (atF.2 h)
  have here : ∀ q, good q ∧ (flag q → flag f.point) → AtPoint c views good flag n f.act q :=
    fun _ h => ⟨h.1, fun w => keep reach step alive (atF.2 (h.2 w))⟩
  have on := law.onward
  cases ctl
  case call =>
    exact ⟨here _ on.1, fun _ _ => ⟨on.2.1, fun w => parent (on.2.2 w)⟩⟩
  case tail =>
    exact fun _ _ => ⟨on.1, fun w => parent (on.2 w)⟩
  case start =>
    refine ⟨here _ on.1, fun _ _ => ⟨on.2.1, fun w =>
      child reach (Nat.le_refl _) (parent (on.2.2 w)) ?_⟩⟩
    intro k mem new
    obtain ⟨u, g, es, cs, q, eq, site, _⟩ := fresh step mem new
    cases eq
    obtain ⟨found, _, _, ⟨_, top⟩, _, _, row⟩ := site
    cases look.symm.trans found
    cases frames.symm.trans top
    cases ran.symm.trans row
  case overlap es cs q =>
    refine ⟨here _ on.1, ?_⟩
    intro i e pos _ _ _
    have hit := on.2 e (List.mem_of_getElem? pos)
    refine ⟨hit.1, fun w => child reach (Nat.le_add_right _ i) (parent (hit.2 w)) ?_⟩
    intro k mem new
    obtain ⟨u, g, _, _, _, eq, site, origin, num, edge, _⟩ := fresh step mem new
    cases eq
    cases look.symm.trans site.1
    obtain ⟨_, top⟩ := site.2.2.2.1
    cases frames.symm.trans top
    have idx : i = k.index := Nat.add_left_cancel (Lineage.sameEdge edge).2
    have made := launch_recorded (c := c) (st := st) (f := f) (members := es) (cells := cs) (next := q)
      ⟨look, empty, run, ⟨fs, frames⟩, _, _, ran⟩ step
    have recorded := sitePoint_recorded (reach.tail step)
      (show ((f.origin, (m.counts f.origin).sites), f.point) ∈ n.launches by rw [made.launches]; simp)
    unfold viewsAt
    rw [origin, num, recorded, ← idx]
    exact law.indexed es cs q rfl i e pos w
  case ret => trivial
  case endExecution => trivial
  all_goals exact here _ on

theorem standing (laws : Assignment c views good flag) (reach : Reaches c env (Machine.start c) m) :
    On (AtPoint c views good flag m) m := by
  refine reaches_invariant (fun u => On (AtPoint c views good flag u) u) ?_ ?_ reach
  · intro st mem
    have eq : st = { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart c).act, origin := [] }] } :=
      List.mem_singleton.mp mem
    subst st
    refine at_run rfl fun f hf => ?_
    rw [List.mem_singleton.mp hf]
    exact ⟨laws.entry, fun _ _ _ h => absurd h List.not_mem_nil⟩
  · intro a b z before ih step
    have same : ∀ act p, AtPoint c views good flag a act p →
        (∀ y k, (y,k) ∈ b.members → (y,k) ∈ a.members) → AtPoint c views good flag b act p := by
      intro act p old prev
      refine ⟨old.1, fun w y k mem pre => ?_⟩
      have prior := prev y k mem
      rw [viewsAt_member views before ((Reaches.refl a).tail step) prior]
      exact old.2 w y k prior pre
    rcases stepAtFrame (K' := AtPoint c views good flag b) before step ih
      (fun none_ act p old => same act p old fun y k mem => by
        apply Classical.byContradiction
        intro new
        obtain ⟨st, f, _, _, _, rfl, ⟨look, empty, run, ⟨_, top⟩, _⟩, _⟩ := fresh step mem new
        simp [rowFrame?, look, empty, run, top] at none_)
      (fun _ _ _ _ alive _ old => ⟨old.1, fun w => keep before step alive (old.2 w)⟩)
      (fun _ frame alive old _ eq _ look _ _ _ ran => by
        subst z
        exact advance laws before step frame alive old look ran) with ended | kept
    · have live := StepSquare.going step
      intro st mem f hf
      rw [(Invariants.endKeeps step live ended).1] at mem
      refine same _ _ (ih st mem f hf) ?_
      intro y k member
      apply Classical.byContradiction
      intro new
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, eq⟩ := fresh step member new
      exact ended (eq.trans live)
    · exact kept

theorem covers (laws : Assignment c views good flag) :
    WaitingRowsIn c (viewsAt c views m) env m := by
  intro u st f fs t evs ctl y k path mem run _ frames ran waits member pre
  have on := standing laws path.1 st mem f (by rw [Strand.facing, run, frames]; exact List.mem_cons_self)
  have org := (struct_reaches path.1).org st mem f (by rw [frames]; simp)
  have law := own_execRow_finishes st.reach (laws.row _ _ on.1) ran
  rw [viewsAt_member views path.1 path.2 member]
  exact on.2 (law.waits waits) y k member (by rw [org]; exact pre)

theorem membersWaitAsTold (laws : Assignment c views good flag) : MembersWaitAsTold c env views :=
  fun _ _ _ _ _ _ => covers laws

end Kernel.WaitFrames
