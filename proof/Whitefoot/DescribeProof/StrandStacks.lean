module

public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.ConcurrencyProof.FirstFrames
public import Whitefoot.ConcurrencyProof.SourceStops
public import Whitefoot.DescribeStatements.Others

/-!
# What stands below the frames of a strand that ran members in order (part L8)

In an execution that takes no overlap site's permission, a strand runs a site's
members above the frame that reached it. `GoodFor K` is what each machine of
such an execution holds of its strands, kept by one case split over the step
function (`own`):

- each activation a strand runs in or owes to retire is of an origin the
  strand runs (`Machine.originsRun`), and the strand owns each of those
  (`Lineage.Owner`), so no two strands run one;
- what stands below each frame is what `K` says of it.

`K` is any condition that the rows an execution ran keep (`Keeps`): each goes
on at a point whose frame meets it above the same frames, begins an activation
that meets it above any, or launches members that meet it. `SiteFrames.lean`
takes it of the members that are calls, and `MemberFrames.lean` of every
member.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof

namespace MemberStacks

open FrameStep Lineage StrandOrigins EndOf StepWalk ReadyArrivalsProof

/-! ## The origins a strand runs -/

/-- One member's turn in `Machine.originsRun`. -/
def also (os : List StrandId) (x : StrandId × MemberKey) : List StrandId :=
  if !x.2.taken && os.contains x.2.origin then x.1 :: os else os

private theorem also_keeps {o : StrandId} : ∀ (ms : List (StrandId × MemberKey)) (os : List StrandId),
    o ∈ os → o ∈ ms.foldl also os
  | [], _, h => h
  | x :: ms, os, h => by
    refine also_keeps ms (also os x) ?_
    unfold also
    split
    · exact List.mem_cons_of_mem _ h
    · exact h

/-- The members one site begins in order: `o` is the origin that reached it. -/
def Ordered (o : StrandId) (news : List (StrandId × MemberKey)) : Prop :=
  ∀ w ∈ news, w.2.origin = o ∧ w.2.taken = false ∧ w.1 ≠ o

private theorem also_all {o : StrandId} : ∀ (news : List (StrandId × MemberKey)) (os : List StrandId),
    Ordered o news → o ∈ os → ∀ w ∈ news, w.1 ∈ news.foldl also os
  | [], _, _, _ => fun _ h => by cases h
  | x :: news, os, all, h => by
    obtain ⟨origin, taken, _⟩ := all x List.mem_cons_self
    have first : also os x = x.1 :: os := by
      simp [also, taken, origin, h]
    intro w hw
    rw [List.foldl_cons, first]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact also_keeps news _ List.mem_cons_self
    · exact also_all news _ (fun w h => all w (List.mem_cons_of_mem _ h)) (List.mem_cons_of_mem _ h) w hw

private theorem also_only {o : StrandId} : ∀ (news : List (StrandId × MemberKey)) (os : List StrandId),
    Ordered o news → ∀ i ∈ news.foldl also os, i ∈ os ∨ (o ∈ os ∧ ∃ w ∈ news, w.1 = i)
  | [], _, _, _, h => .inl h
  | x :: news, os, all, i, hi => by
    obtain ⟨origin, taken, other⟩ := all x List.mem_cons_self
    have rest := also_only news (also os x) (fun w h => all w (List.mem_cons_of_mem _ h)) i hi
    by_cases h : o ∈ os
    · have first : also os x = x.1 :: os := by simp [also, taken, origin, h]
      rw [first] at rest
      rcases rest with rest | ⟨_, w, hw, eq⟩
      · rcases List.mem_cons.mp rest with rfl | rest
        · exact .inr ⟨h, x, List.mem_cons_self, rfl⟩
        · exact .inl rest
      · exact .inr ⟨h, w, List.mem_cons_of_mem _ hw, eq⟩
    · have first : also os x = os := by simp [also, taken, origin, h]
      rw [first] at rest
      exact rest.imp id fun ⟨h', _⟩ => absurd h' h

private theorem also_alone {t : StrandId} : ∀ (ms : List (StrandId × MemberKey)),
    (∀ w ∈ ms, w.2.origin ≠ t) → ms.foldl also [t] = [t]
  | [], _ => rfl
  | x :: ms, none_ => by
    have first : also [t] x = [t] := by simp [also, none_ x List.mem_cons_self]
    rw [List.foldl_cons, first]
    exact also_alone ms fun w h => none_ w (List.mem_cons_of_mem _ h)

variable {P : Type} {m n : Machine P}

private theorem runs_eq (m : Machine P) (s : StrandId) : m.originsRun s = m.members.foldl also [s] := rfl

private theorem runs_self (m : Machine P) (s : StrandId) : s ∈ m.originsRun s :=
  also_keeps _ _ (List.mem_singleton.mpr rfl)

private theorem runs_same (h : n.members = m.members) : n.originsRun = m.originsRun := by
  funext s
  rw [runs_eq, runs_eq, h]

private theorem runs_append {news : List (StrandId × MemberKey)} (h : n.members = m.members ++ news)
    (s : StrandId) : n.originsRun s = news.foldl also (m.originsRun s) := by
  rw [runs_eq, runs_eq, h, List.foldl_append]

/-- What a site's members in order leave in the record of members and in the
frames they begin. -/
private theorem inOrder_records (o : StrandId) (site : Nat) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∃ news, (inOrderMembers m o site i es).1.members = m.members ++ news ∧ Ordered o news ∧
        (∀ g ∈ (inOrderMembers m o site i es).2, ∃ w ∈ news, w.1 = g.act.1) ∧
        ∀ w ∈ news, ∃ g ∈ (inOrderMembers m o site i es).2, g.act.1 = w.1
  | [], m, _ => ⟨[], (List.append_nil _).symm, (fun _ h => by cases h), (fun _ h => by cases h), fun _ h => by cases h⟩
  | (entry, args) :: rest, m, i => by
    obtain ⟨news, members, all, frames, back⟩ := inOrder_records o site rest (inOrderNext m o site i args) (i + 1)
    rw [inOrderMembers_cons]
    refine ⟨(o ++ [(m.counts o).started], { origin := o, site, index := i, taken := false }) :: news, ?_, ?_, ?_, ?_⟩
    · exact members.trans (List.append_assoc _ _ _)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · refine ⟨rfl, rfl, fun eq => ?_⟩
        have := congrArg List.length eq
        simp at this
      · exact all w hw
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨w, hw, eq⟩ := frames g hg
        exact ⟨w, List.mem_cons_of_mem _ hw, eq⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨g, hg, eq⟩ := back w hw
        exact ⟨g, List.mem_cons_of_mem _ hg, eq⟩

private theorem startMembers_keep (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    {x : StrandId × MemberKey} :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (k : Nat), x ∈ m.members →
      x ∈ (startMembers m s o site cells r k es).1.members
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    refine startMembers_keep s o site cells r rest _ (k + 1) ?_
    unfold startNext
    rw [Machine.members_of_kept (emit_kept _ _ _)]
    exact List.mem_append_left _ h

/-- A site whose permission is taken records a member taken, where it has
one. -/
theorem startMembers_taken (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    {es : List (P × List (String × Held))} (some_ : es ≠ []) (m : Machine P) (k : Nat) :
    ∃ x ∈ (startMembers m s o site cells r k es).1.members, x.2.taken = true := by
  cases es with
  | nil => exact absurd rfl some_
  | cons e rest =>
    obtain ⟨entry, args⟩ := e
    refine ⟨(o ++ [(m.counts o).started], { origin := o, site, index := k, taken := true }), ?_, rfl⟩
    rw [startMembers_cons]
    refine startMembers_keep s o site cells r rest _ (k + 1) ?_
    unfold startNext
    rw [Machine.members_of_kept (emit_kept _ _ _)]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-! ## What stands below a frame -/

/-- What holds of a frame and of those below it on its strand's stack. -/
abbrev Standing := Frame SourcePt → List (Frame SourcePt) → Prop

variable (K : Standing)

/-- `K` of each frame of a stack. -/
def Stacked : List (Frame SourcePt) → Prop
  | [] => True
  | g :: below => K g below ∧ Stacked below

/-- A frame begun at the point `q` stands above any others. -/
def BeginsAny (q : SourcePt) : Prop := ∀ g below, g.point = q → K g below

/-- The frame on top of the stack `fs`, gone on at the point `q`, stands above
those below it. -/
def ResumesOn (fs : List (Frame SourcePt)) (q : SourcePt) : Prop :=
  ∀ f callers, fs = f :: callers → ∀ g : Frame SourcePt, g.act = f.act → g.point = q → K g callers

/-- The points a control begins activations at satisfy `F`, and the one it goes
on at `G`; it launches no site, and is no close and no input. -/
def _root_.Kernel.Control.Leads (F G : SourcePt → Prop) : Control SourcePt → Prop
  | .goto n => G n
  | .call e _ _ r => F e ∧ G r
  | .ret _ => True
  | .tail e _ _ => F e
  | .start e _ _ n _ => F e ∧ G n
  | .join n => G n
  | .joinOne _ n => G n
  | .overlap _ _ _ => False
  | .create _ _ _ _ n => G n
  | .share _ _ n => G n
  | .close _ _ _ => False
  | .scopeExit _ _ n => G n
  | .atomicBegin _ h n => h.Settled ∧ G n
  | .atomicEnd n => G n
  | .host _ _ _ _ _ n => G n
  | .input _ _ => False
  | .endExecution _ _ _ _ => True

/-- The rows whose steps an execution of the code took on its way to `last` keep
`K`, which is of a frame's activation and point alone. -/
structure Keeps (c : Started SiteCode) (env : Env) (last : Machine SourcePt) : Prop where
  same : ∀ {g g' : Frame SourcePt} {below : List (Frame SourcePt)}, g'.act = g.act → g'.point = g.point →
    K g below → K g' below
  entry : BeginsAny K (Code.entry c)
  rows : ∀ {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
      {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent} {ctl : Control SourcePt},
    StepTaken c env last m s → RunningFrame c env m s st f → st.frames = f :: callers → f.act.1 = f.origin → K f callers →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl →
      ctl.Leads (BeginsAny K) (ResumesOn K (f :: callers)) ∨
        ∃ ms cells next, ctl = .overlap ms cells next ∧ ResumesOn K (f :: callers) next ∧
          ∀ d g, g.act = f.act → g.point = next → Stacked K callers →
            Stacked K (ReplayEffects.orderedFrames f.origin d ms ++ g :: callers)

variable {K} {c : Started SiteCode}

theorem Stacked.suffix {fs gs : List (Frame SourcePt)} (h : fs <:+ gs) (stack : Stacked K gs) : Stacked K fs := by
  obtain ⟨pre, rfl⟩ := h
  induction pre with
  | nil => exact stack
  | cons g pre ih => exact ih stack.2

/-- A control that settles over points where `K` holds of any frame leads to
such points. -/
theorem leads_of_settled {F F' G : SourcePt → Prop} {ctl : Control SourcePt} (h : ctl.Settled G)
    (straight : ctl.Straight) (begins : ∀ q, G q → F q) (goes : ∀ q, G q → F' q) : ctl.Leads F F' := by
  cases ctl <;> first
    | exact goes _ h
    | exact begins _ h
    | exact ⟨begins _ h.1, goes _ h.2⟩
    | exact ⟨h.1, goes _ h.2⟩
    | exact True.intro
    | exact h.elim
    | exact straight.elim

private theorem run_settled {G : SourcePt → Prop} {mode : Mode SourcePt} (run : mode = .run) : mode.Settled G := by
  rw [run]
  exact True.intro

/-! ## What a strand's record keeps -/

/-- What the record of a strand holds, `O` giving the origins each strand
runs. -/
structure Stands (K : Standing) (O : StrandId → List StrandId) (st : Strand SourcePt) : Prop where
  owned : ∀ act ∈ heldOf st.frames st.pending, act.1 ∈ O st.id
  homed : Homed st.frames
  stack : Stacked K st.frames
  mode : st.mode.Settled (ResumesOn K st.frames)
  straight : st.redirect = []

variable {O : StrandId → List StrandId} {st st' : Strand SourcePt} {f g : Frame SourcePt}
  {callers : List (Frame SourcePt)}

theorem Stands.mono {O' : StrandId → List StrandId} (h : Stands K O st) (more : ∀ t, O t ⊆ O' t) :
    Stands K O' st :=
  ⟨fun act ha => more _ (h.owned act ha), h.homed, h.stack, h.mode, h.straight⟩

/-- A record with the frames, or some off the top, and no activation the old one
does not hold. -/
theorem Stands.fewer (h : Stands K O st) (id : st'.id = st.id) (frames : st'.frames <:+ st.frames)
    (drops : ∀ act ∈ dropsOf st'.pending, act ∈ heldOf st.frames st.pending)
    (mode : st'.mode.Settled (ResumesOn K st'.frames))
    (red : st'.redirect = st.redirect := by rfl) : Stands K O st' where
  straight := red.trans h.straight
  owned := by
    intro act ha
    rw [id]
    rcases List.mem_append.mp ha with ha | ha
    · refine h.owned act (List.mem_append_left _ ?_)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact List.mem_map.mpr ⟨x, frames.subset hx, rfl⟩
    · exact h.owned act (drops act ha)
  homed := fun x hx => h.homed x (frames.subset hx)
  stack := h.stack.suffix frames
  mode := mode

private theorem old_drops {ps : List Pending} (e : dropsOf ps = dropsOf st.pending) :
    ∀ act ∈ dropsOf ps, act ∈ heldOf st.frames st.pending := by
  intro act ha
  rw [e] at ha
  exact List.mem_append_right _ ha

/-- A record whose running frame goes on at another point. -/
theorem Stands.top (h : Stands K O st) (fr : st.frames = f :: callers) (id : st'.id = st.id)
    (frames : st'.frames = g :: callers) (act : g.act = f.act) (org : g.origin = f.origin)
    (stack : Stacked K (g :: callers)) (drops : dropsOf st'.pending = dropsOf st.pending)
    (mode : st'.mode.Settled (ResumesOn K st'.frames))
    (red : st'.redirect = st.redirect := by rfl) : Stands K O st' where
  straight := red.trans h.straight
  owned := by
    have held : heldOf st'.frames st'.pending = heldOf st.frames st.pending := by
      simp only [heldOf, frames, fr, List.map_cons, act, drops]
    rw [held, id]
    exact h.owned
  homed := by
    have homed := h.homed
    rw [fr] at homed
    rw [frames]
    exact homed_cons (by rw [act, org]; exact homed f List.mem_cons_self) fun x hx =>
      homed x (List.mem_cons_of_mem _ hx)
  stack := by rw [frames]; exact stack
  mode := mode

theorem Stands.rest (h : Stands K O st) (fr : st.frames = f :: callers) : Stacked K callers := by
  have stack := h.stack
  rw [fr] at stack
  exact stack.2

theorem Stands.home (h : Stands K O st) (fr : st.frames = f :: callers) : f.origin ∈ O st.id := by
  rw [← h.homed f (by rw [fr]; exact List.mem_cons_self)]
  exact h.owned f.act (by rw [heldOf, fr]; exact List.mem_cons_self)

/-- A record with frames begun above the running one. -/
theorem Stands.above (h : Stands K O st) (fr : st.frames = f :: callers) (id : st'.id = st.id)
    {fs : List (Frame SourcePt)} (frames : st'.frames = fs ++ g :: callers) (act : g.act = f.act)
    (org : g.origin = f.origin) (news : ∀ x ∈ fs, x.act.1 = x.origin ∧ x.act.1 ∈ O st.id)
    (stack : Stacked K (fs ++ g :: callers)) (drops : dropsOf st'.pending = dropsOf st.pending)
    (mode : st'.mode.Settled (ResumesOn K st'.frames))
    (red : st'.redirect = st.redirect := by rfl) : Stands K O st' where
  straight := red.trans h.straight
  owned := by
    intro a ha
    rw [id]
    rw [heldOf, frames, List.map_append, List.append_assoc] at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact (news x hx).2
    · refine h.owned a ?_
      rw [List.map_cons, act, drops] at ha
      rw [heldOf, fr]
      exact ha
  homed := by
    have homed := h.homed
    rw [fr] at homed
    rw [frames]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (news x hx).1
    · exact homed_cons (by rw [act, org]; exact homed f List.mem_cons_self)
        (fun y hy => homed y (List.mem_cons_of_mem _ hy)) x hx
  stack := by rw [frames]; exact stack
  mode := mode

/-- A record whose running activation a self-tail transfer replaces with
another of its origin, and owes the drop of. -/
theorem Stands.replaced (h : Stands K O st) (fr : st.frames = f :: callers) (id : st'.id = st.id)
    (frames : st'.frames = g :: callers) (act : g.act.1 = f.origin) (org : g.origin = f.origin)
    (plain : BeginsAny K g.point) (drops : dropsOf st'.pending = dropsOf st.pending ++ [f.act])
    (mode : st'.mode.Settled (ResumesOn K st'.frames))
    (red : st'.redirect = st.redirect := by rfl) : Stands K O st' where
  straight := red.trans h.straight
  owned := by
    intro a ha
    rw [id]
    rw [heldOf, frames, drops] at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, hx, eq⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hx with here | hx
      · rw [← eq, here, act]
        exact h.home fr
      · refine h.owned a ?_
        rw [heldOf, fr]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_cons_of_mem _ hx, eq⟩)
    · rcases List.mem_append.mp ha with ha | ha
      · exact h.owned a (List.mem_append_right _ ha)
      · rw [List.mem_singleton.mp ha]
        exact h.owned f.act (by rw [heldOf, fr]; exact List.mem_cons_self)
  homed := by
    have homed := h.homed
    rw [fr] at homed
    rw [frames]
    exact homed_cons (act.trans org.symm) fun x hx => homed x (List.mem_cons_of_mem _ hx)
  stack := by rw [frames]; exact ⟨plain _ _ rfl, h.rest fr⟩
  mode := mode

/-- A record that waited goes on, its running frame at the point its mode had. -/
theorem Stands.goto {next : SourcePt} (h : Stands K O st) (run : st.mode = .run)
    (on : ResumesOn K st.frames next) : Stands K O (st.goto next) := by
  unfold Strand.goto
  split
  · rename_i f rest eq
    exact h.top (f := f) (g := { f with point := next }) (callers := rest) eq rfl rfl rfl rfl
      ⟨on f rest eq _ rfl rfl, h.rest eq⟩ rfl (run_settled run)
  · exact h


/-! ## The records of a machine -/

variable {m n : Machine SourcePt}

/-- Every record of a machine stands. -/
def AllStand (K : Standing) (O : StrandId → List StrandId) (m : Machine SourcePt) : Prop :=
  ∀ st ∈ m.strands, Stands K O st

private theorem keep (h : AllStand K O m) (same : n.strands = m.strands) : AllStand K O n := by
  intro st hst
  rw [same] at hst
  exact h st hst

private theorem set (h : AllStand K O m) {y : Strand SourcePt} (hy : Stands K O y) : AllStand K O (m.setStrand y) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  split
  · exact hy
  · exact h z hz

private theorem left (m : Machine SourcePt) (s : StrandId) (ks : List EvKind) (act : ActId) :
    ((m.emit s ks).dropActivation act).strands = m.strands := Machine.emit_strands m s ks

private theorem released (ps : List (Place × (Owned → List ObjId))) (q : List Pending) :
    dropsOf (q ++ ps.map fun (p, w) => Pending.release p w) = dropsOf q := by
  rw [dropsOf_append, dropsOf_map, List.append_nil]
  rintro ⟨_, _⟩
  rfl

private theorem before {ps q : List Pending} (none_ : dropsOf ps = []) : dropsOf (ps ++ q) = dropsOf q := by
  rw [dropsOf_append, none_, List.nil_append]

section Controls

variable {env : Env} {accs : List Access} {eff e : List Effect}

/-- A return. -/
private theorem returned {results : List Owned}
    (h : applyControl env m st f callers (.ret results) accs eff = .next n e) (hm : AllStand K O m)
    (hst : Stands K O st) (run : st.mode = .run) (fr : st.frames = f :: callers) : AllStand K O n := by
  have empty : ([] : List (Frame SourcePt)) <:+ st.frames := List.nil_suffix
  have pops : callers <:+ st.frames := by
    rw [fr]
    exact List.suffix_cons _ _
  have here : f.act ∈ heldOf st.frames st.pending := by
    rw [heldOf, fr]
    exact List.mem_cons_self
  cases callers <;> simp only [applyControl] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       exact keep hm (Machine.emit_strands _ _ _))
    | (cases h
       refine set (keep hm (lifecycleWrite_strands (by assumption))) (hst.fewer rfl empty ?_ (run_settled run))
       intro act ha
       rw [List.mem_singleton.mp ha]
       exact here)
    | (cases h
       exact set (keep hm ((writePairs_strands (by assumption)).trans (left _ _ _ _)))
         (hst.fewer rfl pops (old_drops rfl) (run_settled run)))
    | (cases h
       exact set (keep hm (Machine.lastReturn_strands _ _ _)) (hst.fewer rfl empty (old_drops rfl) (run_settled run)))

/-- A call, above the running frame at the point it resumes at. -/
private theorem called {entry resume : SourcePt} {args : List (String × Held)} {dests : List Place}
    (h : applyControl env m st f callers (.call entry args dests resume) accs eff = .next n e)
    (hm : AllStand K O m) (hst : Stands K O st) (run : st.mode = .run) (fr : st.frames = f :: callers)
    (plain : BeginsAny K entry) (stack : Stacked K ({ f with point := resume } :: callers)) : AllStand K O n := by
  simp only [applyControl] at h
  cases h
  refine set (keep hm ?_) ?_
  · rw [OwnStep.setCounts_strands, Machine.emit_strands]
  refine hst.above (g := { f with point := resume })
    (fs := [{ point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }])
    fr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨rfl, hst.home fr⟩
  · exact ⟨plain _ _ rfl, stack⟩
  · rfl
  · exact run_settled run

/-- A control that launches no site. -/
private theorem control {ctl : Control SourcePt} (h : applyControl env m st f callers ctl accs eff = .next n e)
    (same : ∀ {g g' : Frame SourcePt} {below : List (Frame SourcePt)}, g'.act = g.act → g'.point = g.point →
      K g below → K g' below) (hm : AllStand K O m) (self : ∀ t, t ∈ O t) (hst : Stands K O st) (run : st.mode = .run)
    (fr : st.frames = f :: callers) (hk : ctl.Leads (BeginsAny K) (ResumesOn K (f :: callers))) : AllStand K O n := by
  have rest := hst.rest fr
  have top : Stacked K (f :: callers) := by
    have stack := hst.stack
    rwa [fr] at stack
  have on : ∀ {q : SourcePt} {g : Frame SourcePt}, ResumesOn K (f :: callers) q → g.act = f.act → g.point = q →
      Stacked K (g :: callers) := fun on act point => ⟨on f callers rfl _ act point, rest⟩
  have waits : ∀ {q : SourcePt} {g : Frame SourcePt}, ResumesOn K (f :: callers) q → g.act = f.act →
      ResumesOn K (g :: callers) q := fun {q g} on act g' callers' eq x same point => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact on f callers rfl x (same.trans act) point
  have all : st.frames <:+ st.frames := List.suffix_refl _
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact set hm (hst.top fr rfl rfl rfl rfl (on hk rfl rfl) rfl (run_settled run))
  | call entry args dests resume => exact called h hm hst run fr hk.1 (on hk.2 rfl rfl)
  | ret results => exact returned h hm hst run fr
  | tail entry args rel =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (keep hm ?_) ?_
         · exact (OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _)
         · refine hst.replaced (g :=
             { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests,
               origin := f.origin }) fr ?_ ?_ ?_ ?_ ?_ ?_ ?_
           · rfl
           · rfl
           · rfl
           · rfl
           · exact hk
           · exact (dropsOf_append _ _).trans (congrArg (· ++ [f.act]) (released _ _))
           · exact run_settled run)
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    refine set ?_ (hst.top fr rfl rfl rfl rfl (on hk.2 rfl rfl) rfl (run_settled run))
    intro x hx
    rw [Machine.emit_strands] at hx
    rcases List.mem_append.mp (show x ∈ m.strands ++ [_] from hx) with hx | hx
    · exact hm x hx
    · obtain rfl := List.mem_singleton.mp hx
      refine ⟨?_, homed_cons rfl (fun _ mem => by cases mem), ⟨hk.1 _ _ rfl, True.intro⟩, True.intro, rfl⟩
      intro act ha
      rw [List.mem_singleton.mp ha]
      exact self _
  | join next =>
    simp only [applyControl] at h
    cases h
    exact set hm (hst.top fr rfl rfl rfl rfl ⟨same (g := f) rfl rfl top.1, rest⟩ rfl (waits hk rfl))
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set hm (hst.top fr rfl rfl rfl rfl ⟨same (g := f) rfl rfl top.1, rest⟩ rfl (waits hk rfl))
    · cases h
  | overlap members cells next => exact hk.elim
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm ((OwnStep.setCounts_strands _ _ _).trans (create_strands (by assumption))))
        (hst.top fr rfl rfl rfl rfl (on hk rfl rfl) rfl (run_settled run))
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm (OwnStep.share_strands (by assumption)))
        (hst.top fr rfl rfl rfl rfl (on hk rfl rfl) rfl (run_settled run))
    · cases h
  | close handle dest next => exact hk.elim
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine set (keep hm ?_) (hst.top fr rfl rfl rfl rfl (on hk rfl rfl) (released _ _) (run_settled run))
      split
      · rfl
      · exact Machine.emit_strands _ _ _
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact set (keep hm (OwnStep.begins_strands (by assumption))) (hst.fewer rfl all (old_drops rfl) ⟨hk.1, by
           show ResumesOn K st.frames _
           rw [fr]
           exact hk.2⟩))
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · rename_i ended
      cases h
      exact set (keep hm (OwnStep.complete_strands _ (by assumption)))
        (hst.top fr rfl rfl rfl rfl (on hk rfl rfl) (before (calm_complete ended).2) (run_settled run))
    · cases h
  | host fn args blocks dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine set (keep hm ?_) ?_
        · exact (Machine.emit_strands _ _ _).trans rfl
        · exact hst.top (g := { f with point := next }) fr rfl rfl rfl rfl (on hk rfl rfl) rfl (waits hk rfl)
    · split at h
      · cases h
      · rename_i wrote
        split at h
        · rename_i stored
          cases h
          refine set (keep hm ?_) ?_
          · exact (lifecycleWrite_strands stored).trans ((writePairs_strands wrote).trans
              ((Machine.emit_strands _ _ _).trans rfl))
          · exact hst.top fr rfl rfl rfl rfl (on hk rfl rfl) rfl (run_settled run)
        · cases h
  | input => exact hk.elim
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact keep hm ((OwnStep.setCounts_strands _ _ _).trans ((Machine.emit_strands _ _ _).trans rfl))

private theorem owed {p : Pending} (h : pendingStep m st p = .next n e) (hm : AllStand K O m)
    (hst : Stands K O st) : AllStand K O n := by
  have all : st.frames <:+ st.frames := List.suffix_refl _
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i ended
      cases h
      exact set (keep hm (release_strands (by assumption)))
        (hst.fewer rfl all (old_drops (before (calm_release ended).2)) hst.mode)
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i ended
      cases h
      exact set (keep hm (endOfLife_strands (by assumption)))
        (hst.fewer rfl all (old_drops (before (calm_life ended).2)) hst.mode)
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact set (keep hm (Machine.emit_strands _ _ _)) (hst.fewer rfl all (old_drops rfl) hst.mode)

end Controls

/-! ## A step -/

/-- What a step of strand `s` leaves: it begins no member, or those of one
site, in order, whose origin the strand held and whose first activations it
holds after the step. -/
def Leaves (K : Standing) (s : StrandId) (a n : Machine SourcePt) : Prop :=
  (n.members = a.members ∨ ∃ o news, n.members = a.members ++ news ∧ Ordered o news ∧
      (∃ x act, a.strand? s = some x ∧ act ∈ heldOf x.frames x.pending ∧ act.1 = o) ∧
      ∀ w ∈ news, ∃ y ∈ n.strands, y.id = s ∧ ∃ act ∈ heldOf y.frames y.pending, act.1 = w.1) ∧
    AllStand K n.originsRun n

theorem Leaves.same {s : StrandId} {a n : Machine SourcePt} (members : n.members = a.members)
    (all : AllStand K a.originsRun n) : Leaves K s a n :=
  ⟨.inl members, by rw [runs_same members]; exact all⟩

/-- The machine `v` begun from `u` with a site's members in order, `st` being the
record of the strand that reached the site. -/
private theorem inOrder_leaves {a u v : Machine SourcePt} {s : StrandId} {x : Strand SourcePt}
    {ms : List (SourcePt × List (String × Held))} {next : SourcePt} (k : Nat) (uStrands : u.strands = m.strands)
    (uMembers : u.members = a.members)
    (vStrands : v.strands = (inOrderMembers u f.origin k 0 ms).1.strands)
    (vMembers : v.members = (inOrderMembers u f.origin k 0 ms).1.members)
    (hm : AllStand K a.originsRun m) (hs : a.strand? s = some x)
    (held : heldOf x.frames x.pending = heldOf st.frames st.pending) (id : st.id = s) (here : Present m s)
    (hst : Stands K a.originsRun st) (run : st.mode = .run) (fr : st.frames = f :: callers)
    (gives : ∀ d, Stacked K (ReplayEffects.orderedFrames f.origin d ms ++ { f with point := next } :: callers)) :
    Leaves K s a (v.setStrand
      { st with frames := (inOrderMembers u f.origin k 0 ms).2 ++ { f with point := next } :: callers }) := by
  obtain ⟨news, grown, all, frames, back⟩ := inOrder_records f.origin k ms u 0
  have chain_ := gives (u.counts f.origin).started
  rw [← ReplayEffects.inOrder_frames f.origin k ms u 0] at chain_
  have homes : ∀ y ∈ (inOrderMembers u f.origin k 0 ms).2, y.act.1 = y.origin :=
    fun y hy => ((ordered f.origin k ms u 0).2.2 y hy).2.1
  have same : v.strands = m.strands :=
    vStrands.trans ((OwnStep.inOrderMembers_strands f.origin k ms u 0).trans uStrands)
  have records : v.members = a.members ++ news := by rw [vMembers, grown, uMembers]
  generalize made :
    { st with frames := (inOrderMembers u f.origin k 0 ms).2 ++ { f with point := next } :: callers } = y
  have yid : y.id = st.id := by rw [← made]
  have yframes : y.frames = (inOrderMembers u f.origin k 0 ms).2 ++ { f with point := next } :: callers := by
    rw [← made]
  have ypending : y.pending = st.pending := by rw [← made]
  have ymode : y.mode = st.mode := by rw [← made]
  have runs : (v.setStrand y).members = a.members ++ news := records
  have more : ∀ t, a.originsRun t ⊆ (v.setStrand y).originsRun t := by
    intro t i hi
    rw [runs_append runs]
    exact also_keeps news _ hi
  have mine : ∀ w ∈ news, w.1 ∈ (v.setStrand y).originsRun st.id := by
    rw [runs_append runs]
    exact also_all news _ all (hst.home fr)
  refine ⟨.inr ⟨f.origin, news, runs, all, ⟨x, f.act, hs, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [held, heldOf, fr]
    exact List.mem_cons_self
  · exact hst.homed f (by rw [fr]; exact List.mem_cons_self)
  · intro w hw
    obtain ⟨g, hg, eq⟩ := back w hw
    refine ⟨y, ?_, yid.trans id, g.act, ?_, eq⟩
    · obtain ⟨z, hz⟩ := here
      have there : z ∈ v.strands := by
        rw [same]
        exact List.mem_of_find?_eq_some hz
      refine List.mem_map.mpr ⟨z, there, ?_⟩
      simp only [foundId hz, yid, id, beq_self_eq_true, ↓reduceIte]
    · rw [heldOf, yframes]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨g, List.mem_append_left _ hg, rfl⟩)
  · refine set (keep (fun z hz => (hm z hz).mono more) same) ?_
    refine (hst.mono more).above fr yid yframes rfl rfl ?_ chain_ (by rw [ypending]) (run_settled (ymode.trans run))
      (by rw [← made])
    intro z hz
    obtain ⟨w, hw, eq⟩ := frames z hz
    exact ⟨homes z hz, eq ▸ mine w hw⟩

private theorem emitted (m : Machine SourcePt) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).members = m.members := Machine.members_of_kept (emit_kept _ _ _)

/-- The launch of a site whose members run in order. Of a site with no member
nothing begins, whether its permission is taken or not. -/
private theorem launched {env : Env} {accs : List Access} {eff e : List Effect} {a : Machine SourcePt} {s : StrandId}
    {x : Strand SourcePt} {ms : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (h : applyControl env m st f callers (.overlap ms cells next) accs eff = .next n e)
    (members : m.members = a.members) (hm : AllStand K a.originsRun m) (hs : a.strand? s = some x)
    (held : heldOf x.frames x.pending = heldOf st.frames st.pending) (id : st.id = s) (here : Present m s)
    (hst : Stands K a.originsRun st) (run : st.mode = .run) (fr : st.frames = f :: callers)
    (on : ResumesOn K (f :: callers) next)
    (gives : ∀ d, Stacked K (ReplayEffects.orderedFrames f.origin d ms ++ { f with point := next } :: callers))
    (none_ : NoneTaken n) : Leaves K s a n := by
  simp only [applyControl] at h
  split at h
  · cases ms with
    | nil =>
      cases h
      refine .same members (set (keep hm rfl) (hst.fewer rfl (List.suffix_refl _) (old_drops rfl) ?_))
      show ResumesOn K st.frames _
      rw [fr]
      exact on
    | cons e' rest =>
      cases h
      obtain ⟨w, hw, taken⟩ := startMembers_taken st.id f.origin (m.counts f.origin).sites cells st.reach
        (es := e' :: rest) (List.cons_ne_nil _ _)
        (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) 0
      have not := none_ w hw
      rw [taken] at not
      cases not
  · cases h
    exact inOrder_leaves _ rfl members (Machine.emit_strands _ _ _) (emitted _ _ _) hm
      hs held id here hst run fr gives

private theorem own {env : Env} {last : Machine SourcePt} (known : Keeps K c env last) {a : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) a)
    {s : StrandId} (taken : StepTaken c env last a s) {e : List Effect} (h : stepStrand c env a s = .next n e) (none_ : NoneTaken n)
    (ha : AllStand K a.originsRun a) : Leaves K s a n := by
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  have hst : Stands K a.originsRun st := ha st (List.mem_of_find?_eq_some hs)
  have same : st.frames <:+ st.frames := List.suffix_refl _
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i p ps owes
    have owes : st.pending = p :: ps := owes
    refine .same (Machine.members_of_kept (pendingStep_kept h)) (owed h ha (hst.fewer rfl same ?_ hst.mode))
    intro act hact
    refine List.mem_append_right _ ?_
    rw [owes]
    cases p with
    | drop _ => exact List.mem_cons_of_mem _ hact
    | release _ _ => exact hact
    | endOfLife _ _ => exact hact
  · rename_i owes
    have owes : st.pending = [] := owes
    split at h
    · rename_i mode
      have mode : st.mode = .run := mode
      simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers fr
        have fr : st.frames = f :: callers := fr
        split at h
        · cases h
        · rename_i store evs ctl row
          have members : ((({ a with store } : Machine SourcePt).emit st.id
              (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)).members = a.members :=
            Machine.members_of_kept ((noteClaims_kept _ _).trans (emit_kept _ _ _))
          have strands : ((({ a with store } : Machine SourcePt).emit st.id
              (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)).strands = a.strands := by
            rw [Machine.noteClaims_strands, Machine.emit_strands]
          have hst' : Stands K a.originsRun { st with steps := st.steps + 1, completed := false } :=
            hst.fewer rfl same (old_drops rfl) hst.mode
          have quiet : ∀ {k : Control SourcePt}, (¬∃ ms cells next, k = .overlap ms cells next) →
              applyControl env ((({ a with store } : Machine SourcePt).emit st.id
                (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs))
                { st with steps := st.steps + 1, completed := false } f callers k (RowEvent.accesses evs)
                (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) = .next n e →
              n.members = a.members := fun no step =>
            (congrArg (·.2.1) (applyControl_sites step no)).trans members
          have running : RunningFrame c env a s st f := ⟨reach, live, hs, owes, mode, callers, fr⟩
          have stack := hst.stack
          rw [fr] at stack
          rcases known.rows taken running fr (hst.homed f (by rw [fr]; exact List.mem_cons_self)) stack.1 row with
            hk | ⟨ms, cells, next, rfl, on, gives⟩
          · refine .same (quiet ?_ h) (control h known.same (keep ha strands) (runs_self a) hst' mode fr hk)
            rintro ⟨_, _, _, rfl⟩
            exact hk
          · exact launched h members (keep ha strands) hs rfl (foundId hs : st.id = s)
              ⟨st, (strand?_same strands s).trans hs⟩ hst' mode fr on (fun d => gives d _ rfl rfl stack.2) none_
    · rename_i ids cells next eq
      have mode : ResumesOn K st.frames next := by
        have mode := hst.mode
        have eq : st.mode = .joining ids cells next := eq
        rw [eq] at mode
        exact mode
      split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i joined_
            cases h
            refine .same (Machine.members_of_kept ?_) (set (keep ha ?_) (Stands.goto (hst.fewer rfl same (old_drops rfl)
              True.intro) rfl mode))
            · (rw [setStrand_kept, dropActivations_kept, emit_kept, joinResults_kept joined_,
                reduceCells_kept reduced, emit_kept]) <;> kept_close
            · exact (Machine.emit_strands _ _ _).trans ((OwnStep.joinResults_strands _ joined_).trans
                ((OwnStep.reduceCells_strands _ reduced).trans (Machine.emit_strands _ _ _)))
          · cases h
        · cases h
    · rename_i k dest writes next made eq
      have mode : ResumesOn K st.frames next := by
        have mode := hst.mode
        have eq : st.mode = .host k dest writes next made := eq
        rw [eq] at mode
        exact mode
      cases made with
      | none => cases h
      | some v =>
        try dsimp only at h
        split at h
        · rename_i stored
          cases h
          refine .same (Machine.members_of_kept ?_) (set (keep ha ?_) (Stands.goto (hst.fewer rfl same (old_drops rfl)
            True.intro) rfl mode))
          · (rw [setStrand_kept, lifecycleWrite_kept stored, emit_kept]) <;> kept_close
          · exact (lifecycleWrite_strands stored).trans (Machine.emit_strands _ _ _)
        · cases h
    · rename_i o hd seen next eq
      have mode : hd.Settled ∧ ResumesOn K st.frames next := by
        have mode := hst.mode
        have eq : st.mode = .atomic o hd seen next := eq
        rw [eq] at mode
        exact mode
      refine .same (Machine.members_of_kept (atomicStep_kept h)) ?_
      simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (keep ha (Machine.emit_strands _ _ _)) (hst.fewer rfl same (old_drops rfl) mode))
        | (cases h
           exact set (keep ha (Machine.emit_strands _ _ _))
             (Stands.goto (hst.fewer rfl same (old_drops rfl) True.intro) rfl mode.2))
        | (cases h
           exact set ha (hst.fewer rfl same (old_drops rfl) mode))

/-! ## Every machine -/

/-- What a machine that ran members in order holds of its strands, `K` saying
what stands below each frame. -/
structure GoodFor (K : Standing) (m : Machine SourcePt) : Prop where
  stands : ∀ st ∈ m.strands, Stands K m.originsRun st
  owns : ∀ t, Present m t → ∀ o ∈ m.originsRun t, Owner m t o
  known : ∀ w ∈ m.members, Reserved m w.2.origin

private theorem present_mem {st : Strand SourcePt} (h : st ∈ m.strands) : Present m st.id :=
  present_ids.mpr (List.mem_map.mpr ⟨st, h, rfl⟩)

/-- The strands own the origins they run after a step too. -/
theorem Leaves.good {env : Env} {a : Machine SourcePt} {s : StrandId} {src : StepSource}
    (reach : Reaches c env (Machine.start c) a) (step : stepAt c env a src = some n) (who : src.concerns = s)
    (acts : src ≠ .terminate) (good : GoodFor K a) (leaves : Leaves K s a n) : GoodFor K n := by
  obtain ⟨members, stands⟩ := leaves
  have inv : Inv a := inv_reaches reach (inv_start c)
  have all := everyone reach
  have all' := everyone (reach.tail step)
  have rel : FrameStep.Rel s a n := who ▸ stepAt_rel inv step
  obtain ⟨x, y, hs, mv⟩ := (moved inv all step).resolve_left acts
  rw [who] at hs mv
  have hs : a.strand? s = some x := hs
  have mv : Moved a n s x y := mv
  have growth := mv.growth rel hs
  have known : ∀ w ∈ n.members, Reserved a w.2.origin := by
    intro w hw
    rcases members with same | ⟨o, news, grown, ordered_, ⟨x', act, hx, held, eq⟩, _⟩
    · exact good.known w (same ▸ hw)
    · rw [grown] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact good.known w hw
      · rw [(ordered_ w hw).1, ← eq]
        exact ((all s x' hx).owner act held).used
  refine ⟨stands, fun t ht o' ho' => ?_, fun w hw => growth.reserved (known w hw)⟩
  have old : Present a t → Owner n t o' := by
    intro was
    rcases members with same | ⟨o, news, grown, ordered_, ⟨x', act, hx, held, eq⟩, held'⟩
    · rw [runs_same same] at ho'
      exact growth.owner (good.owns t was o' ho')
    · rw [runs_append grown] at ho'
      rcases also_only news _ ordered_ o' ho' with ho' | ⟨runs, w, hw, rfl⟩
      · exact growth.owner (good.owns t was o' ho')
      · have mine : Owner a s o := eq ▸ (all s x' hx).owner act held
        have here : t = s := (good.owns t was o runs).unique mine was ⟨x', hx⟩
        obtain ⟨z, hz, id, act', held', eq'⟩ := held' w hw
        have there : n.strand? s = some z := by
          rw [← id]
          exact strand?_of_nodup (strandIds_nodup (reach.tail step)) hz
        rw [here, ← eq']
        exact (all' s z there).owner act' held'
  obtain ⟨z, hz⟩ := ht
  by_cases here : t = s
  · exact old (here ▸ ⟨x, hs⟩)
  · rcases mv.others t z here hz with was | ⟨begun, j, le, eq⟩
    · exact old ⟨z, was⟩
    · have alone : n.originsRun t = [t] := by
        refine also_alone _ fun w hw same => ?_
        have res := known w hw
        rw [same, eq] at res
        have := res _ j (List.prefix_refl _)
        omega
      rw [alone] at ho'
      rw [List.mem_singleton.mp ho']
      obtain ⟨p, frames⟩ := begun.frames
      exact (all' t z hz).owner (t, 0) (by rw [heldOf, frames]; exact List.mem_cons_self)

private theorem start_good (c : Started SiteCode) (entry : BeginsAny K (Code.entry c)) :
    GoodFor K (Machine.start c) := by
  refine ⟨fun st hst => ?_, fun t ht o ho => ?_, fun _ hw => by cases hw⟩
  · obtain rfl := List.mem_singleton.mp hst
    refine ⟨fun act ha => ?_, homed_cons rfl (fun _ mem => by cases mem), ⟨entry _ _ rfl, True.intro⟩, True.intro, rfl⟩
    rw [show act = (Code.entryStart (P := SourcePt) c).act from List.mem_singleton.mp ha]
    exact runs_self _ _
  · obtain rfl : o = t := List.mem_singleton.mp ho
    obtain ⟨z, hz⟩ := ht
    have mem : z ∈ (Machine.start c : Machine SourcePt).strands := List.mem_of_find?_eq_some hz
    have id := foundId hz
    rw [List.mem_singleton.mp mem] at id
    have id : ([] : StrandId) = o := id
    subst id
    exact ⟨reservedNil _, self [], fun _ _ h => h⟩

/-- The host's production of an outcome changes the mode of the strand that
waits for it, and no other record. -/
theorem produced_record {env : Env} {a : Machine SourcePt} {t : StrandId} (step : produceStep env a t = some n) :
    ∃ z k dest writes next v, a.strand? t = some z ∧ z.mode = .host k dest writes next none ∧
      ∃ u : Machine SourcePt, u.strands = a.strands ∧
        n.strands = (u.setStrand { z with mode := .host k dest writes next (some v) }).strands := by
  unfold produceStep at step
  split at step
  · cases step
  · rename_i z hz
    split at step
    · rename_i k dest writes next eq
      split at step
      · dsimp only at step
        split at step
        · rename_i made
          cases step
          obtain ⟨u, wrote, rfl⟩ := produce_writes made
          exact ⟨z, k, dest, writes, next, _, hz, eq, u.markHost a.trace.size,
            (writePairs_strands wrote).trans (Machine.emit_strands _ _ _), rfl⟩
        · cases step
      · cases step
    · cases step

/-- A step of the host for a strand is its production of the strand's
outcome. -/
theorem host_produces {env : Env} {a : Machine SourcePt} {t : StrandId}
    (step : stepAt c env a (.host t) = some n) : produceStep env a t = some n := by
  simp only [stepAt] at step
  split at step
  · exact step
  · cases step

/-- Every machine an execution passes on its way to `last` without a site's
permission taken is `GoodFor`. -/
theorem goodFor {env : Env} {last : Machine SourcePt} (known : Keeps K c env last)
    (reach : Reaches c env (Machine.start c) m) (rest : Reaches c env m last) : NoneTaken m → GoodFor K m := by
  refine reaches_invariant (c := c) (env := env)
    (fun m : Machine SourcePt => Reaches c env m last → NoneTaken m → GoodFor K m)
    (fun _ _ => start_good c known.entry) ?_ reach rest
  intro a n src before_ ih step rest none_
  have was := ih (.step a n last src step rest) fun x hx => none_ x (members_of_reaches before_ ((Reaches.refl a).tail step) hx)
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step
         exact ⟨was.stands, fun t ht o ho => ⟨(was.owns t ht o ho).used, (was.owns t ht o ho).under,
           (was.owns t ht o ho).longest⟩, was.known⟩)
  | host s =>
    have made := host_produces step
    obtain ⟨z, k, dest, writes, next, v, hz, eq, u, strands, same⟩ := produced_record made
    have stands := was.stands z (List.mem_of_find?_eq_some hz)
    have mode := stands.mode
    rw [eq] at mode
    refine Leaves.good before_ step rfl (by intro no; cases no) was
      (.same (Machine.members_of_kept (produce_kept made)) ?_)
    have waits : Stands K a.originsRun { z with mode := .host k dest writes next (some v) } :=
      ⟨stands.owned, stands.homed, stands.stack, mode, stands.straight⟩
    exact keep (set (keep was.stands strands) waits) same
  | strand s =>
    have by_ : stepBy c env a s = some n := step
    have taken : StepTaken c env last a s := ⟨before_, n, by_, rest⟩
    obtain ⟨n', e, next⟩ := stepBy_next by_
    simp only [stepBy, next] at by_
    split at by_
    · cases by_
      have leaves : Leaves K s a n' := own known before_ taken next none_ was.stands
      exact Leaves.good before_ step rfl (by intro no; cases no) was leaves
    · cases by_

private theorem drops_eq : ∀ ps : List Pending,
    ps.filterMap (fun | .drop act => some act | _ => none) = dropsOf ps
  | [] => rfl
  | .drop act :: ps => congrArg (act :: ·) (drops_eq ps)
  | .release _ _ :: ps => drops_eq ps
  | .endOfLife _ _ :: ps => drops_eq ps

/-- `GoodFor` gives `SiteFrames`, where `K` puts the activation that reached a
site below its members. -/
theorem GoodFor.siteFrames (h : GoodFor K m) (callers : ∀ fs, Stacked K fs → callersStand fs = true) :
    SiteFrames m := by
  refine ⟨fun st hst => ⟨fun f hf => ?_, fun act ha => ?_⟩, fun st hst => callers _ (h.stands st hst).stack,
    fun st hst st' hst' o ho ho' => ?_⟩
  · exact (h.stands st hst).owned _ (List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
  · have ha : act ∈ dropsOf st.pending := by
      rw [← drops_eq]
      exact ha
    exact (h.stands st hst).owned _ (List.mem_append_right _ ha)
  · have here := present_mem hst
    have there := present_mem hst'
    exact (h.owns _ here o ho).unique (h.owns _ there o ho') here there

end MemberStacks

end DescribeProof

end Kernel
