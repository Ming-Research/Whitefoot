module

public import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
public import Whitefoot.ConcurrencyProof.StrandOrder

/-!
# What each strand names, and which strands it has still to join (#779)

Two facts of every machine an execution reaches whose rows name only places
of their frames (`RowsStayLocalIn`), whatever the code starts or overlaps:

- a reference, a redirection, a destination and an owed release select only
  bindings of activations whose origin prefixes the origin that holds them
  (`Places`), so each access of a step is at a binding of an activation above
  the step's origin or of a child it joins (`nearby`);
- a strand that has not completed is one that a strand has still to join, and
  a completed strand joins none (`Tended`), so every strand below a completed
  one has completed (`completedBelow`).

`MemberLineage` proves the first beside what only code whose overlapped
members never wait keeps, such as the launch each member came from. Here a
member may wait, so nothing is said of the launch. One walk of the step
function carries both facts (`Left`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace PlacesAbove

open Lineage
open StrandOrigins (kidsOf joined)

variable {C P : Type} {m n u v w : Machine P} {s o : StrandId} {st t : Strand P} {f g : Frame P}
  {fs : List (Frame P)} {ids : List StrandId} {N : StrandId → Prop}

/-! ## What a strand's record names -/

/-- What a frame of strand `s` names. -/
structure Fit (s : StrandId) (f : Frame P) : Prop where
  under : s <+: f.origin
  home : f.act.1 = f.origin
  dests : ∀ p ∈ f.dests, Local f.origin p
  kids : ∀ x ∈ f.children, ∃ i, x = f.origin ++ [i]

/-- What the mode of a strand names that runs in origin `o` with frames `fs`. -/
def Fits (o : StrandId) (fs : List (Frame P)) : Mode P → Prop
  | .run => True
  | .joining ids cells _ => fs ≠ [] ∧ (∀ x ∈ ids, ∃ i, x = o ++ [i]) ∧ ∀ cl ∈ cells, Local o cl.cell
  | .host _ d ws _ v => fs ≠ [] ∧ Local o d ∧ (∀ p ∈ ws, Local o p) ∧ ∀ x, v = some x → x.targets = none
  | .atomic _ h seen _ => fs ≠ [] ∧ seen.length ≤ h.words.length

/-- A strand's record names only bindings above the origin that holds them. -/
structure Above (st : Strand P) : Prop where
  result : Result st.id st
  redirects : Redirects st.id st.redirect
  frames : ∀ f ∈ st.frames, Fit st.id f
  pending : Queue st.origin [] st.pending
  mode : Fits st.origin st.frames st.mode

theorem Above.under (ok : Above st) : st.id <+: st.origin := by
  unfold Strand.origin
  split
  · rename_i eq
    exact (ok.frames _ (by rw [eq]; exact List.mem_cons_self)).under
  · exact self _

theorem Above.safe (ok : Above st) : Redirects st.origin st.reach.redirect := by
  rw [reachRedirect]
  exact ok.redirects.extend ok.under

theorem Above.head (ok : Above st) (frames : st.frames = f :: fs) : Fit st.id f :=
  ok.frames f (by rw [frames]; exact List.mem_cons_self)

theorem Above.tail (ok : Above st) (frames : st.frames = f :: fs) : ∀ g ∈ fs, Fit st.id g :=
  fun g hg => ok.frames g (by rw [frames]; exact List.mem_cons_of_mem _ hg)

theorem none_owed : Queue o [] [] := fun _ h => by cases h

theorem owes_append {ps qs : List Pending} (h : Queue o [] ps) (k : Queue o [] qs) : Queue o [] (ps ++ qs) :=
  h.append k

theorem goto_eq {st : Strand P} (h : st.frames = f :: fs) (next : P) :
    st.goto next = { st with frames := { f with point := next } :: fs } := by
  unfold Strand.goto
  rw [h]

/-! ## The machine -/

/-- Every place a machine holds names bindings above the origin that holds it. -/
structure Places (m : Machine P) : Prop where
  roots : Roots m.store
  strands : ∀ x st, m.strand? x = some st → Above st

/-- Each strand that has not completed, but the root, is one another has still
to join, and a completed strand joins none. -/
structure Tended (m : Machine P) : Prop where
  held : ∀ x st, m.strand? x = some st → st.completed = false → x ≠ [] →
    ∃ y t, m.strand? y = some t ∧ x ∈ kidsOf t.frames t.mode
  done : ∀ x st, m.strand? x = some st → st.completed = true → kidsOf st.frames st.mode = []

/-- What a part of a step before it replaces the strand's record leaves: the
strands, the events it makes in origin `o`, and the references of the store. -/
structure Soft (N : StrandId → Prop) (o : StrandId) (ids : List StrandId) (m n : Machine P) : Prop where
  strands : n.strands = m.strands
  trace : Trace N o ids m n
  roots : Roots m.store → Roots n.store

namespace Soft

theorem refl : Soft N o ids m m := ⟨rfl, .same rfl, id⟩

theorem trans (h : Soft N o ids m n) (k : Soft N o ids n u) : Soft N o ids m u :=
  ⟨k.strands.trans h.strands, h.trace.trans k.trace, k.roots ∘ h.roots⟩

theorem quiet (h : Quiet N o ids m n) : Soft N o ids m n := ⟨h.strands, h.trace, fun r => (h.store r).1⟩

theorem counts (m : Machine P) (x : StrandId) (k : Counts) : Soft N o ids m (m.setCounts x k) :=
  ⟨rfl, .same rfl, id⟩

theorem noteLaunch (m : Machine P) (x : StrandId) (site : Nat) (pt : P) : Soft N o ids m (m.noteLaunch x site pt) :=
  quiet (.noteLaunch _ _ _ _)

theorem drop (m : Machine P) (a : ActId) : Soft N o ids m (m.dropActivation a) :=
  ⟨rfl, .same rfl, fun r => r.drop a⟩

theorem leaves (m : Machine P) (s : StrandId) (a : ActId) (near : a.1 = o) :
    Soft N o ids m ((m.emit s (activationEnd m a)).dropActivation a) :=
  (quiet (.emit _ _ _ (scopeKinds _ _ (.inl near)))).trans (drop _ _)

theorem binds (m : Machine P) (a : ActId) {args : List (String × Held)} (ok : Args a.1 args) :
    Soft N o ids m { m with store := bindArgs m.store a args } :=
  ⟨rfl, .same rfl, fun r => (bind r ok).1⟩

theorem names (m : Machine P) (s : StrandId) (a : ActId) (args : List (String × Held)) (ok : Args a.1 args)
    (near : a.1 = o) : Soft N o [] m (m.emit s (bindEvents a args)) :=
  quiet (.emit _ _ _ (bindKinds _ _ ok (.inl near)))

end Soft

/-- Strand `x` is one that origin `o` started and that the strand with the
record `st`, which owes no step, is joining, and has completed at `m`. -/
def FinishedChild (o : StrandId) (st : Strand P) (m : Machine P) (x : StrandId) : Prop :=
  x ∈ joined st.mode ∧ st.pending = [] ∧ (∃ q, x = o ++ [q]) ∧ ∃ z, m.strand? x = some z ∧ z.completed = true

/-- What a step leaves that a strand with the record `st` takes from `m` in
origin `o`: its new record `t` and the strands it starts, or the end of the
execution. -/
inductive Left (N : StrandId → Prop) (o : StrandId) (m n : Machine P) (st : Strand P) : Prop where
  | goes (t : Strand P) (extra : List (Strand P)) (ids : List StrandId) (upd : Update m n t extra)
      (id : t.id = st.id) (roots : Roots n.store) (trace : Trace N o ids m n)
      (edges : ∀ x ∈ ids, FinishedChild o st m x) (fit : Above t)
      (new : ∀ a ∈ extra, Above a ∧ a.id ∈ kidsOf t.frames t.mode ∧ a.completed = false)
      (kids : ∀ i ∈ kidsOf st.frames st.mode, i ∈ kidsOf t.frames t.mode ∨
        ∀ z, m.strand? i = some z → z.completed = true)
      (done : t.completed = true → kidsOf t.frames t.mode = [])
  | ends (strands : n.strands = m.strands) (roots : Roots n.store) (trace : Trace N o [] m n)

theorem unmoved (strands : n.strands = m.strands) (roots : Roots n.store) (old : Places m) (tended : Tended m) :
    Places n ∧ Tended n := by
  have same : ∀ y, n.strand? y = m.strand? y := fun y => by unfold Machine.strand?; rw [strands]
  exact ⟨⟨roots, fun y a h => old.strands y a ((same y).symm.trans h)⟩,
    ⟨fun y a h => by
      rw [same] at h
      intro d e
      obtain ⟨z, b, hz, mem⟩ := tended.held y a h d e
      exact ⟨z, b, (same z).trans hz, mem⟩,
    fun y a h => tended.done y a ((same y).symm.trans h)⟩⟩

theorem Left.places {x : Strand P} (h : Left N o m n st) (old : Places m) (here : m.strand? s = some x)
    (id : st.id = s) (kids : kidsOf x.frames x.mode = kidsOf st.frames st.mode) (active : x.completed = false)
    (tended : Tended m) : Places n ∧ Tended n := by
  cases h with
  | ends strands roots trace => exact unmoved strands roots old tended
  | goes t extra ids upd tid roots trace edges fit new kept done =>
    have own : t.id = s := tid.trans id
    refine ⟨⟨roots, fun y a h => ?_⟩, ⟨fun y a h d e => ?_, fun y a h d => ?_⟩⟩
    · rcases upd.classify h with rfl | ⟨was, _⟩ | mem
      · exact fit
      · exact old.strands y a was
      · exact (new a mem).1
    · have here' : n.strand? s = some t := by rw [← own]; exact upd.here
      have carry : ∀ b, m.strand? y = some b → b.completed = false →
          ∃ z c, n.strand? z = some c ∧ y ∈ kidsOf c.frames c.mode := by
        intro b hb open_
        obtain ⟨z, c, hz, mem⟩ := tended.held y b hb open_ e
        by_cases eq : z = s
        · subst eq
          cases Option.some.inj (hz.symm.trans here)
          rcases kept y (by rw [← kids]; exact mem) with stays | gone
          · exact ⟨_, t, here', stays⟩
          · rw [gone b hb] at open_
            cases open_
        · exact ⟨z, c, upd.other hz (by rw [own]; exact eq), mem⟩
      rcases upd.classify h with rfl | ⟨was, _⟩ | mem
      · have eq : y = s := (foundId h).symm.trans own
        subst eq
        exact carry x here active
      · exact carry a was d
      · exact ⟨s, t, here', by rw [← foundId h]; exact (new a mem).2.1⟩
    · rcases upd.classify h with rfl | ⟨was, _⟩ | mem
      · exact done d
      · exact tended.done y a was d
      · rw [(new a mem).2.2] at d
        cases d

theorem Left.trace (h : Left N o m n st) :
    ∃ ids, Trace N o ids m n ∧ ∀ x ∈ ids, FinishedChild o st m x := by
  cases h with
  | goes _ _ ids _ _ _ trace edges => exact ⟨ids, trace, edges⟩
  | ends _ _ trace => exact ⟨[], trace, fun _ h => (by cases h)⟩

/-- A step that only replaces its strand's record. -/
theorem settle (here : Present m st.id) (roots : Roots m.store) {eff : List Effect}
    (eq : n = commit (u.setStrand t) eff) (soft : Soft N o ids m u)
    (edges : ∀ x ∈ ids, FinishedChild o st m x)
    (id : t.id = st.id) (fit : Above t)
    (kids : ∀ i ∈ kidsOf st.frames st.mode, i ∈ kidsOf t.frames t.mode ∨
      ∀ z, m.strand? i = some z → z.completed = true)
    (done : t.completed = true → kidsOf t.frames t.mode = []) : Left N o m n st := by
  subst eq
  refine .goes t [] ids ⟨?_, by rw [id]; exact here, by simp⟩ id (soft.roots roots) soft.trace edges fit
    (by simp) kids done
  simp only [commit, Machine.setStrand, soft.strands, List.append_nil]

/-! ## The control of a row -/

/-- A running strand whose row has run: `u` is the machine after the row's
accesses. -/
structure Row (N : StrandId → Prop) (env : Env) (m u : Machine P) (st : Strand P) (f : Frame P)
    (fs : List (Frame P)) (ctl : Control P) : Prop where
  here : Present m st.id
  roots : Roots m.store
  quiet : Quiet N f.origin [] m u
  ok : Above st
  frames : st.frames = f :: fs
  pending : st.pending = []
  mode : st.mode = .run
  active : st.completed = false
  ops : Operands env m f.origin ctl
  anew : ∀ len x, Fresh f.origin (m.counts f.origin).started len x → N x

namespace Row

variable {env : Env} {ctl : Control P} {accs : List Access} {eff : List Effect}

theorem origin (r : Row N env m u st f fs ctl) : st.origin = f.origin := by rw [Strand.origin, r.frames]

theorem fit (r : Row N env m u st f fs ctl) : Fit st.id f := r.ok.head r.frames

theorem safe (r : Row N env m u st f fs ctl) : Redirects f.origin st.reach.redirect := by
  rw [← r.origin]
  exact r.ok.safe

theorem target (r : Row N env m u st f fs ctl) (p : Place) (hp : p ∈ ctl.places) : Local f.origin (st.reached p) :=
  (r.ops.places p hp).redirect r.safe

theorem owned (r : Row N env m u st f fs ctl) : kidsOf st.frames st.mode = f.children ++ fs.flatMap Frame.children := by
  rw [r.frames, r.mode]
  simp [kidsOf, joined]

theorem open_ (r : Row N env m u st f fs ctl) {q : Prop} (h : st.completed = true) : q := by
  rw [r.active] at h
  cases h

/-- A step after which the strand has the record `t`. -/
theorem leave (r : Row N env m u st f fs ctl) (eq : n = commit (v.setStrand t) eff) (soft : Soft N f.origin [] u v)
    (id : t.id = st.id) (fit : Above t)
    (kids : ∀ i ∈ f.children ++ fs.flatMap Frame.children, i ∈ kidsOf t.frames t.mode)
    (done : t.completed = true → kidsOf t.frames t.mode = []) : Left N f.origin m n st :=
  settle r.here r.roots eq ((Soft.quiet r.quiet).trans soft) (fun _ h => by cases h) id fit
    (fun i hi => .inl (kids i (by rw [← r.owned]; exact hi))) done

/-- The strand's record where its frame moves to another point. -/
theorem moved (r : Row N env m u st f fs ctl) (pt : P) : ∀ g ∈ { f with point := pt } :: fs, Fit st.id g := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | later
  · exact ⟨r.fit.under, r.fit.home, r.fit.dests, r.fit.kids⟩
  · exact r.ok.tail r.frames g later

/-- A step after which the strand goes on at another point of its frame. -/
theorem next (r : Row N env m u st f fs ctl) {pt : P} {ps : List Pending} {hs : List ObjId} {ro : Bool}
    (eq : n = commit (v.setStrand { st with
      frames := { f with point := pt } :: fs, pending := ps, holding := hs, readOnly := ro }) eff)
    (soft : Soft N f.origin [] u v) (owes : Queue f.origin [] ps) : Left N f.origin m n st := by
  refine r.leave eq soft rfl ⟨r.ok.result, r.ok.redirects, r.moved pt, owes, ?_⟩ (fun i hi => ?_)
    (fun h => r.open_ h)
  · show Fits _ _ st.mode
    rw [r.mode]
    trivial
  · exact List.mem_append_left _ hi

/-- A step after which the strand has a mode other than running. -/
theorem waits (r : Row N env m u st f fs ctl) {md : Mode P} {xs : List StrandId}
    (eq : n = commit (v.setStrand { st with frames := { f with children := xs } :: fs, mode := md }) eff)
    (soft : Soft N f.origin [] u v) (fits : Fits f.origin ({ f with children := xs } :: fs) md)
    (sub : ∀ x ∈ xs, x ∈ f.children) (kids : ∀ x ∈ f.children, x ∈ xs ∨ x ∈ joined md) : Left N f.origin m n st := by
  refine r.leave eq soft rfl ⟨r.ok.result, r.ok.redirects, ?_, ?_, fits⟩ (fun i hi => ?_) (fun h => r.open_ h)
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | later
    · exact ⟨r.fit.under, r.fit.home, r.fit.dests, fun x hx => r.fit.kids x (sub x hx)⟩
    · exact r.ok.tail r.frames g later
  · show Queue f.origin [] st.pending
    rw [r.pending]
    exact none_owed
  · show i ∈ (xs ++ fs.flatMap Frame.children) ++ joined md
    rcases List.mem_append.mp hi with mine | other
    · rcases kids i mine with stays | gone
      · exact List.mem_append_left _ (List.mem_append_left _ stays)
      · exact List.mem_append_right _ gone
    · exact List.mem_append_left _ (List.mem_append_right _ other)

/-- A step after which the strand waits in its row. -/
theorem holds (r : Row N env m u st f fs ctl) {md : Mode P} (eq : n = commit (v.setStrand { st with mode := md }) eff)
    (soft : Soft N f.origin [] u v) (fits : Fits f.origin st.frames md) : Left N f.origin m n st := by
  refine r.leave eq soft rfl ⟨r.ok.result, r.ok.redirects, r.ok.frames, ?_, ?_⟩ (fun i hi => ?_)
    (fun h => r.open_ h)
  · show Queue st.origin [] st.pending
    rw [r.pending]
    exact none_owed
  · show Fits st.origin st.frames md
    rw [r.origin]
    exact fits
  · refine List.mem_append_left _ ?_
    show i ∈ st.frames.flatMap Frame.children
    rw [r.frames]
    exact hi

/-- A step after which the strand waits with its frame at the point it resumes at. -/
theorem parks (r : Row N env m u st f fs ctl) {md : Mode P} {pt : P}
    (eq : n = commit (v.setStrand { st with frames := { f with point := pt } :: fs, mode := md }) eff)
    (soft : Soft N f.origin [] u v) (fits : Fits f.origin ({ f with point := pt } :: fs) md) :
    Left N f.origin m n st := by
  refine r.leave eq soft rfl ⟨r.ok.result, r.ok.redirects, r.moved pt, ?_, fits⟩ (fun i hi => ?_)
    (fun h => r.open_ h)
  · show Queue f.origin [] st.pending
    rw [r.pending]
    exact none_owed
  · exact List.mem_append_left _ hi

theorem noPending (r : Row N env m u st f fs ctl) : Queue f.origin [] st.pending := by
  rw [r.pending]
  exact none_owed

theorem call {entry pt : P} {args : List (String × Held)} {dests : List Place}
    (r : Row N env m u st f fs (.call entry args dests pt))
    (run : Yields n (applyControl env u st f fs (.call entry args dests pt) accs eff)) : Left N f.origin m n st := by
  have eq := run
  simp only [applyControl, Yields] at eq
  have args_ : Args f.origin args := fun d hd => r.ops.args _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
  refine r.leave eq (((Soft.binds u (f.origin, (u.counts f.origin).acts) args_).trans (.names _ st.id (f.origin, _) args args_ rfl)).trans
    (.counts _ _ _)) rfl ⟨r.ok.result, r.ok.redirects, ?_, r.noPending, ?_⟩ (fun i hi => ?_) (fun h => r.open_ h)
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | later
    · exact ⟨r.fit.under, rfl, r.ops.places, fun _ h => (by cases h)⟩
    · exact r.moved pt g later
  · show Fits _ _ st.mode
    rw [r.mode]
    trivial
  · exact List.mem_append_left _ hi

theorem tail {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (r : Row N env m u st f fs (.tail entry args rel))
    (run : Yields n (applyControl env u st f fs (.tail entry args rel) accs eff)) : Left N f.origin m n st := by
  have eq := run
  simp only [applyControl] at eq
  have alone : f.children = [] := by
    cases hc : f.children with
    | nil => rfl
    | cons => simp [hc, Yields] at eq
  split at eq
  · cases eq
  split at eq
  · cases eq
  simp only [Yields] at eq
  have args_ : Args f.origin args := fun d hd => r.ops.args _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
  refine r.leave eq (((Soft.binds u (f.origin, (u.counts f.origin).acts) args_).trans (.names _ st.id (f.origin, _) args args_ rfl)).trans
    (.counts _ _ _)) rfl ⟨r.ok.result, r.ok.redirects, ?_, ?_, ?_⟩ (fun i hi => ?_) (fun h => r.open_ h)
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | later
    · exact ⟨r.fit.under, rfl, r.fit.dests, fun _ h => (by cases h)⟩
    · exact r.ok.tail r.frames g later
  · refine owes_append (owes_append r.noPending ?_) ?_
    · intro p hp
      obtain ⟨⟨q, walk⟩, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨a, w⟩, ha, same⟩ := List.mem_map.mp hq
      cases same
      exact r.target a (List.mem_map.mpr ⟨_, ha, rfl⟩)
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨r.fit.home, List.not_mem_nil⟩
  · show Fits _ _ st.mode
    rw [r.mode]
    trivial
  · rw [alone] at hi
    exact List.mem_append_left _ hi

theorem ends (r : Row N env m u st f fs ctl) {value : List Held} {s : StrandId}
    (eq : n = commit (({ u with ended := some value } : Machine P).emit s [.ended]) eff) :
    Left N f.origin m n st := by
  subst eq
  have q : Soft N f.origin [] ({ u with ended := some value } : Machine P)
      (({ u with ended := some value } : Machine P).emit s [.ended]) :=
    .quiet (.emit _ _ _ (by simp [Kind]))
  have first : Soft N f.origin [] u ({ u with ended := some value } : Machine P) := ⟨rfl, .same rfl, id⟩
  have all := (Soft.quiet r.quiet).trans (first.trans q)
  exact .ends all.strands (all.roots r.roots) all.trace

/-- A last return that completes the strand. -/
theorem lastRet {res : Option Held} (r : Row N env m u st f [] ctl) (alone : f.children = [])
    (value : ∀ v, res = some v → v.targets = none)
    (eq : n = commit ((u.lastReturn st.id f.act).setStrand
      { st with completed := true, frames := [], result := res }) eff) : Left N f.origin m n st := by
  have soft : Soft N f.origin [] u (u.lastReturn st.id f.act) := by
    rcases Machine.lastReturn_cases u st.id f.act with ⟨_, same⟩ | ⟨_, dropped⟩
    · rw [same]
      exact .refl
    · rw [dropped]
      exact .leaves _ _ _ r.fit.home
  refine r.leave eq soft rfl ⟨⟨r.ok.result.1, value⟩, r.ok.redirects, fun _ h => (by cases h), ?_, ?_⟩
    (fun i hi => ?_) (fun _ => ?_)
  · show Queue st.id [] st.pending
    rw [r.pending]
    exact none_owed
  · show Fits _ _ st.mode
    rw [r.mode]
    trivial
  · rw [alone] at hi
    cases hi
  · show kidsOf [] st.mode = []
    rw [r.mode]
    rfl

theorem slot (r : Row N env m u st f fs ctl) : Local f.origin (discardedResultPlace f.act) := by
  intro a name eq
  change Root.binding f.act "%spawn-result" = .binding a name at eq
  cases eq
  rw [r.fit.home]
  exact self _

/-- A last return whose result the strand has still to release. -/
theorem discard {walk : Owned → List ObjId} {v : Owned} (r : Row N env m u st f [] ctl) (alone : f.children = [])
    (home : f.act.1 = st.id)
    (write : lifecycleWrite u st.id st.writes (discardedResultPlace f.act) (.owned v) = .ok w)
    (eq : n = commit (w.setStrand { st with
      frames := []
      resultRelease := none
      pending := [.release (discardedResultPlace f.act) walk, .drop f.act] }) eff) : Left N f.origin m n st := by
  refine r.leave eq (.quiet (.write (.inl r.slot) rfl write)) rfl
    ⟨r.ok.result, r.ok.redirects, fun _ h => (by cases h), ?_, ?_⟩ (fun i hi => ?_) (fun h => r.open_ h)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · intro a name eq
      change Root.binding f.act "%spawn-result" = .binding a name at eq
      cases eq
      rw [home]
      exact self _
    · exact ⟨home, List.not_mem_nil⟩
  · show Fits _ _ st.mode
    rw [r.mode]
    trivial
  · rw [alone] at hi
    cases hi

theorem ret {results : List Owned} (r : Row N env m u st f fs (.ret results))
    (run : Yields n (applyControl env u st f fs (.ret results) accs eff)) : Left N f.origin m n st := by
  simp only [applyControl] at run
  have alone : f.children = [] := by
    cases hc : f.children with
    | nil => rfl
    | cons => simp [hc, Yields] at run
  cases fs with
  | nil =>
    repeat' (split at run <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases run; done)
      | exact r.discard alone (by assumption) (by assumption) run
      | exact r.lastRet alone (firstOwned results) run
      | exact r.lastRet alone (firstOwnedIf _ results) run
      | exact r.lastRet (res := none) alone (fun _ h => by cases h) run
      | exact r.ends run
  | cons g gs =>
    simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at run
    generalize hw : writePairs _ _ _ _ = wr at run
    cases wr with
    | error =>
      dsimp only at run
      repeat' split at run
      all_goals cases run
    | ok w =>
      dsimp only at run
      have eq : n = commit (w.setStrand { st with frames := g :: gs }) eff := by
        repeat' split at run
        all_goals first
          | (cases run; done)
          | exact run
      change writePairs ((u.emit st.id (activationEnd u f.act)).dropActivation f.act) st.id st.writes
        (if !f.dests.isEmpty then (f.dests.map st.reached).zip (results.map Held.owned)
         else []) = .ok w at hw
      have wrote : Soft N f.origin [] ((u.emit st.id (activationEnd u f.act)).dropActivation f.act) w := by
        split at hw
        · exact .quiet (Quiet.writes (st := st) (fun p hp => (r.fit.dests p hp).redirect r.safe)
            (ownedPairs f.dests results) hw)
        · rw [writePairs] at hw
          cases hw
          exact .refl
      refine r.leave eq ((Soft.leaves _ _ _ r.fit.home).trans wrote) rfl
        ⟨r.ok.result, r.ok.redirects, r.ok.tail r.frames, ?_, ?_⟩ (fun i hi => ?_) (fun h => r.open_ h)
      · show Queue _ [] st.pending
        rw [r.pending]
        exact none_owed
      · show Fits _ _ st.mode
        rw [r.mode]
        trivial
      · rw [alone] at hi
        exact List.mem_append_left _ hi

theorem start {entry pt : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} (r : Row N env m u st f fs (.start entry args dest pt walk))
    (run : Yields n (applyControl env u st f fs (.start entry args dest pt walk) accs eff)) :
    Left N f.origin m n st := by
  let x := f.origin ++ [(u.counts f.origin).started]
  let child : Strand P := {
    id := x, frames := [{ point := entry, act := (x, 0), origin := x }], resultTo := dest,
    resultRelease := walk }
  let v : Machine P := { u with
    store := bindArgs u.store (x, 0) args, strands := u.strands ++ [child] }
  let w := v.setCounts f.origin { u.counts f.origin with started := (u.counts f.origin).started + 1 }
  let out := w.emit st.id (.start x :: bindEvents (x, 0) args)
  let parent := { st with frames := { f with point := pt, children := f.children ++ [x] } :: fs }
  change n = commit (out.setStrand parent) eff at run
  have sub : f.origin <+: x := ⟨[(u.counts f.origin).started], rfl⟩
  have argsOk : Args x args := by
    apply Args.extend (x := f.origin) _ sub
    intro d hd
    exact r.ops.args _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
  have fresh : Fresh f.origin (m.counts f.origin).started 1 x :=
    ⟨0, by decide, by simp [x, r.quiet.count]⟩
  have q : Quiet N f.origin [] w out := by
    refine .emit _ _ _ ?_
    intro kind hk
    rcases List.mem_cons.mp hk with rfl | tail
    · exact ⟨⟨_, rfl⟩, r.anew 1 x fresh⟩
    · exact bindKinds _ _ argsOk (.inr ⟨⟨_, rfl⟩, r.anew 1 x fresh⟩) kind tail
  have pre := (r.quiet.store r.roots).1
  have childOk : Above child := by
    refine ⟨⟨?_, fun _ h => (by cases h)⟩, fun _ h => (by cases h), ?_, none_owed, trivial⟩
    · intro p hp
      change dest = some p at hp
      exact (r.ops.places p (by simp [Control.places, hp])).extend sub
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨self _, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  refine .goes parent [child] [] ⟨?_, r.here, ?_⟩ rfl ?_ ?_ (fun _ h => by cases h)
    ⟨r.ok.result, r.ok.redirects, ?_, r.noPending, ?_⟩ ?_ (fun i hi => .inl ?_) (fun h => r.open_ h)
  · rw [run]
    simp only [commit, Machine.setStrand, q.strands, w, Machine.setCounts, v, r.quiet.strands]
  · intro d hd reserved
    obtain rfl := List.mem_singleton.mp hd
    exact reserved.excludes fresh (self _)
  · rw [run]
    exact (q.store (bind (a := (x, 0)) pre argsOk).1).1
  · rw [run]
    exact r.quiet.trace.trans ((Trace.same (m := u) (n := w) rfl).trans q.trace)
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | later
    · refine ⟨r.fit.under, r.fit.home, r.fit.dests, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with old | new
      · exact r.fit.kids y old
      · exact ⟨_, List.mem_singleton.mp new⟩
    · exact r.ok.tail r.frames g later
  · show Fits _ _ st.mode
    rw [r.mode]
    trivial
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨childOk, ?_, rfl⟩
    show x ∈ ((f.children ++ [x]) ++ fs.flatMap Frame.children) ++ joined st.mode
    simp
  · rw [r.owned] at hi
    show i ∈ ((f.children ++ [x]) ++ fs.flatMap Frame.children) ++ joined st.mode
    simp only [List.mem_append] at hi ⊢
    rcases hi with h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr h)

theorem overlap {entries : List (P × List (String × Held))} {cells : List Cell} {pt : P}
    (r : Row N env m u st f fs (.overlap entries cells pt))
    (run : Yields n (applyControl env u st f fs (.overlap entries cells pt) accs eff)) : Left N f.origin m n st := by
  have inputs : Lineage.Inputs f.origin entries := fun e he d hd =>
    r.ops.args _ (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨d, hd, rfl⟩⟩)
  have base : ((siteStep u f.origin).counts f.origin).started = (m.counts f.origin).started := by
    simp [siteCounts, r.quiet.count]
  have roots : Roots (siteStep u f.origin).store := (r.quiet.store r.roots).1
  have site : Soft N f.origin [] u (siteStep u f.origin) := .counts _ _ _
  simp only [applyControl] at run
  split at run
  · cases batch : startMembers (siteStep u f.origin) st.id f.origin (u.counts f.origin).sites
      cells st.reach 0 entries with
    | mk v ids =>
      obtain ⟨alloc, listed, extra, strands, all, _⟩ := startBatch (N := N) roots inputs
        (fun y hy => r.anew entries.length y (by rw [← base]; exact hy)) batch
      rw [base] at listed all
      have eq : n = commit ((v.noteLaunch f.origin (u.counts f.origin).sites f.point).setStrand
          { st with mode := .joining ids cells pt }) eff := by
        have h : (startMembers (u.setCounts f.origin
          { u.counts f.origin with sites := (u.counts f.origin).sites + 1 }) st.id f.origin
          (u.counts f.origin).sites cells st.reach 0 entries) = (v, ids) := batch
        rw [h] at run
        exact run
      refine .goes { st with mode := .joining ids cells pt } extra [] ⟨?_, r.here, ?_⟩ rfl ?_ ?_
        (fun _ h => by cases h) ⟨r.ok.result, r.ok.redirects, r.ok.frames, ?_, ?_⟩ ?_ (fun i hi => .inl ?_)
        (fun h => r.open_ h)
      · rw [eq]
        show (v.strands.map _) = _
        rw [strands]
        show ((u.strands ++ extra).map _) = _
        rw [r.quiet.strands]
      · exact fun a ha reserved => reserved.excludes (all a ha).1 (self _)
      · rw [eq]
        exact alloc.roots
      · rw [eq]
        exact r.quiet.trace.trans (site.trace.trans alloc.trace)
      · show Queue st.origin [] st.pending
        rw [r.pending]
        exact none_owed
      · show Fits st.origin st.frames _
        rw [r.origin, r.frames]
        exact ⟨by simp, fun x hx => ((listed x).mp hx).child,
          fun cl hc => r.ops.places _ (List.mem_map.mpr ⟨cl, hc, rfl⟩)⟩
      · intro a ha
        obtain ⟨fresh, pt', new⟩ := all a ha
        obtain ⟨i, id⟩ := fresh.child
        have sub : f.origin <+: a.id := ⟨[i], id.symm⟩
        refine ⟨?_, List.mem_append_right _ ((listed _).mpr fresh), by rw [new]⟩
        rw [new]
        refine ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, ?_, ?_, none_owed, trivial⟩
        · intro d hd
          exact (List.mem_append.mp hd).elim (copies_local _ _ d) (r.safe.extend sub d)
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨self _, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
      · rw [r.owned] at hi
        refine List.mem_append_left _ ?_
        show i ∈ st.frames.flatMap Frame.children
        rw [r.frames]
        exact hi
  · cases batch : inOrderMembers (siteStep u f.origin) f.origin (u.counts f.origin).sites 0 entries with
    | mk v gs =>
      obtain ⟨alloc, strands, _, all⟩ := orderBatch (N := N) roots inputs batch
      have eq : n = commit (((v.emit st.id (frameEvents gs entries)).noteLaunch f.origin
          (u.counts f.origin).sites f.point).setStrand { st with frames := gs ++ { f with point := pt } :: fs }) eff := by
        have h : (inOrderMembers (u.setCounts f.origin
          { u.counts f.origin with sites := (u.counts f.origin).sites + 1 }) f.origin
          (u.counts f.origin).sites 0 entries) = (v, gs) := batch
        rw [h] at run
        exact run
      have q : Soft N f.origin [] v (v.emit st.id (frameEvents gs entries)) := by
        refine .quiet (.emit _ _ _ ?_)
        intro k hk
        obtain ⟨⟨g, _, args⟩, mem, h⟩ := List.mem_flatMap.mp hk
        obtain ⟨⟨act, _⟩, fresh⟩ := all g (List.of_mem_zip mem).1
        have passed : Args g.act.1 args := by
          obtain ⟨i, id⟩ := fresh.child
          rw [act]
          exact (inputs _ (List.of_mem_zip mem).2).extend ⟨[i], id.symm⟩
        exact bindKinds g.act args passed (.inr ⟨by rw [act]; exact fresh.child, by
          rw [act]
          exact r.anew entries.length g.origin (by rw [← base]; exact fresh)⟩) k h
      have made : Soft N f.origin [] (siteStep u f.origin) v := ⟨strands, alloc.trace, fun _ => alloc.roots⟩
      refine r.leave eq (((site.trans made).trans q).trans (.noteLaunch _ _ _ _)) rfl ⟨r.ok.result, r.ok.redirects, ?_, ?_, ?_⟩
        (fun i hi => ?_) (fun h => r.open_ h)
      · intro g hg
        rcases List.mem_append.mp hg with new | old
        · obtain ⟨⟨act, dests, kids⟩, fresh⟩ := all g new
          obtain ⟨i, id⟩ := fresh.child
          exact ⟨chain r.fit.under ⟨[i], id.symm⟩, by rw [act], by rw [dests]; exact fun _ h => (by cases h),
            by rw [kids]; exact fun _ h => (by cases h)⟩
        · exact r.moved pt g old
      · show Queue _ [] st.pending
        rw [r.pending]
        exact none_owed
      · show Fits _ _ st.mode
        rw [r.mode]
        trivial
      · refine List.mem_append_left _ ?_
        show i ∈ (gs ++ { f with point := pt } :: fs).flatMap Frame.children
        rw [List.flatMap_append]
        exact List.mem_append_right _ hi

theorem host {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {pt : P}
    (r : Row N env m u st f fs (.host fn args waits dest writes pt))
    (run : Yields n (applyControl env u st f fs (.host fn args waits dest writes pt) accs eff)) :
    Left N f.origin m n st := by
  let k := (u.counts f.origin).hostCalls
  have counted : Soft N f.origin [] u (u.setCounts f.origin { u.counts f.origin with hostCalls := k + 1 }) :=
    .counts _ _ _
  cases waits with
  | true =>
    simp only [applyControl, ↓reduceIte] at run
    split at run
    · cases run
    · exact r.parks run (counted.trans (.quiet (.emit _ st.id [.hostCall fn args k] (by simp [Kind]))))
        ⟨by simp, r.ops.places _ List.mem_cons_self,
          fun p hp => r.ops.places _ (List.mem_cons_of_mem _ hp), fun _ h => (by cases h)⟩
  | false =>
    simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at run
    split at run
    · cases run
    · rename_i b hw
      split at run
      · rename_i w hd
        have values : env.inputs.hostValues f.origin k writes = true := by
          simpa [Control.receivesValue, k, r.quiet.count] using r.ops.value
        have argsWritten := Quiet.hostWrites (N := N) (st := st)
          (fun p hp => r.target p (List.mem_cons_of_mem _ hp)) values hw
        have out := Quiet.write (N := N) (ids := []) (.inl (r.target dest List.mem_cons_self)) (outcomeValue values) hd
        exact r.next run ((counted.trans (.quiet (.emit _ _ _ (by simp [Kind])))).trans
          ((Soft.quiet argsWritten).trans (.quiet out))) r.noPending
      · cases run

/-- `Machine.stamped` for the result of a step that is made. -/
theorem _root_.Kernel.Lineage.Yields.stamped {store : Store} {evs : List RowEvent} {w : WindowStamp}
    {rest : List (Frame P)} {ctl' : Control P} {b : Option WindowBoundary}
    (h : Yields n (applyControl env ((({ m with store } : Machine P).emit s (w.kinds evs)).noteClaims
      (RowEvent.accesses evs)) (windowStrand st rest ctl' b) f fs ctl accs eff)) :
    ∃ (w : WindowStamp) (windows : List (ActId × List WindowExtent)),
      Yields n (applyControl env ((({ m with store } : Machine P).emit s (w.kinds evs)).noteClaims
        (RowEvent.accesses evs)) { st with windows } f fs ctl accs eff) :=
  ⟨w, (windowStrand st rest ctl' b).windows, h⟩

theorem control (r : Row N env m u st f fs ctl) (run : Yields n (applyControl env u st f fs ctl accs eff)) :
    Left N f.origin m n st := by
  cases ctl with
  | goto pt => exact r.next run .refl r.noPending
  | call => exact r.call run
  | tail => exact r.tail run
  | ret => exact r.ret run
  | start => exact r.start run
  | overlap => exact r.overlap run
  | join pt =>
    exact r.waits (xs := []) run .refl ⟨by simp, r.fit.kids, fun _ h => (by cases h)⟩ (fun _ h => by cases h)
      (fun _ h => .inr h)
  | joinOne dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i x found
      have child := List.mem_of_find?_eq_some found
      refine r.waits run .refl ⟨by simp, fun y hy => ?_, fun _ h => (by cases h)⟩
        (fun _ h => (List.mem_filter.mp h).1) (fun y hy => ?_)
      · rw [List.mem_singleton.mp hy]
        exact r.fit.kids x child
      · by_cases eq : y = x
        · exact .inr (List.mem_singleton.mpr eq)
        · exact .inl (List.mem_filter.mpr ⟨hy, by simpa using eq⟩)
    · cases run
  | create kind walk value dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w create
      exact r.next run ((Soft.quiet (.createObj (r.target dest List.mem_cons_self) create)).trans (.counts _ _ _))
        r.noPending
    · cases run
  | share obj dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w share
      exact r.next run (.quiet (.shareObj (r.target dest List.mem_cons_self) share)) r.noPending
    · cases run
  | close handle dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w ps close
      obtain ⟨q, safe⟩ := Quiet.closeObj (N := N) (stack := []) (r.target handle List.mem_cons_self)
        (r.target dest (List.mem_cons_of_mem _ List.mem_cons_self)) close
      exact r.next run (.quiet q) (owes_append safe r.noPending)
    · cases run
  | scopeExit ends rel pt =>
    simp only [applyControl] at run
    split at run
    · refine r.next run ?_ (owes_append r.noPending ?_)
      · split
        · exact .refl
        · refine .quiet (.emit _ _ _ ?_)
          intro k hk
          obtain rfl := List.mem_singleton.mp hk
          intro root mem
          obtain ⟨name, _, eq⟩ := List.mem_map.mp mem
          exact ⟨f.act, name, eq.symm, .inl r.fit.home⟩
      · intro p hp
        obtain ⟨⟨q, walk⟩, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨⟨a, w⟩, ha, eq⟩ := List.mem_map.mp hq
        cases eq
        exact r.target a (List.mem_map.mpr ⟨_, ha, rfl⟩)
    · cases run
  | atomicBegin obj h pt =>
    simp only [applyControl] at run
    split at run
    · cases run
    · split at run
      · rename_i w begin
        exact r.holds run (.quiet (.beginAll begin)) ⟨by simp [r.frames], by simp⟩
      · cases run
  | atomicEnd pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w ps complete
      obtain ⟨q, safe⟩ := Quiet.complete (N := N) (stack := []) (o := f.origin) complete
      exact r.next run (.quiet q) (owes_append safe r.noPending)
    · cases run
  | host => exact r.host run
  | input dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w write
      let k := u.counts f.origin
      have value : (env.inputs.inputValue f.origin k.inputs).targets = none := by
        simpa [Control.receivesValue, k, r.quiet.count] using r.ops.value
      exact r.next run ((Soft.quiet (.write (.inl (r.target dest List.mem_cons_self)) value write)).trans
        (.counts _ _ _)) r.noPending
    · cases run
  | endExecution fn args status dest =>
    simp only [applyControl] at run
    split at run
    · cases run
    · simp only [Yields] at run
      subst run
      have first : Soft N f.origin [] u ({ u with ended := some [status] } : Machine P) := ⟨rfl, .same rfl, id⟩
      have all := (Soft.quiet r.quiet).trans ((first.trans (.quiet (.emit _ st.id
        [.hostCall fn args (u.counts f.origin).hostCalls, .ended] (by simp [Kind])))).trans
          (.counts _ f.origin { u.counts f.origin with hostCalls := (u.counts f.origin).hostCalls + 1 }))
      exact .ends all.strands (all.roots r.roots) all.trace

end Row

/-! ## The other steps -/

section
variable [Code C P] {c : C} {env : Env} {last : Machine P} {ps : List Pending}

/-- A step the strand owes. -/
theorem owed (here : Present m st.id) (roots : Roots m.store) (active : st.completed = false)
    (ok : Above st) {p : Pending} (pending : st.pending = p :: ps)
    (run : Yields n (pendingStep m { st with pending := ps } p)) : Left N st.origin m n st := by
  have owes := ok.pending
  rw [pending] at owes
  have head := owes _ List.mem_cons_self
  have tail : Queue st.origin [] ps := fun x hx => owes x (List.mem_cons_of_mem _ hx)
  have keep : ∀ {u : Machine P} {qs : List Pending} {eff : List Effect},
      n = commit (u.setStrand { st with pending := qs }) eff → Soft N st.origin [] m u →
      Queue st.origin [] qs → Left N st.origin m n st := by
    intro u qs eff eq soft safe
    exact settle (ids := []) here roots eq soft (fun _ h => by cases h) rfl
      ⟨ok.result, ok.redirects, ok.frames, safe, ok.mode⟩ (fun _ h => .inl h)
      (fun h => by rw [show st.completed = true from h] at active; cases active)
  cases p with
  | release place walk =>
    simp only [pendingStep] at run
    split at run
    · rename_i u qs release
      obtain ⟨q, safe⟩ := Quiet.releasePlace (N := N) (stack := []) (o := st.origin) head release
      exact keep run (.quiet q) (owes_append safe tail)
    · cases run
  | endOfLife obj dest =>
    simp only [pendingStep] at run
    split at run
    · rename_i u qs life
      obtain ⟨q, safe⟩ := Quiet.life (N := N) (stack := []) (o := st.origin) head life
      exact keep run (.quiet q) (owes_append safe tail)
    · cases run
  | drop act =>
    simp only [pendingStep] at run
    split at run
    · cases run
    · refine settle (ids := []) here roots run (.leaves _ _ _ head.1) (fun _ h => by cases h) rfl
        ⟨ok.result, ok.redirects, ok.frames, tail, ok.mode⟩ (fun _ h => .inl h) (fun h => ?_)
      have h : (st.completed || (st.frames.isEmpty && ps.isEmpty)) = true := h
      rw [active, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at h
      have fits := ok.mode
      show kidsOf st.frames st.mode = []
      cases hm : st.mode with
      | joining ids cells next =>
        rw [hm] at fits
        exact absurd h.1 fits.1
      | _ => rw [h.1]; rfl

/-- A step at which a strand that waited runs again. -/
theorem resumes (here : Present m st.id) (roots : Roots m.store) (active : st.completed = false)
    (ok : Above st) (frames : st.frames = f :: fs) (pending : st.pending = []) {hs : List ObjId} {ro : Bool}
    {next : P} {eff : List Effect}
    (eq : n = commit (u.setStrand (Strand.goto { st with mode := .run, holding := hs, readOnly := ro } next)) eff)
    (soft : Soft N st.origin ids m u) (edges : ∀ x ∈ ids, FinishedChild st.origin st m x)
    (gone : ∀ i ∈ joined st.mode, ∀ z, m.strand? i = some z → z.completed = true) : Left N st.origin m n st := by
  rw [goto_eq (f := f) (fs := fs) (by exact frames)] at eq
  refine settle here roots eq soft edges rfl ⟨ok.result, ok.redirects, ?_, ?_, trivial⟩ (fun i hi => ?_)
    (fun h => by rw [show st.completed = true from h] at active; cases active)
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | later
    · have fit := ok.head frames
      exact ⟨fit.under, fit.home, fit.dests, fit.kids⟩
    · exact ok.tail frames g later
  · show Queue _ [] st.pending
    rw [pending]
    exact none_owed
  · rcases List.mem_append.mp hi with mine | waits
    · refine .inl (List.mem_append_left _ ?_)
      rw [frames] at mine
      exact mine
    · exact .inr (gone i waits)

theorem waiting_frames {md : Mode P} (ok : Above st) (mode : st.mode = md) (waits : Fits st.origin st.frames md → st.frames ≠ []) :
    ∃ f fs, st.frames = f :: fs := by
  have fits := ok.mode
  rw [mode] at fits
  cases h : st.frames with
  | nil => exact absurd h (waits fits)
  | cons f fs => exact ⟨f, fs, rfl⟩

theorem joining (here : Present m st.id) (old : Places m) (active : st.completed = false)
    (ok : Above st) (pending : st.pending = []) {cells : List Cell} {next : P}
    (mode : st.mode = .joining ids cells next) (none_ : waitingAtJoin m ids = none)
    (there : ∀ i ∈ ids, Present m i) {a b : Machine P}
    (reduced : reduceCells (m.emit st.id (ids.map EvKind.join)) st.id st.reach
      (ids.map fun j => (j, 0)) 0 cells = .ok a)
    (results : joinResults a st.id st.reach ids = .ok b)
    (eq : let acts := ids.map fun j => ((j, 0) : ActId)
          let w := b.emit st.id (acts.flatMap (activationEnd b))
          n = commit ((w.dropActivations acts).setStrand (Strand.goto { st with mode := .run } next)) []) :
    Left N st.origin m n st := by
  obtain ⟨f, fs, frames⟩ := waiting_frames ok mode fun h => h.1
  have fits := ok.mode
  rw [mode] at fits
  obtain ⟨_, edges, targets⟩ := fits
  have made := Lineage.join (N := N) old.roots ok.safe targets
    (fun j _ t ht => by rw [← foundId ht]; exact (old.strands j t ht).result) reduced results
  refine resumes here old.roots active ok frames pending (hs := st.holding) (ro := st.readOnly) eq
    ⟨made.2.2.1, made.2.1, fun _ => made.1⟩ (fun i hi => ⟨by rw [mode]; exact hi, pending, edges i hi, by
      obtain ⟨z, hz⟩ := there i hi
      exact ⟨z, hz, StrandOrigins.waited none_ hi hz⟩⟩) (fun i hi z hz => ?_)
  rw [mode] at hi
  exact StrandOrigins.waited none_ hi hz

theorem atomic (rows : RowsStayLocalIn c env last) {x : Strand P} (get : m.strand? x.id = some x)
    (same : x.id = st.id ∧ x.mode = st.mode ∧ x.frames = st.frames ∧ x.reach = st.reach)
    (path : PassesThrough c env last m) (old : Places m) (active : st.completed = false) (ok : Above st)
    (pending : st.pending = []) {o : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : st.mode = .atomic o h seen next) (run : Yields n (atomicStep m st o h seen next)) :
    Left N st.origin m n st := by
  have here : Present m st.id := ⟨x, by rw [← same.1]; exact get⟩
  obtain ⟨f, fs, frames⟩ := waiting_frames ok mode fun h => h.1
  have fits := ok.mode
  rw [mode] at fits
  have bound := fits.2
  have again : ∀ {u : Machine P} {seen' : List (Held × Nat)} {eff : List Effect},
      n = commit (u.setStrand { st with mode := .atomic o h seen' next }) eff → Soft N st.origin [] m u →
      seen'.length ≤ h.words.length → Left N st.origin m n st := by
    intro u seen' eff eq soft le
    refine settle (ids := []) here old.roots eq soft (fun _ h => by cases h) rfl
      ⟨ok.result, ok.redirects, ok.frames, ok.pending, fits.1, le⟩ (fun i hi => .inl ?_)
      (fun h => by rw [show st.completed = true from h] at active; cases active)
    rw [mode] at hi
    exact hi
  unfold atomicStep at run
  dsimp only at run
  split at run
  · rename_i p someSeen
    have lt := (List.getElem?_eq_some_iff.mp someSeen).1
    split at run
    · rename_i w root _ _
      refine again run (.quiet (.emit m st.id [.access {kind := .read, place := p}] ?_)) (by simp; omega)
      simp [Kind, Allowed, Local, root]
    · cases run
  · rename_i noneSeen
    split at run
    · cases run
    · split at run
      · cases run
      · rename_i reads test
        have len : seen.length = h.words.length :=
          Nat.le_antisymm bound (List.getElem?_eq_none_iff.mp noneSeen)
        have selected := (rows.2.2.2 m x f fs o h seen next true reads path
          (List.mem_of_find?_eq_some get) (same.2.1.trans mode) (same.2.2.1.trans frames) len test).2
        have origin : st.origin = f.origin := by rw [Strand.origin, frames]
        refine resumes (ids := []) here old.roots active ok frames pending run
          (.quiet (.emit m st.id (h.effects o ++ reads.map EvKind.access) ?_)) (fun _ h => by cases h)
          (fun i hi => by rw [mode] at hi; cases hi)
        intro k hk
        rcases List.mem_append.mp hk with taken | tail
        · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of taken
          trivial
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp tail
          left
          have safe := ok.safe
          rw [origin, ← (ok.head frames).home] at safe ⊢
          refine old.roots.localTo safe ?_
          rw [← same.2.2.2]
          exact selected r hr
      · split at run
        · exact again run .refl (Nat.zero_le _)
        · cases run

/-- A step of a strand. -/
theorem strandStep (rows : RowsStayLocalIn c env last) (old : Places m) {x : Strand P}
    (reach : Reaches c env (Machine.start c) m) (get : m.strand? s = some x)
    (step : stepBy c env m s = some n) (after : Reaches c env n last)
    (anew : ∀ len y, Fresh (m.originOf s) (m.counts (m.originOf s)).started len y → N y) :
    Left N (m.originOf s) m n { x with steps := x.steps + 1 } := by
  have id := foundId get
  subst id
  let st := { x with steps := x.steps + 1 }
  have here : Present m st.id := ⟨x, get⟩
  have ok : Above st := by
    have ok := old.strands _ _ get
    exact ⟨ok.result, ok.redirects, ok.frames, ok.pending, ok.mode⟩
  have run := scheduled step
  unfold stepStrand at run
  rw [get] at run
  have origin : m.originOf x.id = st.origin := by
    unfold Machine.originOf
    rw [get]
    rfl
  rw [origin]
  split at run
  · cases run
  dsimp only at run
  split at run
  · cases run
  rename_i open_
  have active : st.completed = false := by simpa using open_
  split at run
  · cases run
  split at run
  · rename_i p ps pending
    exact owed here old.roots active ok pending run
  rename_i pending
  split at run
  · rename_i mode
    unfold rowStep at run
    split at run
    · cases run
    rename_i f fs frames
    split at run
    · cases run
    rename_i store evs ctl row
    obtain ⟨stamp, windows, run⟩ := Yields.stamped run
    have src := rows.1 m x f fs store evs ctl ⟨reach, n, step, after⟩ (List.mem_of_find?_eq_some get)
      mode pending frames row
    have fit := ok.head frames
    have org : st.origin = f.origin := by rw [Strand.origin, frames]
    have safe : Redirects f.origin x.reach.redirect := by rw [← org]; exact ok.safe
    obtain ⟨ops, q⟩ := rowQuiet (N := N) stamp old.roots fit.home safe row src
    rw [org]
    have left := Row.control (st := { st with windows }) ⟨here, old.roots, q,
      ⟨ok.result, ok.redirects, ok.frames, ok.pending, ok.mode⟩, frames, pending, mode, active, ops,
      fun len y h => anew len y (by rw [origin, org]; exact h)⟩ run
    -- The window changes are no part of what a step leaves.
    cases left with
    | goes t extra ids upd id roots trace edges fit new kids done =>
      exact .goes t extra ids upd id roots trace edges fit new kids done
    | ends strands roots trace => exact .ends strands roots trace
  · rename_i ids cells next mode
    split at run
    · cases run
    rename_i none_
    split at run
    · rename_i a reduce
      split at run
      · rename_i b results
        exact joining here old active ok pending mode none_ (fun i hi =>
          (StrandOrigins.everyone reach x.id x get).kids i (List.mem_append_right _
            (by rw [show x.mode = _ from mode]; exact hi))) reduce results run
      · cases run
    · cases run
  · rename_i k dest writes next produced mode
    have fits := ok.mode
    rw [show st.mode = _ from mode] at fits
    split at run
    · cases run
    rename_i v
    split at run
    · rename_i a write
      obtain ⟨f, fs, frames⟩ := waiting_frames ok mode fun h => h.1
      exact resumes (ids := []) here old.roots active ok frames pending (hs := st.holding) (ro := st.readOnly) run
        ((Soft.quiet (.emit m st.id [.hostResume k] (by simp [Kind]))).trans
          (.quiet (.write (.inl (fits.2.1.redirect ok.safe)) (fits.2.2.2 v rfl) write)))
        (fun _ h => by cases h) (fun i hi => by rw [show st.mode = _ from mode] at hi; cases hi)
    · cases run
  · rename_i o h seen next mode
    exact atomic rows get ⟨rfl, rfl, rfl, rfl⟩ ⟨reach, .step _ _ _ (.strand x.id) step after⟩ old active ok
      pending mode run

/-- The host's production of a waiting strand's outcome. -/
theorem produced (rows : RowsStayLocalIn c env last) (old : Places m) {x : Strand P}
    (reach : Reaches c env (Machine.start c) m) (get : m.strand? s = some x)
    (step : stepAt c env m (.host s) = some n) (after : Reaches c env n last) :
    x.completed = false ∧ Left N (m.originOf s) m n x := by
  have run := step
  simp only [stepAt] at run
  split at run <;> try contradiction
  unfold produceStep at run
  rw [get] at run
  dsimp only at run
  split at run <;> try contradiction
  rename_i k dest writes pt mode
  split at run <;> try contradiction
  rename_i allowed
  have live : x.completed = false := by
    simp only [Bool.and_eq_true] at allowed
    simpa using allowed.1
  refine ⟨live, ?_⟩
  have id := foundId get
  subst id
  have values := rows.2.1 m n x k dest writes pt reach step after get mode
  have ok := old.strands _ _ get
  have fits := ok.mode
  rw [mode] at fits
  have origin : m.originOf x.id = x.origin := by
    unfold Machine.originOf
    rw [get]
  rw [origin]
  split at run <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hw : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    have wrote := Quiet.hostWrites (N := N) (st := x) (fun p hp => (fits.2.2.1 p hp).redirect ok.safe) values hw
    have q : Quiet N x.origin [] m u := .trans (.emit _ _ _ (by simp [Kind])) wrote
    refine settle (ids := []) ⟨x, get⟩ old.roots (Option.some.inj run).symm (.quiet q.mark) (fun _ h => by cases h) rfl
      ⟨ok.result, ok.redirects, ok.frames, ok.pending, fits.1, fits.2.1, fits.2.2.1, ?_⟩ (fun i hi => .inl ?_)
      (fun h => by rw [show x.completed = true from h] at live; cases live)
    · intro z hz
      cases hz
      exact outcomeValue values
    · rw [mode] at hi
      exact hi

/-- The events of a step of a strand that runs in origin `o` name what is
near `o` (`Lineage.Kind`), or put a reference in a binding of an origin above
that an access of the step writes (`Lineage.Handed`), beside the children `ids` of `o` it joins, which
have completed. A child it starts or whose binding takes a reference is no
strand before the step. -/
def Named (m n : Machine P) (s : StrandId) : Prop :=
  ∃ ids, Trace (fun x => ¬ Present m x) (m.originOf s) ids m n ∧
    ∀ x ∈ ids, ∃ t, m.strand? s = some t ∧ FinishedChild (m.originOf s) t m x

/-- One step keeps both facts, and its events name what is near its origin. -/
theorem one (rows : RowsStayLocalIn c env last) {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (old : Places m) (tended : Tended m) (step : stepAt c env m src = some n) (after : Reaches c env n last) :
    (Places n ∧ Tended n) ∧ Named m n src.concerns := by
  cases src with
  | strand s =>
    obtain ⟨_, _, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨x, get, active⟩, _⟩ := stepStrand_next_shape raw
    have left := strandStep (N := fun y => ¬ Present m y) rows old reach get step after fun len y fresh there => by
      obtain ⟨z, hz⟩ := there
      exact ((FrameStep.inv_reaches reach (FrameStep.inv_start c)).ids z (List.mem_of_find?_eq_some hz)).excludes
        fresh (by rw [foundId hz]; exact self _)
    obtain ⟨ids, made, edges⟩ := left.trace
    exact ⟨left.places old get (show x.id = s from foundId get) rfl active tended, ids, made,
      fun y hy => ⟨x, get, edges y hy⟩⟩
  | host s =>
    cases get : m.strand? s with
    | none =>
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold produceStep at step
      rw [get] at step
      cases step
    | some x =>
      obtain ⟨active, left⟩ := produced (N := fun y => ¬ Present m y) rows old reach get step after
      obtain ⟨ids, made, edges⟩ := left.trace
      exact ⟨left.places old get (show x.id = s from foundId get) rfl active tended, ids, made,
        fun y hy => ⟨x, get, edges y hy⟩⟩
  | terminate =>
    have run := step
    simp only [stepAt] at run
    split at run <;> try contradiction
    obtain ⟨status, trace, _⟩ :=
      StepCounts.terminated (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record run
    have same : n.store = m.store ∧ n.strands = m.strands := by
      unfold terminateStep at run
      split at run <;> try contradiction
      split at run <;> try contradiction
      cases run
      exact ⟨rfl, rfl⟩
    refine ⟨unmoved same.2 (by rw [same.1]; exact old.roots) old tended, [], ⟨_, trace, fun e he => ?_⟩,
      fun _ h => (by cases h)⟩
    cases List.mem_singleton.mp he
    exact .inl trivial

/-- So its accesses are near its origin. -/
theorem Named.near {src : StepSource} (named : Named m n src.concerns)
    (step : stepAt c env m src = some n) : ∀ e ∈ stepEvents m n, StrandOrder.Near e := by
  intro e he acc kind
  obtain ⟨ids, made, edges⟩ := named
  have reached := made.kind he fun _ _ _ h => by rw [kind] at h; cases h
  rw [kind] at reached
  rcases StepEvents.source step he with ⟨_, origin, _⟩ | ⟨_, v, other⟩
  · rw [origin]
    rcases reached with here | ⟨x, hx, below⟩
    · exact ⟨0, here.extend ⟨[0], rfl⟩⟩
    · obtain ⟨_, _, _, _, ⟨q, rfl⟩, _⟩ := edges x hx
      exact ⟨q, below⟩
  · rw [kind] at other
    cases other

theorem atStart (c : C) : Places (Machine.start c : Machine P) ∧ Tended (Machine.start c : Machine P) := by
  have only : ∀ x (st : Strand P), (Machine.start c : Machine P).strand? x = some st →
      x = [] ∧ st = { id := [], frames :=
        [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] } := by
    intro x st h
    have mem := List.mem_of_find?_eq_some h
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨(foundId h).symm, rfl⟩
  refine ⟨⟨?_, fun x st h => ?_⟩, ⟨fun x st h _ ne => absurd (only x st h).1 ne, fun x st h done => ?_⟩⟩
  · intro d hd q hq
    obtain ⟨x, e, _, admits⟩ := Machine.start_selects (r := d.1) (h := d.2) hd hq
    refine ⟨_, x, e, fun a n root => ?_⟩
    rw [(EntryStart.admits_binding admits root).1]
    exact List.nil_prefix
  · obtain ⟨_, rfl⟩ := only x st h
    refine ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, fun _ h => (by cases h), ?_, none_owed, trivial⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨self _, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · obtain ⟨_, rfl⟩ := only x st h
    cases done

/-- Every machine on the way to one whose rows stay local keeps both facts,
and the accesses made so far are near their origins. -/
theorem along (rows : RowsStayLocalIn c env last) (reach : Reaches c env (Machine.start c) m) :
    Reaches c env m last → (Places m ∧ Tended m) ∧ ∀ e ∈ m.trace.toList, StrandOrder.Near e := by
  refine reaches_invariant (c := c) (env := env)
    (fun m : Machine P => Reaches c env m last → (Places m ∧ Tended m) ∧ ∀ e ∈ m.trace.toList, StrandOrder.Near e)
    ?_ ?_ reach
  · exact fun _ => ⟨atStart c, fun _ he acc kind => absurd kind (Machine.start_event_access he acc)⟩
  · intro a b src before ih step rest
    obtain ⟨⟨places, tended⟩, old⟩ := ih (.step _ _ _ _ step rest)
    obtain ⟨facts, named⟩ := one rows before places tended step rest
    have near := named.near step
    refine ⟨facts, fun e he => ?_⟩
    rcases StrandOrder.mem_old_or_new (prefix_of_reaches before (.step _ _ _ _ step (.refl _))) he with h | h
    · exact old e h
    · exact near e h

/-- Each access an execution made is at no binding but one of an activation
above its origin or of a child of it. -/
theorem nearby (rows : RowsStayLocalIn c env m) (reach : Reaches c env (Machine.start c) m) :
    ∀ e ∈ m.trace.toList, StrandOrder.Near e :=
  (along rows reach (.refl _)).2

/-- What the events of a step of an execution name is near the origin its
strand runs in. -/
theorem named {src : StepSource} (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (rows : RowsStayLocalIn c env n) : Named m n src.concerns := by
  have facts := (along rows reach (.step _ _ _ _ step (.refl _))).1
  exact (one rows reach facts.1 facts.2 step (.refl _)).2

/-! ## Below a completed strand -/

/-- Every strand below a completed one has completed. -/
theorem completedBelow (rows : RowsStayLocalIn c env m) (reach : Reaches c env (Machine.start c) m)
    {x y : StrandId} {a : Strand P} (hx : m.strand? x = some a) (done : a.completed = true) :
    ∀ b, m.strand? y = some b → x <+: y → b.completed = true := by
  have tended := (along rows reach (.refl _)).1.2
  have all := StrandOrigins.everyone reach
  suffices ∀ (k : Nat) (y : StrandId), y.length < k → ∀ b, m.strand? y = some b → x <+: y →
      b.completed = true from this _ y (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro y short b hy pre
    refine Classical.byContradiction fun open_ => ?_
    have open_ : b.completed = false := by simpa using open_
    have other : x ≠ y := by
      rintro rfl
      cases Option.some.inj (hx.symm.trans hy)
      rw [done] at open_
      cases open_
    have ne : y ≠ [] := by
      rintro rfl
      exact other (equal pre (Nat.zero_le _))
    obtain ⟨p, t, hp, kid⟩ := tended.held y b hy open_ ne
    have busy : t.completed = false := by
      cases h : t.completed with
      | false => rfl
      | true =>
        rw [tended.done p t hp h] at kid
        cases kid
    -- The strand that has still to join `y` runs above it.
    have fit := (along rows reach (.refl _)).1.1.strands p t hp
    obtain ⟨o, i, eq, own⟩ : ∃ o i, y = o ++ [i] ∧ Owner m p o := by
      rcases List.mem_append.mp kid with mem | mem
      · obtain ⟨f, hf, hy'⟩ := List.mem_flatMap.mp mem
        obtain ⟨i, eq⟩ := (fit.frames f hf).kids y hy'
        refine ⟨f.origin, i, eq, ?_⟩
        exact (all p t hp).ran f hf
      · have fits := fit.mode
        cases hm : t.mode with
        | joining ids cells next =>
          rw [hm] at fits mem
          obtain ⟨i, eq⟩ := fits.2.1 y mem
          refine ⟨t.origin, i, eq, ?_⟩
          have own := (StrandOrigins.everyone reach p t hp).origin
            (FrameStep.inv_reaches reach (FrameStep.inv_start c)) hp
          have same : m.originOf p = t.origin := by unfold Machine.originOf; rw [hp]
          rw [← same]
          exact own
        | _ =>
          rw [hm] at mem
          cases mem
    have above : x <+: o := by
      rw [eq] at pre
      rcases lastChild pre with h | h
      · exact h
      · exact absurd (h.trans eq.symm) other
    have up := own.longest x ⟨a, hx⟩ above
    have less : p.length < y.length := by
      have := lengthLe own.under
      rw [eq]
      simp
      omega
    rw [ih p (by omega) t hp up] at busy
    cases busy

end

end PlacesAbove
end Kernel
