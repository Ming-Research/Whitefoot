module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.ConcurrencyProof.MemberLineage.History
public import Whitefoot.OwnProofs.Strands

/-! # Accesses of the strands below a launch's children (#1128, #830)

After a launch, a strand below one of the children accesses a place its own
code names through its redirects, a root of its child's branch, or the root
of an object whose life it ended, of which the caller says what it knows
(`R`): until the launch's join, that the root is under no target of the
launch. A row's places and a control's operands name no copy, and the
strand's records keep the destinations, cells and releases they saved in that
form. The identities a step adds are children of its running origin.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace JoinWrites

variable {C P : Type}

/-- A place a strand reaching `r` names directly through its redirects,
without naming a copy. -/
def Named (r : StrandReach) (dest : Place) : Prop :=
  ∃ q : Place, q.outsideCopies = true ∧ dest = q.redirectBy r.redirect

theorem Named.move {r r' : StrandReach} {p : Place} (h : Named r p) (e : r.redirect = r'.redirect) :
    Named r' p := by
  obtain ⟨q, plain, rfl⟩ := h
  exact ⟨q, plain, by rw [e]⟩

/-- A place whose root is the root of no target the launch's join may combine. -/
def Apart [Code C P] (c : C) (env : Env) (b : MemberSite P) (p : Place) : Prop :=
  ∀ x : CellPart, b.Uses c env x → p.root ≠ (b.starter.reached x.cell).root

/-- The whole root of an object that is apart from the targets and is not
the state of an object the starter's statement holds: what an end of life
releases. -/
def Released [Code C P] (c : C) (env : Env) (b : MemberSite P) (p : Place) : Prop :=
  Apart c env b p ∧ ∃ (kind : ObjKind) (o : ObjId), p = ⟨kind.root o, []⟩ ∧
    (kind = .shared → o ∉ b.starter.reach.holding)

/-- What a strand below child `z`, reaching `r`, may access, where it ends the
lives of objects whose roots `R` admits. -/
def FitsWith (direct : Prop) (R : Place → Prop) (z : StrandId) (r : StrandReach) (p : Place) : Prop :=
  Named r p ∨ (OwnRoot z p.root ∧ (p.outsideCopies = true ∨ direct)) ∨ R p

abbrev Fits := FitsWith False

/-- Only a join can read a child copy directly. A pending release,
even on a joining strand, still needs the original name. -/
abbrev StepFits (R : Place → Prop) (z : StrandId) (t : Strand P) :=
  FitsWith (t.pending = [] ∧ ∃ ids cells next, t.mode = .joining ids cells next) R z t.reach

theorem Fits.step {R : Place → Prop} {z : StrandId} {t : Strand P} {p : Place}
    (h : Fits R z t.reach p) : StepFits R z t p :=
  h.imp_right fun rest => rest.imp_left fun own => ⟨own.1, .inl (own.2.resolve_right id)⟩

theorem Fits.move {R : Place → Prop} {z : StrandId} {r r' : StrandReach} {p : Place}
    (h : Fits R z r p) (e : r.redirect = r'.redirect) : Fits R z r' p :=
  Or.imp (fun n => n.move e) id h

/-- An event that accesses only places where `W` holds. -/
def Checks (W : Place → Prop) : EvKind → Prop
  | .access a => W a.place
  | _ => True

theorem Checks.mono {W W' : Place → Prop} (h : ∀ p, W p → W' p) {k : EvKind}
    (c : Checks W k) : Checks W' k := by
  cases k <;> first | exact h _ c | trivial

/-- The trace grows by events that access only places where `W` holds. -/
def Log (W : Place → Prop) (l r : Array Event) : Prop :=
  ∃ more, r.toList = l.toList ++ more ∧ ∀ e ∈ more, Checks W e.kind

namespace Log

variable {W : Place → Prop} {l r t : Array Event} {v : Machine P}

theorem refl : Log W l l := ⟨[], (List.append_nil _).symm, by simp⟩

theorem step {R : Place → Prop} {z : StrandId} {x : Strand P}
    (h : Log (Fits R z x.reach) l r) : Log (StepFits R z x) l r := by
  obtain ⟨es, eq, ok⟩ := h
  exact ⟨es, eq, fun e he => Checks.mono (fun _ a => Fits.step a) (ok e he)⟩

theorem trans (h : Log W l r) (g : Log W r t) : Log W l t := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := g
  exact ⟨a ++ b, by rw [hb, ha, List.append_assoc],
    fun e he => (List.mem_append.mp he).elim (ea e) (eb e)⟩

theorem emit {m : Machine P} (base : m.trace = l) (s : StrandId) (ks : List EvKind)
    (ok : ∀ k ∈ ks, Checks W k) : Log W l (m.emit s ks).trace := by
  subst base
  unfold Machine.emit
  split
  · refine ⟨ks.map (fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)),
      by simp, ?_⟩
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact ok k hk
  · exact Log.refl

theorem setStrand (h : Log W l v.trace) (x : Strand P) : Log W l (v.setStrand x).trace := h

theorem setCounts (h : Log W l v.trace) (o : StrandId) (k : Counts) :
    Log W l (v.setCounts o k).trace := h

theorem drop (h : Log W l v.trace) (a : ActId) : Log W l (v.dropActivation a).trace := h

theorem drops (h : Log W l v.trace) (as : List ActId) : Log W l (v.dropActivations as).trace := h

theorem claims (h : Log W l v.trace) (as : List Access) : Log W l (v.noteClaims as).trace := by
  rw [PlaceFrame.trace_note]
  exact h

theorem events {u v : Machine P} (log : Log W u.trace v.trace) {e : Event}
    (he : e ∈ stepEvents u v) : Checks W e.kind := by
  obtain ⟨more, eq, ok⟩ := log
  apply ok
  unfold stepEvents at he
  rw [eq, show u.trace.size = u.trace.toList.length by simp, List.drop_left] at he
  exact he

end Log

theorem dropsStrands (v : Machine P) (as : List ActId) : (v.dropActivations as).strands = v.strands :=
  rfl

/-! ## Events and the operations that emit them -/

section
variable {W : Place → Prop}

theorem quiet {ks : List EvKind} (h : ∀ a, EvKind.access a ∉ ks) : ∀ k ∈ ks, Checks W k := by
  intro k hk
  cases k <;> first | trivial | exact (h _ hk).elim

theorem bindQuiet (act : ActId) (args : List (String × Held)) :
    ∀ a, EvKind.access a ∉ bindEvents act args := by
  intro a h
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp h
  cases v <;> simp [Held.targets] at he

theorem flatQuiet {α : Type} {xs : List α} {F : α → List EvKind}
    (h : ∀ x, ∀ a, EvKind.access a ∉ F x) : ∀ a, EvKind.access a ∉ xs.flatMap F := by
  intro a ha
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp ha
  exact h x a hx

theorem endQuiet (m : Machine P) (act : ActId) : ∀ a, EvKind.access a ∉ activationEnd m act := by
  intro a h
  obtain ⟨_, e⟩ := activationEnd_scope h
  cases e

theorem readsChecks {ks : List EvKind}
    (h : ∀ k ∈ ks, ∃ p, W p ∧ k = .access { kind := .read, place := p }) :
    ∀ k ∈ ks, Checks W k := by
  intro k hk
  obtain ⟨p, fits, rfl⟩ := h k hk
  exact fits

theorem ofWriteChecks (a : Access) (p : Place) (v : Held) (fits : W a.place) :
    ∀ k ∈ EvKind.ofWrite a p v, Checks W k := by
  intro k hk
  unfold EvKind.ofWrite RowEvent.ofWrite at hk
  split at hk <;> simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, RowEvent.toEvKind] at hk
  · rcases hk with rfl | rfl
    · exact fits
    · trivial
  · subst hk
    exact fits

/-- A lifecycle write that is defined is admitted under the holdings it is
given. -/
theorem writeAdmitted {m n : Machine P} {s : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s hs p v = .ok n) :
    ({ kind := .write, place := p } : Access).admitted hs = true := by
  unfold lifecycleWrite at h
  dsimp only at h
  split at h
  · rename_i _ defined _
    exact (Bool.and_eq_true_iff.mp defined).2
  · cases h

theorem writeLog {m n : Machine P} {s : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s hs p v = .ok n) (fits : W p) :
    Log W m.trace n.trace ∧ n.strands = m.strands := by
  unfold lifecycleWrite at h
  dsimp only at h
  split at h <;> cases h
  exact ⟨Log.emit (by rfl) _ _ (ofWriteChecks { kind := .write, place := p } p v fits),
    Machine.emit_strands _ _ _⟩

theorem pairsLog {s : StrandId} {hs : List ObjId} {ws : List (Place × Held)} {m n : Machine P}
    (h : writePairs m s hs ws = .ok n) (fits : ∀ x ∈ ws, W x.1) :
    Log W m.trace n.trace ∧ n.strands = m.strands := by
  induction ws generalizing m with
  | nil =>
    rw [writePairs] at h
    cases h
    exact ⟨Log.refl, rfl⟩
  | cons x ws ih =>
    obtain ⟨p, v⟩ := x
    rw [writePairs] at h
    split at h
    · next u e =>
      obtain ⟨l1, s1⟩ := writeLog e (fits (p, v) List.mem_cons_self)
      obtain ⟨l2, s2⟩ := ih h (fun x hx => fits x (List.mem_cons_of_mem _ hx))
      exact ⟨l1.trans l2, s2.trans s1⟩
    · contradiction

theorem createLog {m n : Machine P} {s : StrandId} {hs : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (h : create m s hs o kind walk value dest = .ok n) (root : W ⟨kind.root o, []⟩) (fits : W dest) :
    Log W m.trace n.trace ∧ n.strands = m.strands := by
  unfold create at h
  dsimp only at h
  obtain ⟨l, st⟩ := writeLog h fits
  refine ⟨(Log.emit (by rfl) _ _ ?_).trans l, st.trans (Machine.emit_strands _ _ _)⟩
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · trivial
  · exact root

theorem shareLog {m n : Machine P} {s : StrandId} {hs : List ObjId} {o : ObjId} {dest : Place}
    (h : share m s hs o dest = .ok n) (fits : W dest) :
    Log W m.trace n.trace ∧ n.strands = m.strands := by
  unfold share at h
  split at h
  · split at h
    · obtain ⟨l, st⟩ := writeLog h fits
      exact ⟨(Log.emit (by rfl) _ _ (quiet (by simp))).trans l, st.trans (Machine.emit_strands _ _ _)⟩
    · contradiction
  · contradiction

theorem endHandleLog {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {qs : List Pending} (h : endHandle m s o r = .ok (n, qs)) :
    Log W m.trace n.trace ∧ n.strands = m.strands ∧
      ∀ q ∈ qs, ∃ o' r', q = .endOfLife o' r' ∧ (r = none → r' = none) := by
  unfold endHandle at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Log.emit (by rfl) _ _ (quiet (by simp)), Machine.emit_strands _ _ _,
          fun q hq => ⟨_, _, List.mem_singleton.mp hq, by
            intro none
            subst none
            split <;> rfl⟩⟩
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Log.emit (by rfl) _ _ (quiet (by simp)), Machine.emit_strands _ _ _, by simp⟩

theorem endHandlesLog {s : StrandId} {os : List ObjId} {m n : Machine P} {qs : List Pending}
    (h : endHandles m s os = .ok (n, qs)) :
    Log W m.trace n.trace ∧ n.strands = m.strands ∧ ∀ q ∈ qs, ∃ o, q = .endOfLife o none := by
  induction os generalizing m n qs with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Log.refl, rfl, by simp⟩
  | cons o os ih =>
    rw [endHandles] at h
    split at h
    · contradiction
    · next m' p e =>
      split at h
      · contradiction
      · next m'' q f =>
        cases h
        obtain ⟨l1, s1, e1⟩ := endHandleLog (W := W) e
        obtain ⟨l2, s2, e2⟩ := ih f
        refine ⟨l1.trans l2, s2.trans s1, fun x hx => (List.mem_append.mp hx).elim (fun h => ?_) (e2 x)⟩
        obtain ⟨o', r', eq, none⟩ := e1 x h
        rw [none rfl] at eq
        exact ⟨o', eq⟩

theorem releaseLog {w : Owned → List ObjId} {m n : Machine P} {s : StrandId} {p : Place}
    {qs : List Pending} (h : release w m s p = .ok (n, qs)) (fits : W p) :
    Log W m.trace n.trace ∧ n.strands = m.strands ∧ ∀ q ∈ qs, ∃ o, q = .endOfLife o none := by
  unfold release at h
  split at h
  · next value store _ _ =>
    have first : Log W m.trace (({ m with store } : Machine P).emit s
        [.access { kind := .consume, place := p }]).trace := by
      refine Log.emit (by rfl) _ _ ?_
      intro k hk
      simp only [List.mem_singleton] at hk
      subst hk
      exact fits
    cases value with
    | ref =>
      cases h
      exact ⟨first, Machine.emit_strands _ _ _, by simp⟩
    | range =>
      cases h
      exact ⟨first, Machine.emit_strands _ _ _, by simp⟩
    | owned v =>
      obtain ⟨l, st, e⟩ := endHandlesLog (W := W) h
      refine ⟨first.trans (Log.trans ?_ l), ?_, e⟩
      · split
        · exact Log.refl
        · exact Log.emit (by rfl) _ _ (quiet (by simp))
      · rw [st]
        split
        · exact Machine.emit_strands _ _ _
        · exact (Machine.emit_strands _ _ _).trans (Machine.emit_strands _ _ _)
  · contradiction

theorem lifeLog {m n : Machine P} {s : StrandId} {o : ObjId} {qs : List Pending}
    (h : endOfLife m s o none = .ok (n, qs)) :
    Log W m.trace n.trace ∧ n.strands = m.strands ∧
      ∃ ob walk, m.obj? o = some ob ∧ qs = [.release ⟨ob.kind.root o, []⟩ walk] := by
  unfold endOfLife at h
  split at h
  · contradiction
  · next ob hob =>
    split at h
    · contradiction
    · dsimp only at h
      split at h
      · next walk _ =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Log.emit (by rfl) _ _ (quiet (by simp)), Machine.emit_strands _ _ _, ob, walk, hob, rfl⟩
      · contradiction

/-- A join writes a cell only where the cell's place admits the write; a
marked cell no member marked it does not write. -/
theorem reduceLog {m n : Machine P} {s : StrandId} {r : StrandReach} {acts : List ActId} {cl : CellPart} (h : reduceCell m s r acts cl = .ok n)
    (fits : ({ kind := .write, place := cl.cell.redirectBy r.redirect } : Access).admitted
      r.writeHolding = true → W (cl.cell.redirectBy r.redirect))
    (copies : ∀ a ∈ acts, W (cl.copy a)) :
    Log W m.trace n.trace ∧ n.strands = m.strands := by
  have reads : ∀ k ∈ acts.map (fun a => EvKind.access { kind := .read, place := cl.copy a }),
      ∃ p, W p ∧ k = .access { kind := .read, place := p } := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact ⟨_, copies a ha, rfl⟩
  unfold reduceCell at h
  dsimp only at h
  split at h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨l, st⟩ := writeLog h (fits (writeAdmitted h))
    refine ⟨(Log.emit (by rfl) _ _ (readsChecks ?_)).trans l, st.trans (Machine.emit_strands _ _ _)⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨_, fits (writeAdmitted h), rfl⟩
    · exact reads k hk
  · split at h
    · obtain ⟨l, st⟩ := writeLog h (fits (writeAdmitted h))
      exact ⟨(Log.emit (by rfl) _ _ (readsChecks reads)).trans l, st.trans (Machine.emit_strands _ _ _)⟩
    · cases h
      exact ⟨Log.emit (by rfl) _ _ (readsChecks reads), Machine.emit_strands _ _ _⟩

theorem reducesLog {s : StrandId} {r : StrandReach} {acts : List ActId} {cells : List Cell} {i : Nat}
    {m n : Machine P} (h : reduceCells m s r acts i cells = .ok n)
    (fits : ∀ j c (x : CellPart), cells[j]? = some c → x.Of (i + j) c →
      ({ kind := .write, place := x.cell.redirectBy r.redirect } : Access).admitted r.writeHolding = true →
        W (x.cell.redirectBy r.redirect))
    (copies : ∀ a ∈ acts, ∀ i path, W ⟨(copyPlace a i).root, path⟩) :
    Log W m.trace n.trace ∧ n.strands = m.strands := by
  refine reduceCells_keeps (R := fun n => Log W m.trace n.trace ∧ n.strands = m.strands) h
    (fun ks reads => ⟨Log.emit (by rfl) _ _ (readsChecks fun k hk => ?_), Machine.emit_strands _ _ _⟩)
    fun _ _ x part g first => ?_
  · obtain ⟨a, ha, j, rfl⟩ := reads k hk
    exact ⟨_, copies a ha j [], rfl⟩
  · obtain ⟨j, c, at_, of_⟩ := part
    obtain ⟨l, s⟩ := reduceLog first (fits j c x at_ of_) (fun a ha => copies a ha x.index x.sub)
    exact ⟨g.1.trans l, s.trans g.2⟩

/-- The results a join writes, each at a place that admits the write. -/
theorem resultsLog {s : StrandId} {r : StrandReach} {ids : List StrandId} {m n : Machine P}
    (h : joinResults m s r ids = .ok n)
    (fits : ∀ p, ({ kind := .write, place := p } : Access).admitted r.writeHolding = true → W p) :
    Log W m.trace n.trace := by
  induction ids generalizing m with
  | nil =>
    rw [joinResults] at h
    cases h
    exact Log.refl
  | cons i ids ih =>
    rw [joinResults] at h
    repeat' split at h
    all_goals first
      | contradiction
      | exact ih h
      | (rename_i hw
         exact (writeLog hw (fits _ (writeAdmitted hw))).1.trans (ih h))

/-- A join whose strands deliver no result writes nothing. -/
theorem resultsNone {s : StrandId} {r : StrandReach} {ids : List StrandId} {m n : Machine P}
    (quietIds : ∀ i ∈ ids, ∀ x, m.strand? i = some x → x.resultTo = none)
    (h : joinResults m s r ids = .ok n) : n = m := by
  induction ids with
  | nil =>
    rw [joinResults] at h
    cases h
    rfl
  | cons i ids ih =>
    rw [joinResults] at h
    cases hx : m.strand? i with
    | none =>
      simp only [hx] at h
      exact ih (fun j hj => quietIds j (List.mem_cons_of_mem _ hj)) h
    | some x =>
      simp only [hx, quietIds i List.mem_cons_self x hx] at h
      exact ih (fun j hj => quietIds j (List.mem_cons_of_mem _ hj)) h

end

/-! ## The records of the strands below a child -/

/-- A new strand of a launch: a member whose one frame saves no destination,
which runs, holds no object, owes nothing and delivers no result. -/
def Blank (x : Strand P) : Prop :=
  (∀ f ∈ x.frames, f.dests = []) ∧ x.mode = .run ∧ x.pending = [] ∧ x.resultTo = none ∧
    x.member = true ∧ x.holding = []

/-- What a strand below child `z` may owe: a release that fits, an end of life
no close receives, or the end of an activation. -/
def Due (R : Place → Prop) (z : StrandId) (r : StrandReach) : Pending → Prop
  | .release p _ => Fits R z r p
  | .endOfLife _ to => to = none
  | .drop _ => True

/-- The record of a strand below child `z`: its saved destinations and the
cells it joins name no copy, it joins strands below `z`, what it owes fits,
and it is a member that holds no object and delivers no result to a
binding. -/
structure Good (R : Place → Prop) (z : StrandId) (t : Strand P) : Prop where
  dests : ∀ f ∈ t.frames, ∀ d ∈ f.dests, d.outsideCopies = true
  mode : t.mode = .run ∨ ∃ js cells next, t.mode = .joining js cells next ∧
    (∀ i ∈ js, z <+: i) ∧ ∀ cl ∈ cells, cl.cell.outsideCopies = true
  queue : ∀ q ∈ t.pending, Due R z t.reach q
  result : t.resultTo = none
  member : t.member = true
  holding : t.holding = []

/-- Every strand below one of the children has a `Good` record. -/
def Goods (R : Place → Prop) (ids : List StrandId) (u : Machine P) : Prop :=
  ∀ x ∈ u.strands, ∀ z ∈ ids, z <+: x.id → Good R z x

section
variable {R : Place → Prop} {z : StrandId}

theorem Due.move {r r' : StrandReach} {q : Pending} (h : Due R z r q) (e : r.redirect = r'.redirect) :
    Due R z r' q := by
  cases q with
  | release => exact Fits.move h e
  | endOfLife => exact h
  | drop => trivial

theorem Blank.good {x : Strand P} (h : Blank x) : Good R z x := by
  obtain ⟨frames, mode, pending, result, member, holding⟩ := h
  refine ⟨fun f hf d hd => ?_, Or.inl mode, fun q hq => ?_, result, member, holding⟩
  · rw [frames f hf] at hd
    cases hd
  · rw [pending] at hq
    cases hq

theorem Good.steps {t : Strand P} (g : Good R z t) (n : Nat) : Good R z { t with steps := n } :=
  ⟨g.dests, g.mode, g.queue, g.result, g.member, g.holding⟩

theorem setMem {m : Machine P} {st x : Strand P} (h : x ∈ (m.setStrand st).strands) :
    x = st ∨ x ∈ m.strands :=
  FrameStep.setStrand_mem h

theorem finish {m v : Machine P} {new : Strand P} (same : v.strands = m.strands) (good : Good R z new) :
    ∀ x ∈ (v.setStrand new).strands, x ∈ m.strands ∨ Good R z x := by
  intro x hx
  rcases setMem hx with rfl | old
  · exact Or.inr good
  · rw [same] at old
    exact Or.inl old

theorem Good.here {st : Strand P} {f : Frame P} {fs : List (Frame P)} (h : Good R z st)
    (stack : st.frames = f :: fs) (pt : P) :
    ∀ g ∈ ({ f with point := pt } :: fs), ∀ d ∈ g.dests, d.outsideCopies = true := by
  intro g hg d hd
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h.dests f (by rw [stack]; exact List.mem_cons_self) d hd
  · exact h.dests g (by rw [stack]; exact List.mem_cons_of_mem _ hg) d hd

theorem gotoDests {t : Strand P} (h : ∀ f ∈ t.frames, ∀ d ∈ f.dests, d.outsideCopies = true)
    (pt : P) : ∀ f ∈ (t.goto pt).frames, ∀ d ∈ f.dests, d.outsideCopies = true := by
  unfold Strand.goto
  split
  · next g gs eq =>
    intro f hf d hd
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h g (by rw [eq]; exact List.mem_cons_self) d hd
    · exact h f (by rw [eq]; exact List.mem_cons_of_mem _ hf) d hd
  · exact h

/-- The strands a launch starts are children of its origin. -/
theorem startIds (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      ∀ i ∈ (startMembers m s o site cells r k entries).2, o <+: i
  | [], _, _, _, h => by cases h
  | (entry, args) :: rest, m, k, i, h => by
    have ids : (startMembers m s o site cells r k ((entry, args) :: rest)).2 =
        (o ++ [(m.counts o).started]) ::
          (startMembers (startNext m s o site cells r k entry args) s o site cells r (k + 1) rest).2 := rfl
    rw [ids] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, rfl⟩
    · exact startIds s o site cells r rest _ (k + 1) i h

/-- The new strands of a launch whose permission is taken: each redirects
the launch's cells. -/
theorem startLog {W : Place → Prop} (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entries : List (P × List (String × Held))) :
    Log W m.trace (startMembers m s o site cells r k entries).1.trace ∧
      ∀ x ∈ (startMembers m s o site cells r k entries).1.strands,
        x ∈ m.strands ∨ (Blank x ∧ x.reach.holding = r.holding ∧
          ∀ cl ∈ cells, ∃ copy, (cl.places, copy) ∈ x.redirect) := by
  induction entries generalizing m k with
  | nil => exact ⟨Log.refl, fun x hx => Or.inl hx⟩
  | cons e rest ih =>
    obtain ⟨entry, args⟩ := e
    rw [startMembers_cons]
    obtain ⟨l, h⟩ := ih (startNext m s o site cells r k entry args) (k + 1)
    have first : Log W m.trace (startNext m s o site cells r k entry args).trace := by
      show Log W m.trace ((startBase m s o site cells r k entry args).emit s _).trace
      refine Log.emit (by rfl) _ _ ?_
      apply quiet
      intro a ha
      rcases List.mem_cons.mp ha with ha | ha
      · cases ha
      · exact bindQuiet _ _ a ha
    refine ⟨first.trans l, fun x hx => ?_⟩
    rcases h x hx with old | new
    · unfold startNext at old
      rw [Machine.emit_strands] at old
      change x ∈ m.strands ++ _ at old
      rcases List.mem_append.mp old with old | added
      · exact Or.inl old
      · obtain rfl := List.mem_singleton.mp added
        refine Or.inr ⟨⟨by simp, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
        intro cl hc
        obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hc
        refine ⟨copyPlace (o ++ [(m.counts o).started], 0) i, List.mem_append_left _
          (List.mem_map.mpr ⟨(i, cl), List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp [eq]⟩, rfl⟩)⟩
    · exact Or.inr new

theorem inOrderSame (m : Machine P) (o : StrandId) (site k : Nat)
    (entries : List (P × List (String × Held))) :
    (inOrderMembers m o site k entries).1.trace = m.trace ∧
      (inOrderMembers m o site k entries).1.strands = m.strands ∧
      ∀ f ∈ (inOrderMembers m o site k entries).2, f.dests = [] := by
  induction entries generalizing m k with
  | nil => exact ⟨rfl, rfl, by simp [inOrderMembers]⟩
  | cons e rest ih =>
    obtain ⟨entry, args⟩ := e
    rw [inOrderMembers_cons]
    obtain ⟨t, s', d⟩ := ih (inOrderNext m o site k args) (k + 1)
    refine ⟨t, s', ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | h
    · rfl
    · exact d f h

/-! ## One step of a strand below a child -/

/-- The checked control of the stepping strand's row. -/
theorem checkedControl (r : Row P) :
    RowFinishes (fun ctl => ctl.outsideCopies = true) r.checkCopyNames := by
  induction r with
  | read p k ih =>
    rw [Row.checkCopyNames]
    split
    · exact .read _ _ ih
    · exact .outside _
  | consume p k mark ih =>
    rw [Row.checkCopyNames]
    split
    · exact .consume _ _ ih
    · exact .outside _
  | write p v next ih =>
    rw [Row.checkCopyNames]
    split
    · exact .write _ _ _ ih
    · exact .outside _
  | claim p update k ih =>
    rw [Row.checkCopyNames]
    split
    · exact .claim _ _ _ ih
    · exact .outside _
  | outside => exact .outside _
  | finish ctl =>
    rw [Row.checkCopyNames]
    split
    · exact .finish _ (by assumption)
    · exact .outside _

/-- Each access of a checked row names its place through the redirects. -/
theorem rowNamed (r : StrandReach) (row : Row P) {s t : Store} {acc evs : List RowEvent}
    {ctl : Control P} (run : execRow r row.checkCopyNames s acc = .ok t evs ctl)
    (prior : ∀ k ∈ acc.map RowEvent.toEvKind, Checks (Named r) k) :
    ∀ k ∈ evs.map RowEvent.toEvKind, Checks (Named r) k := by
  induction row generalizing s acc with
  | outside => simp [Row.checkCopyNames, execRow] at run
  | finish ctl =>
    rw [Row.checkCopyNames] at run
    split at run <;> simp only [execRow] at run <;> try contradiction
    cases run
    exact prior
  | read q k ih =>
    rw [Row.checkCopyNames] at run
    split at run <;> rw [execRow] at run <;> try contradiction
    rename_i plain
    split at run <;> try contradiction
    refine ih _ run ?_
    intro e he
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton, RowEvent.toEvKind] at he
    rcases he with old | rfl
    · exact prior e old
    · exact ⟨q, plain, rfl⟩
  | consume q k mark ih =>
    rw [Row.checkCopyNames] at run
    split at run <;> rw [execRow] at run <;> try contradiction
    rename_i plain
    split at run <;> try contradiction
    rename_i h store _ _ put
    refine ih h run ?_
    intro e he
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton, RowEvent.toEvKind] at he
    rcases he with old | rfl
    · exact prior e old
    · exact ⟨q, plain, rfl⟩
  | write q v next ih =>
    rw [Row.checkCopyNames] at run
    split at run <;> rw [execRow] at run <;> try contradiction
    rename_i plain
    split at run <;> try contradiction
    refine ih run ?_
    intro e he
    simp only [List.map_append, List.mem_append] at he
    rcases he with old | new
    · exact prior e old
    · refine ofWriteChecks _ _ _ ?_ e new
      exact ⟨q, (Bool.and_eq_true_iff.mp plain).1, rfl⟩
  | claim q update k ih =>
    rw [Row.checkCopyNames] at run
    split at run <;> rw [execRow] at run <;> try contradiction
    rename_i plain
    split at run <;> try contradiction
    rename_i old _ _
    have added : ∀ (x : Option Held), ∀ e ∈ (acc ++ [RowEvent.access
        { kind := .write, place := q.redirectBy r.redirect, claim := true } x]).map RowEvent.toEvKind,
        Checks (Named r) e := by
      intro x e he
      simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton, RowEvent.toEvKind] at he
      rcases he with old | rfl
      · exact prior e old
      · exact ⟨q, plain, rfl⟩
    split at run
    · exact ih old run (added none)
    · split at run <;> try contradiction
      exact ih old run (added _)

/-- What the stepping strand and its row give its control. -/
structure Running (R : Place → Prop) (z : StrandId) (st : Strand P) (f : Frame P)
    (fs : List (Frame P)) (ctl : Control P) : Prop where
  good : Good R z st
  stack : st.frames = f :: fs
  empty : st.pending = []
  origin : z <+: f.origin
  act : f.act.1 = f.origin
  names : ctl.outsideCopies = true
  now : ctl.waits = false

theorem Running.place {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    (h : Running R z st f fs ctl) {p : Place} (mem : p ∈ ctl.places) : p.outsideCopies = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.names).1 p (List.mem_append_left _ mem)

theorem controlMoves {env : Env} {m1 w : Machine P} {st : Strand P} {f : Frame P}
    {fs : List (Frame P)} {ctl : Control P} {as : List Access} {eff out : List Effect}
    (h : Running R z st f fs ctl) (step : applyControl env m1 st f fs ctl as eff = .next w out) :
    Log (Fits R z st.reach) m1.trace w.trace ∧ ∀ x ∈ w.strands, x ∈ m1.strands ∨ Good R z x := by
  have named : ∀ p ∈ ctl.places, Fits R z st.reach (st.reached p) :=
    fun p mem => Or.inl ⟨p, h.place mem, rfl⟩
  have cont : ∀ (pt : P) (v : Machine P), Log (Fits R z st.reach) m1.trace v.trace →
      v.strands = m1.strands →
      Log (Fits R z st.reach) m1.trace
          (v.setStrand { st with frames := { f with point := pt } :: fs }).trace ∧
        ∀ x ∈ (v.setStrand { st with frames := { f with point := pt } :: fs }).strands,
          x ∈ m1.strands ∨ Good R z x :=
    fun pt _ log same => ⟨log.setStrand _, finish same
      ⟨h.good.here h.stack pt, h.good.mode, h.good.queue, h.good.result, h.good.member, h.good.holding⟩⟩
  have ownAct : OwnRoot z (discardedResultPlace f.act).root := by
    show z.isPrefixOf f.act.1 = true
    rw [h.act]
    exact List.isPrefixOf_iff_prefix.mpr h.origin
  have discard : Fits R z st.reach (discardedResultPlace f.act) := by
    refine .inr (.inl ⟨ownAct, .inl ?_⟩)
    change (!("%spawn-result".startsWith copyPrefix)) = true
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hpre
    have apart : ¬ copyPrefix.toList <+: "%spawn-result".toList := by decide
    exact apart (String.startsWith_string_iff.mp hpre)
  cases ctl
  case goto next =>
    simp only [applyControl] at step
    cases step
    exact cont next m1 Log.refl rfl
  case call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    refine ⟨?_, finish (by (rw [Strands.setCounts_strands, Machine.emit_strands]) <;> rfl)
      ⟨?_, h.good.mode, h.good.queue, h.good.result, h.good.member, h.good.holding⟩⟩
    · apply Log.setStrand
      apply Log.setCounts
      exact Log.emit (by rfl) _ _ (quiet (bindQuiet _ _))
    · intro g hg d hd
      rcases List.mem_cons.mp hg with rfl | hg
      · exact h.place hd
      · exact h.good.here h.stack resume g hg d hd
  case ret results =>
    simp only [applyControl] at step
    cases fs with
    | nil =>
      repeat' (split at step <;> try (rename_i hc; simp at hc; done))
      all_goals first
        | (cases step; done)
        | (cases step
           exact ⟨Log.emit (by rfl) _ _ (quiet (by simp)),
             fun x hx => Or.inl (by rw [Machine.emit_strands] at hx; exact hx)⟩)
        | (rename_i hw
           cases step
           obtain ⟨l, same⟩ := writeLog (W := Fits R z st.reach) hw discard
           refine ⟨l.setStrand _, finish same ⟨by simp, h.good.mode, ?_, h.good.result,
             h.good.member, h.good.holding⟩⟩
           intro q hq
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
           rcases hq with rfl | rfl
           · exact discard
           · trivial)
        | (cases step
           exact ⟨Log.refl, finish rfl ⟨by simp, h.good.mode,
             fun q hq => by simp [h.empty] at hq, h.good.result, h.good.member, h.good.holding⟩⟩)
        | (cases step
           have last : Log (Fits R z st.reach) m1.trace (m1.lastReturn st.id f.act).trace := by
             rcases Machine.lastReturn_cases m1 st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
             · exact Log.refl
             · apply Log.drop
               exact Log.emit (by rfl) _ _ (quiet (endQuiet _ _))
           exact ⟨last.setStrand _, finish (Machine.lastReturn_strands _ _ _) ⟨by simp, h.good.mode,
             fun q hq => by simp [h.empty] at hq, h.good.result, h.good.member, h.good.holding⟩⟩)
    | cons g rest =>
      simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at step
      generalize hw : writePairs _ _ _ _ = wr at step
      cases wr with
      | error =>
        dsimp only at step
        repeat' split at step
        all_goals cases step
      | ok v =>
        dsimp only at step
        have eq : w = v.setStrand { st with frames := g :: rest } := by
          simp only [resumeCaller, h.good.member, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte] at step ⊢
          repeat' split at step
          all_goals cases step <;> rfl
        subst eq
        obtain ⟨l, same⟩ := pairsLog (W := Fits R z st.reach) hw (by
          intro x hx
          split at hx
          · obtain ⟨d, hd, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).1
            rw [← eq]
            exact Or.inl ⟨d, h.good.dests f (by rw [h.stack]; exact List.mem_cons_self) d hd, rfl⟩
          · cases hx)
        refine ⟨?_, finish (by rw [same, Machine.dropActivation_strands, Machine.emit_strands])
          ⟨?_, h.good.mode, h.good.queue, h.good.result, h.good.member, h.good.holding⟩⟩
        · apply Log.setStrand
          refine Log.trans ?_ l
          apply Log.drop
          exact Log.emit (by rfl) _ _ (quiet (endQuiet _ _))
        · intro x hx d hd
          exact h.good.dests x (by rw [h.stack]; exact List.mem_cons_of_mem _ hx) d hd
  case tail entry args rel =>
    simp only [applyControl] at step
    split at step
    · contradiction
    split at step
    · contradiction
    cases step
    refine ⟨?_, finish (by (rw [Strands.setCounts_strands, Machine.emit_strands]) <;> rfl)
      ⟨?_, h.good.mode, ?_, h.good.result, h.good.member, h.good.holding⟩⟩
    · apply Log.setStrand
      apply Log.setCounts
      exact Log.emit (by rfl) _ _ (quiet (bindQuiet _ _))
    · intro g hg d hd
      rcases List.mem_cons.mp hg with rfl | hg
      · exact h.good.dests f (by rw [h.stack]; exact List.mem_cons_self) d hd
      · exact h.good.dests g (by rw [h.stack]; exact List.mem_cons_of_mem _ hg) d hd
    · intro q hq
      simp only [h.empty, List.nil_append, List.mem_append, List.mem_map,
        List.mem_singleton] at hq
      rcases hq with ⟨_, ⟨x, hx, rfl⟩, rfl⟩ | rfl
      · exact Or.inl ⟨x.1, h.place (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
      · trivial
  case start => exact absurd h.now (by simp [Control.waits])
  case join => exact absurd h.now (by simp [Control.waits])
  case joinOne => exact absurd h.now (by simp [Control.waits])
  case close => exact absurd h.now (by simp [Control.waits])
  case atomicBegin => exact absurd h.now (by simp [Control.waits])
  case endExecution => exact absurd h.now (by simp [Control.waits])
  case overlap ms cells next =>
    simp only [applyControl] at step
    split at step
    · cases step
      obtain ⟨l, news⟩ := startLog (W := Fits R z st.reach) (m1.setCounts f.origin
        { m1.counts f.origin with sites := (m1.counts f.origin).sites + 1 }) st.id f.origin
        (m1.counts f.origin).sites cells st.reach 0 ms
      refine ⟨l, fun x hx => ?_⟩
      rcases setMem hx with rfl | old
      · exact Or.inr ⟨h.good.dests, Or.inr ⟨_, cells, next, rfl,
          fun i hi => h.origin.trans (startIds _ _ _ _ _ _ _ _ i hi),
          fun cl hc => h.place (List.mem_map.mpr ⟨cl, hc, rfl⟩)⟩, h.good.queue, h.good.result, h.good.member, h.good.holding⟩
      · rcases news x old with old | blank
        · exact Or.inl old
        · exact Or.inr blank.1.good
    · cases step
      obtain ⟨tr, sm, ds⟩ := inOrderSame (m1.setCounts f.origin
        { m1.counts f.origin with sites := (m1.counts f.origin).sites + 1 }) f.origin
        (m1.counts f.origin).sites 0 ms
      refine ⟨?_, finish ((Machine.emit_strands _ _ _).trans sm)
        ⟨?_, h.good.mode, h.good.queue, h.good.result, h.good.member, h.good.holding⟩⟩
      · apply Log.setStrand
        exact Log.emit tr _ _ (quiet (flatQuiet fun x => by
          obtain ⟨g, _, args⟩ := x
          exact bindQuiet _ _))
      · intro g hg d hd
        rcases List.mem_append.mp hg with new | old
        · rw [ds g new] at hd
          cases hd
        · exact h.good.here h.stack next g old d hd
  case create kind walk value dest next =>
    simp only [applyControl] at step
    split at step
    · next v e =>
      cases step
      have own : OwnRoot z (kind.root (f.origin, (m1.counts f.origin).creations)) := by
        cases kind <;> exact List.isPrefixOf_iff_prefix.mpr h.origin
      obtain ⟨l, same⟩ := createLog (W := Fits R z st.reach) e (Or.inr (Or.inl ⟨own, .inl (by cases kind <;> rfl)⟩))
        (named dest List.mem_cons_self)
      exact cont next _ (l.setCounts _ _) ((Strands.setCounts_strands _ _ _).trans same)
    · cases step
  case share obj dest next =>
    simp only [applyControl] at step
    split at step
    · next v e =>
      cases step
      obtain ⟨l, same⟩ := shareLog (W := Fits R z st.reach) e (named dest List.mem_cons_self)
      exact cont next v l same
    · cases step
  case scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step
    · cases step
      refine ⟨?_, finish ?_ ⟨h.good.here h.stack next, h.good.mode, ?_, h.good.result,
        h.good.member, h.good.holding⟩⟩
      · apply Log.setStrand
        split
        · exact Log.refl
        · exact Log.emit (by rfl) _ _ (quiet (by simp))
      · split
        · rfl
        · exact Machine.emit_strands _ _ _
      · intro q hq
        simp only [h.empty, List.nil_append, List.mem_map] at hq
        obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hq
        exact Or.inl ⟨x.1, h.place (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
    · cases step
  case atomicEnd next =>
    simp only [applyControl] at step
    split at step
    · next v pend e =>
      cases step
      rw [h.good.holding] at e
      simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨Log.refl, finish rfl ⟨h.good.here h.stack next, h.good.mode, ?_, h.good.result,
        h.good.member, rfl⟩⟩
      intro q hq
      simp only [List.nil_append] at hq
      exact (h.good.queue q hq).move (by simp only [Lineage.reachRedirect])
    · cases step
  case host fn args waits dest writes next =>
    have nw : waits = false := h.now
    simp only [applyControl] at step
    split at step
    · next hw => simp [nw] at hw
    · split at step
      · cases step
      · next v e =>
        split at step
        · next v' e' =>
          cases step
          obtain ⟨l1, s1⟩ := pairsLog (W := Fits R z st.reach) e (by
            intro x hx
            obtain ⟨q, hq, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).1
            rw [← eq]
            exact named q (List.mem_cons_of_mem _ hq))
          obtain ⟨l2, s2⟩ := writeLog (W := Fits R z st.reach) e' (named dest List.mem_cons_self)
          exact cont next v' (((Log.emit (by rfl) _ _ (quiet (by simp))).trans l1).trans l2)
            (s2.trans (s1.trans (Machine.emit_strands _ _ _)))
        · cases step
  case input dest next =>
    simp only [applyControl] at step
    split at step
    · next v e =>
      cases step
      obtain ⟨l, same⟩ := writeLog (W := Fits R z st.reach) e (named dest List.mem_cons_self)
      exact cont next _ (l.setCounts _ _) ((Strands.setCounts_strands _ _ _).trans same)
    · cases step

/-- A step the strand owes. A queued release fits; an end of life of an
object whose root `R` admits queues the release of its root. -/
theorem pendingMoves {u w : Machine P} {t : Strand P} {p : Pending} {rest : List Pending} {n : Nat}
    {e : List Effect} (good : Good R z t) (pending : t.pending = p :: rest)
    (zero : ∀ o to ob, p = .endOfLife o to → u.obj? o = some ob → R ⟨ob.kind.root o, []⟩)
    (step : pendingStep u { t with steps := n, pending := rest } p = .next w e) :
    Log (Fits R z t.reach) u.trace w.trace ∧ ∀ x ∈ w.strands, x ∈ u.strands ∨ Good R z x := by
  have kept : ∀ q ∈ rest, Due R z t.reach q :=
    fun q hq => good.queue q (by rw [pending]; exact List.mem_cons_of_mem _ hq)
  have head := good.queue p (by rw [pending]; exact List.mem_cons_self)
  have done : ∀ (v : Machine P) (qs : List Pending), v.strands = u.strands →
      (∀ q ∈ qs, Due R z t.reach q) →
      ∀ x ∈ (v.setStrand { t with steps := n, pending := qs ++ rest }).strands,
        x ∈ u.strands ∨ Good R z x := by
    intro v qs same ok
    refine finish same ⟨good.dests, good.mode, ?_, good.result, good.member, good.holding⟩
    intro q hq
    exact (List.mem_append.mp hq).elim (ok q) (kept q)
  cases p with
  | release q walk =>
    simp only [pendingStep] at step
    split at step
    · next v qs rel =>
      cases step
      obtain ⟨l, same, ends⟩ := releaseLog (W := Fits R z t.reach) rel head
      refine ⟨l.setStrand _, done v qs same ?_⟩
      intro q' hq
      obtain ⟨_, rfl⟩ := ends _ hq
      exact (rfl : (none : Option Place) = none)
    · cases step
  | endOfLife o to =>
    obtain rfl : to = none := head
    simp only [pendingStep] at step
    split at step
    · next v qs ends =>
      cases step
      obtain ⟨l, same, ob, walk, hob, rfl⟩ := lifeLog (W := Fits R z t.reach) ends
      refine ⟨l.setStrand _, done v _ same ?_⟩
      intro q' hq
      obtain rfl := List.mem_singleton.mp hq
      exact Or.inr (Or.inr (zero o none ob rfl hob))
    · cases step
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      refine ⟨?_, finish (by rw [Machine.dropActivation_strands, Machine.emit_strands])
        ⟨good.dests, good.mode, kept, good.result, good.member, good.holding⟩⟩
      apply Log.setStrand
      apply Log.drop
      exact Log.emit (by rfl) _ _ (quiet (endQuiet _ _))

/-- The facts a step of a strand below child `z` needs. -/
structure Stepping [Code C P] (c : C) (R : Place → Prop) (z : StrandId) (u : Machine P)
    (t : Strand P) : Prop where
  good : Good R z t
  frames : ∀ f ∈ t.frames, z <+: f.origin ∧ f.act.1 = f.origin
  rows : ∀ f fs store evs ctl, t.mode = .run → t.pending = [] → t.frames = f :: fs →
    execRow t.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl →
    execRow t.reach (Code.rowAt c f.point f.act).checkCopyNames u.store [] = .ok store evs ctl ∧
      ctl.waits = false
  zero : ∀ o to rest ob, t.pending = .endOfLife o to :: rest → u.obj? o = some ob →
    R ⟨ob.kind.root o, []⟩
  joined : ∀ js cells next, t.mode = .joining js cells next →
    ∀ i ∈ js, ∀ x, u.strand? i = some x → x.resultTo = none

/-- One step of a strand below a child: its accesses fit, and every record it
sets or adds is `Good`. -/
theorem stepMoves [Code C P] {c : C} {env : Env} {u v : Machine P} {s : StrandId} {t : Strand P}
    (get : u.strand? s = some t) (hend : u.ended = none) (hc : t.completed = false)
    (hx : u.exhausted env = false) (facts : Stepping c R z u t)
    (step : stepBy c env u s = some v) :
    Log (StepFits R z t) u.trace v.trace ∧ ∀ x ∈ v.strands, x ∈ u.strands ∨ Good R z x := by
  unfold stepBy at step
  split at step
  · next w e raw =>
    split at step
    · cases step
      show Log (StepFits R z t) u.trace w.trace ∧ ∀ x ∈ w.strands, x ∈ u.strands ∨ Good R z x
      cases hp : t.pending with
      | cons p rest =>
        -- Simplifying the goal rewrites both records alike, so neither
        -- loses the fields of `t` the hypotheses fix.
        have eqs : stepStrand c env u s =
            pendingStep u { t with steps := t.steps + 1, pending := rest } p := by
          simp only [stepStrand, hend, get, hc, hx, hp, Bool.false_eq_true, ↓reduceIte]
        rw [eqs] at raw
        obtain ⟨log, good⟩ := pendingMoves facts.good hp
          (fun o to ob eq look => facts.zero o to rest ob (by rw [hp, eq]) look) raw
        exact ⟨Log.step log, good⟩
      | nil =>
        cases hm : t.mode with
        | run =>
          have eqs : stepStrand c env u s = rowStep c env u { t with steps := t.steps + 1 } := by
            simp only [stepStrand, hend, get, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte]
          rw [eqs] at raw
          unfold rowStep at raw
          split at raw
          · cases raw
          · next f fs stack =>
            have stack' : t.frames = f :: fs := stack
            split at raw
            · cases raw
            · next store evs ctl row =>
              obtain ⟨checked, now⟩ := facts.rows f fs store evs ctl hm hp stack' row
              let boundary := windowBoundary c u.store store t f fs ctl
              let stamp := rowStamp c u store t f fs ctl
              have log : Log (Fits R z t.reach) u.trace
                  ((({ u with store } : Machine P).emit t.id
                    (stamp.kinds evs)).noteClaims (RowEvent.accesses evs)).trace := by
                apply Log.claims
                refine Log.emit (by rfl) _ _ ?_
                intro k hk
                rcases List.mem_append.mp hk with rowEvent | delivery
                · obtain ⟨ev, mem, rfl⟩ := List.mem_map.mp rowEvent
                  have named := rowNamed _ _ checked (by simp) ev.toEvKind (List.mem_map_of_mem mem)
                  have wide : Checks (Fits R z t.reach) ev.toEvKind := named.mono (fun _ n => Or.inl n)
                  cases ev <;> exact wide
                · obtain ⟨_, _, rfl⟩ := List.mem_map.mp delivery
                  trivial
              have top := facts.frames f (by rw [stack']; exact List.mem_cons_self)
              obtain ⟨l, rest⟩ := controlMoves
                (st := windowStrand { t with steps := t.steps + 1 } fs ctl boundary)
                ⟨⟨facts.good.dests, facts.good.mode, facts.good.queue, facts.good.result,
                  facts.good.member, facts.good.holding⟩, stack', hp, top.1, top.2,
                  own_execRow_finishes _ (checkedControl _) checked, now⟩ raw
              refine ⟨Log.step (log.trans l), fun x hx => ?_⟩
              rcases rest x hx with old | g
              · left
                rw [Machine.noteClaims_strands, Machine.emit_strands] at old
                exact old
              · exact Or.inr g
        | joining js cells next =>
          simp only [stepStrand, hend, get, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
          obtain ⟨below, cellsNamed⟩ : (∀ i ∈ js, z <+: i) ∧
              ∀ cl ∈ cells, cl.cell.outsideCopies = true := by
            rcases facts.good.mode with run | ⟨js', cells', next', mode', names⟩
            · rw [hm] at run
              cases run
            · rw [hm] at mode'
              cases mode'
              exact names
          split at raw
          · cases raw
          · split at raw
            · next m₃ reduced =>
              split at raw
              · next m₄ joined =>
                cases raw
                obtain ⟨l, same⟩ := reducesLog (W := StepFits R z t) reduced
                  (fun _ c x at_ of_ _ => Or.inl ⟨x.cell,
                    (of_.2.2.outside).trans (cellsNamed c (List.mem_of_getElem? at_)), rfl⟩) (by
                    intro a ha i path
                    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
                    refine Or.inr (Or.inl ⟨?_, .inr ⟨hp, js, cells, next, hm⟩⟩)
                    show z.isPrefixOf j = true
                    exact List.isPrefixOf_iff_prefix.mpr (below j hj))
                have eq := resultsNone (fun i hi x hx => by
                  have e1 := OwnStep.reduceCells_strands cells reduced
                  rw [Machine.emit_strands] at e1
                  have look : u.strand? i = some x := by
                    show u.strands.find? (·.id == i) = some x
                    rw [← e1]
                    exact hx
                  exact facts.joined js cells next hm i hi x look) joined
                rw [eq]
                refine ⟨?_, fun x hx => ?_⟩
                · apply Log.setStrand
                  apply Log.drops
                  refine Log.trans (r := m₃.trace) ?_
                    (Log.emit (by rfl) _ _ (quiet (flatQuiet fun a => endQuiet _ a)))
                  exact (Log.emit (by rfl) _ _ (quiet (by simp))).trans l
                · rcases setMem hx with rfl | old
                  · refine Or.inr ⟨?_, Or.inl ?_, ?_, ?_, ?_, ?_⟩
                    · apply gotoDests
                      exact facts.good.dests
                    · unfold Strand.goto
                      split <;> rfl
                    · intro q hq
                      rw [StepWalk.goto_pending] at hq
                      simp at hq
                    · unfold Strand.goto
                      split <;> exact facts.good.result
                    · unfold Strand.goto
                      split <;> exact facts.good.member
                    · unfold Strand.goto
                      split <;> exact facts.good.holding
                  · left
                    rw [dropsStrands, Machine.emit_strands, same, Machine.emit_strands] at old
                    exact old
              · cases raw
            · cases raw
        | host k d ws next produced =>
          rcases facts.good.mode with run | ⟨_, _, _, mode', _⟩
          · rw [hm] at run
            cases run
          · rw [hm] at mode'
            cases mode'
        | atomic o hdr seen next =>
          rcases facts.good.mode with run | ⟨_, _, _, mode', _⟩
          · rw [hm] at run
            cases run
          · rw [hm] at mode'
            cases mode'
    · cases step
  · cases step

end

/-! ## The identities a step adds -/

/-- The strands a step of `s` leaves: those it was taken among, the record
of `s`, and children of the running origin. -/
def Origins (s : StrandId) (a m : Machine P) : Prop :=
  ∀ x ∈ m.strands, x ∈ a.strands ∨ x.id = s ∨ ∃ k, x.id = a.originOf s ++ [k]

namespace Origins

variable {s : StrandId} {a m n : Machine P}

theorem same (h : Origins s a m) (e : n.strands = m.strands) : Origins s a n := by
  intro x hx
  rw [e] at hx
  exact h x hx

theorem set (h : Origins s a m) {st : Strand P} (hid : st.id = s) : Origins s a (m.setStrand st) := by
  intro x hx
  rcases setMem hx with rfl | old
  · exact Or.inr (Or.inl hid)
  · exact h x old

theorem append (h : Origins s a m) {new : Strand P} (e : n.strands = m.strands ++ [new])
    (child : ∃ k, new.id = a.originOf s ++ [k]) : Origins s a n := by
  intro x hx
  rw [e] at hx
  rcases List.mem_append.mp hx with old | added
  · exact h x old
  · obtain rfl := List.mem_singleton.mp added
    exact Or.inr (Or.inr child)

theorem launch {y o : StrandId} (ho : a.originOf s = o) (site : Nat) (cells : List Cell)
    (r : StrandReach) : ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Origins s a m → Origins s a (startMembers m y o site cells r i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [startMembers_cons]
    refine launch ho site cells r rest _ (i + 1) ?_
    obtain ⟨new, e, hid⟩ := OwnStep.startNext_strands m y o site cells r i entry args
    exact h.append e ⟨(m.counts o).started, by rw [hid, ho]⟩

/-- A retry can discard private strands. Every surviving record other
than the returning caller still comes from the pre-return machine. -/
theorem guardReturn (h : Origins s a m) {st : Strand P} {g : GuardAttempt P}
    {order : List StrandId} {eff es : List Effect} (hid : st.id = s)
    (ok : finishGuard order eff m st g = .next n es) : Origins s a n := by
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads _
    have cut : Origins s a (({ m with store := m.store.setRoot g.result none } :
        Machine P).emit st.id (g.resultEvents reads)) :=
      h.same (Machine.emit_strands _ _ _)
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      refine Origins.set ?_ ?_
      · exact cut.same (Machine.emit_strands _ _ _)
      · exact hid
    · split at ok
      · cases ok
        refine Origins.set ?_ ?_
        · intro x hx
          exact cut x (List.mem_filter.mp hx).1
        · exact hid
      · cases ok

end Origins

theorem originsWalk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Origins (P := P) s) where
  pending := by
    intro a n x st p es h hs ok hid hp hfr hsteps hm same
    cases p with
    | release q w =>
      cases hr : Kernel.release w a st.id q with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨v, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact (h.same (release_strands hr)).set hid
    | endOfLife o rcv =>
      cases hr : endOfLife a st.id o rcv with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨v, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact (h.same (endOfLife_strands hr)).set hid
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        exact (h.same (by rw [Machine.dropActivation_strands, Machine.emit_strands])).set hid
  row := fun h _ _ => h.same (by rw [Machine.noteClaims_strands, Machine.emit_strands])
  set := fun h _ hid _ _ _ _ _ _ => h.set hid
  emit := fun h _ _ => h.same (Machine.emit_strands _ _ _)
  ended := fun h => h.same rfl
  drop := fun h _ _ => h.same rfl
  write := fun h ok _ => h.same (lifecycleWrite_strands ok)
  counts := fun h _ _ _ _ => h.same rfl
  guardReturn := fun h _ hid _ _ _ _ _ _ _ _ _ _ _ ok => h.guardReturn hid ok
  call := fun h _ _ => h.same (by rw [OwnStep.setCounts_strands, Machine.emit_strands] <;> rfl)
  start := by
    intro a m y o entry args dest walk h ho hx source
    refine h.append
      (new := { id := o ++ [(m.counts o).started],
                frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                             origin := o ++ [(m.counts o).started] }],
                resultTo := dest, resultRelease := walk }) ?_ ⟨(m.counts o).started, by rw [ho]⟩
    rw [Machine.emit_strands, OwnStep.setCounts_strands] <;> rfl
  launch := fun h ho _ => Origins.launch ho _ _ _ _ _ _ h
  inOrder := fun h _ _ => h.same (OwnStep.inOrderMembers_strands _ _ _ _ _)
  create := fun h _ ok _ _ _ => h.same (by rw [OwnStep.setCounts_strands, create_strands ok])
  share := fun h ok _ _ => h.same (OwnStep.share_strands ok)
  close := fun h ok _ hid _ _ _ _ _ _ _ _ => (h.same (OwnStep.close_strands ok)).set hid
  begin := fun h ok _ => h.same (OwnStep.begin_strands ok)
  complete := fun h ok _ hid _ _ _ _ _ _ => (h.same (OwnStep.complete_strands _ ok)).set hid
  reduce := fun h ok _ => h.same (OwnStep.reduceCells_strands _ ok)
  results := fun h ok _ => h.same (OwnStep.joinResults_strands _ ok)
  commit := fun h => h.same rfl
  note := fun h => h.same rfl

theorem originsHost (s : StrandId) : HostWalk s (Origins (P := P) s) where
  mark := fun h => h.same rfl
  produced := fun {_ _ x _} _ h get _ _ => by
    intro y hy
    rcases setMem hy with rfl | old
    · exact Or.inr (Or.inl (strand?_id get : x.id = s))
    · exact h y old
  hostEnded := fun h => h.same rfl

/-- Every strand after a step was there before, is the record of the
step's strand, or is a child of the step's running origin. -/
theorem newStrands [Code C P] {c : C} {env : Env} {u v : Machine P} {src : StepSource}
    (step : stepAt c env u src = some v) :
    ∀ x ∈ v.strands, x ∈ u.strands ∨ x.id = src.concerns ∨
      ∃ k, x.id = u.originOf src.concerns ++ [k] :=
  StepWalk.source (originsWalk c env src.concerns) (originsHost src.concerns)
    (fun _ hx => Or.inl hx) step

end JoinWrites
end Kernel
