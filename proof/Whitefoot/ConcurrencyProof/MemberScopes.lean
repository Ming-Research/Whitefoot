module

public import Whitefoot.ConcurrencyProof.MemberSteps
public import Whitefoot.ConcurrencyProof.MembersNeverWait
public import Whitefoot.ConcurrencyProof.Separation
public import Whitefoot.ConcurrencyProof.StrandOrder

/-! # What a member's step and a step outside the member name of each other (#1959)

Each binding a step names, but at an access, belongs to an activation of the
origin its strand runs in or of a child of it, and so does each activation it
begins, ends, leaves, drops or joins (`Names`). A member's strand and the
origin of a strand outside the member stand on two sides of the member's id
(`Beside`), so neither names a scope of the other.

An access of the member may reach a binding above the member's site. The
context whose execution holds that activation is then the one the site's
starters wait in, up to the member (`above`): it is waiting itself, and takes
no step beside the member's, or the activation belongs to a context apart,
which the member's accesses do not reach (`startedStrandIsolated`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.MemberSpares

open Lineage

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain}
  {last m n u v : Machine P} {a b o p x y z : StrandId} {src : StepSource} {st : Strand P}

/-- The premises of the rearrangement at each machine of the executions under
one choice of sites and orders. -/
def Facts (Q : Type) (c : C) (env : Env) (J : Judges Q) (T : CellDomain) : Prop :=
  ∀ m : Machine P, Reaches c env (Machine.start c) m →
    ∃ (V : Views Q) (den : Denotes Q), MemberFacts c env J V den T m

/-! ## Strands about a step -/

/-- An origin that is not at or below `z` and is not the origin that started
`z` has no child at or below `z`. -/
theorem outside {j i : Nat} (apart : ¬ p ++ [j] <+: o) (other : o ≠ p) (h : x <+: o ++ [i]) :
    ¬ p ++ [j] <+: x := by
  intro pre
  rcases lastChild (chain pre h) with sub | eq
  · exact apart sub
  · exact other (sameEdge eq).1.symm

theorem preserves (facts : Facts (P := P) Q c env J T) (reach : Reaches c env (Machine.start c) m)
    (running : m.ended = none) : Preserves c env m := by
  obtain ⟨V, den, here⟩ := facts m reach
  apply preservesOfRows here.faithful.stayLocal running
  intro u v t turn mode pending run
  exact turn.row here.faithful.stayLocal here.faithful.sites here.permitted (controls c env running)
    mode pending run

theorem stateOf (facts : Facts (P := P) Q c env J T) (reach : Reaches c env (Machine.start c) m)
    (running : m.ended = none) : Lineage.State c env m m :=
  (preserves facts reach running).state ⟨reach, .refl m⟩

/-- A step other than the host's termination is one of a strand that is
there. -/
theorem stepsThere (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (strand : src ≠ .terminate) : Present u src.concerns := by
  rcases StrandOrigins.moved (FrameStep.inv_reaches reach (FrameStep.inv_start c))
    (StrandOrigins.everyone reach) step with host | ⟨r, _, look, _⟩
  · exact absurd host strand
  · exact ⟨r, look⟩

/-- A strand that is there after a step was there before it, or is a child of
the origin the step's strand runs in. -/
theorem wasThere (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (strand : src ≠ .terminate) (h : Present v x) :
    Present u x ∨ ∃ i, x = u.originOf src.concerns ++ [i] := by
  by_cases same : x = src.concerns
  · rw [same]
    exact .inl (stepsThere reach step strand)
  · rcases StrandOrigins.moved (FrameStep.inv_reaches reach (FrameStep.inv_start c))
      (StrandOrigins.everyone reach) step with host | ⟨_, _, _, moved⟩
    · exact absurd host strand
    · obtain ⟨r, look⟩ := h
      rcases moved.others x r same look with old | ⟨_, j, _, eq⟩
      · exact .inl ⟨r, old⟩
      · exact .inr ⟨j, eq⟩

/-- A strand that waits at a join of a strand that has not completed takes no
step. -/
theorem stuck (facts : Facts (P := P) Q c env J T) (strand : src ≠ .terminate)
    (reach : Reaches c env (Machine.start c) u) (running : u.ended = none)
    (get : u.strand? src.concerns = some st) (pending : st.pending = []) {js : List StrandId}
    {cells : List Cell} {next : P} (mode : st.mode = .joining js cells next) (child : x ∈ js)
    (active : Active u x) : stepAt c env u src = none := by
  cases step : stepAt c env u src with
  | none => rfl
  | some v =>
    exfalso
    cases ended : v.ended with
    | none =>
      have after := reach.tail step
      have steps := preserves facts after ended
      have adv := steps u v src reach step (.refl _)
        (steps.state ⟨reach, .step _ _ _ _ step (.refl _)⟩)
      obtain ⟨t, look, _, clear⟩ := adv.stepping
      cases Option.some.inj (get.symm.trans look)
      exact clear js cells next mode pending x child active
    | some w =>
      rcases endsOnlyByItsSource C P c env u v src step running (by rw [ended]; exact Option.some_ne_none w)
        with rfl | ⟨s, _, _, rfl, ⟨t, _, _, _, look, _, runs, _⟩, _⟩
      · exact strand rfl
      · cases Option.some.inj (get.symm.trans look)
        rw [mode] at runs
        cases runs

/-! ## What a step names -/

/-- Beside a step from `u` of a strand that runs in origin `o`, the origin of
an activation the step begins, ends, leaves, drops or joins: `o` itself, or a
child of it that is no strand still running at `u`. -/
def Edge (u : Machine P) (o x : StrandId) : Prop :=
  x = o ∨ (∃ i, x = o ++ [i]) ∧ ¬ Active u x

theorem Edge.near (h : Edge u o x) : ∃ i, x <+: o ++ [i] := by
  rcases h with rfl | ⟨⟨i, rfl⟩, _⟩
  · exact ⟨0, [0], rfl⟩
  · exact ⟨i, self _⟩

theorem Edge.under (h : Edge u o x) : o <+: x := by
  rcases h with rfl | ⟨⟨i, rfl⟩, _⟩
  · exact self _
  · exact ⟨[i], rfl⟩

/-- What the step from `u` to `v` of strand `s` names: the activations it
touches as a whole, and what its events name. -/
structure Names (u v : Machine P) (s : StrandId) : Prop where
  acts : ∀ act ∈ u.stepActs v s, Edge u (u.originOf s) act.1
  trace : ∃ ids, Trace Any (u.originOf s) ids u v ∧
    ∀ x ∈ ids, (∃ i, x = u.originOf s ++ [i]) ∧ ¬ Active u x

private theorem touched {s : StrandId} (state : Lineage.State c env last u) (get : u.strand? s = some st)
    (changed : ∀ act : ActId, (act ∈ u.store.acts ↔ act ∈ v.store.acts) ∨ Edge u (u.originOf s) act.1)
    (clear : ∀ js cells next, st.mode = .joining js cells next → st.pending = [] → Clear u js) :
    ∀ act ∈ u.stepActs v s, Edge u (u.originOf s) act.1 := by
  intro act mem
  have origin : u.originOf s = st.origin := by simp only [Machine.originOf, get]
  have ok := state.get get
  unfold Machine.stepActs at mem
  rw [get] at mem
  rcases List.mem_append.mp mem with diff | own
  · obtain ⟨_, ne⟩ := List.mem_filter.mp diff
    rcases changed act with same | edge
    · have eq : u.store.acts.contains act = v.store.acts.contains act := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
        exact same
      rw [eq] at ne
      simp at ne
    · exact edge
  · rw [origin]
    cases pend : st.pending with
    | cons q qs =>
      cases q with
      | drop gone =>
        simp only [pend, List.mem_singleton] at own
        subst own
        exact .inl (ok.pending (.drop act) (by rw [pend]; exact List.mem_cons_self)).1
      | _ => simp [pend] at own
    | nil =>
      cases mode : st.mode with
      | joining js cells next =>
        simp only [pend, mode, List.mem_map] at own
        obtain ⟨j, hj, rfl⟩ := own
        exact .inr ⟨((ok.joining _ _ _ mode).1 j hj).2, clear _ _ _ mode pend j hj⟩
      | run =>
        cases frames : st.frames with
        | nil => simp [pend, mode, frames] at own
        | cons f fs =>
          simp only [pend, mode, frames] at own
          have only : ∀ stays : Bool, act ∈ (if stays then [] else [f.act]) → act = f.act := by
            intro stays mem
            cases stays
            · simpa using mem
            · simp at mem
          have home := (ok.stack.frame f (by rw [frames]; exact List.mem_cons_self)).origin
          exact .inl (by rw [only _ own, home, Strand.origin, frames])
      | _ => simp [pend, mode] at own

/-- Every step but the host's termination names what is its own. -/
theorem names (facts : Facts (P := P) Q c env J T) (strand : src ≠ .terminate)
    (reach : Reaches c env (Machine.start c) u) (running : u.ended = none)
    (step : stepAt c env u src = some v) : Names u v src.concerns := by
  have after := reach.tail step
  cases ended : v.ended with
  | none =>
    have steps := preserves facts after ended
    have state := steps.state ⟨reach, .step _ _ _ _ step (.refl _)⟩
    have adv := steps u v src reach step (.refl _) state
    obtain ⟨ids, made, changes, kids, clear⟩ := adv.locality
    obtain ⟨t, look, _, waits⟩ := adv.stepping
    refine ⟨touched state look ?_ waits, ids, made, fun x hx => ⟨(kids x hx).2, clear x hx⟩⟩
    intro act
    rcases changes act with same | own | child | ⟨len, fresh⟩
    · exact .inl same
    · exact .inr (.inl own)
    · exact .inr (.inr ⟨(kids _ child).2, clear _ child⟩)
    · exact .inr (.inr ⟨fresh.child, fun active => (state.used active.present).excludes fresh (self _)⟩)
  | some w =>
    have done : v.ended ≠ none := by rw [ended]; exact Option.some_ne_none w
    have state := stateOf facts reach running
    obtain ⟨V, den, here⟩ := facts v after
    obtain ⟨made, acts⟩ := StrandOrder.trace_end reach step running done state here.faithful.stayLocal
    obtain ⟨t, look⟩ := stepsThere reach step strand
    refine ⟨touched state look (fun act => .inl (by rw [acts])) ?_, [], made, fun x hx => by cases hx⟩
    intro js cells next mode pending x child active
    rw [stuck facts strand reach running look pending mode child active] at step
    cases step

/-- The activation of a binding an event names is not below the children of
the origin its strand runs in. -/
theorem Names.near {s : StrandId} (h : Names u v s) {e : Event} (mem : e ∈ stepEvents u v) {act : ActId}
    {name : String} (names : e.names (.binding act name)) : ∃ i, act.1 <+: u.originOf s ++ [i] := by
  obtain ⟨ids, made, kids⟩ := h.trace
  rcases made.events mem with fine | ⟨act', name', _, _, kind, above, _⟩
  case inr =>
    unfold Event.names at names
    rw [kind] at names
    cases names
    exact ⟨0, chain above ⟨[0], rfl⟩⟩
  unfold Event.names at names
  split at names
  · rename_i acc kind
    rw [kind] at fine
    rcases fine with own | ⟨x, hx, below⟩
    · exact ⟨0, chain (own _ _ names) ⟨[0], rfl⟩⟩
    · obtain ⟨⟨i, eq⟩, _⟩ := kids x hx
      exact ⟨i, eq ▸ below _ _ names⟩
  · rename_i kind
    rw [kind] at fine
    rcases (fine act name names).1 with own | ⟨⟨i, eq⟩, _⟩
    · exact ⟨0, own ▸ ⟨[0], rfl⟩⟩
    · exact ⟨i, eq ▸ self _⟩
  · rename_i kind
    rw [kind] at fine
    obtain ⟨act', _, eq, home⟩ := fine _ names
    cases eq
    rcases home with own | child
    · exact ⟨0, own ▸ ⟨[0], rfl⟩⟩
    · obtain ⟨⟨i, eq⟩, _⟩ := kids _ child
      exact ⟨i, eq ▸ self _⟩
  · cases names

/-- Where a step's event names a binding, an access of the step does, or the
binding is of its strand's origin or of a child of that. -/
theorem Names.own {s : StrandId} (h : Names u v s) {e : Event} (mem : e ∈ stepEvents u v) {act : ActId}
    {name : String} (names : e.names (.binding act name)) :
    (∃ d ∈ stepEvents u v, ∃ acc, d.kind = .access acc ∧ acc.place.root = .binding act name) ∨
      u.originOf s <+: act.1 := by
  obtain ⟨ids, made, kids⟩ := h.trace
  rcases made.events mem with fine | ⟨act', name', _, _, kind, _, _, d, there, acc, access, root⟩
  case inr =>
    unfold Event.names at names
    rw [kind] at names
    cases names
    exact .inl ⟨d, there, acc, access, root⟩
  unfold Event.names at names
  split at names
  · rename_i acc kind
    exact .inl ⟨e, mem, acc, kind, names⟩
  · rename_i kind
    rw [kind] at fine
    rcases (fine act name names).1 with own | ⟨⟨i, eq⟩, _⟩
    · exact .inr (own ▸ self _)
    · exact .inr ⟨[i], eq.symm⟩
  · rename_i kind
    rw [kind] at fine
    obtain ⟨act', _, eq, home⟩ := fine _ names
    cases eq
    rcases home with own | child
    · exact .inr (own ▸ self _)
    · obtain ⟨⟨i, eq⟩, _⟩ := kids _ child
      exact .inr ⟨[i], eq.symm⟩
  · cases names

/-- A root whose scope a step ends is a binding of an activation the step may
touch as a whole. -/
theorem Names.scope {s : StrandId} (h : Names u v s) {e : Event} (mem : e ∈ stepEvents u v)
    {rs : List Root} (kind : e.kind = .scopeEnd rs) {r : Root} (hr : r ∈ rs) :
    ∃ (act : ActId) (name : String), r = .binding act name ∧ Edge u (u.originOf s) act.1 := by
  obtain ⟨ids, made, kids⟩ := h.trace
  have fine := made.kind mem fun _ _ _ h => by rw [kind] at h; cases h
  rw [kind] at fine
  obtain ⟨act, name, eq, home⟩ := fine r hr
  exact ⟨act, name, eq, home.imp id (kids _)⟩

/-- A step starts and joins children of the origin its strand runs in. -/
theorem Names.children {s : StrandId} (h : Names u v s) {e : Event} (mem : e ∈ stepEvents u v)
    (kind : e.kind = .start x ∨ e.kind = .join x) : ∃ i, x = u.originOf s ++ [i] := by
  obtain ⟨ids, made, kids⟩ := h.trace
  have fine := made.kind mem fun _ _ _ h => by rcases kind with kind | kind <;> rw [kind] at h <;> cases h
  rcases kind with kind | kind
  · rw [kind] at fine
    exact fine.1
  · rw [kind] at fine
    exact (kids x fine).1

theorem rebinds_names {e : Event} {r : Root} (h : e.rebinds r) : e.names r := by
  unfold Event.rebinds at h
  unfold Event.names
  split at h
  · rename_i kind
    rw [kind]
    show _ = r
    rw [h.2]
  · rename_i kind
    rw [kind]
    exact h
  · cases h

/-! ## The strands above a member -/

/-- Strand `y` waits at a join of a strand that `z` is at or below and that
has not completed. -/
def Waits (m : Machine P) (y z : StrandId) : Prop :=
  ∃ (r : Strand P) (js : List StrandId) (cells : List Cell) (next : P) (w : StrandId),
    m.strand? y = some r ∧ r.pending = [] ∧ r.mode = .joining js cells next ∧ w ∈ js ∧ Active m w ∧ w <+: z

/-- Below the context a running strand belongs to, each strand above it
waits. -/
theorem above (state : Lineage.State c env last m) (t : Strand P) (get : m.strand? t.id = some t)
    (live : t.completed = false) :
    ∃ x, IsContext m x ∧ Active m x ∧ x <+: t.id ∧
      ∀ y, Present m y → x <+: y → y <+: t.id → y = t.id ∨ Waits m y t.id := by
  refine state.climb (fun t => ∃ x, IsContext m x ∧ Active m x ∧ x <+: t.id ∧
    ∀ y, Present m y → x <+: y → y <+: t.id → y = t.id ∨ Waits m y t.id) ?_ ?_ t get live
  · intro t get live context
    exact ⟨t.id, ⟨t, get, context⟩, ⟨t, get, live⟩, self _, fun _ _ below pre =>
      .inl (equal pre (lengthLe below))⟩
  · intro t get live _ b parent ids _ _ wait ⟨x, context, active, pre, rest⟩
    have ok := state.get wait.lookup
    have edge := wait.edge ok
    have up := (wait.above ok).1
    refine ⟨x, context, active, chain pre up, fun y hy below sub => ?_⟩
    rcases edge.parent ok.owner hy sub with under | eq
    · right
      rcases rest y hy below under with same | ⟨r, js, cells, next, w, look, pend, mode, hw, alive, prior⟩
      · exact ⟨parent, ids, b.cells, b.next, t.id, by rw [same]; exact wait.atParent, wait.pending,
          wait.mode, wait.listed, ⟨t, get, live⟩, self _⟩
      · exact ⟨r, js, cells, next, w, look, pend, mode, hw, alive, chain prior up⟩
    · exact .inl eq

/-- How the two strands of a pair stand at `m`: `z` is the strand of a member
started in origin `p` that has not completed; `a` is at or below it; and `b`
runs in an origin that is not at or below it and is not `p`. -/
structure Beside (m : Machine P) (p z a b : StrandId) : Prop where
  edge : ∃ j, z = p ++ [j]
  member : ∃ st, m.strand? z = some st ∧ st.member = true ∧ st.completed = false
  below : z <+: a
  there : Present m b
  outside : ¬ z <+: m.originOf b
  other : m.originOf b ≠ p

theorem Beside.apart (h : Beside m p z a b) {i : Nat} (near : x <+: m.originOf b ++ [i]) : ¬ z <+: x := by
  obtain ⟨j, rfl⟩ := h.edge
  exact MemberSpares.outside h.outside h.other near

/-- The member's accesses reach no binding of an activation that the step
beside it touches as a whole, as long as the strand of that step does not
wait. -/
theorem Beside.reaches (h : Beside m p z a b) (state : Lineage.State c env last m)
    (contexts : ∀ x, IsContext m x → IsContext last x) (reach : Reaches c env (Machine.start c) last)
    (rows : RowsStayLocalIn c env last) (values : StartArgsAreValues c) (free : ¬ Waits m b z)
    {e : Event} {acc : Access} {act : ActId} {name : String} (mem : e ∈ last.trace.toList)
    (made : e.strand = a) (kind : e.kind = .access acc) (root : acc.place.root = .binding act name)
    (near : act.1 <+: y) (over : z <+: y) (edge : Edge m (m.originOf b) act.1) : False := by
  obtain ⟨j, zeq⟩ := h.edge
  obtain ⟨t, look, _, live⟩ := h.member
  have idt : t.id = z := foundId look
  have apart : ¬ z <+: act.1 := by
    obtain ⟨i, sub⟩ := edge.near
    exact h.apart sub
  have below : act.1 <+: p := by
    rcases List.prefix_or_prefix_of_prefix near over with sub | sub
    · rw [zeq] at sub
      rcases lastChild sub with done | same
      · exact done
      · exact absurd (by rw [zeq, same]; exact self _) apart
    · exact absurd sub apart
  obtain ⟨r, there⟩ := h.there
  have own : Owner m b (m.originOf b) := by
    have := (state.get there).owner
    rw [foundId there] at this
    simpa only [Machine.originOf, there] using this
  have up : b <+: z := by
    rw [zeq]
    exact chain (chain (chain own.under edge.under) below) ⟨[j], rfl⟩
  obtain ⟨x, context, active, pre, rest⟩ := above state t (lookupSelf look) live
  rw [idt] at pre rest
  have no : ¬ x <+: b := by
    intro sub
    rcases rest b h.there sub up with same | waits
    · exact h.outside (same ▸ own.under)
    · exact free waits
  have ne : x ≠ [] := by
    rintro rfl
    exact no List.nil_prefix
  have hit : x <+: act.1 :=
    (startedStrandIsolated C P c env last values reach rows x e acc act.1 act.2 name ne (contexts x context)
      mem kind root).mp (by rw [made]; exact chain pre h.below)
  rcases edge with same | ⟨⟨i, eq⟩, dead⟩
  · exact no (own.longest x active.present (same ▸ hit))
  · rcases lastChild (eq ▸ hit) with sub | same
    · exact no (own.longest x active.present sub)
    · exact dead (by rw [eq, ← same]; exact active)

/-! ## The two labels -/

/-- A strand at or below a member's is a member's. -/
theorem memberBelow {k : MemberKey} (state : Lineage.State c env last u) (taken : Taken u z k)
    (get : u.strand? a = some st) (below : z <+: a) : st.member = true := by
  cases member : st.member with
  | true => rfl
  | false =>
    obtain ⟨t, look, marked⟩ := state.taken z k taken
    obtain ⟨t', look', context⟩ := state.contexts st (lookupSelf get) member z ⟨t, look⟩
      (by rw [foundId get]; exact below)
    cases Option.some.inj (look.symm.trans look')
    rw [marked] at context
    cases context

variable {ua va ub vb : Machine P} {sa sb : StepSource}

/-- What the two steps' labels spare each other, given what the step outside
reads of a guard and what the member's accesses reach: the first runs from
`ua`, where its strand is a member's, and the second from `ub`. -/
theorem spares {j : Nat} (na : Names ua va sa.concerns) (nb : Names ub vb sb.concerns)
    (strand : sa ≠ .terminate) (step : stepAt c env ua sa = some va)
    (get : ua.strand? sa.concerns = some st) (ok : Sound ua st) (member : st.member = true)
    (belowA : p ++ [j] <+: sa.concerns) (belowO : p ++ [j] <+: ua.originOf sa.concerns)
    (apart : ¬ p ++ [j] <+: ub.originOf sb.concerns) (other : ub.originOf sb.concerns ≠ p)
    (owner : sb.concerns <+: ub.originOf sb.concerns)
    (accesses : ∀ e ∈ stepEvents ua va, ∀ acc act name, e.kind = .access acc →
      acc.place.root = .binding act name → Edge ub (ub.originOf sb.concerns) act.1 → False)
    (reads : ∀ g, (stepLabelOf ub vb sb).guard = some g → ∀ r ∈ g.reads, Local (ub.originOf sb.concerns) r.place)
    (keeps : ∀ g, (stepLabelOf ub vb sb).guard = some g → ∀ e ∈ stepEvents ua va, g.Keeps e) :
    (drainedLabelOf ub vb sb).beforeEnd.Spares (drainedLabelOf ua va sa).toStepLabel ∧
      (drainedLabelOf ua va sa).Spares (drainedLabelOf ub vb sb).toStepLabel := by
  have calm : ∀ o h seen next, st.mode ≠ .atomic o h seen next := by
    intro o h seen next mode
    have := (ok.atomic _ _ _ _ mode).1
    rw [member] at this
    cases this
  have unguarded : (stepLabelOf ua va sa).guard = none := by
    cases sa with
    | strand s =>
      show ua.guardReads s = none
      have get : ua.strand? s = some st := get
      unfold Machine.guardReads
      rw [get]
      dsimp only
      split
      · rename_i mode
        exact absurd mode (calm _ _ _ _)
      · rfl
    | _ => rfl
  have scopes : ∀ act : ActId, Edge ua (ua.originOf sa.concerns) act.1 →
      ∀ e ∈ stepEvents ub vb, ∀ name, ¬ e.names (.binding act name) := by
    intro act edge e he name named
    obtain ⟨i, near⟩ := nb.near he named
    exact outside apart other near (chain belowO edge.under)
  have back : ∀ act : ActId, Edge ub (ub.originOf sb.concerns) act.1 →
      ∀ e ∈ stepEvents ua va, ∀ name, ¬ e.names (.binding act name) := by
    intro act edge e he name named
    rcases na.own he named with ⟨d, there, acc, kind, root⟩ | under
    · exact accesses d there acc act name kind root edge
    · obtain ⟨i, near⟩ := edge.near
      exact outside apart other near (chain belowO under)
  refine ⟨⟨fun g some => ?_, fun e he => ?_⟩, fun g some r hr act touched name root => ?_, fun e he => ?_⟩
  · have none : (stepLabelOf ua va sa).guard = Option.some g := some
    rw [unguarded] at none
    cases none
  · obtain ⟨he, open'⟩ := List.mem_filter.mp he
    have he : e ∈ stepEvents ub vb := he
    have child : ¬ (e.kind = .start sa.concerns ∨ e.kind = .join sa.concerns) := by
      intro kind
      obtain ⟨i, eq⟩ := nb.children he kind
      exact outside (i := i) apart other (by rw [← eq]; exact self _) belowA
    refine ⟨fun h => child (.inl h), fun h => child (.inr h), by simpa using open', ?_, ?_, ?_⟩
    · intro g some
      have none : (stepLabelOf ua va sa).guard = Option.some g := some
      rw [unguarded] at none
      cases none
    · intro act touched
      exact scopes act (na.acts act touched) e he
    · intro e' he' rs kind r hr again
      obtain ⟨act, name, rfl, edge⟩ := na.scope he' kind hr
      exact scopes act edge e he name (rebinds_names again)
  · have near : act.1 <+: ub.originOf sb.concerns := reads g some r hr act name root
    exact apart (chain (chain belowO (na.acts act touched).under) near)
  · have he : e ∈ stepEvents ua va := he
    have child : ¬ (e.kind = .start sb.concerns ∨ e.kind = .join sb.concerns) := by
      intro kind
      obtain ⟨i, eq⟩ := na.children he kind
      exact apart (chain (chain belowO ⟨[i], eq.symm⟩) owner)
    refine ⟨fun h => child (.inl h), fun h => child (.inr h), ?_, fun g some => keeps g some e he,
      fun act touched => back act (nb.acts act touched) e he, ?_⟩
    · have fits := StepEvents.fitting strand step get he
      cases kind : e.kind with
      | ended =>
        rw [kind] at fits
        rcases fits with root | context
        · rw [root] at belowA
          have := lengthLe belowA
          simp at this
        · rw [member] at context
          cases context
      | hostTermination w =>
        rw [kind] at fits
        cases fits
      | _ => simp [Event.ending, kind]
    · intro e' he' rs kind r hr again
      obtain ⟨act, name, rfl, edge⟩ := nb.scope he' kind hr
      exact back act edge e he name (rebinds_names again)

end Kernel.MemberSpares
