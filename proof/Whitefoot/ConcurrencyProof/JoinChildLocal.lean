import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.JoinLaunch
import Whitefoot.ConcurrencyProof.JoinWrites
import Whitefoot.ConcurrencyProof.MemberOrdinaryControl

/-! # The locality of the references of a child's isolated run (#1596)

The shared statement is `MemberChildLocal` in
`ConcurrencyLemmas.lean`, a premise of `memberJoinInputs_of` in
`JoinInputs.lean`.

A child's isolated run from the actual launch takes only steps whose rows
`SoloRow` describes. The run starts no context, joins no strand and makes
no host call that waits, so every row's places stay within the starter's
context [WAIT-3]. The proof walks that run with the invariants the actual
execution keeps (`Ordinary.State`), against the machine that has no strand
at or under the child. A context of the actual endpoint that is not under
the child is a context of that machine, and the child's own storage is on
the child's side of every one of its contexts.
-/

namespace Kernel
namespace ChildLocal

open Ordinary

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : Place → Owned → Prop}

/-! ## The machine without the child's strands -/

/-- The machine with every strand at or under `z` removed. -/
def below (z : StrandId) (m : Machine P) : Machine P :=
  { m with strands := m.strands.filter fun t => !z.isPrefixOf t.id }

theorem find_below (z : StrandId) (l : List (Strand P)) (x : StrandId) :
    (l.filter fun t => !z.isPrefixOf t.id).find? (·.id == x) =
      if z.isPrefixOf x = true then none else l.find? (·.id == x) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    by_cases hx : t.id = x
    · subst hx
      by_cases hz : z.isPrefixOf t.id = true
      · simp [hz, ih]
      · simp [hz]
    · have hne : (t.id == x) = false := by simpa using hx
      by_cases hp : z.isPrefixOf t.id = true
      · simp [hp, ih, hne]
      · simp [hp, ih, hne]

theorem strand_below (z : StrandId) (m : Machine P) (x : StrandId) :
    (below z m).strand? x = if z.isPrefixOf x = true then none else m.strand? x :=
  find_below z m.strands x

theorem isContext_below {z x : StrandId} {m : Machine P} :
    IsContext (below z m) x ↔ IsContext m x ∧ ¬ z <+: x := by
  unfold IsContext
  rw [strand_below]
  by_cases h : z.isPrefixOf x = true
  · have p : z <+: x := List.isPrefixOf_iff_prefix.mp h
    simp [h, p]
  · have p : ¬ z <+: x := fun p => h (List.isPrefixOf_iff_prefix.mpr p)
    simp [h, p]

/-! ## The invariants at the launch, on the actual path -/

private theorem along {m : Machine P} (adv : Ordinary.Advances c env m) (r : Machine P)
    (compat : ∀ t, PassesThrough c env m t → Ordinary.Compatible r t)
    {u v : Machine P} (pre : Reaches c env (Machine.start c) u) (path : Reaches c env u v)
    (post : Reaches c env v m) (start : Ordinary.State r u) :
    Ordinary.State r v ∧ Ordinary.Keeps u v := by
  induction path with
  | refl => exact ⟨start, .refl⟩
  | step a b d src step tail ih =>
    have reach := pre.tail step
    have suffix := appendPath tail post
    have one := adv r a b src pre step suffix start (compat b ⟨reach, suffix⟩)
    obtain ⟨last, keep⟩ := ih reach post one.state
    exact ⟨last, one.keeps.trans keep⟩

/-- The invariants against `r`, at a machine of the actual path, when every
context of `r` is a context of the endpoint. -/
theorem launchState {m : Machine P} (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (r : Machine P) (hr : ∀ x, IsContext r x → IsContext m x) {u : Machine P}
    (pre : Reaches c env (Machine.start c) u) (post : Reaches c env u m) :
    Ordinary.State r u ∧ Ordinary.Compatible r u := by
  have adv := Ordinary.advances facts live
  have empty : ∀ t, PassesThrough c env m t → Ordinary.Compatible ({} : Machine P) t := by
    rintro t _ x k _ ⟨a, lookup, _⟩
    cases lookup
  have index : ∀ u : Machine P, Reaches c env (Machine.start c) u → Reaches c env u m →
      Ordinary.State ({} : Machine P) u :=
    fun u p q => (along adv {} empty (.refl _) p q (.initial _ _)).1
  have keep : ∀ a b : Machine P, Reaches c env (Machine.start c) a → Reaches c env a b →
      Reaches c env b m → Ordinary.Keeps a b :=
    fun a b p q r' => (along adv {} empty p q r' (index a p (appendPath q r'))).2
  have compat : ∀ t, PassesThrough c env m t → Ordinary.Compatible m t := by
    rintro t ⟨pre, post⟩ x k listed
    exact (index m facts.reached (.refl _)).index.apart x k
      ((keep t m pre post (.refl _)).members _ listed)
  have compatR : ∀ t, PassesThrough c env m t → Ordinary.Compatible r t :=
    fun t h x k listed ctx => compat t h x k listed (hr x ctx)
  exact ⟨(along adv r compatR (.refl _) pre post (.initial _ _)).1, compatR u ⟨pre, post⟩⟩

/-! ## Steps that read nothing the row did not name

A step's control and its owed cleanup write places the strand named and
read none. -/

/-- An event that is no read. -/
def NoRead : EvKind → Prop
  | .access a => a.writes = true
  | _ => True

/-- The trace grows by events none of which reads. -/
def Grown (l r : Array Event) : Prop :=
  ∃ more, r.toList = l.toList ++ more ∧ ∀ e ∈ more, NoRead e.kind

theorem Grown.refl {l : Array Event} : Grown l l := ⟨[], (List.append_nil _).symm, by simp⟩

theorem Grown.trans {l r t : Array Event} (h : Grown l r) (g : Grown r t) : Grown l t := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := g
  exact ⟨a ++ b, by rw [hb, ha, List.append_assoc],
    fun e he => (List.mem_append.mp he).elim (ea e) (eb e)⟩

theorem Grown.emit (m : Machine P) (s : StrandId) (ks : List EvKind) (ok : ∀ k ∈ ks, NoRead k) :
    Grown m.trace (m.emit s ks).trace := by
  unfold Machine.emit
  split
  · refine ⟨ks.map (fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)),
      by simp, ?_⟩
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact ok k hk
  · exact Grown.refl

theorem noRead_of_quiet {ks : List EvKind} (h : ∀ a, EvKind.access a ∉ ks) : ∀ k ∈ ks, NoRead k := by
  intro k hk
  cases k <;> first | trivial | exact (h _ hk).elim

theorem noRead_write (p : Place) : NoRead (.access { kind := .write, place := p }) := by
  simp [NoRead, Access.writes]

theorem noRead_consume (p : Place) : NoRead (.access { kind := .consume, place := p }) := by
  simp [NoRead, Access.writes]

theorem ofWrite_noRead (a : Access) (p : Place) (v : Held) (w : a.writes = true) :
    ∀ k ∈ EvKind.ofWrite a p v, NoRead k := by
  intro k hk
  unfold EvKind.ofWrite RowEvent.ofWrite at hk
  split at hk <;> simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, RowEvent.toEvKind] at hk
  · rcases hk with rfl | rfl
    · exact w
    · trivial
  · subst hk
    exact w

theorem emit_members (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).members = m.members := by
  unfold Machine.emit
  split <;> rfl

/-- Intermediate operations that neither read nor register members nor
change the strands. -/
structure Quiet (m n : Machine P) : Prop where
  trace : Grown m.trace n.trace
  strands : n.strands = m.strands
  members : n.members = m.members

namespace Quiet

variable {m n u : Machine P}

theorem refl : Quiet m m := ⟨Grown.refl, rfl, rfl⟩

theorem of_fields (t : n.trace = m.trace) (s : n.strands = m.strands)
    (mem : n.members = m.members) : Quiet m n :=
  ⟨by rw [t]; exact Grown.refl, s, mem⟩

theorem trans (a : Quiet m n) (b : Quiet n u) : Quiet m u :=
  ⟨a.trace.trans b.trace, b.strands.trans a.strands, b.members.trans a.members⟩

theorem emit (h : Quiet m n) {s : StrandId} {ks : List EvKind} (ok : ∀ k ∈ ks, NoRead k) :
    Quiet m (n.emit s ks) :=
  ⟨h.trace.trans (Grown.emit n s ks ok), (Machine.emit_strands n s ks).trans h.strands,
    (emit_members n s ks).trans h.members⟩

theorem count (h : Quiet m n) {o : StrandId} {k : Counts} : Quiet m (n.setCounts o k) :=
  ⟨h.trace, h.strands, h.members⟩

theorem drop (h : Quiet m n) {a : ActId} : Quiet m (n.dropActivation a) :=
  ⟨h.trace, h.strands, h.members⟩

end Quiet

/-- One operation of a step: it appends no read. -/
theorem write_quiet {m n : Machine P} {s : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s hs p v = .ok n) : Quiet m n := by
  unfold lifecycleWrite at h
  dsimp only at h
  split at h <;> cases h
  refine Quiet.emit ?_ (ofWrite_noRead { kind := .write, place := p } p v rfl)
  exact Quiet.of_fields rfl rfl rfl

theorem pairs_quiet {s : StrandId} {hs : List ObjId} {ws : List (Place × Held)} {m n : Machine P}
    (h : writePairs m s hs ws = .ok n) : Quiet m n := by
  induction ws generalizing m with
  | nil =>
    rw [writePairs] at h
    cases h
    exact Quiet.refl
  | cons x ws ih =>
    obtain ⟨p, v⟩ := x
    rw [writePairs] at h
    split at h
    · next u e => exact (write_quiet e).trans (ih h)
    · contradiction

/-- A last return adds at most the scope end of the activation it ends. -/
theorem lastReturn_quiet (m : Machine P) (s : StrandId) (act : ActId) :
    Quiet m (m.lastReturn s act) := by
  rcases Machine.lastReturn_cases m s act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact Quiet.refl
  · exact Quiet.drop (Quiet.emit Quiet.refl (noRead_of_quiet (JoinWrites.endQuiet _ _)))

theorem create_quiet {m n : Machine P} {s : StrandId} {hs : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (h : create m s hs o kind walk value dest = .ok n) : Quiet m n := by
  unfold create at h
  dsimp only at h
  refine Quiet.trans ?_ (write_quiet h)
  refine Quiet.emit ?_ ?_
  · exact Quiet.of_fields rfl rfl rfl
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · trivial
    · exact noRead_write _

theorem share_quiet {m n : Machine P} {s : StrandId} {hs : List ObjId} {o : ObjId} {dest : Place}
    (h : share m s hs o dest = .ok n) : Quiet m n := by
  unfold share at h
  split at h
  · split at h
    · refine Quiet.trans ?_ (write_quiet h)
      refine Quiet.emit ?_ (noRead_of_quiet ?_)
      · exact Quiet.of_fields rfl rfl rfl
      · simp
    · contradiction
  · contradiction

theorem endHandle_quiet {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {qs : List Pending} (h : endHandle m s o r = .ok (n, qs)) : Quiet m n := by
  unfold endHandle at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine Quiet.emit ?_ (noRead_of_quiet ?_)
        · exact Quiet.of_fields rfl rfl rfl
        · simp
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine Quiet.emit ?_ (noRead_of_quiet ?_)
        · exact Quiet.of_fields rfl rfl rfl
        · simp

theorem endHandles_quiet {s : StrandId} {os : List ObjId} {m n : Machine P} {qs : List Pending}
    (h : endHandles m s os = .ok (n, qs)) : Quiet m n := by
  induction os generalizing m n qs with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Quiet.refl
  | cons o os ih =>
    rw [endHandles] at h
    split at h
    · contradiction
    · next m' p e =>
      split at h
      · contradiction
      · next m'' q f =>
        cases h
        exact (endHandle_quiet e).trans (ih f)

theorem release_quiet {w : Owned → List ObjId} {m n : Machine P} {s : StrandId} {p : Place}
    {qs : List Pending} (h : release w m s p = .ok (n, qs)) : Quiet m n := by
  unfold release at h
  split at h
  · next value store _ _ =>
    have first : Quiet m (({ m with store } : Machine P).emit s
        [.access { kind := .consume, place := p }]) := by
      refine Quiet.emit ?_ ?_
      · exact Quiet.of_fields rfl rfl rfl
      · intro k hk
        simp only [List.mem_singleton] at hk
        subst hk
        exact noRead_consume _
    cases value with
    | ref =>
      cases h
      exact first
    | range =>
      cases h
      exact first
    | owned v =>
      refine first.trans (Quiet.trans ?_ (endHandles_quiet h))
      split
      · exact Quiet.refl
      · refine Quiet.emit Quiet.refl (noRead_of_quiet ?_)
        simp
  · contradiction

theorem life_quiet {m n : Machine P} {s : StrandId} {x : ObjId} {dest : Option Place}
    {ps : List Pending} (ok : endOfLife m s x dest = .ok (n, ps)) : Quiet m n := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob _
  split at ok <;> try contradiction
  have event : Quiet m ((m.setObj x { ob with live := false }).emit s [.endOfLife x dest.isSome]) := by
    refine Quiet.emit ?_ (noRead_of_quiet ?_)
    · exact Quiet.of_fields rfl rfl rfl
    · simp
  cases dest <;> simp only at ok
  · split at ok <;> try contradiction
    cases ok
    exact event
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    refine event.trans (Quiet.emit ?_ ?_)
    · exact Quiet.of_fields rfl rfl rfl
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact noRead_consume _
      · exact noRead_write _

/-- In-order members register members under the running origin. -/
theorem inOrder_members (o : StrandId) (site : Nat) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∀ x ∈ (inOrderMembers m o site i es).1.members, x ∈ m.members ∨ ∃ j, x.1 = o ++ [j]
  | [], _, _ => fun _ hx => Or.inl hx
  | (entry, args) :: rest, m, i => by
    intro x hx
    rw [inOrderMembers_cons] at hx
    rcases inOrder_members o site rest (inOrderNext m o site i args) (i + 1) x hx with h | h
    · have h' : x ∈ m.members ++ [(o ++ [(m.counts o).started],
          { origin := o, site, index := i, taken := false })] := h
      rcases List.mem_append.mp h' with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(m.counts o).started, by rw [List.mem_singleton.mp h]⟩
    · exact Or.inr h

/-- What a step's control leaves: no read, the same strands but the running
one replaced by a record of its identity and mode, and new members only
under the running origin. -/
structure Plain (M v : Machine P) (st : Strand P) (o : StrandId) : Prop where
  trace : Grown M.trace v.trace
  strands : ∀ x ∈ v.strands, x ∈ M.strands ∨ (x.id = st.id ∧ x.mode = st.mode)
  members : ∀ x ∈ v.members, x ∈ M.members ∨ ∃ i, x.1 = o ++ [i]

theorem Plain.ofQuiet {M Q : Machine P} {st X : Strand P} {o : StrandId} (q : Quiet M Q)
    (hi : X.id = st.id) (hm : X.mode = st.mode) : Plain M (Q.setStrand X) st o := by
  refine ⟨q.trace, fun x hx => ?_, fun x hx => ?_⟩
  · rcases JoinWrites.setMem hx with rfl | old
    · exact Or.inr ⟨hi, hm⟩
    · left
      rw [q.strands] at old
      exact old
  · left
    have h : x ∈ Q.members := hx
    rw [q.members] at h
    exact h

theorem Plain.ofQuiet' {M v : Machine P} {st : Strand P} {o : StrandId} (q : Quiet M v) :
    Plain M v st o := by
  refine ⟨q.trace, fun x hx => ?_, fun x hx => ?_⟩
  · left
    rw [q.strands] at hx
    exact hx
  · left
    rw [q.members] at hx
    exact hx

theorem inOrder_plain {M m : Machine P} (base : Quiet M m) (o : StrandId) (site k : Nat)
    (es : List (P × List (String × Held))) (s : StrandId) {ks : List EvKind}
    (ok : ∀ q ∈ ks, NoRead q) {st Y : Strand P} (hi : Y.id = st.id) (hm : Y.mode = st.mode) :
    Plain M (((inOrderMembers m o site k es).1.emit s ks).setStrand Y) st o := by
  obtain ⟨tr, sm, _⟩ := JoinWrites.inOrderSame m o site k es
  refine ⟨?_, ?_, ?_⟩
  · have e := Grown.emit (inOrderMembers m o site k es).1 s ks ok
    rw [tr] at e
    exact base.trace.trans e
  · intro x hx
    rcases JoinWrites.setMem hx with rfl | old
    · exact Or.inr ⟨hi, hm⟩
    · left
      rw [Machine.emit_strands, sm, base.strands] at old
      exact old
  · intro x hx
    have hx' : x ∈ (inOrderMembers m o site k es).1.members := by
      have h2 : x ∈ ((inOrderMembers m o site k es).1.emit s ks).members := hx
      rwa [emit_members] at h2
    rcases inOrder_members o site es m k x hx' with h | h
    · left
      rw [base.members] at h
      exact h
    · exact Or.inr h

/-- The control of a step that does not wait. -/
theorem ctlQuiet {M v : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff out : List Effect}
    (nov : ∀ o k, env.overlap o k = false) (nw : ctl.waits = false)
    (ne : ∀ k, ctl ≠ .atomicEnd k)
    (step : applyControl env M st f fs ctl accs eff = .next v out) :
    Plain M v st f.origin := by
  cases ctl
  case goto next =>
    simp only [applyControl] at step
    cases step
    exact Plain.ofQuiet Quiet.refl rfl rfl
  case call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    refine Plain.ofQuiet ?_ rfl rfl
    refine Quiet.count (Quiet.emit ?_ (noRead_of_quiet ?_))
    · exact Quiet.of_fields rfl rfl rfl
    · exact JoinWrites.bindQuiet _ _
  case ret results =>
    simp only [applyControl] at step
    cases fs with
    | nil =>
      repeat' (split at step <;> try (rename_i hc; simp at hc; done))
      all_goals first
        | (cases step; done)
        | (cases step
           refine Plain.ofQuiet' (Quiet.emit ?_ (noRead_of_quiet ?_))
           · exact Quiet.of_fields rfl rfl rfl
           · simp)
        | (rename_i hw
           cases step
           exact Plain.ofQuiet (write_quiet hw) rfl rfl)
        | (cases step
           exact Plain.ofQuiet Quiet.refl rfl rfl)
        | (cases step
           exact Plain.ofQuiet (lastReturn_quiet _ _ _) rfl rfl)
    | cons g rest =>
      simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at step
      generalize hw : writePairs _ _ _ _ = wr at step
      cases wr with
      | error =>
        dsimp only at step
        repeat' split at step
        all_goals cases step
      | ok v2 =>
        dsimp only at step
        have eq : v = v2.setStrand { st with frames := g :: rest } := by
          repeat' split at step
          all_goals first | (cases step; done) | (cases step; rfl)
        subst eq
        refine Plain.ofQuiet (Quiet.trans (Quiet.drop (Quiet.emit Quiet.refl ?_)) (pairs_quiet hw))
          rfl rfl
        exact noRead_of_quiet (JoinWrites.endQuiet _ _)
  case tail entry args rel =>
    simp only [applyControl] at step
    split at step
    · contradiction
    split at step
    · contradiction
    cases step
    refine Plain.ofQuiet ?_ rfl rfl
    refine Quiet.count (Quiet.emit ?_ (noRead_of_quiet ?_))
    · exact Quiet.of_fields rfl rfl rfl
    · exact JoinWrites.bindQuiet _ _
  case start => exact absurd nw (by simp [Control.waits])
  case join => exact absurd nw (by simp [Control.waits])
  case joinOne => exact absurd nw (by simp [Control.waits])
  case close => exact absurd nw (by simp [Control.waits])
  case atomicBegin => exact absurd nw (by simp [Control.waits])
  case endExecution => exact absurd nw (by simp [Control.waits])
  case atomicEnd next => exact absurd rfl (ne next)
  case overlap ms cells next =>
    simp only [applyControl] at step
    split at step
    · next hc => simp [nov] at hc
    · cases step
      exact inOrder_plain (Quiet.count Quiet.refl) _ _ 0 ms _
        (noRead_of_quiet (JoinWrites.flatQuiet fun x => by
          obtain ⟨g, _, args⟩ := x
          exact JoinWrites.bindQuiet _ _)) rfl rfl
  case create kind walk value dest next =>
    simp only [applyControl] at step
    split at step
    · next v2 e =>
      cases step
      exact Plain.ofQuiet (Quiet.count (create_quiet e)) rfl rfl
    · cases step
  case share obj dest next =>
    simp only [applyControl] at step
    split at step
    · next v2 e =>
      cases step
      exact Plain.ofQuiet (share_quiet e) rfl rfl
    · cases step
  case scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step
    · cases step
      refine Plain.ofQuiet ?_ rfl rfl
      split
      · exact Quiet.refl
      · refine Quiet.emit Quiet.refl (noRead_of_quiet ?_)
        simp
    · cases step
  case host fn args waits dest writes next =>
    have nw' : waits = false := nw
    simp only [applyControl] at step
    split at step
    · next hw => simp [nw'] at hw
    · split at step
      · cases step
      · next v2 e =>
        split at step
        · next v3 e' =>
          cases step
          refine Plain.ofQuiet (Quiet.trans (Quiet.trans
            (Quiet.emit (Quiet.count Quiet.refl) (noRead_of_quiet ?_)) (pairs_quiet e))
            (write_quiet e')) rfl rfl
          simp
        · cases step
  case input dest next =>
    simp only [applyControl] at step
    split at step
    · next v2 e =>
      cases step
      exact Plain.ofQuiet (Quiet.count (write_quiet e)) rfl rfl
    · cases step

/-- A step the strand owes. -/
theorem pendingQuiet {u v : Machine P} {t : Strand P} {p : Pending} {e : List Effect}
    {o : StrandId} (step : pendingStep u t p = .next v e) : Plain u v t o := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at step
    split at step
    · next m' qs rel =>
      cases step
      exact Plain.ofQuiet (release_quiet rel) rfl rfl
    · cases step
  | endOfLife x r =>
    simp only [pendingStep] at step
    split at step
    · next m' qs ends =>
      cases step
      exact Plain.ofQuiet (life_quiet ends) rfl rfl
    · cases step
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      refine Plain.ofQuiet (Quiet.drop (Quiet.emit Quiet.refl ?_)) rfl rfl
      exact noRead_of_quiet (JoinWrites.endQuiet _ _)

/-! ## The row of a step -/

/-- The events the row appends are the kinds the row gave. -/
theorem rowGrow (u : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    ∃ more, ((({ u with store } : Machine P).emit s (evs.map RowEvent.toEvKind)).noteClaims
        (RowEvent.accesses evs)).trace.toList = u.trace.toList ++ more ∧
      ∀ e ∈ more, e.kind ∈ evs.map RowEvent.toEvKind := by
  rw [PlaceFrame.trace_note]
  unfold Machine.emit
  split
  · refine ⟨(evs.map RowEvent.toEvKind).map
      (fun k => ({ strand := s, kind := k, origin := ({ u with store } : Machine P).originOf s } :
        Event)), by simp, ?_⟩
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact hk
  · exact ⟨[], by simp, by simp⟩

/-- A row's access is at a place the row named. -/
theorem rowPlace {evs : List RowEvent} {x : Access} (h : EvKind.access x ∈ evs.map RowEvent.toEvKind) :
    x.place ∈ RowEvent.places evs := by
  obtain ⟨ev, hev, eq⟩ := List.mem_map.mp h
  cases ev with
  | access a mark =>
    simp only [RowEvent.toEvKind, EvKind.access.injEq] at eq
    subst eq
    exact List.mem_flatMap.mpr ⟨_, hev, by simp⟩
  | refBind r ts b => simp [RowEvent.toEvKind] at eq

theorem RowSources.solo {m : Machine P} {st : Strand P} {f : Frame P} {evs : List RowEvent}
    {ctl : Control P} (h : RowSources env m st f evs ctl) :
    RowSources env.solo m st f evs ctl := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  refine ⟨?_, r2, r3, r4, r5⟩
  have same : ctl.receivesValue env.solo m f.origin = ctl.receivesValue env m f.origin := by
    cases ctl <;> first | rfl | (simp [Control.receivesValue, Env.solo, Env.unordered, Env.inOrder])
  rw [same]
  exact r1

theorem Issued.local' {m u : Machine P} {st : Strand P} {p : Place} (h : Issued m u st p) :
    Local m st.id p := by
  rcases h with w | ⟨k, o, root, _⟩
  · exact w.loc
  · intro act name eq
    rw [root] at eq
    cases k <;> cases eq

/-- The new events of a step all name places local to the strand: what the
row named, and the writes the move issues. -/
theorem traceLocal {r u v : Machine P} {s z : StrandId} (mv : Move r u v s) (hs : s = z)
    {rowMore ctlMore : List Event}
    (eq : v.trace.toList = u.trace.toList ++ (rowMore ++ ctlMore))
    (ctlNo : ∀ e ∈ ctlMore, NoRead e.kind)
    (rowLoc : ∀ e ∈ rowMore, ∀ x, e.kind = .access x → Local r z x.place) :
    ∃ tot, v.trace.toList = u.trace.toList ++ tot ∧
      ∀ e ∈ tot, ∀ x, e.kind = .access x → Local r z x.place := by
  obtain ⟨a', look, _, more, meq, mok⟩ := mv.trace
  have same : more = rowMore ++ ctlMore := List.append_cancel_left (meq.symm.trans eq)
  refine ⟨rowMore ++ ctlMore, eq, ?_⟩
  intro e he x hk
  rcases List.mem_append.mp he with h | h
  · exact rowLoc e h x hk
  · have w : x.writes = true := by
      have n := ctlNo e h
      rw [hk] at n
      exact n
    have ok := (mok e (by rw [same]; exact he)).2
    rw [hk] at ok
    have iss : Issued r u a' x.place := ok w
    have loc := Issued.local' iss
    have hid : a'.id = s := idOf look
    rw [hid, hs] at loc
    exact loc

/-! ## The walk of the isolated run -/

/-- What the isolated run keeps, against `r`, from the launch `b0`: the
invariants of the actual execution, the members it registered, the child
running, and a trace that grows by accesses at places local to the child. -/
structure Inv (r : Machine P) (z : StrandId) (b0 w : Machine P) : Prop where
  state : Ordinary.State r w
  members : ∀ x ∈ w.members, x ∈ b0.members ∨ z <+: x.1
  mode : ∀ x ∈ w.strands, x.id = z → x.mode = .run
  trace : ∃ tail, w.trace.toList = b0.trace.toList ++ tail ∧
    ∀ e ∈ tail, ∀ a, e.kind = .access a → Local r z a.place

/-- The facts about `r` the walk needs. -/
structure Setup (r : Machine P) (z : StrandId) (b0 : Machine P) : Prop where
  ctx : ∀ x, IsContext r x → ¬ z <+: x
  compat : Ordinary.Compatible r b0

theorem Inv.commit {r : Machine P} {z : StrandId} {b0 v : Machine P} (h : Inv r z b0 v)
    (eff : List Effect) : Inv r z b0 (Kernel.commit v eff) := by
  have state := h.state
  exact ⟨⟨state.index.data rfl rfl (fun _ => Nat.le_refl _) state.index.objects,
    state.refs, state.strands,
    fun d hd p hp => (state.pending d hd p hp).move (fun _ w => w) rfl rfl rfl,
    state.parent, state.within, state.live, state.exclusive⟩,
    h.members, h.mode, h.trace⟩

/-- A row step. -/
theorem rowCase {r : Machine P} {z : StrandId} {b0 u v : Machine P} {a : Strand P}
    {eff : List Effect} (values : StartArgsAreValues c) (su : Setup r z b0) (inv : Inv r z b0 u)
    (rows : SoloRow c env u z) (cur : Ordinary.Current r u a) (found : u.strand? z = some a)
    (pending : a.pending = []) (mode : a.mode = .run)
    (step : rowStep c env.solo u { a with steps := a.steps + 1 } = .next v eff)
    (running : v.ended = none) : Inv r z b0 v := by
  have id : a.id = z := idOf found
  simp only [rowStep] at step
  split at step
  · cases step
  rename_i g gs frames
  split at step
  · cases step
  rename_i store events ctl run
  have rr : Ordinary.RowStart r u a g gs := ⟨cur, frames, mode, pending⟩
  have exec : execRow a.reach (Code.rowAt c g.point g.act) u.store [] = .ok store events ctl := run
  obtain ⟨nw, src, _, ne⟩ := rows a g gs store events ctl found mode pending frames exec
  have src' := RowSources.solo src
  have loc := RowLocal.ofSources src' cur.state.refs
    (by rw [rr.frame.act]; exact rr.frame.same) cur.ok.copies
  have data := Built.row cur.state.refs loc exec
  have plain := ctlQuiet (env := env.solo) (fun _ _ => rfl) nw ne step
  have above : z <+: g.origin := by
    have h := rr.frame.above
    rw [id] at h
    exact h
  have compat : Ordinary.Compatible r v := by
    intro x k hx ctx
    rcases plain.members (x, k) hx with old | ⟨i, hi⟩
    · have old' : (x, k) ∈ (u.afterRow a.id store events).members := old
      rw [data.members] at old'
      rcases inv.members _ old' with o0 | zx
      · exact su.compat x k o0 ctx
      · exact su.ctx x ctx zx
    · have hi' : x = g.origin ++ [i] := hi
      exact su.ctx x ctx (by rw [hi']; exact ov_prefix_trans above ⟨[i], rfl⟩)
  have mv : Ordinary.Move r u v a.id := by
    refine rr.control data loc src' ?_ step compat running
    intro e args d k walk eq
    subst eq
    exact values g.point g.act a.reach _ _ _ e args d k walk exec
  obtain ⟨rowMore, req, rkinds⟩ := rowGrow u a.id store events
  obtain ⟨ctlMore, ceq, cno⟩ := plain.trace
  have total : v.trace.toList = u.trace.toList ++ (rowMore ++ ctlMore) := by
    have h1 : v.trace.toList = (u.afterRow a.id store events).trace.toList ++ ctlMore := ceq
    have h2 : (u.afterRow a.id store events).trace.toList = u.trace.toList ++ rowMore := req
    rw [h1, h2, List.append_assoc]
  obtain ⟨tot, teq, tloc⟩ := traceLocal mv id total cno (by
    intro e he x hk
    have mem := rkinds e he
    rw [hk] at mem
    have place := rowPlace mem
    have here := loc.places x.place place
    rw [id] at here
    exact here)
  obtain ⟨tail0, h0, hloc⟩ := inv.trace
  refine ⟨mv.state, ?_, ?_, ⟨tail0 ++ tot, ?_, ?_⟩⟩
  · intro x hx
    rcases plain.members x hx with old | ⟨i, hi⟩
    · have old' : x ∈ (u.afterRow a.id store events).members := old
      rw [data.members] at old'
      exact inv.members x old'
    · right
      rw [hi]
      exact ov_prefix_trans above ⟨[i], rfl⟩
  · intro y hy hid
    rcases plain.strands y hy with old | ⟨_, hm⟩
    · have old' : y ∈ (u.afterRow a.id store events).strands := old
      rw [data.strands] at old'
      exact inv.mode y old' hid
    · exact hm.trans mode
  · rw [teq, h0, List.append_assoc]
  · intro e he x hk
    rcases List.mem_append.mp he with h | h
    · exact hloc e h x hk
    · exact tloc e h x hk

/-- A step that carries out one owed cleanup. -/
theorem pendingCase {r : Machine P} {z : StrandId} {b0 u v : Machine P} {a : Strand P}
    {p : Pending} {rest : List Pending} {eff : List Effect} (inv : Inv r z b0 u)
    (cur : Ordinary.Current r u a) (found : u.strand? z = some a) (pending : a.pending = p :: rest)
    (mode : a.mode = .run)
    (step : pendingStep u { a with steps := a.steps + 1, pending := rest } p = .next v eff) :
    Inv r z b0 v := by
  have id : a.id = z := idOf found
  have mv := cur.pendingStep pending step
  have plain : Plain u v { a with steps := a.steps + 1, pending := rest } z := pendingQuiet step
  obtain ⟨ctlMore, ceq, cno⟩ := plain.trace
  have total : v.trace.toList = u.trace.toList ++ ([] ++ ctlMore) := by
    rw [ceq, List.nil_append]
  obtain ⟨tot, teq, tloc⟩ := traceLocal mv id total cno (by simp)
  obtain ⟨tail0, h0, hloc⟩ := inv.trace
  refine ⟨mv.state, ?_, ?_, ⟨tail0 ++ tot, ?_, ?_⟩⟩
  · intro x hx
    rcases plain.members x hx with old | ⟨i, hi⟩
    · exact inv.members x old
    · right
      rw [hi]
      exact ⟨[i], rfl⟩
  · intro y hy hid
    rcases plain.strands y hy with old | ⟨_, hm⟩
    · exact inv.mode y old hid
    · exact hm.trans mode
  · rw [teq, h0, List.append_assoc]
  · intro e he x hk
    rcases List.mem_append.mp he with h | h
    · exact hloc e h x hk
    · exact tloc e h x hk

/-- One step of the isolated run. -/
theorem soloStep (values : StartArgsAreValues c) {r : Machine P} {z : StrandId} {b0 w v : Machine P}
    (su : Setup r z b0) (inv : Inv r z b0 w) (rows : SoloRow c env w z)
    (counted : HandlesCountedIn w) (step : stepBy c env.solo w z = some v)
    (live : v.ended = none) : Inv r z b0 v := by
  obtain ⟨v', eff, raw⟩ := stepBy_next step
  have eq : v = Kernel.commit v' eff := by
    unfold stepBy at step
    simp only [raw] at step
    split at step
    · exact (Option.some.inj step).symm
    · cases step
  subst eq
  obtain ⟨running, ⟨a, found, active⟩, fuel⟩ := stepStrand_next_shape raw
  have id : a.id = z := idOf found
  have mode : a.mode = .run := inv.mode a (List.mem_of_find?_eq_some found) id
  have found' : w.strand? a.id = some a := by rw [id]; exact found
  have raw' : stepStrand c env.solo w a.id = .next v' eff := by rw [id]; exact raw
  have cur : Ordinary.Current r w a := Ordinary.currentOfStep inv.state counted raw' found' active
  refine Inv.commit ?_ eff
  cases pending : a.pending with
  | cons p rest =>
    refine pendingCase (eff := eff) inv cur found pending mode ?_
    simpa only [stepStrand, running, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
      pending] using raw
  | nil =>
    refine rowCase (eff := eff) values su inv rows cur found pending mode ?_ live
    simpa only [stepStrand, running, found, active, fuel, Bool.false_eq_true, ↓reduceIte,
      pending, mode] using raw

theorem ended_none {z : StrandId} {inside : Machine P → Prop} {w n : Machine P}
    (rest : StepsAlone c env z inside w n) (live : n.ended = none) : w.ended = none := by
  induction rest with
  | refl => exact live
  | step _ _ _ _ step _ _ =>
    obtain ⟨_, _, raw⟩ := stepBy_next step
    exact (stepStrand_next_shape raw).1

theorem snoc {y : StrandId} {start u n : Machine P}
    (prior : StepsAlone c env y (fun _ => True) start u)
    (step : stepBy c env u y = some n) : StepsAlone c env y (fun _ => True) start n := by
  induction prior with
  | refl => exact .step _ _ _ trivial step (.refl _)
  | step _ _ _ inside first _ ih => exact .step _ _ _ inside first (ih step)

/-- The invariants hold along the member's whole isolated run. -/
theorem walk {m : Machine P} (facts : MemberFacts c env J V den T m) {z : StrandId} {key : MemberKey}
    {b0 : Machine P} (birth : MemberStart c env m z key b0)
    (proved : J.obligations ((V key.origin key.site).member key.index) = .proved)
    {r : Machine P} (su : Setup r z b0) {w n : Machine P}
    (prior : StepsAlone c env.solo z (fun _ => True) b0 w)
    (rest : StepsAlone c env.solo z (fun _ => True) w n)
    (live : n.ended = none) (inv : Inv r z b0 w) : Inv r z b0 n := by
  induction rest with
  | refl => exact inv
  | step a b _ _ step tail ih =>
    have after := snoc prior step
    have lv : b.ended = none := ended_none tail live
    have sound := facts.obligations z key b0 birth proved a prior
    have counted := (facts.soloHandles z key b0 birth a prior).2
    exact ih after live (soloStep facts.values su inv sound.2.1 counted step lv)

end ChildLocal

/-! ## The statement -/

open ChildLocal Ordinary in
/-- #1596. A binding that a child's isolated run accesses outside the
child's own storage lies on the starter's side of every context. -/
theorem memberChildLocal : MemberChildLocal := by
  intro C P Q _ c env J V den T m y k st b ids n start after next t ctx z hz child key u pos a hacc
    hown act name root x hx
  have live : m.ended = none := ctx.ready.live
  obtain ⟨_, proved, _, unended⟩ := Launch.fromBirth ctx.facts pos.birth live pos.alone
  have hr : ∀ x, IsContext (below z m) x → IsContext m x := fun x h => (isContext_below.mp h).1
  have nz : ∀ x, IsContext (below z m) x → ¬ z <+: x := fun x h => (isContext_below.mp h).2
  obtain ⟨before, s, reached, step, suffix, _, _, _⟩ := pos.birth
  have pre : Reaches c env (Machine.start c) b.start :=
    reached.tail (show stepAt c env before (.strand s) = some b.start from step)
  obtain ⟨st0, c0⟩ := launchState ctx.facts live (below z m) hr pre suffix
  -- the child the launch started
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  have jlt : j < b.entries.length := by
    rw [← ctx.launched.size]
    exact (List.getElem?_eq_some_iff.mp hj).1
  have he : b.entries[j]? = some b.entries[j] := List.getElem?_eq_getElem jlt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, info⟩ := ctx.launched.stack
  obtain ⟨hzo, _, _, _, _, _, _, _, ⟨ch, hch, _⟩, _⟩ :=
    info j z b.entries[j].1 b.entries[j].2 hj he
  have chMode : ch.mode = .run := (Launch.childStart ctx.ready.wait ctx.paused hz hch).1
  have inv0 : Inv (below z m) z b.start b.start := by
    refine ⟨st0, fun x hx => Or.inl hx, ?_, ⟨[], by simp, by simp⟩⟩
    intro x hx hid
    have same : x = ch := st0.index.unique hx (List.mem_of_find?_eq_some hch)
      (hid.trans (idOf hch).symm)
    rw [same]
    exact chMode
  have inv := ChildLocal.walk ctx.facts pos.birth proved ⟨nz, c0⟩ (StepsAlone.refl _) pos.alone
    unended inv0
  -- the access
  obtain ⟨⟨i, e, hi, hget, hkind, _⟩, _, _⟩ := hacc
  obtain ⟨tail, teq, tloc⟩ := inv.trace
  have hmem : e ∈ tail := by
    have h1 : u.trace.toList[i]? = some e := by
      rw [Array.getElem?_toList]
      exact hget
    rw [teq] at h1
    have hlen : b.start.trace.toList.length ≤ i := by simpa using hi
    rw [List.getElem?_append_right hlen] at h1
    exact List.mem_of_getElem? h1
  have hloc : Local (below z m) z a.place := tloc e hmem a hkind
  have sameA : Same (below z m) z act.1 := hloc act name root
  -- the starter's frame
  have hsl : b.start.strand? y = some st := ctx.ready.wait.same
  obtain ⟨fs, hfr⟩ := ctx.available.frame
  have fok : FrameOK (below z m) st.id b.frame :=
    (st0.strands st (List.mem_of_find?_eq_some hsl)).frames b.frame (by
      rw [hfr]
      exact List.mem_cons_self)
  have sid : b.starter.id = st.id := ctx.paused.id.trans ctx.available.id.symm
  have hctx : ¬ IsContext (below z m)
      (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j]) := by
    rw [← hzo]
    exact fun h => nz z h (prefixSelf z)
  have sameOZ : Same (below z m) b.frame.origin z := by
    have h := Same.child hctx
    rw [← hzo] at h
    exact h
  have hownA : ¬ z <+: act.1 := by
    intro hp
    apply hown
    rw [root]
    exact List.isPrefixOf_iff_prefix.mpr hp
  by_cases hxz : z <+: x
  · constructor
    · intro h
      exfalso
      have h1 : z <+: b.starter.id := ov_prefix_trans hxz h
      have h2 : b.starter.id <+: b.frame.origin := by
        rw [sid]
        exact fok.above
      have len := (ov_prefix_trans h1 h2).length_le
      rw [hzo, List.length_append, List.length_singleton] at len
      omega
    · intro h
      exact absurd (ov_prefix_trans hxz h) hownA
  · have hxr : IsContext (below z m) x := isContext_below.mpr ⟨hx, hxz⟩
    rw [sid]
    exact ((fok.same x hxr).trans (sameOZ x hxr)).trans (sameA x hxr)

end Kernel
