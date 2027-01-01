module

public import Whitefoot.DescribeProof.Forms.Coded
public import Whitefoot.DescribeProof.Forms.NamesKept
public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.DescribeProof.RootTypes.ValueTypes
public import Whitefoot.DescribeProof.Forms.Held

/-!
# The types of the roots along a walk's points (#2031)

`code_induction` is `states_induction` with each point's entry kept: a point's
state comes from the states its entry takes, but for the reads of measures
that end each transfer (`From`). A walk's points are one after another in the
table, so the state of each follows from the one the walk starts in
(`chain_walked`): each act has made the types `want` has, the roots that are
still to leave are the ones not gone, and a value has the type it had
(`Stable`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs
open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## Where a point's state comes from -/

/-- What holds of `a`, and is kept by the reads of measures, holds of `b`. -/
def Measured (a b : State σ) : Prop := ∀ Q : State σ → Prop, (∀ t, Q t → Q t.readMeasures) → Q a → Q b

theorem Measured.refl (a : State σ) : Measured a a := fun _ _ h => h

theorem Measured.more {a b : State σ} (h : Measured a b) : Measured a b.readMeasures := fun Q hQ ha => hQ b (h Q hQ ha)

/-- How a point's state arises from the states its entry takes, of each of
which `P` holds. -/
def From (c : SrcCode σ) (derives : State σ → Obligation → Bool) (P : SPt → State σ → Prop) (st : State σ) :
    Into σ SPt → Prop
  | .entry sig => sig.formed = true ∧ Measured (stateAtEntry σ sig) st
  | .step q acts => ∃ s, stateAt c derives q = some s ∧ P q s ∧ s.actsFormed acts = true ∧
      Measured (s.applyAll acts) st
  | .join j _ ins => ∃ fs sts, joinFormed j fs sts = true ∧
      (∀ s ∈ sts, ∃ x ∈ ins, ∃ t, stateAt c derives x.1 = some t ∧ P x.1 t ∧ t.actsFormed x.2 = true ∧
        s = t.applyAll x.2) ∧ Measured (Kernel.join σ j fs sts) st
  | .header q acts h => ∃ nexts s, stateAt c derives q = some s ∧ P q s ∧ s.actsFormed acts = true ∧
      h.formedIn (s.applyAll acts) nexts = true ∧ Measured (Kernel.header σ derives (s.applyAll acts) h) st
  | .continuation q before info after => ∃ s, stateAt c derives q = some s ∧ P q s ∧ s.actsFormed before = true ∧
      info.formedIn (s.applyAll before) = true ∧
      (callContinuation σ (s.applyAll before) info).actsFormed after = true ∧
      Measured ((callContinuation σ (s.applyAll before) info).applyAll after) st
  | .invariant q acts inv site => ∃ s, stateAt c derives q = some s ∧ P q s ∧ s.actsFormed acts = true ∧
      Measured ((s.applyAll acts).localInvariant derives inv site) st

theorem From.more {c : SrcCode σ} {derives : State σ → Obligation → Bool} {P : SPt → State σ → Prop} {st : State σ}
    {into : Into σ SPt} (h : From c derives P st into) : From c derives P st.readMeasures into := by
  cases into with
  | entry sig => exact ⟨h.1, h.2.more⟩
  | step q acts =>
    obtain ⟨s, h1, h2, h3, h4⟩ := h
    exact ⟨s, h1, h2, h3, h4.more⟩
  | join j f ins =>
    obtain ⟨fs, sts, h1, h2, h3⟩ := h
    exact ⟨fs, sts, h1, h2, h3.more⟩
  | header q acts hd =>
    obtain ⟨n, s, h1, h2, h3, h4, h5⟩ := h
    exact ⟨n, s, h1, h2, h3, h4, h5.more⟩
  | continuation q before info after =>
    obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨s, h1, h2, h3, h4, h5, h6.more⟩
  | invariant q acts inv site =>
    obtain ⟨s, h1, h2, h3, h4⟩ := h
    exact ⟨s, h1, h2, h3, h4.more⟩

/-- A property of a point and its state holds of every state a formed code
computes, where it holds of the state a point's entry gives once it holds of
the states the entry takes. -/
theorem code_induction {c : SrcCode σ} {derives : State σ → Obligation → Bool} (formed : CodeFormed σ c derives)
    (P : SPt → State σ → Prop)
    (each : ∀ p ∈ SymCode.order c, ∀ st, stateAt c derives p = some st → From c derives P st (SymCode.into c p) →
      P p st) :
    ∀ p st, stateAt c derives p = some st →
      p ∈ SymCode.order c ∧ From c derives P st (SymCode.into c p) ∧ P p st := by
  have all : ∀ p st, stateAt c derives p = some st → p ∈ SymCode.order c ∧
      From c derives P st (SymCode.into c p) := by
    refine states_induction formed (fun p st => p ∈ SymCode.order c ∧ From c derives P st (SymCode.into c p))
      (fun p st h => ⟨h.1, h.2.more⟩) ?_ ?_ ?_ ?_ ?_ ?_
    · intro p mem sig hi hf
      rw [hi]
      exact ⟨mem, hf, .refl _⟩
    · intro p mem q acts s hi hs hP hf
      rw [hi]
      exact ⟨mem, s, hs, each q hP.1 s hs hP.2, hf, .refl _⟩
    · intro p mem j f ins fs sts hi _ _ hf inputs
      rw [hi]
      refine ⟨mem, fs, sts, hf, fun s hs => ?_, .refl _⟩
      obtain ⟨x, hx, t, h1, hP, h2, h3⟩ := inputs s hs
      exact ⟨x, hx, t, h1, each x.1 hP.1 t h1 hP.2, h2, h3⟩
    · intro p mem q acts h nexts s hi hs hP hf hh
      rw [hi]
      exact ⟨mem, nexts, s, hs, each q hP.1 s hs hP.2, hf, hh, .refl _⟩
    · intro p mem q before info after s hi hs hP hf hh ha
      rw [hi]
      exact ⟨mem, s, hs, each q hP.1 s hs hP.2, hf, hh, ha, .refl _⟩
    · intro p mem q acts inv site s hi hs hP hf
      rw [hi]
      exact ⟨mem, s, hs, each q hP.1 s hs hP.2, hf, .refl _⟩
  intro p st h
  obtain ⟨mem, from_⟩ := all p st h
  exact ⟨mem, from_, each p mem st h from_⟩

/-! ## A table of states

A walk over a function's code reads of the states only where each comes from.
The states of an accepted program are one such table. The states of a site's
code are another: beside the acts of an edge that walk adds facts about the
operations, and its code asks less of some headers. -/

/-- `t` is `s` with other facts, and is well formed where `s` is. -/
structure FactsApart (s t : State σ) : Prop where
  shape : ∃ F, t = { s with facts := F }
  wf : WF s → WF t

theorem FactsApart.refl (s : State σ) : FactsApart s s := ⟨⟨s.facts, rfl⟩, fun w => w⟩

theorem FactsApart.rootTyOf {s t : State σ} (h : FactsApart s t) (r : String) : t.rootTyOf r = s.rootTyOf r := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  rfl

theorem FactsApart.typed {s t : State σ} (h : FactsApart s t) {want : String → σ.Ty → Prop} (typed : Typed want s) :
    Typed want t := fun r ty hr => typed r ty ((h.rootTyOf r).symm.trans hr)

/-- A header that asks of a loop no more than another: it counts the same, and
writes no root and summarizes no reference the other does not. -/
structure Lighter (h' h : HeaderInfo) : Prop where
  counted : h'.counted = h.counted
  writes : ∀ w ∈ h'.writes, w ∈ h.writes
  summaries : ∀ x ∈ h'.summaries, x ∈ h.summaries

theorem Lighter.refl (h : HeaderInfo) : Lighter h h := ⟨rfl, fun _ mem => mem, fun _ mem => mem⟩

theorem Lighter.trans {a b c : HeaderInfo} (h : Lighter a b) (h' : Lighter b c) : Lighter a c :=
  ⟨h.counted.trans h'.counted, fun w mem => h'.writes w (h.writes w mem), fun x mem => h'.summaries x (h.summaries x mem)⟩

/-- How a point's state arises from the states a table has at the points its
entry takes, of each of which `P` holds: as in `From`, but for the facts
beside the acts of an edge and for what a header asks. -/
def TableFrom (S : SPt → Option (State σ)) (derives : State σ → Obligation → Bool) (P : SPt → State σ → Prop)
    (st : State σ) : Into σ SPt → Prop
  | .entry sig => sig.formed = true ∧ Measured (stateAtEntry σ sig) st
  | .step q acts => ∃ s u, S q = some s ∧ P q s ∧ s.actsFormed acts = true ∧ FactsApart (s.applyAll acts) u ∧
      Measured u st
  | .join j _ ins => ∃ fs sts, joinFormed j fs sts = true ∧
      (∀ s ∈ sts, ∃ x ∈ ins, ∃ t, S x.1 = some t ∧ P x.1 t ∧ t.actsFormed x.2 = true ∧
        FactsApart (t.applyAll x.2) s) ∧ Measured (Kernel.join σ j fs sts) st
  | .header q acts h => ∃ nexts s u h', S q = some s ∧ P q s ∧ s.actsFormed acts = true ∧
      FactsApart (s.applyAll acts) u ∧ Lighter h' h ∧ h'.formedIn u nexts = true ∧
      Measured (Kernel.header σ derives u h') st
  | .continuation q before info after => ∃ s u t, S q = some s ∧ P q s ∧ s.actsFormed before = true ∧
      FactsApart (s.applyAll before) u ∧ info.formedIn u = true ∧
      (callContinuation σ u info).actsFormed after = true ∧
      FactsApart ((callContinuation σ u info).applyAll after) t ∧ Measured t st
  | .invariant q acts inv site => ∃ s u, S q = some s ∧ P q s ∧ s.actsFormed acts = true ∧
      FactsApart (s.applyAll acts) u ∧ Measured (u.localInvariant derives inv site) st

/-- The states of a formed code are such a table. -/
theorem From.comes {c : SrcCode σ} {derives : State σ → Obligation → Bool} {P : SPt → State σ → Prop} {st : State σ}
    {into : Into σ SPt} (h : From c derives P st into) : TableFrom (stateAt c derives) derives P st into := by
  cases into with
  | entry sig => exact h
  | step q acts =>
    obtain ⟨s, h1, h2, h3, h4⟩ := h
    exact ⟨s, _, h1, h2, h3, .refl _, h4⟩
  | join j f ins =>
    obtain ⟨fs, sts, h1, h2, h3⟩ := h
    refine ⟨fs, sts, h1, fun s hs => ?_, h3⟩
    obtain ⟨x, hx, t, a, b, d, eq⟩ := h2 s hs
    exact ⟨x, hx, t, a, b, d, by rw [eq]; exact .refl _⟩
  | header q acts hd =>
    obtain ⟨n, s, h1, h2, h3, h4, h5⟩ := h
    exact ⟨n, s, _, hd, h1, h2, h3, .refl _, .refl _, h4, h5⟩
  | continuation q before info after =>
    obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨s, _, _, h1, h2, h3, .refl _, h4, h5, .refl _, h6⟩
  | invariant q acts inv site =>
    obtain ⟨s, h1, h2, h3, h4⟩ := h
    exact ⟨s, _, h1, h2, h3, .refl _, h4⟩

theorem Measured.wf (hl : StateLaws σ) {a b : State σ} (m : Measured a b) (w : WF a) : WF b :=
  m WF (fun _ h => (readMeasures_more hl h).wf) w

/-- A shared read can have several intermediate predecessors. Retain
the induction hypothesis for all of them, including indirect ones. -/
theorem order_induction {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (formed : CodeFormed σ c derives) (P : SPt → State σ → Prop)
    (each : ∀ p ∈ SymCode.order c, ∀ st, stateAt c derives p = some st →
      From c derives P st (SymCode.into c p) →
      ∀ pre : List SPt, (∀ q ∈ pre, q ∈ SymCode.order c) → (∀ q, q = p ∨ q ∈ pre → ∀ d ∈ (SymCode.into c q).deps, d ∈ pre) →
        (∀ q ∈ pre, ∀ s, stateAt c derives q = some s → P q s) → P p st) :
    ∀ p st, stateAt c derives p = some st → P p st := by
  have raw := code_induction formed (fun _ _ => True) (fun _ _ _ _ _ => trivial)
  have lift : ∀ i st, From c derives (fun _ _ => True) st i →
      (∀ q ∈ i.deps, ∀ s, stateAt c derives q = some s → P q s) → From c derives P st i := by
    intro i st h ih
    cases i with
    | entry => exact h
    | join j f ins =>
      obtain ⟨fs, sts, hf, all, m⟩ := h
      refine ⟨fs, sts, hf, fun t ht => ?_, m⟩
      obtain ⟨x, hx, s, hs, _, acts, eq⟩ := all t ht
      exact ⟨x, hx, s, hs, ih _ (List.mem_cons_of_mem f (List.mem_map.mpr ⟨x, hx, rfl⟩)) s hs, acts, eq⟩
    | header =>
      obtain ⟨ns, s, hs, _, rest⟩ := h
      exact ⟨ns, s, hs, ih _ List.mem_cons_self s hs, rest⟩
    | step | invariant | continuation =>
      obtain ⟨s, hs, _, rest⟩ := h
      exact ⟨s, hs, ih _ List.mem_cons_self s hs, rest⟩
  let All := fun l : List SPt => ∀ q ∈ l, ∀ s, stateAt c derives q = some s → P q s
  have go : ∀ post pre, SymCode.order c = pre ++ post → All pre → All (SymCode.order c) := by
    intro post
    induction post with
    | nil =>
      intro pre eq old
      rw [eq, List.append_nil]
      exact old
    | cons p post ih =>
      intro pre eq old
      have earlier : ∀ q, q = p ∨ q ∈ pre → ∀ d ∈ (SymCode.into c q).deps, d ∈ pre := by
        rintro q (rfl | hq)
        · exact formed.1.2.1 pre _ post eq
        obtain ⟨left, right, split⟩ := List.append_of_mem hq
        rw [split, List.append_assoc, List.cons_append] at eq
        intro d hd
        rw [split]
        exact List.mem_append_left _ (formed.1.2.1 left q _ eq d hd)
      refine ih (pre ++ [p]) (by rw [List.append_assoc]; exact eq) ?_
      intro q hq s hs
      rcases List.mem_append.mp hq with hq | hq
      · exact old q hq s hs
      obtain rfl := List.mem_singleton.mp hq
      obtain ⟨mem, from_, _⟩ := raw _ s hs
      exact each _ mem s hs (lift _ s from_ (fun d hd => old d (earlier _ (.inl rfl) d hd))) pre
        (fun _ h => by rw [eq]; exact List.mem_append_left _ h) earlier old
  exact fun p st hs => go _ [] rfl (by intro q h; cases h) p (raw p st hs).1 st hs

/-! ## What a value's type is kept by -/

/-- `T` has what `st` has: its nodes, and its names of values. -/
structure Keeps (st T : State σ) : Prop where
  nodes : NodesKept st T
  names : FormsProof.KeepsNames st T

theorem Keeps.refl (st : State σ) : Keeps st st := ⟨(Adds.refl st).kept, .refl st⟩

theorem Keeps.trans {a b c : State σ} (h : Keeps a b) (h' : Keeps b c) : Keeps a c :=
  ⟨fun x n hx => h'.nodes x n (h.nodes x n hx), h.names.trans h'.names⟩

theorem known_of_ty {st : State σ} {x : String} {ty : σ.Ty} (h : valueTy st x = some ty) :
    FormsProof.Known st x := by
  cases ha : st.aliases.lookup x with
  | some y => exact .inr (by rw [ha]; rfl)
  | none =>
    refine .inl ?_
    have hx : st.canon x = x := canon_of_free ha
    unfold valueTy at h
    rw [hx] at h
    exact has_of_tyOf h

theorem Keeps.value {st T : State σ} (h : Keeps st T) {x : String} {ty : σ.Ty} (hx : valueTy st x = some ty) :
    valueTy T x = some ty := by
  unfold valueTy
  rw [h.names.canon (known_of_ty hx)]
  exact h.nodes.tyOf ty hx

theorem keeps_act (hl : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (hf : act.formedIn st = true) :
    Keeps st (st.perform act) :=
  ⟨(perform_addsWF hl w act hf).1.kept, FormsProof.keepsNames_act hl w.wellFormed hf⟩

theorem keeps_acts (hl : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, WF st → st.actsFormed acts = true →
    Keeps st (st.applyAll acts)
  | [], st, _, _ => .refl st
  | act :: acts, st, w, hf => by
    have hf' : (act.formedIn st && (st.perform act).actsFormed acts) = true := hf
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hf'
    exact (keeps_act hl w h1).trans (keeps_acts hl (acts := acts) (perform_wf hl w h1) h2)

theorem keeps_measures (hl : StateLaws σ) {st : State σ} (w : WF st) : Keeps st st.readMeasures :=
  ⟨(readMeasures_more hl w).quiet.adds.kept, FormsProof.keepsNames_readMeasures st⟩

theorem invariant_quiet (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ} (w : WF st)
    (inv : LocalInvariant) (site : String) : QuietWF st (st.localInvariant derives inv site) := by
  unfold State.localInvariant
  split
  · dsimp only
    have h := valuesFor_inv hl w (Stated.rel inv.rel).names (fun _ => none) (some (Stated.rel inv.rel).readUses)
    generalize st.valuesFor (Stated.rel inv.rel).names (fun _ => none) (some (Stated.rel inv.rel).readUses) = p at h ⊢
    obtain ⟨t, m⟩ := p
    have h2 := addMapped_wf h.wf site (.rel inv.rel) m .invariant none (Or.inl rfl)
    exact ⟨h.quiet.trans h2.1.quiet, h2.2⟩
  · exact ⟨Quiet.refl st, w⟩

theorem keeps_invariant (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ} (w : WF st)
    (inv : LocalInvariant) (site : String) : Keeps st (st.localInvariant derives inv site) :=
  ⟨(invariant_quiet hl derives w inv site).1.adds.kept, FormsProof.keepsNames_invariant derives st inv site⟩

theorem FactsApart.keeps {s t : State σ} (h : FactsApart s t) : Keeps s t := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  exact ⟨fun _ _ hx => hx, fun _ hx => hx, fun _ _ => rfl⟩

/-- A state that comes from well-formed states is well formed. -/
theorem TableFrom.wf (hl : StateLaws σ) {S : SPt → Option (State σ)} {derives : State σ → Obligation → Bool} {st : State σ}
    {into : Into σ SPt} (h : TableFrom S derives (fun _ s => WF s) st into) : WF st := by
  cases into with
  | entry sig => exact h.2.wf hl (wellFormed_iff.1 ((transfersExtend σ derives hl).1 sig h.1))
  | step q acts =>
    obtain ⟨s, u, _, w, hf, apart, m⟩ := h
    exact m.wf hl (apart.wf (applyAll_wf hl w hf))
  | join j f ins =>
    obtain ⟨fs, sts, hj, inputs, m⟩ := h
    refine m.wf hl (wellFormed_iff.1 ((transfersExtend σ derives hl).2.2.2.2.2.2 j fs sts hj fun s hs => ?_).1)
    obtain ⟨_, _, t, _, w, hf, apart⟩ := inputs s hs
    exact (apart.wf (applyAll_wf hl w hf)).wellFormed
  | header q acts hd =>
    obtain ⟨n, s, u, hd', _, w, hf, apart, _, hh, m⟩ := h
    have w' := apart.wf (applyAll_wf hl w hf)
    exact m.wf hl (wellFormed_iff.1 ((transfersExtend σ derives hl).2.2.2.1 u hd' n w'.wellFormed hh).2.2.2.2.2)
  | continuation q before info after =>
    obtain ⟨s, u, t, _, w, hf, apart, hi, ha, apart', m⟩ := h
    have w' := (callContinuation_quiet hl (apart.wf (applyAll_wf hl w hf)) hi).2
    exact m.wf hl (apart'.wf (applyAll_wf hl w' ha))
  | invariant q acts inv site =>
    obtain ⟨s, u, _, w, hf, apart, m⟩ := h
    exact m.wf hl (invariant_quiet hl derives (apart.wf (applyAll_wf hl w hf)) inv site).2

/-- What holds of a state holds of every state that has what it has. -/
def Stable (Q : State σ → Prop) : Prop := ∀ s T, Keeps s T → Q s → Q T

theorem stable_true : Stable (σ := σ) fun _ => True := fun _ _ _ _ => trivial

/-! ## The acts that let roots leave -/

/-- The acts by which roots leave. -/
def leaving (gone : List String) : List (Act σ) := gone.map .leave

theorem leaving_wanted {want : String → σ.Ty → Prop} : ∀ (gone : List String) (st : State σ),
    AllWanted want st (leaving gone)
  | [], _ => trivial
  | _ :: gone, _ => ⟨fun _ _ h => h.elim, leaving_wanted gone _⟩

theorem applyAll_append (st : State σ) (xs ys : List (Act σ)) : st.applyAll (xs ++ ys) = (st.applyAll xs).applyAll ys :=
  List.foldl_append

/-- After roots leave, each of them is gone and every other is as it was. -/
theorem rootTyOf_leaving : ∀ (gone : List String) (st : State σ) (r : String),
    (st.applyAll (leaving gone)).rootTyOf r = if r ∈ gone then none else st.rootTyOf r
  | [], st, r => by simp [leaving, State.applyAll]
  | g :: gone, st, r => by
    have step : st.applyAll (leaving (g :: gone)) = (st.leave g).applyAll (leaving gone) := rfl
    rw [step, rootTyOf_leaving gone, rootTyOf_leave]
    by_cases h1 : r ∈ gone
    · simp [h1]
    · by_cases h2 : r = g
      · simp [h2]
      · simp [h1, h2]

/-- Acts parted by a test no act but a root's leaving passes: those that pass
are leaves, and the others are the rest of the acts, in order. -/
theorem partition_leaving {keep : Act σ → Bool} {acts core : List (Act σ)} {left : List String}
    (e : acts = core ++ leaving left) (none' : ∀ a ∈ core, keep a = false) :
    (acts.partition keep).1 = leaving (left.filter fun r => keep (.leave r)) ∧
      (acts.partition keep).2 = core ++ leaving (left.filter fun r => !keep (.leave r)) := by
  rw [List.partition_eq_filter_filter, e]
  have h1 : core.filter keep = [] := List.filter_eq_nil_iff.2 fun a ha => by simp [none' a ha]
  have h2 : core.filter (not ∘ keep) = core := List.filter_eq_self.2 fun a ha => by simp [none' a ha]
  simp only [List.filter_append, h1, h2, List.nil_append, leaving, List.filter_map]
  exact ⟨rfl, rfl⟩

/-! ## A walk -/

/-- What the acts still to make at a point do from its state `s`: `core` make the
types `want` has, and then the roots `rest` leave. Each root of `gone` leaves
then or has left, and `Q` holds once the core is made. The core lets no root
leave where the walk goes on through invariant statements (`passes`), which may
part the acts. -/
def Does (passes : Prop) (want : String → σ.Ty → Prop) (gone : List String) (Q : State σ → Prop) (s : State σ)
    (acts : List (Act σ)) : Prop :=
  ∃ core rest, acts = core ++ leaving rest ∧ (passes → Formed.Plain core) ∧ (s.actsFormed core = true →
    AllWanted want s core ∧ (∀ r ∈ gone, r ∈ rest ∨ (s.applyAll core).rootTyOf r = none) ∧ Q (s.applyAll core))

/-- The acts still to make at a point whose state has the types `want` has. -/
structure Pending (passes : Prop) (want : String → σ.Ty → Prop) (gone : List String) (Q : State σ → Prop) (s : State σ)
    (acts : List (Act σ)) : Prop where
  wf : WF s
  typed : Typed want s
  parts : Does passes want gone Q s acts

theorem Does.wanted {passes : Prop} {want : String → σ.Ty → Prop} {gone : List String} {Q : State σ → Prop} {s : State σ}
    {acts : List (Act σ)} (h : Does passes want gone Q s acts) (hf : s.actsFormed acts = true) : AllWanted want s acts := by
  obtain ⟨core, rest, e, _, all⟩ := h
  subst e
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at hf
  exact AllWanted.append.2 ⟨(all hf.1).1, leaving_wanted _ _⟩

/-- Each state on the way through acts that keep the types `want` has has
them. -/
theorem typed_along (hl : StateLaws σ) {want : String → σ.Ty → Prop} {s : State σ} {acts : List (Act σ)} (w : WF s)
    (typed : Typed want s) (all : AllWanted want s acts) {pre post : List (Act σ)} (e : acts = pre ++ post)
    (hf : s.actsFormed acts = true) : Typed want (s.applyAll pre) := by
  subst e
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at hf
  exact Typed.applyAll hl w hf.1 (AllWanted.append.1 all).1 typed

/-- Each state on the way through the acts has the types `want` has. -/
theorem Pending.along (hl : StateLaws σ) {passes : Prop} {want : String → σ.Ty → Prop} {gone : List String} {Q : State σ → Prop}
    {s : State σ} {acts : List (Act σ)} (h : Pending passes want gone Q s acts) {pre post : List (Act σ)}
    (e : acts = pre ++ post) (hf : s.actsFormed acts = true) : Typed want (s.applyAll pre) :=
  typed_along hl h.wf h.typed (h.parts.wanted hf) e hf

/-- After the acts the roots `gone` are gone. -/
theorem Pending.done (hl : StateLaws σ) {passes : Prop} {want : String → σ.Ty → Prop} {gone : List String} {Q : State σ → Prop}
    (stable : Stable Q) {s : State σ} {acts : List (Act σ)} (h : Pending passes want gone Q s acts)
    (hf : s.actsFormed acts = true) : WF (s.applyAll acts) ∧ Q (s.applyAll acts) ∧
      ∀ r ty, (s.applyAll acts).rootTyOf r = some ty → want r ty ∧ r ∉ gone := by
  have typed := h.along hl (List.append_nil acts).symm hf
  obtain ⟨core, rest, e, _, cond⟩ := h.parts
  subst e
  have hf' := hf
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at hf'
  obtain ⟨_, left, q⟩ := cond hf'.1
  have w := applyAll_wf hl h.wf hf'.1
  refine ⟨applyAll_wf hl h.wf hf, ?_, fun r ty hr => ⟨typed r ty hr, fun mem => ?_⟩⟩
  · rw [applyAll_append]
    exact stable _ _ (keeps_acts hl w hf'.2) q
  · rw [applyAll_append, rootTyOf_leaving] at hr
    rcases left r mem with h1 | h1
    · simp [h1] at hr
    · rw [h1] at hr
      split at hr <;> cases hr

/-- A state the reads of measures lead to, from one with the types `want` has,
has them, and only the roots `rest` are still to leave. -/
theorem pending_left (hl : StateLaws σ) {want : String → σ.Ty → Prop} {gone rest : List String} {Q : State σ → Prop}
    (stable : Stable Q) {t s : State σ} (w : WF t) (typed : Typed want t)
    (off : ∀ r ∈ gone, r ∈ rest ∨ t.rootTyOf r = none) (q : Q t) (m : Measured t s)
    {passes : Prop} : Pending passes want gone Q s (leaving rest) := by
  have g := m (fun t => WF t ∧ Typed want t ∧ (∀ r ∈ gone, r ∈ rest ∨ t.rootTyOf r = none) ∧ Q t)
    (fun t ⟨h1, h2, h3, h4⟩ =>
      ⟨(readMeasures_more hl h1).wf, fun r ty hr => h2 r ty ((rootTyOf_measures hl h1 r).symm.trans hr),
        fun r hr => (h3 r hr).imp_right fun h => (rootTyOf_measures hl h1 r).trans h,
        stable _ _ (keeps_measures hl h1) h4⟩)
    ⟨w, typed, off, q⟩
  exact ⟨g.1, g.2.1, [], rest, rfl, fun _ => plain_nil, fun _ => ⟨trivial, g.2.2.1, g.2.2.2⟩⟩

theorem Pending.mono {passes passes' : Prop} {want : String → σ.Ty → Prop} {gone : List String} {Q : State σ → Prop}
    {s : State σ} {acts : List (Act σ)} (h : Pending passes want gone Q s acts) (to : passes' → passes) :
    Pending passes' want gone Q s acts := by
  obtain ⟨core, rest, e, plain, cond⟩ := h.parts
  exact ⟨h.wf, h.typed, core, rest, e, fun p => plain (to p), cond⟩

/-- The acts still to make at a point, in whatever state it has. -/
def Ready (S : SPt → Option (State σ)) (passes : Prop) (want : String → σ.Ty → Prop)
    (gone : List String) (Q : State σ → Prop) (x : SPt × List (Act σ)) : Prop :=
  ∀ s, S x.1 = some s → Pending passes want gone Q s x.2

/-- Pending acts at a raw point, with its state looked up at the
representative of the read shared by the incoming edges. -/
def ReadyAt (lookup : SPt → Option (State σ)) (passes : Prop) (want : String → σ.Ty → Prop)
    (gone : List String) (Q : State σ → Prop) (x : SPt × List (Act σ)) : Prop :=
  ∀ s, lookup x.1 = some s → Pending passes want gone Q s x.2

/-- A read may merge inputs. Each surviving root type must come from
this particular input, even when another input supplies the value. -/
def ReadTransfer (lookup : SPt → Option (State σ)) (Q : State σ → Prop)
    (x : SPt × Into σ SPt) : Prop :=
  ∀ q acts inv site, x.2 = .invariant q acts inv site →
    ∀ st, lookup x.1 = some st → ∃ s, lookup q = some s ∧ s.actsFormed acts = true ∧
      (WF (s.applyAll acts) → WF st ∧ Typed (fun r ty => (s.applyAll acts).rootTyOf r = some ty) st ∧
        (Q (s.applyAll acts) → Q st))

/-- A read whose state the table makes of its one input's transfers what that input has. -/
theorem direct_transfer (hl : StateLaws σ) {S : SPt → Option (State σ)} {derives : State σ → Obligation → Bool}
    {Q : State σ → Prop} (stable : Stable Q) {x : SPt × Into σ SPt}
    (from_ : ∀ q acts inv site, x.2 = .invariant q acts inv site → ∀ st, S x.1 = some st →
      TableFrom S derives (fun _ _ => True) st (.invariant q acts inv site)) :
    ReadTransfer S Q x := by
  intro q acts inv site eq st hst
  obtain ⟨s, u, hs, _, hf, apart, m⟩ := from_ q acts inv site eq st hst
  refine ⟨s, hs, hf, fun w => ?_⟩
  have wu := apart.wf w
  refine m (fun t => WF t ∧ Typed (fun r ty => (s.applyAll acts).rootTyOf r = some ty) t ∧
    (Q (s.applyAll acts) → Q t)) ?_ ?_
  · exact fun _ ⟨wt, types, kept⟩ =>
      ⟨(readMeasures_more hl wt).wf, fun r ty hr => types r ty ((rootTyOf_measures hl wt r).symm.trans hr),
        fun hq => stable _ _ (keeps_measures hl wt) (kept hq)⟩
  · exact ⟨(invariant_quiet hl derives wu inv site).2,
      fun r _ hr => (apart.rootTyOf r).symm.trans ((rootTyOf_invariant hl derives wu inv site r).symm.trans hr),
      fun hq => stable _ _ (keeps_invariant hl derives wu inv site) (stable _ _ apart.keeps hq)⟩

/-- Each invariant statement of a walk takes an earlier point of it by acts
that keep the types `want` has, and so does its end, where the roots `gone`
have left once the last acts are made. -/
theorem chain_walked_at (hl : StateLaws σ) {lookup : SPt → Option (State σ)}
    {want : String → σ.Ty → Prop} {gone : List String} {Q : State σ → Prop} (stable : Stable Q)
    (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (∀ x ∈ (passChain f inv base label start passed j pts).1,
        ReadTransfer lookup Q x) →
      (∀ x ∈ pts, ∀ q now i site, x.2 = .invariant q now i site → ReadyAt lookup False want [] (fun _ => True) (q, now)) →
      ReadyAt lookup (passed ≠ []) want gone Q start →
      (∀ x ∈ (passChain f inv base label start passed j pts).1, ∀ q now i site, x.2 = .invariant q now i site →
        ReadyAt lookup False want [] (fun _ => True) (q, now)) ∧
      ReadyAt lookup False want gone Q (passChain f inv base label start passed j pts).2.1 := by
  intro passed
  induction passed with
  | nil =>
    exact fun start j pts _ old known =>
      ⟨by simpa [passChain] using old, fun s hs => (known s hs).mono False.elim⟩
  | cons p rest ih =>
    intro start j pts from_ old known
    cases p with
    | header q => exact ⟨by simpa [passChain] using old, fun s hs => (known s hs).mono False.elim⟩
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step] at from_ ⊢
        exact ih start (j + 1) pts from_ old fun s hs => (known s hs).mono fun _ => List.cons_ne_nil _ _
      | some i =>
        obtain ⟨keep, plain, step⟩ : ∃ keep : Act σ → Bool, (∀ a, lets a = false → keep a = false) ∧
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, fun a h => ?_, ?_⟩
          · cases a <;> first | rfl | exact absurd h (by simp [lets])
          · rw [passChain]
            simp only [found]
            rfl
        -- The acts split into those made now and the roots that leave later.
        have parts := fun core left (e : start.2 = core ++ leaving left) (none' : Formed.Plain core) =>
          partition_leaving e fun a ha => plain a (none' a ha)
        have first : ReadyAt lookup False want [] (fun _ => True) (start.1, (start.2.partition keep).2) := by
          intro s hs
          have K := known s hs
          obtain ⟨core, left, e, none', cond⟩ := K.parts
          have none' := none' (List.cons_ne_nil _ _)
          exact ⟨K.wf, K.typed, core, _, (parts core left e none').2, fun _ => none',
            fun hf => ⟨(cond hf).1, fun _ h => by simp at h, trivial⟩⟩
        rw [step] at from_ ⊢
        obtain ⟨new, list, _⟩ := passChain_facts f inv base label rest
          ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) (j + 1)
          (pts ++ [({ base with tag := s!"{label} invariant {j}" },
            .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")])
        have here : ReadyAt lookup (rest ≠ []) want gone Q
            ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) := by
          intro st hst
          obtain ⟨s, hs, hf, transfer⟩ := from_ ({ base with tag := s!"{label} invariant {j}" },
            .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}") (by rw [list]; simp) _ _ _ _ rfl st hst
          have K := known s hs
          obtain ⟨core, left, e, none', cond⟩ := K.parts
          have none' := none' (List.cons_ne_nil _ _)
          obtain ⟨e1, e2⟩ := parts core left e none'
          have now := (first s hs).done hl stable_true hf
          dsimp only at now
          rw [e2] at hf transfer now
          have hf' := hf
          rw [FormsProof.actsFormed_append, Bool.and_eq_true] at hf'
          have w1 := applyAll_wf hl K.wf hf'.1
          have w2 := now.1
          obtain ⟨_, off, q⟩ := cond hf'.1
          obtain ⟨wf, types, kept⟩ := transfer w2
          dsimp only
          rw [e1]
          refine pending_left hl stable wf (fun r ty hr => (now.2.2 r ty (types r ty hr)).1)
            (fun r hr => ?_) (kept ?_) (.refl st)
          · have absent : (s.applyAll (core ++ leaving (left.filter fun r => !keep (.leave r)))).rootTyOf r =
                none → st.rootTyOf r = none := by
              intro missing
              cases hit : st.rootTyOf r with
              | none => rfl
              | some ty => exact absurd (missing.symm.trans (types r ty hit)) (by simp)
            rcases off r hr with h | h
            · cases hk : keep (.leave r) with
              | true => exact .inl (List.mem_filter.2 ⟨h, hk⟩)
              | false =>
                refine .inr (absent ?_)
                rw [applyAll_append, rootTyOf_leaving, ite_eq_left (List.mem_filter.2 ⟨h, by simp [hk]⟩)]
            · refine .inr (absent ?_)
              rw [applyAll_append, rootTyOf_leaving, h]
              split <;> rfl
          · rw [applyAll_append]
            exact stable _ _ (keeps_acts hl w1 hf'.2) q
        refine ih _ (j + 1) _ from_ ?_ here
        intro x hx q now i' site e
        rcases List.mem_append.1 hx with hx | hx
        · exact old x hx q now i' site e
        · rw [List.mem_singleton] at hx
          subst hx
          simp only [Into.invariant.injEq] at e
          obtain ⟨rfl, rfl, _, _⟩ := e
          exact first

/-- Each invariant statement of a walk takes an earlier point of it by acts
that keep the types `want` has, and so does its end, where the roots `gone`
have left once the last acts are made. -/
theorem chain_walked (hl : StateLaws σ) {S : SPt → Option (State σ)} {derives : State σ → Obligation → Bool}
    {want : String → σ.Ty → Prop} {gone : List String} {Q : State σ → Prop} (stable : Stable Q)
    (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (∀ x ∈ (passChain f inv base label start passed j pts).1, ∀ q now i site, x.2 = .invariant q now i site →
        ∀ st, S x.1 = some st → TableFrom S derives (fun _ _ => True) st (.invariant q now i site)) →
      (∀ x ∈ pts, ∀ q now i site, x.2 = .invariant q now i site → Ready S False want [] (fun _ => True) (q, now)) →
      Ready S (passed ≠ []) want gone Q start →
      (∀ x ∈ (passChain f inv base label start passed j pts).1, ∀ q now i site, x.2 = .invariant q now i site →
        Ready S False want [] (fun _ => True) (q, now)) ∧
      Ready S False want gone Q (passChain f inv base label start passed j pts).2.1 := by
  intro passed start j pts came
  exact chain_walked_at hl (lookup := S) stable f inv base label passed start j pts
    (fun x hx => direct_transfer hl stable (x := x) (came x hx))

end Kernel.DescribeProof.RootTypes
