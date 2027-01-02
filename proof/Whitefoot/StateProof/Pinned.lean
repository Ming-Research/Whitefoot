module

public import Whitefoot.StateProof.Identities
public import Whitefoot.StateProof.Follows

/-! # One valuation that stands for every valuation a path admits

What an edge gives is asked of every valuation the path admits at the arrival.
Where each of them gives the nodes of the state what one valuation gives them
(`Pinned`), it is enough to know the act taken under that one. An act keeps
this where the nodes it makes are computed from older ones, or take a content
that the act's evidence fixes. -/

@[expose] public section


namespace Kernel.StateProof
open Extend FollowsProof

variable {σ : StateSetting}

/-- Two valuations with one placement and one choice of join inputs that give
each node of a state one content. -/
structure Alike (st : State σ) (v w : SValuation) : Prop where
  place : v.place = w.place
  took : v.took = w.took
  same : evalAll σ v st = evalAll σ w st

namespace Alike

variable {st : State σ} {u v w : SValuation}

theorem refl (st : State σ) (v : SValuation) : Alike st v v := ⟨rfl, rfl, rfl⟩

theorem symm (h : Alike st v w) : Alike st w v := ⟨h.place.symm, h.took.symm, h.same.symm⟩

theorem trans (h : Alike st u v) (h' : Alike st v w) : Alike st u w :=
  ⟨h.place.trans h'.place, h.took.trans h'.took, h.same.trans h'.same⟩

theorem supply (v : SValuation) {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) : Alike st (v.supply batch) v :=
  ⟨rfl, rfl, evalAll_supply v st batch fresh⟩

end Alike

/-- Whether a node's content reads nothing of a valuation but the contents of
older nodes, the places of the roots and the inputs the joins took. A reference
formed of a place takes its key sets from the valuation, so it is not one. -/
def NodeKind.computed : NodeKind → Bool
  | .val (.lit _) | .val (.row ..) | .val (.construct ..) | .val (.read ..) | .val (.refRead ..) => true
  | .val (.slot ..) | .val (.projection ..) | .val (.extent _) | .val (.measure ..) => true
  | .ver (.value _) | .ver (.cond ..) | .ver (.joined ..) => true
  | .ver (.write _ _ w) | .ver (.slots _ _ _ w) => w != .effect
  | _ => false

theorem evalNode_computed {v w : SValuation} (place : v.place = w.place) (took : v.took = w.took)
    (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) (n : SNode σ)
    (made : NodeKind.computed n.kind = true) : evalNode σ v memo tyOf n = evalNode σ w memo tyOf n := by
  obtain ⟨b, o, t, p⟩ := v
  obtain ⟨b', o', t', p'⟩ := w
  obtain rfl : p = p' := place
  obtain rfl : t = t' := took
  obtain ⟨name, kind, ty⟩ := n
  cases kind with
  | val s => cases s <;> first | rfl | exact absurd made Bool.false_ne_true
  | ver s =>
    cases s with
    | write old q wk => cases wk <;> first | rfl | exact absurd made Bool.false_ne_true
    | slots old src q wk => cases wk <;> first | rfl | exact absurd made Bool.false_ne_true
    | _ => first | rfl | exact absurd made Bool.false_ne_true

/-- A node's content reads a valuation's own contents at the node's name alone. -/
theorem evalNode_named {v w : SValuation} (place : v.place = w.place) (took : v.took = w.took)
    (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) (n : SNode σ)
    (own : v.own n.name = w.own n.name) (base : v.base n.name = w.base n.name) :
    evalNode σ v memo tyOf n = evalNode σ w memo tyOf n := by
  obtain ⟨b, o, t, p⟩ := v
  obtain ⟨b', o', t', p'⟩ := w
  obtain rfl : p = p' := place
  obtain rfl : t = t' := took
  have given : ∀ r : RefTarget, r.given σ ⟨b, o, t, p⟩ memo tyOf n.name = r.given σ ⟨b', o', t, p⟩ memo tyOf n.name :=
    fun r => given_congr r rfl own (fun _ _ => rfl) (fun _ _ => rfl)
  change o n.name = o' n.name at own
  change b n.name = b' n.name at base
  unfold evalNode nodeContent
  simp only [own, base, given] <;> rfl

private theorem fold_same {v w : SValuation} {T : String → Option σ.Ty}
    (P : SNode σ → Prop) (step : ∀ n memo, P n → evalNode σ v memo T n = evalNode σ w memo T n) :
    ∀ (ns : List (SNode σ)), noRepeat (ns.map (·.name)) = true →
      (∀ n ∈ ns, P n ∨ contentIn (foldMemo σ v T ns) n.name = contentIn (foldMemo σ w T ns) n.name) →
        foldMemo σ v T ns = foldMemo σ w T ns
  | [], _, _ => rfl
  | n :: ns, once, h => by
    obtain ⟨out, once⟩ := noRepeat_cons (show noRepeat (n.name :: ns.map (·.name)) = true from once)
    have self : ∀ (x : Option Held) (l : List (String × Option Held)), contentIn ((n.name, x) :: l) n.name = x := by
      intro x l
      simp [contentIn]
    have rest := fold_same (v := v) (w := w) (T := T) P step ns once fun m mem => by
      rcases h m (List.mem_cons_of_mem _ mem) with made | here
      · exact .inl made
      have other : (m.name == n.name) = false := by
        have ne : m.name ≠ n.name := fun e => out (by rw [← e]; exact List.mem_map_of_mem mem)
        simpa using ne
      rw [foldMemo_cons, foldMemo_cons] at here
      exact .inr (by simpa only [contentIn, List.lookup_cons, other] using here)
    rcases h n List.mem_cons_self with made | head
    · rw [foldMemo_cons, foldMemo_cons, rest, step n _ made]
    · rw [foldMemo_cons, foldMemo_cons, self, self] at head
      rw [foldMemo_cons, foldMemo_cons, head, rest]

/-- Two valuations that agree on the nodes of a state agree on those of a
larger one where each new node is evaluated alike, whatever the older ones
give, or has one content under both. -/
theorem Alike.grown {st T : State σ} {v w : SValuation} (h : Alike st v w) (wf : st.WellFormed = true)
    (wfT : T.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    (new : ∀ n ∈ T.nodes, st.has n.name = false →
      (∀ memo, evalNode σ v memo T.tyOf n = evalNode σ w memo T.tyOf n) ∨
        contentIn (evalAll σ v T) n.name = contentIn (evalAll σ w T) n.name) :
    Alike T v w := by
  refine ⟨h.place, h.took, ?_⟩
  refine fold_same (fun n => ∀ memo, evalNode σ v memo T.tyOf n = evalNode σ w memo T.tyOf n)
    (fun _ memo made => made memo) T.nodes (wellFormed_iff.mp wfT).nodup ?_
  intro n mem
  cases old : st.has n.name with
  | false => exact new n mem old
  | true =>
    obtain ⟨m, found⟩ := Option.isSome_iff_exists.mp old
    have name : m.name = n.name := by simpa using List.find?_some found
    have here := List.mem_of_find?_eq_some found
    right
    rw [← name]
    change contentIn (evalAll σ v T) m.name = contentIn (evalAll σ w T) m.name
    rw [content_sub v wf wfT sub m here, content_sub w wf wfT sub m here, h.same]

/-- Two valuations that agree on the nodes of a state agree on those of a
larger one where each new node is computed or has one content under both. -/
theorem Alike.grow {st T : State σ} {v w : SValuation} (h : Alike st v w) (wf : st.WellFormed = true)
    (wfT : T.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    (new : ∀ n ∈ T.nodes, st.has n.name = false →
      NodeKind.computed n.kind = true ∨ contentIn (evalAll σ v T) n.name = contentIn (evalAll σ w T) n.name) :
    Alike T v w :=
  h.grown wf wfT sub fun n mem no =>
    (new n mem no).imp (fun made memo => evalNode_computed h.place h.took memo _ n made) id

/-- Two valuations that agree on the nodes of a state and are given the same
contents for each new node agree on a larger state. -/
theorem Alike.supplied {st T : State σ} {v w : SValuation} (h : Alike st v w) (wf : st.WellFormed = true)
    (wfT : T.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none)
    (all : ∀ n ∈ T.nodes, st.has n.name = false → (batch.lookup n.name).isSome = true) :
    Alike T (v.supply batch) (w.supply batch) := by
  refine ⟨h.place, h.took, ?_⟩
  refine fold_same (fun n => (batch.lookup n.name).isSome = true) (fun n memo made => ?_) T.nodes
    (wellFormed_iff.mp wfT).nodup ?_
  · obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp made
    exact evalNode_named (v := v.supply batch) (w := w.supply batch) h.place h.took memo _ n
      (by simp only [SValuation.supply, found, Option.getD_some])
      (by
        simp only [SValuation.supply, found]
        cases x with
        | none => rfl
        | some y => cases y <;> rfl)
  intro n mem
  cases old : st.has n.name with
  | false => exact .inl (all n mem old)
  | true =>
    obtain ⟨m, found⟩ := Option.isSome_iff_exists.mp old
    have name : m.name = n.name := by simpa using List.find?_some found
    have here := List.mem_of_find?_eq_some found
    right
    rw [← name]
    change contentIn (evalAll σ (v.supply batch) T) m.name = contentIn (evalAll σ (w.supply batch) T) m.name
    rw [content_sub _ wf wfT sub m here, content_sub _ wf wfT sub m here,
      evalAll_supply v st batch fresh, evalAll_supply w st batch fresh, h.same]

/-- Every valuation the path admits at an arrival gives the nodes of the state
there what the valuation `c` gives them. -/
structure Pinned (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) (c : SValuation) : Prop where
  place : c.place = a.place
  took : c.took = a.took
  every : ∀ u, prior u → CoversUnder σ st a u → KeepsInputs st c u

theorem Pinned.alike {st : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop} {c u : SValuation}
    (h : Pinned st a prior c) (wf : st.WellFormed = true) (given : prior u) (cover : CoversUnder σ st a u) :
    Alike st u c :=
  ⟨cover.2.1.trans h.place.symm, cover.1.trans h.took.symm, evalAll_kept (wellFormed_iff.mp wf) (h.every u given cover)⟩

/-- Where the path admits a valuation that covers the arrival, the one that
stands for all of them covers it too. -/
theorem Pinned.covers {st : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop} {c u : SValuation}
    (h : Pinned st a prior c) (wf : st.WellFormed = true) (given : prior u) (cover : CoversUnder σ st a u) :
    CoversUnder σ st a c :=
  have same := (h.alike wf given cover).symm
  coversUnder_same same.same same.took same.place cover

/-! ## What an act reads of a valuation -/

section Reads

variable {st : State σ} {v w : SValuation} (h : Alike st v w)
include h

theorem Alike.selected (memo : List (String × Option Held)) :
    RefTarget.selected v memo = RefTarget.selected w memo := by
  funext t
  unfold RefTarget.selected SValuation.holds
  rw [h.took]

theorem Alike.placeAtPath (root : String) (path : SPath) :
    Kernel.placeAtPath σ st v root path = Kernel.placeAtPath σ st w root path := by
  unfold Kernel.placeAtPath rangeAddress
  rw [h.same, h.place]

theorem Alike.placeUnder (root : String) (path : SPath) :
    Kernel.placeUnder σ st v root path = Kernel.placeUnder σ st w root path := h.placeAtPath _ _

theorem Alike.throughPlace (s : Store) (ref : String) (t : RefTarget) (path : SPath) :
    Kernel.throughPlace σ st v s ref t path = Kernel.throughPlace σ st w s ref t path := by
  unfold Kernel.throughPlace heldWithin rangeAddress
  simp only [h.placeAtPath, h.selected, h.same, h.place]

theorem Alike.throughReadPlace (s : Store) (ref : String) (t : RefTarget) (path : SPath) :
    Kernel.throughReadPlace σ st v s ref t path = Kernel.throughReadPlace σ st w s ref t path := by
  unfold Kernel.throughReadPlace
  simp only [h.throughPlace, h.selected, h.same, h.place]

theorem Alike.formalPlace (a : ArrivalAt σ) (root : String) (path : SPath) :
    Kernel.formalPlace σ st v a root path = Kernel.formalPlace σ st w a root path := by
  unfold Kernel.formalPlace
  rw [h.same]

theorem Alike.leads (a : ArrivalAt σ) (root : String) (path : SPath) :
    leadsAlike σ st v a root path = leadsAlike σ st w a root path := by
  unfold leadsAlike
  rw [h.placeUnder, h.formalPlace]

theorem Alike.tags (a : ArrivalAt σ) (root : String) (held : Option Held) :
    tagsAlike σ st v a root held = tagsAlike σ st w a root held := by
  unfold tagsAlike
  rw [h.same, h.place]

theorem Alike.extent (a : ArrivalAt σ) (root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term) :
    extentAt σ st v a root path ty extent = extentAt σ st w a root path ty extent := by
  unfold extentAt
  rw [h.leads, h.placeUnder, h.formalPlace, h.same]

theorem Alike.reference (a : ArrivalAt σ) (ref : String) : referenceValid st a v ref = referenceValid st a w ref := by
  unfold referenceValid heldReferenceValid
  rw [h.same]

theorem Alike.savedTarget (a : ArrivalAt σ) (ref : String) : SavedTarget st a v ref ↔ SavedTarget st a w ref := by
  unfold SavedTarget
  rw [h.same]

theorem Alike.target (s : Store) (t : RefTarget) (x : Held) (ty : σ.Ty) :
    targetAt σ st v s t x ty = targetAt σ st w s t x ty := by
  unfold targetAt
  rw [h.same, h.place]

theorem Alike.resolves {a : ArrivalAt σ} {ref : String} (from_ : TemporaryResolves σ st v a ref) :
    TemporaryResolves σ st w a ref := by
  intro none_ x t ty content type referent
  obtain ⟨r, one, at_, kept, led⟩ := from_ none_ x t ty (by rw [h.same]; exact content) type referent
  rw [h.selected, h.same] at one
  rw [h.target] at at_
  refine ⟨r, one, at_, kept, ?_⟩
  unfold rootSpots versionSpots at led
  simp only [h.selected, h.same] at led
  exact led

theorem Alike.writes {a : ArrivalAt σ} {ref : String} (from_ : WriteResolves σ st v a ref) :
    WriteResolves σ st w a ref := by
  intro none_ x t ty content type referent
  obtain ⟨r, one, at_, kept, led⟩ := from_ none_ x t ty (by rw [h.same]; exact content) type referent
  rw [h.selected, h.same] at one
  rw [h.target] at at_
  refine ⟨r, one, at_, kept, ?_⟩
  unfold rootSpots savedSpots versionSpots at led
  simp only [h.selected, h.same] at led
  exact led

theorem Alike.counted {path : SPath} (from_ : PathCounted σ st v path) : PathCounted σ st w path := by
  unfold PathCounted at from_ ⊢
  rw [← h.same]
  exact from_

end Reads

/-- The acts whose evidence reads nothing of a valuation but what `Alike` keeps:
all but the ones that take a constant's content or a run from it. -/
def Act.readsNodes : Act σ → Bool
  | .constant .. | .entries .. | .formRange .. | .slice .. => false
  | _ => true

/-- An act taken under one valuation is taken under another that agrees with it
on the state before the act and on the one after it. -/
theorem Alike.taken {st : State σ} {v w : SValuation} {act : Act σ} {a b : ArrivalAt σ} (h : Alike st v w)
    (next : Alike (st.perform act) v w) (reads : Act.readsNodes act = true)
    (known : ∀ name root path, act = .read name root path ∨ (∃ ty e, act = .form name root path ty (some e)) →
      st.versionRead root path = true)
    (measured : ∀ name root path m, act = .measureAt name root path m →
      (st.versionRead root path || st.measureKnown root path m) = true)
    (taken : ActTaken σ st v a b act) : ActTaken σ st w a b act := by
  have fresh : NewNodesTaken σ st v act → NewNodesTaken σ st w act := by
    intro nodes n mem new
    rw [← next.same]
    exact nodes n mem new
  cases act with
  | constant | entries | formRange | slice => exact absurd reads Bool.false_ne_true
  | write root place wk ver =>
    obtain ⟨p, c, valid, at_, gives, put, same, attributed, apart, typed, after, leads, leaves⟩ := taken
    exact ⟨p, c, valid, (h.placeUnder _ _).symm.trans at_, h.same ▸ gives, put, same, attributed, apart, typed, after,
      (h.leads _ _ _).symm.trans leads, leaves⟩
  | through ref place wk ver =>
    obtain ⟨t, p, c, mem, sel, one, valid, at_, gives, put, same, attributed, apart, typed, after, resolves, leaves⟩ := taken
    refine ⟨t, p, c, mem, ?_, ?_, valid.imp (h.reference _ _).symm.trans (h.savedTarget _ _).mp, (h.throughPlace _ _ _ _).symm.trans at_,
      h.same ▸ gives, put, same, attributed, apart, typed, after, h.writes resolves, leaves⟩
    · rw [← h.selected, ← h.same]
      exact sel
    · rw [← h.selected, ← h.same]
      exact one
  | declare y root x ver =>
    simp only [ActTaken] at taken ⊢
    rw [← h.same]
    exact taken
  | branch c truth site =>
    simp only [ActTaken] at taken ⊢
    rw [← h.same]
    exact taken
  | arm s arms k site =>
    simp only [ActTaken] at taken ⊢
    rw [← h.same]
    exact taken
  | binder x upper inside site =>
    simp only [ActTaken] at taken ⊢
    rw [← next.same]
    exact taken
  | read name root path =>
    obtain ⟨same, nodes, valid, holder, _, content⟩ := taken
    refine ⟨same, fresh nodes, valid, holder, ?_, ?_⟩
    · rw [known name root path (.inl rfl), Bool.true_or]
    · unfold ValueTyped
      rw [← next.same]
      exact content
  | readThrough name ref path =>
    obtain ⟨same, nodes, valid, t, p, c, ⟨one, k, holds, read⟩, at_, there, content⟩ := taken
    refine ⟨same, fresh nodes, (h.reference _ _).symm.trans valid, t, p, c, ⟨?_, k, ?_, ?_⟩,
      (h.throughReadPlace _ _ _ _).symm.trans at_, there, ?_⟩
    · rw [← h.selected, ← h.same]
      exact one
    · unfold SValuation.holds at holds ⊢
      rw [← h.took]
      exact holds
    · unfold State.selectedReadTargets at read ⊢
      rw [← h.selected, ← h.took, ← h.same]
      exact read
    · unfold ValueTyped
      have eq : evalAll σ v (st.readThrough name ref path) = evalAll σ w (st.readThrough name ref path) := next.same
      rw [← eq]
      exact content
  | measureAt name root path m =>
    obtain ⟨same, nodes, valid, _, content⟩ := taken
    refine ⟨same, fresh nodes, valid, ?_, ?_⟩
    · rw [measured name root path m rfl, Bool.true_or]
    · unfold MeasuredSourceTyped at content ⊢
      rw [← next.same]
      exact content
  | lengthOf name ref =>
    obtain ⟨same, nodes, valid, content⟩ := taken
    refine ⟨same, fresh nodes, (h.reference _ _).symm.trans valid, ?_⟩
    rw [← next.same]
    exact content
  | form name root path ty extent =>
    obtain ⟨same, nodes, valid, at_, _, keys⟩ := taken
    refine ⟨same, fresh nodes, valid, (h.extent _ _ _ _ _).symm.trans at_, ?_, ?_⟩
    · cases extent with
      | none => simp only [Option.isNone_none, Bool.true_or]
      | some e => rw [known name root path (.inr ⟨ty, e, rfl⟩), Bool.or_true, Bool.true_or]
    · rw [← next.same]
      refine ⟨keys.1, ?_, h.counted keys.2.2⟩
      rw [← h.placeUnder, ← h.tags]
      exact keys.2.1
  | refPart name ref path ty =>
    obtain ⟨same, nodes, valid, t, p, one, at_, keys⟩ := taken
    refine ⟨same, fresh nodes, (h.reference _ _).symm.trans valid, t, p, ?_, (h.throughReadPlace _ _ _
      _).symm.trans at_, ?_⟩
    · rw [← h.selected, ← h.same]
      exact one
    · rw [← next.same, ← h.same]
      refine ⟨keys.1, ?_, h.counted keys.2.2⟩
      rw [← h.throughPlace, ← h.tags]
      exact keys.2.1
  | atomic root ver ty site =>
    simp only [ActTaken, NewNodesTaken] at taken ⊢
    rw [← next.same]
    exact taken
  | leave root =>
    obtain ⟨same, nodes, left⟩ := taken
    exact ⟨same, fresh nodes, left⟩
  | measureThrough name ref path m =>
    obtain ⟨same, nodes, valid, ⟨t, one⟩, content⟩ := taken
    refine ⟨same, fresh nodes, (h.reference _ _).symm.trans valid, ⟨t, ?_⟩, ?_⟩
    · unfold State.selectedReadTargets at one ⊢
      rw [← h.selected, ← h.took, ← h.same]
      exact one
    · unfold MeasuredSourceTyped at content ⊢
      rw [← next.same]
      exact content
  | lit | row | construct | own =>
    obtain ⟨same, nodes⟩ := taken
    exact ⟨same, fresh nodes⟩

/-- What a check of one act has to give beside the act taken under the one
valuation: the contents supplied are those of the new nodes, and the ways a
valuation enters the act are all through nodes the state has. -/
structure ActPins (st : State σ) (act : Act σ) (batch : List (String × Option Held)) : Prop where
  fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none
  all : ∀ n ∈ (st.perform act).nodes, st.has n.name = false → (batch.lookup n.name).isSome = true
  reads : Act.readsNodes act = true
  known : ∀ name root path, act = .read name root path ∨ (∃ ty e, act = .form name root path ty (some e)) →
    st.versionRead root path = true
  measured : ∀ name root path m, act = .measureAt name root path m →
    (st.versionRead root path || st.measureKnown root path m) = true

/-- **An act under every admitted valuation, from the act under one.** The
nodes it makes are computed, or are values that its evidence fixes (`made`),
and the arrival's new places change no content (`keep`). -/
theorem Pinned.act {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop} {c : SValuation}
    {batch : List (String × Option Held)} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : act.formedIn st = true) (h : Pinned st a prior c) (pins : ActPins st act batch)
    (made : ∀ u, Alike st u (c.supply batch) → ActTaken σ st u a b act →
      ∀ n ∈ (st.perform act).nodes, st.has n.name = false → NodeKind.computed n.kind = true ∨
        (st.perform act).isVal n.name = true ∧
          contentIn (evalAll σ u (st.perform act)) n.name =
            contentIn (evalAll σ (c.supply batch) (st.perform act)) n.name)
    (keep : KeepsInputs (st.perform act) (c.supply batch) { c.supply batch with took := b.took, place := b.place })
    (taken : ActTaken σ st (c.supply batch) a b act) :
    (∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act) ∧
      Pinned (st.perform act) b (FromAct st act a b prior)
        { c.supply batch with took := b.took, place := b.place } := by
  obtain ⟨sub, wfT⟩ := Identities.perform_ok laws wf formed
  constructor
  · intro v given cover
    have one := h.alike wf given cover
    have old : Alike st (v.supply batch) (c.supply batch) :=
      (Alike.supply v pins.fresh).trans (one.trans (Alike.supply c pins.fresh).symm)
    exact ⟨batch, pins.fresh, old.symm.taken (one.supplied wf wfT sub pins.fresh pins.all).symm pins.reads pins.known
      pins.measured taken⟩
  · refine ⟨rfl, rfl, fun w from_ cover => ?_⟩
    obtain ⟨v, other, given, before, fresh, act_, output⟩ := from_
    have old : Alike st (v.supply other) (c.supply batch) :=
      (Alike.supply v fresh).trans ((h.alike wf given before).trans (Alike.supply c pins.fresh).symm)
    have new := made _ old act_
    have next : Alike (st.perform act) (v.supply other) (c.supply batch) :=
      old.grow wf wfT sub fun n mem no => (new n mem no).imp id And.right
    have down := Identities.keeps_down wf wfT sub keep
    have first : KeepsInputs st { c.supply batch with took := b.took, place := b.place } w := fun n mem => by
      rw [← down n mem, ← old.same]
      exact output.1 n mem
    have at_ : Alike st w { c.supply batch with took := b.took, place := b.place } :=
      ⟨cover.2.1, cover.1, evalAll_kept (wellFormed_iff.mp wf) first⟩
    have all := at_.grow wf wfT sub fun n mem no => (new n mem no).imp id fun val => by
      rw [← keep n mem, ← next.same]
      exact (output.2 n.name val.1).symm
    exact fun n mem => by rw [all.same]

/-! ## References formed of a place -/

/-- Whether each target of a reference is a place of its root, so that the
reference takes only its key sets from the valuation. -/
def NodeKind.placed : NodeKind → Bool
  | .val (.ref ts) => ts.all fun t => decide (t.capture = .plain) && t.projection.isNone
  | _ => false

private theorem given_plain {t : RefTarget} {v : SValuation} {memo : List (String × Option Held)}
    {tyOf : String → Option σ.Ty} {name : String} (capture : t.capture = .plain) (projection : t.projection = none) :
    t.given σ v memo tyOf name =
      match v.place t.root, contentValue memo t.ver, tyOf t.ver with
      | some p, some w, some ty =>
        (walkPath σ (contentIndex memo) w ty t.path).map fun (q, _) =>
          Held.ref ⟨p.root, p.path ++ q⟩ (((v.own name).map Held.selectors).getD [])
      | _, _, _ => none := by
  unfold RefTarget.given
  rw [capture, projection]
  rfl

/-- The key sets a reference of this kind holds are the ones the valuation
has at its name. -/
theorem placed_selectors {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {n : SNode σ} {h : Held} (kind : NodeKind.placed n.kind = true) (content : evalNode σ v memo tyOf n = some h) :
    h.selectors = ((v.own n.name).map Held.selectors).getD [] := by
  obtain ⟨name, kind_, ty⟩ := n
  cases kind_ with
  | ver => cases kind
  | val s =>
    cases s with
    | ref ts =>
      have inner := (Option.filter_eq_some_iff.1 content).1
      change (match ts.find? (RefTarget.selected v memo) with
        | some t => t.given σ v memo tyOf name
        | none => none) = some h at inner
      cases found : ts.find? (RefTarget.selected v memo) with
      | none =>
        rw [found] at inner
        cases inner
      | some t =>
        rw [found] at inner
        have plain := List.all_eq_true.1 kind t (List.mem_of_find?_eq_some found)
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at plain
        change t.given σ v memo tyOf name = some h at inner
        rw [given_plain plain.1 plain.2] at inner
        split at inner
        · obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 inner
          rfl
        · cases inner
    | _ => cases kind

/-- Two valuations that give a reference of this kind the same key sets
evaluate it alike. -/
theorem placed_same {v w : SValuation} (place : v.place = w.place) (took : v.took = w.took) {n : SNode σ}
    (kind : NodeKind.placed n.kind = true)
    (keys : ((v.own n.name).map Held.selectors).getD [] = ((w.own n.name).map Held.selectors).getD [])
    (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) :
    evalNode σ v memo tyOf n = evalNode σ w memo tyOf n := by
  obtain ⟨name, kind_, ty⟩ := n
  cases kind_ with
  | ver => cases kind
  | val s =>
    cases s with
    | ref ts =>
      have sel : RefTarget.selected v memo = RefTarget.selected w memo := by
        funext t
        unfold RefTarget.selected SValuation.holds
        rw [took]
      change Option.filter _ (match ts.find? (RefTarget.selected v memo) with
          | some t => t.given σ v memo tyOf name
          | none => none) =
        Option.filter _ (match ts.find? (RefTarget.selected w memo) with
          | some t => t.given σ w memo tyOf name
          | none => none)
      rw [sel]
      cases found : ts.find? (RefTarget.selected w memo) with
      | none => rfl
      | some t =>
        have plain := List.all_eq_true.1 kind t (List.mem_of_find?_eq_some found)
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at plain
        dsimp only
        rw [given_plain plain.1 plain.2, given_plain plain.1 plain.2, place]
        have keys : ((v.own name).map Held.selectors).getD [] = ((w.own name).map Held.selectors).getD [] := keys
        rw [keys]
    | _ => cases kind

/-- Whether each node an act makes is computed, or is the reference that the
act forms, whose key sets its evidence gives. -/
def State.makesPinned (st : State σ) (act : Act σ) : Bool :=
  (st.perform act).nodes.all fun n => st.has n.name || NodeKind.computed n.kind ||
    match act with
    | .form name .. => n.name == name && NodeKind.placed n.kind
    | _ => false

/-- The nodes such an act makes have one content under every valuation it is
taken under. -/
theorem made_of {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {u w : SValuation} (old : Alike st u w)
    (wf : st.WellFormed = true) (wfT : (st.perform act).WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ (st.perform act).nodes) (makes : State.makesPinned st act = true)
    (first : ActTaken σ st u a b act) (second : ActTaken σ st w a b act) :
    ∀ n ∈ (st.perform act).nodes, st.has n.name = false → NodeKind.computed n.kind = true ∨
      (st.perform act).isVal n.name = true ∧
        contentIn (evalAll σ u (st.perform act)) n.name = contentIn (evalAll σ w (st.perform act)) n.name := by
  obtain ⟨once, older, _, _⟩ := wf_parts wfT
  have formed : ∀ n ∈ (st.perform act).nodes, st.has n.name = false → NodeKind.computed n.kind = false →
      NodeKind.placed n.kind = true ∧
        ((u.own n.name).map Held.selectors).getD [] = ((w.own n.name).map Held.selectors).getD [] := by
    intro n mem new plain
    have one := List.all_eq_true.1 makes n mem
    rw [new, plain, Bool.false_or, Bool.false_or] at one
    cases act with
    | form name root path ty extent =>
      obtain ⟨same, placed⟩ := Bool.and_eq_true_iff.1 one
      have same : n.name = name := eq_of_beq same
      subst same
      refine ⟨placed, ?_⟩
      have keys : ∀ {x : SValuation}, ActTaken σ st x a b (.form n.name root path ty extent) →
          ((x.own n.name).map Held.selectors).getD [] = rootKeys st a root := by
        intro x taken
        obtain ⟨_, _, _, _, _, keys⟩ := taken
        obtain ⟨h, content, selectors⟩ := Option.map_eq_some_iff.1 keys.1
        have at_ := (fold_content x (st.perform (.form n.name root path ty extent)).tyOf _ once older n mem).symm.trans
          content
        exact (placed_selectors placed at_).symm.trans selectors
      exact (keys first).trans (keys second).symm
    | _ => cases one
  have all : Alike (st.perform act) u w := old.grown wf wfT sub fun n mem new => by
    left
    intro memo
    cases kind : NodeKind.computed n.kind with
    | true => exact evalNode_computed old.place old.took memo _ n kind
    | false =>
      obtain ⟨placed, keys⟩ := formed n mem new kind
      exact placed_same old.place old.took placed keys memo _
  intro n mem new
  cases kind : NodeKind.computed n.kind with
  | true => exact .inl rfl
  | false =>
    refine .inr ⟨?_, by rw [all.same]⟩
    have placed := (formed n mem new kind).1
    cases k : n.kind with
    | val s => exact isVal_of_node once mem k
    | ver s =>
      rw [k] at placed
      cases placed

end Kernel.StateProof
