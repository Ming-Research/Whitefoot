module

public import Whitefoot.DescribeProof.RootKeys.Transfers
public import Whitefoot.DescribeProof.KnownReferents.Code
public import Whitefoot.StateProof.Untouched
public import Whitefoot.DescribeProof.CallWriteApart

/-!
# Key sets along the symbolic code of one activation

The table determines the function of each predecessor, including a back
edge. Thus the invariant always refers to the same source bindings while
following a step, even if the code contains several functions with equally
named parameters.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootKeys

open StateProof StateProof.Extend KnownReferents
open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {G : SourceFn → KnownReferents.Fixes}

structure Paths (R : Reader) (src : SourceProgram) (G : SourceFn → KnownReferents.Fixes) : Prop where
  accepts : R.Accepts src
  reads : R.Reads src
  laws : StateLaws (R.setting src)
  sound : ∀ f ∈ (R.source src).fns, (G f).Sound
  walks : ∀ f ∈ (R.source src).fns, FnWalks (G f) (R.params src) (R.stateParams src) (R.source src) f

variable {p q : SPt} {st : State (R.setting src)} {a b a1 a2 : ArrivalAt (R.setting src)}
  {prior args out : SValuation → Prop} {f : SourceFn}

/-- The point chooses the function. Different functions may use the
same names for bindings with unrelated origins. -/
def ByFunction (R : Reader) (src : SourceProgram) (G : SourceFn → KnownReferents.Fixes)
    (p : SPt) (st : State (R.setting src)) (v : SValuation) (_ : ArrivalAt (R.setting src)) : Prop :=
  ∀ f ∈ (R.source src).fns, p.fn = f.name → Carries (G f) st v

def Here (R : Reader) (src : SourceProgram) (G : SourceFn → KnownReferents.Fixes)
    (p : SPt) (a : ArrivalAt (R.setting src)) (prior : SValuation → Prop) : Prop :=
  ∀ st, stateAt (R.symbolic src) (R.derives src) p = some st →
    ∀ f ∈ (R.source src).fns, p.fn = f.name → At (G f) st a prior

theorem here_iff : Here R src G p a prior ↔
    ∀ st, R.stateAt src p = some st → ∀ v, prior v → CoversUnder (R.setting src) st a v →
      ByFunction R src G p st v a :=
  ⟨fun h st hs v hv cover f hf fn => h st hs f hf fn v hv cover,
    fun h st hs f hf fn v hv cover => h st hs v hv cover f hf fn⟩

namespace Paths

variable (D : Paths R src G)
include D

theorem at_point (state : stateAt (R.symbolic src) (R.derives src) p = some st)
    (hf : f ∈ (R.source src).fns) (fn : p.fn = f.name) : WF st ∧ KnownReferents.Good (G f) st :=
  good_states D.accepts D.reads D.laws D.sound D.walks p st state f hf fn

theorem incoming (state : stateAt (R.symbolic src) (R.derives src) q = some st)
    (hf : f ∈ (R.source src).fns) (fn : q.fn = f.name) :
    IntoWalks (G f) f.name (SymCode.into (R.symbolic src) q) := by
  obtain ⟨sig, start, _⟩ := D.reads.entry f hf
  obtain ⟨i, mem⟩ := stated_entry D.reads state
  rw [into_entry (table_nodup R src D.reads) mem]
  exact (part_walks R src (D.walks f hf) start).1 _ (in_part D.reads hf mem fn)

/-- Back edges are in a separate list indexed by the loop header. -/
theorem back_edge {acts : List (Act (R.setting src))}
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q)
    (hf : f ∈ (R.source src).fns) (fn : q.fn = f.name) :
    p.fn = f.name ∧ KnownReferents.Walks (G f) acts := by
  change (p, acts) ∈ ((R.symbolic src).nexts.lookup q).getD [] at next
  cases found : (R.symbolic src).nexts.lookup q with
  | none => rw [found] at next; cases next
  | some xs =>
    rw [found] at next
    have mem := RootTypes.lookup_mem found
    rw [symbolic_nexts] at mem
    obtain ⟨g, hg, listed⟩ := List.mem_flatMap.1 mem
    obtain ⟨sig, start, _⟩ := D.reads.entry g hg
    have inTable : q ∈ (partOf R src g).table.map (·.1) := by
      obtain ⟨settled, table, _, nexts⟩ := part_nexts R src g
      rw [table]
      rw [nexts] at listed
      exact (nexts_in_table _ _ _ g settled start).subset (List.mem_map.2 ⟨_, listed, rfl⟩)
    obtain ⟨x, hx, eq⟩ := List.mem_map.1 inTable
    have same : g = f := same_of_nodup_map D.reads.functionKeys g hg f hf
      ((part_named R src D.reads hg x hx).symm.trans ((congrArg SPt.fn eq).trans fn))
    subst g
    exact (part_walks R src (D.walks f hf) start).2.1 _ listed (p, acts) next

theorem first {sig : EntrySig (R.setting src)} (into : SymCode.into (R.symbolic src) p = .entry sig)
    (arrival : EntryArrival (R.setting src) sig a) : Here R src G p a (fun _ => True) := by
  intro T state f hf fn
  have I := D.incoming state hf fn
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1
    (FormsProof.state_made (acceptedCodeFormed R src D.accepts D.reads).1 state)
  rw [into] at made I
  simp only [transferRule, Option.some.injEq] at made
  subst made
  subst eq
  obtain ⟨wf, g⟩ := good_entry D.laws arrival.1 (show KnownReferents.Enters (G f) sig from I)
  exact measures D.laws (D.sound f hf) wf g (fun v _ _ => entry D.laws (D.sound f hf) arrival.1 I v)

theorem acted {acts : List (Act (R.setting src))} (before : Here R src G p a prior)
    (state : stateAt (R.symbolic src) (R.derives src) p = some st)
    (hf : f ∈ (R.source src).fns) (fn : p.fn = f.name) (walk : KnownReferents.Walks (G f) acts)
    (formed : st.actsFormed acts = true) (taken : ActsTaken (R.setting src) st acts a b prior out) :
    WF (st.applyAll acts) ∧ KnownReferents.Good (G f) (st.applyAll acts) ∧ At (G f) (st.applyAll acts) b out := by
  obtain ⟨wf, g⟩ := D.at_point state hf fn
  obtain ⟨wt, gt⟩ := walk.done D.laws (D.sound f hf) wf g formed
  exact ⟨wt, gt, along D.laws (D.sound f hf) walk wf g (before st state f hf fn) formed acts []
    (List.append_nil acts).symm taken⟩

theorem step (before : Here R src G p a prior)
    (move : SymStep (R.symbolic src) (R.derives src) p a prior q b out) : Here R src G q b out := by
  intro T state f hf fn
  have S := D.sound f hf
  have I := D.incoming state hf fn
  have formed := acceptedCodeFormed R src D.accepts D.reads
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made formed.1 state)
  obtain ⟨back, _⟩ := FormsProof.formed_into formed state
  obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts formed state
  subst eq
  cases move with
  | step _ _ acts st _ _ _ _ into at_ taken =>
    rw [into] at made formedIn I
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    obtain ⟨wf, g, held⟩ := D.acted before at_ hf I.1 I.2 formedIn taken
    exact measures D.laws S wf g held
  | join _ j fork inputs i _ acts st _ _ _ _ into input at_ taken =>
    rw [into] at made formedIn I
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joinedIn⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hfs hs =>
      rw [hfs, hs] at joinedIn
      have ok : joinFormed j fs sts = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 joinedIn).1).1
      rw [Option.some.injEq] at made
      subst made
      have ready : ∀ y ∈ inputs, ∀ s, stateAt (R.symbolic src) (R.derives src) y.1 = some s →
          s.actsFormed y.2 = true := by
        intro y hy s hs'
        have one := List.all_eq_true.1 each y hy
        change ((stateAt (R.symbolic src) (R.derives src) y.1).map (·.actsFormed y.2)).getD true = true at one
        rw [hs'] at one
        exact one
      have states : ∀ t ∈ sts, WF t ∧ KnownReferents.Good (G f) t := by
        intro t ht
        obtain ⟨y, hy, eq⟩ := FormsProof.mapM_from inputs sts hs t ht
        obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 eq
        obtain ⟨wf, g⟩ := D.at_point hs' hf (I y hy).1
        exact (I y hy).2.done D.laws S wf g (ready y hy s hs')
      obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts hs i _ input
      replace eq : (stateAt (R.symbolic src) (R.derives src) p).map (·.applyAll acts) = some t := eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      have mem := List.mem_of_getElem? input
      have held := D.acted before at_ hf (I _ mem).1 (I _ mem).2 (ready _ mem st at_) taken
      exact joined D.laws S place ok states held.2.2
  | headerEnter _ _ acts info st _ _ _ _ into at_ taken =>
    rw [into] at made formedIn I
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨wf, g, held⟩ := D.acted before at_ hf I.1.1 I.1.2 formedIn.1.1.1 taken
    obtain ⟨wt, gt⟩ := good_header D.laws S (R.derives src) wf g I.2 formedIn.1.1.2
    exact measures D.laws S wt gt
      (header_keeps D.laws S _ formedIn.1.1.2 I.2 wf g wf g (.inl rfl) held)
  | headerNext _ _ e acts eacts info st est _ _ _ _ into next entering at_ taken =>
    rw [into] at made formedIn I
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨name, walk⟩ := D.back_edge next hf fn
    obtain ⟨wf, g, held⟩ := D.acted before at_ hf name walk (back _ _ next st at_) taken
    obtain ⟨we, ge⟩ := D.at_point entering hf I.1.1
    obtain ⟨wE, gE⟩ := I.1.2.done D.laws S we ge formedIn.1.1.1
    obtain ⟨wt, gt⟩ := good_header D.laws S (R.derives src) wE gE I.2 formedIn.1.1.2
    exact measures D.laws S wt gt (header_keeps D.laws S _ formedIn.1.1.2 I.2 wE gE wf g
      (.inr (among _ _ st next at_)) held)
  | invariant _ _ acts inv site st _ _ _ _ into at_ taken =>
    rw [into] at made formedIn I
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨wf, g, held⟩ := D.acted before at_ hf I.1 I.2 formedIn.1.1 taken
    obtain ⟨wt, gt⟩ := good_invariant D.laws S (R.derives src) wf g inv site
    exact measures D.laws S wt gt (invariant_keeps D.laws S _ wf g inv site held)

theorem returned (before : Here R src G p a prior)
    (back : SymReturn (R.symbolic src) (R.derives src) p a prior a1 args a2 q b out) : Here R src G q b out := by
  intro T state f hf fn
  have S := D.sound f hf
  have I := D.incoming state hf fn
  have formed := acceptedCodeFormed R src D.accepts D.reads
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made formed.1 state)
  obtain ⟨_, _, formedIn⟩ := FormsProof.formed_into formed state
  subst eq
  cases back with
  | mk _ _ pre post info st _ _ _ _ _ _ _ params result into at_ taken _ _ _ _ rest =>
    rw [into] at made formedIn I
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨preOk, callOk⟩, postOk⟩ := formedIn
    obtain ⟨wf, g, held⟩ := D.acted before at_ hf I.1 I.2.1 preOk taken
    obtain ⟨wc, gc⟩ := good_call D.laws S wf g callOk
    obtain ⟨wt, gt⟩ := I.2.2.done D.laws S wc gc postOk
    exact measures D.laws S wt gt (along D.laws S I.2.2 wc gc (called D.laws S wf g callOk held)
      postOk post [] (List.append_nil post).symm rest)

/-- An admitted valuation covering the earlier arrival also covers the
settled one. Agreement there lets us use any other covering valuation. -/
theorem settled (covered : StepStaysCovered) (sound : DerivesSound (R.setting src) (R.derives src))
    (before : Here R src G p a prior) (run : R.Run src p a prior)
    (keeps : Settles (R.symbolic src) (R.derives src) p prior a b) (took : b.took = a.took) :
    Here R src G p b prior := by
  intro T state f hf fn w _ after
  obtain ⟨wf, g⟩ := D.at_point state hf fn
  obtain ⟨s, v, hs, admit, cover, carried⟩ := covered _ _ _ _ _ _ D.laws sound D.accepts.headers
    (acceptedCodeFormed R src D.accepts D.reads) run
  rw [state] at hs
  cases hs
  have now := (untouchedKeepsCovered _ T a b v D.laws wf.wellFormed cover carried keeps.1 keeps.2.1 took
    (keeps.2.2 T state v admit cover)).1
  exact same_store (D.sound f hf) wf g now wf g after rfl rfl (fun _ _ h => h)
    (before T state f hf fn v admit cover)

/-- A transfer may start with the argument acts of a call or with the
acts that receive its result. Both lists belong to the same function. -/
theorem listed {acts : List (Act (R.setting src))}
    (mem : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (hf : f ∈ (R.source src).fns) (fn : p.fn = f.name) : KnownReferents.Walks (G f) acts := by
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R src mem
  obtain ⟨sig, start, _⟩ := D.reads.entry g hg
  obtain ⟨table, nexts, starts⟩ := part_walks R src (D.walks g hg) start
  have take : ∀ {q : SPt} {s : Option (State (R.setting src))} {as : List (Act (R.setting src))},
      q.fn = g.name → KnownReferents.Walks (G g) as →
      (p, some st, acts) = (q, s, as) → KnownReferents.Walks (G f) acts := by
    intro q s as here walk e
    obtain ⟨ep, e⟩ := Prod.mk.inj e
    have same := same_of_nodup_map D.reads.functionKeys g hg f hf
      (here.symm.trans ((congrArg SPt.fn ep.symm).trans fn))
    rw [← same, (Prod.mk.inj e).2]
    exact walk
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · have I := table t ht
    obtain ⟨_, into⟩ := t
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ => exact take I.1 I.2 (List.mem_singleton.1 hx)
    | header q as h => exact take I.1.1 I.1.2 (List.mem_singleton.1 hx)
    | join j fork inputs =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      exact take (I y hy).1 (I y hy).2 e.symm
    | continuation q pre info post =>
      rcases List.mem_cons.1 hx with e | hx
      · exact take I.1 I.2.1 e
      · exact take I.1 I.2.2 (List.mem_singleton.1 hx)
  · exact take (nexts n hn y hy).1 (nexts n hn y hy).2 e
  · exact take (starts s hs).1 (starts s hs).2 e

/-- A row can resume at a call continuation before the next machine
point. Its arguments have already been taken from the standing arrival. -/
theorem edge_start {m : Machine SourcePt} {ms : List (Machine SourcePt)} {s : StrandId} {frame : Frame SourcePt}
    (stands : ∀ inputs, R.Standing src m ms s frame.readAct (SPt.of frame.point)
      (R.reading src m ms s frame) inputs →
      Here R src G (SPt.of frame.point) (R.reading src m ms s frame) inputs)
    (origin : EdgeFrom R src m ms s frame st a prior)
    (hf : f ∈ (R.source src).fns) (fn : (SPt.of frame.point).fn = f.name) :
    WF st ∧ KnownReferents.Good (G f) st ∧ At (G f) st a prior := by
  cases origin with
  | point st inputs state standing =>
    obtain ⟨wf, g⟩ := D.at_point state hf fn
    exact ⟨wf, g, stands _ standing st state f hf fn⟩
  | called q before after info st inputs args a1 targs own r into state standing taken _ _ =>
    obtain ⟨callOk, mem⟩ := CallWriteApart.call_formed D.accepts D.reads into state
    have formed := transfers_formed R src D.accepts D.reads _ _ _ mem
    obtain ⟨wf, g, held⟩ := D.acted (stands inputs standing) state hf fn (D.listed mem hf fn) formed taken
    obtain ⟨wt, gt⟩ := good_call D.laws (D.sound f hf) wf g callOk
    exact ⟨wt, gt, called D.laws (D.sound f hf) wf g callOk held⟩

/-- Read the keys after any prefix of the transfer, whether the transfer
starts at the point of the row or resumes after its call. -/
theorem binding (start : WF st ∧ KnownReferents.Good (G f) st ∧ At (G f) st a prior)
    {acts pre post : List (Act (R.setting src))}
    (mem : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (eq : acts = pre ++ post)
    (taken : ActsTaken (R.setting src) st pre a b prior out)
    {v : SValuation} (admit : out v) (cover : CoversUnder (R.setting src) (st.applyAll pre) b v)
    (hf : f ∈ (R.source src).fns) (fn : p.fn = f.name) {r root : String} {place : Place} {h : Held}
    (refers : (G f).refers r root) (there : b.place r = some place) (get : b.store.get? place = some h)
    (present : ((st.applyAll pre).rootVer r).isSome = true)
    (valid : formalValid (st.applyAll pre) b root = true) :
    h.selectors = rootKeys (st.applyAll pre) b root := by
  have S := D.sound f hf
  obtain ⟨wf, g, before⟩ := start
  have walk := D.listed mem hf fn
  have formed := transfers_formed R src D.accepts D.reads p st acts mem
  have held := along D.laws S walk wf g before formed pre post eq taken v admit cover
  obtain ⟨wt, gt⟩ := walk.good D.laws S wf g formed pre post eq
  obtain ⟨ver, hv⟩ := Option.isSome_iff_exists.1 present
  refine (held r root ver refers hv h ?_).trans (keys_eq S wt gt cover refers valid)
  rw [stored S wt gt cover ((G f).whole_of refers) hv, there]
  exact get

end Paths

end Kernel.DescribeProof.RootKeys
