import Whitefoot.DescribeProof.Forms.Acts
import Whitefoot.DescribeProof.Forms.Held
import Whitefoot.StateProof.Bounds.Places
import Whitefoot.StateProof.Extend.Acts

/-!
# The versions follow the store through a row's acts (part L8, #2025)

`WritesTake.follows` says that the versions of the reference parameters'
referents follow the store after an act that changes it. After any act that
leaves the store (`leavesStore`), opens no object's state and lets no root leave they follow it as before
(`act_follows`): the act gives the state values and facts, and a named
constant's first read a root of its own, so each reference parameter, its
capture and its referent's version stay (`KeepsFormals`). They do after a root
of the function's own has left (`leave_follows`). So the versions follow the
store after the acts of an edge a row has taken (`along_follows`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-! ## A state with the same reference parameters -/

/-- `T` has the values of `S`, the same reference parameters, and their
referents at the same versions. -/
structure KeepsFormals (S T : State σ) : Prop where
  nodes : ∀ n ∈ S.nodes, n ∈ T.nodes
  formal : ∀ r, T.formal? r = S.formal? r
  roots : ∀ r ver, (S.formal? r).isSome = true → ((r, ver) ∈ T.roots ↔ (r, ver) ∈ S.roots)

theorem KeepsFormals.trans {S T U : State σ} (h : KeepsFormals S T) (g : KeepsFormals T U) : KeepsFormals S U :=
  ⟨fun n mem => g.nodes n (h.nodes n mem), fun r => (g.formal r).trans (h.formal r), fun r ver some_ =>
    (g.roots r ver (by rw [h.formal]; exact some_)).trans (h.roots r ver some_)⟩

theorem held_itself (o : Option Held) : sameHeld o o = true := by
  cases o with
  | none => rfl
  | some h => cases h <;> simp [sameHeld, Held.same]

/-- A root of the function's own holds its version's content, where the state
covers the arrival. -/
theorem own_follows {T : State σ} {b : ArrivalAt σ} {w : SValuation} (cover : CoversUnder σ T b w) {r ver : String}
    (mem : (r, ver) ∈ T.roots) (own : T.formal? r = none) (captures : List (String × FormalReads × Held)) :
    rootFollows σ T b (evalAll σ w T) captures r ver = true := by
  obtain ⟨p, at_, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at at_ agree
  unfold RootAgreement at agree
  rw [own] at agree
  obtain ⟨now, typed, entered⟩ := agree
  have fine : ∀ {h : Option Held} {ty : Option σ.Ty} {m : String},
      (∀ x t, h = some x → ty = some t → typedHeld σ x t = true) → typedProblem σ h ty m = [] := by
    intro h ty m all
    cases h with
    | none => rfl
    | some x =>
      cases ty with
      | none => rfl
      | some t =>
        show problemUnless (typedHeld σ x t) m = []
        rw [all x t rfl rfl]
        rfl
  have ordinary : ordinaryRootProblems σ T b (evalAll σ w T) r ver p = [] := by
    unfold ordinaryRootProblems
    rw [← now, held_itself, fine typed]
    cases has : T.has (entryVerName r) with
    | false => rfl
    | true =>
      obtain ⟨here, typed'⟩ := entered has
      rw [← here, held_itself, fine typed']
      rfl
  unfold rootFollows
  rw [own]
  dsimp only
  unfold rootProblems
  rw [at_]
  dsimp only
  unfold placedRootProblems
  rw [own]
  dsimp only
  rw [ordinary]
  rfl

/-- What is asked of a root reads the captures as a set. -/
theorem rootFollows_captures {st : State σ} {a : ArrivalAt σ} {memo : List (String × Option Held)}
    {xs ys : List (String × FormalReads × Held)} (same : ∀ x, x ∈ xs ↔ x ∈ ys) (r ver : String) :
    rootFollows σ st a memo xs r ver = rootFollows σ st a memo ys r ver := by
  have any : ∀ (g : String × FormalReads × Held → List Place) (f : Place → Bool),
      (xs.flatMap g).any f = (ys.flatMap g).any f := by
    intro g f
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    simp only [List.mem_flatMap, same]
  unfold rootFollows
  simp only [any]

/-- The versions follow a store in a state with the same reference parameters
as they did. -/
theorem follows_kept {S T : State σ} (hS : S.WellFormed = true) (hT : T.WellFormed = true) (kept : KeepsFormals S T)
    {v w : SValuation} (keeps : KeepsInputs S v w) {a b : ArrivalAt σ} (store : b.store = a.store)
    (follows : versionsFollow σ S v a = true) (cover : CoversUnder σ T b w) : versionsFollow σ T w b = true := by
  have content : ∀ {y : String}, S.has y = true → contentIn (evalAll σ w T) y = contentIn (evalAll σ v S) y := by
    intro y has
    obtain ⟨n, mem, rfl⟩ := node_of_has has
    rw [content_sub w hS hT kept.nodes n mem, keeps n mem]
  have capture : ∀ {r : String} {d : FormalReads}, S.formal? r = some d →
      contentIn (evalAll σ w T) d.capture = contentIn (evalAll σ v S) d.capture := fun {r d} formal =>
    content (has_of_isVal (wf_known hS (r, d) (known_of_formal formal)).2)
  have captures : ∀ x, x ∈ capturesOf T (evalAll σ w T) ↔ x ∈ capturesOf S (evalAll σ v S) := by
    intro x
    unfold capturesOf
    rw [List.mem_filterMap, List.mem_filterMap]
    constructor
    · rintro ⟨⟨r, ver⟩, mem, eq⟩
      obtain ⟨d, formal, eq⟩ := Option.bind_eq_some_iff.1 eq
      have formal : S.formal? r = some d := (kept.formal r).symm.trans formal
      rw [capture formal] at eq
      refine ⟨(r, ver), (kept.roots r ver (by rw [formal]; rfl)).1 mem, ?_⟩
      show (S.formal? r).bind _ = some x
      rw [formal, Option.bind_some]
      exact eq
    · rintro ⟨⟨r, ver⟩, mem, eq⟩
      obtain ⟨d, formal, eq⟩ := Option.bind_eq_some_iff.1 eq
      have formal : S.formal? r = some d := formal
      rw [← capture formal] at eq
      refine ⟨(r, ver), (kept.roots r ver (by rw [formal]; rfl)).2 mem, ?_⟩
      show (T.formal? r).bind _ = some x
      rw [kept.formal r, formal, Option.bind_some]
      exact eq
  rw [versionsFollow_eq] at follows ⊢
  refine List.all_eq_true.2 ?_
  rintro ⟨r, ver⟩ mem
  show rootFollows σ T b (evalAll σ w T) (capturesOf T (evalAll σ w T)) r ver = true
  cases formal : S.formal? r with
  | none => exact own_follows cover mem ((kept.formal r).trans formal) _
  | some d =>
    have there := (kept.roots r ver (by rw [formal]; rfl)).1 mem
    have old : rootFollows σ S a (evalAll σ v S) (capturesOf S (evalAll σ v S)) r ver = true :=
      List.all_eq_true.1 follows _ there
    have value : contentValue (evalAll σ w T) ver = contentValue (evalAll σ v S) ver := by
      unfold contentValue
      rw [content (has_of_isVer (wf_rootVer hS (r, ver) there))]
    rw [rootFollows_captures captures, ← old]
    unfold rootFollows
    rw [kept.formal r, formal]
    dsimp only
    rw [capture formal, value, store]

/-! ## The acts that change no store -/

theorem KeepsFormals.quiet {S T : State σ} (h : Quiet S T) : KeepsFormals S T :=
  ⟨h.adds.nodes, h.formal?, fun r ver _ => by rw [h.roots]⟩

/-- A named constant's first read gives the state a root that is no reference
parameter's. -/
theorem constant_formals (laws : StateLaws σ) {st : State σ} (w : WF st) {name k : String}
    (formed : (Act.constant name k : Act σ).formedIn st = true) :
    KeepsFormals st (st.perform (.constant name k)) := by
  have adds := perform_addsWF laws w _ formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨ty, folded, known, _, unentered, root, node⟩ := constantFormed_spec formed.2
  have made := constRoot_spec laws w.wellFormed known root node
  have rest : Grown (st.constRoot k) (st.constRead name k) := by
    have read := grown_readInto (st.constRoot k) name (State.constRootName k) []
    unfold State.constRead
    dsimp only
    split
    · exact read.trans ((grown_addFact _ _ _ _ (by decide)).trans (grown_addFact _ _ _ _ (by decide)))
    · exact read
  refine ⟨adds.1.nodes, fun r => (formal?_of_eq rest.known rest.names r).trans
    (formal?_of_eq made.known made.names r), fun r ver some_ => ?_⟩
  have other : r ≠ State.constRootName k := by
    rintro rfl
    obtain ⟨d, eq⟩ := Option.isSome_iff_exists.1 some_
    rw [has_of_isVer (w.known _ (known_of_formal eq)).entry] at unentered
    cases unentered
  show (r, ver) ∈ (st.constRead name k).roots ↔ _
  rw [rest.roots]
  constructor
  · intro mem
    rcases made.roots _ mem with old | new
    · exact old
    · exact absurd (Prod.mk.inj new).1 other
  · intro mem
    unfold State.constRoot
    dsimp only
    split
    · refine List.mem_cons_of_mem _ (List.mem_filter.2 ⟨?_, bne_iff_ne.2 other⟩)
      rw [addNode_roots]
      exact mem
    · exact mem

/-- Exclude every write and declaration. Unlike `Act.changesStore`, this
also excludes writes of a call's effects. -/
def leavesStore : Act σ → Bool
  | .write .. | .through .. | .declare .. => false
  | _ => true

/-- An act that changes no store and writes no effect leaves the store. -/
theorem leaves_store {act : Act σ} (changes : act.changesStore = false)
    (stated : DescribeProof.Formed.writesEffect act = false) : leavesStore act = true := by
  cases act with
  | write _ _ w _ | through _ _ w _ =>
    cases w <;> first | (cases stated; done) | cases changes
  | declare => cases changes
  | _ => rfl

/-- An act that leaves the store, opens no object's state and lets no root leave
keeps the reference parameters. -/
theorem act_formals (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (formed : act.formedIn st = true)
    (still : leavesStore act = true) (within : DescribeProof.Formed.crosses act = false) :
    KeepsFormals st (st.perform act) := by
  by_cases only : act.quiet = true
  · exact .quiet (perform_quiet laws w act formed only).1
  · cases act with
    | constant name k => exact constant_formals laws w formed
    | write => cases still
    | through => cases still
    | declare => cases still
    | atomic => cases within
    | leave => cases within
    | _ => exact absurd rfl only

theorem act_store {st : State σ} {v : SValuation} {a a' : ArrivalAt σ} {act : Act σ} (taken : ActTaken σ st v a a' act)
    (still : leavesStore act = true) (within : DescribeProof.Formed.crosses act = false) : a' = a := by
  cases act with
  | write => cases still
  | through => cases still
  | declare => cases still
  | atomic => cases within
  | leave => cases within
  | branch => exact taken.2.2
  | _ => exact taken.1

/-- After such an act the versions follow the store as they did. -/
theorem act_follows (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) (still : leavesStore act = true)
    (within : DescribeProof.Formed.crosses act = false) {a a' : ArrivalAt σ} {prior : SValuation → Prop}
    (follows : ∀ v, prior v → CoversUnder σ st a v → versionsFollow σ st v a = true) :
    ∀ w, FromAct st act a a' prior w → CoversUnder σ (st.perform act) a' w →
      versionsFollow σ (st.perform act) w a' = true := by
  intro w from_ cover
  obtain ⟨v, holds, covers, keeps⟩ := fromAct_keeps from_
  obtain ⟨_, _, _, _, _, taken, _⟩ := from_
  have w' := wellFormed_iff.1 wf
  exact follows_kept wf (perform_addsWF laws w' act formed).2.wellFormed (act_formals laws w' formed still within)
    keeps (congrArg ArrivalAt.store (act_store taken still within)) (follows v holds covers) cover

/-- They do after a root of the function's own has left scope. -/
theorem leave_follows {st : State σ} (wf : st.WellFormed = true) {root : String} (own : st.formal? root = none)
    {a a' : ArrivalAt σ} {prior : SValuation → Prop}
    (follows : ∀ v, prior v → CoversUnder σ st a v → versionsFollow σ st v a = true) :
    ∀ w, FromAct st (.leave root) a a' prior w → CoversUnder σ (st.perform (.leave root)) a' w →
      versionsFollow σ (st.perform (.leave root)) w a' = true := by
  intro w from_ cover
  obtain ⟨v, holds, covers, keeps⟩ := fromAct_keeps from_
  obtain ⟨_, _, _, _, _, taken, _⟩ := from_
  have after : (st.leave root).WellFormed = true := wellFormed_iff.2 (leave_wf (wellFormed_iff.1 wf) root).2
  have keeps' : KeepsInputs (st.leave root) v w := fun n mem => by
    have same := keeps n mem
    rw [evalAll_of_nodes (st := st) (st' := st.leave root) v rfl,
      evalAll_of_nodes (st := st) (st' := st.leave root) w rfl] at same
    exact same
  exact follows_kept (S := st.leave root) (T := st.leave root) after after
    ⟨fun _ mem => mem, fun _ => rfl, fun _ _ _ => .rfl⟩ keeps' (congrArg ArrivalAt.store taken.1)
    (versions_leave own (follows v holds covers)) cover

/-! ## The acts of a row's edge -/

section Edge

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)}

/-- The versions go on following the arrival's store through more acts of an edge.
What is asked of the acts that change the store is `FollowsAfter`, which a
strand's row gives while it is ready and an edge's own check gives of a strand
that waits. -/
theorem more_follow {origin : ArrivalAt (R.setting src)} (laws : StateLaws (R.setting src))
    (writes : ∀ act : Act (R.setting src), act.changesStore = true → FollowsAfter R src m prior s f act)
    (from_ : EdgeFrom R src m prior s f st0 origin inputs) (wf : st0.WellFormed = true)
    (formed : ∀ acts, (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true) :
    ∀ (todo before : List (Act (R.setting src))) {b : ArrivalAt (R.setting src)} {mid : SValuation → Prop},
      ActsTaken (R.setting src) st0 before origin b inputs mid →
      (∀ v, mid v → CoversUnder (R.setting src) (st0.applyAll before) b v →
        versionsFollow (R.setting src) (st0.applyAll before) v b = true) →
      ActsTaken (R.setting src) (st0.applyAll before) todo b a mid held → OnEdge R src f st0 (before ++ todo) →
      (∀ act ∈ todo, DescribeProof.Formed.writesEffect act = false) →
      (∀ act ∈ todo, DescribeProof.Formed.crosses act = true → ∃ root, act = .leave root) →
      (∀ pre root post, todo = pre ++ .leave root :: post → (st0.applyAll (before ++ pre)).formal? root = none) →
      ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll (before ++ todo)) a v →
        versionsFollow (R.setting src) (st0.applyAll (before ++ todo)) v a = true
  | [], before, b, mid, _, now, rest, _, _, _, _ => by
    cases rest
    rw [List.append_nil]
    exact now
  | act :: todo, before, b, mid, first, now, rest, edge, stated, each, owned => by
    obtain ⟨b', out, one, weaker, tail⟩ : ∃ b' out,
        ActsTaken (R.setting src) (st0.applyAll before) [act] b b' mid out ∧
        (∀ v, out v → FromAct (st0.applyAll before) act b b' mid v) ∧
        ActsTaken (R.setting src) ((st0.applyAll before).perform act) todo b' a out held := by
      cases rest with
      | cons _ _ _ _ b' _ _ _ taken tail =>
        exact ⟨b', _, .cons _ _ _ _ _ _ _ _ taken (.nil _ _ _), fun _ h => h, tail⟩
      | known _ _ _ _ b' _ _ x h _ value taken tail =>
        exact ⟨b', _, .known _ _ _ _ _ _ _ x h _ value taken (.nil _ _ _), fun _ h => h.1, tail⟩
    have eq : st0.applyAll (before ++ [act]) = (st0.applyAll before).perform act := by
      rw [State.applyAll_append]
      rfl
    obtain ⟨after, mem⟩ := edge
    have next : ∀ v, out v →
        CoversUnder (R.setting src) (st0.applyAll (before ++ [act])) b' v →
          versionsFollow (R.setting src) (st0.applyAll (before ++ [act])) v b' = true := by
      rw [eq]
      cases changes : act.changesStore with
      | true =>
        exact writes act changes _ _ _
          ⟨st0, _, before, todo ++ after, inputs, by simpa using mem, rfl, from_, first⟩
          _ _ one now
      | false =>
        have all := formed _ mem
        rw [List.append_assoc, actsFormed_append, Bool.and_eq_true] at all
        have here := all.2
        simp only [List.cons_append, State.actsFormed, Bool.and_eq_true] at here
        have whole := acts_wellFormed laws wf all.1
        cases crossed : DescribeProof.Formed.crosses act with
        | false =>
          exact fun v hv => act_follows laws whole here.1
            (leaves_store changes (stated act List.mem_cons_self)) crossed now v (weaker v hv)
        | true =>
          obtain ⟨root, rfl⟩ := each act List.mem_cons_self crossed
          have own := owned [] root todo rfl
          rw [List.append_nil] at own
          exact fun v hv => leave_follows whole own now v (weaker v hv)
    have go := more_follow laws writes from_ wf formed todo (before ++ [act]) (first.append one) next
      (by rw [eq]; exact tail) ⟨after, by simpa using mem⟩
      (fun x hx => stated x (List.mem_cons_of_mem act hx)) (fun x hx => each x (List.mem_cons_of_mem act hx))
      fun pre root post eq => by
        have own := owned (act :: pre) root post (by rw [eq]; rfl)
        rw [List.append_assoc]
        exact own
    rw [List.append_assoc] at go
    exact go

theorem more_follow (laws : StateLaws (R.setting src))
    (writes : ∀ act : Act (R.setting src), act.changesStore = true → FollowsAfter R src m prior s f act)
    (state : R.stateAt src (SPt.of f.point) = some st0) (wf : st0.WellFormed = true)
    (formed : ∀ acts, (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true)
    (stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs) :
    ∀ (todo before : List (Act (R.setting src))) {b : ArrivalAt (R.setting src)} {mid : SValuation → Prop},
      ActsTaken (R.setting src) st0 before (R.reading src m prior s f) b inputs mid →
      (∀ v, mid v → CoversUnder (R.setting src) (st0.applyAll before) b v →
        versionsFollow (R.setting src) (st0.applyAll before) v b = true) →
      ActsTaken (R.setting src) (st0.applyAll before) todo b a mid held → OnEdge R src f st0 (before ++ todo) →
      (∀ act ∈ todo, DescribeProof.Formed.writesEffect act = false) →
      (∀ act ∈ todo, DescribeProof.Formed.crosses act = true → ∃ root, act = .leave root) →
      (∀ pre root post, todo = pre ++ .leave root :: post → (st0.applyAll (before ++ pre)).formal? root = none) →
      ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll (before ++ todo)) a v →
        versionsFollow (R.setting src) (st0.applyAll (before ++ todo)) v a = true :=
  acts_follow laws writes state wf formed stands

/-- After the acts a row has taken of its edge, none of which writes an effect or
opens an object's state and by which only roots of the function's own leave, the versions follow
the arrival's store. -/
theorem along_follows {done : List (Act (R.setting src))} (laws : StateLaws (R.setting src))
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) (wf : st0.WellFormed = true)
    (formed : ∀ acts, (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true)
    (start : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs)
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 done)
    (stated : ∀ act ∈ done, DescribeProof.Formed.writesEffect act = false)
    (each : ∀ act ∈ done, DescribeProof.Formed.crosses act = true → ∃ root, act = .leave root)
    (owned : ∀ pre root post, done = pre ++ .leave root :: post → (st0.applyAll pre).formal? root = none) :
    ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      versionsFollow (R.setting src) (st0.applyAll done) v a = true :=
  more_follow laws (writes.follows s f ready) (.point _ _ along.state along.stands) wf formed
    done [] (.nil _ _ _) (start st0 along.state)
    along.taken edge stated each owned

/-- The first valuation after the call comes from the return guarantee.
No state lookup at the row's point is needed for the continuation. -/
theorem after_follows {done : List (Act (R.setting src))} {origin : ArrivalAt (R.setting src)}
    (laws : StateLaws (R.setting src)) (writes : WritesTake R src env entryStart m prior)
    (ready : Ready m s f) (wf : st0.WellFormed = true)
    (formed : ∀ acts, (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) st0 origin v →
      versionsFollow (R.setting src) st0 v origin = true)
    (along : AlongFrom R src m prior s f st0 inputs (some origin) done a held) (edge : OnEdge R src f st0 done)
    (stated : ∀ act ∈ done, DescribeProof.Formed.writesEffect act = false)
    (each : ∀ act ∈ done, DescribeProof.Formed.crosses act = true → ∃ root, act = .leave root)
    (owned : ∀ pre root post, done = pre ++ .leave root :: post → (st0.applyAll pre).formal? root = none) :
    ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      versionsFollow (R.setting src) (st0.applyAll done) v a = true :=
  more_follow laws (writes.follows s f ready) (origin := origin) (inputs := inputs) along.basis wf formed
    done [] (.nil _ _ _) start along.taken edge stated each owned

end Edge

end FormsProof

end Kernel
