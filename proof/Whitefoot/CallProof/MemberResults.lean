module

public import Whitefoot.CallProof.MemberOperands
public import Whitefoot.CallProof.MemberLive

/-! # Recovering the node that named a delayed result [EFF-2, WAIT-3] -/

@[expose] public section


namespace Kernel.CallProof

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

open Joins RowComparison StrandLocal

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st z : Strand SourcePt} {g fr : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {a : Access} {x : ActId}
  {fn : String} {i : Nat} {b : BodyView T} {f : Fn T K}

/-- At the member itself retain the complete selection with its actual
mode. Below it, an entry read at a turn when the activation was in use
suffices to climb to the member before excluding outside writes. -/
def MemberSource (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (ms : Nat → Machine SourcePt) (p t : Nat) (y : StrandId) (x : ActId) (a : Access) : Prop :=
  (∃ q s z fr fn i f b, q ≤ t ∧ RunningFrame c env (ms q) s z fr ∧ fr.act = (y, 0) ∧
    AtNode prog r fr.point fn i f b ∧
    FullNode prog r (ms q) fr ((ms q).store.recall (ms q).store fr.act) fn i b a.writes a.place) ∨
  x ≠ (y, 0) ∧ ∃ u B, u ≤ t ∧ BegunFrom c env ms p (y, 0) B ∧ InUse c env ms u B ∧ B ≠ (y, 0) ∧
    CurrentEntry prog c env r ms u B a.place

/-- When the actor is itself a nested wrapper, retain an intervening
function entry. It must belong to this ancestry and have been in use
at the turn where the entry is read. -/
def NestedEntry (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (ms : Nat → Machine SourcePt) (p t n : Nat) (y s : StrandId) (x : ActId) (a : Access) : Prop :=
  PassedTo c env r ms p (y, 0) t a.place → ¬ PassedHandBack c r env ms t n s x a →
    ¬ SuppliedRun r ms p x → x ≠ (y, 0) → ¬ FunctionAt c env ms p x →
    ∃ u B, u ≤ t ∧ BegunFrom c env ms p (y, 0) B ∧ BegunFrom c env ms p B x ∧
      FunctionAt c env ms p B ∧ InUse c env ms u B ∧ B ≠ (y, 0) ∧
      CurrentEntry prog c env r ms u B a.place

/-- What the join of a member that runs statements of `A` itself combines lies
under an entry of the row of `A` in the store of the join. -/
theorem RowPremises.join_entry (R : RowPremises prog c r env ms p) (lt : t < p) (made : MadeAt ms t n s x a) {A : ActId}
    (no : ¬ SuppliedRun r ms p A) (function : FunctionAt c env ms p A) (passed : PassedTo c env r ms p A t a.place)
    (red : JoinReduces (ms t) s a.place) (within : RunsWithin c env prog r ms p A x) (now : (ms t).hasFrame A) :
    CurrentEntry prog c env r ms t A a.place := by
  have tp := Nat.le_of_lt lt
  obtain ⟨w, look, act⟩ := made.actor
  obtain ⟨q, s', z, fr, fn, i, _, b, qt, run, rfl, at_, e, he, _, cov⟩ :=
    R.joins t lt s w x A a.place look act red within function no passed
  refine R.recalled_entry qt tp run at_ he passed.unfrozen ?_
  exact covers_same (fun w => (root_store_same (a := ⟨.refParam e.root, e.steps⟩) rfl
    (R.same_entry (Nat.le_trans qt tp) tp (running_has run) now e.root) w).symm)
    (covers_less (fun _ => rfl) (ov_covers_refl _) cov)

/-- Climb the wrappers above the actor to the first function that
launched one. Its launching node contributes the access, or a node that
a member ran for it does, or its row covers what a member's join combines, so
its row states an entry for it. The descent from a call member starts with a
call, so that function lies strictly below the member. Neither launch
on the way needs to overlap. -/
theorem RowPremises.nested_entry (R : RowPremises prog c r env ms p)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (above : BegunFrom c env ms p (y, 0) x) (calls : CallNodes prog c env r ms p y) :
    NestedEntry prog c env r ms p t n y s x a := by
  intro passed ordinary _ other wrapper
  have tp := Nat.le_of_lt lt
  obtain ⟨_, look, act⟩ := made.actor
  have live := actor_allocated (R.run.started tp) (List.mem_of_find?_eq_some look) act
  have launched : ∀ B, BegunFrom c env ms p (y, 0) B → B ≠ (y, 0) →
      ∃ h u w f, h < p ∧ BeginsAt c env (ms h) u w f (ms (h + 1)) B := by
    intro B chain ne
    cases chain with
    | self => exact absurd rfl ne
    | step _ begins hp => exact ⟨_, _, _, _, hp, begins⟩
  have climb : ∀ A, BegunFrom c env ms p (y, 0) A → BegunFrom c env ms p A x → A ≠ (y, 0) →
      ¬ FunctionAt c env ms p A →
      ∃ u B, u ≤ t ∧ BegunFrom c env ms p (y, 0) B ∧ BegunFrom c env ms p B x ∧
        FunctionAt c env ms p B ∧ InUse c env ms u B ∧ B ≠ (y, 0) ∧
        CurrentEntry prog c env r ms u B a.place := by
    intro A chain
    induction chain with
    | self => exact fun _ no => absurd rfl no
    | @step j s₀ st₀ g A before begins jp ih =>
      intro below _ wrapped
      obtain ⟨layer, path⟩ := R.wrappers t n s x a j s₀ st₀ g A lt made named ordinary begins jp below
        (passed.under (.step before begins jp)) wrapped
      have jt := begun_later R.run begins jp below tp live
      have up : BegunFrom c env ms p g.act x := (BegunFrom.step .self begins jp).trans below
      obtain ⟨_, _, _, members, _, _, site, _, _, _, _, at_, _⟩ := layer
      have proper : g.act ≠ (y, 0) := by
        intro own
        obtain ⟨_, _, _, _, node, _⟩ := beginner R.run R.laid R.paths begins jp
        exact calls j s₀ st₀ g A _ _ _ _ jp begins own node
          (installer R.laid R.paths R.run site jp (List.mem_of_getElem? at_) node)
      by_cases function : FunctionAt c env ms p g.act
      case neg => exact ih up proper function
      rcases path function (passed.under before) with ⟨gn, k, gf, gb, X, node, bound, mem, _, ⟨_, root⟩, cov⟩ |
        ⟨u, s₂, st₂, fr, fn, i, f, b, X, run, within, node, exec, bound, mem, _, ⟨_, root⟩, e, when, has, cov⟩ |
        ⟨red, within, now⟩
      case inr.inr =>
        obtain ⟨_, _, _, _, hp, start⟩ := launched g.act before proper
        obtain ⟨_, _, _, _, node, _⟩ := beginner R.run R.laid R.paths begins jp
        have no := not_supplied R.run R.laid R.paths start hp (Nat.le_of_lt jp) begins.running rfl node
        obtain ⟨z, hz, h', hh, same⟩ := id now
        exact ⟨t, g.act, Nat.le_refl t, before, up, function, ⟨z, hz, h', hh, by rw [same]; exact .self⟩, proper,
          R.join_entry lt made no function (passed.under before) red within now⟩
      case inr.inl =>
        obtain ⟨le, et⟩ := executing_times exec when
        obtain ⟨q, s₃, st₃, h, k, en, before₂, run₂, own, node₂, he, _, entry⟩ :=
          R.within_entry le (Nat.le_trans et tp) run within node bound mem root has passed.unfrozen
            (covers_less (w := false) (fun h => nomatch h) (ov_covers_refl _) cov)
        have current := R.recalled_entry (Nat.le_trans before₂ le) (Nat.le_trans et tp) run₂ node₂ he passed.unfrozen entry
        rw [own] at current
        obtain ⟨z, hz, h', hh, same⟩ := has
        exact ⟨e, g.act, et, before, up, function, ⟨z, hz, h', hh, by rw [same]; exact .self⟩, proper, current⟩
      have weak := covers_cut (covers_less (w := false) (fun h => nomatch h) (ov_covers_refl _) cov)
        (anchorSteps X.path.steps).length
      obtain ⟨en, he, same, entry⟩ := R.path_entry node bound mem root weak
      have saved : rootStore (ms j).store (ms (j + 1)).store g.act X.path =
          rootStore (ms j).store (ms (j + 1)).store g.act ⟨.refParam en.root, en.steps⟩ :=
        congrArg (formationStore (ms j).store (ms (j + 1)).store g.act) same
      rw [saved] at entry
      have current := R.recalled_entry (Nat.le_succ j) jp begins.running node he passed.unfrozen entry
      obtain ⟨z, hz, h, hh, begun⟩ := begins.begun
      exact ⟨j + 1, g.act, jt, before, up, function,
        ⟨z, hz, h, hh, by rw [begun]; exact .step .self begins (Nat.lt_succ_self j)⟩, proper, current⟩
  exact climb x above .self other wrapper

#print axioms RowPremises.nested_entry

theorem RowPremises.destination_source (R : RowPremises prog c r env ms p)
    {q : Nat} (lt : q < p) (qt : q ≤ t) {ctl : Control SourcePt}
    (row : RowAt c env (ms q) s z fr ctl) (at_ : AtNode prog r fr.point fn i f b)
    (above : BegunFrom c env ms p (y, 0) fr.act)
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    {d : Place} (mem : d ∈ ctl.callWrites) (cov : (z.reached d).covers a.place = true) :
    MemberSource prog c env r ms p t y fr.act a := by
  have full := (R.node_written_at lt qt row at_ mem cov (passed.under above) a.writes
    (Nat.le_refl q) (running_has row.1) (by
      rintro ⟨u, m, _, _, _, after, pre, _⟩
      unfold Precedes at pre
      omega)).recalled
  by_cases first : fr.act = (y, 0)
  · exact .inl ⟨q, s, z, fr, fn, i, f, b, qt, row.1, first, at_, full⟩
  obtain ⟨hy, hh⟩ := running_mem row.1
  exact .inr ⟨first, q, fr.act, qt, above, ⟨z, hy, fr, hh, .self⟩, first,
    R.current_entry (Nat.le_refl q) row.1 at_
      (full.anchor.less (w := false) (fun h => nomatch h) (ov_covers_refl _))⟩

/-- Carry the start of the caller as well as its result rule. A tail
transfer inherits a destination and so invokes the earlier rule, even
if the caller no longer has a frame at the time of delivery. -/
theorem RowPremises.result_start (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (above : BegunFrom c env ms p (y, 0) x) :
    ∃ q s z fr, BeginsAt c env (ms q) s z fr (ms (q + 1)) x ∧ q < p ∧
      (q ≤ t → InResult (ms (q + 1)) x a.place → MemberSource prog c env r ms p t y x a) := by
  induction above with
  | self =>
    exact ⟨j, st.id, st, g, L.begins.begins, L.begins.lt, fun _ h => absurd h (L.noResult R.run)⟩
  | @step q s z fr child before begins lt ih =>
    refine ⟨q, s, z, fr, begins, lt, ?_⟩
    rintro qt ⟨_, res, cov⟩
    have other : child ≠ (y, 0) := by
      intro eq
      subst child
      exact begun_after R.run begins lt before (running_allocated begins.running)
    have lift : MemberSource prog c env r ms p t y fr.act a → MemberSource prog c env r ms p t y child a :=
      fun source => source.imp_right fun h => ⟨other, h.2⟩
    rcases result_named R.run lt begins res with ⟨ctl, row, d, mem, rfl⟩ | ⟨_, d, mem, rfl⟩
    · obtain ⟨_, _, _, _, at_, _⟩ := beginner R.run R.laid R.paths begins lt
      exact lift <| R.destination_source (a := a) lt qt row at_ before passed mem cov
    · obtain ⟨h, s', z', fr', start, hp, inherit_⟩ := ih
      have hq := begun_later R.run start hp .self (Nat.le_of_lt lt) (running_allocated begins.running)
      obtain ⟨hy, hh⟩ := running_mem begins.running
      have dest := (kept R.run q (Nat.le_of_lt lt) z hy).dests fr hh d mem h s' z' fr' hq start
      exact lift <| inherit_ (Nat.le_trans (Nat.le_of_lt hq) qt) ⟨_, dest, cov⟩

theorem RowPremises.named_source (R : RowPremises prog c r env ms p)
    (lt : t < p) (no : ¬ SuppliedRun r ms p x)
    (above : BegunFrom c env ms p (y, 0) x) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (named : NamedAt Control.callWrites c env ms t x a.place) :
    MemberSource prog c env r ms p t y x a := by
  obtain ⟨q, s, z, fr, ctl, qt, _, row, rfl, d, mem, eq⟩ := named
  have qp := Nat.lt_trans qt lt
  rcases at_row R.run R.laid R.paths (Nat.le_of_lt qp) row.1 no with ⟨_, _, _, _, at_, _⟩ | last
  · exact R.destination_source (a := a) qp (Nat.le_of_lt qt) row at_ above passed mem
      (by rw [eq]; exact ov_covers_refl _)
  · obtain ⟨_, _, _, ran⟩ := row
    obtain ⟨_, rfl⟩ := last _ _ _ ran
    cases mem

/-- For an ordinary running frame, use its operand if it is the
member's first activation. For a descendant only the anchor of the
entry is needed, since its caller supplies a complete selection. -/
theorem RowPremises.running_source (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (made : MadeAt ms t n s fr.act a) (early : j < t) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a)
    (run : RunningFrame c env (ms t) s z fr)
    (mine : stepBy c env (ms t) s = some (ms (t + 1))) (at_ : AtNode prog r fr.point fn i f b)
    (above : BegunFrom c env ms p (y, 0) fr.act) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (function : FunctionAt c env ms p fr.act)
    (summary : fr.act = (y, 0) → SummaryOperand prog c r (ms t) z fr fn i b n a) :
    MemberSource prog c env r ms p t y fr.act a := by
  by_cases first : fr.act = (y, 0)
  · exact .inl ⟨t, s, z, fr, fn, i, f, b, Nat.le_refl _, run, first, at_,
      R.first_operand L lt made early ys fresh run first mine at_ passed function (summary first)⟩
  obtain ⟨q, _, _, _, begins, qp, result⟩ := R.result_start (a := a) L passed above
  rcases R.node_here lt run mine at_ begins qp function n s fr.act a made (passed.under above) with ⟨res, _⟩ | hit
  · exact result (Nat.le_of_lt (begun_later R.run begins qp .self (Nat.le_of_lt lt)
      (running_allocated run))) res
  obtain ⟨hy, hh⟩ := running_mem run
  obtain ⟨bound, X, mem, root, wr, cov⟩ := hit.less (w := false) (fun h => nomatch h) (ov_covers_refl _)
  exact .inr ⟨first, t, fr.act, Nat.le_refl _, above, ⟨z, hy, fr, hh, .self⟩, first,
    R.current_entry (Nat.le_refl t) run at_
      ⟨bound, X, mem, root, wr, covers_same (fun r => (recall_self r).symm) cov⟩⟩

/-- Reuse the same sources as the row proof. Reductions and
atomic guards execute in callees, where their row entries suffice. -/
theorem RowPremises.ordinary_source (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (early : j < t) (ys : y <+: s) (fresh : FreshIn ms j t n y a)
    (above : BegunFrom c env ms p (y, 0) x) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (no : ¬ SuppliedRun r ms p x) (function : FunctionAt c env ms p x)
    (join : JoinReduces (ms t) s a.place → x ≠ (y, 0))
    (guarded : ∀ z o h seen next, (ms t).strand? s = some z → z.mode = .atomic o h seen next → x ≠ (y, 0))
    (summary : ∀ z fr fn i f b, RunningFrame c env (ms t) s z fr → fr.act = (y, 0) →
      AtNode prog r fr.point fn i f b → SummaryOperand prog c r (ms t) z fr fn i b n a) :
    MemberSource prog c env r ms p t y x a ∨ PassedHandBack c r env ms t n s x a := by
  obtain ⟨h, _, _, _, begins, hp, result⟩ := R.result_start (a := a) L passed above
  have tp := Nat.le_of_lt lt
  have use : (ms t).hasFrame x → InUse c env ms t x := by
    rintro ⟨z, hz, fr, hf, rfl⟩
    exact ⟨z, hz, fr, hf, .self⟩
  rcases R.causes.base_cause lt made named begins hp no (passed.under above) with
      (⟨z, fr, fn, i, f, b, run, rfl, mine, at_⟩ |
       transfer) | ⟨res, _⟩ | ⟨_, dest⟩ |
      ⟨red, now⟩ | guard
  · left
    exact R.running_source L lt made early ys fresh run mine at_ above passed function
      (fun first => summary z fr fn i f b run first at_)
  · exact .inr transfer
  · left
    obtain ⟨_, look, act⟩ := made.actor
    exact result (Nat.le_of_lt (begun_later R.run begins hp .self tp
      (actor_allocated (R.run.started tp) (List.mem_of_find?_eq_some look) act))) res
  · left
    exact R.named_source lt no above passed dest
  · left
    have other := join red
    exact .inr ⟨other, t, x, Nat.le_refl _, above, use now, other,
      R.join_entry lt made no function (passed.under above) red .self now⟩
  · left
    obtain ⟨q, z, fr, fn, i, f, b, qt, run, rfl, at_, _, ⟨w, o, h', seen, next, look, mode⟩, now, path⟩ :=
      R.guard_path lt (passed.under above) guard
    have other := guarded w o h' seen next look mode
    obtain ⟨e, he, cov⟩ := R.node_entry at_ (path.less (w := false) (fun h => nomatch h) (ov_covers_refl _))
    refine .inr ⟨other, t, fr.act, Nat.le_refl _, above, use now, other,
      R.recalled_entry qt tp run at_ he passed.unfrozen ?_⟩
    exact covers_same (fun w => (root_store_same (a := ⟨.refParam e.root, e.steps⟩) rfl
      (R.same_entry (Nat.le_trans qt tp) tp (running_has run) now e.root) w).symm) cov

variable {Q : Type} {J : Judges Q} {view : LaunchReading SourcePt Q T}

/-- Combine the read witness with the actual access mode. Only the
second conclusion for a descendant depends on the row induction. -/
theorem MemberInputs.source_step (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k) (jt : j < t) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (passed : PassedTo c env r ms p (y, 0) t a.place) (free : ¬ Race (ms j).trace)
    (calls : CallNodes prog c env r ms p y)
    (frames : FrameContributions prog c env r view ms p j g y k.index t x a)
    (keeps : ∀ u, u ≤ t → ∀ act, BegunFrom c env ms p (y, 0) act → InUse c env ms u act →
      ActivationKeepsArguments c env prog r ms u act)
    (readings : ∀ q u s' z fr fn i f b, j < q → q ≤ u → u ≤ t → RunningFrame c env (ms q) s' z fr →
      fr.act = (y, 0) → AtNode prog r fr.point fn i f b →
      NodeReadings prog r view ms j q u g fr k.index fn i b (if q = u then a.writes else false) a.place)
    (ordinary : (¬ PassedHandBack c r env ms t n s x a) ∧
      ¬ InstalledLayer c r env ms j st g (y, 0) t n s x a)
    (source : MemberSource prog c env r ms p t y x a) :
    ReadLayer view (ms p) (ms j) g y k a ∧
      (Reading prog c r env ms p t n s x a → ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a) := by
  have from_ := end_.actor R.run L jt lt ys made
  rcases source with ⟨q, s', z, fr, fn, i, f, b, qt, run, first, at_, full⟩ |
      ⟨other, u, B, ut, above, used, proper, entry⟩
  · have jq : j < q := begun_later R.run L.begins.begins L.begins.lt .self
      (Nat.le_trans qt (Nat.le_of_lt lt)) (first ▸ running_allocated run)
    have local_ := readings q q s' z fr fn i f b jq (Nat.le_refl _) qt run first at_
    rw [ite_eq_left rfl] at local_
    have listed := I.listed_full R cut lt made named history L ys fresh outer from_ passed free
      (Nat.le_refl q) qt run (running_has run) first at_ (d := a) rfl full local_
    exact ⟨⟨a, ov_covers_refl _, listed⟩, fun _ => listed⟩
  · refine ⟨I.read_entry R cut end_ tails lt made named history L jt ys fresh outer passed free
      calls ut (keeps u ut) ?_ above used proper entry,
      fun F => I.listed_child F ordinary L calls frames from_ other passed fresh jt⟩
    intro q s' z fr fn i f b jq qu run first at_
    have local_ := readings q u s' z fr fn i f b jq (Nat.le_of_lt qu) ut run first at_
    rw [ite_eq_right (Nat.ne_of_lt qu)] at local_
    exact local_

#print axioms RowPremises.ordinary_source
#print axioms MemberInputs.source_step

end Kernel.CallProof
