import Whitefoot.DescribeProof.MemberRunLower
import Whitefoot.OwnProofs.ExitFrames

/-!
# Stack order under the current reading

The frames of a group down to its starter read the same activation.
Consequently the exchanges in a strand preserve the cut strictly
below the reading activation, in both directions.
-/

namespace Kernel.DescribeProof.MemberStacks

variable {c : SiteCode} {ord : ActOrder}

private theorem nextReads {fn : String} {p : SPos} {base : ActId} {f : Frame SourcePt}
    (follows : AfterMember c fn p base f) : f.readAct = base := by
  cases follows with
  | next _ _ _ _ _ _ _ _ of _ => exact readAct_of_some of
  | leave _ _ _ _ _ _ _ _ _ reads _ => exact reads
  | iterate _ _ _ _ _ _ _ _ _ of _ => exact readAct_of_some of
  | finish _ _ _ _ _ reads _ => exact reads

private theorem aboveRead {z : Frame SourcePt} :
    ∀ {fs : Frames} {g : Frame SourcePt}, Stacked (Linked c) (g :: fs) →
      (g :: fs).Pairwise (fun f k =>
        ord.home k.act.1 = ord.home f.act.1 ∧ ord.rank k.act < ord.rank f.act) →
      z ∈ g :: fs → ord.rank g.readAct ≤ ord.rank z.act → z.readAct = g.readAct
  | [], _, _, _, mem, _ => by
    cases List.mem_singleton.mp mem
    rfl
  | f :: rest, g, stack, order, mem, le => by
    rcases List.mem_cons.mp mem with rfl | below
    · rfl
    cases role : g.point.memberOf with
    | none =>
      rw [readAct_of_none role] at le
      exact (Nat.not_le_of_gt ((List.pairwise_cons.mp order).1 z below).2 le).elim
    | some data =>
      obtain ⟨fn, p, base⟩ := data
      obtain ⟨_, _, eq, follows⟩ := stack.1 fn p base role
      cases eq
      have same : g.readAct = f.readAct := (readAct_of_some role).trans (nextReads follows).symm
      rw [same] at le ⊢
      exact aboveRead stack.2 (List.pairwise_cons.mp order).2 below le


def Lower (ord : ActOrder) (s : StrandId) (base a : ActId) : Prop :=
  ord.home a.1 = s ∧ ord.rank a < ord.rank base

variable {Ty : Type} [DecidableEq Ty] {Q : SeqRun (Started SiteCode) SourcePt Ty}
  {m : Machine SourcePt} {s : StrandId} {g : Frame SourcePt} {a b d : ActId}

private theorem lowerFamily (h : Located Q.code.code m) (arrived : Q.Arrived m)
    (ready : Ready m s g) (family : Family m d a) (other : Family m d b)
    (less : Lower Q.order s g.readAct a) : Lower Q.order s g.readAct b := by
  have low := Nat.lt_of_le_of_lt (h.familyRank arrived family) less.2
  obtain ⟨live, x, lookup, _, _, _, xs, head⟩ := ready
  have hx := List.mem_of_find?_eq_some lookup
  have id : x.id = s := by
    simpa using List.find?_some (show m.strands.find? (·.id == s) = some x from lookup)
  have owner : ∀ {r}, Family m d r → Q.order.home r.1 = Q.order.home d.1 := by
    rintro r ⟨y, hy, f, hf, rfl, rfl⟩
    have ids := ExitHistory.frame_ids arrived live hy
    obtain ⟨k, hk, act, _⟩ := (locations (h.stack y hy) hf).1
    rw [← act, ids f hf, ids k hk]
  have home := (owner other).trans ((owner family).symm.trans less.1)
  refine ⟨home, ?_⟩
  obtain ⟨y, hy, z, hz, rfl, rfl⟩ := other
  have eq := (ExitHistory.frame_ids arrived live hy z hz).symm.trans (home.trans id.symm)
  have same := SerialSites.nodup_inj h.inv.nd y hy x hx eq
  subst y
  by_cases lt : Q.order.rank z.act < Q.order.rank g.readAct
  · exact lt
  have stack := Tracked.links (h.stack x hx)
  have order := StackOrder.activationOrder arrived hx
  rw [head] at stack order hz
  have reads := aboveRead stack order hz (Nat.le_of_not_gt lt)
  cases inside : z.point.inside with
  | none =>
    rw [inside] at low
    exact low
  | some w =>
    have member : z.point.memberOf = some (w.fn, w.region, w.base) := by
      cases role : z.point.caller with
      | none => simp [SourcePt.inside, role] at inside
      | some caller =>
        cases caller <;> simp [SourcePt.inside, role] at inside <;>
          simp [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, role, inside]
    rw [inside] at low
    have eq : w.base = g.readAct := (readAct_of_some member).symm.trans reads
    exact (Nat.ne_of_lt low (congrArg Q.order.rank eq)).elim

theorem Located.lower {n : String} (h : Located Q.code.code m) (arrived : Q.Arrived m)
    (ready : Ready m s g) (mapped : viewNames m.running (.binding b n) = .binding a n) :
    Lower Q.order s g.readAct b ↔ Lower Q.order s g.readAct a := by
  by_cases found : ∃ base, Family m base b
  · obtain ⟨base, family⟩ := found
    have other := h.mapsFamily family mapped
    exact ⟨lowerFamily h arrived ready family other, lowerFamily h arrived ready other family⟩
  have fixed := h.unframed (fun base mem => found ⟨base, mem⟩) n
  rw [(Root.binding.inj (fixed.symm.trans mapped)).1]

theorem RunTurn.lowerReading {u : Machine SourcePt} {n : String} {f : Frame SourcePt}
    {x : Strand SourcePt} {fs : Frames} {site : SourceSite} {fn : SourceFn}
    {es : Launch.Entries SourcePt} {next : SourcePt} {j : Nat} {e : SourcePt × Launch.Args} {w : MemberAt}
    (turn : RunTurn Q.code Q.env m u s f g x fs site fn es next)
    (h : Located Q.code.code m) (post : Located Q.code.code u)
    (reach : Reaches Q.code Q.env (Machine.start Q.code) m)
    (arrived : Q.Arrived m) (allocated : TargetsAllocated m)
    (index : es[j]? = some e) (inside : e.1.inside = some w)
    (base : w.base = reaching g.point.inside g.act) (member : (childAct m g j, w) ∈ u.running)
    (bound : FrameStep.Allocated m a) (lower : Lower Q.order s g.readAct a) :
    (u.asStatements Q.code.code).store.root? (.binding a n) =
      (m.asStatements Q.code.code).store.root? (.binding a n) := by
  have ready : Ready m s g := by
    rw [← turn.id]
    obtain ⟨live, lookup, active, _, pending, mode, head, _⟩ := turn.running
    exact ⟨live, x, lookup, active, pending, mode, fs, head⟩
  obtain ⟨q, mapped⟩ := runningPreimage m.running (.binding a n)
  obtain ⟨d, rfl⟩ := preimageBinding _ mapped
  refine turn.lowerRoot h post reach arrived allocated index inside base member mapped ?_ ?_
  · by_cases live : d ∈ m.store.acts
    · exact h.inv.inv.acts _ live
    have same := (Root.binding.inj ((h.absent live n).symm.trans mapped)).1
    exact same.symm ▸ bound
  have read : g.readAct = w.base := by
    change g.point.callAct?.getD (reaching g.point.inside g.act) = _
    rw [(RunLaunches.site_point turn.atSite turn.form).2.2.2.2, ← base]
    rfl
  rw [← read]
  exact ((h.lower arrived ready mapped).mpr lower).2

/-- At a fresh ordinary entry the parameter slot is fixed. Its target
can still be exchanged in the suspended caller's family. -/
theorem entryLower {u : Machine SourcePt} {src : StepSource} {x n : String} {p : Place}
    (reach : Q.Reached m) (edge : Q.Edge m src u) (step : stepAt Q.code Q.env m src = some u)
    (h : Located Q.code.code u) (ready : Ready u s g)
    (plain : g.point.inside = none) (act : g.readAct = g.act)
    (fresh : ¬ FrameStep.Allocated m g.act)
    (selected : PhysicalSelection u g.readAct x p) (root : p.root = .binding a n) :
    Lower Q.order s g.readAct a := by
  obtain ⟨live, st, lookup, _, _, _, fs, head⟩ := id ready
  have mem := List.mem_of_find?_eq_some lookup
  have sid : st.id = s := by
    simpa using List.find?_some (show u.strands.find? (·.id == s) = some st from lookup)
  have home := (ExitHistory.frame_ids edge.arrived live mem g
    (by rw [head]; exact List.mem_cons_self)).trans sid
  obtain ⟨b, q, slot, points, rfl⟩ := selected
  rw [act] at slot
  have eq := (Root.binding.inj (viewNames_injective u.running _ _
    (slot.trans (h.fixed mem head plain x).symm))).1
  subst b
  change viewNames u.running q.root = .binding a n at root
  obtain ⟨d, target⟩ := preimageBinding _ root
  rw [target] at root
  apply (h.lower edge.arrived ready root).mp
  have lt := (freshSelection reach edge step live fresh points target).1
  obtain ⟨v, ts, get, targets, selected⟩ := points
  have allowed := StackOrder.targetsAt edge.arrived get targets
  have ok : ExitFacts.accessible Q.order g.act q.root :=
    (Parameters.points_place selected).elim (allowed.1 q) (allowed.2 q)
  rw [target] at ok
  rw [act]
  exact ⟨ok.1.trans home, lt⟩

#print axioms entryLower
#print axioms RunTurn.lowerReading
#print axioms Located.lower

end Kernel.DescribeProof.MemberStacks
