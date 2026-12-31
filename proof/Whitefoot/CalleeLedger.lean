module

public import Whitefoot.CalleeRoles
public import Whitefoot.ConcurrencyProof.WaitOrigins

/-! # Member identities along a history with changes of environment

Read earlier frames against the member list at the end of the history.
Once an origin is reserved, no further step adds it as a member. -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep Lineage

abbrev Ledger := List (StrandId × MemberKey)

variable {c : Started SiteCode} {m n : Machine SourcePt} {env : Env}
  {src : StepSource} {ms : Ledger}

structure Known (m : Machine SourcePt) : Prop where
  inv : Inv m
  used : ∀ d ∈ m.members, Reserved m d.1

structure Future (ms : Ledger) (m : Machine SourcePt) : Prop where
  includes : ∀ d ∈ m.members, d ∈ ms
  earlier : ∀ d ∈ ms, Reserved m d.1 → d ∈ m.members

theorem Known.initial (c : Started SiteCode) : Known (Machine.start c) :=
  ⟨inv_start c, by simp [Machine.start, Machine.startAt]⟩

theorem Known.step (k : Known m) (h : stepAt c env m src = some n) : Known n := by
  have rel := stepAt_rel k.inv h
  refine ⟨rel.now, ?_⟩
  rintro ⟨x,key⟩ mem
  by_cases old : (x,key) ∈ m.members
  · exact reservedGrow (k.used _ old) fun t => (rel.grow t).2
  obtain ⟨st, f, _, _, _, _, site, _, _, rfl, lt, _⟩ := WaitOrigins.fresh h mem old
  obtain ⟨look, _, _, ⟨_, frames⟩, _⟩ := site
  have used := k.inv.frames st (List.mem_of_find?_eq_some look) f (by rw [frames]; exact List.mem_cons_self)
  exact reservedChild (reservedGrow used fun t => (rel.grow t).2) lt

theorem Future.back (later : Future ms n) (k : Known m) (h : stepAt c env m src = some n) :
    Future ms m := by
  have rel := stepAt_rel k.inv h
  refine ⟨fun d hd => later.includes d (rel.members d hd), ?_⟩
  rintro ⟨x,key⟩ mem used
  have present := later.earlier _ mem (reservedGrow used fun t => (rel.grow t).2)
  by_cases absent : (x,key) ∈ m.members
  · exact absent
  obtain ⟨_, f, _, _, _, _, _, _, _, rfl, _, _⟩ := WaitOrigins.fresh h present absent
  exact (Nat.not_lt_of_ge (Nat.le_add_right _ _) (used f.origin _ (List.prefix_refl _))).elim

theorem Future.refl (m : Machine SourcePt) : Future m.members m :=
  ⟨fun _ h => h, fun _ h _ => h⟩

theorem Future.committed {e : List Effect} (later : Future ms (commit m e)) : Future ms m :=
  ⟨later.includes, later.earlier⟩

def Tagged (ms : Ledger) (f : Frame SourcePt) : Prop :=
  f.point.memberOf ≠ none ↔ FirstOf ms f

theorem Tagged.body {f : Frame SourcePt} (plain : f.point.memberOf = none)
    (fresh : ¬ FirstOf ms f) : Tagged ms f :=
  ⟨fun h => (h plain).elim, fun h => (fresh h).elim⟩

theorem Tagged.member {f : Frame SourcePt} {a : ActId} (role : Wraps a f.point)
    (first : FirstOf ms f) : Tagged ms f := by
  obtain ⟨_, _, eq⟩ := role
  exact ⟨fun _ => first, fun _ bad => by cases eq.symm.trans bad⟩

end Kernel.CalleeRows
