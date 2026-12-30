import Whitefoot.DescribeProof.MemberRunPassed

/-!
# Reading a physical slot below the launching family

The base frame is in the suffix starting at each family member. A slot
strictly below the base may itself contain a reference. Its selection
and support are still below every endpoint of the changed exchange.
-/

namespace Kernel.DescribeProof.MemberStacks

variable {Ty : Type} [DecidableEq Ty] {Q : SeqRun (Started SiteCode) SourcePt Ty}
  {m u : Machine SourcePt} {a b : ActId} {n : String}

theorem Located.familyRank (h : Located Q.code.code m) (arrived : Q.Arrived m)
    (family : Family m a b) : Q.order.rank a ≤ Q.order.rank b := by
  obtain ⟨st, mem, f, hf, rfl, rfl⟩ := family
  obtain ⟨pre, post, split⟩ := List.append_of_mem hf
  have stack : Stacked (Tracked Q.code.code) (f :: post) :=
    (h.stack st mem).suffix ⟨pre, split.symm⟩
  obtain ⟨g, hg, act, _⟩ := (locations stack List.mem_cons_self).1
  rw [← act]
  rcases List.mem_cons.mp hg with rfl | below
  · exact Nat.le_refl _
  have order := StackOrder.activationOrder arrived mem
  rw [split, List.pairwise_append, List.pairwise_cons] at order
  exact Nat.le_of_lt (order.2.1.1 g below).2

private theorem lowerNames (arrived : Q.Arrived m) {v : Held} {d : ActId} {name : String}
    (get : m.store.root? (.binding b n) = some v)
    (named : Root.binding d name ∈ v.rootsNamed) : Q.order.rank d ≤ Q.order.rank b := by
  obtain ⟨p, mem, eq⟩ := MemberInputs.namedPlace named
  cases targets : v.targets with
  | none =>
    cases v with
    | owned => cases named
    | ref | range => cases targets
  | some ts =>
    have allowed := StackOrder.targetsAt arrived get targets
    have ok : ExitFacts.accessible Q.order b p.root := by
      rw [Held.places, targets, Option.getD_some] at mem
      exact (List.mem_append.mp mem).elim (allowed.1 p) (allowed.2 p)
    rw [eq] at ok
    exact ok.le

theorem RunTurn.lowerRoot {s : StrandId} {f g : Frame SourcePt} {x : Strand SourcePt}
    {fs : Frames} {site : SourceSite} {fn : SourceFn} {es : Launch.Entries SourcePt}
    {next : SourcePt} {j : Nat} {e : SourcePt × Launch.Args} {w : MemberAt}
    (turn : RunTurn Q.code Q.env m u s f g x fs site fn es next)
    (h : Located Q.code.code m) (post : Located Q.code.code u)
    (reach : Reaches Q.code Q.env (Machine.start Q.code) m)
    (arrived : Q.Arrived m) (allocated : TargetsAllocated m)
    (index : es[j]? = some e) (inside : e.1.inside = some w)
    (base : w.base = reaching g.point.inside g.act) (member : (childAct m g j, w) ∈ u.running)
    (slot : viewNames m.running (.binding b n) = .binding a n)
    (bound : FrameStep.Allocated m b) (lower : Q.order.rank b < Q.order.rank w.base) :
    (u.asStatements Q.code.code).store.root? (.binding a n) =
      (m.asStatements Q.code.code).store.root? (.binding a n) := by
  have hx := List.mem_of_find?_eq_some turn.running.lookup
  have top : g ∈ x.frames := by rw [turn.running.frames]; exact List.mem_cons_self
  have stay : ∀ r : Root, (∀ d name, r = .binding d name →
      FrameStep.Allocated m d ∧ Q.order.rank d ≤ Q.order.rank b) →
      viewNames u.running r = viewNames m.running r := by
    intro r old
    refine turn.target h post reach index inside base member (fun d name eq => (old d name eq).1) ?_
    intro d name eq hit
    exfalso
    apply Nat.not_le_of_gt (Nat.lt_of_le_of_lt (old d name eq).2 lower)
    rcases hit with same | home
    · rw [same]
      exact Nat.le_refl _
    rw [home, base]
    exact h.familyRank arrived ⟨x, hx, ((locations (h.stack x hx) top).2 name).base⟩
  have old : ∀ d name, Root.binding b n = .binding d name →
      FrameStep.Allocated m d ∧ Q.order.rank d ≤ Q.order.rank b := by
    intro d name eq
    cases eq
    exact ⟨bound, Nat.le_refl _⟩
  refine viewedRoot turn.sites slot ((stay _ old).trans slot)
    (turn.oldRoot reach h (fun d name eq => (old d name eq).1)) ?_
  intro v get t mem
  apply stay
  rintro d name rfl
  exact ⟨allocated _ _ get d name mem, lowerNames arrived get mem⟩

#print axioms Located.familyRank
#print axioms RunTurn.lowerRoot

end Kernel.DescribeProof.MemberStacks
