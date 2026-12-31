module

public import Whitefoot.DescribeProof.KnownReferents.Scopes

/-!
# Arrivals at a join site (part L8, #2193)

Normal control flow can arrive at phase 5 only by selecting a member of
`joinsAt`. That member has the starting call and block that give the site
its scope. Phase 6 is reached only from phase 5 of the same position.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open _root_.Kernel.DescribeProof.Formed (mem_joinsAt stmtAt_length stmtAt_snoc)

variable {f : SourceFn} {pt : SourcePt} {q : Option Arrival} {p b : SPos} {k ph : Nat}
  {ss : List Tree} {key : Option Nat} {a : Arrival} {s : Tree} {est : List String}

theorem ordinary (ph : Nat) (ne : ¬ (ph = 5 ∨ ph = 6)) : AtSite f p ph := fun h => absurd h ne

theorem join_site (block : blockAt f.body b = some ss) (mem : k ∈ joinsAt f.body b ss key) :
    AtSite f (b ++ [k]) 5 := by
  intro _ s hs
  have odd := stmtAt_length _ _ _ hs
  simp only [List.length_append, List.length_cons, List.length_nil] at odd
  rw [stmtAt_snoc _ _ _ (by omega), block, Option.bind_some] at hs
  obtain ⟨_, _, _, got, spawn, _⟩ := mem_joinsAt mem
  cases hs.symm.trans got
  rw [spawn, List.dropLast_concat, block]
  exact ⟨rfl, rfl⟩

/-- On a walk through enclosing blocks, only the list of joins chooses a
join phase. Invariants along the way change only what is passed. -/
theorem resume_site (f : SourceFn) : ∀ fuel here b i a, resumeCore f.body fuel here b i = some a →
    AtSite f a.1.1 a.1.2 := by
  intro fuel
  induction fuel with
  | zero => intro here b i a h; cases h
  | succ fuel ih =>
    intro here b i a h
    rw [resumeCore] at h
    cases block : blockAt f.body b with
    | none => rw [block] at h; cases h
    | some ss =>
      have joined : ∀ (key : Option Nat) (r : Option Arrival) (hd : List Passed),
          (if here = true then
            match joinsAt f.body b ss key with
            | j :: _ => some ((b ++ [j], 5), hd)
            | [] => r
          else r) = some a → (r = some a → AtSite f a.1.1 a.1.2) → AtSite f a.1.1 a.1.2 := by
        intro key r hd eq rest
        split at eq
        · split at eq
          · next j tail list =>
            cases eq
            exact join_site (key := key) block (by rw [list]; exact List.mem_cons_self)
          · exact rest eq
        · exact rest eq
      simp only [block] at h
      cases first : firstRunnable (ss.drop i) i with
      | some j =>
        simp only [first] at h
        refine joined (some j) _ _ h fun e => ?_
        cases e
        exact ordinary 0 (by decide)
      | none =>
        simp only [first] at h
        refine joined none _ _ h fun e => ?_
        cases last : b.getLast? with
        | none => rw [last] at e; cases e
        | some _ =>
          simp only [last] at e
          have climb : ∀ (pos : SPos) (n : Nat) (more : List Passed),
              (resumeCore f.body fuel true pos n).map (fun x => (x.1, more ++ x.2)) = some a →
                AtSite f a.1.1 a.1.2 := by
            intro pos n more got
            obtain ⟨a', found, rfl⟩ := Option.map_eq_some_iff.1 got
            exact ih true pos n a' found
          split at e
          · split at e
            · exact climb _ _ _ e
            · cases e
              exact ordinary 1 (by decide)
          · cases e
            exact ordinary 3 (by decide)
          · cases e
            exact ordinary 7 (by decide)
          · exact climb _ _ _ e
          · exact climb _ _ _ e
          · cases e

def ReachesSite (f : SourceFn) (q : Option Arrival) : Prop := ∀ a, q = some a → AtSite f a.1.1 a.1.2

theorem following_site : ReachesSite f (followingWith f.body p) := fun a h => resume_site f _ _ _ _ a h

theorem enter_site : ReachesSite f (enterWith f.body p k) := fun a h => resume_site f _ _ _ _ a h

theorem target_site : ReachesSite f (joinTarget f.body b ss key) := fun a h => resume_site f _ _ _ _ a h

theorem continue_site (h : ReachesSite f q) : ReachesSite f (q.map (stmtContinuation posInfo f p)) := by
  intro a got
  obtain ⟨a', found, rfl⟩ := Option.map_eq_some_iff.1 got
  unfold stmtContinuation
  split
  · exact h a' found
  · exact ordinary 1 (by decide)

theorem completion_site (h : AtSite f a.1.1 a.1.2) : AtSite f (throughCompletion f.body p ph a).1.1
    (throughCompletion f.body p ph a).1.2 := by
  unfold throughCompletion
  split
  · exact ordinary 12 (by decide)
  · exact h

theorem test_site (h : ReachesSite f q) : ReachesSite f (testEdge f.body p s q k) := by
  unfold testEdge
  split
  · exact enter_site
  · exact h

theorem branch_site (h : ReachesSite f q) : ReachesSite f (testTarget posInfo f p ph est s k q) := by
  intro a got
  obtain ⟨a', found, eq⟩ := Option.map_eq_some_iff.1 got
  dsimp only at eq
  split at eq
  · subst a
    exact completion_site (h a' found)
  · subst a
    exact ordinary (leavePhase k) (by unfold leavePhase; omega)

theorem literal_site {passed : List Passed} (ph : Nat) (ne : ¬ (ph = 5 ∨ ph = 6)) :
    ReachesSite f (some ((p, ph), passed)) := by
  intro a h
  cases h
  exact ordinary ph ne

theorem chain_site {i x j : Nat} {rest : List Nat} (block : blockAt f.body b = some ss)
    (chain : (joinsAt f.body b ss key).dropWhile (· != i) = x :: j :: rest) :
    ReachesSite f (some ((b ++ [j], 5), [])) := by
  intro a h
  cases h
  apply join_site (key := key) block
  have cut := List.takeWhile_append_dropWhile (p := (· != i)) (l := joinsAt f.body b ss key)
  rw [chain] at cut
  rw [← cut]
  simp

end Kernel.DescribeProof.KnownReferents
