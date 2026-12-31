module

public import Whitefoot.OwnProofs.Common
public import Whitefoot.DescribeProof.ReferentVersions.HeaderOrigins

/-! # Locations across the final resolution of a loop's writes (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions.HeaderOrigins

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {f : SourceFn} {sig : EntrySig σ} {hs result : List (SPt × HeaderInfo)} {s : Nat}

def finish (c : FnCode σ) (hs : List (SPt × HeaderInfo)) (q : SPt) (h : HeaderInfo) :
    HeaderInfo :=
  match c.headers.lookup q with
  | some o => { o.header (resolve c hs) with summaries := h.summaries }
  | none => h

private theorem resolved {c : FnCode σ} (uses : c.headers.any (·.2.readsStates) = true)
    (round : FinalRound c s hs) (done : c.settle s = some result) :
    result = hs.map fun (q, h) => (q, finish c hs q h) := by
  unfold FnCode.settle at done
  dsimp only at done
  split at done
  · rename_i no
    simp [uses] at no
  obtain ⟨prior, eq, rfl⟩ := Option.map_eq_some_iff.mp done
  have same := Option.some.inj (eq.symm.trans round.1)
  subst prior
  rfl

private theorem unchanged (entry : sp.entry f = some sig)
    (round : FinalRound (buildFn prm sp src f []) s hs)
    {q : SPt} {h : HeaderInfo} (mem : (q, h) ∈ hs) :
    let out := finish (buildFn prm sp src f []) hs q h
    out.name = h.name ∧ out.summaries = h.summaries := by
  unfold finish
  split
  · rename_i o found
    exact ⟨(FinalRound.name entry round mem found).symm, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Keep the first matching choice, even across nested headers. -/
theorem FinalRound.locations (entry : sp.entry f = some sig)
    (uses : (buildFn prm sp src f []).headers.any (·.2.readsStates) = true)
    (round : FinalRound (buildFn prm sp src f []) s hs)
    (done : (buildFn prm sp src f []).settle s = some result)
    (st : State σ) (x : String) :
    FnCode.locations result st x = FnCode.locations hs st x := by
  rw [resolved uses round done]
  unfold FnCode.locations
  congr 1
  funext choice
  rw [List.findSome?_map]
  refine Kernel.findSome?_congr_mem fun pair mem => ?_
  obtain ⟨q, h⟩ := pair
  obtain ⟨name, summaries⟩ := unchanged entry round mem
  change (finish (buildFn prm sp src f []) hs q h).locOf choice = h.locOf choice
  simp only [HeaderInfo.locOf, HeaderInfo.choiceName, name, summaries]

private theorem lookup_finish (c : FnCode σ) (ls : List (SPt × HeaderInfo)) (q : SPt) :
    (ls.map fun (p, h) => (p, finish c hs p h)).lookup q = (ls.lookup q).map (finish c hs q) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, h⟩ := x
    simp only [List.map_cons, List.lookup_cons]
    split
    · rename_i eq
      have same := eq_of_beq eq
      subst p
      rfl
    · exact ih

/-- The bases can have different versions. The choice still supplies
the same root, indexed path and capture in both states. -/
theorem FinalRound.target (entry : sp.entry f = some sig)
    (uses : (buildFn prm sp src f []).headers.any (·.2.readsStates) = true)
    (round : FinalRound (buildFn prm sp src f []) s hs)
    (done : (buildFn prm sp src f []).settle s = some result)
    {q : SPt} {h : HeaderInfo} (found : hs.lookup q = some h) :
    ∃ out, result.lookup q = some out ∧ out.summaries = h.summaries ∧
      ∀ (a b : State σ) r (l : HeaderLoc), out.target b r l =
        { h.target a r l with ver := (b.rootVer l.root).getD "", projection := b.projectionOf l.root } := by
  rw [resolved uses round done, lookup_finish, found]
  obtain ⟨name, summaries⟩ := unchanged entry round (DescribeProof.RootTypes.lookup_mem found)
  refine ⟨_, rfl, summaries, ?_⟩
  intro a b r l
  simp only [HeaderInfo.target, HeaderInfo.choiceName, HeaderInfo.indexPath, name]

end Kernel.ReferentVersions.HeaderOrigins
