module

public import Whitefoot.DescribeProof.Expressions.ProjectedEntry
public import Whitefoot.DescribeProof.Expressions.ProjectedSlots

/-! # Placements that cannot fill a projected base (#2272)

A reference parameter keeps the place recorded at entry, even if the
binding is reassigned. An opening can override that placement only
with a state root. Neither can name this activation's reserved base.
-/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

theorem ProjectedApart.placed (apart : ProjectedApart R src m prior s f)
    {a : ArrivalAt (R.setting src)} (roots : RootsPlaced R src m prior s f a)
    {root : String} (ref : referentBinding root ≠ none) {p : Place} (found : a.place root = some p)
    (name : String) : p.root ≠ .binding f.readAct ("%" ++ name ++ " base") := by
  rcases roots root with same | ⟨_, _, state⟩
  · exact apart root ref p (same.symm.trans found) name
  · rw [state] at found
    cases found
    intro eq
    cases eq

/-- Each write of an exchange can be checked at its own valuation.
It need not pick the same route as the earlier read. -/
theorem ProjectedApart.write (apart : ProjectedApart R src m prior s f)
    {fn : SourceFn} (reads : R.Reads src) (mem : fn ∈ (R.source src).fns)
    {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {v : SValuation}
    (laws : StateLaws (R.setting src)) (wf : S.WellFormed = true)
    (cover : CoversUnder (R.setting src) S a v) (roots : RootsPlaced R src m prior s f a)
    {act : Act (R.setting src)} (formed : act.formedIn S = true)
    {root name : String} {p : Place} {h : Option Held}
    (at_ : WrittenAt S v a p h act) (into : OwnWriteApart.WritesInto S v root act)
    {t : Store} (put : a.store.put p h = some t)
    (named : ∀ z ver, S.rootVer z = some ver →
      RootTypes.Named (R.params src) (R.source src) fn f.point.pos (SPt.of f.point).phase z)
    (empty : a.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none) :
    t.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  by_cases own : referentBinding root = none
  · exact write_keeps_projected reads mem laws wf cover roots own formed at_ into put named empty
  obtain ⟨_, _, _, _, place, same⟩ := OwnWriteApart.written_root laws wf cover formed at_ into put
  exact put_keeps_vacancy put (fun _ eq => (apart.placed roots own place name (same.symm.trans eq)).elim) empty

end Kernel.DescribeProof
