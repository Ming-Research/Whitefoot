module

public import Whitefoot.DescribeProof.HeldReferences.NumberSite
public import Whitefoot.DescribeProof.HeldReferences.NumberTaken

/-! # A new borrow takes the number at the incoming map -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
  {A : Place → σ.Ty → Prop} {tg : RefTarget} {name ref : String} {ty : σ.Ty} {path : SPath}

theorem borrow_known (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a b (.refPart name ref [.field "len"] ty))
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg])
    (run : tg.capture.isRun = true) {m : Place} {es ks : List Place} {u : σ.Ty}
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range ⟨m, none⟩ es ks))
    (hit : targetAt σ st v a.store tg (.range ⟨m, none⟩ es ks) u = true)
    (root : KeyedRoot st v tg m) (safe : MapSafe σ a.store A m) :
    let T := st.perform (.refPart name ref [.field "len"] ty)
    TracksNumber T v b.store A (T.canon name) := by
  obtain ⟨nil, addr, c, xs, zs, proj, parent, slots⟩ := root
  obtain ⟨k, found⟩ := taken_run_at wf formed taken one run held
  have number := found.source.2
  have src : tg.capture.source (st.canon ref) = st.canon ref ∧ tg.capture.below = [] := by
    cases cap : tg.capture <;> try exact ⟨rfl, rfl⟩
    rw [cap] at run
    cases run
  have plain : targetAt σ st v a.store { tg with entriesLength := false } (.range ⟨m, none⟩ es ks) u = true := hit
  obtain ⟨_, ver, base, _, _, hr, _, ht, _⟩ := targetAt_open plain rfl
  obtain rfl : ver = k := Option.some.inj (hr.symm.trans found.version)
  dsimp only [State.rangeSource] at number
  rw [src.1, src.2, found.canonical, addr, held, proj, Option.bind_some, parent, nil, ht] at number
  obtain ⟨type, rfl, rfl⟩ := projected_lookup laws slots (t := st.tyOf (st.canon ref)) number
  have equal : (st.rootVer tg.root).bind st.tyOf = (st.tyOf (st.canon ref)).bind σ.referent := by
    rw [found.version, Option.bind_some, ht, type]
  have separate : ∀ y ∈ xs, y.overlaps (m.below [Layout.lengths, xs.length]) = false := by
    intro y mem
    obtain ⟨i, rfl⟩ := slots y mem
    exact ov_below_apart m [] [i] [xs.length] (show Layout.slots ≠ Layout.lengths by decide)
  exact (taken_projected_tracks laws wf formed taken one run held addr equal proj parent nil separate
    (by rw [taken.1]; exact safe.wordlike laws : Wordlike σ b.store A _)).2.2.2

end Kernel.DescribeProof.HeldReferences
