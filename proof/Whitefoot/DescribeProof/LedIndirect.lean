import Whitefoot.DescribeProof.LedReused
import Whitefoot.DescribeProof.Expressions.LaterReads
import Whitefoot.DescribeProof.Expressions.TargetReads

/-!
# The type of an offset obtained through a reference (#2191)

A taken indirect read agrees with the store at the place it selected.
For a run, use the selected element as the base of the remaining walk.
-/

namespace Kernel.LedAlike

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs DescribeProof.RootTypes FormsProof

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
  {ref i : String} {path : SPath} {base ty : σ.Ty} {u : Owned}

theorem selected_typed (laws : StateLaws σ) {s : Store} {h : Held} {p : Place}
    {idx : String → Option Int} (there : ReferentThere σ s base h)
    (sel : selectedPlace σ s idx base h path = some p) (stored : ownedAt s p = some u)
    (result : pathTy σ base path = some ty) : typedHeld σ (.owned u) ty = true := by
  obtain ⟨w, cap, typed⟩ := there
  apply typedHeld_of_typed laws
  cases h with
  | owned => exact nomatch (show (none : Option Owned) = some w from cap)
  | ref q ks =>
    obtain ⟨W, r, t, actual, _, walk, found⟩ := selected_ref sel stored
    have eq : W = w := Option.some.inj (actual.symm.trans cap)
    subst W
    have same := Option.some.inj ((Writes.walk_type walk).symm.trans result)
    subst t
    exact laws.parts _ _ _ _ _ _ _ (Bool.and_eq_true_iff.mp typed).2 walk found
  | range root es ks =>
    obtain ⟨_, _, el, element, each⟩ := typed
    obtain ⟨x, rest, z, el', q, W, r, t, rfl, _, _, he, picked, actual, walk, found, _⟩ :=
      selected_range sel stored
    cases element.symm.trans he
    obtain ⟨_, value, fits⟩ := each q (List.mem_of_getElem? picked)
    cases actual.symm.trans value
    rw [pathTy, element, Option.bind_some] at result
    have same := Option.some.inj ((Writes.walk_type walk).symm.trans result)
    subst t
    exact laws.parts _ _ _ _ _ _ _ (Bool.and_eq_true_iff.mp fits).2 walk found

/-- The referent needed at the cut immediately before the producing act. -/
def OffsetReferent (st : State σ) (v : SValuation) (a : ArrivalAt σ) (ref : String) : Prop :=
  ∀ h t rty, contentIn (evalAll σ v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some t →
    σ.referent t = some rty → ReferentThere σ a.store rty h

theorem through_reused (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : (Act.readThrough i ref path).formedIn st = true)
    {batch : List (String × Option Held)} (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none)
    (taken : ActTaken σ st (v.supply batch) a b (.readThrough i ref path))
    (there : OffsetReferent st v a ref)
    (old : st.has ((st.perform (.readThrough i ref path)).canon i) = true)
    (content : contentIn (evalAll σ v st) ((st.perform (.readThrough i ref path)).canon i) = some (.owned u))
    (type : st.tyOf ((st.perform (.readThrough i ref path)).canon i) = some ty) :
    typedHeld σ (.owned u) ty = true := by
  obtain ⟨_, _, _, target, p, h, _, place, stored, read, _⟩ := taken
  rw [throughPlace_supply fresh] at place
  obtain ⟨held, rty, value, refers⟩ := through_held place
  obtain ⟨t, ht, hr⟩ := Option.bind_eq_some_iff.1 refers
  have sel := selected_through value refers place
  obtain ⟨ext, next⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 _ _ well formed
  obtain ⟨n, mem, name⟩ := node_of_has old
  have actual : contentIn (evalAll σ (v.supply batch) (st.perform (.readThrough i ref path)))
      ((st.perform (.readThrough i ref path)).canon i) = some (.owned u) := by
    rw [← name, content_sub _ well next ext.1.1 n mem, evalAll_supply v st batch fresh, name]
    exact content
  have same : h = .owned u := Option.some.inj (read.symm.trans actual)
  rw [same] at stored
  have at_ : ownedAt a.store p = some u := by rw [ownedAt, stored]
  obtain ⟨_, pathType, made⟩ := value_readThrough laws (wellFormed_iff.1 well) formed
  unfold valueTy at made pathType
  rw [refers, Option.bind_some] at pathType
  have kept := (keeps_act laws (wellFormed_iff.1 well) formed).nodes.tyOf ty type
  cases kept.symm.trans made
  exact selected_typed laws (there held t rty value ht hr) sel at_
    ((pathTy_canonical (σ := σ) st.canon path rty).trans pathType)

end Kernel.LedAlike
