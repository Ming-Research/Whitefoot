module

public import Whitefoot.DescribeProof.Expressions.ExchangeBinding
public import Whitefoot.DescribeProof.Expressions.ExchangeKeys
public import Whitefoot.DescribeProof.Expressions.ExchangeJoins
public import Whitefoot.DescribeProof.Expressions.FoundReads

/-!
# The history at the second exchange destination [OP-11, REF-2]

The first write may replace the selected value itself. It cannot
replace a strict ancestor of a slot. Its effect on the selectors
is a separate test, even when the holder keeps its version.
-/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {p q : Place} {x y : Owned} {g : Held} {ref : String}

/-- Obtain both the put and the history from the act taken at the
input valuation that supplied the two addresses. -/
theorem exchange_first_history {l : PlaceAt} {right ver : String} {op : Act σ}
    {prior out : SValuation → Prop} (made : l.writing right ver = some op)
    (taken : ActsTaken σ S [op] a b prior out) (given : prior v) (cv : CoversUnder σ S a v)
    (dest : l.Is S a v p) (saved : contentIn (evalAll σ v S) (S.canon right) = some (.owned y)) :
    a.store.put p (some (.owned y)) = some b.store ∧ b.place = a.place ∧
      historyAfter S a b p (some (.owned y)) (.write p) = true := by
  obtain ⟨batch,fresh,step⟩ := prepare_one taken v given cv
  have memo := evalAll_supply v S batch fresh
  unfold PlaceAt.writing at made
  split at made
  · rename_i r via
    cases made
    obtain ⟨t,z,h,_,_,one,_,found,value,put,same,_,_,_,history,_⟩ := step
    obtain ⟨⟨target,only,place⟩,_⟩ := dest.2 r via
    rw [memo] at one
    have eq : [target] = [t] := only.symm.trans one
    cases eq
    rw [throughPlace_supply fresh,place] at found
    cases found
    have eq := value.1
    rw [memo,saved] at eq
    subst h
    exact ⟨put,same.2.1,history⟩
  · rename_i via
    obtain ⟨root,at_,rfl⟩ := Option.map_eq_some_iff.1 made
    obtain ⟨z,h,_,found,value,put,same,_,_,_,history,_⟩ := step
    rw [placeUnder_supply fresh,(dest.1 root at_).1] at found
    cases found
    have eq := value.1
    rw [memo,saved] at eq
    subst h
    exact ⟨put,same.2.1,history⟩

/-- A selected place below a slot protects the common base as well
as all the slots. Only coverage of a selector can end this reference. -/
theorem exchange_ended_iff {idx : String → Option Int} {ty : σ.Ty} {path : SPath}
    (sel : selectedPlace σ a.store idx ty g path = some q)
    (slots : ∀ b es ks, g = .range b es ks → ExchangeSlots b.toPlace es)
    (safe : p.covers q = true → p = q) :
    g.endedBy (.write p) = false ↔ ∀ key ∈ g.selectors, p.covers key = false := by
  obtain ⟨e,shape,above⟩ := selected_below sel
  have spared : ∀ z ∈ g.targets.getD [], p.covers z = true → p = z := by
    rcases shape with ⟨_,rfl⟩ | ⟨b,es,ks,rfl,mem⟩
    · intro z hz
      obtain rfl : z = e := List.mem_singleton.1 hz
      exact spared_above safe above
    · exact (slots b es ks rfl).spares mem above safe
  have targets : (g.targets.getD []).any (invalidates machineRel (.write p)) = false := by
    refine List.any_eq_false.2 fun z mem bad => ?_
    simp only [invalidates, machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isPrefixOf_iff_prefix] at bad
    exact (Nat.ne_of_lt bad.1.2) (congrArg (fun z : Place => z.path.length)
      (spared z mem (covers_iff.2 ⟨bad.1.1.symm,bad.2⟩)))
  rw [Held.endedBy,targets,Bool.false_or]
  change (g.support.places.any (rangePathEnds (.write p)) = false) ↔ _
  constructor
  · intro none_ key mem
    exact Bool.eq_false_iff.2 (List.any_eq_false.1 none_ key (List.mem_append_right _ mem))
  · intro keys
    refine List.any_eq_false.2 fun z mem hit => ?_
    change p.covers z = true at hit
    rcases List.mem_append.1 mem with base | key
    · rcases shape with ⟨_,rfl⟩ | ⟨b,es,ks,rfl,he⟩
      · cases base
      obtain rfl : z = b.toPlace := List.mem_singleton.1 base
      obtain ⟨stem,each⟩ := slots b es ks rfl
      obtain ⟨i,rfl⟩ := each e he
      have below : b.toPlace.covers (b.toPlace.below (stem ++ [i])) = true :=
        covers_iff.2 ⟨rfl,List.prefix_append ..⟩
      have eq := spared _ he (ov_covers_trans hit below)
      have len := (covers_iff.1 hit).2.length_le
      rw [eq] at len
      simp [Place.below] at len
      omega
    · exact Bool.eq_false_iff.1 (keys z key) hit

/-- The direct operand cannot version the binding holding the other
reference. For a nonempty path even its old version must be owned. -/
theorem exchange_direct_misses {r : String} {h : Place} {path : SPath}
    (cv : CoversUnder σ S a v) (own : S.formal? r = none)
    (dest : placeUnder σ S v r path = some p) (first : a.store.get? p = some (.owned x))
    (loc : a.place r = some h) (held : a.store.get? h = some g)
    (refers : g.targets.isNone = false) : False := by
  obtain ⟨ver,root⟩ := Writes.placeAtPath_root (st := S) (u := v) (root := r)
    (path := path.canonical S.canon) dest
  have here := cv.2.1
  have placed : v.place r = some h := by rw [here,loc]
  have content := (own_version cv own root placed).symm.trans held
  unfold placeUnder placeAtPath at dest
  rw [placed,root] at dest
  dsimp only at dest
  rw [unprojected own] at dest
  dsimp only at dest
  split at dest
  · cases dest
    cases Option.some.inj (held.symm.trans first)
    cases refers
  · rw [content] at dest
    cases g with
    | owned => cases refers
    | ref | range => cases dest

/-- The holder's value and validity at the intermediate store.
The history comparison does not require any symbolic version to survive. -/
theorem exchange_history_at {l : PlaceAt} {right ver : String} {op : Act σ}
    {prior out : SValuation → Prop} (made : l.writing right ver = some op)
    (taken : ActsTaken σ S [op] a b prior out) (given : prior v) (cv : CoversUnder σ S a v)
    (dest : l.Is S a v p) (saved : contentIn (evalAll σ v S) (S.canon right) = some (.owned y))
    (first : a.store.get? p = some (.owned x))
    {r old : String} {h : Place} (root : (r,old) ∈ S.roots) (loc : a.place r = some h)
    (live : σ.refValid a.history h.root = true) (held : a.store.get? h = some g)
    {idx : String → Option Int} {ty : σ.Ty} {path : SPath}
    (sel : selectedPlace σ a.store idx ty g path = some q)
    (slots : ∀ b es ks, g = .range b es ks → ExchangeSlots b.toPlace es)
    (safe : p.covers q = true → p = q) :
    b.place r = some h ∧ b.store.get? h = some g ∧
      (σ.refValid b.history h.root = true ↔ ∀ key ∈ g.selectors, p.covers key = false) := by
  obtain ⟨put,same,history⟩ := exchange_first_history made taken given cv dest saved
  have refers : g.targets.isNone = false := by
    obtain ⟨_,shape,_⟩ := selected_below sel
    rcases shape with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;> rfl
  obtain ⟨off,stored⟩ := exchange_binding_stored first held refers put
  have test := List.all_eq_true.1 (Bool.and_eq_true_iff.1 history).1 (r,old) root
  have eq : σ.refValid b.history h.root = !g.endedBy (.write p) := by
    simpa [loc,off,held,refers,live] using test
  refine ⟨by rw [same,loc],stored,?_⟩
  rw [eq,Bool.not_eq_true',exchange_ended_iff sel slots safe]

end Kernel.DescribeProof
