module

public import Whitefoot.DescribeProof.Forms.AtomicNodes
public import Whitefoot.DescribeProof.OwnWriteTyped

/-!
# The store observed at atomic entry (part L8, #2123)

The state root gets a place. Every older root keeps its place and type.
In particular the parameters used to select the observed parts of a
referent keep their entry values.
-/

@[expose] public section


namespace Kernel.FormsProof

open StateProof Growing Writes DescribeProof.OwnWriteTyped

variable {σ : StateSetting} {st t : State σ} {root ver : String} {ty : σ.Ty}
  {a : ArrivalAt σ} {v : SValuation}

/-- Place the state without changing the store or the entry snapshot. -/
def placeState (a : ArrivalAt σ) (root : String) (p : Place) : ArrivalAt σ :=
  { a with place := fun x => if x = root then some p else a.place x, saved := none }

private theorem older_typed (laws : StateLaws σ) (well : st.WellFormed = true)
    (after : t.WellFormed = true) (shape : AtomicShape st t root ver ty)
    (fresh : st.has (entryVerName root) = false) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (p : Place) {r u : String}
    (mem : (r, u) ∈ st.roots) (ne : r ≠ root) :
    RootTyped t (placeState a root p) r u := by
  have older : ∀ x, st.has x = true → t.tyOf x = st.tyOf x := by
    intro x hx
    refine tyOf_cases well after ?_ (.inl hx)
    intro n hn
    rw [shape.nodes]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)
  have formal : t.formal? r = st.formal? r := by
    rw [formal?_eq, formal?_eq, shape.known, shape.names, lookup_filter_ne root r ne]
  refine typed_moved formal (older u (has_of_isVer (wf_rootVer well _ mem)))
    (fun d hd x hx => older _ (parameters_held cover rooted mem hd x (List.mem_cons_of_mem _ hx)).1) ?_
  obtain ⟨q, at_, agree⟩ := cover.2.2.2.1 (r, u) mem
  have same : (placeState a root p).place r = a.place r := ite_eq_right ne
  refine typed_agreement laws (a := placeState a root p) (p := q) (same.trans at_) agree fun d hd x hx => ?_
  obtain ⟨has, value⟩ := parameters_held cover rooted mem hd x hx
  have off : x ≠ root := by
    rintro rfl
    rw [fresh] at has
    cases has
  have kept : (placeState a root p).place x = a.place x := ite_eq_right off
  rw [kept]
  exact value

theorem atomic_store (laws : StateLaws σ) (well : st.WellFormed = true)
    (after : t.WellFormed = true) (shape : AtomicShape st t root ver ty)
    (fresh : st.has (entryVerName root) = false) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) {p : Place} {w : Owned}
    (read : a.store.get? p = some (.owned w)) (typed : typedHeld σ (.owned w) ty = true) :
    StoreTyped σ t (placeState a root p) := by
  refine storeTyped_of fun r u mem => ⟨wf_rootVer after _ mem, ?_⟩
  rw [shape.roots] at mem
  rcases List.mem_cons.1 mem with eq | old
  · cases eq
    have node : (⟨ver, .ver .base, ty⟩ : SNode σ) ∈ t.nodes := by
      rw [shape.nodes]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have verTy : t.tyOf ver = some ty := tyOf_of_mem (wf_parts after).1 node
    unfold RootTyped
    rw [shape.own]
    intro q h t' placed got ht
    have at_ : (placeState a root p).place root = some p := ite_eq_left rfl
    obtain rfl := Option.some.inj (at_.symm.trans placed)
    obtain rfl := Option.some.inj (read.symm.trans got)
    obtain rfl := Option.some.inj (verTy.symm.trans ht)
    exact typed
  · obtain ⟨mem, off⟩ := List.mem_filter.1 old
    exact older_typed laws well after shape fresh rooted cover p mem (by simpa using off)

end Kernel.FormsProof
