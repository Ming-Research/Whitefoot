module

public import Whitefoot.DescribeProof.EntrySteps
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.OwnProofs.ConsumeKeeps
public import Whitefoot.OwnProofs.RowEditEvents

/-! # What a member receives at launch [PAR-1, PAR-2, REF-2]

A binding event in the new activation and the continuing validity of
the source selection are two different facts. In particular, copying a
range with no elements emits a binding even if the source was invalid. -/

@[expose] public section


namespace Kernel.MemberEntry

variable {P : Type}

theorem indexedBounds (lo hi : Int) (i : Nat) (low : 0 ≤ lo) (high : hi < 2 ^ 64)
    (index : i < (hi - lo).toNat) :
    lo ≤ lo + i ∧ lo + i < hi ∧ 0 ≤ lo + i ∧ lo + i < 2 ^ 64 := by omega

theorem lastArgument (s : Store) (act : ActId) (prior : List (String × Held))
    (x : String) (v : Held) (rest : List (String × Held)) (last : x ∉ rest.map Prod.fst) :
    (bindArgs s act (prior ++ (x, v) :: rest)).root? (.binding act x) = some v := by
  let put := fun (st : Store) (a : String × Held) => st.setRoot (.binding act a.1) (some a.2)
  change ((prior ++ (x,v) :: rest).foldl put (s.beginActivation act)).root? _ = _
  rw [List.foldl_append, List.foldl_cons]
  have keep (st : Store) : (rest.foldl put st).root? (.binding act x) = st.root? (.binding act x) := by
    induction rest generalizing st with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at last
      rw [List.foldl_cons, ih last.2]
      exact Store.root?_setRoot_other _ _ (fun eq => last.1 (by cases eq; rfl))
  rw [keep]
  exact Store.root?_setRoot_self _ _ _

theorem firstWhole (p copy : Place) (rest : List (CellPlaces × Place)) :
    Place.redirectBy (((p : CellPlaces), copy) :: rest) p = copy := by
  simp [Place.redirectBy, CellPlaces.covers, CellPlaces.below, ov_covers_refl]

private theorem startValid (m : Machine P) (s o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (k : Nat) (pt : P) (args : List (String × Held)) (on : m.record = true)
    (root : Root) (old : refValid m.trace root = true ∨
      ∃ x v ts, (x, v) ∈ args ∧ v.targets = some ts ∧
        root = .binding (o ++ [(m.counts o).started], 0) x) :
    refValid (startNext m s o site cs r k pt args).trace root = true := by
  let n := startBase m s o site cs r k pt args
  let child := o ++ [(m.counts o).started]
  let e : Event := { strand := s, kind := .start child, origin := n.originOf s }
  unfold startNext
  rw [DescribeProof.emit_after _ (show n.record = true from on)]
  apply bindEvents_valid ({ n with trace := n.trace.push e } : Machine P) s (child, 0) args root on
  refine old.imp_left ?_
  intro valid
  obtain ⟨i, ts, base, bound⟩ : ∃ i ts base, lastBind m.trace root = some (i, ts, base) := by
    cases h : lastBind m.trace root with
    | none => simp [refValid, refValidWith, h] at valid
    | some a => exact ⟨a.1, a.2.1, a.2.2, rfl⟩
  obtain ⟨same, quiet, calm⟩ := ConsumeKeeps.inert_step (R := root) (t := m.trace) (e := e)
    (show ConsumeKeeps.InertKind e.kind from trivial)
  exact Creation.valid_push bound valid e same (fun _ h => by rw [Creation.inv_none quiet] at h; cases h) (calm ts base)

/-- Indexing is relative to the batch. The origin may have started other
strands already, and the supplied member number need not be zero. -/
theorem batchValid (m : Machine P) (s o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (k : Nat) (es : List (P × List (String × Held))) (on : m.record = true) :
    let b := (startMembers m s o site cs r k es).1
    (∀ root, refValid m.trace root = true → refValid b.trace root = true) ∧
    ∀ i a, es[i]? = some a → ∀ x v ts, (x, v) ∈ a.2 → v.targets = some ts →
      refValid b.trace (.binding (o ++ [(m.counts o).started + i], 0) x) = true := by
  induction es generalizing m k with
  | nil => exact ⟨fun _ h => h, fun i _ h => by simp at h⟩
  | cons a es ih =>
    obtain ⟨pt, args⟩ := a
    rw [startMembers_cons]
    let n := startNext m s o site cs r k pt args
    have recOn : n.record = true := by
      unfold n startNext
      rw [Machine.emit, ite_eq_left (show (startBase m s o site cs r k pt args).record = true from on)]
      exact on
    obtain ⟨keep, later⟩ := ih n (k+1) recOn
    refine ⟨fun root hv => keep _ (startValid m s o site cs r k pt args on root (.inl hv)), ?_⟩
    intro i a atIndex x v ts mem hv
    cases i with
    | zero =>
      cases atIndex
      exact keep _ (startValid m s o site cs r k pt args on _ (.inr ⟨x,v,ts,mem,hv,rfl⟩))
    | succ i =>
      have h := later i a atIndex x v ts mem hv
      have count : (n.counts o).started = (m.counts o).started + 1 :=
        StrandOrigins.startNext_counts _ _ _ _ _ _ _ _ _
      rw [count, Nat.add_assoc, Nat.add_comm 1 i] at h
      exact h

theorem batchArgument (m : Machine P) (s o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (k : Nat) (es : List (P × List (String × Held))) (on : m.record = true)
    (i : Nat) (a : P × List (String × Held)) (atIndex : es[i]? = some a)
    (x : String) (v : Held) (ts : List Place) (mem : (x,v) ∈ a.2) (hv : v.targets = some ts) :
    refValid (startMembers m s o site cs r k es).1.trace
      (.binding (o ++ [(m.counts o).started + i], 0) x) = true :=
  (batchValid m s o site cs r k es on).2 i a atIndex x v ts mem hv

variable {Ty : Type} [DecidableEq Ty]

theorem checkedHolder (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (x : String)
    (uses : holderOf c p = some x) (ok : placeRejection c a p = none) :
    ∃ h ∈ a.holders, a.holders.find? (·.name == x) = some h ∧ h.invalid = none := by
  unfold placeRejection at ok
  rw [uses] at ok
  split at ok
  · contradiction
  cases found : a.holders.find? (·.name == x) with
  | none => simp [found] at ok
  | some h =>
    refine ⟨h, List.mem_of_find?_eq_some found, rfl, ?_⟩
    cases bad : h.invalid with
    | none => rfl
    | some why => simp [found, bad] at ok

/-- Retain the particular resolved window, even when the reference
selects no elements. -/
theorem windowSurvival (c : Ctx Ty) (a : AState Ty) (x : RPlace Ty) (w : Ty)
    (keeps : Loc Ty → Loc Ty → Bool) (h : Holder Ty) (ok : h.invalid = none)
    (mem : h ∈ (endWindowRefs c a x w keeps).holders) :
    h ∈ a.holders ∧ ∀ xl ∈ resolve a x, ∀ t ∈ h.targets,
      intoWindow c w xl t = true → keeps xl t = true := by
  let ev := fun xl => InvEv.other (ρ := String) fun t => intoWindow c w xl t && !keeps xl t
  have steps := (RowEditEvents.foldl_steps c (resolve a x) ev "a window operation ended its bound" a).recordWrite (resolve a x)
  obtain ⟨before, tests⟩ := steps.survive ok mem
  refine ⟨before, ?_⟩
  intro xl atWindow t target inside
  have passed := tests (ev xl) (List.mem_map_of_mem atWindow) t target
  simpa [ev, invalidates, inside] using passed

theorem directRemoval (c : Ctx Ty) (a : AState Ty) (x : RPlace Ty) (w : Ty)
    (xl t : Loc Ty) (h : Holder Ty) (direct : c.body.rowCalls.contains c.node = true)
    (atWindow : xl ∈ resolve a x) (inside : intoWindow c w xl t = true)
    (target : t ∈ h.targets) (ok : h.invalid = none) :
    h ∉ (endWindowRefs c a x w (callKeeps c a .removes)).holders := by
  intro mem
  have keep := (windowSurvival c a x w _ h ok mem).2 xl atWindow t target inside
  simp [callKeeps] at keep
  exact keep.1.1 (by simpa using direct)

#print axioms indexedBounds
#print axioms lastArgument
#print axioms firstWhole
#print axioms batchValid
#print axioms batchArgument
#print axioms checkedHolder
#print axioms windowSurvival
#print axioms directRemoval

end Kernel.MemberEntry
