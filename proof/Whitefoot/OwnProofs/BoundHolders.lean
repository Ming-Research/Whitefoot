module

public import Whitefoot.OwnProofs.CallEntry
public import Whitefoot.OwnProofs.RowEntryHolder

/-!
# A reference variable bound on every way was bound on each edge [REF-1, PAR-1]

The analysis says of a reference variable whether every way to a node has bound
it (`Holder.bound`), whatever became of the reference since. Read backwards, a
variable bound after a node's events was bound before them or by one of them
(`bound_before`), and one bound on entry to a node was bound at the end of the
node the edge comes from, a backedge included (`bound_edge`). At a body's first
node it is a reference parameter (`bound_entry`).
-/

@[expose] public section


namespace Kernel
namespace BoundHolders

open Joins

variable {Ty : Type}

/-- Every way to these holders has bound `x`. -/
def BoundIn (x : String) (hs : List (Holder Ty)) : Prop :=
  ∃ h ∈ hs, h.name = x ∧ h.bound = true

variable {x : String} {xs ys : List (Holder Ty)}

/-! ## The events of a node -/

theorem bound_kept (x : String) (input : List (Holder Ty)) :
    EntryHolder.HolderKept x fun hs : List (Holder Ty) => BoundIn x hs → BoundIn x input where
  filter _ ha := fun ⟨h, mem, is⟩ => ha ⟨h, (List.mem_filter.mp mem).1, is⟩
  invalid p why ha := by
    rintro ⟨h, mem, name, bound⟩
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
    change (if p g then _ else g) = h at eq
    have same : g.name = h.name ∧ g.bound = h.bound := by
      rw [← eq]
      split <;> exact ⟨rfl, rfl⟩
    exact ha ⟨g, hg, same.1.trans name, same.2.trans bound⟩
  bound ne ha := by
    rintro ⟨h, mem, name, is⟩
    rcases List.mem_append.mp mem with old | fresh
    · exact ha ⟨h, old, name, is⟩
    · exact (ne (name.symm.trans (congrArg Holder.name (List.mem_singleton.mp fresh)))).elim

/-- A variable bound on every way after some events was so before them, or is one
they bind. -/
theorem bound_before [DecidableEq Ty] {input : AState Ty} (c : Ctx Ty) (es : List (Ev Ty))
    (after : BoundIn x (es.foldl (fun s e => (evStep c s e).1) input).holders) :
    BoundIn x input.holders ∨ x ∈ es.flatMap refWrites := by
  by_cases write : x ∈ es.flatMap refWrites
  · exact .inr write
  · exact .inl (EntryHolder.kept_of_unbound (bound_kept x input.holders) (fun h => h) c es write after)

/-- The copy of a reference before a launch that the analysis admits is of one
every way has bound. -/
theorem bound_prepared [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty}
    (clean : (evStep c a (.prepareRef x)).2 = []) : BoundIn x a.holders := by
  simp only [evStep, preparationRejection] at clean
  split at clean
  · rename_i some_
    cases look : a.holders.find? (·.name == x) with
    | none => simp [look] at some_
    | some h =>
      rw [look] at some_
      exact ⟨h, List.mem_of_find?_eq_some look, by simpa using List.find?_some look, some_⟩
  · cases clean

/-! ## The conversions at a loop head -/

theorem bound_mapped {f : Holder Ty → Holder Ty} (name : ∀ h, (f h).name = h.name)
    (bound : ∀ h, (f h).bound = h.bound) (after : BoundIn x (xs.map f)) : BoundIn x xs := by
  obtain ⟨_, mem, is, all⟩ := after
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp mem
  exact ⟨h, hh, (name h).symm.trans is, (bound h).symm.trans all⟩

variable [DecidableEq Ty]

theorem atHeader_bound (j : Nat) (rb : List String) (h : Holder Ty) : (h.atHeader j rb).bound = h.bound := by
  unfold Holder.atHeader
  split <;> rfl

theorem joinEntering_bound (j : Nat) (rb : List String) (h : Holder Ty) :
    (h.joinEntering j rb).bound = h.bound := by
  unfold Holder.joinEntering
  split <;> rfl

theorem joinKeySets_bound (j : Nat) (rb : List String) (h : Holder Ty) :
    (h.joinKeySets j rb).bound = h.bound := by
  unfold Holder.joinKeySets
  split <;> rfl

/-! ## The joins -/

theorem bound_join (after : BoundIn x (joinHolders xs ys)) : BoundIn x xs ∧ BoundIn x ys := by
  obtain ⟨h, mem, name, is⟩ := after
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
    cases look : ys.find? (·.name == a.name) with
    | none =>
      simp only [look] at eq
      rw [← eq] at is
      simp [unboundOnEdge] at is
    | some b =>
      simp only [look] at eq
      rw [← eq] at name is
      have both : a.bound = true ∧ b.bound = true := by simpa [mergeHolder] using is
      have name : a.name = x := name
      have same : b.name = a.name := by simpa using List.find?_some look
      exact ⟨⟨a, ha, name, both.1⟩, ⟨b, List.mem_of_find?_eq_some look, same.trans name, both.2⟩⟩
  · obtain ⟨a, _, eq⟩ := List.mem_map.mp mem
    rw [← eq] at is
    simp [unboundOnEdge] at is

theorem bound_joined {es : List (List (Holder Ty))} (edge : xs ∈ es) (after : BoundIn x (joinEdges es)) :
    BoundIn x xs := by
  cases es with
  | nil => cases edge
  | cons seed rest =>
    have all := fold_back (f := joinHolders) (BoundIn x) (BoundIn x) (fun _ _ => bound_join)
      (show BoundIn x (rest.foldl joinHolders seed) from after)
    exact (List.mem_cons.mp edge).elim (fun e => e.symm ▸ all.1) (all.2 xs)

/-- A variable bound on every way to a loop head was bound on the entering
edges, and its summary holds it bound. -/
theorem bound_enter {j : Nat} {live rb : List String}
    (after : BoundIn x ((enterHolders j live xs ys).map (Holder.joinKeySets j rb))) :
    BoundIn x xs ∧ ∀ g, ys.find? (·.name == x) = some g → g.bound = true := by
  obtain ⟨w, mem, name, is⟩ := bound_mapped (Holder.joinKeySets_name j rb) (joinKeySets_bound j rb) after
  obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
  cases look : ys.find? (·.name == e.name) with
  | none =>
    simp only [look] at eq
    subst w
    refine ⟨⟨e, he, name, is⟩, fun g hg => ?_⟩
    rw [name, hg] at look
    cases look
  | some g =>
    simp only [look] at eq
    subst w
    have both : e.bound = true ∧ g.bound = true := by simpa using is
    have name : e.name = x := name
    refine ⟨⟨e, he, name, both.1⟩, fun u hu => ?_⟩
    rw [name, hu] at look
    cases look
    exact both.2

private theorem bound_added {j : Nat} {h y : Holder Ty} {s : AState Ty} (name : h.name = x)
    (after : (addBack h j y s).bound = true) : y.bound = true ∧ BoundIn x s.holders := by
  cases look : s.holders.find? (·.name == h.name) with
  | none => simp [addBack, look, unboundOnEdge] at after
  | some b =>
    have both : y.bound = true ∧ b.bound = true := by simpa [addBack, look] using after
    have same : b.name = h.name := by simpa using List.find?_some look
    exact ⟨both.1, b, List.mem_of_find?_eq_some look, same.trans name, both.2⟩

/-- Nor did a backedge miss it. -/
theorem bound_back {allow : SRoot → Prop} {j : Nat} {live rb : List String} {cur seed : List (Holder Ty)}
    {bs : List (AState Ty)} (hold : Holders allow xs) (hcur : Holders allow cur) (hb : ∀ s ∈ bs, Joins.Good allow s)
    (he : cur = (enterHolders j live seed xs).map (Holder.joinKeySets j rb))
    (hfix : keepHolders xs (headerHolders xs cur j bs) = xs) {s : AState Ty} (hm : s ∈ bs)
    (after : BoundIn x cur) : BoundIn x s.holders := by
  obtain ⟨h, mem, name, _⟩ := id after
  have look := summary_held hold hcur hb hfix mem
  rw [name] at look
  rw [he] at after
  have is := (bound_enter after).2 _ look
  unfold summarizeHolder at is
  exact (fold_back (f := addBack h j) (fun a : Holder Ty => a.bound = true)
    (fun t : AState Ty => BoundIn x t.holders) (fun _ _ => bound_added name) is).2 s hm

/-! ## The edges of the settled pass -/

variable {allow : SRoot → Prop} {tc : TypeCells Ty} {b : Body Ty} {j k : Nat} {a o : AState Ty}

private theorem forward {pr : Nat → Query Ty → Bool} {po : PassOut Ty} {extra : Summaries Ty}
    (h : FinalPass allow tc pr b po extra) (hk : k < b.nodes.length) (ha : po.ins[k]? = some (some a))
    (hj : j ∈ preds b k) (ho : (po.outs[j]?).bind id = some o) (after : BoundIn x a.holders) :
    BoundIn x o.holders := by
  have hm : o ∈ incoming b po k := List.mem_filterMap.mpr ⟨j, hj, ho⟩
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) (earlier hj))
  have eq := Option.some.inj (Option.some.inj (ha.symm.trans (h.atNode hk).before))
  suffices BoundIn x (joinEdges ((incoming b po k).map (·.holders))) from
    bound_joined (List.mem_map.mpr ⟨o, hm, rfl⟩) this
  rw [eq] at after
  simp [input, passInput, ctxAt, hk0] at after
  split at after
  · have entered : BoundIn x (((joinEdges ((incoming b po k).map (·.holders))).map
        (Holder.atHeader k (reboundAt b k))).map (Holder.joinEntering k (reboundAt b k))) := by
      simpa only [List.map_map] using (bound_enter after).1
    exact bound_mapped (Holder.atHeader_name k _) (atHeader_bound k _)
      (bound_mapped (Holder.joinEntering_name k _) (joinEntering_bound k _) entered)
  · exact after

private theorem backward {pr : Nat → Query Ty → Bool} {po : PassOut Ty} {extra : Summaries Ty}
    (h : FinalPass allow tc pr b po extra) (hk : k < b.nodes.length) (ha : po.ins[k]? = some (some a))
    {node : Node Ty} (hn : b.nodes[j]? = some node) (hb : node.back = some k)
    (ho : (po.outs[j]?).bind id = some o) (after : BoundIn x a.holders) : BoundIn x o.holders := by
  obtain ⟨ga, hg, ⟨_, _, he⟩, fix, hm⟩ := h.back_summary hk ha hn hb ho
  have converted := bound_back (h.good k) ga.holders hg he fix (List.mem_map.mpr ⟨o, hm, rfl⟩) after
  exact bound_mapped (Holder.atHeader_name k (reboundAt b k)) (atHeader_bound k (reboundAt b k)) converted

/-- A variable bound on every way to a node was so at the end of the node an edge
into it leaves. -/
theorem bound_edge {prog : OwnProgram Ty} {ask : Nat → Nat → Query Ty → Bool} {fn : Nat} {extra : Summaries Ty}
    (h : FinalPass allow tc (ask fn) b (analyzeBody tc (ask fn) b).pass extra)
    (hf : programFormed tc ask prog = true) (hb : prog[fn]? = some b)
    {node : Node Ty} (hn : b.nodes[j]? = some node) (he : k ∈ node.succ ∨ node.back = some k)
    (ho : ((analyzeBody tc (ask fn) b).pass.outs[j]?).bind id = some o)
    (ha : (analyzeBody tc (ask fn) b).pass.ins[k]? = some (some a)) (after : BoundIn x a.holders) :
    BoundIn x o.holders := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  have hedges : b.edgesFormed = true := by
    simp only [programFormed, Bool.and_eq_true] at hf
    exact List.all_eq_true.mp hf.1.1.1.2 b (List.mem_of_getElem? hb)
  have hs := List.all_eq_true.mp hedges j (List.mem_range.mpr hj)
  simp only [hn, Bool.and_eq_true] at hs
  rcases he with hsuc | hback
  · have hl := List.all_eq_true.mp hs.1.1 k hsuc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact forward h hl.2 ha (by simp [preds, hl.1, hn, hsuc]) ho after
  · have hl : k ≤ j := by simpa [hback] using hs.1.2
    exact backward h (Nat.lt_of_le_of_lt hl hj) ha hn hback ho after

/-- A variable bound on entry to a body is one of its reference parameters. -/
theorem bound_entry {pr : Nat → Query Ty → Bool}
    (ha : (analyzeBody tc pr b).pass.ins[0]? = some (some a)) (after : BoundIn x a.holders) :
    ∃ t, (x, t, BindMode.ref) ∈ b.params := by
  change (settle tc pr b (summaryFuel b) []).1.ins[0]? = _ at ha
  rw [settle_pass] at ha
  have hn : 0 < b.nodes.length :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ha).1
      (Nat.le_of_eq (recorded_first tc pr b _ b.nodes.length (Nat.le_refl _)).1)
  rw [(recorded tc pr b _ hn).before] at ha
  rw [← Option.some.inj (Option.some.inj ha)] at after
  simp [input, passInput, ctxAt] at after
  have entered : BoundIn x (((entryState b).holders.map (Holder.atHeader 0 (reboundAt b 0))).map
      (Holder.joinEntering 0 (reboundAt b 0))) := by
    simpa only [List.map_map] using (bound_enter after).1
  obtain ⟨h, mem, name, _⟩ := bound_mapped (Holder.atHeader_name 0 _) (atHeader_bound 0 _)
    (bound_mapped (Holder.joinEntering_name 0 _) (joinEntering_bound 0 _) entered)
  obtain ⟨y, t, par, rfl⟩ := entry_holder mem
  exact ⟨t, by rw [← name]; exact par⟩

end BoundHolders
end Kernel
