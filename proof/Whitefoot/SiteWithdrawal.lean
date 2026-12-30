import Whitefoot.SiteCallProof

/-! # Exhaustion of row and call withdrawals [PAR-1]

Count original occurrences still eligible for withdrawal. One name may
remove multiple occurrences, and repeated failures at one call site need
only one slot in the bound. -/

namespace Kernel.SiteWithdrawal

variable {σ : StateSetting} {src : Source}

private def actions (i : Into σ SPt) : List (Act σ) :=
  match i with
  | .entry _ => []
  | .step _ as | .header _ as _ | .invariant _ as _ _ => as
  | .join _ _ inputs => inputs.flatMap (·.2)
  | .continuation _ before _ after => before ++ after

private def body (c : SrcCode σ) : List (Act σ) :=
  c.table.flatMap (fun x => actions x.2) ++ c.nexts.flatMap fun x => x.2.flatMap (·.2)

private theorem act_mem {st here : SiteState src} {a : Act (siteStateSetting src)}
    {acts : List (Act (siteStateSetting src))} (mem : (here, a) ∈ siteActInputs st acts) :
    a ∈ acts := by
  induction acts generalizing st with
  | nil => cases mem
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases List.mem_singleton.mp mem
      exact List.mem_cons_self
    | cons d ds =>
      rw [siteActInputs] at mem
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tail)

private theorem edge_mem {c : SrcCode (siteStateSetting src)} {states : List (SPt × SiteState src)}
    {p : SPt} {u : Option (SiteState src)} {acts : List (Act (siteStateSetting src))}
    {a : Act (siteStateSetting src)} (edge : (p, u, acts) ∈ siteEdges c states) (mem : a ∈ acts) :
    a ∈ body c ∨ ∃ q before info, (q, before, info) ∈ c.starts ∧ a ∈ before := by
  unfold siteEdges at edge
  dsimp only at edge
  rcases List.mem_append.mp edge with rest | start
  · left
    rcases List.mem_append.mp rest with table | next
    · obtain ⟨⟨q,i⟩, hi, input⟩ := List.mem_flatMap.mp table
      refine List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨(q,i), hi, ?_⟩))
      rcases List.mem_append.mp input with pred | after
      · obtain ⟨⟨r, bs⟩, hr, eq⟩ := List.mem_map.mp pred
        cases eq
        cases i <;> simp only [Into.edges, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hr
        all_goals first
          | contradiction
          | exact List.mem_flatMap.mpr ⟨_, hr, mem⟩
          | obtain ⟨_, rfl⟩ := hr; exact mem
          | obtain ⟨_, rfl⟩ := hr; exact List.mem_append.mpr (.inl mem)
      · cases i <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at after
        all_goals first | contradiction | obtain ⟨_, _, rfl⟩ := after; exact List.mem_append.mpr (.inr mem)
    · obtain ⟨x, hx, pred⟩ := List.mem_flatMap.mp next
      obtain ⟨⟨r, bs⟩, hr, eq⟩ := List.mem_map.mp pred
      cases eq
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_, hx, List.mem_flatMap.mpr ⟨_, hr, mem⟩⟩))
  · obtain ⟨⟨q, bs, info⟩, h, eq⟩ := List.mem_map.mp start
    cases eq
    exact Or.inr ⟨q, bs, info, h, mem⟩

private theorem without_body (c : SrcCode σ) (hs : List (SPt × Nat)) :
    body (c.without hs) = body c := by
  unfold SrcCode.without
  split
  · rfl
  simp only [body, List.flatMap_map]
  congr 2
  funext x
  rcases x with ⟨p, i⟩
  cases i <;> rfl

private theorem body_map (c : SrcCode σ) (w : Withheld) :
    body (c.withholding w) = (body c).map (Act.withholding w.rows) := by
  unfold SrcCode.withholding
  split
  · subst w
    suffices h : Act.withholding (σ := σ) [] = id by rw [show ({} : Withheld).rows = [] from rfl, h, List.map_id]
    funext a
    cases a <;> rfl
  rw [← without_body c w.headers]
  simp only [body, List.flatMap_map, List.map_append, List.map_flatMap]
  congr 2
  · funext x
    rcases x with ⟨p, i⟩
    cases i <;> simp [actions, List.flatMap_map, List.map_flatMap, Function.comp_def]
  · funext x
    rcases x with ⟨p, inputs⟩
    simp [List.flatMap_map, List.map_flatMap, Function.comp_def]

private theorem starts_eq (c : SrcCode σ) (w : Withheld) :
    (c.withholding w).starts = c.starts := by
  unfold SrcCode.withholding SrcCode.without
  split <;> first | rfl | split <;> rfl

/-- Starting calls have a separate argument list. Their atom evaluations
must supply no operation rows, even when other functions contain starts. -/
def AtomicStarts (c : SrcCode σ) : Prop :=
  ∀ p acts info, (p, acts, info) ∈ c.starts →
    ∀ n r args ty, Act.row n r args ty ∉ acts

private def names (c : SrcCode σ) : List String :=
  (body c).filterMap fun | .row n .. => some n | _ => none

private theorem refused_row {m : SoloMember} {fn : String} {c : SrcCode (siteStateSetting src)}
    {w : Withheld} {n : String} (atom : AtomicStarts c)
    (mem : n ∈ (m.refuses src fn c w).rows) : n ∈ names c ∧ n ∉ w.rows := by
  unfold SoloMember.refuses at mem
  dsimp only at mem
  obtain ⟨⟨name, unread⟩, item, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
  obtain ⟨⟨p, st, acts⟩, edge, item⟩ := List.mem_flatMap.mp item
  obtain ⟨⟨here, a⟩, input, got⟩ := List.mem_filterMap.mp item
  obtain ⟨s, _, input⟩ := List.mem_flatMap.mp input
  unfold siteInputsFor at input
  have member := act_mem input
  rw [List.mem_reverse] at member
  have atEdge := List.mem_reverse.mp ((List.dropWhile_sublist _).subset member)
  cases a <;> simp only at got <;> try contradiction
  split at got
  · cases got
  cases got
  rcases edge_mem (List.mem_filter.mp edge).1 atEdge with old | ⟨q, bs, info, start, inArgs⟩
  · rw [body_map] at old
    obtain ⟨act, h, eq⟩ := List.mem_map.mp old
    cases act <;> simp only [Act.withholding] at eq <;> try contradiction
    split at eq
    · cases eq
    · rename_i no
      cases eq
      exact ⟨List.mem_filterMap.mpr ⟨_, h, rfl⟩, fun hn => no (List.contains_iff_mem.mpr hn)⟩
  · rw [starts_eq] at start
    exact False.elim (atom _ _ _ start _ _ _ _ inArgs)

private def pred (i : Into σ SPt) : Option SPt :=
  match i with
  | .continuation p .. => some p
  | _ => none

private theorem same_pred (c : SrcCode σ) (w : Withheld) (q : SPt) :
    pred (SymCode.into (c.withholding w) q) = pred (SymCode.into c q) := by
  let lookup := fun (t : List (SPt × Into σ SPt)) =>
    pred (((t.find? (·.1 == q)).map (·.2)).getD (.step q []))
  have map (t : List (SPt × Into σ SPt)) (g : SPt → Into σ SPt → Into σ SPt)
      (ok : ∀ p i, pred (g p i) = pred i) :
      lookup (t.map fun (p,i) => (p, g p i)) = lookup t := by
    simp only [lookup, List.find?_map, Function.comp_def]
    cases t.find? (·.1 == q) with
    | none => rfl
    | some x => exact ok _ _
  change lookup (c.withholding w).table = lookup c.table
  unfold SrcCode.withholding
  split
  · rfl
  trans lookup (c.without w.headers).table
  · apply map
    intro p i
    cases i <;> rfl
  · unfold SrcCode.without
    split
    · rfl
    apply map
    intro p i
    cases i <;> rfl

private theorem call_mem (c : SrcCode σ) (p : SPt) :
    p ∈ c.owedCalls.map Prod.fst ↔
      ((∃ q ∈ c.order, pred (SymCode.into c q) = some p) ∧ p.phase ≠ 5) ∨
        p ∈ c.starts.map Prod.fst := by
  unfold SrcCode.owedCalls
  rw [List.map_append, List.mem_append]
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h
    obtain ⟨⟨r, before, info⟩, hit, rfl⟩ := List.mem_map.mp h
    obtain ⟨inside, ne⟩ := List.mem_filter.mp hit
    obtain ⟨q, hq, eq⟩ := List.mem_filterMap.mp inside
    refine ⟨⟨q, hq, ?_⟩, by simpa using ne⟩
    cases e : SymCode.into c q <;> simp only [e] at eq <;> cases eq
    rfl
  · rintro ⟨⟨q, hq, hit⟩, ne⟩
    cases e : SymCode.into c q <;> rw [e] at hit <;> simp only [pred] at hit <;> cases hit
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨List.mem_filterMap.mpr ⟨q, hq, by rw [e]; rfl⟩, by simpa using ne⟩, rfl⟩

private theorem refused_call {m : SoloMember} {fn : String} {c : SrcCode (siteStateSetting src)}
    {w : Withheld} {p : SPt} (mem : p ∈ (m.refuses src fn c w).calls) :
    p ∈ c.owedCalls.map Prod.fst ∧ p ∉ w.calls := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  obtain ⟨old, fresh⟩ := List.mem_filter.mp (List.mem_filter.mp hx).1
  have prev := (call_mem (c.withholding w) x.1).mp (List.mem_map.mpr ⟨x, old, rfl⟩)
  have order : (c.withholding w).order = c.order := by
    unfold SrcCode.withholding SrcCode.without
    split <;> first | rfl | split <;> rfl
  simp only [same_pred, starts_eq, order] at prev
  exact ⟨(call_mem c x.1).mpr prev, by simpa using (Bool.and_eq_true.mp fresh).2⟩

private def left {α : Type} [DecidableEq α] (xs gone : List α) :=
  (xs.filter fun x => decide (x ∉ gone)).length

private theorem decreases {α : Type} [DecidableEq α] (xs gone more : List α)
    (valid : ∀ x ∈ more, x ∈ xs ∧ x ∉ gone) :
    left xs (gone ++ more) ≤ left xs gone ∧
      (more ≠ [] → left xs (gone ++ more) < left xs gone) := by
  have weak (ys : List α) : left ys (gone ++ more) ≤ left ys gone := by
    induction ys with
    | nil => exact Nat.le_refl 0
    | cons y ys ih =>
      by_cases g : y ∈ gone <;> by_cases m : y ∈ more <;>
        simp [left, g, m] at ih ⊢ <;> omega
  refine ⟨weak xs, ?_⟩
  intro nonempty
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨mem, fresh⟩ := valid x hx
  clear valid
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · have h := weak ys
      simp [left, hx, fresh] at h ⊢
      omega
    · have h := ih tail
      by_cases g : y ∈ gone <;> by_cases m : y ∈ more <;>
        simp [left, g, m] at h ⊢ <;> omega

private def remaining (c : SrcCode σ) (w : Withheld) :=
  left (names c) w.rows + left (c.owedCalls.map Prod.fst) w.calls

private theorem settles (m : SoloMember) (fn : String) (c : SrcCode (siteStateSetting src))
    (atom : AtomicStarts c) (fuel : Nat) (w : Withheld) (room : remaining c w < fuel) :
    let more := m.refuses src fn c (m.withheldFrom src fn c fuel w)
    more.rows = [] ∧ more.calls = [] := by
  induction fuel generalizing w with
  | zero => omega
  | succ n ih =>
    rw [SoloMember.withheldFrom]
    dsimp only
    split
    · rename_i done
      simpa only [Bool.and_eq_true, List.isEmpty_iff] using done
    · rename_i progress
      let more := m.refuses src fn c w
      have rows := decreases (names c) w.rows more.rows (fun _ h => refused_row atom h)
      have calls := decreases (c.owedCalls.map Prod.fst) w.calls more.calls (fun _ h => refused_call h)
      apply ih
      change left (names c) (w.rows ++ more.rows) +
        left (c.owedCalls.map Prod.fst) (w.calls ++ more.calls) < n
      unfold remaining at room
      by_cases empty : more.rows = []
      · have ne : more.calls ≠ [] := by
          intro h
          exact progress (Bool.and_eq_true.mpr ⟨List.isEmpty_iff.mpr empty, List.isEmpty_iff.mpr h⟩)
        have := calls.2 ne
        omega
      · have := rows.2 empty
        omega

theorem stable_of_atoms (m : SoloMember) (fn : String) (c : SrcCode (siteStateSetting src))
    (atom : AtomicStarts c) :
    let more := m.refuses src fn c (m.withheld src fn c)
    more.rows = [] ∧ more.calls = [] := by
  unfold SoloMember.withheld
  apply settles m fn c atom
  change left (names c) [] + left (c.owedCalls.map Prod.fst) [] <
    (body c ++ c.starts.flatMap (·.2.1)).length + c.owedCalls.length + 1
  have bound : (names c).length ≤ (body c).length := List.length_filterMap_le _ _
  simp [left]
  omega

theorem stable (m : SoloMember) (fn : String) (c : SrcCode (siteStateSetting src))
    (noStarts : c.starts = []) :
    let more := m.refuses src fn c (m.withheld src fn c)
    more.rows = [] ∧ more.calls = [] := by
  apply stable_of_atoms
  intro p acts info h
  rw [noStarts] at h
  cases h

#print axioms stable_of_atoms

end Kernel.SiteWithdrawal

namespace Kernel.SiteWithdrawal

variable {src : Source} {m : SoloMember} {fn : String} {c : SrcCode (siteStateSetting src)}
    {w : Withheld} {p : SPt} {st here : SiteState src} {acts : List (Act (siteStateSetting src))}

/-- Invert the final refusal check at a surviving call. This uses the
actual lookup so the absent-state case of callRejection is unavailable. -/
theorem retained_call {info : CallInfo (siteStateSetting src)}
    (stable : (m.refuses src fn c w).calls = [])
    (inside : m.holds fn p = true)
    (owed : (p, acts, info) ∈ (c.withholding w).owedCalls)
    (retained : p ∉ w.calls)
    (lookup : (siteStatesOf (c.withholding w) (siteDerivationFor src (c.withholding w))).lookup p =
      some st) :
    callRejection (siteDerivationFor src (c.withholding w)) (some (siteActs st acts)) [] info =
      none := by
  cases rejected : callRejection (siteDerivationFor src (c.withholding w))
      (some (siteActs st acts)) [] info with
  | none => rfl
  | some reason =>
    have bad : p ∈ (m.refuses src fn c w).calls := by
      refine List.mem_map.mpr ⟨(p, acts, info), List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨owed, ?_⟩, ?_⟩, rfl⟩
      · simp [inside, retained]
      · simp only [lookup, Option.map_some, rejected, Option.isSome_some]
    rw [stable] at bad
    cases bad

/-- The test is at this row's prefix, including the before and after lists
of continuations as enumerated by siteEdges. -/
theorem retained_row {name r : String} {args : List String} {ty : (siteStateSetting src).Ty}
    (stable : (m.refuses src fn c w).rows = [])
    (inside : m.holds fn p = true)
    (edge : (p, some st, acts) ∈ siteEdges (c.withholding w)
      (siteStatesOf (c.withholding w) (siteDerivationFor src (c.withholding w))))
    (input : (here, Act.row name r args ty) ∈ siteInputsFor st acts (fun a => a matches .row ..)) :
    siteRowFaults (siteStateParams src) (siteDerivationFor src (c.withholding w)) here r args = [] := by
  let faults := siteRowFaults (siteStateParams src) (siteDerivationFor src (c.withholding w)) here r args
  apply Classical.byContradiction
  intro failure
  have nonempty : faults.isEmpty = false := by
    cases h : faults with
    | nil => exact False.elim (failure h)
    | cons => rfl
  let unread := faults.any fun | .unread _ => true | _ => false
  have bad : name ∈ (m.refuses src fn c w).rows := by
    refine List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(name, unread),
      List.mem_flatMap.mpr ⟨(p, some st, acts), List.mem_filter.mpr ⟨edge, inside⟩,
        List.mem_filterMap.mpr ⟨(here, Act.row name r args ty),
          List.mem_flatMap.mpr ⟨st, List.mem_cons_self, input⟩, ?_⟩⟩, rfl⟩)
    change (if faults.isEmpty then none else some (name, unread)) = some (name, unread)
    rw [nonempty]
    rfl
  rw [stable] at bad
  cases bad

end Kernel.SiteWithdrawal

namespace Kernel.SiteWithdrawal

variable {src : Source} {fn : String} {m : SoloMember} {c : SrcCode (siteStateSetting src)}
  {dropped : List (SPt × Nat)} {before after : List SPt} {p e q : SPt}
  {acts back : List (Act (siteStateSetting src))} {h : HeaderInfo} {inv : HeaderInvariant} {k : Nat}

private theorem failures (s : HeaderWalkState src) (point : SPt) :
    (headerWalker src fn m c s point).2.2 =
      (headerBase (src := src) fn m (siteDerivationFor src c) s.1 s.2.2 point
        (SymCode.into c point)).2 := by
  obtain ⟨states, available, failed⟩ := s
  simp only [headerWalker]
  cases headerBase (src := src) fn m (siteDerivationFor src c) states failed point
    (SymCode.into c point) with
  | mk into lost =>
    dsimp only
    split <;> rfl

/-- A round only appends failures, even when a transfer has no state. -/
private theorem appended (xs : List SPt) (s : HeaderWalkState src) :
    ∃ extra, (xs.foldl (headerWalker src fn m c) s).2.2 = s.2.2 ++ extra := by
  induction xs generalizing s with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons x xs ih =>
    obtain ⟨tail, eq⟩ := ih (headerWalker src fn m c s x)
    rw [List.foldl_cons, eq, failures]
    cases SymCode.into c x <;> simp only [headerBase] <;> try exact ⟨tail, rfl⟩
    split
    · exact ⟨tail, rfl⟩
    · rw [List.partition_eq_filter_filter]
      exact ⟨_, List.append_assoc _ _ _⟩

private theorem persist (xs : List SPt) (s : HeaderWalkState src) :
    s.2.2 ⊆ (xs.foldl (headerWalker src fn m c) s).2.2 := by
  obtain ⟨_, eq⟩ := appended (fn := fn) (m := m) (c := c) xs s
  rw [eq]
  intro x mem
  exact List.mem_append_left _ mem

private theorem nonempty (candidate : (inv, k) ∈ h.invariants.zipIdx) :
    h.invariants.isEmpty = false := by
  cases eq : h.invariants with
  | nil => simp [eq] at candidate
  | cons => rfl

private theorem survived (kept : (p, k) ∉ underived src fn m c dropped) :
    (p, k) ∉ (headerWalk src fn m c dropped c.order).2.2 :=
  fun mem => kept (List.mem_append_left _ mem)

/-- Only the prefix before this occurrence is available at the base.
Even an empty batch needs a successful predecessor lookup. -/
theorem base_checked (order : c.order = before ++ p :: after)
    (edge : SymCode.into c p = .header e acts h)
    (mine : m.holds fn p = true) (candidate : (inv, k) ∈ h.invariants.zipIdx)
    (kept : (p, k) ∉ underived src fn m c dropped) :
    ∃ st, (headerWalk src fn m c dropped before).1.lookup e = some st ∧
      ({ h with invariants := [inv] } : HeaderInfo).batch.all
        (siteDerivationFor src c (baseBatchState (siteActs st acts) h)) = true := by
  let s := headerWalk src fn m c dropped before
  have afterBase : (p, k) ∉ (headerWalker src fn m c s p).2.2 := by
    intro lost
    apply survived kept
    rw [order, headerWalk, List.foldl_append, List.foldl_cons]
    exact persist (fn := fn) (m := m) (c := c) after (headerWalker src fn m c s p) lost
  have fresh : (p, k) ∉ s.2.2 := fun mem =>
    afterBase (persist (fn := fn) (m := m) (c := c) [p] s mem)
  rw [failures, edge] at afterBase
  simp only [headerBase, mine, nonempty candidate, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, List.partition_eq_filter_filter] at afterBase
  refine Classical.byContradiction fun bad => ?_
  apply afterBase
  apply List.mem_append_right
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(inv, k), List.mem_filter.mpr
    ⟨candidate, ?_⟩, rfl⟩, by simp [fresh]⟩
  cases found : s.1.lookup e with
  | none => simp [found]
  | some st =>
    have rejected : ({ h with invariants := [inv] } : HeaderInfo).batch.all
        (siteDerivationFor src c (baseBatchState (siteActs st acts) h)) ≠ true :=
      fun ok => bad ⟨st, found, ok⟩
    simp [found, rejected]

/-- Each listed back edge must supply its own input. The next check
sees the completed walk, including all failures at earlier bases. -/
theorem next_checked (listed : (p, Into.header e acts h) ∈ c.table)
    (mine : m.holds fn p = true) (candidate : (inv, k) ∈ h.invariants.zipIdx)
    (kept : (p, k) ∉ underived src fn m c dropped)
    (next : (q, back) ∈ (c.nexts.lookup p).getD []) :
    ∃ st, (headerWalk src fn m c dropped c.order).1.lookup q = some st ∧
      ({ h with invariants := [inv] } : HeaderInfo).batch.all
        (siteDerivationFor src c (nextBatchState (siteActs st back) h)) = true := by
  have fresh := survived kept
  refine Classical.byContradiction fun bad => ?_
  apply kept
  simp only [underived]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨_, listed, ?_⟩
  simp only [mine, nonempty candidate, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_filterMap.mpr ⟨(inv, k), candidate, ?_⟩
  dsimp only
  split
  · rename_i rejected
    rcases Bool.or_eq_true_iff.mp rejected with lost | checked
    · exact False.elim (fresh (by simpa using lost))
    have ok := List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨(q, back), next, rfl⟩)
    cases found : (headerWalk src fn m c dropped c.order).1.lookup q with
    | none => simp [found] at ok
    | some st => exact False.elim (bad ⟨st, found, by simpa [found] using ok⟩)
  · rfl

#print axioms base_checked
#print axioms next_checked

end Kernel.SiteWithdrawal

namespace Kernel.SiteWithdrawal

variable {src : Source} {fn : String} {m : SoloMember} {c : SrcCode (siteStateSetting src)}
  {dropped : List (SPt × Nat)}

private theorem round_append (src : Source) (fn : String) (m : SoloMember)
    (c : SrcCode (siteStateSetting src)) (dropped : List (SPt × Nat)) :
    ∃ extra, underived src fn m c dropped = dropped ++ extra := by
  obtain ⟨lost, eq⟩ := appended (fn := fn) (m := m) (c := c) c.order ([], [], dropped)
  change (headerWalk src fn m c dropped c.order).2.2 = dropped ++ lost at eq
  simp only [underived, eq, List.append_assoc]
  exact ⟨_, rfl⟩

/-- Recover the input of the last executed round. This also holds for
a truncated walk and makes no assertion of stability at zero fuel. -/
theorem last_round (src : Source) (fn : String) (m : SoloMember)
    (c : SrcCode (siteStateSetting src)) (fuel : Nat) (dropped : List (SPt × Nat)) :
    ∃ prior, dropped ⊆ prior ∧
      underived src fn m c prior = undrawn src fn m c (fuel + 1) dropped := by
  induction fuel using Nat.strongRecOn generalizing dropped with
  | _ fuel ih =>
    rw [undrawn]
    dsimp only
    obtain ⟨extra, eq⟩ := round_append src fn m c dropped
    split
    · rename_i same
      rw [eq, List.length_append] at same
      have empty : extra = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨dropped, List.Subset.refl _, by simp [eq, empty]⟩
    · cases fuel with
      | zero => exact ⟨dropped, List.Subset.refl _, rfl⟩
      | succ n =>
        obtain ⟨prior, sub, last⟩ := ih n (Nat.lt_succ_self n) (underived src fn m c dropped)
        refine ⟨prior, ?_, last⟩
        intro x mem
        apply sub
        rw [eq]
        exact List.mem_append_left _ mem

theorem last_batches {before after : List SPt} {p e : SPt} {fuel k : Nat}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {inv : HeaderInvariant}
    (order : c.order = before ++ p :: after)
    (edge : SymCode.into c p = .header e acts h)
    (listed : (p, Into.header e acts h) ∈ c.table)
    (mine : m.holds fn p = true) (candidate : (inv, k) ∈ h.invariants.zipIdx)
    (kept : (p, k) ∉ undrawn src fn m c (fuel + 1) dropped) :
    ∃ prior, dropped ⊆ prior ∧
      underived src fn m c prior = undrawn src fn m c (fuel + 1) dropped ∧
      (∃ st, (headerWalk src fn m c prior before).1.lookup e = some st ∧
        ({ h with invariants := [inv] } : HeaderInfo).batch.all
          (siteDerivationFor src c (baseBatchState (siteActs st acts) h)) = true) ∧
      ∀ q back, (q, back) ∈ (c.nexts.lookup p).getD [] →
        ∃ st, (headerWalk src fn m c prior c.order).1.lookup q = some st ∧
          ({ h with invariants := [inv] } : HeaderInfo).batch.all
            (siteDerivationFor src c (nextBatchState (siteActs st back) h)) = true := by
  obtain ⟨prior, sub, eq⟩ := last_round src fn m c fuel dropped
  rw [← eq] at kept
  exact ⟨prior, sub, eq, base_checked order edge mine candidate kept,
    fun _ _ next => next_checked listed mine candidate kept next⟩

#print axioms last_batches

end Kernel.SiteWithdrawal
