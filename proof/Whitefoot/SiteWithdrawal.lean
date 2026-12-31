module

public import Whitefoot.SiteCallProof

/-! # Exhaustion of row and call withdrawals [PAR-1]

Count original occurrences still eligible for withdrawal. One name may
remove multiple occurrences, and repeated failures at one call site need
only one slot in the bound. -/

@[expose] public section


namespace Kernel.SiteWithdrawal

variable {σ : StateSetting} {src : Source}

def actions (i : Into σ SPt) : List (Act σ) :=
  match i with
  | .entry _ => []
  | .step _ as | .header _ as _ | .invariant _ as _ _ => as
  | .join _ _ inputs => inputs.flatMap (·.2)
  | .continuation _ before _ after => before ++ after

def body (c : SrcCode σ) : List (Act σ) :=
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
      change (here, a) ∈ (st, b) :: siteActInputs (siteAct st b) (d :: ds) at mem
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
    cases i <;> simp [actions, List.flatMap_map, List.map_flatMap]

theorem starts_eq (c : SrcCode σ) (w : Withheld) :
    (c.withholding w).starts = c.starts := by
  unfold SrcCode.withholding SrcCode.without
  split <;> first | rfl | split <;> rfl

/-- Starting calls have a separate argument list. Their atom evaluations
must supply no operation rows, even when other functions contain starts. -/
def AtomicStarts (c : SrcCode σ) : Prop :=
  ∀ p acts info, (p, acts, info) ∈ c.starts →
    ∀ n r args ty, Act.row n r args ty ∉ acts

def names (c : SrcCode σ) : List String :=
  (body c).filterMap fun | .row n .. => some n | _ => none

private theorem surviving {c : SrcCode (siteStateSetting src)} {w : Withheld}
    {states : List (SPt × SiteState src)} {p : SPt} {st : Option (SiteState src)}
    {acts : List (Act (siteStateSetting src))} {n r : String} {args : List String}
    {ty : (siteStateSetting src).Ty} (atom : AtomicStarts c)
    (edge : (p, st, acts) ∈ siteEdges (c.withholding w) states)
    (mem : Act.row n r args ty ∈ acts) : n ∈ names c ∧ n ∉ w.rows := by
  rcases edge_mem edge mem with old | ⟨q, bs, info, start, inArgs⟩
  · rw [body_map] at old
    obtain ⟨act, h, eq⟩ := List.mem_map.mp old
    cases act with
    | row name s ops kind =>
      simp only [Act.withholding] at eq
      split at eq
      · cases eq
      · rename_i no
        cases eq
        exact ⟨List.mem_filterMap.mpr ⟨_, h, rfl⟩, fun hn => no (List.contains_iff_mem.mpr hn)⟩
    | _ => cases eq
  · rw [starts_eq] at start
    exact False.elim (atom _ _ _ start _ _ _ _ inArgs)

private theorem refused_row {m : SoloMember} {fn : String} {c : SrcCode (siteStateSetting src)}
    {w : Withheld} {n : String} (atom : AtomicStarts c)
    (mem : n ∈ (m.refuses src fn c w).rows) : n ∈ names c ∧ n ∉ w.rows := by
  unfold SoloMember.refuses at mem
  dsimp only at mem
  -- The inversion does not depend on how the site derives an obligation.
  generalize siteDerivationFor src (c.withholding w) = derives at mem
  generalize siteStatesOf (c.withholding w) derives = states at mem
  obtain ⟨⟨name, unread⟩, item, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
  obtain ⟨⟨p, st, acts⟩, edge, item⟩ := List.mem_flatMap.mp item
  obtain ⟨⟨here, a⟩, input, got⟩ := List.mem_filterMap.mp item
  obtain ⟨s, _, input⟩ := List.mem_flatMap.mp input
  unfold siteInputsFor at input
  have member := act_mem input
  rw [List.mem_reverse] at member
  have atEdge := List.mem_reverse.mp ((List.dropWhile_sublist _).subset member)
  -- Other acts give no row. Do not reduce the judgment of a row here.
  cases a with
  | row name' r args ty =>
    dsimp only at got
    generalize siteRowFaults (siteStateParams src) derives here r args = faults at got
    obtain rfl := (Prod.mk.inj (Option.some.inj (Option.ite_none_left_eq_some.mp got).2)).1
    exact surviving atom (List.mem_filter.mp edge).1 atEdge
  | _ => cases got

def pred (i : Into σ SPt) : Option SPt :=
  match i with
  | .continuation p .. => some p
  | _ => none

private theorem same_pred (c : SrcCode σ) (w : Withheld) (q : SPt) :
    pred (SymCode.into (c.withholding w) q) = pred (SymCode.into c q) := by
  let lookup := fun (t : List (SPt × Into σ SPt)) =>
    pred (((t.find? (·.1 == q)).map (·.2)).getD (.step q []))
  have map (t : List (SPt × Into σ SPt)) (F : SPt × Into σ SPt → SPt × Into σ SPt)
      (key : ∀ x, (F x).1 = x.1) (ok : ∀ x, pred (F x).2 = pred x.2) :
      lookup (t.map F) = lookup t := by
    have same : ((fun x : SPt × Into σ SPt => x.1 == q) ∘ F) = fun x => x.1 == q := by
      funext x
      simp only [Function.comp_apply, key]
    simp only [lookup]
    rw [List.find?_map, same]
    cases t.find? (fun x => x.1 == q) with
    | none => rfl
    | some x => exact ok x
  change lookup (c.withholding w).table = lookup c.table
  unfold SrcCode.withholding
  split
  · rfl
  change lookup ((c.without w.headers).table.map _) = _
  refine (map _ _ ?_ ?_).trans ?_
  · intro ⟨_, _⟩; rfl
  · intro ⟨p, i⟩
    cases i <;> rfl
  · unfold SrcCode.without
    split
    · rfl
    change lookup (c.table.map _) = _
    refine map _ _ ?_ ?_
    · intro ⟨_, _⟩; rfl
    intro ⟨p, i⟩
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
      ⟨List.mem_filterMap.mpr ⟨q, hq, by rw [e]⟩, by simpa using ne⟩, rfl⟩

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
  exact ⟨(call_mem c x.1).mpr prev, by simpa using (Bool.and_eq_true_iff.mp fresh).2⟩

def left {α : Type} [DecidableEq α] (xs gone : List α) :=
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

def remaining (c : SrcCode σ) (w : Withheld) :=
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
          exact progress (Bool.and_eq_true_iff.mpr ⟨List.isEmpty_iff.mpr empty, List.isEmpty_iff.mpr h⟩)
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
  have table : c.table.flatMap (fun x => actions x.2) = c.table.flatMap fun (_, i) =>
      match i with
      | .entry _ => []
      | .step _ as | .header _ as _ | .invariant _ as _ _ => as
      | .join _ _ inputs => inputs.flatMap (·.2)
      | .continuation _ before _ after => before ++ after := by
    congr 1
    funext x
    obtain ⟨p, i⟩ := x
    cases i <;> rfl
  have bound : (names c).length ≤ (body c).length := List.length_filterMap_le _ _
  have room : left (names c) [] + left (c.owedCalls.map Prod.fst) [] <
      (body c ++ c.starts.flatMap (·.2.1)).length + c.owedCalls.length + 1 := by
    have rows : left (names c) [] ≤ (names c).length := List.length_filter_le _ _
    have calls : left (c.owedCalls.map Prod.fst) [] ≤ c.owedCalls.length := by
      have := List.length_filter_le (fun p => decide (p ∉ ([] : List SPt))) (c.owedCalls.map Prod.fst)
      rwa [List.length_map] at this
    rw [List.length_append]
    omega
  unfold body at room
  rw [table] at room
  exact room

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

/-- Count occurrences in the original table. Several entries may have
the same key, but losing that key removes all of them from the bound. -/
def candidates (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src)) :=
  c.table.flatMap fun (p, i) => match i with
    | .header _ _ h =>
      if m.holds fn p then h.invariants.zipIdx.map (fun x => (p, x.2)) else []
    | _ => []

private theorem count_candidates :
    (candidates fn m c).length = innerInvariants fn m c := by
  unfold candidates innerInvariants
  induction c.table with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨p, i⟩ := row
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    cases i <;> try rfl
    cases mine : m.holds fn p <;> simp [mine]

private theorem candidate_mem {p e : SPt} {acts : List (Act (siteStateSetting src))}
    {h : HeaderInfo} {inv : HeaderInvariant} {k : Nat}
    (listed : (p, Into.header e acts h) ∈ c.table)
    (mine : m.holds fn p = true) (item : (inv, k) ∈ h.invariants.zipIdx) :
    (p, k) ∈ candidates fn m c := by
  refine List.mem_flatMap.mpr ⟨_, listed, ?_⟩
  simp only [mine, ↓reduceIte]
  exact List.mem_map.mpr ⟨(inv, k), item, rfl⟩

private theorem listed_header {p e : SPt} {acts : List (Act (siteStateSetting src))}
    {h : HeaderInfo} (edge : SymCode.into c p = .header e acts h) :
    (p, Into.header e acts h) ∈ c.table := by
  change ((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = _ at edge
  cases found : c.table.find? (·.1 == p) with
  | none => simp [found] at edge
  | some pair =>
    obtain ⟨q, i⟩ := pair
    have key : q = p := by simpa using List.find?_some found
    subst q
    rw [found] at edge
    change i = .header e acts h at edge
    subst i
    exact List.mem_of_find?_eq_some found

def Adds (keys old new : List (SPt × Nat)) : Prop :=
  ∃ extra, new = old ++ extra ∧ ∀ x ∈ extra, x ∈ keys ∧ x ∉ old

theorem Adds.refl (keys old : List (SPt × Nat)) : Adds keys old old :=
  ⟨[], (List.append_nil _).symm, by simp⟩

theorem Adds.trans {keys a b d : List (SPt × Nat)}
    (first : Adds keys a b) (second : Adds keys b d) : Adds keys a d := by
  obtain ⟨xs, rfl, left⟩ := first
  obtain ⟨ys, rfl, right⟩ := second
  refine ⟨xs ++ ys, List.append_assoc _ _ _, ?_⟩
  intro x mem
  rcases List.mem_append.mp mem with hx | hy
  · exact left x hx
  · exact ⟨(right x hy).1, fun old => (right x hy).2 (List.mem_append_left _ old)⟩

private theorem base_adds (s : HeaderWalkState src) (p : SPt) :
    Adds (candidates fn m c) s.2.2 (headerWalker src fn m c s p).2.2 := by
  rw [failures]
  cases edge : SymCode.into c p <;> simp only [headerBase] <;> try exact Adds.refl _ _
  split
  · exact Adds.refl _ _
  · rename_i active
    have mine : m.holds fn p = true := by
      cases eq : m.holds fn p with
      | true => rfl
      | false => simp [eq] at active
    rw [List.partition_eq_filter_filter]
    refine ⟨_, rfl, ?_⟩
    intro x mem
    obtain ⟨mapped, fresh⟩ := List.mem_filter.mp mem
    obtain ⟨⟨inv, k⟩, item, rfl⟩ := List.mem_map.mp mapped
    exact ⟨candidate_mem (listed_header edge) mine (List.mem_filter.mp item).1,
      by simpa using fresh⟩

private theorem walk_adds (xs : List SPt) (s : HeaderWalkState src) :
    Adds (candidates fn m c) s.2.2 (xs.foldl (headerWalker src fn m c) s).2.2 := by
  induction xs generalizing s with
  | nil => exact Adds.refl _ _
  | cons p xs ih =>
    exact Adds.trans (base_adds (fn := fn) (m := m) (c := c) s p)
      (ih (headerWalker src fn m c s p))

private theorem round_adds (dropped : List (SPt × Nat)) :
    Adds (candidates fn m c) dropped (underived src fn m c dropped) := by
  have base : Adds (candidates fn m c) dropped (siteHeaderWalk src fn m c dropped c.order).2.2 :=
    walk_adds (fn := fn) (m := m) (c := c) c.order ([], [], dropped)
  apply Adds.trans base
  simp only [underived]
  refine ⟨_, rfl, ?_⟩
  intro x mem
  obtain ⟨⟨p, i⟩, listed, lost⟩ := List.mem_flatMap.mp mem
  cases i <;> simp only at lost <;> try contradiction
  split at lost
  · contradiction
  · rename_i active
    have mine : m.holds fn p = true := by
      cases eq : m.holds fn p with
      | true => rfl
      | false => simp [eq] at active
    obtain ⟨⟨inv, k⟩, item, hit⟩ := List.mem_filterMap.mp lost
    dsimp only at hit
    split at hit
    · cases hit
    · rename_i rejected
      cases hit
      refine ⟨candidate_mem listed mine item, ?_⟩
      intro old
      exact rejected (Bool.or_eq_true_iff.mpr (.inl (by simpa using old)))

private theorem persist (xs : List SPt) (s : HeaderWalkState src) :
    s.2.2 ⊆ (xs.foldl (headerWalker src fn m c) s).2.2 := by
  obtain ⟨_, eq, _⟩ := walk_adds (fn := fn) (m := m) (c := c) xs s
  rw [eq]
  intro x mem
  exact List.mem_append_left _ mem

private theorem nonempty (candidate : (inv, k) ∈ h.invariants.zipIdx) :
    h.invariants.isEmpty = false := by
  cases eq : h.invariants with
  | nil => simp [eq] at candidate
  | cons => rfl

private theorem survived (kept : (p, k) ∉ underived src fn m c dropped) :
    (p, k) ∉ (siteHeaderWalk src fn m c dropped c.order).2.2 :=
  fun mem => kept (List.mem_append_left _ mem)

/-- Only the prefix before this occurrence is available at the base.
Even an empty batch needs a successful predecessor lookup. -/
theorem base_checked (order : c.order = before ++ p :: after)
    (edge : SymCode.into c p = .header e acts h)
    (mine : m.holds fn p = true) (candidate : (inv, k) ∈ h.invariants.zipIdx)
    (kept : (p, k) ∉ underived src fn m c dropped) :
    ∃ st, (siteHeaderWalk src fn m c dropped before).1.lookup e = some st ∧
      ({ h with invariants := [inv] } : HeaderInfo).batch.all
        (siteDerivationFor src c (baseBatchState (siteActs st acts) h)) = true := by
  let s := siteHeaderWalk src fn m c dropped before
  have afterBase : (p, k) ∉ (headerWalker src fn m c s p).2.2 := by
    intro lost
    apply survived kept
    rw [order, siteHeaderWalk, List.foldl_append, List.foldl_cons]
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
  | none => simp
  | some st =>
    have rejected : ({ h with invariants := [inv] } : HeaderInfo).batch.all
        (siteDerivationFor src c (baseBatchState (siteActs st acts) h)) ≠ true :=
      fun ok => bad ⟨st, found, ok⟩
    simp [rejected]

/-- Each listed back edge must supply its own input. The next check
sees the completed walk, including all failures at earlier bases. -/
theorem next_checked (listed : (p, Into.header e acts h) ∈ c.table)
    (mine : m.holds fn p = true) (candidate : (inv, k) ∈ h.invariants.zipIdx)
    (kept : (p, k) ∉ underived src fn m c dropped)
    (next : (q, back) ∈ (c.nexts.lookup p).getD []) :
    ∃ st, (siteHeaderWalk src fn m c dropped c.order).1.lookup q = some st ∧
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
    cases found : (siteHeaderWalk src fn m c dropped c.order).1.lookup q with
    | none => simp [found] at ok
    | some st => exact False.elim (bad ⟨st, found, by simpa [found] using ok⟩)
  · rfl

#print axioms base_checked
#print axioms next_checked

end Kernel.SiteWithdrawal

namespace Kernel.SiteWithdrawal

variable {src : Source} {fn : String} {m : SoloMember} {c : SrcCode (siteStateSetting src)}
  {dropped : List (SPt × Nat)}

/-- Recover the input of the last executed round. This also holds for
a truncated walk and makes no assertion of stability at zero fuel. -/
theorem last_round (src : Source) (fn : String) (m : SoloMember)
    (c : SrcCode (siteStateSetting src)) (fuel : Nat) (dropped : List (SPt × Nat)) :
    ∃ prior, dropped ⊆ prior ∧
      underived src fn m c prior = undrawn src fn m c (fuel + 1) dropped := by
  induction fuel using Nat.strongRecOn generalizing dropped with
  | _ fuel ih =>
    rw [undrawn]
    obtain ⟨extra, eq, _⟩ := round_adds (fn := fn) (m := m) (c := c) dropped
    split
    · rename_i same
      have same := beq_iff_eq.mp same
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
      (∃ st, (siteHeaderWalk src fn m c prior before).1.lookup e = some st ∧
        ({ h with invariants := [inv] } : HeaderInfo).batch.all
          (siteDerivationFor src c (baseBatchState (siteActs st acts) h)) = true) ∧
      ∀ q back, (q, back) ∈ (c.nexts.lookup p).getD [] →
        ∃ st, (siteHeaderWalk src fn m c prior c.order).1.lookup q = some st ∧
          ({ h with invariants := [inv] } : HeaderInfo).batch.all
            (siteDerivationFor src c (nextBatchState (siteActs st back) h)) = true := by
  obtain ⟨prior, sub, eq⟩ := last_round src fn m c fuel dropped
  rw [← eq] at kept
  exact ⟨prior, sub, eq, base_checked order edge mine candidate kept,
    fun _ _ next => next_checked listed mine candidate kept next⟩

#print axioms last_batches

end Kernel.SiteWithdrawal

namespace Kernel.SiteWithdrawal

variable {src : Source} {fn : String} {m : SoloMember} {c : SrcCode (siteStateSetting src)}

private theorem headers_settle (fuel : Nat) (dropped : List (SPt × Nat))
    (room : left (candidates fn m c) dropped < fuel) :
    let final := undrawn src fn m c fuel dropped
    underived src fn m c final = final := by
  induction fuel generalizing dropped with
  | zero => omega
  | succ n ih =>
    change underived src fn m c (undrawn src fn m c (n + 1) dropped) =
      undrawn src fn m c (n + 1) dropped
    rw [undrawn]
    obtain ⟨more, eq, valid⟩ := round_adds (fn := fn) (m := m) (c := c) dropped
    split
    · rename_i same
      have same := beq_iff_eq.mp same
      rw [eq, List.length_append] at same
      have empty : more = [] := List.length_eq_zero_iff.mp (by omega)
      simp [eq, empty]
    · rename_i progress
      have nonempty : more ≠ [] := by
        intro empty
        apply progress
        simp [eq, empty]
      have less := (decreases _ _ _ valid).2 nonempty
      have fits : left (candidates fn m c) (underived src fn m c dropped) < n := by
        rw [eq]
        omega
      exact ih _ fits

/-- The budget used by enterAlone and withheldFrom suffices even with
prior withdrawals, repeated table keys and repeated back-edge failures. -/
theorem headers_stable (src : Source) (fn : String) (m : SoloMember)
    (c : SrcCode (siteStateSetting src)) (dropped : List (SPt × Nat)) :
    let final := undrawn src fn m c (innerInvariants fn m c + 1) dropped
    underived src fn m c final = final := by
  apply headers_settle
  rw [← count_candidates]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Recheck each retained index under the final exclusions. A successful
header lookup supplies the table occurrence for the back-edge checks. -/
theorem stable_batches {before after : List SPt} {p e : SPt} {k : Nat}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {inv : HeaderInvariant}
    {old : List (SPt × Nat)}
    (order : c.order = before ++ p :: after)
    (edge : SymCode.into c p = .header e acts h)
    (mine : m.holds fn p = true) (candidate : (inv, k) ∈ h.invariants.zipIdx)
    (kept : (p, k) ∉ undrawn src fn m c (innerInvariants fn m c + 1) old) :
    let final := undrawn src fn m c (innerInvariants fn m c + 1) old
    (∃ st, (siteHeaderWalk src fn m c final before).1.lookup e = some st ∧
      ({ h with invariants := [inv] } : HeaderInfo).batch.all
        (siteDerivationFor src c (baseBatchState (siteActs st acts) h)) = true) ∧
    ∀ q back, (q, back) ∈ (c.nexts.lookup p).getD [] →
      ∃ st, (siteHeaderWalk src fn m c final c.order).1.lookup q = some st ∧
        ({ h with invariants := [inv] } : HeaderInfo).batch.all
          (siteDerivationFor src c (nextBatchState (siteActs st back) h)) = true := by
  let final := undrawn src fn m c (innerInvariants fn m c + 1) old
  have checked : (p, k) ∉ underived src fn m c final := by
    have fixed : underived src fn m c final = final := headers_stable src fn m c old
    rw [fixed]
    exact kept
  exact ⟨base_checked order edge mine candidate checked,
    fun _ _ next => next_checked (listed_header edge) mine candidate checked next⟩

#print axioms stable_batches
#print axioms headers_stable

end Kernel.SiteWithdrawal

namespace Kernel.SiteWithdrawal

/-- Every progressing row/call round recalculates the header exclusions
from the original indices. A run with no such round returns its input. -/
private theorem recalculated (src : Source) (fn : String) (m : SoloMember)
    (c : SrcCode (siteStateSetting src)) (fuel : Nat) (initial : Withheld) :
    let w := m.withheldFrom src fn c fuel initial
    w = initial ∨
      underived src fn m (c.withholding { w with headers := [] }) w.headers = w.headers := by
  induction fuel generalizing initial with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [SoloMember.withheldFrom]
    dsimp only
    split
    · exact .inl rfl
    · let more := m.refuses src fn c initial
      let next := { initial with
        rows := initial.rows ++ more.rows
        unread := initial.unread ++ more.unread
        calls := initial.calls ++ more.calls }
      let code := c.withholding { next with headers := [] }
      let updated := { next with
        headers := undrawn src fn m code (innerInvariants fn m code + 1) initial.headers }
      right
      rcases ih updated with stop | stable
      · change m.withheldFrom src fn c n updated = updated at stop
        let w := m.withheldFrom src fn c n updated
        change underived src fn m (c.withholding { w with headers := [] }) w.headers = w.headers
        unfold w
        rw [stop]
        exact headers_stable src fn m code initial.headers
      · exact stable

theorem withheld_headers (src : Source) (fn : String) (m : SoloMember)
    (c : SrcCode (siteStateSetting src)) :
    let w := m.withheld src fn c
    w = {} ∨ underived src fn m (c.withholding { w with headers := [] }) w.headers = w.headers := by
  unfold SoloMember.withheld
  apply recalculated

#print axioms withheld_headers

end Kernel.SiteWithdrawal
