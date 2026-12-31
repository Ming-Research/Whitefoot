module

public import Whitefoot.StateProof.Header.CapturePositions

/-! # What one visit of a header publishes

The incoming edge selects one target of each holder. The indices of that
target have the integers the ownership side recorded for the tracked path. An
index of any other target has no value at this visit. -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof StateProof.HeaderArrived StateProof.HeaderSummary StateProof.SavedPaths
  StateProof.HeaderBinder StateProof.ReadKey

variable {σ : StateSetting} {T : Type} {S : State σ} {u : SValuation} {val old : Valuation}

/-- Each index of a target that has a partner in the path reads its integer. -/
def Positions (S : State σ) (u : SValuation) (t : RefTarget) (ss : List (StepR T)) (v : Valuation) : Prop :=
  ∀ (k : Nat) y i, t.path.subscripts[k]? = some y → (ss.flatMap StepR.syms)[k]? = some i →
    contentIndex (evalAll σ u S) y = some (Int.ofNat (v i))

theorem Positions.incoming {t : RefTarget} {ss : List (StepR T)} (h : Positions S u t ss val) (count : Nat) :
    ArrivalValues.IncomingPositions S u t ss val count :=
  fun k _ y i atY atI => h k y i atY atI

theorem Positions.shorter {t : RefTarget} {ps ss : List (StepR T)} (h : Positions S u t ss val)
    (pre : ps <+: ss) : Positions S u t ps val := by
  intro k y i atY atI
  obtain ⟨rest, rfl⟩ := pre
  refine h k y i atY ?_
  rw [List.flatMap_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atI).1]
  exact atI

/-- The one target the state selects for a reference variable. -/
def Picks (S : State σ) (u : SValuation) (name : String) (t : RefTarget) : Prop :=
  ∃ ver, S.rootVer name = some ver ∧
    (S.targetsOf S.nodes.length ver).filter (RefTarget.selected u (evalAll σ u S)) = [t]

theorem Picks.incoming {name : String} {t : RefTarget} (h : Picks S u name t) :
    incomingTargets S u name = [t] := by
  obtain ⟨ver, root, one⟩ := h
  exact incoming_one root one

/-- Where the state gives an identity a value that is an integer, it is the
integer the run's valuation gives the symbol. -/
def Agrees (heads : Nat → Option String) (S : State σ) (u : SValuation) (val : Valuation) (i : Sym) : Prop :=
  ∀ x z, identityIn heads S i = some x → contentIndex (evalAll σ u S) x = some z → z = Int.ofNat (val i)

variable {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)} {a0 a : ArrivalAt σ}
  {v0 v w : SValuation} {r : String} {ls : List HeaderLoc} {d l : HeaderLoc} {t : RefTarget}

private theorem same_length_subscripts {p q : SPath} {here there : String → Option Int}
    (path : SamePath here there p q) : p.subscripts.length = q.subscripts.length := by
  induction path with
  | nil => rfl
  | field _ _ ih => exact ih
  | payload _ _ _ ih => exact ih
  | index _ _ ih => exact congrArg Nat.succ ih

/-- An index of a location whose root the incoming target does not have is
given no value. -/
theorem indexValues_other (hr : (r, ls) ∈ h.summaries) (one : incomingTargets I v r = [t])
    (off : l.root ≠ t.root) {x : String} (hx : x ∈ (h.indexPath r l.root l.path).subscripts) :
    h.indexValues I v x = none := by
  cases found : h.indexValues I v x with
  | none => rfl
  | some c =>
    exfalso
    unfold HeaderInfo.indexValues at found
    obtain ⟨⟨r', ls'⟩, _, h1⟩ := findSome_mem found
    obtain ⟨l', _, h2⟩ := findSome_mem h1
    obtain ⟨t', ht', h3'⟩ := findSome_mem h2
    have h3 : (if (t'.root == l'.root) = true then
        (((h.indexPath r' l'.root l'.path).subscripts.zip t'.path.subscripts).lookup x).bind
          (contentIn (evalAll σ v I)) else none) = some c := h3'
    split at h3
    · next hroot =>
      obtain ⟨y, h4, _⟩ := Option.bind_eq_some_iff.1 h3
      obtain ⟨same, roots⟩ := indexNames_base (List.of_mem_zip (mem_of_lookup _ h4)).1 hx
      rw [same, one] at ht'
      rw [List.mem_singleton.1 ht'] at hroot
      exact off (roots.symm.trans (beq_iff_eq.1 hroot).symm)
    · cases h3

/-- So its content at the header is undefined. -/
theorem unselected_index (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls)
    (one : incomingTargets I v r = [t]) (off : l.root ≠ t.root) {x : String}
    (hx : x ∈ (h.indexPath r l.root l.path).subscripts) :
    contentIndex (evalAll σ w (headerSummaries E h)) x = none := by
  have listed : x ∈ h.indices :=
    List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨(r, ls), hr, List.mem_flatMap.2 ⟨l, hl, hx⟩⟩)
  have empty : contentIn (evalAll σ w (headerSummaries E h)) x = none := by
    rw [own_content A.wfS w ((summariesShape A.ok).indices x listed), A.values, atArrival_index A.ok listed,
      indexValues_other hr one off hx]
    rfl
  simp [contentIndex, contentValue, empty]

/-- The header's own version of a holder selects the target its summary does. -/
theorem summary_picks (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) {p : RefTarget}
    (one : ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName r)).filter
      (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = [p]) :
    Picks (headerSummaries E h) w r p := by
  obtain ⟨ty, hty, D⟩ := (summariesShape A.ok).done r ls hr
  obtain ⟨ev, hev, _⟩ := version_of_type hty
  obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.1
    (headerSummaries_hasRoot (entering := E) (h := h) (r := r) (by rw [hev]; rfl))
  have eq : sv = versionName h r := D.root (r, sv) (mem_of_lookup _ hsv) rfl
  refine ⟨sv, hsv, ?_⟩
  have node := targetsOf_node A.wfS (node?_mem D.version).1
  rw [eq]
  refine (congrArg (List.filter _) node).trans ?_
  exact one

/-- A symbol of a converted path is named by the steps up to its own. -/
theorem headerSteps_sym {j : Nat} {g : String} {root : SRoot} :
    ∀ (ss : List (StepR T)) (pre : List StepTag) (i : Sym),
      i ∈ (headerSteps j g root pre ss).flatMap StepR.syms →
        ∃ tags e, i = .header j g root tags e ∧ pre.length < tags.length
  | [], _, _, no => by simp [headerSteps] at no
  | s :: ss, pre, i, mem => by
    rw [headerSteps, List.flatMap_cons] at mem
    rcases List.mem_append.1 mem with here | later
    · have : ∃ e, i = .header j g root (pre ++ [s.tag]) e := by
        cases s <;> simp only [StepR.atHeader, StepR.syms, List.mem_cons, List.not_mem_nil, or_false] at here
        all_goals first
          | exact ⟨0, here⟩
          | (rcases here with here | here
             · exact ⟨0, here⟩
             · exact ⟨1, here⟩)
      obtain ⟨e, eq⟩ := this
      exact ⟨_, e, eq, by simp⟩
    · obtain ⟨tags, e, eq, lt⟩ := headerSteps_sym ss (pre ++ [s.tag]) i later
      refine ⟨tags, e, eq, Nat.lt_trans ?_ lt⟩
      simp

theorem Spine.length {tc : TypeCells T} {own : σ.Ty → Option T} {ty : σ.Ty} {ss : SPath} {ps : List (StepR T)}
    (h : Spine σ tc own ty ss ps) : ss.length = ps.length := by
  induction h with
  | nil => rfl
  | field _ _ ih => exact congrArg Nat.succ ih
  | payload _ _ _ _ ih => exact congrArg Nat.succ ih
  | index _ _ _ _ _ ih => exact congrArg Nat.succ ih

section Visit

variable [DecidableEq T] {tc : TypeCells T} {own : σ.Ty → Option T} {b : Body T} {pr : Nat → Query T → Bool}
  {j : Nat} {heads : Nat → Option String} {input : AState T} {g : Holder T} {loc L : Loc T}

/-- An identity of a holder is an index of one listed location of that root. -/
theorem identity_source (read : Reading tc own b pr j heads E I h input) (A : Arrived E I h nexts a0 a v0 v w)
    (mem : g ∈ input.holders) (req : required (reboundAt b j) g = true) (hr : (g.name, ls) ∈ h.summaries)
    {root : SRoot} {tags : List StepTag} {e : Nat} {x : String}
    (key : identityIn heads (headerSummaries E h) (.header j g.name root tags e) = some x) :
    ∃ d ∈ ls, root.isRootOf (headerSummaries E h) d.root = true ∧
      x ∈ (h.indexPath g.name d.root d.path).subscripts ∧
      tags.length ≤ (h.indexPath g.name d.root d.path).length := by
  obtain ⟨_, _, D⟩ := (summariesShape A.ok).done _ _ hr
  have summary : (headerSummaries E h).summaryOf (headSummary h.name g.name) =
      h.targets (headerBases E h) g.name ls := by
    unfold State.summaryOf
    change (match (headerSummaries E h).node? (h.summaryName g.name) with
      | some ⟨_, .val (.summary ts), _⟩ => ts
      | _ => []) = _
    rw [D.value]
  unfold identityIn at key
  simp only [Sym.keyed, read.ordinary g mem req, Bool.false_eq_true, ite_false, read.head] at key
  rw [summary] at key
  split at key
  · next y one =>
    have same : y = x := by
      split at key
      · exact Option.some.inj key
      · cases key
    subst same
    have found := List.mem_eraseDups.1 (one.symm ▸ List.mem_singleton_self y)
    obtain ⟨t, ht, named⟩ := List.mem_filterMap.1 found
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    split at named
    · next rooted =>
      unfold RefTarget.identity at named
      split at named
      · next fits =>
        split at named
        · next k last =>
          cases named
          have inside := List.mem_of_mem_take (List.mem_of_getLast? last)
          refine ⟨d, hd, rooted, List.mem_filterMap.2 ⟨.index _, inside, rfl⟩, ?_⟩
          exact of_decide_eq_true (Bool.and_eq_true_iff.1 fits).2
        · cases named
      · cases named
    · cases named
  · cases key

/-- The value an identity of a location has is the index the state paired with
its position in the path. -/
theorem identity_position (read : Reading tc own b pr j heads E I h input) (A : Arrived E I h nexts a0 a v0 v w)
    (mem : g ∈ input.holders) (req : required (reboundAt b j) g = true) (hr : (g.name, ls) ∈ h.summaries)
    (hd : d ∈ ls) (m : Matches tc own (headerSummaries E h) j g.name d loc) {i : Sym}
    (hi : i ∈ loc.known.steps.flatMap StepR.syms) {x : String}
    (key : identityIn heads (headerSummaries E h) i = some x) :
    ∃ k : Nat, (loc.known.steps.flatMap StepR.syms)[k]? = some i ∧
      (h.indexPath g.name d.root d.path).subscripts[k]? = some x := by
  obtain ⟨_, ps, _, ⟨rest, eq⟩, spine, _, size, names⟩ := alignment read A mem req hr hd m
  have fixed := m.named
  rw [← eq, Joins.headerSteps_append] at fixed
  have parts := List.append_inj fixed (Joins.headerSteps_length ..)
  rw [← eq, List.flatMap_append] at hi ⊢
  rcases List.mem_append.1 hi with here | later
  · obtain ⟨k, at_⟩ := List.mem_iff_getElem?.1 here
    have lt := (List.getElem?_eq_some_iff.1 at_).1
    have there := List.getElem?_eq_getElem (size ▸ lt)
    have named := names _ (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨at_, there⟩))
    refine ⟨k, by rw [List.getElem?_append_left lt]; exact at_, there.trans ?_⟩
    exact named.symm.trans key
  · exfalso
    rw [← parts.2] at later
    obtain ⟨tags, e, rfl, long⟩ := headerSteps_sym rest _ i later
    obtain ⟨d', hd', rooted, _, short⟩ := identity_source read A mem req hr key
    obtain rfl := one_location A.ok hr hd' hd (read.distinct ls _ hr d' hd' d hd _ rooted m.root)
    rw [spine.length] at short
    simp at long
    omega

/-- One visit of a header, for one live holder. `t` is the target the edge
selected, `d` the listed location that describes it, and `L` the location the
ownership side carried here. No answer and no value of an index is assumed to
match: `atHead` is the recorded path's own equation. -/
theorem visit_agrees (read : Reading tc own b pr j heads E I h input) (A : Arrived E I h nexts a0 a v0 v w)
    (mem : g ∈ input.holders) (req : required (reboundAt b j) g = true) (hr : (g.name, ls) ∈ h.summaries)
    (one : incomingTargets I v g.name = [t]) (hd : d ∈ ls) (same : d.root = t.root)
    (hl : loc ∈ g.targets) (m : Matches tc own (headerSummaries E h) j g.name d loc)
    (apart : ∀ l ∈ g.targets, ∀ l' ∈ g.targets, ∀ x, l.known.root.isRootOf (headerSummaries E h) x = true →
      l'.known.root.isRootOf (headerSummaries E h) x = true → l = l')
    (hL : L ∈ g.targets) (rootL : L.known.root.isRootOf (headerSummaries E h) t.root = true)
    (atHead : Positions (headerSummaries E h) w (h.target (headerBases E h) g.name d) L.known.steps val)
    (fixed : ∀ l ∈ g.targets, headerSteps j g.name l.known.root [] l.known.steps = l.known.steps) :
    ∀ l ∈ g.targets, ∀ i ∈ l.known.steps.flatMap StepR.syms, Agrees heads (headerSummaries E h) w val i := by
  obtain rfl := apart loc hl L hL t.root (same ▸ m.root) rootL
  intro l member i hi x z key value
  have form := hi
  rw [← fixed l member] at form
  obtain ⟨tags, e, rfl, _⟩ := headerSteps_sym _ _ _ form
  obtain ⟨d', hd', rooted, inside, _⟩ := identity_source read A mem req hr key
  by_cases root : d'.root = t.root
  · obtain rfl := apart l member loc hl t.root (root ▸ rooted) (same ▸ m.root)
    obtain ⟨k, atI, atX⟩ := identity_position read A mem req hr hd m hi key
    exact Option.some.inj (value.symm.trans (atHead k _ _ atX atI))
  · rw [unselected_index A hr hd' one root inside] at value
    cases value

end Visit

/-- The recorded conversion and the operands read on the incoming path give the
integers at the header's own names. -/
theorem arrived_positions {j : Nat} {g : String} {root : SRoot} {ss ps : List (StepR T)} {entry : SValuation}
    {t p : RefTarget} {front tail : SPath} (agree : Joins.HeaderAgree val old j g root [] ss)
    (retained : ps <+: headerSteps j g root [] ss) (split : t.path = front ++ tail)
    (path : SamePath (contentIndex (evalAll σ u S)) (contentIndex (evalAll σ entry I)) p.path front)
    (records : Recorded I S entry u t p) (incoming : Positions I entry t ss old) :
    Positions S u p ps val := by
  intro k x i atX atI
  have short : k < p.path.subscripts.length := (List.getElem?_eq_some_iff.1 atX).1
  have inside : k < front.subscripts.length := same_length_subscripts path ▸ short
  obtain ⟨y, atFront⟩ : ∃ y, front.subscripts[k]? = some y := ⟨_, List.getElem?_eq_getElem inside⟩
  have atY : t.path.subscripts[k]? = some y := by
    have joined : t.path.subscripts = front.subscripts ++ tail.subscripts := by
      rw [split]
      exact List.filterMap_append
    rw [joined, List.getElem?_append_left inside]
    exact atFront
  have paired : (x, y) ∈ p.path.subscripts.zip t.path.subscripts :=
    List.mem_of_getElem? (i := k) (List.getElem?_zip_eq_some.mpr ⟨atX, atY⟩)
  obtain ⟨rest, eq⟩ := retained
  have values := ArrivalValues.converted_positions agree
  rw [← eq, List.flatMap_append, List.map_append] at values
  have hit : ((ss.flatMap StepR.syms).map old)[k]? = some (val i) := by
    have inMap : k < ((ps.flatMap StepR.syms).map val).length := by
      rw [List.length_map]
      exact (List.getElem?_eq_some_iff.1 atI).1
    rw [← values, List.getElem?_append_left inMap, List.getElem?_map, atI]
    rfl
  rw [List.getElem?_map] at hit
  obtain ⟨o, atO, value⟩ := Option.map_eq_some_iff.mp hit
  have operand := incoming k y o atY atO
  rw [value] at operand
  obtain ⟨z, left, _, right⟩ := records x y paired
  have same : z = Int.ofNat (val i) := Option.some.inj (by
    simpa [contentIndex, contentValue, left] using operand)
  simp [contentIndex, contentValue, right, same]

end Kernel.HeaderPaths
