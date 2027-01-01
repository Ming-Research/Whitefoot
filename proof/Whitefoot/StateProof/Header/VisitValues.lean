module

public import Whitefoot.StateProof.Header.VisitReads
public import Whitefoot.StateProof.Header.FreeIndices

/-! # One valuation in which every index of a visit has its integer

The edge into a header selects one target of each holder, and the indices of
that target have the integers of the tracked path. The header constrains no
index of another target, so a valuation that covers the arrival may give it
the integer the ownership side keeps for it. An answer at the header then
reads those integers for every location of the holder. -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof StateProof.HeaderArrived StateProof.HeaderSummary StateProof.SavedPaths
  StateProof.HeaderBinder StateProof.ReadKey

variable {σ : StateSetting} {T : Type}

/-- One index names one position of a path. -/
theorem index_once : ∀ {p : SPath} {x : String} {m n : Nat}, p.subscripts.Nodup →
    p[m]? = some (.index x) → p[n]? = some (.index x) → m = n
  | [], _, _, _, _, atM, _ => by simp at atM
  | s :: p, x, 0, 0, _, _, _ => rfl
  | s :: p, x, 0, n + 1, once, atM, atN => by
    obtain rfl : s = .index x := by simpa using atM
    have inside : x ∈ SPath.subscripts p :=
      List.mem_filterMap.2 ⟨.index x, List.mem_of_getElem? (by simpa using atN), rfl⟩
    exact absurd inside (List.nodup_cons.1 (show (x :: SPath.subscripts p).Nodup from once)).1
  | s :: p, x, m + 1, 0, once, atM, atN => by
    obtain rfl : s = .index x := by simpa using atN
    have inside : x ∈ SPath.subscripts p :=
      List.mem_filterMap.2 ⟨.index x, List.mem_of_getElem? (by simpa using atM), rfl⟩
    exact absurd inside (List.nodup_cons.1 (show (x :: SPath.subscripts p).Nodup from once)).1
  | s :: p, x, m + 1, n + 1, once, atM, atN => by
    have tail : (SPath.subscripts p).Nodup :=
      List.Nodup.sublist ((List.sublist_cons_self s p).filterMap _) once
    exact congrArg Nat.succ (index_once tail (by simpa using atM) (by simpa using atN))

/-- The steps up to a symbol's own are those of the path it is in. -/
theorem headerSteps_tags {j : Nat} {g : String} {root : SRoot} :
    ∀ (ss : List (StepR T)) (pre : List StepTag) (i : Sym),
      i ∈ (headerSteps j g root pre ss).flatMap StepR.syms →
        ∃ n e, n < ss.length ∧ i = .header j g root (pre ++ (ss.take (n + 1)).map StepR.tag) e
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
      exact ⟨0, e, Nat.succ_pos _, by simpa using eq⟩
    · obtain ⟨n, e, lt, eq⟩ := headerSteps_tags ss (pre ++ [s.tag]) i later
      exact ⟨n + 1, e, Nat.succ_lt_succ lt, by rw [eq]; simp⟩

/-- A root names the same roots of two states with the same parameters. -/
theorem isRootOf_same {S S' : State σ} {x : String} (same : S'.formal? x = S.formal? x) (root : SRoot) :
    root.isRootOf S' x = root.isRootOf S x := by
  cases root <;> simp only [SRoot.isRootOf, same]

variable [DecidableEq T] {tc : TypeCells T} {own : σ.Ty → Option T} {b : Body T} {pr : Nat → Query T → Bool}
  {j : Nat} {heads : Nat → Option String} {input : AState T} {E I : State σ} {h : HeaderInfo}
  {nexts : List (State σ)} {a0 a : ArrivalAt σ} {v0 v w : SValuation} {val old : Valuation}

/-- The symbols of the locations a header describes. -/
def HeaderSyms (b : Body T) (j : Nat) (input : AState T) (i : Sym) : Prop :=
  ∃ g ∈ input.holders, required (reboundAt b j) g = true ∧
    ∃ l ∈ g.targets, i ∈ l.known.steps.flatMap StepR.syms

/-- What the source's reading says of the holders a header describes: each
name once, one location of a root, and the header's own identities. -/
structure Distinct (S : State σ) (b : Body T) (j : Nat) (input : AState T) : Prop where
  names : ∀ g ∈ input.holders, ∀ g' ∈ input.holders, g.name = g'.name → g = g'
  apart : ∀ g ∈ input.holders, required (reboundAt b j) g = true → ∀ l ∈ g.targets, ∀ l' ∈ g.targets, ∀ x,
    l.known.root.isRootOf S x = true → l'.known.root.isRootOf S x = true → l = l'
  fixed : ∀ g ∈ input.holders, required (reboundAt b j) g = true → ∀ l ∈ g.targets,
    headerSteps j g.name l.known.root [] l.known.steps = l.known.steps

/-- The targets the header's summary of a holder lists. -/
theorem header_summary (A : Arrived E I h nexts a0 a v0 v w) {name : String} {ls : List HeaderLoc}
    (hr : (name, ls) ∈ h.summaries) :
    (headerSummaries E h).summaryOf (headSummary h.name name) = h.targets (headerBases E h) name ls := by
  obtain ⟨_, _, D⟩ := (summariesShape A.ok).done _ _ hr
  unfold State.summaryOf
  change (match (headerSummaries E h).node? (h.summaryName name) with
    | some ⟨_, .val (.summary ts), _⟩ => ts
    | _ => []) = _
  rw [D.value]

/-- An identity is the last index of the steps it names. -/
theorem identity_at {g : Holder T} {ls : List HeaderLoc} (read : Reading tc own b pr j heads E I h input)
    (A : Arrived E I h nexts a0 a v0 v w) (mem : g ∈ input.holders)
    (req : required (reboundAt b j) g = true) (hr : (g.name, ls) ∈ h.summaries)
    {root : SRoot} {tags : List StepTag} {e : Nat} {x : String}
    (key : identityIn heads (headerSummaries E h) (.header j g.name root tags e) = some x) :
    ∃ d ∈ ls, root.isRootOf (headerSummaries E h) d.root = true ∧ e = 0 ∧
      (h.indexPath g.name d.root d.path)[tags.length - 1]? = some (.index x) := by
  have summary := header_summary A hr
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
          have short : tags.length ≤ (h.indexPath g.name d.root d.path).length :=
            of_decide_eq_true (Bool.and_eq_true_iff.1 fits).2
          have last : ((h.indexPath g.name d.root d.path).take tags.length).getLast? = some (.index y) := last
          rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left short, List.getElem?_take] at last
          split at last
          · exact ⟨d, hd, rooted, rfl, last⟩
          · cases last
        · cases named
      · cases named
    · cases named
  · cases key

/-- One index of a header names one symbol of its locations. -/
theorem same_symbol (read : Reading tc own b pr j heads E I h input) (A : Arrived E I h nexts a0 a v0 v w)
    (one : Distinct (headerSummaries E h) b j input) {i i' : Sym} (hi : HeaderSyms b j input i)
    (hi' : HeaderSyms b j input i') {x : String} (key : identityIn heads (headerSummaries E h) i = some x)
    (key' : identityIn heads (headerSummaries E h) i' = some x) : i = i' := by
  obtain ⟨g, mem, req, l, hl, inL⟩ := hi
  obtain ⟨g', mem', req', l', hl', inL'⟩ := hi'
  have form := inL
  have form' := inL'
  rw [← one.fixed g mem req l hl] at form
  rw [← one.fixed g' mem' req' l' hl'] at form'
  obtain ⟨n, e, lt, rfl⟩ := headerSteps_tags _ _ _ form
  obtain ⟨n', e', lt', rfl⟩ := headerSteps_tags _ _ _ form'
  obtain ⟨ls, hr⟩ := entry read.present mem req
  obtain ⟨ls', hr'⟩ := entry read.present mem' req'
  obtain ⟨d, hd, rooted, rfl, at_⟩ := identity_at read A mem req hr key
  obtain ⟨d', hd', rooted', rfl, at'⟩ := identity_at read A mem' req' hr' key'
  obtain ⟨names, roots⟩ := indexNames_base (h := h)
    (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? at_, rfl⟩) (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? at', rfl⟩)
  obtain rfl := one.names g mem g' mem' names
  obtain rfl := one_summary A.ok.apart hr hr'
  obtain rfl := one_location A.ok hr hd hd' roots
    ((unnumbered (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? at_, rfl⟩)).trans
      (unnumbered (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? at', rfl⟩)).symm)
  obtain rfl := one.apart g mem req l hl l' hl' d.root rooted rooted'
  have once : (h.indexPath g.name d.root d.path).subscripts.Nodup := by
    rw [indexPath_named]
    exact named_nodup _ _
  have same := index_once once at_ at'
  simp only [List.nil_append, List.length_map, List.length_take] at same
  have : n = n' := by omega
  rw [this]

/-- What the edge into the header gives a holder the header describes: the one
target it selects, the header's target for it, and the integers of the tracked
location `L` there. -/
def Selects (tc : TypeCells T) (own : σ.Ty → Option T) (j : Nat) (E I : State σ) (h : HeaderInfo)
    (v w : SValuation) (val : Valuation) (g : Holder T) (L : Loc T) : Prop :=
  ∃ ls d t, (g.name, ls) ∈ h.summaries ∧ d ∈ ls ∧ incomingTargets I v g.name = [t] ∧ d.root = t.root ∧
    (∃ loc ∈ g.targets, Matches tc own (headerSummaries E h) j g.name d loc) ∧
    ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName g.name)).filter
      (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = [h.target (headerBases E h) g.name d] ∧
    L.known.root.isRootOf (headerSummaries E h) t.root = true ∧
    Positions (headerSummaries E h) w (h.target (headerBases E h) g.name d) L.known.steps val

/-- The path the ownership side carried over the edge is the path of the
target the state selected there. -/
theorem delivered_selects {rt : Root → Option T} {act : ActId}
    (A : Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
    (path : Corresponds tc own rt b j heads input E I h a act v (h.atArrival E I a v (h.indexValues I v))
      (h.atArrival E I a v (h.indexValues I v)))
    {g : Holder T} (mem : g ∈ input.holders) (req : required (reboundAt b j) g = true)
    (placed : a.place g.name = some (Place.binding act g.name))
    (live : σ.refValid a.history (Place.binding act g.name).root = true)
    (facts : LocalFacts tc own rt E h j a (h.atArrival E I a v (h.indexValues I v)) act g)
    {L : Loc T} {root : SRoot} {ss : List (StepR T)} {t0 : RefTarget} (picked : Picks I v g.name t0)
    (rooted : root.isRootOf I t0.root = true) (incoming : Positions I v t0 ss old) (same : L.known.root = root)
    (agree : Joins.HeaderAgree val old j g.name root [] ss)
    (retained : L.known.steps <+: headerSteps j g.name root [] ss) :
    Selects tc own j E I h v (h.atArrival E I a v (h.indexValues I v)) val g L := by
  obtain ⟨ls, d, t, x, ty, loc, hr, hd, one, _, roots, hl, m, _, _, rest⟩ := path g mem req placed live facts
  obtain ⟨pick, _, recs, ⟨front, tail, split, along, _⟩, _⟩ := rest
  have eq : t0 = t := List.singleton_inj.1 (picked.incoming.symm.trans one)
  subst eq
  have formal : (headerSummaries E h).formal? t0.root = I.formal? t0.root :=
    (formal_known A.wf A.wfS A.knownS _).trans (formal_known A.wf A.shares.wf A.shares.known _).symm
  refine ⟨ls, d, t0, hr, hd, one, roots, ⟨loc, hl, m⟩, pick, ?_, ?_⟩
  · rw [same, isRootOf_same formal]
    exact rooted
  · exact arrived_positions agree retained split along recs incoming

/-- One covering valuation reads the kept integer at every index of a location
the header describes, whichever target the edge selected. -/
theorem visit_values (read : Reading tc own b pr j heads E I h input)
    (A : Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
    (one : Distinct (headerSummaries E h) b j input)
    (selects : ∀ g ∈ input.holders, required (reboundAt b j) g = true → ∃ L ∈ g.targets,
      Selects tc own j E I h v (h.atArrival E I a v (h.indexValues I v)) val g L)
    (fits : ∀ i, HeaderSyms b j input i →
      inTypeRange σ (.owned (.int 64 false (Int.ofNat (val i)))) (σ.int 64 false) = true) :
    ∃ ix : String → Option Held, (∀ key c, h.indexValues I v key = some c → ix key = some c) ∧
      ∀ i, HeaderSyms b j input i → ∀ x, identityIn heads (headerSummaries E h) i = some x →
        contentIndex (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) x = some (Int.ofNat (val i)) := by
  classical
  let Named := fun x => ∃ i, HeaderSyms b j input i ∧ identityIn heads (headerSummaries E h) i = some x
  let ix : String → Option Held := fun x =>
    match h.indexValues I v x with
    | some c => some c
    | none => if n : Named x then some (.owned (.int 64 false (Int.ofNat (val n.choose)))) else none
  have keeps : ∀ key c, h.indexValues I v key = some c → ix key = some c := by
    intro key c has
    show (match h.indexValues I v key with
      | some c => some c
      | none => _) = some c
    rw [has]
  refine ⟨ix, keeps, ?_⟩
  intro i syms x key
  obtain ⟨g, mem, req, l, hl, inL⟩ := id syms
  have form := inL
  rw [← one.fixed g mem req l hl] at form
  obtain ⟨n, e, lt, shape⟩ := headerSteps_tags _ _ _ form
  have key' := key
  rw [shape] at key'
  obtain ⟨L, hL, ls, d, t, hr, hd, incoming, roots, ⟨loc, hloc, m⟩, _, rootL, reads⟩ := selects g mem req
  obtain ⟨d', hd', rooted, _, at_⟩ := identity_at read A mem req hr key'
  have inside : x ∈ (h.indexPath g.name d'.root d'.path).subscripts :=
    List.mem_filterMap.2 ⟨_, List.mem_of_getElem? at_, rfl⟩
  have listed : x ∈ h.indices :=
    List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨(g.name, ls), hr, List.mem_flatMap.2 ⟨d', hd', inside⟩⟩)
  by_cases chosen : d'.root = t.root
  · obtain rfl := one.apart g mem req l hl L hL t.root (chosen ▸ rooted) rootL
    obtain rfl := one.apart g mem req loc hloc l hl t.root (roots ▸ m.root) rootL
    obtain ⟨k, atI, atX⟩ := identity_position read A mem req hr hd m inL key
    have value := reads k _ _ atX atI
    cases has : contentIn (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h)) x with
    | none => simp [contentIndex, contentValue, has] at value
    | some c =>
      have now := free_content A ix keeps listed has
      unfold contentIndex contentValue at value ⊢
      rw [has] at value
      rw [now]
      exact value
  · have none_ := indexValues_other incoming chosen inside
    have named : Named x := ⟨i, syms, key⟩
    have given : ix x = some (.owned (.int 64 false (Int.ofNat (val i)))) := by
      show (match h.indexValues I v x with
        | some c => some c
        | none => if n : Named x then some (.owned (.int 64 false (Int.ofNat (val n.choose)))) else none) = _
      rw [none_]
      dsimp only
      rw [dite_eq_left named, same_symbol read A one named.choose_spec.1 syms named.choose_spec.2 key]
    have content : contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) x =
        some (.owned (.int 64 false (Int.ofNat (val i)))) := by
      rw [own_content A.wfS _ ((summariesShape A.ok).indices x listed), atArrival_index A.ok listed, given]
      exact kept_some (fits i syms)
    simp [contentIndex, contentValue, content]

omit [DecidableEq T] in
/-- The header selects the same target under each choice of the other indices,
and the target's own indices keep their integers. -/
theorem selects_picks (A : Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
    {ix : String → Option Held} (keeps : ∀ key c, h.indexValues I v key = some c → ix key = some c)
    {g : Holder T} {L : Loc T}
    (selects : Selects tc own j E I h v (h.atArrival E I a v (h.indexValues I v)) val g L) :
    ∃ p, Picks (headerSummaries E h) (h.atArrival E I a v ix) g.name p ∧
      L.known.root.isRootOf (headerSummaries E h) p.root = true ∧
      Positions (headerSummaries E h) (h.atArrival E I a v ix) p L.known.steps val := by
  obtain ⟨ls, d, t, hr, hd, _, roots, _, one, rootL, reads⟩ := selects
  refine ⟨h.target (headerBases E h) g.name d, ?_, ?_, ?_⟩
  · obtain ⟨sv, root, picked⟩ := summary_picks A hr one
    refine ⟨sv, root, Eq.trans (List.filter_congr fun u hu => ?_) picked⟩
    obtain ⟨_, _, D⟩ := (summariesShape A.ok).done g.name ls hr
    have eq : sv = versionName h g.name := D.root (g.name, sv) (mem_of_lookup _ root) rfl
    have node := targetsOf_node A.wfS (node?_mem D.version).1
    rw [eq] at hu
    have same : (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (versionName h g.name) =
        (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName g.name) := node
    rw [same, A.summary_targets hr] at hu
    exact arrival_selects A ix (h.indexValues I v) hr u hu
  · show L.known.root.isRootOf (headerSummaries E h) d.root = true
    rw [roots]
    exact rootL
  · intro k y i atY atI
    have value := reads k y i atY atI
    have inside : y ∈ (h.indexPath g.name d.root d.path).subscripts := List.mem_of_getElem? atY
    have listed : y ∈ h.indices :=
      List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨(g.name, ls), hr, List.mem_flatMap.2 ⟨d, hd, inside⟩⟩)
    cases has : contentIn (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h)) y with
    | none => simp [contentIndex, contentValue, has] at value
    | some c =>
      have now := free_content A ix keeps listed has
      unfold contentIndex contentValue at value ⊢
      rw [has] at value
      rw [now]
      exact value

#print axioms visit_values

end Kernel.HeaderPaths
